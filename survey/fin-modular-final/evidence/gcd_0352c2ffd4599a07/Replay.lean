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
v n0
+ 0 1
v n6
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
v n2
+ 9 10
v n5
= 11 12
imp 8 13
+ 3 1
= 15 0
imp 16 5
all 17
imp 18 5
z
= 10 20
imp 19 21
imp 22 5
imp 14 23
imp 24 5
= 12 20
v n1
+ 10 0
= 27 28
imp 26 29
s 20
+ 31 1
= 32 3
imp 33 5
all 34
imp 35 5
s 10
+ 37 1
= 38 3
imp 39 5
all 40
imp 41 5
* 3 1
+ 43 10
+ 9 12
= 44 45
imp 46 5
all 47
imp 48 5
imp 49 5
imp 42 50
imp 51 5
imp 36 52
imp 53 5
imp 30 54
imp 55 5
= 15 45
imp 57 5
all 58
imp 59 5
+ 12 1
= 61 28
imp 60 62
+ 45 1
= 64 3
imp 65 5
all 66
imp 67 5
= 1 20
imp 68 69
imp 70 5
imp 63 71
imp 72 5
s 12
+ 74 1
= 75 3
imp 76 5
all 77
imp 78 5
s 0
+ 80 1
= 81 3
imp 82 5
all 83
imp 84 5
= 75 10
imp 86 5
all 87
imp 88 5
= 75 0
imp 90 5
all 91
imp 92 5
imp 89 93
imp 93 89
imp 95 5
imp 94 96
imp 97 5
imp 85 98
imp 79 99
imp 73 100
imp 56 101
imp 25 102
all 103
all 104
all 105
all 106
all 107
all 108"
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
* 0 1
= 51 1
all 52
* 1 0
= 54 1
all 55
s 1
* 0 57
= 58 0
all 59
* 57 0
= 61 0
all 62
* 9 0
* 8 0
+ 65 0
= 64 66
all 67
all 68
* 0 8
= 65 70
all 71
all 72
* 20 11
* 20 8
* 20 0
+ 75 76
= 74 77
all 78
all 79
all 80
* 21 0
+ 76 65
= 82 83
all 84
all 85
all 86
* 75 0
* 20 65
= 88 89
all 90
all 91
all 92
= 11 8
bot
imp 94 95
all 96
imp 97 95
all 98
= 5 8
imp 100 95
all 101
imp 102 95
all 103
= 8 0
= 28 8
imp 106 95
all 107
imp 108 95
imp 105 109
all 110
all 111
v n3
+ 113 0
= 114 20
imp 115 95
all 116
imp 117 95
= 114 8
imp 119 95
all 120
imp 121 95
imp 109 122
imp 118 123
all 124
all 125
all 126
v n4
+ 128 0
= 129 113
imp 130 95
all 131
imp 132 95
+ 128 20
+ 134 0
+ 113 8
= 135 136
imp 137 95
all 138
imp 139 95
imp 109 140
imp 133 141
all 142
all 143
all 144
all 145
* 128 20
+ 147 0
* 113 8
= 148 149
imp 150 95
all 151
imp 152 95
imp 109 153
imp 133 154
all 155
all 156
all 157
all 158
s 20
+ 160 0
= 161 9
imp 162 95
all 163
imp 164 95
imp 109 165
all 166
all 167
= 10 8
imp 169 95
all 170
imp 171 95
imp 172 95
all 173
= 161 8
imp 175 95
all 176
imp 177 95
imp 105 95
imp 178 179
all 180
all 181
= 0 1
imp 183 95
s 0
= 8 185
imp 186 95
all 187
imp 188 95
imp 184 189
all 190
imp 109 95
= 11 20
imp 193 95
all 194
imp 195 95
imp 192 196
all 197
all 198
imp 179 178
imp 109 200
all 201
all 202
imp 196 105
imp 109 204
all 205
all 206
= 28 113
imp 208 95
all 209
imp 210 95
imp 211 193
imp 118 183
imp 213 95
imp 212 214
imp 215 95
imp 216 212
all 217
all 218
all 219
+ 57 0
= 221 8
imp 222 95
all 223
imp 224 95
imp 225 189
all 226
= 10 20
imp 228 95
all 229
imp 230 95
imp 192 231
all 232
all 233
s 128
+ 235 0
v n5
s 237
= 236 238
imp 239 95
all 240
imp 241 95
* 235 8
+ 243 113
= 244 237
* 235 0
+ 246 20
= 247 237
imp 248 196
imp 245 249
imp 242 250
all 251
all 252
all 253
all 254
all 255
all 256
s 113
+ 258 0
= 259 237
imp 260 95
all 261
imp 262 95
* 128 113
+ 264 20
= 265 237
imp 266 95
imp 263 267
imp 268 95
= 10 237
imp 270 95
all 271
imp 272 95
* 128 8
+ 274 0
= 275 237
imp 276 95
imp 273 277
imp 278 95
= 113 8
= 20 0
imp 281 95
imp 280 282
imp 283 95
imp 279 284
imp 269 285
all 286
all 287
all 288
all 289
all 290
all 291
= 20 1
= 8 113
imp 293 294
= 221 113
imp 296 95
all 297
imp 298 95
= 161 113
imp 300 95
all 301
imp 302 95
* 113 0
+ 304 20
= 305 128
imp 306 95
all 307
imp 308 95
imp 309 95
imp 303 310
imp 311 95
imp 299 312
imp 313 95
imp 295 314
imp 315 95
= 0 113
imp 293 317
= 10 113
imp 319 95
all 320
imp 321 95
+ 304 8
= 323 128
imp 324 95
all 325
imp 326 95
imp 327 95
imp 322 328
imp 329 95
imp 299 330
imp 331 95
imp 318 332
imp 333 95
imp 334 105
imp 316 335
all 336
all 337
all 338
all 339
imp 178 95
imp 341 196
all 342
all 343
+ 113 20
= 345 11
imp 281 346
imp 280 347
all 348
all 349
all 350
all 351
= 185 221
all 353
* 1 20
+ 355 0
= 8 356
imp 105 357
all 358
all 359
all 360
v n6
+ 362 237
= 363 20
+ 128 113
= 365 8
* 362 0
+ 367 128
* 237 0
+ 369 113
+ 368 370
+ 76 8
= 371 372
imp 366 373
imp 364 374
all 375
all 376
all 377
all 378
all 379
all 380
all 381
* 113 20
= 383 65
imp 281 384
imp 280 385
all 386
all 387
all 388
all 389
* 237 128
= 391 20
* 237 113
= 393 8
* 128 0
+ 395 113
* 237 396
= 397 372
imp 394 398
imp 392 399
all 400
all 401
all 402
all 403
all 404
all 405
= 11 113
imp 407 95
all 408
imp 409 95
imp 216 410
all 411
all 412
all 413
= 221 9
imp 415 95
all 416
imp 417 95
all 418
= 10 258
imp 420 95
all 421
imp 422 95
* 258 0
+ 424 8
= 425 20
imp 426 95
all 427
imp 428 95
imp 429 95
imp 423 430
imp 431 95
imp 432 95
all 433
imp 434 95
all 435
all 436
+ 75 0
= 438 113
imp 439 95
imp 322 440
imp 441 95
imp 442 95
all 443
imp 444 95
imp 445 95
all 446
imp 447 95
imp 225 448
all 449
all 450
= 8 1
imp 293 452
= 10 128
imp 454 95
all 455
imp 456 95
+ 383 0
= 458 128
imp 459 95
imp 457 460
imp 461 95
imp 462 95
all 463
imp 464 95
imp 299 465
imp 466 95
imp 453 467
imp 468 95
imp 442 469
all 470
all 471
all 472
all 473
imp 452 183
= 221 20
imp 476 95
all 477
imp 478 95
imp 479 445
imp 480 95
imp 475 481
imp 482 95
imp 483 95
all 484
imp 485 95
all 486
all 487
imp 334 442
imp 469 489
imp 299 490
all 491
all 492
all 493
all 494
imp 334 439
imp 469 496
all 497
all 498
all 499
all 500
= 0 20
imp 452 502
= 372 113
imp 504 95
all 505
imp 506 95
imp 507 95
imp 231 508
imp 509 95
imp 479 510
imp 511 95
imp 503 512
imp 513 95
imp 514 410
all 515
all 516
all 517
= 221 362
imp 519 95
all 520
imp 521 95
= 161 362
imp 523 95
all 524
imp 525 95
imp 522 526
= 129 362
imp 528 95
all 529
imp 530 95
= 345 237
imp 531 532
+ 362 0
= 534 128
imp 535 95
all 536
imp 537 95
imp 538 293
+ 113 237
= 534 540
imp 541 95
all 542
imp 543 95
+ 237 0
+ 20 128
= 545 546
imp 544 547
+ 540 0
= 549 362
imp 550 95
all 551
imp 552 95
imp 553 183
s 540
+ 555 0
+ 362 362
= 556 557
imp 558 95
all 559
imp 560 95
imp 561 105
imp 544 562
= 114 362
imp 564 95
all 565
imp 566 95
= 28 540
imp 568 95
all 569
imp 570 95
= 11 540
imp 572 95
all 573
imp 574 95
= 556 362
imp 576 95
all 577
imp 578 95
= 8 546
imp 579 580
+ 238 0
= 582 128
imp 583 95
all 584
imp 585 95
= 582 20
imp 587 95
all 588
imp 589 95
imp 586 590
imp 590 586
hyp
imp 544 95
+ 8 362
s 595
+ 596 0
v n7
= 597 598
imp 599 95
all 600
imp 601 95
s 362
+ 603 0
= 604 237
imp 605 95
all 606
imp 607 95
imp 602 608
imp 528 609
= 11 598
+ 8 598
s 612
+ 613 0
v n8
= 614 615
imp 616 95
all 617
imp 618 95
s 598
+ 620 0
= 621 20
imp 622 95
all 623
imp 624 95
imp 619 625
imp 611 626
all 627
= 11 615
+ 8 113
s 630
+ 631 0
v n9
= 632 633
imp 634 95
all 635
imp 636 95
= 259 20
imp 638 95
all 639
imp 640 95
imp 637 641
imp 629 642
all 643
all 644
= 632 128
imp 646 95
all 647
imp 648 95
imp 649 641
imp 407 650
all 651
all 652
all 653
imp 211 95
imp 122 95
imp 656 322
spec 233 8 593
spec 657 20 658
+ 21 128
+ 660 113
s 661
+ 662 0
= 663 661
imp 664 95
all 665
imp 666 95
+ 11 113
+ 668 20
spec 173 669 593
+ 128 631
+ 671 20
+ 672 0
= 673 661
imp 674 95
all 675
imp 676 95
= 663 672
imp 678 95
all 679
imp 680 95
+ 345 237
+ 682 128
s 683
+ 684 0
s 546
+ 237 686
+ 687 113
= 685 688
imp 689 95
all 690
imp 691 95
+ 688 0
= 693 8
imp 694 95
all 695
imp 696 95
= 685 8
imp 698 95
all 699
imp 700 95
imp 697 701
imp 692 702
+ 365 362
+ 704 237
s 705
+ 706 0
= 707 20
imp 708 95
all 709
imp 710 95
= 707 8
imp 712 95
all 713
imp 714 95
imp 109 715
imp 711 716
all 717
s 45
+ 113 719
+ 720 8
s 669
spec 126 722 593
spec 718 721 723
spec 703 669 724
+ 722 1
= 726 721
spec 679 1 593
+ 662 1
= 729 0
* 57 8
* 57 20
* 57 113
+ 733 57
+ 732 734
+ 731 735
+ 61 736
= 0 672
= 672 0
* 1 8
+ 740 735
+ 61 741
* 1 113
+ 743 1
+ 355 744
+ 731 745
+ 54 746
+ 742 747
+ 741 746
= 749 736
+ 57 1
= 751 57
* 57 128
+ 753 57
+ 733 754
+ 355 755
* 1 128
+ 757 1
+ 743 758
+ 732 759
+ 756 760
+ 732 755
= 761 762
+ 61 756
+ 54 760
+ 764 765
+ 61 762
= 766 767
imp 763 768
imp 752 769
* 57 237
+ 771 57
+ 753 772
+ 743 773
* 1 237
+ 775 1
+ 757 776
+ 733 777
+ 774 778
= 779 8
+ 61 774
+ 54 778
+ 781 782
+ 61 8
= 783 784
imp 780 785
imp 752 786
all 787
= 751 20
* 57 362
+ 790 57
+ 771 791
+ 757 792
* 1 362
+ 794 1
+ 775 795
+ 753 796
+ 793 797
= 798 8
+ 61 793
+ 54 797
+ 800 801
= 802 372
imp 799 803
imp 789 804
all 805
all 806
* 57 598
+ 808 57
+ 790 809
+ 775 810
+ 811 113
= 812 8
+ 61 811
+ 54 113
+ 814 815
= 816 372
imp 813 817
imp 789 818
all 819
all 820
all 821
+ 61 128
+ 823 815
= 824 372
imp 366 825
imp 789 826
all 827
all 828
all 829
all 830
+ 57 237
= 832 20
+ 823 370
= 834 372
imp 366 835
imp 833 836
all 837
all 838
all 839
all 840
all 841
spec 381 57 593
spec 842 1 843
spec 831 741 844
spec 822 746 845
spec 807 57 846
spec 788 736 847
spec 770 0 848
spec 3 57 593
mp 752 849 850
+ 735 745
= 852 735
+ 1 57
= 854 57
+ 755 759
= 856 755
+ 54 755
+ 61 759
+ 858 859
+ 61 755
= 860 861
imp 857 862
imp 855 863
+ 773 777
= 865 8
+ 54 773
+ 61 777
+ 867 868
= 869 784
imp 866 870
imp 855 871
all 872
= 854 20
+ 792 796
= 875 8
+ 54 792
+ 61 796
+ 877 878
= 879 372
imp 876 880
imp 874 881
all 882
all 883
+ 810 113
= 885 8
+ 54 810
+ 61 113
+ 887 888
= 889 372
imp 886 890
imp 874 891
all 892
all 893
all 894
+ 54 128
+ 896 888
= 897 372
imp 366 898
imp 874 899
all 900
all 901
all 902
all 903
+ 1 237
= 905 20
+ 896 370
= 907 372
imp 366 908
imp 906 909
all 910
all 911
all 912
all 913
all 914
spec 381 1 593
spec 915 57 916
spec 904 735 917
spec 895 745 918
spec 884 57 919
spec 873 735 920
spec 864 8 921
spec 6 57 593
mp 855 922 923
+ 734 744
= 925 734
+ 754 758
= 927 754
+ 61 754
+ 54 758
+ 929 930
= 931 929
imp 928 932
imp 752 933
+ 772 776
= 935 8
+ 61 772
+ 54 776
+ 937 938
= 939 784
imp 936 940
imp 752 941
all 942
+ 791 795
= 944 8
+ 61 791
+ 54 795
+ 946 947
= 948 372
imp 945 949
imp 789 950
all 951
all 952
+ 809 113
= 954 8
+ 61 809
+ 956 815
= 957 372
imp 955 958
imp 789 959
all 960
all 961
all 962
spec 831 734 844
spec 963 744 964
spec 953 57 965
spec 943 734 966
spec 934 20 967
mp 752 968 850
+ 61 57
+ 54 1
+ 970 971
= 972 970
imp 752 973
imp 752 974
= 751 8
= 972 784
imp 976 977
imp 752 978
all 979
= 972 372
imp 976 981
imp 789 982
all 983
all 984
+ 57 113
= 986 8
+ 970 815
= 988 372
imp 987 989
imp 789 990
all 991
all 992
all 993
spec 831 57 844
spec 994 1 995
spec 985 57 996
spec 980 57 997
spec 975 113 998
mp 752 999 850
mp 752 1000 850
mp 926 969 1001
mp 853 924 1002
mp 750 851 1003
= 8 747
= 720 742
+ 731 756
= 671 1007
+ 1007 0
= 672 1009
imp 281 1010
imp 1008 1011
= 687 8
= 113 0
= 688 11
imp 1014 1015
imp 1013 1016
all 1017
+ 362 555
= 1019 8
+ 1019 20
= 1021 11
imp 281 1022
imp 1020 1023
all 1024
all 1025
spec 351 720 593
spec 1026 8 1027
spec 1018 742 1028
spec 1012 747 1029
= 671 0
+ 733 1
+ 355 1032
+ 740 1033
+ 54 1034
+ 743 57
+ 732 1036
+ 740 1037
+ 61 1038
+ 1035 1039
+ 1034 1038
= 1041 741
+ 753 1
+ 743 1043
+ 355 1044
+ 757 57
+ 733 1046
+ 355 1047
+ 1045 1048
= 1049 756
+ 54 1045
+ 61 1048
+ 1051 1052
= 1053 764
imp 1050 1054
imp 855 1055
+ 771 1
+ 757 1057
+ 743 1058
+ 775 57
+ 753 1060
+ 743 1061
+ 1059 1062
= 1063 8
+ 54 1059
+ 61 1062
+ 1065 1066
= 1067 784
imp 1064 1068
imp 855 1069
all 1070
+ 790 1
+ 775 1072
+ 757 1073
+ 794 57
+ 771 1075
+ 757 1076
+ 1074 1077
= 1078 8
+ 54 1074
+ 61 1077
+ 1080 1081
= 1082 372
imp 1079 1083
imp 874 1084
all 1085
all 1086
+ 808 1
+ 794 1088
+ 775 1089
+ 1090 113
= 1091 8
+ 54 1090
+ 1093 888
= 1094 372
imp 1092 1095
imp 874 1096
all 1097
all 1098
all 1099
spec 904 1034 917
spec 1100 1038 1101
spec 1087 57 1102
spec 1071 741 1103
spec 1056 0 1104
mp 855 1105 923
+ 1033 1037
= 1107 735
+ 1 1
= 1109 1
+ 1044 1047
= 1111 755
+ 54 1044
+ 54 1047
+ 1113 1114
= 1115 858
imp 1112 1116
imp 1110 1117
+ 1058 1061
= 1119 8
+ 54 1058
+ 54 1061
+ 1121 1122
+ 54 8
= 1123 1124
imp 1120 1125
imp 1110 1126
all 1127
= 1109 20
+ 1073 1076
= 1130 8
+ 54 1073
+ 54 1076
+ 1132 1133
= 1134 372
imp 1131 1135
imp 1129 1136
all 1137
all 1138
+ 1089 113
= 1140 8
+ 54 1089
+ 1142 815
= 1143 372
imp 1141 1144
imp 1129 1145
all 1146
all 1147
all 1148
+ 896 815
= 1150 372
imp 366 1151
imp 1129 1152
all 1153
all 1154
all 1155
all 1156
spec 915 1 916
spec 1157 1033 1158
spec 1149 1037 1159
spec 1139 1 1160
spec 1128 735 1161
spec 1118 8 1162
spec 3 1 593
mp 1110 1163 1164
+ 1032 1036
= 1166 734
+ 1043 1046
= 1168 754
+ 54 1043
+ 61 1046
+ 1170 1171
= 1172 929
imp 1169 1173
imp 855 1174
+ 1057 1060
= 1176 8
+ 54 1057
+ 61 1060
+ 1178 1179
= 1180 784
imp 1177 1181
imp 855 1182
all 1183
+ 1072 1075
= 1185 8
+ 54 1072
+ 61 1075
+ 1187 1188
= 1189 372
imp 1186 1190
imp 874 1191
all 1192
all 1193
+ 1088 113
= 1195 8
+ 54 1088
+ 1197 888
= 1198 372
imp 1196 1199
imp 874 1200
all 1201
all 1202
all 1203
spec 904 1032 917
spec 1204 1036 1205
spec 1194 57 1206
spec 1184 734 1207
spec 1175 20 1208
mp 855 1209 923
+ 61 1
+ 54 57
+ 1211 1212
= 1213 970
imp 855 1214
imp 752 1215
= 854 8
= 1213 784
imp 1217 1218
imp 752 1219
all 1220
= 1213 372
imp 1217 1222
imp 789 1223
all 1224
all 1225
+ 1 113
= 1227 8
+ 1211 815
= 1229 372
imp 1228 1230
imp 789 1231
all 1232
all 1233
all 1234
spec 831 1 844
spec 1235 57 1236
spec 1226 57 1237
spec 1221 57 1238
spec 1216 113 1239
mp 752 1240 850
mp 855 1241 923
mp 1167 1210 1242
mp 1108 1165 1243
mp 1042 1106 1244
= 719 1039
= 113 1035
+ 740 1045
= 128 1248
= 631 0
+ 1248 0
= 671 1251
imp 1250 1252
imp 1249 1253
= 237 8
= 686 0
= 687 11
imp 1256 1257
imp 1255 1258
all 1259
= 362 8
+ 362 20
= 1262 11
imp 281 1263
imp 1261 1264
all 1265
all 1266
spec 351 113 593
spec 1267 719 1268
spec 1260 1035 1269
spec 1254 1039 1270
= 0 1248
= 1248 0
spec 6 113 593
+ 1 1034
+ 1 1045
= 1276 5
= 1045 0
+ 1 1033
+ 1 1044
= 1280 5
= 1044 0
+ 1 1032
+ 1 1043
= 1284 5
= 1043 0
+ 113 1
add0 113
law 1288
= 1043 2
spec 62 113 593
refl 1032
law 1292
subst 1290 733 113 1291 1293
subst 1286 1287 113 1289 1294
refl 1283
law 1296
subst 1285 1032 113 1295 1297
+ 0 1043
= 1044 1299
spec 55 20 593
refl 1033
law 1302
subst 1300 355 1 1301 1303
subst 1282 1283 1227 1298 1304
subst 1282 1227 113 1274 1305
refl 1279
law 1307
subst 1281 1033 113 1306 1308
+ 0 1044
= 1045 1310
spec 55 8 593
refl 1034
law 1313
subst 1311 740 1 1312 1314
subst 1278 1279 1227 1309 1315
subst 1278 1227 113 1274 1316
refl 1275
law 1318
subst 1277 1034 113 1317 1319
+ 0 1045
= 1248 1321
spec 55 0 593
refl 1035
law 1324
subst 1322 54 1 1323 1325
subst 1273 1275 1227 1320 1326
subst 1273 1227 113 1274 1327
subst 1272 1035 113 1328 1325
mp 1247 1271 1329
+ 57 45
+ 57 630
= 1332 0
+ 355 1036
+ 740 1334
+ 54 1335
+ 732 744
+ 740 1337
+ 61 1338
+ 1336 1339
+ 1335 1338
= 1341 1038
+ 743 1046
+ 355 1343
+ 733 758
+ 355 1345
+ 1344 1346
= 1347 1048
+ 54 1344
+ 61 1346
+ 1349 1350
= 1351 1052
imp 1348 1352
imp 855 1353
+ 757 1060
+ 743 1355
+ 753 776
+ 743 1357
+ 1356 1358
= 1359 8
+ 54 1356
+ 61 1358
+ 1361 1362
= 1363 784
imp 1360 1364
imp 855 1365
all 1366
+ 775 1075
+ 757 1368
+ 771 795
+ 757 1370
+ 1369 1371
= 1372 8
+ 54 1369
+ 61 1371
+ 1374 1375
= 1376 372
imp 1373 1377
imp 874 1378
all 1379
all 1380
* 1 598
+ 1382 57
+ 794 1383
+ 775 1384
+ 1385 113
= 1386 8
+ 54 1385
+ 1388 888
= 1389 372
imp 1387 1390
imp 874 1391
all 1392
all 1393
all 1394
spec 904 1335 917
spec 1395 1338 1396
spec 1381 57 1397
spec 1367 1038 1398
spec 1354 0 1399
mp 855 1400 923
+ 1334 1337
= 1402 1037
+ 1343 1345
= 1404 1047
+ 54 1343
+ 54 1345
+ 1406 1407
= 1408 1114
imp 1405 1409
imp 1110 1410
+ 1355 1357
= 1412 8
+ 54 1355
+ 54 1357
+ 1414 1415
= 1416 1124
imp 1413 1417
imp 1110 1418
all 1419
+ 1368 1370
= 1421 8
+ 54 1368
+ 54 1370
+ 1423 1424
= 1425 372
imp 1422 1426
imp 1129 1427
all 1428
all 1429
+ 1384 113
= 1431 8
+ 54 1384
+ 1433 815
= 1434 372
imp 1432 1435
imp 1129 1436
all 1437
all 1438
all 1439
spec 1157 1334 1158
spec 1440 1337 1441
spec 1430 1 1442
spec 1420 1037 1443
spec 1411 8 1444
mp 1110 1445 1164
+ 1036 744
= 1447 1036
+ 1046 758
= 1449 1046
+ 54 1046
+ 61 758
+ 1451 1452
= 1453 1171
imp 1450 1454
imp 855 1455
+ 1060 776
= 1457 8
+ 54 1060
+ 61 776
+ 1459 1460
= 1461 784
imp 1458 1462
imp 855 1463
all 1464
+ 1075 795
= 1466 8
+ 54 1075
+ 61 795
+ 1468 1469
= 1470 372
imp 1467 1471
imp 874 1472
all 1473
all 1474
+ 1383 113
= 1476 8
+ 54 1383
+ 1478 888
= 1479 372
imp 1477 1480
imp 874 1481
all 1482
all 1483
all 1484
spec 904 1036 917
spec 1485 744 1486
spec 1475 57 1487
spec 1465 1036 1488
spec 1456 20 1489
mp 855 1490 923
+ 1212 971
= 1492 1212
imp 752 1493
imp 1110 1494
= 1492 1124
imp 976 1496
imp 1110 1497
all 1498
= 1492 372
imp 976 1500
imp 1129 1501
all 1502
all 1503
+ 1212 815
= 1505 372
imp 987 1506
imp 1129 1507
all 1508
all 1509
all 1510
spec 1157 57 1158
spec 1511 1 1512
spec 1504 1 1513
spec 1499 57 1514
spec 1495 113 1515
mp 1110 1516 1164
mp 752 1517 850
mp 1448 1491 1518
mp 1403 1446 1519
mp 1342 1401 1520
= 45 1339
= 57 1336
+ 740 1344
= 57 1524
= 630 0
+ 1524 0
= 1332 1527
imp 1526 1528
imp 1525 1529
= 57 8
= 546 0
+ 57 546
= 1533 11
imp 1532 1534
imp 1531 1535
all 1536
+ 57 20
= 1538 11
imp 281 1539
imp 1531 1540
all 1541
all 1542
spec 351 57 593
spec 1543 45 1544
spec 1537 1336 1545
spec 1530 1339 1546
= 57 1335
= 57 0
+ 740 0
= 57 1550
imp 1549 1551
spec 360 0 593
spec 359 57 1553
spec 1552 1335 1554
= 57 1334
= 57 356
imp 1549 1557
+ 743 0
= 8 1559
imp 105 1560
all 1561
spec 360 8 593
spec 1562 57 1563
spec 1558 1334 1564
= 57 1036
= 57 1559
imp 1549 1567
+ 757 0
= 8 1569
imp 105 1570
all 1571
spec 360 20 593
spec 1572 57 1573
spec 1568 1036 1574
= 57 57
= 57 1569
imp 1549 1577
+ 775 0
= 8 1579
imp 105 1580
all 1581
spec 360 113 593
spec 1582 57 1583
spec 1578 57 1584
refl 57
law 1586
mp 1576 1585 1587
mp 1566 1575 1588
mp 1556 1565 1589
mp 1548 1555 1590
mp 1523 1547 1591
+ 740 745
+ 61 1593
+ 54 1338
+ 1594 1595
+ 1593 1338
= 1597 1338
+ 355 759
+ 1599 1346
= 1600 1346
+ 61 1599
+ 54 1346
+ 1602 1603
= 1604 1350
imp 1601 1605
imp 752 1606
+ 743 777
+ 1608 1358
= 1609 8
+ 61 1608
+ 54 1358
+ 1611 1612
= 1613 784
imp 1610 1614
imp 752 1615
all 1616
+ 757 796
+ 1618 1371
= 1619 8
+ 61 1618
+ 54 1371
+ 1621 1622
= 1623 372
imp 1620 1624
imp 789 1625
all 1626
all 1627
+ 1382 1
+ 794 1629
+ 775 1630
+ 1631 113
= 1632 8
+ 61 1631
+ 1634 815
= 1635 372
imp 1633 1636
imp 789 1637
all 1638
all 1639
all 1640
spec 831 1593 844
spec 1641 1338 1642
spec 1628 57 1643
spec 1617 1338 1644
spec 1607 0 1645
mp 752 1646 850
+ 745 1337
= 1648 1337
+ 759 1345
= 1650 1345
+ 54 759
+ 1652 1407
= 1653 1407
imp 1651 1654
imp 1110 1655
+ 777 1357
= 1657 8
+ 54 777
+ 1659 1415
= 1660 1124
imp 1658 1661
imp 1110 1662
all 1663
+ 796 1370
= 1665 8
+ 54 796
+ 1667 1424
= 1668 372
imp 1666 1669
imp 1129 1670
all 1671
all 1672
+ 1630 113
= 1674 8
+ 54 1630
+ 1676 815
= 1677 372
imp 1675 1678
imp 1129 1679
all 1680
all 1681
all 1682
spec 1157 745 1158
spec 1683 1337 1684
spec 1673 1 1685
spec 1664 1337 1686
spec 1656 8 1687
mp 1110 1688 1164
+ 744 744
= 1690 744
+ 758 758
= 1692 758
+ 930 1452
= 1694 1452
imp 1693 1695
imp 855 1696
+ 776 776
= 1698 8
+ 938 1460
= 1700 784
imp 1699 1701
imp 855 1702
all 1703
+ 795 795
= 1705 8
+ 947 1469
= 1707 372
imp 1706 1708
imp 874 1709
all 1710
all 1711
+ 1629 113
= 1713 8
+ 54 1629
+ 1715 888
= 1716 372
imp 1714 1717
imp 874 1718
all 1719
all 1720
all 1721
spec 904 744 917
spec 1722 744 1723
spec 1712 57 1724
spec 1704 744 1725
spec 1697 20 1726
mp 855 1727 923
+ 971 971
= 1729 971
imp 1110 1730
imp 1110 1731
= 1109 8
= 1729 1124
imp 1733 1734
imp 1110 1735
all 1736
= 1729 372
imp 1733 1738
imp 1129 1739
all 1740
all 1741
+ 971 815
= 1743 372
imp 1228 1744
imp 1129 1745
all 1746
all 1747
all 1748
spec 1157 1 1158
spec 1749 1 1750
spec 1742 1 1751
spec 1737 1 1752
spec 1732 113 1753
mp 1110 1754 1164
mp 1110 1755 1164
mp 1691 1728 1756
mp 1649 1689 1757
mp 1598 1647 1758
= 20 1595
= 0 1594
+ 731 1599
= 8 1762
+ 1762 0
= 630 1764
imp 1014 1765
imp 1763 1766
= 128 0
= 546 11
imp 1768 1769
imp 40 1770
all 1771
spec 351 0 593
spec 350 20 1773
spec 1772 1594 1774
spec 1767 1595 1775
= 0 1762
= 1762 0
add0 0
law 1779
+ 0 1593
+ 8 1599
= 1782 11
= 1599 0
add0 1
law 1785
+ 1 745
+ 1 759
= 1788 5
= 759 0
+ 1 744
+ 1 758
= 1792 5
= 758 0
= 758 2
spec 55 113 593
refl 744
law 1797
subst 1795 743 1 1796 1798
subst 1794 1109 1 1786 1799
refl 1791
law 1801
subst 1793 744 1 1800 1802
+ 0 758
= 759 1804
refl 745
law 1806
subst 1805 355 1 1301 1807
subst 1790 1791 1109 1803 1808
subst 1790 1109 1 1786 1809
refl 1787
law 1811
subst 1789 745 1 1810 1812
+ 0 759
= 1599 1814
refl 1593
law 1816
subst 1815 740 1 1312 1817
subst 1784 1787 1109 1813 1818
subst 1784 1109 1 1786 1819
refl 1781
law 1821
subst 1783 1593 1 1820 1822
+ 0 1599
= 1762 1824
spec 62 0 593
refl 1594
law 1827
subst 1825 61 0 1826 1828
subst 1778 1781 2 1823 1829
subst 1778 2 0 1780 1830
subst 1777 1594 0 1831 1828
mp 1761 1776 1832
+ 740 1346
= 0 1834
= 1834 0
+ 1 20
spec 6 20 593
+ 1 1338
+ 1 1346
= 1840 5
= 1346 0
+ 1 1337
+ 1 1345
= 1844 5
= 1345 0
+ 20 1
add0 20
law 1848
+ 20 744
+ 113 758
= 1851 114
refl 1850
law 1853
subst 1852 744 1 1800 1854
= 1345 1804
spec 62 20 593
refl 1337
law 1858
subst 1856 732 20 1857 1859
subst 1846 1850 1847 1855 1860
subst 1846 1847 20 1849 1861
refl 1843
law 1863
subst 1845 1337 20 1862 1864
+ 0 1345
= 1346 1866
refl 1338
law 1868
subst 1867 740 1 1312 1869
subst 1842 1843 1837 1865 1870
subst 1842 1837 20 1838 1871
refl 1839
law 1873
subst 1841 1338 20 1872 1874
+ 0 1346
= 1834 1876
refl 1595
law 1878
subst 1877 54 1 1323 1879
subst 1836 1839 1837 1875 1880
subst 1836 1837 20 1838 1881
subst 1835 1595 20 1882 1879
mp 1760 1833 1883
subst 1526 1596 1339 1759 1884
mp 1522 1592 1885
subst 1333 1340 1039 1521 1886
spec 353 45 593
subst 1250 1331 1039 1887 1888
mp 1246 1330 1889
subst 1031 1040 742 1245 1890
mp 1006 1030 1891
+ 740 760
= 0 1893
= 1893 0
+ 1 8
spec 6 8 593
+ 1 746
+ 1 760
= 1899 5
= 760 0
+ 8 1
add0 8
law 1903
+ 8 745
+ 20 759
= 1906 28
refl 1905
law 1908
subst 1907 745 1 1810 1909
= 760 1814
spec 62 8 593
refl 746
law 1913
subst 1911 731 8 1912 1914
subst 1901 1905 1902 1910 1915
subst 1901 1902 8 1904 1916
refl 1898
law 1918
subst 1900 746 8 1917 1919
+ 0 760
= 1893 1921
refl 747
law 1923
subst 1922 54 1 1323 1924
subst 1895 1898 1896 1920 1925
subst 1895 1896 8 1897 1926
subst 1894 747 8 1927 1924
mp 1005 1892 1928
subst 739 748 737 1004 1929
refl 721
law 1931
subst 738 721 737 1930 1932
+ 54 1593
+ 737 1934
+ 736 1593
= 1936 736
+ 762 1599
= 1938 762
+ 54 1599
+ 767 1940
= 1941 767
imp 1939 1942
imp 752 1943
+ 733 773
+ 1945 1608
= 1946 8
+ 61 1945
+ 54 1608
+ 1948 1949
= 1950 784
imp 1947 1951
imp 752 1952
all 1953
+ 753 792
+ 1955 1618
= 1956 8
+ 61 1955
+ 54 1618
+ 1958 1959
= 1960 372
imp 1957 1961
imp 789 1962
all 1963
all 1964
+ 771 810
+ 1966 113
= 1967 8
+ 61 1966
+ 1969 815
= 1970 372
imp 1968 1971
imp 789 1972
all 1973
all 1974
all 1975
spec 831 736 844
spec 1976 1593 1977
spec 1965 57 1978
spec 1954 736 1979
spec 1944 0 1980
mp 752 1981 850
+ 861 1652
= 1983 861
imp 857 1984
imp 752 1985
+ 61 773
+ 1987 1659
= 1988 784
imp 866 1989
imp 752 1990
all 1991
+ 61 792
+ 1993 1667
= 1994 372
imp 876 1995
imp 789 1996
all 1997
all 1998
+ 61 810
+ 2000 815
= 2001 372
imp 886 2002
imp 789 2003
all 2004
all 2005
all 2006
spec 831 735 844
spec 2007 745 2008
spec 1999 57 2009
spec 1992 735 2010
spec 1986 8 2011
mp 752 2012 850
mp 853 2013 1002
mp 1937 1982 2014
= 1 1934
= 722 737
+ 731 762
= 662 2018
= 1 0
+ 2018 0
= 729 2021
imp 2020 2022
imp 2019 2023
= 684 8
+ 684 1
= 2026 11
imp 2020 2027
imp 2025 2028
all 2029
= 706 8
+ 706 20
= 2032 11
imp 281 2033
imp 2031 2034
all 2035
all 2036
spec 351 722 593
spec 2037 1 2038
spec 2030 737 2039
spec 2024 1934 2040
= 662 0
+ 57 669
+ 57 661
= 2044 0
+ 732 1032
+ 731 2046
+ 61 2047
+ 1336 2048
+ 1335 2047
= 2050 736
+ 733 1043
+ 732 2052
+ 1344 2053
= 2054 762
+ 61 2053
+ 1349 2056
= 2057 767
imp 2055 2058
imp 855 2059
+ 753 1057
+ 733 2061
+ 1356 2062
= 2063 8
+ 61 2062
+ 1361 2065
= 2066 784
imp 2064 2067
imp 855 2068
all 2069
+ 771 1072
+ 753 2071
+ 1369 2072
= 2073 8
+ 61 2072
+ 1374 2075
= 2076 372
imp 2074 2077
imp 874 2078
all 2079
all 2080
spec 1395 2047 1396
spec 2081 57 2082
spec 2070 736 2083
spec 2060 0 2084
mp 855 2085 923
+ 1334 2046
= 2087 735
+ 1343 2052
= 2089 755
+ 61 2052
+ 1406 2091
= 2092 861
imp 2090 2093
imp 855 2094
+ 1355 2061
= 2096 8
+ 61 2061
+ 1414 2098
= 2099 784
imp 2097 2100
imp 855 2101
all 2102
+ 1368 2071
= 2104 8
+ 61 2071
+ 1423 2106
= 2107 372
imp 2105 2108
imp 874 2109
all 2110
all 2111
+ 1433 888
= 2113 372
imp 1432 2114
imp 874 2115
all 2116
all 2117
all 2118
spec 904 1334 917
spec 2119 2046 2120
spec 2112 57 2121
spec 2103 735 2122
spec 2095 8 2123
mp 855 2124 923
+ 1036 1032
= 2126 734
+ 1046 1043
= 2128 754
+ 61 1043
+ 1451 2130
= 2131 929
imp 2129 2132
imp 855 2133
+ 1060 1057
= 2135 8
+ 61 1057
+ 1459 2137
= 2138 784
imp 2136 2139
imp 855 2140
all 2141
+ 1075 1072
= 2143 8
+ 61 1072
+ 1468 2145
= 2146 372
imp 2144 2147
imp 874 2148
all 2149
all 2150
spec 1485 1032 1486
spec 2151 57 2152
spec 2142 734 2153
spec 2134 20 2154
mp 855 2155 923
+ 1212 1211
= 2157 970
imp 752 2158
imp 855 2159
= 2157 784
imp 976 2161
imp 855 2162
all 2163
= 2157 372
imp 976 2165
imp 874 2166
all 2167
all 2168
+ 1212 888
= 2170 372
imp 987 2171
imp 874 2172
all 2173
all 2174
all 2175
spec 904 57 917
spec 2176 1 2177
spec 2169 57 2178
spec 2164 57 2179
spec 2160 113 2180
mp 855 2181 923
mp 752 2182 850
mp 2127 2156 2183
mp 2088 2125 2184
mp 2051 2086 2185
= 669 2048
= 661 0
= 2044 1527
imp 2188 2189
imp 1525 2190
= 683 0
+ 57 683
= 2193 11
imp 2192 2194
imp 1531 2195
all 2196
spec 1543 669 1544
spec 2197 1336 2198
spec 2191 2048 2199
mp 1523 2200 1591
+ 731 1033
+ 61 2202
+ 2203 1595
+ 2202 1338
= 2205 2047
+ 732 1044
+ 2207 1346
= 2208 2053
+ 61 2207
+ 2210 1603
= 2211 2056
imp 2209 2212
imp 752 2213
+ 733 1058
+ 2215 1358
= 2216 8
+ 61 2215
+ 2218 1612
= 2219 784
imp 2217 2220
imp 752 2221
all 2222
+ 753 1073
+ 2224 1371
= 2225 8
+ 61 2224
+ 2227 1622
= 2228 372
imp 2226 2229
imp 789 2230
all 2231
all 2232
+ 771 1089
+ 2234 113
= 2235 8
+ 61 2234
+ 2237 815
= 2238 372
imp 2236 2239
imp 789 2240
all 2241
all 2242
all 2243
spec 831 2202 844
spec 2244 1338 2245
spec 2233 57 2246
spec 2223 2047 2247
spec 2214 0 2248
mp 752 2249 850
+ 1033 1337
= 2251 2046
+ 1044 1345
= 2253 2052
+ 61 1044
+ 2255 1407
= 2256 2091
imp 2254 2257
imp 752 2258
+ 1058 1357
= 2260 8
+ 61 1058
+ 2262 1415
= 2263 784
imp 2261 2264
imp 752 2265
all 2266
+ 1073 1370
= 2268 8
+ 61 1073
+ 2270 1424
= 2271 372
imp 2269 2272
imp 789 2273
all 2274
all 2275
+ 61 1089
+ 2277 815
= 2278 372
imp 1141 2279
imp 789 2280
all 2281
all 2282
all 2283
spec 831 1033 844
spec 2284 1337 2285
spec 2276 57 2286
spec 2267 2046 2287
spec 2259 8 2288
mp 752 2289 850
+ 1032 744
= 2291 1032
+ 1043 758
= 2293 1043
+ 1170 1452
= 2295 2130
imp 2294 2296
imp 855 2297
+ 1057 776
= 2299 8
+ 1178 1460
= 2301 784
imp 2300 2302
imp 855 2303
all 2304
+ 1072 795
= 2306 8
+ 1187 1469
= 2308 372
imp 2307 2309
imp 874 2310
all 2311
all 2312
spec 1204 744 1205
spec 2313 57 2314
spec 2305 1032 2315
spec 2298 20 2316
mp 855 2317 923
+ 1211 971
= 2319 1211
imp 1110 2320
imp 752 2321
= 2319 784
imp 1733 2323
imp 752 2324
all 2325
= 2319 372
imp 1733 2327
imp 789 2328
all 2329
all 2330
spec 1235 1 1236
spec 2331 57 2332
spec 2326 1 2333
spec 2322 113 2334
mp 752 2335 850
mp 1110 2336 1164
mp 2292 2318 2337
mp 2252 2290 2338
mp 2206 2250 2339
= 668 2203
+ 731 2207
= 660 2342
+ 2342 0
= 661 2344
imp 1014 2345
imp 2343 2346
= 682 8
= 683 11
imp 1768 2349
imp 2348 2350
all 2351
= 704 8
+ 704 20
= 2354 11
imp 281 2355
imp 2353 2356
all 2357
all 2358
spec 351 668 593
spec 2359 20 2360
spec 2352 2203 2361
spec 2347 1595 2362
= 660 0
+ 61 746
+ 2365 1035
+ 746 1034
= 2367 2202
+ 760 1045
= 2369 2207
+ 61 760
+ 2371 1051
= 2372 2210
imp 2370 2373
imp 752 2374
+ 778 1059
= 2376 8
+ 61 778
+ 2378 1065
= 2379 784
imp 2377 2380
imp 752 2381
all 2382
+ 797 1074
= 2384 8
+ 61 797
+ 2386 1080
= 2387 372
imp 2385 2388
imp 789 2389
all 2390
all 2391
+ 771 1630
+ 2393 113
= 2394 8
+ 61 2393
+ 2396 815
= 2397 372
imp 2395 2398
imp 789 2399
all 2400
all 2401
all 2402
spec 831 746 844
spec 2403 1034 2404
spec 2392 57 2405
spec 2383 2202 2406
spec 2375 0 2407
mp 752 2408 850
+ 745 1033
= 2410 1033
+ 759 1044
= 2412 1044
+ 859 1113
= 2414 2255
imp 2413 2415
imp 752 2416
+ 777 1058
= 2418 8
+ 868 1121
= 2420 784
imp 2419 2421
imp 752 2422
all 2423
+ 796 1073
= 2425 8
+ 878 1132
= 2427 372
imp 2426 2428
imp 789 2429
all 2430
all 2431
+ 61 1630
+ 2433 815
= 2434 372
imp 1675 2435
imp 789 2436
all 2437
all 2438
all 2439
spec 831 745 844
spec 2440 1033 2441
spec 2432 57 2442
spec 2424 1033 2443
spec 2417 8 2444
mp 752 2445 850
+ 744 1032
= 2447 1032
+ 758 1043
= 2449 1043
+ 930 1170
= 2451 1170
imp 2450 2452
imp 1110 2453
+ 776 1057
= 2455 8
+ 938 1178
= 2457 1124
imp 2456 2458
imp 1110 2459
all 2460
+ 795 1072
= 2462 8
+ 947 1187
= 2464 372
imp 2463 2465
imp 1129 2466
all 2467
all 2468
+ 1715 815
= 2470 372
imp 1714 2471
imp 1129 2472
all 2473
all 2474
all 2475
spec 1157 744 1158
spec 2476 1032 2477
spec 2469 1 2478
spec 2461 1032 2479
spec 2454 20 2480
mp 1110 2481 1164
+ 971 1211
= 2483 1211
imp 1110 2484
imp 855 2485
= 2483 784
imp 1733 2487
imp 855 2488
all 2489
= 2483 372
imp 1733 2491
imp 874 2492
all 2493
all 2494
+ 971 888
= 2496 372
imp 1228 2497
imp 874 2498
all 2499
all 2500
all 2501
spec 904 1 917
spec 2502 1 2503
spec 2495 57 2504
spec 2490 1 2505
spec 2486 113 2506
mp 855 2507 923
mp 1110 2508 1164
mp 2448 2482 2509
mp 2411 2446 2510
mp 2368 2409 2511
= 11 2365
+ 731 760
= 21 2514
+ 2514 0
= 660 2516
imp 1768 2517
imp 2515 2518
= 345 8
= 237 0
= 682 11
imp 2521 2522
imp 2520 2523
all 2524
+ 365 20
= 2526 11
imp 281 2527
imp 366 2528
all 2529
all 2530
spec 351 11 593
spec 2531 113 2532
spec 2525 2365 2533
spec 2519 1035 2534
= 21 0
+ 747 1594
+ 746 1593
= 2538 746
+ 760 1599
= 2540 760
+ 765 1602
= 2542 2371
imp 2541 2543
imp 855 2544
+ 778 1608
= 2546 8
+ 782 1611
= 2548 784
imp 2547 2549
imp 855 2550
all 2551
+ 797 1618
= 2553 8
+ 801 1621
= 2555 372
imp 2554 2556
imp 874 2557
all 2558
all 2559
+ 54 2393
+ 2561 888
= 2562 372
imp 2395 2563
imp 874 2564
all 2565
all 2566
all 2567
spec 904 746 917
spec 2568 1593 2569
spec 2560 57 2570
spec 2552 746 2571
spec 2545 0 2572
mp 855 2573 923
+ 745 745
= 2575 745
+ 759 759
= 2577 759
+ 859 1652
= 2579 859
imp 2578 2580
imp 752 2581
+ 777 777
= 2583 8
+ 868 1659
= 2585 784
imp 2584 2586
imp 752 2587
all 2588
+ 796 796
= 2590 8
+ 878 1667
= 2592 372
imp 2591 2593
imp 789 2594
all 2595
all 2596
spec 2440 745 2441
spec 2597 57 2598
spec 2589 745 2599
spec 2582 8 2600
mp 752 2601 850
+ 930 930
= 2603 930
imp 1693 2604
imp 1110 2605
+ 938 938
= 2607 1124
imp 1699 2608
imp 1110 2609
all 2610
+ 947 947
= 2612 372
imp 1706 2613
imp 1129 2614
all 2615
all 2616
spec 2476 744 2477
spec 2617 1 2618
spec 2611 744 2619
spec 2606 20 2620
mp 1110 2621 1164
mp 1691 2622 1756
mp 2576 2602 2623
mp 2539 2574 2624
= 20 1893
+ 1893 0
= 21 2627
imp 105 2628
imp 2626 2629
= 128 8
= 134 11
imp 281 2632
imp 2631 2633
all 2634
all 2635
spec 351 8 593
spec 2636 0 2637
spec 349 747 2638
spec 2630 1594 2639
mp 1005 2640 1928
mp 1761 2641 1832
subst 2536 2537 2365 2625 2642
mp 2513 2535 2643
mp 1247 2644 1329
subst 2364 2366 2203 2512 2645
mp 2341 2363 2646
mp 1760 2647 1883
subst 2188 2204 2048 2340 2648
mp 2187 2201 2649
subst 2045 2049 737 2186 2650
spec 353 669 593
subst 2042 2043 737 2651 2652
mp 2017 2041 2653
= 1 1593
= 1 1550
imp 2020 2656
spec 359 1 1553
spec 2657 1593 2658
= 1 745
= 1 356
imp 2020 2661
spec 1562 1 1563
spec 2662 745 2663
= 1 744
= 1 1559
imp 2020 2666
spec 1572 1 1573
spec 2667 744 2668
= 1 1
= 1 1569
imp 2020 2671
spec 1582 1 1583
spec 2672 1 2673
refl 1
law 2675
mp 2670 2674 2676
mp 2665 2669 2677
mp 2660 2664 2678
mp 2655 2659 2679
mp 2016 2654 2680
subst 730 1935 737 2015 2681
subst 730 737 721 1933 2682
mp 727 728 2683
intro 2684
mp 681 725 2685
+ 671 0
= 2687 660
imp 2688 95
all 2689
imp 2690 95
+ 687 0
= 2692 682
imp 2693 95
all 2694
imp 2695 95
+ 682 8
= 693 2697
imp 2698 95
all 2699
imp 2700 95
imp 122 2701
imp 2696 2702
+ 1019 0
= 2704 704
imp 2705 95
all 2706
imp 2707 95
+ 1021 0
+ 704 8
= 2709 2710
imp 2711 95
all 2712
imp 2713 95
imp 109 2714
imp 2708 2715
all 2716
+ 128 362
s 2718
+ 598 2719
+ 2720 0
= 2721 113
imp 2722 95
all 2723
imp 2724 95
+ 2720 20
+ 2726 0
= 2727 136
imp 2728 95
all 2729
imp 2730 95
imp 109 2731
imp 2725 2732
all 2733
all 2734
spec 145 720 593
spec 2735 668 2736
spec 2717 8 2737
spec 2703 20 2738
= 129 21
imp 2740 95
all 2741
imp 2742 95
= 545 345
imp 2744 95
all 2745
imp 2746 95
+ 686 0
= 2748 8
imp 2749 95
all 2750
imp 2751 95
+ 345 8
= 2692 2753
imp 2754 95
all 2755
imp 2756 95
imp 2752 2757
imp 2747 2758
= 534 365
imp 2760 95
all 2761
imp 2762 95
+ 1262 0
+ 365 8
= 2764 2765
imp 2766 95
all 2767
imp 2768 95
imp 109 2769
imp 2763 2770
all 2771
+ 598 0
= 2773 113
imp 2774 95
all 2775
imp 2776 95
+ 598 20
+ 2778 0
= 2779 136
imp 2780 95
all 2781
imp 2782 95
imp 109 2783
imp 2777 2784
all 2785
all 2786
spec 145 113 593
spec 2787 11 2788
spec 2772 719 2789
spec 2759 113 2790
= 113 11
= 545 8
imp 2793 95
all 2794
imp 2795 95
imp 1768 2796
spec 111 113 593
spec 2797 11 2798
= 0 21
refl 11
law 2801
subst 2800 11 113 593 2802
mp 2792 2799 2803
mp 2743 2791 2804
mp 649 2805 593
mp 2691 2739 2806
mp 211 2807 593
mp 677 2686 2808
mp 667 670 2809
intro 2810
mp 655 659 2811
intro 2812
intro 2813
gen 2814
gen 2815
gen 2816
gen 2817
spec 654 237 2818
spec 645 128 2819
spec 628 113 2820
spec 610 20 2821
mp 532 2822 593
mp 579 2823 593
intro 2824
= 2773 8
imp 2826 95
all 2827
imp 2828 95
imp 2829 95
= 10 598
imp 2831 95
all 2832
imp 2833 95
imp 2830 2834
spec 233 237 593
spec 2835 546 2836
mp 594 2837 593
mp 579 2825 2838
mp 586 593 2839
intro 2840
= 129 598
imp 2842 95
all 2843
imp 2844 95
= 604 113
imp 2846 95
all 2847
imp 2848 95
imp 281 608
imp 541 2850
imp 2849 2851
imp 2845 2852
= 545 615
imp 2854 95
all 2855
imp 2856 95
= 2773 2718
= 621 362
imp 2859 95
all 2860
imp 2861 95
imp 105 2862
imp 2858 2863
imp 625 2864
imp 2857 2865
all 2866
= 114 633
imp 2868 95
all 2869
imp 2870 95
s 615
+ 2872 0
= 2873 20
imp 2874 95
all 2875
imp 2876 95
+ 615 0
+ 20 598
= 2878 2879
= 2873 598
imp 2881 95
all 2882
imp 2883 95
imp 105 2884
imp 2880 2885
imp 2877 2886
imp 2871 2887
all 2888
all 2889
v n10
= 114 2891
imp 2892 95
all 2893
imp 2894 95
s 633
+ 2896 0
= 2897 20
imp 2898 95
all 2899
imp 2900 95
+ 633 0
+ 20 615
= 2902 2903
= 2897 128
imp 2905 95
all 2906
imp 2907 95
imp 105 2908
imp 2904 2909
imp 2901 2910
imp 2895 2911
all 2912
all 2913
all 2914
v n11
= 114 2916
imp 2917 95
all 2918
imp 2919 95
+ 2891 0
= 2921 546
imp 105 586
imp 2922 2923
imp 590 2924
imp 2920 2925
all 2926
all 2927
all 2928
all 2929
imp 547 2923
imp 590 2931
imp 567 2932
all 2933
all 2934
all 2935
all 2936
all 2937
= 129 237
imp 2939 95
all 2940
imp 2941 95
imp 2942 95
imp 2796 95
imp 2944 273
spec 233 113 593
spec 2945 128 2946
+ 1262 540
+ 2948 8
s 2949
+ 2950 0
= 2951 2949
imp 2952 95
all 2953
imp 2954 95
+ 237 8
+ 2956 546
+ 2957 0
spec 173 2958 593
+ 113 238
+ 362 8
+ 2960 2961
+ 2962 20
+ 2963 0
= 2964 2949
imp 2965 95
all 2966
imp 2967 95
= 2951 2963
imp 2969 95
all 2970
imp 2971 95
+ 598 113
+ 2973 2718
+ 2974 20
s 2975
+ 2976 0
+ 128 603
+ 2978 2778
+ 2979 113
= 2977 2980
imp 2981 95
all 2982
imp 2983 95
+ 2980 0
= 2985 8
imp 2986 95
all 2987
imp 2988 95
= 2977 8
imp 2990 95
all 2991
imp 2992 95
imp 2989 2993
imp 2984 2994
+ 615 128
+ 237 598
+ 2996 2997
+ 2998 113
s 2999
+ 3000 0
= 3001 20
imp 3002 95
all 3003
imp 3004 95
= 3001 8
imp 3006 95
all 3007
imp 3008 95
imp 109 3009
imp 3005 3010
all 3011
+ 20 235
+ 3013 545
+ 3014 8
s 2958
spec 126 3016 593
spec 3012 3015 3017
spec 2995 2958 3018
+ 3016 1
= 3020 3015
spec 2970 1 593
+ 2950 1
= 3023 0
+ 732 774
+ 731 3025
+ 61 3026
= 0 2963
= 2963 0
+ 740 3025
+ 61 3030
+ 355 1608
+ 731 3032
+ 54 3033
+ 3031 3034
+ 3030 3033
= 3036 3026
+ 733 793
+ 355 3038
+ 743 1618
+ 732 3040
+ 3039 3041
+ 732 3038
= 3042 3043
+ 61 3039
+ 54 3041
+ 3045 3046
+ 61 3043
= 3047 3048
imp 3044 3049
imp 752 3050
+ 753 811
+ 743 3052
+ 757 1631
+ 733 3054
+ 3053 3055
= 3056 8
+ 61 3053
+ 54 3055
+ 3058 3059
= 3060 784
imp 3057 3061
imp 752 3062
all 3063
* 57 615
+ 3065 57
+ 808 3066
+ 794 3067
+ 771 3068
+ 757 3069
* 1 615
+ 3071 1
+ 1382 3072
+ 794 3073
+ 775 3074
+ 753 3075
+ 3070 3076
= 3077 8
+ 61 3070
+ 54 3076
+ 3079 3080
= 3081 372
imp 3078 3082
imp 789 3083
all 3084
all 3085
* 57 633
+ 3087 57
+ 3065 3088
+ 1382 3089
+ 790 3090
+ 775 3091
+ 3092 113
= 3093 8
+ 61 3092
+ 3095 815
= 3096 372
imp 3094 3097
imp 789 3098
all 3099
all 3100
all 3101
spec 831 3030 844
spec 3102 3033 3103
spec 3086 57 3104
spec 3064 3026 3105
spec 3051 0 3106
mp 752 3107 850
+ 3025 3032
= 3109 3025
+ 3038 3040
= 3111 3038
+ 54 3038
+ 61 3040
+ 3113 3114
+ 61 3038
= 3115 3116
imp 3112 3117
imp 855 3118
+ 3052 3054
= 3120 8
+ 54 3052
+ 61 3054
+ 3122 3123
= 3124 784
imp 3121 3125
imp 855 3126
all 3127
+ 3069 3075
= 3129 8
+ 54 3069
+ 61 3075
+ 3131 3132
= 3133 372
imp 3130 3134
imp 874 3135
all 3136
all 3137
+ 3091 113
= 3139 8
+ 54 3091
+ 3141 888
= 3142 372
imp 3140 3143
imp 874 3144
all 3145
all 3146
all 3147
spec 904 3025 917
spec 3148 3032 3149
spec 3138 57 3150
spec 3128 3025 3151
spec 3119 8 3152
mp 855 3153 923
+ 774 1608
= 3155 774
+ 793 1618
= 3157 793
+ 800 1959
= 3159 800
imp 3158 3160
imp 752 3161
+ 811 1631
= 3163 8
+ 54 1631
+ 814 3165
= 3166 784
imp 3164 3167
imp 752 3168
all 3169
+ 3068 3074
= 3171 8
+ 61 3068
+ 54 3074
+ 3173 3174
= 3175 372
imp 3172 3176
imp 789 3177
all 3178
all 3179
+ 3090 113
= 3181 8
+ 61 3090
+ 3183 815
= 3184 372
imp 3182 3185
imp 789 3186
all 3187
all 3188
all 3189
spec 831 774 844
spec 3190 1608 3191
spec 3180 57 3192
spec 3170 774 3193
spec 3162 20 3194
mp 752 3195 850
= 865 773
= 875 792
+ 877 1667
= 3199 877
imp 3198 3200
imp 1110 3201
+ 810 1630
= 3203 8
+ 887 1676
= 3205 1124
imp 3204 3206
imp 1110 3207
all 3208
+ 3067 3073
= 3210 8
+ 54 3067
+ 54 3073
+ 3212 3213
= 3214 372
imp 3211 3215
imp 1129 3216
all 3217
all 3218
+ 3089 113
= 3220 8
+ 54 3089
+ 3222 815
= 3223 372
imp 3221 3224
imp 1129 3225
all 3226
all 3227
all 3228
spec 1157 773 1158
spec 3229 777 3230
spec 3219 1 3231
spec 3209 773 3232
spec 3202 113 3233
mp 1110 3234 1164
= 935 772
= 944 791
= 948 946
imp 3237 3238
imp 752 3239
+ 809 1629
= 3241 8
+ 956 1715
= 3243 784
imp 3242 3244
imp 752 3245
all 3246
+ 3066 3072
= 3248 8
+ 61 3066
+ 54 3072
+ 3250 3251
= 3252 372
imp 3249 3253
imp 789 3254
all 3255
all 3256
+ 3088 113
= 3258 8
+ 61 3088
+ 3260 815
= 3261 372
imp 3259 3262
imp 789 3263
all 3264
all 3265
all 3266
spec 831 772 844
spec 3267 776 3268
spec 3257 57 3269
spec 3247 772 3270
spec 3240 128 3271
mp 752 3272 850
spec 975 237 998
mp 752 3274 850
mp 752 3275 850
mp 3236 3273 3276
mp 3197 3235 3277
mp 3156 3196 3278
mp 3110 3154 3279
mp 3037 3108 3280
= 8 3034
= 3014 3031
+ 731 3039
= 2962 3284
+ 3284 0
= 2963 3286
imp 281 3287
imp 3285 3288
= 2979 8
= 2980 11
imp 1014 3291
imp 3290 3292
all 3293
+ 237 620
+ 615 113
+ 3295 3296
= 3297 8
+ 3297 20
= 3299 11
imp 281 3300
imp 3298 3301
all 3302
all 3303
spec 351 3014 593
spec 3304 8 3305
spec 3294 3031 3306
spec 3289 3034 3307
= 2962 0
+ 732 1062
+ 740 3310
+ 54 3311
+ 355 1059
+ 740 3313
+ 61 3314
+ 3312 3315
+ 3311 3314
= 3317 3030
+ 733 1077
+ 355 3319
+ 743 1074
+ 355 3321
+ 3320 3322
= 3323 3039
+ 54 3320
+ 61 3322
+ 3325 3326
= 3327 3045
imp 3324 3328
imp 855 3329
+ 790 1383
+ 775 3331
+ 753 3332
+ 743 3333
+ 757 1090
+ 743 3335
+ 3334 3336
= 3337 8
+ 54 3334
+ 61 3336
+ 3339 3340
= 3341 784
imp 3338 3342
imp 855 3343
all 3344
+ 3071 57
+ 808 3346
+ 794 3347
+ 771 3348
+ 757 3349
+ 3065 1
+ 1382 3351
+ 794 3352
+ 775 3353
+ 757 3354
+ 3350 3355
= 3356 8
+ 54 3350
+ 61 3355
+ 3358 3359
= 3360 372
imp 3357 3361
imp 874 3362
all 3363
all 3364
* 1 633
+ 3366 57
+ 3065 3367
+ 1382 3368
+ 790 3369
+ 775 3370
+ 3371 113
= 3372 8
+ 54 3371
+ 3374 888
= 3375 372
imp 3373 3376
imp 874 3377
all 3378
all 3379
all 3380
spec 904 3311 917
spec 3381 3314 3382
spec 3365 57 3383
spec 3345 3030 3384
spec 3330 0 3385
mp 855 3386 923
+ 3310 3313
= 3388 3025
+ 3319 3321
= 3390 3038
+ 54 3319
+ 54 3321
+ 3392 3393
= 3394 3113
imp 3391 3395
imp 1110 3396
+ 3333 3335
= 3398 8
+ 54 3333
+ 54 3335
+ 3400 3401
= 3402 1124
imp 3399 3403
imp 1110 3404
all 3405
+ 3349 3354
= 3407 8
+ 54 3349
+ 54 3354
+ 3409 3410
= 3411 372
imp 3408 3412
imp 1129 3413
all 3414
all 3415
+ 3370 113
= 3417 8
+ 54 3370
+ 3419 815
= 3420 372
imp 3418 3421
imp 1129 3422
all 3423
all 3424
all 3425
spec 1157 3310 1158
spec 3426 3313 3427
spec 3416 1 3428
spec 3406 3025 3429
spec 3397 8 3430
mp 1110 3431 1164
+ 1062 1059
= 3433 774
+ 1077 1074
= 3435 793
+ 1081 1080
= 3437 800
imp 3436 3438
imp 752 3439
+ 3332 1090
= 3441 8
+ 61 3332
+ 3443 1093
= 3444 784
imp 3442 3445
imp 752 3446
all 3447
+ 3348 3353
= 3449 8
+ 61 3348
+ 54 3353
+ 3451 3452
= 3453 372
imp 3450 3454
imp 789 3455
all 3456
all 3457
+ 3369 113
= 3459 8
+ 61 3369
+ 3461 815
= 3462 372
imp 3460 3463
imp 789 3464
all 3465
all 3466
all 3467
spec 831 1062 844
spec 3468 1059 3469
spec 3458 57 3470
spec 3448 774 3471
spec 3440 20 3472
mp 752 3473 850
+ 1061 1058
= 3475 773
+ 1076 1073
= 3477 792
+ 1133 1132
= 3479 877
imp 3478 3480
imp 1110 3481
+ 3331 1089
= 3483 8
+ 54 3331
+ 3485 1142
= 3486 1124
imp 3484 3487
imp 1110 3488
all 3489
+ 3347 3352
= 3491 8
+ 54 3347
+ 54 3352
+ 3493 3494
= 3495 372
imp 3492 3496
imp 1129 3497
all 3498
all 3499
+ 3368 113
= 3501 8
+ 54 3368
+ 3503 815
= 3504 372
imp 3502 3505
imp 1129 3506
all 3507
all 3508
all 3509
spec 1157 1061 1158
spec 3510 1058 3511
spec 3500 1 3512
spec 3490 773 3513
spec 3482 113 3514
mp 1110 3515 1164
= 2135 772
= 2143 791
+ 1188 1187
= 3519 946
imp 3518 3520
imp 752 3521
+ 1383 1088
= 3523 8
+ 61 1383
+ 3525 1197
= 3526 784
imp 3524 3527
imp 752 3528
all 3529
+ 3346 3351
= 3531 8
+ 61 3346
+ 54 3351
+ 3533 3534
= 3535 372
imp 3532 3536
imp 789 3537
all 3538
all 3539
+ 3367 113
= 3541 8
+ 61 3367
+ 3543 815
= 3544 372
imp 3542 3545
imp 789 3546
all 3547
all 3548
all 3549
spec 831 1060 844
spec 3550 1057 3551
spec 3540 57 3552
spec 3530 772 3553
spec 3522 128 3554
mp 752 3555 850
spec 2160 237 2180
mp 855 3557 923
mp 752 3558 850
mp 3517 3556 3559
mp 3476 3516 3560
mp 3434 3474 3561
mp 3389 3432 3562
mp 3318 3387 3563
= 545 3315
= 3013 3312
+ 740 3320
= 2960 3567
= 2961 0
+ 3567 0
= 2962 3570
imp 3569 3571
imp 3568 3572
= 2978 8
= 2778 0
= 2979 11
imp 3575 3576
imp 3574 3577
all 3578
= 3295 8
+ 3295 20
= 3581 11
imp 281 3582
imp 3580 3583
all 3584
all 3585
spec 351 3013 593
spec 3586 545 3587
spec 3579 3312 3588
spec 3573 3315 3589
= 2960 0
+ 732 1608
+ 740 3592
+ 54 3593
+ 355 1062
+ 740 3595
+ 54 3596
+ 3594 3597
+ 3593 3596
= 3599 3311
+ 733 1618
+ 355 3601
+ 743 1077
+ 355 3603
+ 3602 3604
= 3605 3320
+ 54 3602
+ 54 3604
+ 3607 3608
= 3609 3325
imp 3606 3610
imp 1110 3611
+ 753 1631
+ 743 3613
+ 757 3332
+ 743 3615
+ 3614 3616
= 3617 8
+ 54 3614
+ 54 3616
+ 3619 3620
= 3621 1124
imp 3618 3622
imp 1110 3623
all 3624
+ 771 3074
+ 757 3626
+ 775 3348
+ 757 3628
+ 3627 3629
= 3630 8
+ 54 3627
+ 54 3629
+ 3632 3633
= 3634 372
imp 3631 3635
imp 1129 3636
all 3637
all 3638
+ 3366 1
+ 3071 3640
+ 1382 3641
+ 790 3642
+ 775 3643
+ 3644 113
= 3645 8
+ 54 3644
+ 3647 815
= 3648 372
imp 3646 3649
imp 1129 3650
all 3651
all 3652
all 3653
spec 1157 3593 1158
spec 3654 3596 3655
spec 3639 1 3656
spec 3625 3311 3657
spec 3612 0 3658
mp 1110 3659 1164
+ 3592 3595
= 3661 3310
+ 3601 3603
= 3663 3319
+ 54 3601
+ 54 3603
+ 3665 3666
= 3667 3392
imp 3664 3668
imp 1110 3669
+ 3613 3615
= 3671 8
+ 54 3613
+ 54 3615
+ 3673 3674
= 3675 1124
imp 3672 3676
imp 1110 3677
all 3678
+ 3626 3628
= 3680 8
+ 54 3626
+ 54 3628
+ 3682 3683
= 3684 372
imp 3681 3685
imp 1129 3686
all 3687
all 3688
+ 3643 113
= 3690 8
+ 54 3643
+ 3692 815
= 3693 372
imp 3691 3694
imp 1129 3695
all 3696
all 3697
all 3698
spec 1157 3592 1158
spec 3699 3595 3700
spec 3689 1 3701
spec 3679 3310 3702
spec 3670 8 3703
mp 1110 3704 1164
+ 1608 1062
= 3706 1062
+ 1618 1077
= 3708 1077
+ 54 1077
+ 1621 3710
= 3711 1081
imp 3709 3712
imp 752 3713
+ 1631 3332
= 3715 8
+ 54 3332
+ 1634 3717
= 3718 784
imp 3716 3719
imp 752 3720
all 3721
+ 3074 3348
= 3723 8
+ 61 3074
+ 54 3348
+ 3725 3726
= 3727 372
imp 3724 3728
imp 789 3729
all 3730
all 3731
+ 3642 113
= 3733 8
+ 61 3642
+ 3735 815
= 3736 372
imp 3734 3737
imp 789 3738
all 3739
all 3740
all 3741
spec 831 1608 844
spec 3742 1062 3743
spec 3732 57 3744
spec 3722 1062 3745
spec 3714 20 3746
mp 752 3747 850
+ 777 1061
= 3749 1061
+ 796 1076
= 3751 1076
+ 1667 1133
= 3753 1133
imp 3752 3754
imp 1110 3755
+ 1630 3331
= 3757 8
+ 1676 3485
= 3759 1124
imp 3758 3760
imp 1110 3761
all 3762
+ 3073 3347
= 3764 8
+ 3213 3493
= 3766 372
imp 3765 3767
imp 1129 3768
all 3769
all 3770
+ 3641 113
= 3772 8
+ 54 3641
+ 3774 815
= 3775 372
imp 3773 3776
imp 1129 3777
all 3778
all 3779
all 3780
spec 1157 777 1158
spec 3781 1061 3782
spec 3771 1 3783
spec 3763 1061 3784
spec 3756 113 3785
mp 1110 3786 1164
+ 776 1060
= 3788 1060
+ 795 1075
= 3790 1075
+ 947 1188
= 3792 1188
imp 3791 3793
imp 855 3794
+ 1629 1383
= 3796 8
+ 1715 3525
= 3798 784
imp 3797 3799
imp 855 3800
all 3801
+ 3072 3346
= 3803 8
+ 3251 3533
= 3805 372
imp 3804 3806
imp 874 3807
all 3808
all 3809
+ 3640 113
= 3811 8
+ 54 3640
+ 3813 888
= 3814 372
imp 3812 3815
imp 874 3816
all 3817
all 3818
all 3819
spec 904 776 917
spec 3820 1060 3821
spec 3810 57 3822
spec 3802 1060 3823
spec 3795 128 3824
mp 855 3825 923
+ 971 1212
= 3827 1212
imp 855 3828
imp 1110 3829
= 3827 1124
imp 1217 3831
imp 1110 3832
all 3833
= 3827 372
imp 1217 3835
imp 1129 3836
all 3837
all 3838
spec 1749 57 1750
spec 3839 1 3840
spec 3834 57 3841
spec 3830 237 3842
mp 1110 3843 1164
mp 855 3844 923
mp 3789 3826 3845
mp 3750 3787 3846
mp 3707 3748 3847
mp 3662 3705 3848
mp 3600 3660 3849
= 235 3597
= 20 3594
+ 740 3602
= 113 3853
= 238 0
+ 3853 0
= 2960 3856
imp 3855 3857
imp 3854 3858
= 603 0
= 2978 11
imp 3860 3861
imp 2631 3862
all 3863
+ 237 20
= 3865 11
imp 281 3866
imp 1255 3867
all 3868
all 3869
spec 351 20 593
spec 3870 235 3871
spec 3864 3594 3872
spec 3859 3597 3873
= 0 3853
= 3853 0
+ 1 3593
+ 1 3602
= 3878 5
= 3602 0
+ 1 3592
+ 1 3601
= 3882 5
= 3601 0
+ 20 1608
+ 113 1618
= 3886 114
= 1618 0
+ 1 777
+ 1 796
= 3890 5
= 796 0
+ 1 776
+ 1 795
= 3894 5
= 795 0
= 795 2
spec 55 237 593
refl 776
law 3899
subst 3897 775 1 3898 3900
subst 3896 1109 1 1786 3901
refl 3893
law 3903
subst 3895 776 1 3902 3904
+ 0 795
= 796 3906
spec 55 128 593
refl 777
law 3909
subst 3907 757 1 3908 3910
subst 3892 3893 1109 3905 3911
subst 3892 1109 1 1786 3912
refl 3889
law 3914
subst 3891 777 1 3913 3915
+ 0 796
= 1618 3917
refl 1608
law 3919
subst 3918 743 1 1796 3920
subst 3888 3889 1109 3916 3921
subst 3888 1109 1 1786 3922
refl 3885
law 3924
subst 3887 1608 1 3923 3925
+ 0 1618
= 3601 3927
refl 3592
law 3929
subst 3928 732 20 1857 3930
subst 3884 3885 1847 3926 3931
subst 3884 1847 20 1849 3932
refl 3881
law 3934
subst 3883 3592 20 3933 3935
+ 0 3601
= 3602 3937
refl 3593
law 3939
subst 3938 740 1 1312 3940
subst 3880 3881 1837 3936 3941
subst 3880 1837 20 1838 3942
refl 3877
law 3944
subst 3879 3593 20 3943 3945
+ 0 3602
= 3853 3947
refl 3594
law 3949
subst 3948 54 1 1323 3950
subst 3876 3877 1837 3946 3951
subst 3876 1837 20 1838 3952
subst 3875 3594 20 3953 3950
mp 3852 3874 3954
+ 57 128
= 832 0
+ 355 1356
+ 740 3958
+ 54 3959
+ 355 1358
+ 740 3961
+ 54 3962
+ 3960 3963
+ 3959 3962
= 3965 3596
+ 743 1369
+ 355 3967
+ 743 1371
+ 355 3969
+ 3968 3970
= 3971 3604
+ 54 3968
+ 54 3970
+ 3973 3974
= 3975 3608
imp 3972 3976
imp 1110 3977
+ 757 1385
+ 743 3979
+ 790 1629
+ 775 3981
+ 757 3982
+ 743 3983
+ 3980 3984
= 3985 8
+ 54 3980
+ 54 3984
+ 3987 3988
= 3989 1124
imp 3986 3990
imp 1110 3991
all 3992
+ 1382 3346
+ 794 3994
+ 775 3995
+ 757 3996
+ 808 3072
+ 794 3998
+ 775 3999
+ 757 4000
+ 3997 4001
= 4002 8
+ 54 3997
+ 54 4001
+ 4004 4005
= 4006 372
imp 4003 4007
imp 1129 4008
all 4009
all 4010
+ 3071 3367
+ 1382 4012
+ 794 4013
+ 775 4014
+ 4015 113
= 4016 8
+ 54 4015
+ 4018 815
= 4019 372
imp 4017 4020
imp 1129 4021
all 4022
all 4023
all 4024
spec 1157 3959 1158
spec 4025 3962 4026
spec 4011 1 4027
spec 3993 3596 4028
spec 3978 0 4029
mp 1110 4030 1164
+ 3958 3961
= 4032 3595
+ 3967 3969
= 4034 3603
+ 54 3967
+ 54 3969
+ 4036 4037
= 4038 3666
imp 4035 4039
imp 1110 4040
+ 3979 3983
= 4042 8
+ 54 3979
+ 54 3983
+ 4044 4045
= 4046 1124
imp 4043 4047
imp 1110 4048
all 4049
+ 3996 4000
= 4051 8
+ 54 3996
+ 54 4000
+ 4053 4054
= 4055 372
imp 4052 4056
imp 1129 4057
all 4058
all 4059
+ 4014 113
= 4061 8
+ 54 4014
+ 4063 815
= 4064 372
imp 4062 4065
imp 1129 4066
all 4067
all 4068
all 4069
spec 1157 3958 1158
spec 4070 3961 4071
spec 4060 1 4072
spec 4050 3595 4073
spec 4041 8 4074
mp 1110 4075 1164
= 1359 1062
= 1372 1077
+ 1374 1622
= 4079 3710
imp 4078 4080
imp 1110 4081
+ 1385 3982
= 4083 8
+ 54 3982
+ 1388 4085
= 4086 1124
imp 4084 4087
imp 1110 4088
all 4089
+ 3995 3999
= 4091 8
+ 54 3995
+ 54 3999
+ 4093 4094
= 4095 372
imp 4092 4096
imp 1129 4097
all 4098
all 4099
+ 4013 113
= 4101 8
+ 54 4013
+ 4103 815
= 4104 372
imp 4102 4105
imp 1129 4106
all 4107
all 4108
all 4109
spec 1157 1356 1158
spec 4110 1358 4111
spec 4100 1 4112
spec 4090 1062 4113
spec 4082 20 4114
mp 1110 4115 1164
= 1412 1061
= 1421 1076
= 1425 1133
imp 4118 4119
imp 1110 4120
+ 1384 3981
= 4122 8
+ 54 3981
+ 1433 4124
= 4125 1124
imp 4123 4126
imp 1110 4127
all 4128
+ 3994 3998
= 4130 8
+ 54 3994
+ 54 3998
+ 4132 4133
= 4134 372
imp 4131 4135
imp 1129 4136
all 4137
all 4138
+ 4012 113
= 4140 8
+ 54 4012
+ 4142 815
= 4143 372
imp 4141 4144
imp 1129 4145
all 4146
all 4147
all 4148
spec 1157 1355 1158
spec 4149 1357 4150
spec 4139 1 4151
spec 4129 1061 4152
spec 4121 113 4153
mp 1110 4154 1164
= 1457 1060
= 1466 1075
= 1470 1188
imp 4157 4158
imp 855 4159
+ 1383 1629
= 4161 8
+ 61 1629
+ 1478 4163
= 4164 784
imp 4162 4165
imp 855 4166
all 4167
+ 3346 3072
= 4169 8
+ 54 3346
+ 61 3072
+ 4171 4172
= 4173 372
imp 4170 4174
imp 874 4175
all 4176
all 4177
+ 54 3367
+ 4179 888
= 4180 372
imp 3542 4181
imp 874 4182
all 4183
all 4184
all 4185
spec 904 1060 917
spec 4186 776 4187
spec 4178 57 4188
spec 4168 1060 4189
spec 4160 128 4190
mp 855 4191 923
spec 1495 237 1515
mp 1110 4193 1164
mp 752 4194 850
mp 4156 4192 4195
mp 4117 4155 4196
mp 4077 4116 4197
mp 4033 4076 4198
mp 3966 4031 4199
= 128 3963
= 57 3960
+ 740 3968
= 57 4203
+ 4203 0
= 832 4205
imp 2521 4206
imp 4204 4207
= 362 0
+ 57 362
= 4210 11
imp 4209 4211
imp 1531 4212
all 4213
spec 1543 128 1544
spec 4214 3960 4215
spec 4208 3963 4216
= 57 3959
spec 1552 3959 1554
= 57 3958
spec 1558 3958 1564
= 57 1356
spec 1568 1356 1574
= 57 1355
spec 1578 1355 1584
= 57 1060
= 57 1579
imp 1549 4227
+ 794 0
= 8 4229
imp 105 4230
all 4231
spec 360 128 593
spec 4232 57 4233
spec 4228 1060 4234
= 57 4229
imp 1549 4236
+ 1382 0
= 8 4238
imp 105 4239
all 4240
spec 360 237 593
spec 4241 57 4242
spec 4237 57 4243
mp 1576 4244 1587
mp 4226 4235 4245
mp 4224 4225 4246
mp 4222 4223 4247
mp 4220 4221 4248
mp 4218 4219 4249
mp 4202 4217 4250
+ 740 3970
= 0 4252
= 4252 0
+ 1 128
spec 6 128 593
+ 1 3962
+ 1 3970
= 4258 5
= 3970 0
+ 1 3961
+ 1 3969
= 4262 5
= 3969 0
+ 1 1358
+ 1 1371
= 4266 5
= 1371 0
+ 1 1357
+ 1 1370
= 4270 5
= 1370 0
+ 128 1
add0 128
law 4274
+ 128 776
+ 237 795
= 4277 545
refl 4276
law 4279
subst 4278 776 1 3902 4280
= 1370 3906
spec 62 128 593
refl 1357
law 4284
subst 4282 753 128 4283 4285
subst 4272 4276 4273 4281 4286
subst 4272 4273 128 4275 4287
refl 4269
law 4289
subst 4271 1357 128 4288 4290
+ 0 1370
= 1371 4292
refl 1358
law 4294
subst 4293 743 1 1796 4295
subst 4268 4269 4255 4291 4296
subst 4268 4255 128 4256 4297
refl 4265
law 4299
subst 4267 1358 128 4298 4300
+ 0 1371
= 3969 4302
refl 3961
law 4304
subst 4303 355 1 1301 4305
subst 4264 4265 4255 4301 4306
subst 4264 4255 128 4256 4307
refl 4261
law 4309
subst 4263 3961 128 4308 4310
+ 0 3969
= 3970 4312
refl 3962
law 4314
subst 4313 740 1 1312 4315
subst 4260 4261 4255 4311 4316
subst 4260 4255 128 4256 4317
refl 4257
law 4319
subst 4259 3962 128 4318 4320
+ 0 3970
= 4252 4322
refl 3963
law 4324
subst 4323 54 1 1323 4325
subst 4254 4257 4255 4321 4326
subst 4254 4255 128 4256 4327
subst 4253 3963 128 4328 4325
mp 4201 4251 4329
subst 3957 3964 3597 4200 4330
spec 353 128 593
subst 3855 3956 3597 4331 4332
mp 3851 3955 4333
subst 3591 3598 3312 3850 4334
mp 3566 3590 4335
+ 54 3314
+ 740 3032
+ 61 4338
+ 4337 4339
+ 3314 4338
= 4341 3314
+ 355 3040
+ 3322 4343
= 4344 3322
+ 54 3322
+ 61 4343
+ 4346 4347
= 4348 3326
imp 4345 4349
imp 855 4350
+ 743 3054
+ 3336 4352
= 4353 8
+ 54 3336
+ 61 4352
+ 4355 4356
= 4357 784
imp 4354 4358
imp 855 4359
all 4360
+ 757 3075
+ 3355 4362
= 4363 8
+ 54 3355
+ 61 4362
+ 4365 4366
= 4367 372
imp 4364 4368
imp 874 4369
all 4370
all 4371
+ 3087 1
+ 3071 4373
+ 1382 4374
+ 794 4375
+ 775 4376
+ 4377 113
= 4378 8
+ 54 4377
+ 4380 888
= 4381 372
imp 4379 4382
imp 874 4383
all 4384
all 4385
all 4386
spec 904 3314 917
spec 4387 4338 4388
spec 4372 57 4389
spec 4361 3314 4390
spec 4351 0 4391
mp 855 4392 923
+ 3313 3032
= 4394 3313
+ 3321 3040
= 4396 3321
+ 54 3040
+ 3393 4398
= 4399 3393
imp 4397 4400
imp 1110 4401
+ 3335 3054
= 4403 8
+ 54 3054
+ 3401 4405
= 4406 1124
imp 4404 4407
imp 1110 4408
all 4409
+ 3354 3075
= 4411 8
+ 54 3075
+ 3410 4413
= 4414 372
imp 4412 4415
imp 1129 4416
all 4417
all 4418
+ 4376 113
= 4420 8
+ 54 4376
+ 4422 815
= 4423 372
imp 4421 4424
imp 1129 4425
all 4426
all 4427
all 4428
spec 1157 3313 1158
spec 4429 3032 4430
spec 4419 1 4431
spec 4410 3313 4432
spec 4402 8 4433
mp 1110 4434 1164
+ 1059 1608
= 4436 1059
+ 1074 1618
= 4438 1074
+ 1080 1959
= 4440 1080
imp 4439 4441
imp 1110 4442
+ 1090 1631
= 4444 8
+ 1093 3165
= 4446 1124
imp 4445 4447
imp 1110 4448
all 4449
+ 3353 3074
= 4451 8
+ 3452 3174
= 4453 372
imp 4452 4454
imp 1129 4455
all 4456
all 4457
+ 4375 113
= 4459 8
+ 54 4375
+ 4461 815
= 4462 372
imp 4460 4463
imp 1129 4464
all 4465
all 4466
all 4467
spec 1157 1059 1158
spec 4468 1608 4469
spec 4458 1 4470
spec 4450 1059 4471
spec 4443 20 4472
mp 1110 4473 1164
+ 1058 777
= 4475 1058
+ 1073 796
= 4477 1073
+ 1132 1667
= 4479 1132
imp 4478 4480
imp 1110 4481
+ 1089 1630
= 4483 8
+ 1142 1676
= 4485 1124
imp 4484 4486
imp 1110 4487
all 4488
+ 3352 3073
= 4490 8
+ 3494 3213
= 4492 372
imp 4491 4493
imp 1129 4494
all 4495
all 4496
+ 4374 113
= 4498 8
+ 54 4374
+ 4500 815
= 4501 372
imp 4499 4502
imp 1129 4503
all 4504
all 4505
all 4506
spec 1157 1058 1158
spec 4507 777 4508
spec 4497 1 4509
spec 4489 1058 4510
spec 4482 113 4511
mp 1110 4512 1164
= 2299 1057
= 2306 1072
+ 1187 947
= 4516 1187
imp 4515 4517
imp 1110 4518
+ 1088 1629
= 4520 8
+ 1197 1715
= 4522 1124
imp 4521 4523
imp 1110 4524
all 4525
+ 3351 3072
= 4527 8
+ 3534 3251
= 4529 372
imp 4528 4530
imp 1129 4531
all 4532
all 4533
+ 4373 113
= 4535 8
+ 54 4373
+ 4537 815
= 4538 372
imp 4536 4539
imp 1129 4540
all 4541
all 4542
all 4543
spec 1157 1057 1158
spec 4544 776 4545
spec 4534 1 4546
spec 4526 1057 4547
spec 4519 128 4548
mp 1110 4549 1164
spec 2322 237 2334
mp 752 4551 850
mp 1110 4552 1164
mp 4514 4550 4553
mp 4476 4513 4554
mp 4437 4474 4555
mp 4395 4435 4556
mp 4342 4393 4557
= 0 4339
= 237 4337
+ 740 3322
= 362 4561
+ 4561 0
= 2961 4563
imp 105 4564
imp 4562 4565
= 598 8
= 2778 11
imp 281 4568
imp 4567 4569
all 4570
= 615 8
+ 615 20
= 4573 11
imp 281 4574
imp 4572 4575
all 4576
all 4577
spec 351 237 593
spec 4578 0 4579
spec 4571 4337 4580
spec 4566 4339 4581
= 0 4561
= 4561 0
spec 6 237 593
+ 1 3314
+ 1 3322
= 4587 5
= 3322 0
+ 1 3313
+ 1 3321
= 4591 5
= 3321 0
+ 1 1059
+ 1 1074
= 4595 5
= 1074 0
+ 1 1058
+ 1 1073
= 4599 5
= 1073 0
+ 1 1057
+ 1 1072
= 4603 5
= 1072 0
+ 237 1
add0 237
law 4607
= 1072 2
spec 62 237 593
refl 1057
law 4611
subst 4609 771 237 4610 4612
subst 4605 4606 237 4608 4613
refl 4602
law 4615
subst 4604 1057 237 4614 4616
+ 0 1072
= 1073 4618
refl 1058
law 4620
subst 4619 757 1 3908 4621
subst 4601 4602 905 4617 4622
subst 4601 905 237 4585 4623
refl 4598
law 4625
subst 4600 1058 237 4624 4626
+ 0 1073
= 1074 4628
refl 1059
law 4630
subst 4629 743 1 1796 4631
subst 4597 4598 905 4627 4632
subst 4597 905 237 4585 4633
refl 4594
law 4635
subst 4596 1059 237 4634 4636
+ 0 1074
= 3321 4638
refl 3313
law 4640
subst 4639 355 1 1301 4641
subst 4593 4594 905 4637 4642
subst 4593 905 237 4585 4643
refl 4590
law 4645
subst 4592 3313 237 4644 4646
+ 0 3321
= 3322 4648
refl 3314
law 4650
subst 4649 740 1 1312 4651
subst 4589 4590 905 4647 4652
subst 4589 905 237 4585 4653
refl 4586
law 4655
subst 4588 3314 237 4654 4656
+ 0 3322
= 4561 4658
refl 4337
law 4660
subst 4659 54 1 1323 4661
subst 4584 4586 905 4657 4662
subst 4584 905 237 4585 4663
subst 4583 4337 237 4664 4661
mp 4560 4582 4665
+ 731 4343
= 0 4667
= 4667 0
+ 0 4338
+ 8 4343
= 4671 11
= 4343 0
+ 1 3032
+ 1 3040
= 4675 5
= 3040 0
+ 1 1608
+ 1 1618
= 4679 5
refl 4678
law 4681
subst 4680 1608 1 3923 4682
= 3040 3927
refl 3032
law 4685
subst 4684 355 1 1301 4686
subst 4677 4678 1109 4683 4687
subst 4677 1109 1 1786 4688
refl 4674
law 4690
subst 4676 3032 1 4689 4691
+ 0 3040
= 4343 4693
refl 4338
law 4695
subst 4694 740 1 1312 4696
subst 4673 4674 1109 4692 4697
subst 4673 1109 1 1786 4698
refl 4670
law 4700
subst 4672 4338 1 4699 4701
+ 0 4343
= 4667 4703
refl 4339
law 4705
subst 4704 61 0 1826 4706
subst 4669 4670 2 4702 4707
subst 4669 2 0 1780 4708
subst 4668 4339 0 4709 4706
mp 4559 4666 4710
subst 3569 4340 3315 4558 4711
mp 3565 4336 4712
subst 3309 3316 3031 3564 4713
mp 3283 3308 4714
+ 740 3041
= 0 4716
= 4716 0
+ 1 3033
+ 1 3041
= 4720 5
= 3041 0
+ 8 3032
+ 20 3040
= 4724 28
refl 4723
law 4726
subst 4725 3032 1 4689 4727
= 3041 4693
refl 3033
law 4730
subst 4729 731 8 1912 4731
subst 4722 4723 1902 4728 4732
subst 4722 1902 8 1904 4733
refl 4719
law 4735
subst 4721 3033 8 4734 4736
+ 0 3041
= 4716 4738
refl 3034
law 4740
subst 4739 54 1 1323 4741
subst 4718 4719 1896 4737 4742
subst 4718 1896 8 1897 4743
subst 4717 3034 8 4744 4741
mp 3282 4715 4745
subst 3029 3035 3027 3281 4746
refl 3015
law 4748
subst 3028 3015 3027 4747 4749
+ 54 4338
+ 3027 4751
+ 3026 4338
= 4753 3026
+ 3043 4343
= 4755 3043
+ 54 4343
+ 3048 4757
= 4758 3048
imp 4756 4759
imp 752 4760
+ 733 3052
+ 4762 4352
= 4763 8
+ 61 4762
+ 54 4352
+ 4765 4766
= 4767 784
imp 4764 4768
imp 752 4769
all 4770
+ 753 3069
+ 4772 4362
= 4773 8
+ 61 4772
+ 54 4362
+ 4775 4776
= 4777 372
imp 4774 4778
imp 789 4779
all 4780
all 4781
+ 771 3091
+ 4783 113
= 4784 8
+ 61 4783
+ 4786 815
= 4787 372
imp 4785 4788
imp 789 4789
all 4790
all 4791
all 4792
spec 831 3026 844
spec 4793 4338 4794
spec 4782 57 4795
spec 4771 3026 4796
spec 4761 0 4797
mp 752 4798 850
+ 3116 4398
= 4800 3116
imp 3112 4801
imp 752 4802
+ 61 3052
+ 4804 4405
= 4805 784
imp 3121 4806
imp 752 4807
all 4808
+ 61 3069
+ 4810 4413
= 4811 372
imp 3130 4812
imp 789 4813
all 4814
all 4815
+ 61 3091
+ 4817 815
= 4818 372
imp 3140 4819
imp 789 4820
all 4821
all 4822
all 4823
spec 831 3025 844
spec 4824 3032 4825
spec 4816 57 4826
spec 4809 3025 4827
spec 4803 8 4828
mp 752 4829 850
mp 3110 4830 3279
mp 4754 4799 4831
= 1 4751
= 3016 3027
+ 731 3043
= 2950 4835
+ 4835 0
= 3023 4837
imp 2020 4838
imp 4836 4839
= 2976 8
+ 2976 1
= 4842 11
imp 2020 4843
imp 4841 4844
all 4845
= 3000 8
+ 3000 20
= 4848 11
imp 281 4849
imp 4847 4850
all 4851
all 4852
spec 351 3016 593
spec 4853 1 4854
spec 4846 3027 4855
spec 4840 4751 4856
= 2950 0
+ 57 2958
+ 57 2949
= 4860 0
+ 743 2061
+ 732 4862
+ 731 4863
+ 61 4864
+ 3960 4865
+ 3959 4864
= 4867 3026
+ 757 2071
+ 733 4869
+ 732 4870
+ 3968 4871
= 4872 3043
+ 61 4871
+ 3973 4874
= 4875 3048
imp 4873 4876
imp 855 4877
+ 790 1088
+ 775 4879
+ 753 4880
+ 733 4881
+ 3980 4882
= 4883 8
+ 61 4882
+ 3987 4885
= 4886 784
imp 4884 4887
imp 855 4888
all 4889
+ 808 3351
+ 794 4891
+ 771 4892
+ 753 4893
+ 3997 4894
= 4895 8
+ 61 4894
+ 4004 4897
= 4898 372
imp 4896 4899
imp 874 4900
all 4901
all 4902
+ 4018 888
= 4904 372
imp 4017 4905
imp 874 4906
all 4907
all 4908
all 4909
spec 904 3959 917
spec 4910 4864 4911
spec 4903 57 4912
spec 4890 3026 4913
spec 4878 0 4914
mp 855 4915 923
+ 3958 4863
= 4917 3025
+ 3967 4870
= 4919 3038
+ 61 4870
+ 4036 4921
= 4922 3116
imp 4920 4923
imp 855 4924
+ 3979 4881
= 4926 8
+ 61 4881
+ 4044 4928
= 4929 784
imp 4927 4930
imp 855 4931
all 4932
+ 3996 4893
= 4934 8
+ 61 4893
+ 4053 4936
= 4937 372
imp 4935 4938
imp 874 4939
all 4940
all 4941
+ 4063 888
= 4943 372
imp 4062 4944
imp 874 4945
all 4946
all 4947
all 4948
spec 904 3958 917
spec 4949 4863 4950
spec 4942 57 4951
spec 4933 3025 4952
spec 4925 8 4953
mp 855 4954 923
+ 1356 4862
= 4956 774
+ 1369 4869
= 4958 793
+ 61 4869
+ 1374 4960
= 4961 800
imp 4959 4962
imp 855 4963
+ 1385 4880
= 4965 8
+ 61 4880
+ 1388 4967
= 4968 784
imp 4966 4969
imp 855 4970
all 4971
+ 3995 4892
= 4973 8
+ 61 4892
+ 4093 4975
= 4976 372
imp 4974 4977
imp 874 4978
all 4979
all 4980
+ 4103 888
= 4982 372
imp 4102 4983
imp 874 4984
all 4985
all 4986
all 4987
spec 904 1356 917
spec 4988 4862 4989
spec 4981 57 4990
spec 4972 774 4991
spec 4964 20 4992
mp 855 4993 923
= 2096 773
= 2104 792
+ 54 2071
+ 1423 4997
= 4998 877
imp 4996 4999
imp 1110 5000
+ 1384 4879
= 5002 8
+ 54 4879
+ 1433 5004
= 5005 1124
imp 5003 5006
imp 1110 5007
all 5008
+ 3994 4891
= 5010 8
+ 54 4891
+ 4132 5012
= 5013 372
imp 5011 5014
imp 1129 5015
all 5016
all 5017
spec 4149 2061 4150
spec 5018 1 5019
spec 5009 773 5020
spec 5001 113 5021
mp 1110 5022 1164
= 2146 946
imp 3518 5024
imp 855 5025
+ 61 1088
+ 1478 5027
= 5028 784
imp 3524 5029
imp 855 5030
all 5031
+ 61 3351
+ 4171 5033
= 5034 372
imp 3532 5035
imp 874 5036
all 5037
all 5038
spec 4186 1057 4187
spec 5039 57 5040
spec 5032 772 5041
spec 5026 128 5042
mp 855 5043 923
mp 3517 5044 3559
mp 4995 5023 5045
mp 4957 4994 5046
mp 4918 4955 5047
mp 4868 4916 5048
= 2958 4865
= 2949 0
= 4860 4205
imp 5051 5052
imp 4204 5053
= 2975 0
+ 57 2975
= 5056 11
imp 5055 5057
imp 1531 5058
all 5059
spec 1543 2958 1544
spec 5060 3960 5061
spec 5054 4865 5062
mp 4202 5063 4250
+ 54 4864
+ 5065 4339
+ 4864 4338
= 5067 4864
+ 4871 4343
= 5069 4871
+ 54 4871
+ 5071 4347
= 5072 4874
imp 5070 5073
imp 855 5074
+ 4882 4352
= 5076 8
+ 54 4882
+ 5078 4356
= 5079 784
imp 5077 5080
imp 855 5081
all 5082
+ 4894 4362
= 5084 8
+ 54 4894
+ 5086 4366
= 5087 372
imp 5085 5088
imp 874 5089
all 5090
all 5091
+ 3065 4373
+ 1382 5093
+ 790 5094
+ 771 5095
+ 5096 113
= 5097 8
+ 54 5096
+ 5099 888
= 5100 372
imp 5098 5101
imp 874 5102
all 5103
all 5104
all 5105
spec 904 4864 917
spec 5106 4338 5107
spec 5092 57 5108
spec 5083 4864 5109
spec 5075 0 5110
mp 855 5111 923
+ 4863 3032
= 5113 4863
+ 4870 3040
= 5115 4870
+ 4921 4398
= 5117 4921
imp 5116 5118
imp 752 5119
+ 4881 3054
= 5121 8
+ 4928 4405
= 5123 784
imp 5122 5124
imp 752 5125
all 5126
+ 4893 3075
= 5128 8
+ 4936 4413
= 5130 372
imp 5129 5131
imp 789 5132
all 5133
all 5134
+ 5095 113
= 5136 8
+ 61 5095
+ 5138 815
= 5139 372
imp 5137 5140
imp 789 5141
all 5142
all 5143
all 5144
spec 831 4863 844
spec 5145 3032 5146
spec 5135 57 5147
spec 5127 4863 5148
spec 5120 8 5149
mp 752 5150 850
+ 4862 1608
= 5152 4862
+ 4869 1618
= 5154 4869
+ 4960 1959
= 5156 4960
imp 5155 5157
imp 752 5158
+ 4880 1631
= 5160 8
+ 4967 3165
= 5162 784
imp 5161 5163
imp 752 5164
all 5165
+ 4892 3074
= 5167 8
+ 4975 3174
= 5169 372
imp 5168 5170
imp 789 5171
all 5172
all 5173
+ 5094 113
= 5175 8
+ 61 5094
+ 5177 815
= 5178 372
imp 5176 5179
imp 789 5180
all 5181
all 5182
all 5183
spec 831 4862 844
spec 5184 1608 5185
spec 5174 57 5186
spec 5166 4862 5187
spec 5159 20 5188
mp 752 5189 850
+ 2061 777
= 5191 2061
+ 2071 796
= 5193 2071
+ 4997 1667
= 5195 4997
imp 5194 5196
imp 1110 5197
+ 4879 1630
= 5199 8
+ 5004 1676
= 5201 1124
imp 5200 5202
imp 1110 5203
all 5204
+ 4891 3073
= 5206 8
+ 5012 3213
= 5208 372
imp 5207 5209
imp 1129 5210
all 5211
all 5212
+ 5093 113
= 5214 8
+ 54 5093
+ 5216 815
= 5217 372
imp 5215 5218
imp 1129 5219
all 5220
all 5221
all 5222
spec 1157 2061 1158
spec 5223 777 5224
spec 5213 1 5225
spec 5205 2061 5226
spec 5198 113 5227
mp 1110 5228 1164
+ 2145 947
= 5230 2145
imp 4515 5231
imp 752 5232
+ 5027 1715
= 5234 784
imp 4521 5235
imp 752 5236
all 5237
+ 5033 3251
= 5239 372
imp 4528 5240
imp 789 5241
all 5242
all 5243
+ 61 4373
+ 5245 815
= 5246 372
imp 4536 5247
imp 789 5248
all 5249
all 5250
all 5251
spec 831 1057 844
spec 5252 776 5253
spec 5244 57 5254
spec 5238 1057 5255
spec 5233 128 5256
mp 752 5257 850
mp 4514 5258 4553
mp 5192 5229 5259
mp 5153 5190 5260
mp 5114 5151 5261
mp 5068 5112 5262
= 2957 5065
+ 740 4871
= 2948 5265
+ 5265 0
= 2949 5267
imp 105 5268
imp 5266 5269
= 2974 8
= 2975 11
imp 281 5272
imp 5271 5273
all 5274
= 2998 8
+ 2998 20
= 5277 11
imp 281 5278
imp 5276 5279
all 5280
all 5281
spec 351 2957 593
spec 5282 0 5283
spec 5275 5065 5284
spec 5270 4339 5285
= 2948 0
+ 731 3313
+ 54 5288
+ 732 1358
+ 740 5290
+ 54 5291
+ 5289 5292
+ 5288 5291
= 5294 4864
+ 732 3321
+ 733 1371
+ 355 5297
+ 5296 5298
= 5299 4871
+ 54 5296
+ 54 5298
+ 5301 5302
= 5303 5071
imp 5300 5304
imp 1110 5305
+ 733 3335
+ 753 3982
+ 743 5308
+ 5307 5309
= 5310 8
+ 54 5307
+ 54 5309
+ 5312 5313
= 5314 1124
imp 5311 5315
imp 1110 5316
all 5317
+ 753 3354
+ 771 3999
+ 757 5320
+ 5319 5321
= 5322 8
+ 54 5319
+ 54 5321
+ 5324 5325
= 5326 372
imp 5323 5327
imp 1129 5328
all 5329
all 5330
+ 771 4376
+ 5332 113
= 5333 8
+ 54 5332
+ 5335 815
= 5336 372
imp 5334 5337
imp 1129 5338
all 5339
all 5340
all 5341
spec 1157 5288 1158
spec 5342 5291 5343
spec 5331 1 5344
spec 5318 4864 5345
spec 5306 0 5346
mp 1110 5347 1164
+ 3313 5290
= 5349 4863
+ 3321 5297
= 5351 4870
+ 61 3321
+ 54 5297
+ 5353 5354
= 5355 4921
imp 5352 5356
imp 752 5357
+ 3335 5308
= 5359 8
+ 61 3335
+ 54 5308
+ 5361 5362
= 5363 784
imp 5360 5364
imp 752 5365
all 5366
+ 3354 5320
= 5368 8
+ 61 3354
+ 54 5320
+ 5370 5371
= 5372 372
imp 5369 5373
imp 789 5374
all 5375
all 5376
+ 61 4376
+ 5378 815
= 5379 372
imp 4421 5380
imp 789 5381
all 5382
all 5383
all 5384
spec 831 3313 844
spec 5385 5290 5386
spec 5377 57 5387
spec 5367 4863 5388
spec 5358 8 5389
mp 752 5390 850
+ 1059 1358
= 5392 4862
+ 1074 1371
= 5394 4869
+ 1080 1375
= 5396 4960
imp 5395 5397
imp 855 5398
+ 1090 3982
= 5400 8
+ 61 3982
+ 1093 5402
= 5403 784
imp 5401 5404
imp 855 5405
all 5406
+ 3353 3999
= 5408 8
+ 61 3999
+ 3452 5410
= 5411 372
imp 5409 5412
imp 874 5413
all 5414
all 5415
+ 4461 888
= 5417 372
imp 4460 5418
imp 874 5419
all 5420
all 5421
all 5422
spec 904 1059 917
spec 5423 1358 5424
spec 5416 57 5425
spec 5407 4862 5426
spec 5399 20 5427
mp 855 5428 923
= 2260 2061
= 2268 2071
+ 1132 1424
= 5432 4997
imp 5431 5433
imp 1110 5434
+ 1089 3981
= 5436 8
+ 1142 4124
= 5438 1124
imp 5437 5439
imp 1110 5440
all 5441
+ 3352 3998
= 5443 8
+ 3494 4133
= 5445 372
imp 5444 5446
imp 1129 5447
all 5448
all 5449
spec 4507 1357 4508
spec 5450 1 5451
spec 5442 2061 5452
spec 5435 113 5453
mp 1110 5454 1164
= 2308 2145
imp 4515 5456
imp 855 5457
+ 1197 4163
= 5459 784
imp 4521 5460
imp 855 5461
all 5462
+ 3534 4172
= 5464 372
imp 4528 5465
imp 874 5466
all 5467
all 5468
+ 4537 888
= 5470 372
imp 4536 5471
imp 874 5472
all 5473
all 5474
all 5475
spec 904 1057 917
spec 5476 776 5477
spec 5469 57 5478
spec 5463 1057 5479
spec 5458 128 5480
mp 855 5481 923
mp 4514 5482 4553
mp 5430 5455 5483
mp 5393 5429 5484
mp 5350 5391 5485
mp 5295 5348 5486
= 546 5292
= 2956 5289
+ 740 5296
= 1262 5490
= 540 0
+ 5490 0
= 2948 5493
imp 5492 5494
imp 5491 5495
= 2973 8
= 2718 0
= 2974 11
imp 5498 5499
imp 5497 5500
all 5501
= 2996 8
+ 2996 20
= 5504 11
imp 281 5505
imp 5503 5506
all 5507
all 5508
spec 351 2956 593
spec 5509 546 5510
spec 5502 5289 5511
spec 5496 5292 5512
= 1262 0
+ 4337 3034
+ 3314 3033
= 5516 5288
+ 3322 3041
= 5518 5296
+ 4346 3046
= 5520 5301
imp 5519 5521
imp 1110 5522
+ 3336 3055
= 5524 8
+ 4355 3059
= 5526 1124
imp 5525 5527
imp 1110 5528
all 5529
+ 3355 3076
= 5531 8
+ 4365 3080
= 5533 372
imp 5532 5534
imp 1129 5535
all 5536
all 5537
+ 4380 815
= 5539 372
imp 4379 5540
imp 1129 5541
all 5542
all 5543
all 5544
spec 1157 3314 1158
spec 5545 3033 5546
spec 5538 1 5547
spec 5530 5288 5548
spec 5523 0 5549
mp 1110 5550 1164
+ 3393 3114
= 5552 5353
imp 4397 5553
imp 855 5554
+ 3401 3123
= 5556 784
imp 4404 5557
imp 855 5558
all 5559
+ 3410 3132
= 5561 372
imp 4412 5562
imp 874 5563
all 5564
all 5565
+ 4422 888
= 5567 372
imp 4421 5568
imp 874 5569
all 5570
all 5571
all 5572
spec 904 3313 917
spec 5573 3032 5574
spec 5566 57 5575
spec 5560 3313 5576
spec 5555 8 5577
mp 855 5578 923
mp 4395 5579 4556
mp 5517 5551 5580
= 1262 4563
imp 281 5582
imp 4562 5583
= 2973 11
imp 1014 5585
imp 4567 5586
all 5587
spec 4578 8 4579
spec 5588 4337 5589
spec 5584 3034 5590
mp 4560 5591 4665
mp 3282 5592 4745
subst 5514 5515 5289 5581 5593
mp 5489 5513 5594
+ 3594 3963
+ 3593 3962
= 5597 5291
+ 3602 3970
= 5599 5298
+ 3607 3974
= 5601 5302
imp 5600 5602
imp 1110 5603
+ 3614 3984
= 5605 8
+ 3619 3988
= 5607 1124
imp 5606 5608
imp 1110 5609
all 5610
+ 3627 4001
= 5612 8
+ 3632 4005
= 5614 372
imp 5613 5615
imp 1129 5616
all 5617
all 5618
spec 3654 3962 3655
spec 5619 1 5620
spec 5611 5291 5621
spec 5604 0 5622
mp 1110 5623 1164
+ 3592 3961
= 5625 5290
+ 3601 3969
= 5627 5297
+ 3665 4037
= 5629 5354
imp 5628 5630
imp 1110 5631
+ 3613 3983
= 5633 8
+ 3673 4045
= 5635 1124
imp 5634 5636
imp 1110 5637
all 5638
+ 3626 4000
= 5640 8
+ 3682 4054
= 5642 372
imp 5641 5643
imp 1129 5644
all 5645
all 5646
spec 3699 3961 3700
spec 5647 1 5648
spec 5639 5290 5649
spec 5632 8 5650
mp 1110 5651 1164
= 1609 1358
= 1619 1371
= 1623 1375
imp 5654 5655
imp 752 5656
+ 1631 3982
= 5658 8
+ 1634 4085
= 5660 784
imp 5659 5661
imp 752 5662
all 5663
+ 3074 3999
= 5665 8
+ 3725 4094
= 5667 372
imp 5666 5668
imp 789 5669
all 5670
all 5671
spec 3742 1358 3743
spec 5672 57 5673
spec 5664 1358 5674
spec 5657 20 5675
mp 752 5676 850
= 1657 1357
= 1665 1370
= 1668 1424
imp 5679 5680
imp 1110 5681
+ 1630 3981
= 5683 8
+ 1676 4124
= 5685 1124
imp 5684 5686
imp 1110 5687
all 5688
+ 3073 3998
= 5690 8
+ 3213 4133
= 5692 372
imp 5691 5693
imp 1129 5694
all 5695
all 5696
spec 3781 1357 3782
spec 5697 1 5698
spec 5689 1357 5699
spec 5682 113 5700
mp 1110 5701 1164
= 1698 776
= 1705 795
= 1707 1469
imp 5704 5705
imp 855 5706
+ 1629 1629
= 5708 8
+ 1715 4163
= 5710 784
imp 5709 5711
imp 855 5712
all 5713
+ 3072 3072
= 5715 8
+ 3251 4172
= 5717 372
imp 5716 5718
imp 874 5719
all 5720
all 5721
spec 3820 776 3821
spec 5722 57 5723
spec 5714 776 5724
spec 5707 128 5725
mp 855 5726 923
spec 1732 237 1753
mp 1110 5728 1164
mp 1110 5729 1164
mp 5703 5727 5730
mp 5678 5702 5731
mp 5653 5677 5732
mp 5626 5652 5733
mp 5598 5624 5734
= 540 3856
imp 2521 5736
imp 3854 5737
= 2718 11
imp 4209 5739
imp 2631 5740
all 5741
spec 3870 128 3871
spec 5742 3594 5743
spec 5738 3963 5744
mp 3852 5745 3954
mp 4201 5746 4329
subst 5492 5596 5292 5735 5747
mp 5488 5595 5748
subst 5287 5293 5065 5487 5749
mp 5264 5286 5750
mp 4559 5751 4710
subst 5051 5066 4865 5263 5752
mp 5050 5064 5753
subst 4861 4866 3027 5049 5754
spec 353 2958 593
subst 4858 4859 3027 5755 5756
mp 4834 4857 5757
= 1 4338
spec 2657 4338 2658
= 1 3032
spec 2662 3032 2663
= 1 1608
spec 2667 1608 2668
= 1 777
spec 2672 777 2673
= 1 776
= 1 1579
imp 2020 5768
spec 4232 1 4233
spec 5769 776 5770
= 1 4229
imp 2020 5772
spec 4241 1 4242
spec 5773 1 5774
mp 2670 5775 2676
mp 5767 5771 5776
mp 5765 5766 5777
mp 5763 5764 5778
mp 5761 5762 5779
mp 5759 5760 5780
mp 4833 5758 5781
subst 3024 4752 3027 4832 5782
subst 3024 3027 3015 4750 5783
mp 3021 3022 5784
intro 5785
mp 2972 3019 5786
+ 2962 0
= 5788 2948
imp 5789 95
all 5790
imp 5791 95
+ 2979 0
= 5793 2974
imp 5794 95
all 5795
imp 5796 95
+ 2974 8
= 2985 5798
imp 5799 95
all 5800
imp 5801 95
imp 122 5802
imp 5797 5803
+ 3297 0
= 5805 2998
imp 5806 95
all 5807
imp 5808 95
+ 3299 0
+ 2998 8
= 5810 5811
imp 5812 95
all 5813
imp 5814 95
imp 109 5815
imp 5809 5816
all 5817
+ 362 2872
+ 633 128
+ 5819 5820
+ 5821 0
= 5822 113
imp 5823 95
all 5824
imp 5825 95
+ 5821 20
+ 5827 0
= 5828 136
imp 5829 95
all 5830
imp 5831 95
imp 109 5832
imp 5826 5833
all 5834
all 5835
spec 145 3014 593
spec 5836 2957 5837
spec 5818 8 5838
spec 5804 0 5839
+ 2961 0
= 5841 540
imp 5842 95
all 5843
imp 5844 95
+ 2960 0
= 5846 1262
imp 5847 95
all 5848
imp 5849 95
+ 2978 0
= 5851 2973
imp 5852 95
all 5853
imp 5854 95
= 2779 8
imp 5856 95
all 5857
imp 5858 95
+ 2973 8
= 5793 5860
imp 5861 95
all 5862
imp 5863 95
imp 5859 5864
imp 5855 5865
+ 3295 0
= 5867 2996
imp 5868 95
all 5869
imp 5870 95
+ 3581 0
+ 2996 8
= 5872 5873
imp 5874 95
all 5875
imp 5876 95
imp 109 5877
imp 5871 5878
all 5879
+ 5819 0
= 5881 113
imp 5882 95
all 5883
imp 5884 95
+ 5819 20
+ 5886 0
= 5887 136
imp 5888 95
all 5889
imp 5890 95
imp 109 5891
imp 5885 5892
all 5893
all 5894
spec 145 3013 593
spec 5895 2956 5896
spec 5880 545 5897
spec 5866 546 5898
= 604 8
imp 5900 95
all 5901
imp 5902 95
+ 598 8
= 5851 5904
imp 5905 95
all 5906
imp 5907 95
imp 5903 5908
imp 2845 5909
+ 3865 0
+ 615 8
= 5911 5912
imp 5913 95
all 5914
imp 5915 95
imp 109 5916
imp 2857 5917
all 5918
= 534 113
imp 5920 95
all 5921
imp 5922 95
= 2764 136
imp 5924 95
all 5925
imp 5926 95
imp 109 5927
imp 5923 5928
all 5929
all 5930
spec 145 20 593
spec 5931 237 5932
spec 5919 235 5933
spec 5910 8 5934
mp 567 5935 593
mp 590 5936 593
mp 5850 5899 5937
imp 3569 5859
spec 111 545 593
spec 5939 546 5940
mp 547 5941 593
mp 5845 5938 5942
mp 5792 5840 5943
imp 281 122
spec 111 8 593
spec 5945 0 5946
mp 105 5947 593
mp 109 5944 5948
mp 2968 5787 5949
mp 2955 2959 5950
intro 5951
mp 2943 2947 5952
intro 5953
intro 5954
intro 5955
intro 5956
gen 5957
gen 5958
gen 5959
gen 5960
gen 5961
gen 5962
spec 2938 237 5963
spec 2930 128 5964
spec 2915 113 5965
spec 2890 20 5966
spec 2867 8 5967
spec 2853 0 5968
mp 567 5969 593
mp 590 5970 593
mp 547 5971 593
mp 105 5972 593
intro 5973
= 582 362
imp 5975 95
all 5976
imp 5977 95
= 604 598
imp 5979 95
all 5980
imp 5981 95
imp 611 95
all 5983
imp 5984 95
+ 598 598
= 597 5986
imp 5987 95
all 5988
imp 5989 95
imp 5985 5990
imp 5982 5991
= 161 615
imp 5993 95
all 5994
imp 5995 95
imp 629 95
all 5997
imp 5998 95
+ 8 20
s 6000
+ 6001 0
+ 615 615
= 6002 6003
imp 6004 95
all 6005
imp 6006 95
imp 5999 6007
imp 5996 6008
all 6009
+ 113 113
= 6002 6011
imp 6012 95
all 6013
imp 6014 95
imp 410 6015
imp 303 6016
all 6017
all 6018
+ 6011 0
= 6020 6000
imp 6021 95
all 6022
imp 6023 95
imp 6024 95
+ 128 128
+ 6026 0
= 6027 8
imp 6028 95
all 6029
imp 6030 95
imp 6031 95
= 10 6026
imp 6033 95
all 6034
imp 6035 95
imp 6032 6036
+ 20 20
spec 233 6038 593
spec 6037 16 6039
+ 6011 6000
s 6041
+ 6042 0
= 6043 6041
imp 6044 95
all 6045
imp 6046 95
+ 6038 16
spec 173 6048 593
+ 160 8
+ 6050 6011
+ 6051 0
= 6052 6041
imp 6053 95
all 6054
imp 6055 95
= 6043 6051
imp 6057 95
all 6058
imp 6059 95
+ 20 113
+ 6026 6061
s 6062
+ 6063 0
+ 258 20
+ 6065 6026
= 6064 6066
imp 6067 95
all 6068
imp 6069 95
+ 6066 0
= 6071 8
imp 6072 95
all 6073
imp 6074 95
= 6064 8
imp 6076 95
all 6077
imp 6078 95
imp 6075 6079
imp 6070 6080
+ 237 237
+ 113 128
+ 6082 6083
s 6084
+ 6085 0
= 6086 20
imp 6087 95
all 6088
imp 6089 95
= 6086 8
imp 6091 95
all 6092
imp 6093 95
imp 109 6094
imp 6090 6095
all 6096
+ 10 6038
s 6048
spec 126 6099 593
spec 6097 6098 6100
spec 6081 6048 6101
+ 6099 1
= 6103 6098
spec 6058 1 593
+ 6042 1
= 6106 0
s 57
* 6108 20
+ 6109 57
+ 731 6110
+ 61 6111
= 0 6051
= 6051 0
+ 355 57
+ 731 6115
+ 61 6116
+ 6109 1
+ 740 6118
+ 54 6119
+ 6117 6120
+ 6116 6119
= 6122 6111
* 6108 113
+ 6124 1
+ 355 6125
+ 1037 6126
+ 6124 57
+ 732 6128
= 6127 6129
+ 61 1037
+ 54 6126
+ 6131 6132
+ 61 6129
= 6133 6134
imp 6130 6135
imp 752 6136
* 6108 128
+ 6138 1
+ 743 6139
+ 1047 6140
= 6141 8
+ 61 1047
+ 54 6140
+ 6143 6144
= 6145 784
imp 6142 6146
imp 752 6147
all 6148
* 6108 237
+ 6150 1
+ 757 6151
+ 1061 6152
= 6153 8
+ 61 1061
+ 54 6152
+ 6155 6156
= 6157 372
imp 6154 6158
imp 789 6159
all 6160
all 6161
+ 1076 113
= 6163 8
+ 61 1076
+ 6165 815
= 6166 372
imp 6164 6167
imp 789 6168
all 6169
all 6170
all 6171
spec 831 6116 844
spec 6172 6119 6173
spec 6162 57 6174
spec 6149 6111 6175
spec 6137 0 6176
mp 752 6177 850
+ 6115 6118
= 6179 6110
+ 1036 6125
= 6181 6128
+ 61 1036
+ 54 6125
+ 6183 6184
+ 61 6128
= 6185 6186
imp 6182 6187
imp 752 6188
+ 1046 6139
= 6190 8
+ 54 6139
+ 1171 6192
= 6193 784
imp 6191 6194
imp 752 6195
all 6196
+ 1060 6151
= 6198 8
+ 54 6151
+ 1179 6200
= 6201 372
imp 6199 6202
imp 789 6203
all 6204
all 6205
+ 1075 113
= 6207 8
+ 1188 815
= 6209 372
imp 6208 6210
imp 789 6211
all 6212
all 6213
all 6214
spec 831 6115 844
spec 6215 6118 6216
spec 6206 57 6217
spec 6197 6110 6218
spec 6189 8 6219
mp 752 6220 850
+ 1 6108
= 6222 6108
* 6108 0
+ 6224 1
+ 1212 6225
+ 6224 57
= 6226 6227
imp 752 6228
imp 6223 6229
+ 6224 8
= 6226 6231
imp 976 6232
imp 6223 6233
all 6234
= 6222 20
= 6226 372
imp 976 6237
imp 6236 6238
all 6239
all 6240
+ 6224 113
+ 1212 6242
= 6243 372
imp 987 6244
imp 6236 6245
all 6246
all 6247
all 6248
+ 896 6242
= 6250 372
imp 366 6251
imp 6236 6252
all 6253
all 6254
all 6255
all 6256
spec 915 6108 916
spec 6257 57 6258
spec 6249 1 6259
spec 6241 6108 6260
spec 6235 57 6261
spec 6230 20 6262
spec 6 6108 593
mp 6223 6263 6264
mp 752 6265 850
mp 6180 6221 6266
mp 6123 6178 6267
= 6038 6120
= 10 6117
+ 731 1037
= 6050 6271
= 6011 0
+ 6271 0
= 6051 6274
imp 6273 6275
imp 6272 6276
= 6065 8
= 6026 0
= 6066 11
imp 6279 6280
imp 6278 6281
all 6282
+ 235 113
= 6284 8
+ 6284 20
= 6286 11
imp 281 6287
imp 6285 6288
all 6289
all 6290
spec 351 10 593
spec 6291 6038 6292
spec 6283 6117 6293
spec 6277 6120 6294
= 6050 0
+ 54 6116
+ 355 1
+ 740 6298
+ 61 6299
+ 6297 6300
+ 6116 6299
= 6302 6116
+ 1037 745
= 6304 1037
+ 54 1037
+ 61 745
+ 6306 6307
= 6308 6131
imp 6305 6309
imp 855 6310
+ 1047 759
= 6312 8
+ 1114 859
= 6314 784
imp 6313 6315
imp 855 6316
all 6317
+ 1061 777
= 6319 8
+ 1122 868
= 6321 372
imp 6320 6322
imp 874 6323
all 6324
all 6325
+ 1133 888
= 6327 372
imp 6164 6328
imp 874 6329
all 6330
all 6331
all 6332
spec 904 6116 917
spec 6333 6299 6334
spec 6326 57 6335
spec 6318 6116 6336
spec 6311 0 6337
mp 855 6338 923
+ 6115 6298
= 6340 6115
+ 54 744
+ 6183 6342
= 6343 6183
imp 1448 6344
imp 752 6345
= 1449 8
+ 1171 930
= 6348 784
imp 6347 6349
imp 752 6350
all 6351
+ 1179 938
= 6353 372
imp 1458 6354
imp 789 6355
all 6356
all 6357
spec 6215 6298 6216
spec 6358 57 6359
spec 6352 6115 6360
spec 6346 8 6361
mp 752 6362 850
spec 1495 20 1515
mp 1110 6364 1164
mp 752 6365 850
mp 6341 6363 6366
mp 6303 6339 6367
= 0 6300
= 9 6297
= 160 1038
+ 1038 0
= 6050 6372
imp 105 6373
imp 6371 6374
= 258 8
= 6065 11
imp 281 6377
imp 6376 6378
all 6379
= 235 8
+ 235 20
= 6382 11
imp 281 6383
imp 6381 6384
all 6385
all 6386
spec 351 9 593
spec 6387 0 6388
spec 6380 6297 6389
spec 6375 6300 6390
= 160 0
+ 57 8
= 1538 0
+ 740 6115
+ 54 6395
+ 731 6298
+ 54 6397
+ 6396 6398
+ 6395 6397
= 6400 6116
+ 54 1334
+ 54 1337
+ 6402 6403
= 6404 6306
imp 1403 6405
imp 1110 6406
= 1404 8
= 1408 1124
imp 6408 6409
imp 1110 6410
all 6411
= 1416 372
imp 1413 6413
imp 1129 6414
all 6415
all 6416
+ 1368 113
= 6418 8
+ 1423 815
= 6420 372
imp 6419 6421
imp 1129 6422
all 6423
all 6424
all 6425
spec 1157 6395 1158
spec 6426 6397 6427
spec 6417 1 6428
spec 6412 6116 6429
spec 6407 0 6430
mp 1110 6431 1164
+ 54 1036
+ 61 744
+ 6433 6434
= 6435 6183
imp 1448 6436
imp 855 6437
= 1453 784
imp 6347 6439
imp 855 6440
all 6441
= 1461 372
imp 1458 6443
imp 874 6444
all 6445
all 6446
+ 1468 888
= 6448 372
imp 6208 6449
imp 874 6450
all 6451
all 6452
all 6453
spec 904 6115 917
spec 6454 6298 6455
spec 6447 57 6456
spec 6442 6115 6457
spec 6438 8 6458
mp 855 6459 923
mp 6341 6460 6366
mp 6401 6432 6461
= 8 6398
= 57 6396
+ 1335 0
= 1538 6465
imp 281 6466
imp 1548 6467
= 986 11
imp 1014 6469
imp 1531 6470
all 6471
spec 1543 8 1544
spec 6472 6396 6473
spec 6468 6398 6474
= 57 6395
spec 1552 6395 1554
= 57 6115
spec 1558 6115 1564
spec 1568 57 1574
mp 1576 6480 1587
mp 6478 6479 6481
mp 6476 6477 6482
mp 6464 6475 6483
= 0 1338
= 1338 0
+ 1 6397
= 1843 5
= 1337 0
+ 8 6298
= 1850 28
= 744 0
= 744 2
refl 6298
law 6494
subst 6493 355 1 1301 6495
subst 6492 1109 1 1786 6496
refl 6490
law 6498
subst 6491 6298 1 6497 6499
+ 0 744
= 1337 6501
refl 6397
law 6503
subst 6502 731 8 1912 6504
subst 6489 6490 1902 6500 6505
subst 6489 1902 8 1904 6506
refl 6487
law 6508
subst 6488 6397 8 6507 6509
+ 0 1337
= 1338 6511
refl 6398
law 6513
subst 6512 54 1 1323 6514
subst 6486 6487 1896 6510 6515
subst 6486 1896 8 1897 6516
subst 6485 6398 8 6517 6514
mp 6463 6484 6518
subst 6394 6399 6297 6462 6519
spec 353 8 593
subst 6392 6393 6297 6520 6521
mp 6370 6391 6522
= 0 746
= 746 0
+ 0 6299
= 1905 11
= 745 0
+ 1 6298
= 1791 5
refl 6529
law 6531
subst 6530 6298 1 6497 6532
= 745 6501
refl 6299
law 6535
subst 6534 740 1 1312 6536
subst 6528 6529 1109 6533 6537
subst 6528 1109 1 1786 6538
refl 6526
law 6540
subst 6527 6299 1 6539 6541
+ 0 745
= 746 6543
refl 6300
law 6545
subst 6544 61 0 1826 6546
subst 6525 6526 2 6542 6547
subst 6525 2 0 1780 6548
subst 6524 6300 0 6549 6546
mp 6369 6523 6550
subst 6296 6301 6117 6368 6551
mp 6270 6295 6552
+ 732 1
+ 740 6554
+ 54 6555
+ 6556 6556
+ 6555 6555
= 6558 6119
+ 1033 1033
= 6560 6126
+ 54 1033
+ 6562 6562
= 6563 6132
imp 6561 6564
imp 1110 6565
+ 1044 1044
= 6567 8
+ 1113 1113
= 6569 1124
imp 6568 6570
imp 1110 6571
all 6572
+ 1058 1058
= 6574 8
+ 1121 1121
= 6576 372
imp 6575 6577
imp 1129 6578
all 6579
all 6580
+ 1073 113
= 6582 8
+ 1132 815
= 6584 372
imp 6583 6585
imp 1129 6586
all 6587
all 6588
all 6589
spec 1157 6555 1158
spec 6590 6555 6591
spec 6581 1 6592
spec 6573 6119 6593
spec 6566 0 6594
mp 1110 6595 1164
+ 6554 6554
= 6597 6118
+ 1032 1032
= 6599 6125
+ 54 1032
+ 6601 6601
= 6602 6184
imp 6600 6603
imp 1110 6604
+ 1043 1043
= 6606 8
+ 1170 1170
= 6608 1124
imp 6607 6609
imp 1110 6610
all 6611
+ 1057 1057
= 6613 8
+ 1178 1178
= 6615 372
imp 6614 6616
imp 1129 6617
all 6618
all 6619
+ 1072 113
= 6621 8
+ 1187 815
= 6623 372
imp 6622 6624
imp 1129 6625
all 6626
all 6627
all 6628
spec 1157 6554 1158
spec 6629 6554 6630
spec 6620 1 6631
spec 6612 6118 6632
spec 6605 8 6633
mp 1110 6634 1164
+ 57 57
= 6636 6108
+ 1211 1211
= 6638 6225
imp 1110 6639
imp 6637 6640
= 6638 6231
imp 1733 6642
imp 6637 6643
all 6644
= 6636 20
= 6638 372
imp 1733 6647
imp 6646 6648
all 6649
all 6650
+ 1211 888
= 6652 372
imp 1228 6653
imp 6646 6654
all 6655
all 6656
all 6657
+ 823 888
= 6659 372
imp 366 6660
imp 6646 6661
all 6662
all 6663
all 6664
all 6665
spec 842 57 843
spec 6666 1 6667
spec 6658 1 6668
spec 6651 6108 6669
spec 6645 1 6670
spec 6641 20 6671
= 6636 0
s 751
= 6674 185
refl 6674
law 6676
subst 6675 751 57 850 6677
addS 57 1
law 6679
subst 6673 6674 6108 6678 6680
mp 6637 6672 6681
mp 1110 6682 1164
mp 6598 6635 6683
mp 6559 6596 6684
= 20 6556
= 113 1034
+ 1034 0
= 6011 6688
imp 1014 6689
imp 6687 6690
= 6026 11
imp 1768 6692
imp 2631 6693
all 6694
spec 3870 20 3871
spec 6695 6556 6696
spec 6691 6556 6697
= 0 1034
= 1034 0
+ 1 6555
= 1279 5
= 1033 0
+ 1 6554
= 1283 5
= 1032 0
= 1032 2
refl 6554
law 6708
subst 6707 732 20 1857 6709
subst 6706 1847 20 1849 6710
refl 6704
law 6712
subst 6705 6554 20 6711 6713
+ 0 1032
= 1033 6715
refl 6555
law 6717
subst 6716 740 1 1312 6718
subst 6703 6704 1837 6714 6719
subst 6703 1837 20 1838 6720
refl 6701
law 6722
subst 6702 6555 20 6721 6723
+ 0 1033
= 1034 6725
refl 6556
law 6727
subst 6726 54 1 1323 6728
subst 6700 6701 1837 6724 6729
subst 6700 1837 20 1838 6730
subst 6699 6556 20 6731 6728
mp 6686 6698 6732
mp 6686 6733 6732
subst 6273 6557 6120 6685 6734
mp 6269 6553 6735
subst 6114 6121 6112 6268 6736
refl 6098
law 6738
subst 6113 6098 6112 6737 6739
+ 54 6299
+ 6112 6741
+ 6111 6299
= 6743 6111
+ 6129 745
= 6745 6129
+ 54 745
+ 6134 6747
= 6748 6134
imp 6746 6749
imp 752 6750
+ 6138 57
+ 733 6752
+ 6753 759
= 6754 8
+ 61 6753
+ 6756 1652
= 6757 784
imp 6755 6758
imp 752 6759
all 6760
+ 6150 57
+ 753 6762
+ 6763 777
= 6764 8
+ 61 6763
+ 6766 1659
= 6767 372
imp 6765 6768
imp 789 6769
all 6770
all 6771
* 6108 362
+ 6773 57
+ 771 6774
+ 6775 113
= 6776 8
+ 61 6775
+ 6778 815
= 6779 372
imp 6777 6780
imp 789 6781
all 6782
all 6783
all 6784
spec 831 6111 844
spec 6785 6299 6786
spec 6772 57 6787
spec 6761 6111 6788
spec 6751 0 6789
mp 752 6790 850
+ 6110 6298
= 6792 6110
+ 6128 744
= 6794 6128
+ 6186 6342
= 6796 6186
imp 6795 6797
imp 752 6798
+ 6752 758
= 6800 8
+ 61 6752
+ 6802 930
= 6803 784
imp 6801 6804
imp 752 6805
all 6806
+ 6762 776
= 6808 8
+ 61 6762
+ 6810 938
= 6811 372
imp 6809 6812
imp 789 6813
all 6814
all 6815
+ 6774 113
= 6817 8
+ 61 6774
+ 6819 815
= 6820 372
imp 6818 6821
imp 789 6822
all 6823
all 6824
all 6825
spec 831 6110 844
spec 6826 6298 6827
spec 6816 57 6828
spec 6807 6110 6829
spec 6799 8 6830
mp 752 6831 850
+ 6108 1
= 6833 6108
+ 6227 971
= 6835 6227
imp 752 6836
imp 6834 6837
= 6835 6231
imp 976 6839
imp 6834 6840
all 6841
= 6833 20
= 6835 372
imp 976 6844
imp 6843 6845
all 6846
all 6847
+ 6227 815
= 6849 372
imp 987 6850
imp 6843 6851
all 6852
all 6853
all 6854
+ 6224 128
+ 6856 815
= 6857 372
imp 366 6858
imp 6843 6859
all 6860
all 6861
all 6862
all 6863
+ 6108 237
= 6865 20
+ 6856 370
= 6867 372
imp 366 6868
imp 6866 6869
all 6870
all 6871
all 6872
all 6873
all 6874
spec 381 6108 593
spec 6875 1 6876
spec 6864 57 6877
spec 6855 1 6878
spec 6848 6108 6879
spec 6842 57 6880
spec 6838 20 6881
spec 3 6108 593
mp 6834 6882 6883
mp 752 6884 850
mp 6793 6832 6885
mp 6744 6791 6886
= 1 6741
= 6099 6112
+ 731 6129
= 6042 6890
+ 6890 0
= 6106 6892
imp 2020 6893
imp 6891 6894
= 6063 8
+ 6063 1
= 6897 11
imp 2020 6898
imp 6896 6899
all 6900
= 6085 8
+ 6085 20
= 6903 11
imp 281 6904
imp 6902 6905
all 6906
all 6907
spec 351 6099 593
spec 6908 1 6909
spec 6901 6112 6910
spec 6895 6741 6911
= 6042 0
+ 57 6048
+ 57 6041
= 6915 0
+ 731 6118
+ 61 6917
+ 6396 6918
+ 6395 6917
= 6920 6111
+ 732 6125
+ 1334 6922
= 6923 6129
+ 61 6922
+ 6402 6925
= 6926 6134
imp 6924 6927
imp 855 6928
+ 733 6139
+ 1343 6930
= 6931 8
+ 61 6930
+ 1406 6933
= 6934 784
imp 6932 6935
imp 855 6936
all 6937
+ 753 6151
+ 1355 6939
= 6940 8
+ 61 6939
+ 1414 6942
= 6943 372
imp 6941 6944
imp 874 6945
all 6946
all 6947
+ 1423 888
= 6949 372
imp 6419 6950
imp 874 6951
all 6952
all 6953
all 6954
spec 904 6395 917
spec 6955 6917 6956
spec 6948 57 6957
spec 6938 6111 6958
spec 6929 0 6959
mp 855 6960 923
+ 61 6125
+ 6433 6962
= 6963 6186
imp 6182 6964
imp 855 6965
+ 61 6139
+ 1451 6967
= 6968 784
imp 6191 6969
imp 855 6970
all 6971
+ 61 6151
+ 1459 6973
= 6974 372
imp 6199 6975
imp 874 6976
all 6977
all 6978
spec 6454 6118 6455
spec 6979 57 6980
spec 6972 6110 6981
spec 6966 8 6982
mp 855 6983 923
mp 6180 6984 6266
mp 6921 6961 6985
= 6048 6918
= 6041 0
= 6915 6465
imp 6988 6989
imp 1548 6990
= 6062 0
+ 57 6062
= 6993 11
imp 6992 6994
imp 1531 6995
all 6996
spec 1543 6048 1544
spec 6997 6396 6998
spec 6991 6918 6999
mp 6464 7000 6483
+ 61 6397
+ 6120 7002
+ 6119 6397
= 7004 6917
+ 6126 1337
= 7006 6922
+ 61 1337
+ 6132 7008
= 7009 6925
imp 7007 7010
imp 855 7011
+ 6140 1345
= 7013 8
+ 61 1345
+ 6144 7015
= 7016 784
imp 7014 7017
imp 855 7018
all 7019
+ 6152 1357
= 7021 8
+ 61 1357
+ 6156 7023
= 7024 372
imp 7022 7025
imp 874 7026
all 7027
all 7028
+ 6773 1
+ 775 7030
+ 7031 113
= 7032 8
+ 54 7031
+ 7034 888
= 7035 372
imp 7033 7036
imp 874 7037
all 7038
all 7039
all 7040
spec 904 6119 917
spec 7041 6397 7042
spec 7029 57 7043
spec 7020 6917 7044
spec 7012 0 7045
mp 855 7046 923
+ 6118 6298
= 7048 6118
+ 6125 744
= 7050 6125
+ 6184 6434
= 7052 6962
imp 7051 7053
imp 855 7054
+ 6139 758
= 7056 8
+ 6192 1452
= 7058 784
imp 7057 7059
imp 855 7060
all 7061
+ 6151 776
= 7063 8
+ 6200 1460
= 7065 372
imp 7064 7066
imp 874 7067
all 7068
all 7069
+ 7030 113
= 7071 8
+ 54 7030
+ 7073 888
= 7074 372
imp 7072 7075
imp 874 7076
all 7077
all 7078
all 7079
spec 904 6118 917
spec 7080 6298 7081
spec 7070 57 7082
spec 7062 6118 7083
spec 7055 8 7084
mp 855 7085 923
+ 6225 971
= 7087 6225
imp 1110 7088
imp 6834 7089
= 7087 6231
imp 1733 7091
imp 6834 7092
all 7093
= 7087 372
imp 1733 7095
imp 6843 7096
all 7097
all 7098
+ 6225 815
= 7100 372
imp 1228 7101
imp 6843 7102
all 7103
all 7104
all 7105
spec 6864 1 6877
spec 7106 1 7107
spec 7099 6108 7108
spec 7094 1 7109
spec 7090 20 7110
mp 6834 7111 6883
mp 1110 7112 1164
mp 7049 7086 7113
mp 7005 7047 7114
= 16 7002
+ 740 6126
= 6011 7117
= 6000 0
+ 7117 0
= 6041 7120
imp 7119 7121
imp 7118 7122
= 6026 8
= 6061 0
= 6062 11
imp 7125 7126
imp 7124 7127
all 7128
= 6082 8
+ 6082 20
= 7131 11
imp 281 7132
imp 7130 7133
all 7134
all 7135
spec 351 6038 593
spec 7136 16 7137
spec 7129 6120 7138
spec 7123 7002 7139
mp 6269 7140 6735
+ 6300 6398
+ 6299 6397
= 7143 6397
+ 6307 6403
= 7145 7008
imp 1649 7146
imp 752 7147
= 1650 8
+ 859 1407
= 7150 784
imp 7149 7151
imp 752 7152
all 7153
+ 868 1415
= 7155 372
imp 1658 7156
imp 789 7157
all 7158
all 7159
+ 796 113
= 7161 8
+ 878 815
= 7163 372
imp 7162 7164
imp 789 7165
all 7166
all 7167
all 7168
spec 831 6299 844
spec 7169 6397 7170
spec 7160 57 7171
spec 7154 6397 7172
spec 7148 0 7173
mp 752 7174 850
+ 6298 6298
= 7176 6298
+ 6342 6434
= 7178 6434
imp 1691 7179
imp 855 7180
= 1692 8
= 1694 784
imp 7182 7183
imp 855 7184
all 7185
= 1700 372
imp 1699 7187
imp 874 7188
all 7189
all 7190
+ 795 113
= 7192 8
+ 947 888
= 7194 372
imp 7193 7195
imp 874 7196
all 7197
all 7198
all 7199
spec 904 6298 917
spec 7200 6298 7201
spec 7191 57 7202
spec 7186 6298 7203
spec 7181 8 7204
mp 855 7205 923
spec 1732 20 1753
mp 1110 7207 1164
mp 1110 7208 1164
mp 7177 7206 7209
mp 7144 7175 7210
= 8 746
+ 746 0
= 6000 7213
imp 281 7214
imp 7212 7215
= 6061 11
imp 1014 7217
imp 40 7218
all 7219
spec 350 8 1773
spec 7220 6300 7221
spec 7216 6398 7222
mp 6369 7223 6550
mp 6463 7224 6518
subst 7119 7142 7002 7211 7225
mp 7116 7141 7226
subst 6988 7003 6918 7115 7227
mp 6987 7001 7228
subst 6916 6919 6112 6986 7229
spec 353 6048 593
subst 6913 6914 6112 7230 7231
mp 6889 6912 7232
= 1 6299
spec 2657 6299 2658
= 1 6298
spec 2662 6298 2663
spec 2667 1 2668
mp 2670 7238 2676
mp 7236 7237 7239
mp 7234 7235 7240
mp 6888 7233 7241
subst 6107 6742 6112 6887 7242
subst 6107 6112 6098 6740 7243
mp 6104 6105 7244
intro 7245
mp 6060 6102 7246
+ 6050 0
= 7248 6011
imp 7249 95
all 7250
imp 7251 95
+ 6065 0
= 7253 6026
imp 7254 95
all 7255
imp 7256 95
+ 6026 8
= 6071 7258
imp 7259 95
all 7260
imp 7261 95
imp 6031 7262
imp 7257 7263
+ 6284 0
= 7265 6082
imp 7266 95
all 7267
imp 7268 95
+ 6286 0
+ 6082 8
= 7270 7271
imp 7272 95
all 7273
imp 7274 95
imp 109 7275
imp 7269 7276
all 7277
+ 238 128
+ 7279 0
= 7280 113
imp 7281 95
all 7282
imp 7283 95
+ 7279 20
+ 7285 0
= 7286 136
imp 7287 95
all 7288
imp 7289 95
imp 109 7290
imp 7284 7291
all 7292
all 7293
spec 145 10 593
spec 7294 6038 7295
spec 7278 6038 7296
spec 7264 16 7297
= 259 128
imp 7299 95
all 7300
imp 7301 95
+ 128 8
= 7253 7303
imp 7304 95
all 7305
imp 7306 95
imp 109 7307
imp 7302 7308
= 236 237
imp 7310 95
all 7311
imp 7312 95
+ 6382 0
= 7314 2956
imp 7315 95
all 7316
imp 7317 95
imp 109 7318
imp 7313 7319
all 7320
= 582 113
imp 7322 95
all 7323
imp 7324 95
+ 238 20
+ 7326 0
= 7327 136
imp 7328 95
all 7329
imp 7330 95
imp 109 7331
imp 7325 7332
all 7333
all 7334
spec 145 9 593
spec 7335 20 7336
spec 7321 0 7337
spec 7309 20 7338
mp 303 7339 593
mp 410 7340 593
mp 7252 7298 7341
mp 6024 7342 593
mp 6056 7247 7343
mp 6047 6049 7344
intro 7345
mp 6025 6040 7346
intro 7347
intro 7348
gen 7349
gen 7350
gen 7351
spec 6019 237 7352
spec 6010 128 7353
spec 5992 20 7354
mp 5978 7355 593
mp 567 7356 593
mp 561 593 7357
mp 105 5974 7358
intro 7359
mp 544 593 593
mp 562 7360 7361
intro 7362
mp 547 7363 7361
mp 586 593 7364
intro 7365
mp 594 2841 7366
intro 7367
dne 7368
intro 7369
= 236 362
imp 7371 95
all 7372
imp 7373 95
imp 2834 5985
imp 231 196
all 7376
= 259 8
imp 7378 95
all 7379
imp 7380 95
imp 7381 95
imp 7382 410
spec 343 8 593
spec 7383 0 7384
s 21
+ 7386 0
= 7387 21
imp 7388 95
all 7389
imp 7390 95
spec 173 11 593
+ 9 160
+ 7393 0
= 7394 21
imp 7395 95
all 7396
imp 7397 95
= 7387 7393
imp 7399 95
all 7400
imp 7401 95
s 345
+ 7403 0
+ 160 258
= 7404 7405
imp 7406 95
all 7407
imp 7408 95
+ 7405 0
= 7410 8
imp 7411 95
all 7412
imp 7413 95
= 7404 8
imp 7415 95
all 7416
imp 7417 95
imp 7414 7418
imp 7409 7419
s 365
+ 7421 0
= 7422 20
imp 7423 95
all 7424
imp 7425 95
= 7422 8
imp 7427 95
all 7428
imp 7429 95
imp 109 7430
imp 7426 7431
all 7432
+ 185 9
spec 126 12 593
spec 7433 7434 7435
spec 7420 11 7436
+ 12 57
= 7438 7434
spec 7400 57 593
+ 7386 57
= 7441 0
+ 731 6108
+ 61 7443
= 0 7393
= 7393 0
+ 740 57
+ 61 7447
+ 731 57
+ 54 7449
+ 7448 7450
+ 7447 7449
= 7452 7443
+ 732 57
+ 6115 7454
+ 732 6108
= 7455 7456
+ 61 6115
+ 54 7454
+ 7458 7459
+ 61 7456
= 7460 7461
imp 7457 7462
imp 752 7463
+ 1036 734
= 7465 8
+ 54 734
+ 6183 7467
= 7468 784
imp 7466 7469
imp 752 7470
all 7471
+ 1046 754
= 7473 8
+ 54 754
+ 1171 7475
= 7476 372
imp 7474 7477
imp 789 7478
all 7479
all 7480
+ 1060 113
= 7482 8
+ 1179 815
= 7484 372
imp 7483 7485
imp 789 7486
all 7487
all 7488
all 7489
spec 831 7447 844
spec 7490 7449 7491
spec 7481 57 7492
spec 7472 7443 7493
spec 7464 0 7494
mp 752 7495 850
+ 1212 970
+ 61 6108
= 7497 7498
imp 6637 7499
imp 855 7500
= 6636 8
= 7497 784
imp 7502 7503
imp 855 7504
all 7505
= 7497 372
imp 7502 7507
imp 874 7508
all 7509
all 7510
spec 2176 57 2177
spec 7511 57 7512
spec 7506 6108 7513
spec 7501 8 7514
mp 855 7515 923
mp 6637 7516 6681
mp 7453 7496 7517
= 9 7450
= 185 7448
= 9 6116
+ 6116 0
= 7393 7522
imp 6392 7523
imp 7521 7524
= 160 8
= 258 0
= 7405 11
imp 7527 7528
imp 7526 7529
all 7530
all 6380
spec 351 185 593
spec 7532 9 7533
spec 7531 7448 7534
spec 7525 7450 7535
= 9 0
= 6393 0
+ 54 7447
+ 740 1
+ 61 7540
+ 7539 7541
+ 7447 7540
= 7543 7447
+ 54 6115
+ 61 6298
+ 7545 7546
= 7547 7458
imp 6341 7548
imp 855 7549
= 1447 8
= 6435 784
imp 7551 7552
imp 855 7553
all 7554
= 1453 372
imp 6347 7556
imp 874 7557
all 7558
all 7559
+ 1459 888
= 7561 372
imp 7483 7562
imp 874 7563
all 7564
all 7565
all 7566
spec 904 7447 917
spec 7567 7540 7568
spec 7560 57 7569
spec 7555 7447 7570
spec 7550 0 7571
mp 855 7572 923
spec 1495 8 1515
mp 1110 7574 1164
mp 752 7575 850
mp 7544 7573 7576
= 0 7541
= 57 7539
+ 6395 0
= 6393 7580
imp 105 7581
imp 6476 7582
spec 1543 0 1544
spec 1542 7539 7584
spec 7583 7541 7585
= 57 7447
spec 1552 7447 1554
spec 1558 57 1564
mp 1576 7589 1587
mp 7587 7588 7590
mp 7579 7586 7591
= 0 6397
= 6397 0
+ 0 7540
= 6490 11
= 6298 0
= 6298 2
refl 7540
law 7599
subst 7598 740 1 1312 7600
subst 7597 1109 1 1786 7601
refl 7595
law 7603
subst 7596 7540 1 7602 7604
+ 0 6298
= 6397 7606
refl 7541
law 7608
subst 7607 61 0 1826 7609
subst 7594 7595 2 7605 7610
subst 7594 2 0 1780 7611
subst 7593 7541 0 7612 7609
mp 7578 7592 7613
subst 7538 7542 7448 7577 7614
spec 353 0 593
subst 7537 221 7448 7615 7616
mp 7520 7536 7617
+ 731 1
+ 54 7619
+ 7539 7620
+ 7447 7619
= 7622 7449
+ 6115 6554
= 7624 7454
+ 54 6554
+ 7545 7626
= 7627 7459
imp 7625 7628
imp 1110 7629
= 2126 8
+ 6433 6601
= 7632 1124
imp 7631 7633
imp 1110 7634
all 7635
= 2128 8
+ 1451 1170
= 7638 372
imp 7637 7639
imp 1129 7640
all 7641
all 7642
+ 1459 815
= 7644 372
imp 7483 7645
imp 1129 7646
all 7647
all 7648
all 7649
spec 1157 7447 1158
spec 7650 7619 7651
spec 7643 1 7652
spec 7636 7449 7653
spec 7630 0 7654
mp 1110 7655 1164
spec 2160 8 2180
mp 855 7657 923
mp 752 7658 850
mp 7623 7656 7659
= 8 7620
= 1538 7580
imp 281 7662
imp 6476 7663
spec 6472 7539 6473
spec 7664 7620 7665
mp 7579 7666 7591
= 0 6555
= 6555 0
+ 1 7619
= 6704 5
= 6554 0
= 6554 2
refl 7619
law 7674
subst 7673 731 8 1912 7675
subst 7672 1902 8 1904 7676
refl 7670
law 7678
subst 7671 7619 8 7677 7679
+ 0 6554
= 6555 7681
refl 7620
law 7683
subst 7682 54 1 1323 7684
subst 7669 7670 1896 7680 7685
subst 7669 1896 8 1897 7686
subst 7668 7620 8 7687 7684
mp 7661 7667 7688
subst 6394 7621 7450 7660 7689
subst 6392 6393 7450 7690 6521
mp 7519 7618 7691
subst 7446 7451 7444 7518 7692
refl 7434
law 7694
subst 7445 7434 7444 7693 7695
+ 61 7449
+ 7697 7539
+ 7449 7447
= 7699 7443
+ 7454 6115
= 7701 7456
+ 61 7454
+ 7703 7545
= 7704 7461
imp 7702 7705
imp 752 7706
+ 734 1036
= 7708 8
+ 61 734
+ 7710 6433
= 7711 784
imp 7709 7712
imp 752 7713
all 7714
+ 754 1046
= 7716 8
+ 929 1451
= 7718 372
imp 7717 7719
imp 789 7720
all 7721
all 7722
+ 772 113
= 7724 8
+ 937 815
= 7726 372
imp 7725 7727
imp 789 7728
all 7729
all 7730
all 7731
spec 831 7449 844
spec 7732 7447 7733
spec 7723 57 7734
spec 7715 7443 7735
spec 7707 0 7736
mp 752 7737 850
+ 970 1212
= 7739 7498
imp 6637 7740
imp 752 7741
= 7739 784
imp 7502 7743
imp 752 7744
all 7745
= 7739 372
imp 7502 7747
imp 789 7748
all 7749
all 7750
spec 994 57 995
spec 7751 57 7752
spec 7746 6108 7753
spec 7742 8 7754
mp 752 7755 850
mp 6637 7756 6681
mp 7700 7738 7757
= 12 7697
+ 731 7454
= 7386 7760
+ 7760 0
= 7441 7762
imp 1549 7763
imp 7761 7764
= 7403 8
+ 7403 57
= 7767 11
imp 1549 7768
imp 7766 7769
all 7770
= 7421 8
+ 7421 20
= 7773 11
imp 281 7774
imp 7772 7775
all 7776
all 7777
spec 351 12 593
spec 7778 57 7779
spec 7771 7697 7780
spec 7765 7539 7781
= 7386 0
+ 57 11
+ 57 21
= 7785 0
+ 61 7619
+ 7539 7787
+ 61 6554
+ 7545 7789
= 7790 7703
imp 7625 7791
imp 855 7792
+ 61 1032
+ 6433 7794
= 7795 784
imp 7631 7796
imp 855 7797
all 7798
= 2131 372
imp 7637 7800
imp 874 7801
all 7802
all 7803
spec 7567 7619 7568
spec 7804 57 7805
spec 7799 7449 7806
spec 7793 0 7807
mp 855 7808 923
mp 7623 7809 7659
= 11 7787
= 7785 7580
imp 2536 7812
imp 6476 7813
= 345 0
+ 57 345
= 7816 11
imp 7815 7817
imp 1531 7818
all 7819
spec 1543 11 1544
spec 7820 7539 7821
spec 7814 7787 7822
mp 7579 7823 7591
+ 7620 7541
+ 7619 7540
= 7826 7619
+ 6554 6298
= 7828 6554
+ 7626 7546
= 7830 7789
imp 7829 7831
imp 855 7832
= 2291 8
+ 6601 6434
= 7835 784
imp 7834 7836
imp 855 7837
all 7838
= 2293 8
= 2295 372
imp 7840 7841
imp 874 7842
all 7843
all 7844
+ 1057 113
= 7846 8
+ 1178 888
= 7848 372
imp 7847 7849
imp 874 7850
all 7851
all 7852
all 7853
spec 904 7619 917
spec 7854 7540 7855
spec 7845 57 7856
spec 7839 7619 7857
spec 7833 0 7858
mp 855 7859 923
spec 2322 8 2334
mp 752 7861 850
mp 1110 7862 1164
mp 7827 7860 7863
= 20 6555
+ 6555 0
= 21 7866
imp 105 7867
imp 7865 7868
spec 349 7620 2638
spec 7869 7541 7870
mp 7661 7871 7688
mp 7578 7872 7613
subst 2536 7825 7787 7864 7873
mp 7811 7824 7874
subst 7786 7788 7697 7810 7875
spec 353 11 593
subst 7783 7784 7697 7876 7877
mp 7759 7782 7878
mp 7579 7879 7591
subst 7442 7698 7444 7758 7880
subst 7442 7444 7434 7696 7881
mp 7439 7440 7882
intro 7883
mp 7402 7437 7884
= 7410 136
imp 7886 95
all 7887
imp 7888 95
imp 7381 7889
imp 303 7890
all 7309
= 236 113
imp 7893 95
all 7894
imp 7895 95
= 7314 136
imp 7897 95
all 7898
imp 7899 95
imp 109 7900
imp 7896 7901
all 7902
all 7903
spec 145 185 593
spec 7904 8 7905
spec 7892 9 7906
spec 7891 0 7907
mp 231 7908 593
mp 178 7909 593
mp 7398 7885 7910
mp 7391 7392 7911
intro 7912
mp 341 7385 7913
intro 7914
gen 7915
gen 7916
spec 7377 237 7917
spec 7375 113 7918
mp 7374 7919 593
mp 531 593 7920
mp 532 7370 7921
intro 7922
= 221 598
imp 7924 95
all 7925
imp 7926 95
imp 2834 7927
imp 231 479
all 7929
= 28 1
imp 7931 95
all 7932
imp 7933 95
imp 7934 95
spec 657 1 658
s 1847
+ 7937 0
= 7938 1847
imp 7939 95
all 7940
imp 7941 95
spec 173 1902 593
+ 9 20
+ 7944 0
= 7945 1847
imp 7946 95
all 7947
imp 7948 95
= 7938 7944
imp 7950 95
all 7951
imp 7952 95
s 1287
+ 7954 0
+ 160 113
= 7955 7956
imp 7957 95
all 7958
imp 7959 95
+ 7956 0
= 7961 8
imp 7962 95
all 7963
imp 7964 95
= 7955 8
imp 7966 95
all 7967
imp 7968 95
imp 7965 7969
imp 7960 7970
s 4273
+ 7972 0
= 7973 20
imp 7974 95
all 7975
imp 7976 95
= 7973 8
imp 7978 95
all 7979
imp 7980 95
imp 109 7981
imp 7977 7982
all 7983
+ 185 8
s 1902
spec 126 7986 593
spec 7984 7985 7987
spec 7971 1902 7988
+ 7986 0
= 7990 7985
spec 7951 0 593
+ 7937 8
= 7993 0
= 0 7944
= 7944 0
+ 7448 7620
+ 7458 7626
= 7998 7703
imp 7625 7999
imp 752 8000
+ 6183 6601
= 8002 784
imp 7631 8003
imp 752 8004
all 8005
+ 1171 1170
= 8007 372
imp 7637 8008
imp 789 8009
all 8010
all 8011
spec 7490 7619 7491
spec 8012 57 8013
spec 8006 7449 8014
spec 8001 0 8015
mp 752 8016 850
mp 7623 8017 7659
= 7944 7522
imp 281 8019
imp 7521 8020
= 7956 11
imp 1014 8022
imp 7526 8023
all 8024
spec 7532 8 7533
spec 8025 7448 8026
spec 8021 7620 8027
mp 7520 8028 7617
mp 7661 8029 7688
subst 7996 7997 7697 8018 8030
refl 7985
law 8032
subst 7995 7985 7697 8031 8033
+ 7450 7541
+ 7449 7540
= 8036 7449
+ 7454 6298
= 8038 7454
+ 7459 7546
= 8040 7703
imp 8039 8041
imp 855 8042
= 925 8
+ 7467 6434
= 8045 784
imp 8044 8046
imp 855 8047
all 8048
= 927 8
+ 7475 1452
= 8051 372
imp 8050 8052
imp 874 8053
all 8054
all 8055
+ 54 772
+ 8057 888
= 8058 372
imp 7725 8059
imp 874 8060
all 8061
all 8062
all 8063
spec 904 7449 917
spec 8064 7540 8065
spec 8056 57 8066
spec 8049 7449 8067
spec 8043 0 8068
mp 855 8069 923
spec 975 8 998
mp 752 8071 850
mp 752 8072 850
mp 8037 8070 8073
= 7986 7450
+ 740 7454
= 7937 8076
+ 8076 0
= 7993 8078
imp 105 8079
imp 8077 8080
= 7954 8
+ 7954 20
= 8083 11
imp 281 8084
imp 8082 8085
all 8086
= 7972 8
+ 7972 20
= 8089 11
imp 281 8090
imp 8088 8091
all 8092
all 8093
spec 351 7986 593
spec 8094 0 8095
spec 8087 7450 8096
spec 8081 7541 8097
= 7937 0
+ 57 1902
+ 57 1847
= 8101 0
= 1902 7620
= 1847 0
= 8101 7580
imp 8104 8105
imp 6476 8106
= 1287 0
+ 57 1287
= 8109 11
imp 8108 8110
imp 1531 8111
all 8112
spec 1543 1902 1544
spec 8113 7539 8114
spec 8107 7620 8115
mp 7579 8116 7591
+ 54 7540
+ 7620 8118
+ 54 6298
+ 7626 8120
= 8121 7626
imp 7829 8122
imp 1110 8123
+ 6601 6342
= 8125 1124
imp 7834 8126
imp 1110 8127
all 8128
+ 1170 930
= 8130 372
imp 7840 8131
imp 1129 8132
all 8133
all 8134
+ 1178 815
= 8136 372
imp 7847 8137
imp 1129 8138
all 8139
all 8140
all 8141
spec 1157 7619 1158
spec 8142 7540 8143
spec 8135 1 8144
spec 8129 7619 8145
spec 8124 0 8146
mp 1110 8147 1164
mp 7827 8148 7863
= 1 8118
= 1847 7866
imp 2020 8151
imp 7865 8152
= 1287 11
imp 2020 8154
imp 280 8155
all 8156
spec 2636 1 2637
spec 8157 7620 8158
spec 8153 8118 8159
mp 7661 8160 7688
= 1 7540
spec 2657 7540 2658
spec 2662 1 2663
mp 2670 8164 2676
mp 8162 8163 8165
mp 8150 8161 8166
subst 8104 8119 7620 8149 8167
mp 8103 8117 8168
subst 8102 7621 7450 7660 8169
spec 353 1902 593
subst 8099 8100 7450 8170 8171
mp 8075 8098 8172
mp 7578 8173 7613
subst 7994 8035 7697 8074 8174
subst 7994 7697 7985 8034 8175
mp 7991 7992 8176
intro 8177
mp 7953 7989 8178
= 7961 136
imp 8180 95
all 8181
imp 8182 95
imp 122 8183
imp 303 8184
spec 7892 8 7906
spec 8185 1 8186
mp 231 8187 593
mp 7934 8188 593
mp 7949 8179 8189
mp 7942 7943 8190
intro 8191
mp 7935 7936 8192
intro 8193
gen 8194
gen 8195
spec 7930 237 8196
spec 7928 128 8197
mp 5978 8198 593
mp 522 593 8199
mp 526 7923 8200
intro 8201
mp 592 593 8202
= 582 598
imp 8204 95
all 8205
imp 8206 95
= 365 362
= 0 540
imp 8209 5903
imp 8208 8210
imp 8207 8211
= 604 615
imp 8213 95
all 8214
imp 8215 95
= 2956 598
= 0 595
= 621 8
imp 8219 95
all 8220
imp 8221 95
imp 8218 8222
imp 8217 8223
imp 8216 8224
all 8225
= 259 633
imp 8227 95
all 8228
imp 8229 95
= 21 615
= 0 612
= 2873 8
imp 8233 95
all 8234
imp 8235 95
imp 8232 8236
imp 8231 8237
imp 8230 8238
all 8239
all 8240
= 259 2891
imp 8242 95
all 8243
imp 8244 95
= 21 633
= 0 630
= 236 8
imp 8248 95
all 8249
imp 8250 95
imp 8247 8251
imp 8246 8252
imp 8245 8253
all 8254
all 8255
all 8256
= 21 128
imp 8258 8252
imp 263 8259
all 8260
all 8261
all 8262
all 8263
= 11 128
imp 8265 95
all 8266
imp 8267 95
imp 8268 95
spec 233 0 593
spec 232 113 8270
+ 237 345
+ 8272 8
+ 8273 128
s 8274
+ 8275 0
= 8276 8274
imp 8277 95
all 8278
imp 8279 95
+ 128 21
+ 8281 0
+ 8282 113
spec 173 8283 593
+ 258 237
+ 8285 546
+ 8286 8
+ 8287 0
= 8288 8274
imp 8289 95
all 8290
imp 8291 95
= 8276 8287
imp 8293 95
all 8294
imp 8295 95
+ 362 365
+ 8297 20
+ 8298 237
s 8299
+ 8300 0
+ 235 362
+ 8302 540
+ 8303 20
= 8301 8304
imp 8305 95
all 8306
imp 8307 95
+ 8304 0
= 8309 8
imp 8310 95
all 8311
imp 8312 95
= 8301 8
imp 8314 95
all 8315
imp 8316 95
imp 8313 8317
imp 8308 8318
+ 237 128
+ 598 8320
+ 8321 113
+ 8322 362
s 8323
+ 8324 0
= 8325 20
imp 8326 95
all 8327
imp 8328 95
= 8325 8
imp 8330 95
all 8331
imp 8332 95
imp 109 8333
imp 8329 8334
all 8335
+ 160 128
+ 8337 630
+ 8338 0
s 8283
spec 126 8340 593
spec 8336 8339 8341
spec 8319 8283 8342
+ 8340 1
= 8344 8339
spec 8294 1 593
+ 8275 1
= 8347 0
+ 61 2018
= 0 8287
= 8287 0
+ 54 2018
+ 740 1599
+ 61 8353
+ 8352 8354
+ 2018 8353
= 8356 2018
+ 732 1945
+ 8358 3032
= 8359 8358
+ 54 8358
+ 61 3032
+ 8361 8362
+ 61 8358
= 8363 8364
imp 8360 8365
imp 855 8366
+ 733 1955
+ 8368 3040
= 8369 8
+ 54 8368
+ 8371 3114
= 8372 784
imp 8370 8373
imp 855 8374
all 8375
+ 753 1966
+ 8377 3054
= 8378 8
+ 54 8377
+ 8380 3123
= 8381 372
imp 8379 8382
imp 874 8383
all 8384
all 8385
+ 790 3067
+ 771 8387
+ 8388 113
= 8389 8
+ 54 8388
+ 8391 888
= 8392 372
imp 8390 8393
imp 874 8394
all 8395
all 8396
all 8397
spec 904 2018 917
spec 8398 8353 8399
spec 8386 57 8400
spec 8376 2018 8401
spec 8367 0 8402
mp 855 8403 923
= 1946 1945
= 1950 1948
imp 8405 8406
imp 752 8407
= 1960 784
imp 1957 8409
imp 752 8410
all 8411
+ 1966 1631
= 8413 8
+ 1969 3165
= 8415 372
imp 8414 8416
imp 789 8417
all 8418
all 8419
+ 8387 113
= 8421 8
+ 61 8387
+ 8423 815
= 8424 372
imp 8422 8425
imp 789 8426
all 8427
all 8428
all 8429
spec 831 762 844
spec 8430 1599 8431
spec 8420 57 8432
spec 8412 762 8433
spec 8408 8 8434
mp 752 8435 850
= 1988 1987
imp 3197 8437
imp 752 8438
= 1994 784
imp 876 8440
imp 752 8441
all 8442
+ 2000 1676
= 8444 372
imp 3204 8445
imp 789 8446
all 8447
all 8448
+ 3067 113
= 8450 8
+ 61 3067
+ 8452 815
= 8453 372
imp 8451 8454
imp 789 8455
all 8456
all 8457
all 8458
spec 831 755 844
spec 8459 759 8460
spec 8449 57 8461
spec 8443 755 8462
spec 8439 20 8463
mp 752 8464 850
= 939 937
imp 3236 8466
imp 752 8467
= 948 784
imp 945 8469
imp 752 8470
all 8471
= 3243 372
imp 3242 8473
imp 789 8474
all 8475
all 8476
+ 3066 113
= 8478 8
+ 3250 815
= 8480 372
imp 8479 8481
imp 789 8482
all 8483
all 8484
all 8485
spec 831 754 844
spec 8486 758 8487
spec 8477 57 8488
spec 8472 754 8489
spec 8468 113 8490
mp 752 8491 850
spec 975 128 998
mp 752 8493 850
mp 752 8494 850
mp 928 8492 8495
mp 857 8465 8496
mp 1939 8436 8497
mp 8357 8404 8498
= 0 8354
= 8338 8352
+ 740 8358
= 8286 8502
+ 8502 0
= 8287 8504
imp 105 8505
imp 8503 8506
= 8303 8
= 8304 11
imp 281 8509
imp 8508 8510
all 8511
+ 238 598
+ 8513 2718
= 8514 8
+ 8514 20
= 8516 11
imp 281 8517
imp 8515 8518
all 8519
all 8520
spec 351 8338 593
spec 8521 0 8522
spec 8512 8352 8523
spec 8507 8354 8524
= 8286 0
+ 743 754
+ 732 8527
+ 740 8528
+ 54 8529
+ 731 1346
+ 54 8531
+ 8530 8532
+ 8529 8531
= 8534 2018
+ 757 772
+ 733 8536
+ 355 8537
+ 8538 5290
= 8539 8358
+ 54 8538
+ 54 5290
+ 8541 8542
= 8543 8361
imp 8540 8544
imp 1110 8545
+ 775 791
+ 753 8547
+ 743 8548
+ 8549 5297
= 8550 8
+ 54 8549
+ 8552 5354
= 8553 1124
imp 8551 8554
imp 1110 8555
all 8556
+ 794 809
+ 771 8558
+ 757 8559
+ 8560 5308
= 8561 8
+ 54 8560
+ 8563 5362
= 8564 372
imp 8562 8565
imp 1129 8566
all 8567
all 8568
+ 1382 3066
+ 790 8570
+ 775 8571
+ 8572 113
= 8573 8
+ 54 8572
+ 8575 815
= 8576 372
imp 8574 8577
imp 1129 8578
all 8579
all 8580
all 8581
spec 1157 8529 1158
spec 8582 8531 8583
spec 8569 1 8584
spec 8557 2018 8585
spec 8546 0 8586
mp 1110 8587 1164
+ 8528 1346
= 8589 762
+ 8537 1358
= 8591 1945
+ 54 8537
+ 8593 1362
= 8594 1948
imp 8592 8595
imp 855 8596
+ 8548 1371
= 8598 8
+ 54 8548
+ 8600 1375
= 8601 784
imp 8599 8602
imp 855 8603
all 8604
+ 8559 3982
= 8606 8
+ 54 8559
+ 8608 5402
= 8609 372
imp 8607 8610
imp 874 8611
all 8612
all 8613
+ 8571 113
= 8615 8
+ 54 8571
+ 8617 888
= 8618 372
imp 8616 8619
imp 874 8620
all 8621
all 8622
all 8623
spec 904 8528 917
spec 8624 1346 8625
spec 8614 57 8626
spec 8605 762 8627
spec 8597 8 8628
mp 855 8629 923
+ 8527 1345
= 8631 755
+ 8536 1357
= 8633 773
+ 61 8536
+ 8635 1415
= 8636 1987
imp 8634 8637
imp 752 8638
+ 8547 1370
= 8640 8
+ 61 8547
+ 8642 1424
= 8643 784
imp 8641 8644
imp 752 8645
all 8646
+ 8558 3981
= 8648 8
+ 61 8558
+ 8650 4124
= 8651 372
imp 8649 8652
imp 789 8653
all 8654
all 8655
+ 8570 113
= 8657 8
+ 61 8570
+ 8659 815
= 8660 372
imp 8658 8661
imp 789 8662
all 8663
all 8664
all 8665
spec 831 8527 844
spec 8666 1345 8667
spec 8656 57 8668
spec 8647 755 8669
spec 8639 20 8670
mp 752 8671 850
+ 8057 1460
= 8673 937
imp 3236 8674
imp 855 8675
+ 54 791
+ 8677 1469
= 8678 784
imp 945 8679
imp 855 8680
all 8681
+ 54 809
+ 8683 4163
= 8684 372
imp 3242 8685
imp 874 8686
all 8687
all 8688
+ 54 3066
+ 8690 888
= 8691 372
imp 8479 8692
imp 874 8693
all 8694
all 8695
all 8696
spec 904 754 917
spec 8697 758 8698
spec 8689 57 8699
spec 8682 754 8700
spec 8676 113 8701
mp 855 8702 923
mp 928 8703 8495
mp 8632 8672 8704
mp 8590 8630 8705
mp 8535 8588 8706
= 630 8532
= 8337 8530
+ 740 8538
= 8285 8710
+ 8710 0
= 8286 8712
imp 1532 8713
imp 8711 8714
= 8302 8
= 8303 11
imp 5492 8717
imp 8716 8718
all 8719
= 8513 8
+ 8513 20
= 8722 11
imp 281 8723
imp 8721 8724
all 8725
all 8726
spec 351 8337 593
spec 8727 630 8728
spec 8720 8530 8729
spec 8715 8532 8730
= 8285 0
+ 732 1343
+ 740 8733
+ 54 8734
+ 54 1248
+ 8735 8736
+ 8734 1248
= 8738 8529
+ 733 1355
+ 355 8740
+ 8741 3313
= 8742 8538
+ 54 8741
+ 54 3313
+ 8744 8745
= 8746 8541
imp 8743 8747
imp 1110 8748
+ 753 1368
+ 743 8750
+ 8751 3321
= 8752 8
+ 54 8751
+ 8754 3393
= 8755 1124
imp 8753 8756
imp 1110 8757
all 8758
+ 771 1384
+ 757 8760
+ 8761 3335
= 8762 8
+ 54 8761
+ 8764 3401
= 8765 372
imp 8763 8766
imp 1129 8767
all 8768
all 8769
+ 790 3994
+ 775 8771
+ 8772 113
= 8773 8
+ 54 8772
+ 8775 815
= 8776 372
imp 8774 8777
imp 1129 8778
all 8779
all 8780
all 8781
spec 1157 8734 1158
spec 8782 1248 8783
spec 8770 1 8784
spec 8759 8529 8785
spec 8749 0 8786
mp 1110 8787 1164
+ 8733 1045
= 8789 8528
+ 8740 1059
= 8791 8537
+ 54 8740
+ 8793 1065
= 8794 8593
imp 8792 8795
imp 1110 8796
+ 8750 1074
= 8798 8
+ 54 8750
+ 8800 1080
= 8801 1124
imp 8799 8802
imp 1110 8803
all 8804
+ 8760 1090
= 8806 8
+ 54 8760
+ 8808 1093
= 8809 372
imp 8807 8810
imp 1129 8811
all 8812
all 8813
+ 8771 113
= 8815 8
+ 54 8771
+ 8817 815
= 8818 372
imp 8816 8819
imp 1129 8820
all 8821
all 8822
all 8823
spec 1157 8733 1158
spec 8824 1045 8825
spec 8814 1 8826
spec 8805 8528 8827
spec 8797 8 8828
mp 1110 8829 1164
+ 1343 1044
= 8831 8527
+ 1355 1058
= 8833 8536
+ 61 1355
+ 8835 1121
= 8836 8635
imp 8834 8837
imp 752 8838
+ 1368 1073
= 8840 8
+ 61 1368
+ 8842 1132
= 8843 784
imp 8841 8844
imp 752 8845
all 8846
+ 1384 1089
= 8848 8
+ 61 1384
+ 8850 1142
= 8851 372
imp 8849 8852
imp 789 8853
all 8854
all 8855
+ 3994 113
= 8857 8
+ 61 3994
+ 8859 815
= 8860 372
imp 8858 8861
imp 789 8862
all 8863
all 8864
all 8865
spec 831 1343 844
spec 8866 1044 8867
spec 8856 57 8868
spec 8847 8527 8869
spec 8839 20 8870
mp 752 8871 850
+ 1459 1178
= 8873 8057
imp 3517 8874
imp 1110 8875
+ 1468 1187
= 8877 1124
imp 2144 8878
imp 1110 8879
all 8880
+ 1478 1197
= 8882 372
imp 3524 8883
imp 1129 8884
all 8885
all 8886
+ 3346 113
= 8888 8
+ 4171 815
= 8890 372
imp 8889 8891
imp 1129 8892
all 8893
all 8894
all 8895
spec 1157 1046 1158
spec 8896 1043 8897
spec 8887 1 8898
spec 8881 754 8899
spec 8876 113 8900
mp 1110 8901 1164
spec 2160 128 2180
mp 855 8903 923
mp 752 8904 850
mp 2129 8902 8905
mp 8832 8872 8906
mp 8790 8830 8907
mp 8739 8788 8908
= 128 8736
= 160 8735
+ 740 8741
= 258 8912
+ 8912 0
= 8285 8914
imp 2521 8915
imp 8913 8916
= 8302 11
imp 4209 8918
imp 6381 8919
all 8920
= 238 8
= 7326 11
imp 281 8923
imp 8922 8924
all 8925
all 8926
spec 351 160 593
spec 8927 128 8928
spec 8921 8735 8929
spec 8917 8736 8930
= 986 0
+ 54 1524
+ 54 1893
+ 8933 8934
+ 1524 1893
= 8936 8734
+ 355 778
+ 3958 8938
= 8939 8741
+ 54 3958
+ 54 8938
+ 8941 8942
= 8943 8744
imp 8940 8944
imp 1110 8945
+ 743 797
+ 3967 8947
= 8948 8
+ 54 8947
+ 4036 8950
= 8951 1124
imp 8949 8952
imp 1110 8953
all 8954
+ 757 2393
+ 3979 8956
= 8957 8
+ 54 8956
+ 4044 8959
= 8960 372
imp 8958 8961
imp 1129 8962
all 8963
all 8964
+ 3996 113
= 8966 8
+ 4053 815
= 8968 372
imp 8967 8969
imp 1129 8970
all 8971
all 8972
all 8973
spec 1157 1524 1158
spec 8974 1893 8975
spec 8965 1 8976
spec 8955 8734 8977
spec 8946 0 8978
mp 1110 8979 1164
+ 1344 760
= 8981 8733
+ 1356 778
= 8983 8740
+ 1361 782
= 8985 8793
imp 8984 8986
imp 1110 8987
+ 1369 797
= 8989 8
+ 1374 801
= 8991 1124
imp 8990 8992
imp 1110 8993
all 8994
+ 1385 2393
= 8996 8
+ 1388 2561
= 8998 372
imp 8997 8999
imp 1129 9000
all 9001
all 9002
+ 3995 113
= 9004 8
+ 4093 815
= 9006 372
imp 9005 9007
imp 1129 9008
all 9009
all 9010
all 9011
spec 1157 1344 1158
spec 9012 760 9013
spec 9003 1 9014
spec 8995 8733 9015
spec 8988 8 9016
mp 1110 9017 1164
+ 1343 759
= 9019 1343
+ 1355 777
= 9021 1355
+ 1414 868
= 9023 8835
imp 9022 9024
imp 855 9025
+ 1368 796
= 9027 8
+ 1423 878
= 9029 784
imp 9028 9030
imp 855 9031
all 9032
+ 1384 1630
= 9034 8
+ 1433 2433
= 9036 372
imp 9035 9037
imp 874 9038
all 9039
all 9040
+ 4132 888
= 9042 372
imp 8858 9043
imp 874 9044
all 9045
all 9046
all 9047
spec 904 1343 917
spec 9048 759 9049
spec 9041 57 9050
spec 9033 1343 9051
spec 9026 20 9052
mp 855 9053 923
+ 1459 938
= 9055 1459
imp 4156 9056
imp 1110 9057
+ 1468 947
= 9059 1124
imp 1467 9060
imp 1110 9061
all 9062
+ 1478 1715
= 9064 372
imp 4162 9065
imp 1129 9066
all 9067
all 9068
spec 8896 758 8897
spec 9069 1 9070
spec 9063 1046 9071
spec 9058 113 9072
mp 1110 9073 1164
spec 1495 128 1515
mp 1110 9075 1164
mp 752 9076 850
mp 1450 9074 9077
mp 9020 9054 9078
mp 8982 9018 9079
mp 8937 8980 9080
= 20 8934
= 57 8933
+ 3959 0
= 986 9084
imp 1014 9085
imp 4218 9086
= 3956 11
imp 1768 9088
imp 1531 9089
all 9090
spec 1543 20 1544
spec 9091 8933 9092
spec 9087 8934 9093
spec 1552 1524 1554
= 57 1344
spec 1558 1344 1564
= 57 1343
spec 1568 1343 1574
= 57 1046
spec 1578 1046 1584
spec 4228 57 4234
mp 1576 9102 1587
mp 9100 9101 9103
mp 9098 9099 9104
mp 9096 9097 9105
mp 1525 9095 9106
mp 9083 9094 9107
+ 740 8938
= 0 9109
= 9109 0
+ 1 1893
+ 1 8938
= 9113 5
= 8938 0
+ 1 778
= 9116 5
= 778 0
+ 113 777
= 9119 114
= 777 0
= 3893 5
= 776 0
= 776 2
refl 758
law 9125
subst 9124 757 1 3908 9126
subst 9123 1109 1 1786 9127
refl 1792
law 9129
subst 9122 758 1 9128 9130
+ 0 776
= 777 9132
refl 759
law 9134
subst 9133 743 1 1796 9135
subst 9121 1792 1109 9131 9136
subst 9121 1109 1 1786 9137
refl 1906
law 9139
subst 9120 759 1 9138 9140
+ 0 777
= 778 9142
refl 760
law 9144
subst 9143 732 20 1857 9145
subst 9118 1906 1847 9141 9146
subst 9118 1847 20 1849 9147
refl 1899
law 9149
subst 9117 760 20 9148 9150
+ 0 778
= 8938 9152
refl 1893
law 9154
subst 9153 740 1 1312 9155
subst 9115 1899 1837 9151 9156
subst 9115 1837 20 1838 9157
refl 9112
law 9159
subst 9114 1893 20 9158 9160
+ 0 8938
= 9109 9162
refl 8934
law 9164
subst 9163 54 1 1323 9165
subst 9111 9112 1837 9161 9166
subst 9111 1837 20 1838 9167
subst 9110 8934 20 9168 9165
mp 9082 9108 9169
subst 8932 8935 8735 9081 9170
spec 353 20 593
subst 7527 1538 8735 9171 9172
mp 8911 8931 9173
= 0 3314
= 3314 0
+ 1 1248
= 4590 5
= 3313 0
= 4594 5
= 1059 0
= 4598 5
= 1058 0
= 4602 5
= 1057 0
= 1057 2
refl 1043
law 9187
subst 9186 753 128 4283 9188
subst 9185 4273 128 4275 9189
refl 1284
law 9191
subst 9184 1043 128 9190 9192
+ 0 1057
= 1058 9194
refl 1044
law 9196
subst 9195 743 1 1796 9197
subst 9183 1284 4255 9193 9198
subst 9183 4255 128 4256 9199
refl 1280
law 9201
subst 9182 1044 128 9200 9202
+ 0 1058
= 1059 9204
refl 1045
law 9206
subst 9205 355 1 1301 9207
subst 9181 1280 4255 9203 9208
subst 9181 4255 128 4256 9209
refl 1276
law 9211
subst 9180 1045 128 9210 9212
+ 0 1059
= 3313 9214
refl 1248
law 9216
subst 9215 740 1 1312 9217
subst 9179 1276 4255 9213 9218
subst 9179 4255 128 4256 9219
refl 9177
law 9221
subst 9178 1248 128 9220 9222
+ 0 3313
= 3314 9224
refl 8736
law 9226
subst 9225 54 1 1323 9227
subst 9176 9177 4255 9223 9228
subst 9176 4255 128 4256 9229
subst 9175 8736 128 9230 9227
mp 8910 9174 9231
subst 8732 8737 8530 8909 9232
mp 8709 8731 9233
+ 54 1762
+ 54 1834
+ 9235 9236
+ 1762 1834
= 9238 8531
+ 54 3592
+ 54 3961
+ 9240 9241
= 9242 8542
imp 5626 9243
imp 1110 9244
= 5627 8
= 5629 1124
imp 9246 9247
imp 1110 9248
all 9249
= 5635 372
imp 5634 9251
imp 1129 9252
all 9253
all 9254
+ 3626 113
= 9256 8
+ 3682 815
= 9258 372
imp 9257 9259
imp 1129 9260
all 9261
all 9262
all 9263
spec 1157 1762 1158
spec 9264 1834 9265
spec 9255 1 9266
spec 9250 8531 9267
spec 9245 0 9268
mp 1110 9269 1164
= 1613 1362
imp 5653 9271
imp 752 9272
= 1623 784
imp 1620 9274
imp 752 9275
all 9276
= 5660 372
imp 5659 9278
imp 789 9279
all 9280
all 9281
+ 3074 113
= 9283 8
+ 3725 815
= 9285 372
imp 9284 9286
imp 789 9287
all 9288
all 9289
all 9290
spec 831 1599 844
spec 9291 1346 9292
spec 9282 57 9293
spec 9277 1346 9294
spec 9273 8 9295
mp 752 9296 850
= 1660 1415
imp 5678 9298
imp 1110 9299
= 1668 1124
imp 1666 9301
imp 1110 9302
all 9303
= 5685 372
imp 5684 9305
imp 1129 9306
all 9307
all 9308
+ 3073 113
= 9310 8
+ 3213 815
= 9312 372
imp 9311 9313
imp 1129 9314
all 9315
all 9316
all 9317
spec 1157 759 1158
spec 9318 1345 9319
spec 9309 1 9320
spec 9304 1345 9321
spec 9300 20 9322
mp 1110 9323 1164
= 1700 1460
imp 5703 9325
imp 855 9326
= 1707 784
imp 1706 9328
imp 855 9329
all 9330
= 5710 372
imp 5709 9332
imp 874 9333
all 9334
all 9335
+ 3072 113
= 9337 8
+ 3251 888
= 9339 372
imp 9338 9340
imp 874 9341
all 9342
all 9343
all 9344
spec 904 758 917
spec 9345 758 9346
spec 9336 57 9347
spec 9331 758 9348
spec 9327 113 9349
mp 855 9350 923
spec 1732 128 1753
mp 1110 9352 1164
mp 1110 9353 1164
mp 1693 9351 9354
mp 1651 9324 9355
mp 1601 9297 9356
mp 9239 9270 9357
= 113 9236
= 8 9235
= 20 3593
+ 3593 0
= 546 9362
imp 1768 9363
imp 9361 9364
= 540 11
imp 2521 9366
imp 280 9367
all 9368
spec 2636 113 2637
spec 9369 9235 9370
spec 9365 9236 9371
= 0 3593
= 3593 0
+ 1 1762
= 3881 5
= 3592 0
= 3885 28
= 1608 0
= 3889 5
refl 1788
law 9381
subst 9380 759 1 9138 9382
= 1608 9142
refl 1599
law 9385
subst 9384 355 1 1301 9386
subst 9379 1788 1109 9383 9387
subst 9379 1109 1 1786 9388
refl 1782
law 9390
subst 9378 1599 1 9389 9391
+ 0 1608
= 3592 9393
refl 1762
law 9395
subst 9394 731 8 1912 9396
subst 9377 1782 1902 9392 9397
subst 9377 1902 8 1904 9398
refl 9375
law 9400
subst 9376 1762 8 9399 9401
+ 0 3592
= 3593 9403
refl 9235
law 9405
subst 9404 54 1 1323 9406
subst 9374 9375 1896 9402 9407
subst 9374 1896 8 1897 9408
subst 9373 9235 8 9409 9406
mp 9360 9372 9410
= 0 3962
= 3962 0
+ 1 1834
= 4261 5
= 3961 0
= 4265 5
= 1358 0
= 4269 5
= 1357 0
= 4276 129
refl 1851
law 9422
subst 9421 758 1 9128 9423
= 1357 9132
refl 1345
law 9426
subst 9425 733 113 1291 9427
subst 9420 1851 1287 9424 9428
subst 9420 1287 113 1289 9429
refl 1844
law 9431
subst 9419 1345 113 9430 9432
+ 0 1357
= 1358 9434
refl 1346
law 9436
subst 9435 355 1 1301 9437
subst 9418 1844 1227 9433 9438
subst 9418 1227 113 1274 9439
refl 1840
law 9441
subst 9417 1346 113 9440 9442
+ 0 1358
= 3961 9444
refl 1834
law 9446
subst 9445 740 1 1312 9447
subst 9416 1840 1227 9443 9448
subst 9416 1227 113 1274 9449
refl 9414
law 9451
subst 9415 1834 113 9450 9452
+ 0 3961
= 3962 9454
refl 9236
law 9456
subst 9455 54 1 1323 9457
subst 9413 9414 1227 9453 9458
subst 9413 1227 113 1274 9459
subst 9412 9236 113 9460 9457
mp 9359 9411 9461
subst 1532 9237 8532 9358 9462
mp 8708 9234 9463
subst 8526 8533 8352 8707 9464
mp 8501 8525 9465
= 0 3033
= 3033 0
+ 0 8353
= 4723 11
= 3032 0
+ 1 1599
= 4678 5
refl 9472
law 9474
subst 9473 1599 1 9389 9475
= 3032 9393
refl 8353
law 9478
subst 9477 740 1 1312 9479
subst 9471 9472 1109 9476 9480
subst 9471 1109 1 1786 9481
refl 9469
law 9483
subst 9470 8353 1 9482 9484
+ 0 3032
= 3033 9486
refl 8354
law 9488
subst 9487 61 0 1826 9489
subst 9468 9469 2 9485 9490
subst 9468 2 0 1780 9491
subst 9467 8354 0 9492 9489
mp 8500 9466 9493
subst 8351 8355 8349 8499 9494
refl 8339
law 9496
subst 8350 8339 8349 9495 9497
+ 54 8353
+ 8349 9499
+ 54 3032
+ 8364 9501
= 9502 8364
imp 8360 9503
imp 752 9504
+ 61 8368
+ 9506 4398
= 9507 784
imp 8370 9508
imp 752 9509
all 9510
+ 61 8377
+ 9512 4405
= 9513 372
imp 8379 9514
imp 789 9515
all 9516
all 9517
+ 61 8388
+ 9519 815
= 9520 372
imp 8390 9521
imp 789 9522
all 9523
all 9524
all 9525
spec 831 2018 844
spec 9526 8353 9527
spec 9518 57 9528
spec 9511 2018 9529
spec 9505 0 9530
mp 752 9531 850
mp 8357 9532 8498
= 1 9499
= 8340 8349
+ 731 8358
= 8275 9536
+ 9536 0
= 8347 9538
imp 2020 9539
imp 9537 9540
= 8300 8
+ 8300 1
= 9543 11
imp 2020 9544
imp 9542 9545
all 9546
= 8324 8
+ 8324 20
= 9549 11
imp 281 9550
imp 9548 9551
all 9552
all 9553
spec 351 8340 593
spec 9554 1 9555
spec 9547 8349 9556
spec 9541 9499 9557
= 8275 0
+ 57 8283
+ 57 8274
= 9561 0
+ 731 2053
+ 61 9563
+ 8933 9564
+ 1524 9563
= 9566 2018
+ 732 2062
+ 3958 9568
= 9569 8358
+ 61 9568
+ 8941 9571
= 9572 8364
imp 9570 9573
imp 855 9574
+ 733 2072
+ 3967 9576
= 9577 8
+ 61 9576
+ 4036 9579
= 9580 784
imp 9578 9581
imp 855 9582
all 9583
+ 771 4879
+ 753 9585
+ 3979 9586
= 9587 8
+ 61 9586
+ 4044 9589
= 9590 372
imp 9588 9591
imp 874 9592
all 9593
all 9594
+ 4053 888
= 9596 372
imp 8967 9597
imp 874 9598
all 9599
all 9600
all 9601
spec 904 1524 917
spec 9602 9563 9603
spec 9595 57 9604
spec 9584 2018 9605
spec 9575 0 9606
mp 855 9607 923
= 2063 1945
= 2066 1948
imp 9609 9610
imp 855 9611
= 2076 784
imp 2074 9613
imp 855 9614
all 9615
+ 1385 9585
= 9617 8
+ 61 9585
+ 1388 9619
= 9620 372
imp 9618 9621
imp 874 9622
all 9623
all 9624
+ 4093 888
= 9626 372
imp 9005 9627
imp 874 9628
all 9629
all 9630
all 9631
spec 904 1344 917
spec 9632 2053 9633
spec 9625 57 9634
spec 9616 762 9635
spec 9612 8 9636
mp 855 9637 923
= 2099 1987
imp 4995 9639
imp 855 9640
= 2107 784
imp 2105 9642
imp 855 9643
all 9644
+ 61 4879
+ 1433 9646
= 9647 372
imp 5003 9648
imp 874 9649
all 9650
all 9651
spec 9048 2052 9049
spec 9652 57 9653
spec 9645 755 9654
spec 9641 20 9655
mp 855 9656 923
= 2138 937
imp 3517 9658
imp 855 9659
= 2146 784
imp 2144 9661
imp 855 9662
all 9663
= 5028 372
imp 3524 9665
imp 874 9666
all 9667
all 9668
+ 4171 888
= 9670 372
imp 8889 9671
imp 874 9672
all 9673
all 9674
all 9675
spec 904 1046 917
spec 9676 1043 9677
spec 9669 57 9678
spec 9664 754 9679
spec 9660 113 9680
mp 855 9681 923
mp 2129 9682 8905
mp 2090 9657 9683
mp 2055 9638 9684
mp 9567 9608 9685
= 8283 9564
= 8274 0
= 9561 9084
imp 9688 9689
imp 4218 9690
= 8299 0
+ 57 8299
= 9693 11
imp 9692 9694
imp 1531 9695
all 9696
spec 1543 8283 1544
spec 9697 8933 9698
spec 9691 9564 9699
mp 9083 9700 9107
+ 61 2342
+ 9702 9236
+ 2342 1834
= 9704 9563
+ 732 2215
+ 9706 3961
= 9707 9568
+ 61 9706
+ 9709 9241
= 9710 9571
imp 9708 9711
imp 752 9712
+ 733 2224
+ 9714 3969
= 9715 8
+ 61 9714
+ 9717 4037
= 9718 784
imp 9716 9719
imp 752 9720
all 9721
+ 753 2234
+ 9723 3983
= 9724 8
+ 61 9723
+ 9726 4045
= 9727 372
imp 9725 9728
imp 789 9729
all 9730
all 9731
+ 790 3352
+ 771 9733
+ 9734 113
= 9735 8
+ 61 9734
+ 9737 815
= 9738 372
imp 9736 9739
imp 789 9740
all 9741
all 9742
all 9743
spec 831 2342 844
spec 9744 1834 9745
spec 9732 57 9746
spec 9722 9563 9747
spec 9713 0 9748
mp 752 9749 850
= 2216 2062
= 2219 2065
imp 9751 9752
imp 752 9753
= 2228 784
imp 2226 9755
imp 752 9756
all 9757
+ 2234 3982
= 9759 8
+ 2237 4085
= 9761 372
imp 9760 9762
imp 789 9763
all 9764
all 9765
+ 9733 113
= 9767 8
+ 61 9733
+ 9769 815
= 9770 372
imp 9768 9771
imp 789 9772
all 9773
all 9774
all 9775
spec 831 2207 844
spec 9776 1346 9777
spec 9766 57 9778
spec 9758 2053 9779
spec 9754 8 9780
mp 752 9781 850
= 2263 2098
imp 5430 9783
imp 752 9784
= 2271 784
imp 2269 9786
imp 752 9787
all 9788
+ 2277 4124
= 9790 372
imp 5437 9791
imp 789 9792
all 9793
all 9794
+ 3352 113
= 9796 8
+ 61 3352
+ 9798 815
= 9799 372
imp 9797 9800
imp 789 9801
all 9802
all 9803
all 9804
spec 831 1044 844
spec 9805 1345 9806
spec 9795 57 9807
spec 9789 2052 9808
spec 9785 20 9809
mp 752 9810 850
= 2301 2137
imp 4514 9812
imp 855 9813
= 2308 784
imp 2307 9815
imp 855 9816
all 9817
= 5459 372
imp 4521 9819
imp 874 9820
all 9821
all 9822
+ 3351 113
= 9824 8
+ 3534 888
= 9826 372
imp 9825 9827
imp 874 9828
all 9829
all 9830
all 9831
spec 904 1043 917
spec 9832 758 9833
spec 9823 57 9834
spec 9818 1043 9835
spec 9814 113 9836
mp 855 9837 923
spec 2322 128 2334
mp 752 9839 850
mp 1110 9840 1164
mp 2294 9838 9841
mp 2254 9811 9842
mp 2209 9782 9843
mp 9705 9750 9844
= 8282 9702
+ 731 9706
= 8273 9847
+ 9847 0
= 8274 9849
imp 1768 9850
imp 9848 9851
= 8298 8
= 8299 11
imp 2521 9854
imp 9853 9855
all 9856
= 8322 8
+ 8322 20
= 9859 11
imp 281 9860
imp 9858 9861
all 9862
all 9863
spec 351 8282 593
spec 9864 113 9865
spec 9857 9702 9866
spec 9852 9236 9867
= 8273 0
+ 54 2342
+ 9870 8354
+ 2342 8353
= 9872 2342
+ 9706 3032
= 9874 9706
+ 54 9706
+ 9876 8362
= 9877 9709
imp 9875 9878
imp 855 9879
+ 9714 3040
= 9881 8
+ 54 9714
+ 9883 3114
= 9884 784
imp 9882 9885
imp 855 9886
all 9887
+ 9723 3054
= 9889 8
+ 54 9723
+ 9891 3123
= 9892 372
imp 9890 9893
imp 874 9894
all 9895
all 9896
+ 54 9734
+ 9898 888
= 9899 372
imp 9736 9900
imp 874 9901
all 9902
all 9903
all 9904
spec 904 2342 917
spec 9905 8353 9906
spec 9897 57 9907
spec 9888 2342 9908
spec 9880 0 9909
mp 855 9910 923
+ 2207 1599
= 9912 2207
+ 2215 1608
= 9914 2215
+ 2218 1949
= 9916 2218
imp 9915 9917
imp 752 9918
+ 2224 1618
= 9920 8
+ 2227 1959
= 9922 784
imp 9921 9923
imp 752 9924
all 9925
+ 2234 1631
= 9927 8
+ 2237 3165
= 9929 372
imp 9928 9930
imp 789 9931
all 9932
all 9933
spec 9776 1599 9777
spec 9934 57 9935
spec 9926 2207 9936
spec 9919 8 9937
mp 752 9938 850
+ 1044 759
= 9940 1044
+ 2262 1659
= 9942 2262
imp 4476 9943
imp 752 9944
= 4477 8
+ 2270 1667
= 9947 784
imp 9946 9948
imp 752 9949
all 9950
+ 2277 1676
= 9952 372
imp 4484 9953
imp 789 9954
all 9955
all 9956
spec 9805 759 9806
spec 9957 57 9958
spec 9951 1044 9959
spec 9945 20 9960
mp 752 9961 850
+ 1178 938
= 9963 1178
imp 4514 9964
imp 1110 9965
= 4516 1124
imp 2307 9967
imp 1110 9968
all 9969
= 4522 372
imp 4521 9971
imp 1129 9972
all 9973
all 9974
+ 3534 815
= 9976 372
imp 9825 9977
imp 1129 9978
all 9979
all 9980
all 9981
spec 1157 1043 1158
spec 9982 758 9983
spec 9975 1 9984
spec 9970 1043 9985
spec 9966 113 9986
mp 1110 9987 1164
mp 2294 9988 9841
mp 9941 9962 9989
mp 9913 9939 9990
mp 9873 9911 9991
= 8281 9870
+ 740 9706
= 8272 9994
+ 9994 0
= 8273 9996
imp 105 9997
imp 9995 9998
= 8297 8
= 8298 11
imp 281 10001
imp 10000 10002
all 10003
= 8321 8
+ 8321 20
= 10006 11
imp 281 10007
imp 10005 10008
all 10009
all 10010
spec 351 8281 593
spec 10011 0 10012
spec 10004 9870 10013
spec 9999 8354 10014
= 8272 0
+ 54 2514
+ 8736 10017
+ 1248 2514
= 10019 2342
+ 732 778
+ 3313 10021
= 10022 9706
+ 54 10021
+ 8745 10024
= 10025 9876
imp 10023 10026
imp 1110 10027
+ 733 797
+ 3321 10029
= 10030 8
+ 54 10029
+ 3393 10032
= 10033 1124
imp 10031 10034
imp 1110 10035
all 10036
+ 753 2393
+ 3335 10038
= 10039 8
+ 54 10038
+ 3401 10041
= 10042 372
imp 10040 10043
imp 1129 10044
all 10045
all 10046
+ 3354 113
= 10048 8
+ 3410 815
= 10050 372
imp 10049 10051
imp 1129 10052
all 10053
all 10054
all 10055
spec 1157 1248 1158
spec 10056 2514 10057
spec 10047 1 10058
spec 10037 2342 10059
spec 10028 0 10060
mp 1110 10061 1164
+ 1045 760
= 10063 2207
+ 1059 778
= 10065 2215
+ 1065 2378
= 10067 2218
imp 10066 10068
imp 855 10069
+ 1074 797
= 10071 8
+ 1080 2386
= 10073 784
imp 10072 10074
imp 855 10075
all 10076
+ 1090 2393
= 10078 8
+ 1093 2396
= 10080 372
imp 10079 10081
imp 874 10082
all 10083
all 10084
+ 3353 113
= 10086 8
+ 3452 888
= 10088 372
imp 10087 10089
imp 874 10090
all 10091
all 10092
all 10093
spec 904 1045 917
spec 10094 760 10095
spec 10085 57 10096
spec 10077 2207 10097
spec 10070 8 10098
mp 855 10099 923
+ 1121 868
= 10101 2262
imp 4476 10102
imp 855 10103
+ 1132 878
= 10105 784
imp 9946 10106
imp 855 10107
all 10108
+ 1142 2433
= 10110 372
imp 4484 10111
imp 874 10112
all 10113
all 10114
+ 3494 888
= 10116 372
imp 9797 10117
imp 874 10118
all 10119
all 10120
all 10121
spec 904 1044 917
spec 10122 759 10123
spec 10115 57 10124
spec 10109 1044 10125
spec 10104 20 10126
mp 855 10127 923
mp 9941 10128 9989
mp 10064 10100 10129
mp 10020 10062 10130
= 21 10017
= 237 3314
+ 3314 0
= 8272 10134
imp 7815 10135
imp 10133 10136
= 365 0
= 8297 11
imp 10138 10139
imp 1261 10140
all 10141
all 4571
spec 351 128 593
spec 10143 21 10144
spec 10142 8736 10145
spec 10137 10017 10146
mp 8910 10147 9231
+ 8934 9235
+ 1893 1762
= 10150 2514
+ 8938 3592
= 10152 10021
+ 8942 9240
= 10154 10024
imp 10153 10155
imp 1110 10156
+ 8947 3601
= 10158 8
+ 8950 3665
= 10160 1124
imp 10159 10161
imp 1110 10162
all 10163
+ 8956 3613
= 10165 8
+ 8959 3673
= 10167 372
imp 10166 10168
imp 1129 10169
all 10170
all 10171
+ 790 3073
+ 775 10173
+ 10174 113
= 10175 8
+ 54 10174
+ 10177 815
= 10178 372
imp 10176 10179
imp 1129 10180
all 10181
all 10182
all 10183
spec 1157 1893 1158
spec 10184 1762 10185
spec 10172 1 10186
spec 10164 2514 10187
spec 10157 0 10188
mp 1110 10189 1164
= 2546 778
= 2548 2378
imp 10191 10192
imp 855 10193
= 2555 784
imp 2554 10195
imp 855 10196
all 10197
+ 2393 1631
= 10199 8
+ 2561 1634
= 10201 372
imp 10200 10202
imp 874 10203
all 10204
all 10205
+ 10173 113
= 10207 8
+ 54 10173
+ 10209 888
= 10210 372
imp 10208 10211
imp 874 10212
all 10213
all 10214
all 10215
spec 904 760 917
spec 10216 1599 10217
spec 10206 57 10218
spec 10198 760 10219
spec 10194 8 10220
mp 855 10221 923
= 2583 777
= 2585 868
imp 10223 10224
imp 752 10225
= 2592 784
imp 2591 10227
imp 752 10228
all 10229
+ 1630 1630
= 10231 8
+ 2433 1676
= 10233 372
imp 10232 10234
imp 789 10235
all 10236
all 10237
+ 61 3073
+ 10239 815
= 10240 372
imp 9311 10241
imp 789 10242
all 10243
all 10244
all 10245
spec 831 759 844
spec 10246 759 10247
spec 10238 57 10248
spec 10230 759 10249
spec 10226 20 10250
mp 752 10251 850
= 2607 938
imp 5703 10253
imp 1110 10254
= 2612 1124
imp 1706 10256
imp 1110 10257
all 10258
+ 1715 1715
= 10260 372
imp 5709 10261
imp 1129 10262
all 10263
all 10264
+ 3251 815
= 10266 372
imp 9338 10267
imp 1129 10268
all 10269
all 10270
all 10271
spec 1157 758 1158
spec 10272 758 10273
spec 10265 1 10274
spec 10259 758 10275
spec 10255 113 10276
mp 1110 10277 1164
mp 1693 10278 9354
mp 2578 10252 10279
mp 2541 10222 10280
mp 10151 10190 10281
= 113 9109
+ 9109 0
= 345 10284
imp 281 10285
imp 10283 10286
= 365 11
imp 1014 10288
imp 2631 10289
all 10290
spec 3870 8 3871
spec 10291 8934 10292
spec 10287 9235 10293
mp 9082 10294 9169
mp 9360 10295 9410
subst 7815 10149 10017 10282 10296
mp 10132 10148 10297
subst 10016 10018 9870 10131 10298
mp 9993 10015 10299
mp 8500 10300 9493
subst 9869 9871 9702 9992 10301
mp 9846 9868 10302
mp 9359 10303 9461
subst 9688 9703 9564 9845 10304
mp 9687 9701 10305
subst 9562 9565 8349 9686 10306
spec 353 8283 593
subst 9559 9560 8349 10307 10308
mp 9535 9558 10309
= 1 8353
spec 2657 8353 2658
= 1 1599
spec 2662 1599 2663
= 1 759
spec 2667 759 2668
= 1 758
spec 2672 758 2673
spec 5769 1 5770
mp 2670 10319 2676
mp 10317 10318 10320
mp 10315 10316 10321
mp 10313 10314 10322
mp 10311 10312 10323
mp 9534 10310 10324
subst 8348 9500 8349 9533 10325
subst 8348 8349 8339 9498 10326
mp 8345 8346 10327
intro 10328
mp 8296 8343 10329
+ 8286 0
= 10331 8273
imp 10332 95
all 10333
imp 10334 95
+ 8303 0
= 10336 8298
imp 10337 95
all 10338
imp 10339 95
+ 8298 8
= 8309 10341
imp 10342 95
all 10343
imp 10344 95
imp 109 10345
imp 10340 10346
+ 8514 0
= 10348 8322
imp 10349 95
all 10350
imp 10351 95
+ 8516 0
+ 8322 8
= 10353 10354
imp 10355 95
all 10356
imp 10357 95
imp 109 10358
imp 10352 10359
all 10360
+ 603 615
+ 10362 2997
+ 10363 0
= 10364 113
imp 10365 95
all 10366
imp 10367 95
+ 10363 20
+ 10369 0
= 10370 136
imp 10371 95
all 10372
imp 10373 95
imp 109 10374
imp 10368 10375
all 10376
all 10377
spec 145 8338 593
spec 10378 8282 10379
spec 10361 0 10380
spec 10347 113 10381
+ 546 0
= 10383 8
imp 10384 95
all 10385
imp 10386 95
+ 8285 0
= 10388 8272
imp 10389 95
all 10390
imp 10391 95
+ 8302 0
= 10393 8297
imp 10394 95
all 10395
imp 10396 95
= 549 8
imp 10398 95
all 10399
imp 10400 95
+ 8297 8
= 10336 10402
imp 10403 95
all 10404
imp 10405 95
imp 10401 10406
imp 10397 10407
+ 8513 0
= 10409 8321
imp 10410 95
all 10411
imp 10412 95
+ 8722 0
+ 8321 8
= 10414 10415
imp 10416 95
all 10417
imp 10418 95
imp 109 10419
imp 10413 10420
all 10421
+ 10362 0
= 10423 113
imp 10424 95
all 10425
imp 10426 95
+ 10362 20
+ 10428 0
= 10429 136
imp 10430 95
all 10431
imp 10432 95
imp 109 10433
imp 10427 10434
all 10435
all 10436
spec 145 8337 593
spec 10437 8281 10438
spec 10422 630 10439
spec 10408 0 10440
= 534 8
imp 10442 95
all 10443
imp 10444 95
= 10393 2961
imp 10446 95
all 10447
imp 10448 95
imp 10445 10449
imp 7374 10450
= 7327 5904
imp 10452 95
all 10453
imp 10454 95
imp 109 10455
imp 8207 10456
all 10457
+ 603 20
+ 10459 0
= 10460 136
imp 10461 95
all 10462
imp 10463 95
imp 109 10464
imp 2849 10465
all 10466
all 10467
spec 145 160 593
spec 10468 128 10469
spec 10458 128 10470
spec 10451 21 10471
mp 263 10472 593
= 128 21
imp 2521 10445
spec 111 128 593
spec 10475 21 10476
= 0 345
refl 21
law 10479
subst 10478 21 128 593 10480
mp 10474 10477 10481
mp 2747 10473 10482
mp 10392 10441 10483
imp 1532 10401
spec 111 630 593
spec 10485 0 10486
= 0 8
refl 0
law 10489
subst 10488 0 630 593 10490
mp 1526 10487 10491
mp 10387 10484 10492
mp 10335 10382 10493
mp 8268 10494 593
mp 8292 10330 10495
mp 8280 8284 10496
intro 10497
mp 8269 8271 10498
intro 10499
intro 10500
intro 10501
gen 10502
gen 10503
gen 10504
gen 10505
gen 10506
spec 8264 237 10507
spec 8257 128 10508
spec 8241 113 10509
spec 8226 20 10510
spec 8212 8 10511
mp 7374 10512 593
mp 532 10513 593
mp 580 10514 593
intro 10515
imp 528 602
imp 608 10517
imp 611 619
imp 625 10519
all 10520
imp 629 637
imp 641 10522
all 10523
all 10524
imp 407 649
imp 641 10526
all 10527
all 10528
all 10529
= 129 630
imp 10531 95
all 10532
imp 10533 95
imp 10534 95
spec 2945 45 2946
+ 546 630
s 10537
+ 10538 0
= 10539 10537
imp 10540 95
all 10541
imp 10542 95
+ 630 45
spec 173 10544 593
+ 258 21
+ 10546 128
+ 10547 0
= 10548 10537
imp 10549 95
all 10550
imp 10551 95
= 10539 10547
imp 10553 95
all 10554
imp 10555 95
+ 540 546
s 10557
+ 10558 0
+ 235 345
+ 10560 237
= 10559 10561
imp 10562 95
all 10563
imp 10564 95
+ 10561 0
= 10566 8
imp 10567 95
all 10568
imp 10569 95
= 10559 8
imp 10571 95
all 10572
imp 10573 95
imp 10570 10574
imp 10565 10575
+ 2718 540
s 10577
+ 10578 0
= 10579 20
imp 10580 95
all 10581
imp 10582 95
= 10579 8
imp 10584 95
all 10585
imp 10586 95
imp 109 10587
imp 10583 10588
all 10589
+ 160 11
+ 10591 113
s 10544
spec 126 10593 593
spec 10590 10592 10594
spec 10576 10544 10595
+ 10593 1
= 10597 10592
spec 10554 1 593
+ 10538 1
= 10600 0
= 0 10547
= 10547 0
+ 61 6271
+ 10604 1035
+ 6271 1034
= 10606 736
+ 732 1047
+ 10608 1045
= 10609 762
+ 61 10608
+ 10611 1051
= 10612 767
imp 10610 10613
imp 752 10614
+ 733 1061
+ 10616 1059
= 10617 8
+ 61 10616
+ 10619 1065
= 10620 784
imp 10618 10621
imp 752 10622
all 10623
+ 753 1076
+ 10625 1074
= 10626 8
+ 61 10625
+ 10628 1080
= 10629 372
imp 10627 10630
imp 789 10631
all 10632
all 10633
+ 771 3331
+ 10635 113
= 10636 8
+ 61 10635
+ 10638 815
= 10639 372
imp 10637 10640
imp 789 10641
all 10642
all 10643
all 10644
spec 831 6271 844
spec 10645 1034 10646
spec 10634 57 10647
spec 10624 736 10648
spec 10615 0 10649
mp 752 10650 850
+ 1037 1033
= 10652 735
+ 1047 1044
= 10654 755
+ 6143 1113
= 10656 861
imp 10655 10657
imp 752 10658
= 3475 8
+ 6155 1121
= 10661 784
imp 10660 10662
imp 752 10663
all 10664
= 3477 8
+ 6165 1132
= 10667 372
imp 10666 10668
imp 789 10669
all 10670
all 10671
+ 3331 113
= 10673 8
+ 61 3331
+ 10675 815
= 10676 372
imp 10674 10677
imp 789 10678
all 10679
all 10680
all 10681
spec 831 1037 844
spec 10682 1033 10683
spec 10672 57 10684
spec 10665 735 10685
spec 10659 8 10686
mp 752 10687 850
= 8007 929
imp 2129 10689
imp 752 10690
+ 1179 1178
= 10692 784
imp 2136 10693
imp 752 10694
all 10695
= 3519 372
imp 2144 10697
imp 789 10698
all 10699
all 10700
+ 3525 815
= 10702 372
imp 1477 10703
imp 789 10704
all 10705
all 10706
all 10707
spec 831 1036 844
spec 10708 1032 10709
spec 10701 57 10710
spec 10696 734 10711
spec 10691 20 10712
mp 752 10713 850
mp 2127 10714 2183
mp 10653 10688 10715
mp 10607 10651 10716
= 10591 10604
+ 731 10608
= 10546 10719
+ 10719 0
= 10547 10721
imp 1768 10722
imp 10720 10723
= 10560 8
= 10561 11
imp 2521 10726
imp 10725 10727
all 10728
+ 238 365
= 10730 8
+ 10730 20
= 10732 11
imp 281 10733
imp 10731 10734
all 10735
all 10736
spec 351 10591 593
spec 10737 113 10738
spec 10729 10604 10739
spec 10724 1035 10740
= 10546 0
+ 54 1038
+ 10743 2365
+ 1038 746
= 10745 6271
+ 1048 760
= 10747 10608
+ 54 1048
+ 10749 2371
= 10750 10611
imp 10748 10751
imp 855 10752
+ 1062 778
= 10754 8
+ 54 1062
+ 10756 2378
= 10757 784
imp 10755 10758
imp 855 10759
all 10760
+ 1077 797
= 10762 8
+ 3710 2386
= 10764 372
imp 10763 10765
imp 874 10766
all 10767
all 10768
+ 3332 113
= 10770 8
+ 3717 888
= 10772 372
imp 10771 10773
imp 874 10774
all 10775
all 10776
all 10777
spec 904 1038 917
spec 10778 746 10779
spec 10769 57 10780
spec 10761 6271 10781
spec 10753 0 10782
mp 855 10783 923
= 6312 1047
= 6314 6143
imp 10785 10786
imp 855 10787
= 6321 784
imp 6320 10789
imp 855 10790
all 10791
+ 1076 796
= 10793 8
+ 1133 878
= 10795 372
imp 10794 10796
imp 874 10797
all 10798
all 10799
+ 3485 888
= 10801 372
imp 10674 10802
imp 874 10803
all 10804
all 10805
all 10806
spec 904 1037 917
spec 10807 745 10808
spec 10800 57 10809
spec 10792 1037 10810
spec 10788 8 10811
mp 855 10812 923
= 6348 1171
imp 1450 10814
imp 752 10815
= 6353 784
imp 1458 10817
imp 752 10818
all 10819
+ 1188 947
= 10821 372
imp 1467 10822
imp 789 10823
all 10824
all 10825
spec 10708 744 10709
spec 10826 57 10827
spec 10820 1036 10828
spec 10816 20 10829
mp 752 10830 850
mp 1448 10831 1518
mp 6305 10813 10832
mp 10746 10784 10833
= 160 10743
+ 740 1048
= 258 10836
+ 10836 0
= 10546 10838
imp 2536 10839
imp 10837 10840
= 10560 11
imp 7815 10842
imp 6381 10843
all 10844
spec 8927 11 8928
spec 10845 10743 10846
spec 10841 2365 10847
+ 1336 1595
+ 1349 1603
= 10850 10749
imp 1348 10851
imp 1110 10852
+ 1361 1612
= 10854 1124
imp 1360 10855
imp 1110 10856
all 10857
= 4079 372
imp 1373 10859
imp 1129 10860
all 10861
all 10862
+ 1388 815
= 10864 372
imp 1387 10865
imp 1129 10866
all 10867
all 10868
all 10869
spec 1157 1335 1158
spec 10870 1338 10871
spec 10863 1 10872
spec 10858 1038 10873
spec 10853 0 10874
mp 1110 10875 1164
mp 1342 10876 1520
= 986 1527
imp 1014 10878
imp 1525 10879
spec 9091 1336 9092
spec 10880 1595 10881
mp 1523 10882 1591
mp 1760 10883 1883
subst 8932 10849 10743 10877 10884
subst 7527 1538 10743 10885 9172
mp 10835 10848 10886
mp 2513 10887 2643
subst 10742 10744 10604 10834 10888
mp 10718 10741 10889
mp 1247 10890 1329
subst 10603 10605 737 10717 10891
refl 10592
law 10893
subst 10602 10592 737 10892 10894
= 10593 737
= 10538 2018
= 10600 2021
imp 2020 10898
imp 10897 10899
= 10558 8
+ 10558 1
= 10902 11
imp 2020 10903
imp 10901 10904
all 10905
= 10578 8
+ 10578 20
= 10908 11
imp 281 10909
imp 10907 10910
all 10911
all 10912
spec 351 10593 593
spec 10913 1 10914
spec 10906 737 10915
spec 10900 1934 10916
= 10538 0
+ 57 10544
+ 57 10537
= 10920 0
= 10544 2048
= 10537 0
= 10920 1527
imp 10923 10924
imp 1525 10925
= 10557 0
+ 57 10557
= 10928 11
imp 10927 10929
imp 1531 10930
all 10931
spec 1543 10544 1544
spec 10932 1336 10933
spec 10926 2048 10934
mp 1523 10935 1591
+ 54 2202
+ 10937 1339
+ 54 2207
+ 10939 1350
= 10940 2056
imp 2209 10941
imp 855 10942
+ 54 2215
+ 10944 1362
= 10945 784
imp 2217 10946
imp 855 10947
all 10948
+ 54 2224
+ 10950 1375
= 10951 372
imp 2226 10952
imp 874 10953
all 10954
all 10955
+ 54 2234
+ 10957 888
= 10958 372
imp 2236 10959
imp 874 10960
all 10961
all 10962
all 10963
spec 904 2202 917
spec 10964 1338 10965
spec 10956 57 10966
spec 10949 2047 10967
spec 10943 0 10968
mp 855 10969 923
mp 2206 10970 2339
= 630 10937
+ 740 2207
= 546 10973
+ 10973 0
= 10537 10975
imp 1526 10976
imp 10974 10977
= 540 8
= 10557 11
imp 1532 10980
imp 10979 10981
all 10982
= 2718 8
+ 2718 20
= 10985 11
imp 281 10986
imp 10984 10987
all 10988
all 10989
spec 351 630 593
spec 10990 45 10991
spec 10983 10937 10992
spec 10978 1339 10993
+ 747 1035
+ 765 1051
= 10996 10939
imp 2370 10997
imp 1110 10998
+ 782 1065
= 11000 1124
imp 2377 11001
imp 1110 11002
all 11003
+ 801 1080
= 11005 372
imp 2385 11006
imp 1129 11007
all 11008
all 11009
+ 2561 815
= 11011 372
imp 2395 11012
imp 1129 11013
all 11014
all 11015
all 11016
spec 1157 746 1158
spec 11017 1034 11018
spec 11010 1 11019
spec 11004 2202 11020
spec 10999 0 11021
mp 1110 11022 1164
mp 2368 11023 2511
= 546 2627
imp 1768 11025
imp 2626 11026
spec 9369 747 9370
spec 11027 1035 11028
mp 1005 11029 1928
mp 1247 11030 1329
subst 1532 10995 10937 11024 11031
mp 10972 10994 11032
mp 1522 11033 1885
subst 10923 10938 2048 10971 11034
mp 10922 10936 11035
subst 10921 2049 737 2186 11036
spec 353 10544 593
subst 10918 10919 737 11037 11038
mp 10896 10917 11039
mp 2016 11040 2680
subst 10601 1935 737 2015 11041
subst 10601 737 10592 10895 11042
mp 10598 10599 11043
intro 11044
mp 10556 10596 11045
+ 10546 0
= 11047 546
imp 11048 95
all 11049
imp 11050 95
+ 10560 0
= 11052 540
imp 11053 95
all 11054
imp 11055 95
+ 540 8
= 10566 11057
imp 11058 95
all 11059
imp 11060 95
imp 2796 11061
imp 11056 11062
+ 10730 0
= 11064 2718
imp 11065 95
all 11066
imp 11067 95
+ 10732 0
+ 2718 8
= 11069 11070
imp 11071 95
all 11072
imp 11073 95
imp 109 11074
imp 11068 11075
all 11076
+ 603 8320
+ 11078 0
= 11079 113
imp 11080 95
all 11081
imp 11082 95
+ 11078 20
+ 11084 0
= 11085 136
imp 11086 95
all 11087
imp 11088 95
imp 109 11089
imp 11083 11090
all 11091
all 11092
spec 145 10591 593
spec 11093 630 11094
spec 11077 113 11095
spec 11063 45 11096
= 22 128
imp 11098 95
all 11099
imp 11100 95
+ 345 0
= 11102 8
imp 11103 95
all 11104
imp 11105 95
= 11052 136
imp 11107 95
all 11108
imp 11109 95
imp 11106 11110
imp 7896 11111
= 7327 7303
imp 11113 95
all 11114
imp 11115 95
imp 109 11116
imp 586 11117
all 11118
spec 10468 8 10469
spec 11119 11 11120
spec 11112 113 11121
mp 641 11122 593
imp 2536 11106
spec 111 11 593
spec 11124 113 11125
mp 407 11126 593
mp 11101 11123 11127
mp 11051 11097 11128
mp 10534 11129 593
mp 10552 11046 11130
mp 10543 10545 11131
intro 11132
mp 10535 10536 11133
intro 11134
intro 11135
gen 11136
gen 11137
gen 11138
gen 11139
spec 10530 237 11140
spec 10525 128 11141
spec 10521 113 11142
spec 10518 20 11143
mp 586 11144 593
mp 532 11145 593
mp 579 593 11146
mp 580 10516 11147
intro 11148
+ 595 0
= 11150 598
imp 11151 95
all 11152
imp 11153 95
imp 528 11154
imp 608 11155
+ 612 0
= 11157 615
imp 11158 95
all 11159
imp 11160 95
imp 611 11161
imp 625 11162
all 11163
+ 630 0
= 11165 633
imp 11166 95
all 11167
imp 11168 95
imp 629 11169
imp 641 11170
all 11171
all 11172
= 11165 128
imp 11174 95
all 11175
imp 11176 95
imp 407 11177
imp 641 11178
all 11179
all 11180
all 11181
= 236 630
imp 11183 95
all 11184
imp 11185 95
imp 11186 95
= 582 8
imp 11188 95
all 11189
imp 11190 95
imp 11191 95
= 11 237
imp 11193 95
all 11194
imp 11195 95
imp 11192 11196
spec 343 113 593
spec 11197 45 11198
+ 10546 235
+ 11200 0
= 11201 10537
imp 11202 95
all 11203
imp 11204 95
= 10539 11200
imp 11206 95
all 11207
imp 11208 95
+ 10560 238
= 10559 11210
imp 11211 95
all 11212
imp 11213 95
+ 11210 0
= 11215 8
imp 11216 95
all 11217
imp 11218 95
imp 11219 10574
imp 11214 11220
+ 10591 258
spec 10590 11222 10594
spec 11221 10544 11223
+ 10593 57
= 11225 11222
spec 11207 57 593
+ 10538 57
= 11228 0
+ 733 6108
+ 732 11230
+ 731 11231
+ 61 11232
= 0 11200
= 11200 0
+ 355 734
+ 740 11236
+ 54 11237
+ 10604 11238
+ 6271 11237
= 11240 11232
+ 355 8527
+ 10608 11242
+ 753 6108
+ 733 11244
+ 732 11245
= 11243 11246
+ 54 11242
+ 10611 11248
+ 61 11246
= 11249 11250
imp 11247 11251
imp 752 11252
+ 743 8536
+ 10616 11254
= 11255 8
+ 54 11254
+ 10619 11257
= 11258 784
imp 11256 11259
imp 752 11260
all 11261
+ 757 8547
+ 10625 11263
= 11264 8
+ 54 11263
+ 10628 11266
= 11267 372
imp 11265 11268
imp 789 11269
all 11270
all 11271
spec 10645 11237 10646
spec 11272 57 11273
spec 11262 11232 11274
spec 11253 0 11275
mp 752 11276 850
+ 1037 11236
= 11278 11231
+ 1047 8527
= 11280 11245
+ 54 8527
+ 6143 11282
+ 61 11245
= 11283 11284
imp 11281 11285
imp 752 11286
+ 1061 8536
= 11288 8
+ 54 8536
+ 6155 11290
= 11291 784
imp 11289 11292
imp 752 11293
all 11294
+ 1076 8547
= 11296 8
+ 54 8547
+ 6165 11298
= 11299 372
imp 11297 11300
imp 789 11301
all 11302
all 11303
spec 10682 11236 10683
spec 11304 57 11305
spec 11295 11231 11306
spec 11287 8 11307
mp 752 11308 850
= 7465 11230
= 7473 11244
+ 61 11244
= 7476 11312
imp 11311 11313
imp 752 11314
+ 1060 772
= 11316 8
+ 1179 8057
= 11318 784
imp 11317 11319
imp 752 11320
all 11321
+ 1075 791
= 11323 8
+ 1188 8677
= 11325 372
imp 11324 11326
imp 789 11327
all 11328
all 11329
spec 10708 734 10709
spec 11330 57 11331
spec 11322 11230 11332
spec 11315 20 11333
mp 752 11334 850
spec 7501 113 7514
mp 855 11336 923
mp 6637 11337 6681
mp 11310 11335 11338
mp 11279 11309 11339
mp 11241 11277 11340
= 258 11238
= 235 0
= 11200 10721
imp 11343 11344
imp 10720 11345
= 11210 11
imp 3855 11347
imp 10725 11348
all 11349
spec 10737 258 10738
spec 11350 10604 11351
spec 11346 11238 11352
mp 10718 11353 10889
= 3956 0
+ 1336 1035
+ 1335 1034
= 11357 11237
+ 1344 1045
= 11359 11242
+ 1349 1051
= 11361 11248
imp 11360 11362
imp 1110 11363
+ 1356 1059
= 11365 8
+ 1361 1065
= 11367 1124
imp 11366 11368
imp 1110 11369
all 11370
+ 1369 1074
= 11372 8
+ 1374 1080
= 11374 372
imp 11373 11375
imp 1129 11376
all 11377
all 11378
spec 10870 1034 10871
spec 11379 1 11380
spec 11371 11237 11381
spec 11364 0 11382
mp 1110 11383 1164
+ 1334 1033
= 11385 11236
+ 1406 1113
= 11387 11282
imp 8832 11388
imp 1110 11389
= 8833 8
+ 1414 1121
= 11392 1124
imp 11391 11393
imp 1110 11394
all 11395
+ 1423 1132
= 11397 372
imp 8841 11398
imp 1129 11399
all 11400
all 11401
spec 1440 1033 1441
spec 11402 1 11403
spec 11396 11236 11404
spec 11390 8 11405
mp 1110 11406 1164
= 7638 7475
imp 2129 11408
imp 1110 11409
= 8873 1124
imp 2136 11411
imp 1110 11412
all 11413
= 8877 372
imp 2144 11415
imp 1129 11416
all 11417
all 11418
+ 1478 815
= 11420 372
imp 1477 11421
imp 1129 11422
all 11423
all 11424
all 11425
spec 1157 1036 1158
spec 11426 1032 11427
spec 11419 1 11428
spec 11414 734 11429
spec 11410 20 11430
mp 1110 11431 1164
mp 2127 11432 2183
mp 11386 11407 11433
mp 11358 11384 11434
= 3956 1527
imp 1768 11436
imp 1525 11437
= 832 11
imp 2521 11439
imp 1531 11440
all 11441
spec 1543 113 1544
spec 11442 1336 11443
spec 11438 1035 11444
mp 1523 11445 1591
mp 1247 11446 1329
subst 11355 11356 11238 11435 11447
spec 353 113 593
subst 11343 986 11238 11448 11449
mp 11342 11354 11450
subst 11235 11239 11233 11341 11451
refl 11222
law 11453
subst 11234 11222 11233 11452 11454
+ 737 1336
+ 736 1335
= 11457 11232
+ 762 1344
= 11459 11246
+ 767 1349
= 11461 11250
imp 11460 11462
imp 752 11463
+ 1945 1356
= 11465 8
+ 1948 1361
= 11467 784
imp 11466 11468
imp 752 11469
all 11470
+ 1955 1369
= 11472 8
+ 1958 1374
= 11474 372
imp 11473 11475
imp 789 11476
all 11477
all 11478
spec 1976 1335 1977
spec 11479 57 11480
spec 11471 11232 11481
spec 11464 0 11482
mp 752 11483 850
+ 735 1334
= 11485 11231
+ 755 1343
= 11487 11245
+ 861 1406
= 11489 11284
imp 11488 11490
imp 752 11491
+ 773 1355
= 11493 8
+ 1987 1414
= 11495 784
imp 11494 11496
imp 752 11497
all 11498
+ 792 1368
= 11500 8
+ 1993 1423
= 11502 372
imp 11501 11503
imp 789 11504
all 11505
all 11506
spec 2007 1334 2008
spec 11507 57 11508
spec 11499 11231 11509
spec 11492 8 11510
mp 752 11511 850
= 7708 11230
= 7716 11244
= 7718 11312
imp 11514 11515
imp 752 11516
+ 772 1060
= 11518 8
+ 937 1459
= 11520 784
imp 11519 11521
imp 752 11522
all 11523
+ 791 1075
= 11525 8
+ 946 1468
= 11527 372
imp 11526 11528
imp 789 11529
all 11530
all 11531
spec 963 1036 964
spec 11532 57 11533
spec 11524 11230 11534
spec 11517 20 11535
mp 752 11536 850
spec 7742 113 7754
mp 752 11538 850
mp 6637 11539 6681
mp 11513 11537 11540
mp 11486 11512 11541
mp 11458 11484 11542
= 11228 2021
imp 1549 11544
imp 10897 11545
+ 10558 57
= 11547 11
imp 1549 11548
imp 10901 11549
all 11550
spec 10913 57 10914
spec 11551 737 11552
spec 11546 1336 11553
mp 10896 11554 11039
mp 1523 11555 1591
subst 11229 11456 11233 11543 11556
subst 11229 11233 11222 11455 11557
mp 11226 11227 11558
intro 11559
mp 11209 11224 11560
= 11215 11057
imp 11562 95
all 11563
imp 11564 95
imp 11191 11565
imp 11056 11566
spec 11077 258 11095
spec 11567 45 11568
mp 11051 11569 11128
mp 11186 11570 593
mp 11205 11561 11571
mp 10543 10545 11572
intro 11573
mp 11187 11199 11574
intro 11575
intro 11576
gen 11577
gen 11578
gen 11579
gen 11580
spec 11182 237 11581
spec 11173 128 11582
spec 11164 113 11583
spec 11156 20 11584
mp 586 11585 593
mp 532 11586 593
mp 553 593 11587
mp 183 11149 11588
intro 11589
mp 532 11590 7921
intro 11591
mp 526 11592 8200
intro 11593
mp 591 8203 11594
intro 11595
intro 11596
= 237 1
= 546 546
imp 11598 11599
+ 367 540
= 11601 540
imp 11602 95
all 11603
imp 11604 95
imp 11605 95
imp 579 11606
imp 11607 95
imp 522 11608
imp 11609 95
imp 11600 11610
imp 11611 95
imp 11598 580
+ 367 20
= 11614 540
imp 11615 95
all 11616
imp 11617 95
imp 11618 95
imp 526 11619
imp 11620 95
imp 522 11621
imp 11622 95
imp 11613 11623
imp 11624 95
= 362 1
= 20 540
imp 11626 11627
= 259 598
imp 11629 95
all 11630
imp 11631 95
* 598 0
+ 11633 113
= 11634 2718
imp 11635 95
all 11636
imp 11637 95
imp 11638 95
imp 11632 11639
imp 11640 95
imp 7927 11641
imp 11642 95
imp 11628 11643
imp 11644 95
imp 11626 8209
+ 11633 8
= 11647 2718
imp 11648 95
all 11649
imp 11650 95
imp 11651 95
imp 2834 11652
imp 11653 95
imp 7927 11654
imp 11655 95
imp 11646 11656
imp 11657 95
imp 11658 281
imp 11645 11659
= 598 1
= 8 2718
imp 11661 11662
= 221 615
imp 11664 95
all 11665
imp 11666 95
* 615 0
+ 11668 20
= 11669 2997
imp 11670 95
all 11671
imp 11672 95
imp 11673 95
imp 5996 11674
imp 11675 95
imp 11667 11676
imp 11677 95
imp 11663 11678
imp 11679 95
= 0 2718
imp 11661 11681
= 10 615
imp 11683 95
all 11684
imp 11685 95
+ 11668 8
= 11687 2997
imp 11688 95
all 11689
imp 11690 95
imp 11691 95
imp 11686 11692
imp 11693 95
imp 11667 11694
imp 11695 95
imp 11682 11696
imp 11697 95
imp 11698 105
imp 11680 11699
all 11700
= 8 2997
imp 293 11702
+ 362 615
= 305 11704
imp 11705 95
all 11706
imp 11707 95
imp 11708 95
imp 303 11709
imp 11710 95
imp 299 11711
imp 11712 95
imp 11703 11713
imp 11714 95
= 0 2997
imp 293 11716
= 323 11704
imp 11718 95
all 11719
imp 11720 95
imp 11721 95
imp 322 11722
imp 11723 95
imp 299 11724
imp 11725 95
imp 11717 11726
imp 11727 95
imp 11728 105
imp 11715 11729
all 11730
all 11731
spec 339 546 593
spec 11732 237 11733
spec 11701 8 11734
spec 11660 546 11735
mp 11625 11736 593
refl 546
law 11738
intro 11739
mp 11600 593 11740
mp 579 593 593
* 237 1
+ 11743 546
= 11744 546
spec 11603 1 593
* 362 1
+ 11747 540
= 11748 0
+ 1 546
spec 6 546 593
+ 0 540
= 11748 11752
mul0 237
law 11754
refl 11744
law 11756
subst 11753 11743 1 11755 11757
subst 11749 11750 546 11751 11758
mp 11745 11746 11759
intro 11760
mp 11605 11742 11761
intro 11762
intro 11763
mp 11609 11741 11764
intro 11765
mp 11612 11737 11766
intro 11767
mp 581 11597 11768
intro 11769
imp 554 95
imp 548 11771
imp 11772 95
imp 2858 95
all 11774
imp 11775 95
imp 11776 541
+ 2718 0
= 11778 598
imp 11779 95
all 11780
imp 11781 95
imp 11782 183
imp 11783 95
imp 11777 11784
imp 11785 95
= 11 2718
imp 11787 95
all 11788
imp 11789 95
imp 11786 11790
= 28 2997
imp 11792 95
all 11793
imp 11794 95
imp 11795 11787
+ 2997 0
= 11797 20
imp 11798 95
all 11799
imp 11800 95
imp 11801 183
imp 11802 95
imp 11796 11803
imp 11804 95
= 11 2997
imp 11806 95
all 11807
imp 11808 95
imp 11805 11809
all 11810
spec 413 546 593
spec 11811 237 11812
spec 11791 0 11813
mp 11773 11814 593
mp 575 11770 11815
intro 11816
imp 11658 11790
imp 452 11681
= 372 2997
imp 11820 95
all 11821
imp 11822 95
imp 11823 95
imp 231 11824
imp 11825 95
imp 479 11826
imp 11827 95
imp 11819 11828
imp 11829 95
imp 11830 11809
all 11831
spec 517 546 593
spec 11832 237 11833
spec 11818 8 11834
mp 11625 11835 593
mp 571 11817 11836
intro 11837
imp 539 95
imp 533 11839
imp 11840 95
= 545 598
imp 11842 95
all 11843
imp 11844 95
imp 11845 528
= 2773 237
imp 11847 95
all 11848
imp 11849 95
imp 11850 183
imp 11851 95
imp 11846 11852
imp 11853 95
imp 11854 5985
= 28 615
imp 11856 95
all 11857
imp 11858 95
imp 11859 611
= 2878 20
imp 11861 95
all 11862
imp 11863 95
imp 11864 183
imp 11865 95
imp 11860 11866
imp 11867 95
imp 11868 5999
all 11869
spec 413 237 593
spec 11870 113 11871
spec 11855 20 11872
mp 11841 11873 593
mp 567 11838 11874
intro 11875
= 0 546
imp 11598 11877
= 10 362
imp 11879 95
all 11880
imp 11881 95
+ 367 8
= 11883 540
imp 11884 95
all 11885
imp 11886 95
imp 11887 95
imp 11882 11888
imp 11889 95
imp 522 11890
imp 11891 95
imp 11878 11892
imp 11893 95
spec 11660 0 11735
mp 11625 11895 593
imp 541 11646
= 2773 595
imp 11661 8218
imp 11898 11899
all 11900
= 2878 6000
= 615 1
= 0 6000
imp 11903 11904
imp 11902 11905
all 11906
all 11907
= 114 6000
= 113 1
imp 11910 11904
imp 11909 11911
all 11912
all 11913
all 11914
+ 6061 0
= 11916 8
imp 11917 95
all 11918
imp 11919 95
= 11 6061
imp 11921 95
all 11922
imp 11923 95
spec 206 0 593
spec 205 6000 11925
s 6061
+ 11927 0
= 11928 8
imp 11929 95
all 11930
imp 11931 95
imp 11932 95
s 6083
+ 11934 0
= 11935 8
imp 11936 95
all 11937
imp 11938 95
imp 11939 95
= 11 6083
imp 11941 95
all 11942
imp 11943 95
imp 11940 11944
spec 343 6000 593
spec 11945 0 11946
+ 6061 8
s 11948
+ 11949 0
= 11950 11948
imp 11951 95
all 11952
imp 11953 95
+ 6000 0
spec 173 11955 593
+ 7303 11927
+ 11957 0
= 11958 11948
imp 11959 95
all 11960
imp 11961 95
= 11950 11957
imp 11963 95
all 11964
imp 11965 95
+ 6083 20
s 11967
+ 11968 0
+ 3865 11934
= 11969 11970
imp 11971 95
all 11972
imp 11973 95
+ 11970 0
= 11975 8
imp 11976 95
all 11977
imp 11978 95
= 11969 8
imp 11980 95
all 11981
imp 11982 95
imp 11979 11983
imp 11974 11984
+ 128 237
+ 11986 113
s 11987
+ 11988 0
= 11989 20
imp 11990 95
all 11991
imp 11992 95
= 11989 8
imp 11994 95
all 11995
imp 11996 95
imp 109 11997
imp 11993 11998
all 11999
+ 114 6001
s 11955
spec 126 12002 593
spec 12000 12001 12003
spec 11985 11955 12004
+ 12002 113
= 12006 12001
spec 11964 113 593
+ 11949 128
= 12009 0
= 0 11957
= 11957 0
+ 61 1034
+ 54 6271
+ 12013 12014
+ 1034 6271
= 12016 736
+ 1045 10608
= 12018 762
+ 61 1045
+ 54 10608
+ 12020 12021
= 12022 767
imp 12019 12023
imp 752 12024
+ 1059 10616
= 12026 8
+ 61 1059
+ 54 10616
+ 12028 12029
= 12030 784
imp 12027 12031
imp 752 12032
all 12033
+ 1074 10625
= 12035 8
+ 61 1074
+ 54 10625
+ 12037 12038
= 12039 372
imp 12036 12040
imp 789 12041
all 12042
all 12043
+ 61 1090
+ 12045 815
= 12046 372
imp 1092 12047
imp 789 12048
all 12049
all 12050
all 12051
spec 831 1034 844
spec 12052 6271 12053
spec 12044 57 12054
spec 12034 736 12055
spec 12025 0 12056
mp 752 12057 850
+ 1113 6143
= 12059 861
imp 1112 12060
imp 855 12061
+ 1121 6155
= 12063 784
imp 1120 12064
imp 855 12065
all 12066
+ 1132 6165
= 12068 372
imp 1131 12069
imp 874 12070
all 12071
all 12072
+ 1142 888
= 12074 372
imp 1141 12075
imp 874 12076
all 12077
all 12078
all 12079
spec 904 1033 917
spec 12080 1037 12081
spec 12073 57 12082
spec 12067 735 12083
spec 12062 8 12084
mp 855 12085 923
mp 1108 12086 1243
mp 12017 12058 12087
= 6001 12014
= 114 12013
+ 731 1045
= 7303 12091
= 11927 0
+ 12091 0
= 11957 12094
imp 12093 12095
imp 12092 12096
= 3865 8
= 11934 0
= 11970 11
imp 12099 12100
imp 12098 12101
all 12102
+ 362 113
= 12104 8
+ 12104 20
= 12106 11
imp 281 12107
imp 12105 12108
all 12109
all 12110
spec 351 114 593
spec 12111 6001 12112
spec 12103 12013 12113
spec 12097 12014 12114
= 7303 0
+ 1035 1594
+ 1034 1593
= 12118 1034
+ 1045 1599
= 12120 1045
+ 1051 1602
= 12122 12020
imp 12121 12123
imp 855 12124
= 4436 8
+ 1065 1611
= 12127 784
imp 12126 12128
imp 855 12129
all 12130
= 4438 8
+ 1080 1621
= 12133 372
imp 12132 12134
imp 874 12135
all 12136
all 12137
spec 1100 1593 1101
spec 12138 57 12139
spec 12131 1034 12140
spec 12125 0 12141
mp 855 12142 923
+ 1033 745
= 12144 1033
+ 1113 1652
= 12146 1113
imp 9941 12147
imp 1110 12148
= 4475 8
+ 1121 1659
= 12151 1124
imp 12150 12152
imp 1110 12153
all 12154
= 4479 372
imp 9946 12156
imp 1129 12157
all 12158
all 12159
spec 1149 745 1159
spec 12160 1 12161
spec 12155 1033 12162
spec 12149 8 12163
mp 1110 12164 1164
= 8130 1170
imp 2294 12166
imp 1110 12167
= 9963 1124
imp 2300 12169
imp 1110 12170
all 12171
= 4516 372
imp 2307 12173
imp 1129 12174
all 12175
all 12176
+ 1197 815
= 12178 372
imp 1196 12179
imp 1129 12180
all 12181
all 12182
all 12183
spec 1157 1032 1158
spec 12184 744 12185
spec 12177 1 12186
spec 12172 1032 12187
spec 12168 20 12188
mp 1110 12189 1164
mp 2292 12190 2337
mp 12145 12165 12191
mp 12119 12143 12192
= 7303 1251
imp 105 12194
imp 1249 12195
spec 1267 0 1268
spec 3869 1035 12197
spec 12196 1594 12198
mp 1247 12199 1329
mp 1761 12200 1832
subst 12116 12117 12013 12193 12201
mp 12090 12115 12202
+ 57 6000
+ 57 6061
= 12205 0
+ 731 1337
+ 54 12207
+ 1336 12208
+ 1335 12207
= 12210 6271
+ 732 1345
+ 1344 12212
= 12213 10608
+ 54 12212
+ 1349 12215
= 12216 12021
imp 12214 12217
imp 1110 12218
+ 733 1357
+ 1356 12220
= 12221 8
+ 54 12220
+ 1361 12223
= 12224 1124
imp 12222 12225
imp 1110 12226
all 12227
+ 753 1370
+ 1369 12229
= 12230 8
+ 54 12229
+ 1374 12232
= 12233 372
imp 12231 12234
imp 1129 12235
all 12236
all 12237
spec 10870 12207 10871
spec 12238 1 12239
spec 12228 6271 12240
spec 12219 0 12241
mp 1110 12242 1164
+ 1406 7015
= 12244 6143
imp 1405 12245
imp 855 12246
+ 1414 7023
= 12248 784
imp 1413 12249
imp 855 12250
all 12251
+ 61 1370
+ 1423 12253
= 12254 372
imp 1422 12255
imp 874 12256
all 12257
all 12258
spec 2119 1337 2120
spec 12259 57 12260
spec 12252 1037 12261
spec 12247 8 12262
mp 855 12263 923
mp 1403 12264 1519
mp 12211 12243 12265
= 6000 12208
= 12205 1527
imp 7125 12268
imp 1525 12269
= 6083 0
+ 57 6083
= 12272 11
imp 12271 12273
imp 1531 12274
all 12275
spec 1543 6000 1544
spec 12276 1336 12277
spec 12270 12208 12278
mp 1523 12279 1591
+ 747 1595
+ 746 1338
= 12282 12207
+ 760 1346
= 12284 12212
+ 765 1603
= 12286 12215
imp 12285 12287
imp 1110 12288
+ 778 1358
= 12290 8
+ 782 1612
= 12292 1124
imp 12291 12293
imp 1110 12294
all 12295
+ 797 1371
= 12297 8
+ 801 1622
= 12299 372
imp 12298 12300
imp 1129 12301
all 12302
all 12303
spec 11017 1338 11018
spec 12304 1 12305
spec 12296 12207 12306
spec 12289 0 12307
mp 1110 12308 1164
= 7150 7015
imp 1651 12310
imp 752 12311
= 7155 784
imp 1658 12313
imp 752 12314
all 12315
+ 878 1424
= 12317 372
imp 1666 12318
imp 789 12319
all 12320
all 12321
spec 2440 1337 2441
spec 12322 57 12323
spec 12316 1337 12324
spec 12312 8 12325
mp 752 12326 850
mp 1649 12327 1757
mp 12283 12309 12328
= 6061 2627
imp 1014 12330
imp 2626 12331
= 6083 11
imp 1768 12333
imp 280 12334
all 12335
spec 2636 20 2637
spec 12336 747 12337
spec 12332 1595 12338
mp 1005 12339 1928
mp 1760 12340 1883
subst 7125 12281 12208 12329 12341
mp 12267 12280 12342
subst 12206 12209 12014 12266 12343
spec 353 6000 593
subst 12093 12204 12014 12344 12345
mp 12089 12203 12346
subst 12012 12015 737 12088 12347
refl 12001
law 12349
subst 12011 12001 737 12348 12350
= 12002 10604
= 11949 10719
= 12009 10721
imp 1768 12354
imp 12353 12355
= 11968 8
+ 11968 237
= 12358 11
imp 2521 12359
imp 12357 12360
all 12361
= 11988 8
+ 11988 20
= 12364 11
imp 281 12365
imp 12363 12366
all 12367
all 12368
spec 351 12002 593
spec 12369 113 12370
spec 12362 10604 12371
spec 12356 1035 12372
= 11949 0
+ 57 11955
+ 57 11948
= 12376 0
+ 61 12207
+ 1336 12378
+ 61 12212
+ 1349 12380
= 12381 10611
imp 12214 12382
imp 855 12383
+ 61 12220
+ 1361 12385
= 12386 784
imp 12222 12387
imp 855 12388
all 12389
+ 61 12229
+ 1374 12391
= 12392 372
imp 12231 12393
imp 874 12394
all 12395
all 12396
spec 1395 12207 1396
spec 12397 57 12398
spec 12390 6271 12399
spec 12384 0 12400
mp 855 12401 923
mp 12211 12402 12265
= 11955 12378
= 11948 0
= 12376 1527
imp 12405 12406
imp 1525 12407
= 11967 0
+ 57 11967
= 12410 11
imp 12409 12411
imp 1531 12412
all 12413
spec 1543 11955 1544
spec 12414 1336 12415
spec 12408 12378 12416
mp 1523 12417 1591
+ 12208 1594
+ 12207 1593
= 12420 12207
+ 12212 1599
= 12422 12212
+ 12215 1602
= 12424 12380
imp 12423 12425
imp 855 12426
+ 12220 1608
= 12428 8
+ 12223 1611
= 12430 784
imp 12429 12431
imp 855 12432
all 12433
+ 12229 1618
= 12435 8
+ 12232 1621
= 12437 372
imp 12436 12438
imp 874 12439
all 12440
all 12441
+ 771 3981
+ 12443 113
= 12444 8
+ 54 12443
+ 12446 888
= 12447 372
imp 12445 12448
imp 874 12449
all 12450
all 12451
all 12452
spec 904 12207 917
spec 12453 1593 12454
spec 12442 57 12455
spec 12434 12207 12456
spec 12427 0 12457
mp 855 12458 923
+ 1337 745
= 12460 1337
+ 1345 759
= 12462 1345
+ 7015 1652
= 12464 7015
imp 12463 12465
imp 752 12466
+ 1357 777
= 12468 8
+ 7023 1659
= 12470 784
imp 12469 12471
imp 752 12472
all 12473
+ 1370 796
= 12475 8
+ 12253 1667
= 12477 372
imp 12476 12478
imp 789 12479
all 12480
all 12481
+ 3981 113
= 12483 8
+ 61 3981
+ 12485 815
= 12486 372
imp 12484 12487
imp 789 12488
all 12489
all 12490
all 12491
spec 831 1337 844
spec 12492 745 12493
spec 12482 57 12494
spec 12474 1337 12495
spec 12467 8 12496
mp 752 12497 850
+ 1452 930
= 12499 1452
imp 1693 12500
imp 752 12501
+ 1460 938
= 12503 784
imp 1699 12504
imp 752 12505
all 12506
+ 1469 947
= 12508 372
imp 1706 12509
imp 789 12510
all 12511
all 12512
+ 4163 815
= 12514 372
imp 1714 12515
imp 789 12516
all 12517
all 12518
all 12519
spec 831 744 844
spec 12520 744 12521
spec 12513 57 12522
spec 12507 744 12523
spec 12502 20 12524
mp 752 12525 850
mp 1691 12526 1756
mp 12461 12498 12527
mp 12421 12459 12528
+ 740 12212
= 6061 12530
+ 12530 0
= 11948 12532
imp 105 12533
imp 12531 12534
= 6083 8
= 11967 11
imp 281 12537
imp 12536 12538
all 12539
= 11986 8
+ 11986 20
= 12542 11
imp 281 12543
imp 12541 12544
all 12545
all 12546
spec 351 6000 593
spec 12547 0 12548
spec 12540 12208 12549
spec 12535 1594 12550
mp 12267 12551 12342
mp 1761 12552 1832
subst 12405 12419 12378 12529 12553
mp 12404 12418 12554
subst 12377 12379 10604 12403 12555
spec 353 11955 593
subst 12374 12375 10604 12556 12557
mp 12352 12373 12558
mp 1247 12559 1329
subst 12010 10605 737 10717 12560
subst 12010 737 12001 12351 12561
mp 12007 12008 12562
intro 12563
mp 11966 12005 12564
+ 7303 0
= 12566 6061
imp 12567 95
all 12568
imp 12569 95
= 5911 6083
imp 12571 95
all 12572
imp 12573 95
+ 6083 8
= 11975 12575
imp 12576 95
all 12577
imp 12578 95
imp 11939 12579
imp 12574 12580
+ 12104 0
= 12582 11986
imp 12583 95
all 12584
imp 12585 95
+ 12106 0
+ 11986 8
= 12587 12588
imp 12589 95
all 12590
imp 12591 95
imp 109 12592
imp 12586 12593
all 12594
+ 598 128
+ 12596 0
= 12597 113
imp 12598 95
all 12599
imp 12600 95
+ 12596 20
+ 12602 0
= 12603 136
imp 12604 95
all 12605
imp 12606 95
imp 109 12607
imp 12601 12608
all 12609
all 12610
spec 145 114 593
spec 12611 6000 12612
spec 12595 6001 12613
spec 12581 0 12614
= 5911 8
imp 12616 95
all 12617
imp 12618 95
imp 12116 12619
spec 111 114 593
spec 12620 6000 12621
mp 11909 12622 593
mp 12570 12615 12623
mp 11932 12624 593
mp 11962 12565 12625
mp 11954 11956 12626
intro 12627
mp 11933 11947 12628
mp 11924 11926 12629
= 10 6061
imp 12631 95
all 12632
imp 12633 95
imp 12634 95
spec 343 0 593
spec 342 6000 12636
+ 7303 1
+ 12638 6061
s 12639
+ 12640 0
= 12641 12639
imp 12642 95
all 12643
imp 12644 95
+ 114 1
+ 12646 6000
spec 173 12647 593
+ 6061 128
+ 12649 9
+ 12650 0
= 12651 12639
imp 12652 95
all 12653
imp 12654 95
= 12641 12650
imp 12656 95
all 12657
imp 12658 95
+ 3865 1
+ 12660 6083
s 12661
+ 12662 0
+ 6083 237
+ 12664 160
= 12663 12665
imp 12666 95
all 12667
imp 12668 95
+ 12665 0
= 12670 8
imp 12671 95
all 12672
imp 12673 95
= 12663 8
imp 12675 95
all 12676
imp 12677 95
imp 12674 12678
imp 12669 12679
+ 12104 1
+ 12681 11986
s 12682
+ 12683 0
= 12684 20
imp 12685 95
all 12686
imp 12687 95
= 12684 8
imp 12689 95
all 12690
imp 12691 95
imp 109 12692
imp 12688 12693
all 12694
+ 6000 113
+ 12696 185
s 12647
spec 126 12698 593
spec 12695 12697 12699
spec 12680 12647 12700
+ 12698 1
= 12702 12697
spec 12657 1 593
+ 12640 1
= 12705 0
= 0 12650
= 12650 0
+ 54 2047
+ 61 1335
+ 12709 12710
+ 2047 1335
= 12712 736
+ 2053 1344
= 12714 762
+ 54 2053
+ 61 1344
+ 12716 12717
= 12718 767
imp 12715 12719
imp 855 12720
+ 2062 1356
= 12722 8
+ 54 2062
+ 61 1356
+ 12724 12725
= 12726 784
imp 12723 12727
imp 855 12728
all 12729
+ 2072 1369
= 12731 8
+ 54 2072
+ 61 1369
+ 12733 12734
= 12735 372
imp 12732 12736
imp 874 12737
all 12738
all 12739
+ 9585 113
= 12741 8
+ 54 9585
+ 12743 888
= 12744 372
imp 12742 12745
imp 874 12746
all 12747
all 12748
all 12749
spec 904 2047 917
spec 12750 1335 12751
spec 12740 57 12752
spec 12730 736 12753
spec 12721 0 12754
mp 855 12755 923
+ 2046 1334
= 12757 735
+ 2052 1343
= 12759 755
+ 2091 1406
= 12761 861
imp 12760 12762
imp 752 12763
+ 2061 1355
= 12765 8
+ 2098 1414
= 12767 784
imp 12766 12768
imp 752 12769
all 12770
+ 2071 1368
= 12772 8
+ 2106 1423
= 12774 372
imp 12773 12775
imp 789 12776
all 12777
all 12778
+ 4879 113
= 12780 8
+ 9646 815
= 12782 372
imp 12781 12783
imp 789 12784
all 12785
all 12786
all 12787
spec 831 2046 844
spec 12788 1334 12789
spec 12779 57 12790
spec 12771 735 12791
spec 12764 8 12792
mp 752 12793 850
+ 2130 1451
= 12795 929
imp 1169 12796
imp 752 12797
+ 2137 1459
= 12799 784
imp 1177 12800
imp 752 12801
all 12802
+ 2145 1468
= 12804 372
imp 1186 12805
imp 789 12806
all 12807
all 12808
+ 5027 815
= 12810 372
imp 1196 12811
imp 789 12812
all 12813
all 12814
all 12815
spec 831 1032 844
spec 12816 1036 12817
spec 12809 57 12818
spec 12803 734 12819
spec 12798 20 12820
mp 752 12821 850
mp 1167 12822 1242
mp 12758 12794 12823
mp 12713 12756 12824
= 185 12710
= 12696 12709
+ 740 2053
= 12649 12828
+ 12828 0
= 12650 12830
imp 7537 12831
imp 12829 12832
= 12664 8
= 12665 11
imp 6392 12835
imp 12834 12836
all 12837
+ 11986 362
= 12839 8
+ 12839 20
= 12841 11
imp 281 12842
imp 12840 12843
all 12844
all 12845
spec 351 12696 593
spec 12846 185 12847
spec 12838 12709 12848
spec 12833 12710 12849
= 12649 0
+ 12208 1035
+ 12207 1034
= 12853 2047
+ 12212 1045
= 12855 2053
+ 12215 1051
= 12857 12716
imp 12856 12858
imp 1110 12859
+ 12220 1059
= 12861 8
+ 12223 1065
= 12863 1124
imp 12862 12864
imp 1110 12865
all 12866
+ 12229 1074
= 12868 8
+ 12232 1080
= 12870 372
imp 12869 12871
imp 1129 12872
all 12873
all 12874
+ 12446 815
= 12876 372
imp 12445 12877
imp 1129 12878
all 12879
all 12880
all 12881
spec 1157 12207 1158
spec 12882 1034 12883
spec 12875 1 12884
spec 12867 2047 12885
spec 12860 0 12886
mp 1110 12887 1164
+ 1337 1033
= 12889 2046
+ 1345 1044
= 12891 2052
+ 7015 1113
= 12893 2091
imp 12892 12894
imp 752 12895
+ 1357 1058
= 12897 8
+ 7023 1121
= 12899 784
imp 12898 12900
imp 752 12901
all 12902
+ 1370 1073
= 12904 8
+ 12253 1132
= 12906 372
imp 12905 12907
imp 789 12908
all 12909
all 12910
spec 12492 1033 12493
spec 12911 57 12912
spec 12903 2046 12913
spec 12896 8 12914
mp 752 12915 850
+ 1452 1170
= 12917 2130
imp 2450 12918
imp 752 12919
+ 1460 1178
= 12921 784
imp 2456 12922
imp 752 12923
all 12924
+ 1469 1187
= 12926 372
imp 2463 12927
imp 789 12928
all 12929
all 12930
spec 12520 1032 12521
spec 12931 57 12932
spec 12925 1032 12933
spec 12920 20 12934
mp 752 12935 850
mp 2448 12936 2509
mp 12890 12916 12937
mp 12854 12888 12938
= 12649 12532
imp 1768 12940
imp 12531 12941
= 12664 11
imp 2521 12943
imp 12536 12944
all 12945
spec 12547 113 12548
spec 12946 12208 12947
spec 12942 1035 12948
mp 12267 12949 12342
mp 1247 12950 1329
subst 12851 12852 12709 12939 12951
mp 12827 12850 12952
+ 1336 1594
+ 1335 1593
= 12955 1335
+ 1344 1599
= 12957 1344
+ 1349 1602
= 12959 12717
imp 12958 12960
imp 855 12961
+ 1356 1608
= 12963 8
+ 1361 1611
= 12965 784
imp 12964 12966
imp 855 12967
all 12968
+ 1369 1618
= 12970 8
+ 1374 1621
= 12972 372
imp 12971 12973
imp 874 12974
all 12975
all 12976
spec 1395 1593 1396
spec 12977 57 12978
spec 12969 1335 12979
spec 12962 0 12980
mp 855 12981 923
+ 1334 745
= 12983 1334
+ 1406 1652
= 12985 1406
imp 9020 12986
imp 1110 12987
= 9021 8
+ 1414 1659
= 12990 1124
imp 12989 12991
imp 1110 12992
all 12993
+ 1423 1667
= 12995 372
imp 9028 12996
imp 1129 12997
all 12998
all 12999
spec 1440 745 1441
spec 13000 1 13001
spec 12994 1334 13002
spec 12988 8 13003
mp 1110 13004 1164
+ 1451 930
= 13006 1451
imp 1450 13007
imp 1110 13008
= 9055 1124
imp 1458 13010
imp 1110 13011
all 13012
= 9059 372
imp 1467 13014
imp 1129 13015
all 13016
all 13017
spec 11426 744 11427
spec 13018 1 13019
spec 13013 1036 13020
spec 13009 20 13021
mp 1110 13022 1164
mp 1448 13023 1518
mp 12984 13005 13024
mp 12956 12982 13025
= 6393 1527
imp 105 13027
imp 1525 13028
spec 1542 1336 7584
spec 13029 1594 13030
mp 1523 13031 1591
mp 1761 13032 1832
subst 7538 12954 12710 13026 13033
subst 7537 221 12710 13034 7616
mp 12826 12953 13035
subst 12708 12711 737 12825 13036
refl 12697
law 13038
subst 12707 12697 737 13037 13039
= 12698 737
= 12640 2018
= 12705 2021
imp 2020 13043
imp 13042 13044
= 12662 8
+ 12662 1
= 13047 11
imp 2020 13048
imp 13046 13049
all 13050
= 12683 8
+ 12683 20
= 13053 11
imp 281 13054
imp 13052 13055
all 13056
all 13057
spec 351 12698 593
spec 13058 1 13059
spec 13051 737 13060
spec 13045 1934 13061
= 12640 0
+ 57 12647
+ 57 12639
= 13065 0
= 12647 2048
= 12639 0
= 13065 1527
imp 13068 13069
imp 1525 13070
= 12661 0
+ 57 12661
= 13073 11
imp 13072 13074
imp 1531 13075
all 13076
spec 1543 12647 1544
spec 13077 1336 13078
spec 13071 2048 13079
mp 1523 13080 1591
+ 12013 12208
+ 1034 12207
= 13083 2047
+ 1045 12212
= 13085 2053
+ 12020 12215
= 13087 2056
imp 13086 13088
imp 752 13089
+ 1059 12220
= 13091 8
+ 12028 12223
= 13093 784
imp 13092 13094
imp 752 13095
all 13096
+ 1074 12229
= 13098 8
+ 12037 12232
= 13100 372
imp 13099 13101
imp 789 13102
all 13103
all 13104
spec 12052 12207 12053
spec 13105 57 13106
spec 13097 2047 13107
spec 13090 0 13108
mp 752 13109 850
+ 1113 7015
= 13111 2091
imp 2254 13112
imp 855 13113
+ 1121 7023
= 13115 784
imp 2261 13116
imp 855 13117
all 13118
+ 1132 12253
= 13120 372
imp 2269 13121
imp 874 13122
all 13123
all 13124
spec 12080 1337 12081
spec 13125 57 13126
spec 13119 2046 13127
spec 13114 8 13128
mp 855 13129 923
mp 2252 13130 2338
mp 13084 13110 13131
= 12646 12013
= 12638 12091
= 12639 12094
imp 7125 13135
imp 13134 13136
= 12660 8
= 12661 11
imp 12271 13139
imp 13138 13140
all 13141
= 12681 8
+ 12681 20
= 13144 11
imp 281 13145
imp 13143 13146
all 13147
all 13148
spec 351 12646 593
spec 13149 6000 13150
spec 13142 12013 13151
spec 13137 12208 13152
= 12638 0
+ 12013 1934
+ 12020 1940
= 13156 12020
imp 12121 13157
imp 752 13158
+ 12028 1949
= 13160 784
imp 12126 13161
imp 752 13162
all 13163
+ 12037 1959
= 13165 372
imp 12132 13166
imp 789 13167
all 13168
all 13169
spec 12052 1593 12053
spec 13170 57 13171
spec 13164 1034 13172
spec 13159 0 13173
mp 752 13174 850
mp 12119 13175 12192
= 12638 12094
imp 2020 13177
imp 12092 13178
= 12660 11
imp 2020 13180
imp 12098 13181
all 13182
spec 12111 1 12112
spec 13183 12013 13184
spec 13179 1934 13185
mp 12090 13186 12202
mp 2016 13187 2680
subst 13154 13155 12013 13176 13188
mp 13133 13153 13189
mp 12267 13190 12342
subst 13068 13082 2048 13132 13191
mp 13067 13081 13192
subst 13066 2049 737 2186 13193
spec 353 12647 593
subst 13063 13064 737 13194 13195
mp 13041 13062 13196
mp 2016 13197 2680
subst 12706 1935 737 2015 13198
subst 12706 737 12697 13040 13199
mp 12703 12704 13200
intro 13201
mp 12659 12701 13202
+ 12649 0
= 13204 12638
imp 13205 95
all 13206
imp 13207 95
+ 12664 0
= 13209 12660
imp 13210 95
all 13211
imp 13212 95
+ 12660 8
= 12670 13214
imp 13215 95
all 13216
imp 13217 95
imp 178 13218
imp 13213 13219
+ 12839 0
= 13221 12681
imp 13222 95
all 13223
imp 13224 95
+ 12841 0
+ 12681 8
= 13226 13227
imp 13228 95
all 13229
imp 13230 95
imp 109 13231
imp 13225 13232
all 13233
+ 237 362
+ 13235 598
+ 13236 0
= 13237 113
imp 13238 95
all 13239
imp 13240 95
+ 13236 20
+ 13242 0
= 13243 136
imp 13244 95
all 13245
imp 13246 95
imp 109 13247
imp 13241 13248
all 13249
all 13250
spec 145 12696 593
spec 13251 12646 13252
spec 13234 185 13253
spec 13220 6000 13254
= 129 1
imp 13256 95
all 13257
imp 13258 95
= 11916 7303
imp 13260 95
all 13261
imp 13262 95
+ 6083 0
= 13264 3865
imp 13265 95
all 13266
imp 13267 95
+ 3865 8
= 13209 13269
imp 13270 95
all 13271
imp 13272 95
imp 2796 13273
imp 13268 13274
+ 11986 0
= 13276 12104
imp 13277 95
all 13278
imp 13279 95
+ 12542 0
+ 12104 8
= 13281 13282
imp 13283 95
all 13284
imp 13285 95
imp 109 13286
imp 13280 13287
all 13288
+ 13235 0
= 13290 113
imp 13291 95
all 13292
imp 13293 95
+ 13235 20
+ 13295 0
= 13296 136
imp 13297 95
all 13298
imp 13299 95
imp 109 13300
imp 13294 13301
all 13302
all 13303
spec 145 6000 593
spec 13304 114 13305
spec 13289 113 13306
spec 13275 1 13307
= 6000 114
= 13264 8
imp 13310 95
all 13311
imp 13312 95
imp 7125 13313
spec 111 6000 593
spec 13314 114 13315
= 0 7303
refl 114
law 13318
subst 13317 114 6000 593 13319
mp 13309 13316 13320
mp 13263 13308 13321
spec 2797 1 2798
mp 11910 13323 593
mp 13259 13322 13324
mp 13208 13255 13325
mp 12634 13326 593
mp 12655 13203 13327
mp 12645 12648 13328
intro 13329
mp 12635 12637 13330
mp 11920 12630 13331
intro 13332
intro 13333
gen 13334
gen 13335
gen 13336
gen 13337
spec 11915 237 13338
spec 11908 128 13339
spec 11901 20 13340
spec 11897 0 13341
mp 547 13342 593
mp 11598 13343 593
intro 13344
mp 11878 593 13345
+ 2719 0
= 13347 5986
imp 13348 95
all 13349
imp 13350 95
imp 13351 2834
imp 541 13352
s 2879
+ 13354 0
= 13355 6003
imp 13356 95
all 13357
imp 13358 95
imp 13359 11686
imp 11898 13360
all 13361
+ 633 633
= 11928 13363
imp 13364 95
all 13365
imp 13366 95
= 10 633
imp 13368 95
all 13369
imp 13370 95
imp 13367 13371
imp 11902 13372
all 13373
all 13374
= 11928 6026
imp 13376 95
all 13377
imp 13378 95
imp 13379 457
imp 11909 13380
all 13381
all 13382
all 13383
= 129 8
imp 13385 95
all 13386
imp 13387 95
imp 13388 95
spec 2945 0 2946
+ 6061 6026
+ 13391 8
s 13392
+ 13393 0
= 13394 13392
imp 13395 95
all 13396
imp 13397 95
+ 6000 6011
+ 13399 0
spec 173 13400 593
+ 11957 128
+ 13402 0
= 13403 13392
imp 13404 95
all 13405
imp 13406 95
= 13394 13402
imp 13408 95
all 13409
imp 13410 95
+ 6083 6082
+ 13412 20
s 13413
+ 13414 0
+ 11970 237
= 13415 13416
imp 13417 95
all 13418
imp 13419 95
+ 13416 0
= 13421 8
imp 13422 95
all 13423
imp 13424 95
= 13415 8
imp 13426 95
all 13427
imp 13428 95
imp 13425 13429
imp 13420 13430
+ 11986 557
+ 13432 113
s 13433
+ 13434 0
= 13435 20
imp 13436 95
all 13437
imp 13438 95
= 13435 8
imp 13440 95
all 13441
imp 13442 95
imp 109 13443
imp 13439 13444
all 13445
+ 12001 113
s 13400
spec 126 13448 593
spec 13446 13447 13449
spec 13431 13400 13450
+ 13448 1
= 13452 13447
spec 13409 1 593
+ 13393 1
= 13455 0
+ 61 6890
= 0 13402
= 13402 0
+ 737 1035
+ 736 1034
= 13461 6890
+ 762 1045
+ 732 6753
= 13463 13464
+ 767 1051
+ 61 13464
= 13466 13467
imp 13465 13468
imp 752 13469
+ 1945 1059
= 13471 8
+ 1948 1065
= 13473 784
imp 13472 13474
imp 752 13475
all 13476
+ 1955 1074
= 13478 8
+ 1958 1080
= 13480 372
imp 13479 13481
imp 789 13482
all 13483
all 13484
spec 1976 1034 1977
spec 13485 57 13486
spec 13477 6890 13487
spec 13470 0 13488
mp 752 13489 850
+ 735 1033
= 13491 6129
+ 755 1044
= 13493 6753
+ 861 1113
= 13495 6756
imp 13494 13496
imp 752 13497
+ 773 1058
= 13499 8
+ 1987 1121
= 13501 784
imp 13500 13502
imp 752 13503
all 13504
+ 792 1073
= 13506 8
+ 1993 1132
= 13508 372
imp 13507 13509
imp 789 13510
all 13511
all 13512
spec 2007 1033 2008
spec 13513 57 13514
spec 13505 6129 13515
spec 13498 8 13516
mp 752 13517 850
+ 734 1032
= 13519 6128
+ 754 1043
= 13521 6752
+ 929 1170
= 13523 6802
imp 13522 13524
imp 752 13525
+ 772 1057
= 13527 8
+ 937 1178
= 13529 784
imp 13528 13530
imp 752 13531
all 13532
+ 791 1072
= 13534 8
+ 946 1187
= 13536 372
imp 13535 13537
imp 789 13538
all 13539
all 13540
spec 963 1032 964
spec 13541 57 13542
spec 13533 6128 13543
spec 13526 20 13544
mp 752 13545 850
+ 970 1211
= 13547 6227
imp 752 13548
imp 6637 13549
= 13547 6231
imp 976 13551
imp 6637 13552
all 13553
= 13547 372
imp 976 13555
imp 6646 13556
all 13557
all 13558
+ 970 888
= 13560 372
imp 987 13561
imp 6646 13562
all 13563
all 13564
all 13565
spec 6666 57 6667
spec 13566 1 13567
spec 13559 6108 13568
spec 13554 57 13569
spec 13550 113 13570
mp 6637 13571 6681
mp 752 13572 850
mp 13520 13546 13573
mp 13492 13518 13574
mp 13462 13490 13575
= 12001 737
= 11957 2018
= 13402 2021
imp 1768 13579
imp 13578 13580
= 11970 8
= 13416 11
imp 2521 13583
imp 13582 13584
all 13585
s 11986
+ 12104 13587
= 13588 8
+ 13588 20
= 13590 11
imp 281 13591
imp 13589 13592
all 13593
all 13594
spec 351 12001 593
spec 13595 113 13596
spec 13586 737 13597
spec 13581 1035 13598
mp 13577 13599 12348
mp 1247 13600 1329
subst 13459 13460 13457 13576 13601
refl 13447
law 13603
subst 13458 13447 13457 13602 13604
+ 13457 1934
+ 6890 1593
= 13607 6890
+ 13464 1599
= 13609 13464
+ 13467 1940
= 13611 13467
imp 13610 13612
imp 752 13613
+ 733 6763
+ 13615 1608
= 13616 8
+ 61 13615
+ 13618 1949
= 13619 784
imp 13617 13620
imp 752 13621
all 13622
+ 753 6775
+ 13624 1618
= 13625 8
+ 61 13624
+ 13627 1959
= 13628 372
imp 13626 13629
imp 789 13630
all 13631
all 13632
* 6108 598
+ 13634 57
+ 790 13635
+ 771 13636
+ 13637 113
= 13638 8
+ 61 13637
+ 13640 815
= 13641 372
imp 13639 13642
imp 789 13643
all 13644
all 13645
all 13646
spec 831 6890 844
spec 13647 1593 13648
spec 13633 57 13649
spec 13623 6890 13650
spec 13614 0 13651
mp 752 13652 850
= 6754 6753
= 6757 6756
imp 13654 13655
imp 752 13656
= 6767 784
imp 6765 13658
imp 752 13659
all 13660
+ 6775 796
= 13662 8
+ 6778 1667
= 13664 372
imp 13663 13665
imp 789 13666
all 13667
all 13668
+ 13636 113
= 13670 8
+ 61 13636
+ 13672 815
= 13673 372
imp 13671 13674
imp 789 13675
all 13676
all 13677
all 13678
spec 831 6129 844
spec 13679 745 13680
spec 13669 57 13681
spec 13661 6129 13682
spec 13657 8 13683
mp 752 13684 850
= 6800 6752
= 6803 6802
imp 13686 13687
imp 752 13688
= 6811 784
imp 6809 13690
imp 752 13691
all 13692
+ 6774 795
= 13694 8
+ 6819 947
= 13696 372
imp 13695 13697
imp 789 13698
all 13699
all 13700
+ 13635 113
= 13702 8
+ 61 13635
+ 13704 815
= 13705 372
imp 13703 13706
imp 789 13707
all 13708
all 13709
all 13710
spec 831 6128 844
spec 13711 744 13712
spec 13701 57 13713
spec 13693 6128 13714
spec 13689 20 13715
mp 752 13716 850
spec 6838 113 6881
mp 6834 13718 6883
mp 752 13719 850
mp 6795 13717 13720
mp 6746 13685 13721
mp 13608 13653 13722
= 13448 13457
+ 731 13464
= 13393 13725
+ 13725 0
= 13455 13727
imp 2020 13728
imp 13726 13729
= 13414 8
+ 13414 1
= 13732 11
imp 2020 13733
imp 13731 13734
all 13735
= 13434 8
+ 13434 20
= 13738 11
imp 281 13739
imp 13737 13740
all 13741
all 13742
spec 351 13448 593
spec 13743 1 13744
spec 13736 13457 13745
spec 13730 1934 13746
= 13393 0
+ 57 13400
+ 57 13392
= 13750 0
+ 731 6922
+ 61 13752
+ 1336 13753
+ 1335 13752
= 13755 6890
+ 732 6930
+ 1344 13757
= 13758 13464
+ 61 13757
+ 1349 13760
= 13761 13467
imp 13759 13762
imp 855 13763
+ 733 6939
+ 1356 13765
= 13766 8
+ 61 13765
+ 1361 13768
= 13769 784
imp 13767 13770
imp 855 13771
all 13772
+ 771 7030
+ 753 13774
+ 1369 13775
= 13776 8
+ 61 13775
+ 1374 13778
= 13779 372
imp 13777 13780
imp 874 13781
all 13782
all 13783
spec 1395 13752 1396
spec 13784 57 13785
spec 13773 6890 13786
spec 13764 0 13787
mp 855 13788 923
= 6931 6753
= 6934 6756
imp 13790 13791
imp 855 13792
= 6943 784
imp 6941 13794
imp 855 13795
all 13796
+ 1368 13774
= 13798 8
+ 61 13774
+ 1423 13800
= 13801 372
imp 13799 13802
imp 874 13803
all 13804
all 13805
spec 2119 6922 2120
spec 13806 57 13807
spec 13797 6129 13808
spec 13793 8 13809
mp 855 13810 923
= 6190 6752
= 6968 6802
imp 13812 13813
imp 855 13814
= 6974 784
imp 6199 13816
imp 855 13817
all 13818
+ 1075 7030
= 13820 8
+ 61 7030
+ 1468 13822
= 13823 372
imp 13821 13824
imp 874 13825
all 13826
all 13827
spec 1485 6125 1486
spec 13828 57 13829
spec 13819 6128 13830
spec 13815 20 13831
mp 855 13832 923
spec 6230 113 6262
mp 6223 13834 6264
mp 752 13835 850
mp 6182 13833 13836
mp 6924 13811 13837
mp 13756 13789 13838
= 13400 13753
= 13392 0
= 13750 1527
imp 13841 13842
imp 1525 13843
= 13413 0
+ 57 13413
= 13846 11
imp 13845 13847
imp 1531 13848
all 13849
spec 1543 13400 1544
spec 13850 1336 13851
spec 13844 13753 13852
mp 1523 13853 1591
+ 54 13752
+ 13855 1594
+ 13752 1593
= 13857 13752
+ 13757 1599
= 13859 13757
+ 54 13757
+ 13861 1602
= 13862 13760
imp 13860 13863
imp 855 13864
+ 13765 1608
= 13866 8
+ 54 13765
+ 13868 1611
= 13869 784
imp 13867 13870
imp 855 13871
all 13872
+ 13775 1618
= 13874 8
+ 54 13775
+ 13876 1621
= 13877 372
imp 13875 13878
imp 874 13879
all 13880
all 13881
+ 13634 1
+ 790 13883
+ 771 13884
+ 13885 113
= 13886 8
+ 54 13885
+ 13888 888
= 13889 372
imp 13887 13890
imp 874 13891
all 13892
all 13893
all 13894
spec 904 13752 917
spec 13895 1593 13896
spec 13882 57 13897
spec 13873 13752 13898
spec 13865 0 13899
mp 855 13900 923
+ 6922 745
= 13902 6922
+ 6930 759
= 13904 6930
+ 6933 1652
= 13906 6933
imp 13905 13907
imp 752 13908
+ 6939 777
= 13910 8
+ 6942 1659
= 13912 784
imp 13911 13913
imp 752 13914
all 13915
+ 13774 796
= 13917 8
+ 13800 1667
= 13919 372
imp 13918 13920
imp 789 13921
all 13922
all 13923
+ 13884 113
= 13925 8
+ 61 13884
+ 13927 815
= 13928 372
imp 13926 13929
imp 789 13930
all 13931
all 13932
all 13933
spec 831 6922 844
spec 13934 745 13935
spec 13924 57 13936
spec 13916 6922 13937
spec 13909 8 13938
mp 752 13939 850
= 7056 6139
+ 6967 930
= 13942 6967
imp 13941 13943
imp 752 13944
+ 6973 938
= 13946 784
imp 7064 13947
imp 752 13948
all 13949
+ 7030 795
= 13951 8
+ 13822 947
= 13953 372
imp 13952 13954
imp 789 13955
all 13956
all 13957
+ 13883 113
= 13959 8
+ 61 13883
+ 13961 815
= 13962 372
imp 13960 13963
imp 789 13964
all 13965
all 13966
all 13967
spec 831 6125 844
spec 13968 744 13969
spec 13958 57 13970
spec 13950 6125 13971
spec 13945 20 13972
mp 752 13973 850
spec 7090 113 7110
mp 6834 13975 6883
mp 1110 13976 1164
mp 7051 13974 13977
mp 13903 13940 13978
mp 13858 13901 13979
= 13399 13855
+ 740 13757
= 13391 13982
+ 13982 0
= 13392 13984
imp 105 13985
imp 13983 13986
= 13412 8
= 13413 11
imp 281 13989
imp 13988 13990
all 13991
= 13432 8
+ 13432 20
= 13994 11
imp 281 13995
imp 13993 13996
all 13997
all 13998
spec 351 13399 593
spec 13999 0 14000
spec 13992 13855 14001
spec 13987 1594 14002
= 13391 0
+ 54 7117
+ 12208 14005
+ 12207 7117
= 14007 13752
+ 355 6140
+ 12212 14009
= 14010 13757
+ 54 14009
+ 12215 14012
= 14013 13861
imp 14011 14014
imp 1110 14015
+ 743 6152
+ 12220 14017
= 14018 8
+ 54 14017
+ 12223 14020
= 14021 1124
imp 14019 14022
imp 1110 14023
all 14024
+ 757 7031
+ 12229 14026
= 14027 8
+ 54 14026
+ 12232 14029
= 14030 372
imp 14028 14031
imp 1129 14032
all 14033
all 14034
spec 12882 7117 12883
spec 14035 1 14036
spec 14025 13752 14037
spec 14016 0 14038
mp 1110 14039 1164
+ 1337 6126
= 14041 6922
+ 1345 6140
= 14043 6930
+ 7015 6144
= 14045 6933
imp 14044 14046
imp 752 14047
+ 1357 6152
= 14049 8
+ 7023 6156
= 14051 784
imp 14050 14052
imp 752 14053
all 14054
+ 1370 7031
= 14056 8
+ 12253 7034
= 14058 372
imp 14057 14059
imp 789 14060
all 14061
all 14062
spec 12492 6126 12493
spec 14063 57 14064
spec 14055 6922 14065
spec 14048 8 14066
mp 752 14067 850
+ 744 6125
= 14069 6125
+ 758 6139
= 14071 6139
+ 1452 6192
= 14073 6967
imp 14072 14074
imp 752 14075
+ 776 6151
= 14077 8
+ 1460 6200
= 14079 784
imp 14078 14080
imp 752 14081
all 14082
+ 795 7030
= 14084 8
+ 1469 7073
= 14086 372
imp 14085 14087
imp 789 14088
all 14089
all 14090
spec 12520 6125 12521
spec 14091 57 14092
spec 14083 6125 14093
spec 14076 20 14094
mp 752 14095 850
+ 971 6225
= 14097 6225
imp 1110 14098
imp 6223 14099
= 14097 6231
imp 1733 14101
imp 6223 14102
all 14103
= 14097 372
imp 1733 14105
imp 6236 14106
all 14107
all 14108
+ 971 6242
= 14110 372
imp 1228 14111
imp 6236 14112
all 14113
all 14114
all 14115
spec 6257 1 6258
spec 14116 1 14117
spec 14109 6108 14118
spec 14104 1 14119
spec 14100 113 14120
mp 6223 14121 6264
mp 1110 14122 1164
mp 14070 14096 14123
mp 14042 14068 14124
mp 14008 14040 14125
= 6011 14005
= 13391 12532
imp 6279 14128
imp 12531 14129
= 6082 0
= 13412 11
imp 14131 14132
imp 12536 14133
all 14134
spec 12547 6011 12548
spec 14135 12208 14136
spec 14130 14005 14137
mp 12267 14138 12342
+ 1035 1035
+ 1034 1034
= 14141 7117
+ 1045 1045
= 14143 14009
+ 1051 1051
= 14145 14012
imp 14144 14146
imp 1110 14147
+ 1059 1059
= 14149 8
+ 1065 1065
= 14151 1124
imp 14150 14152
imp 1110 14153
all 14154
+ 1074 1074
= 14156 8
+ 1080 1080
= 14158 372
imp 14157 14159
imp 1129 14160
all 14161
all 14162
+ 1093 815
= 14164 372
imp 1092 14165
imp 1129 14166
all 14167
all 14168
all 14169
spec 1157 1034 1158
spec 14170 1034 14171
spec 14163 1 14172
spec 14155 7117 14173
spec 14148 0 14174
mp 1110 14175 1164
= 6567 6140
= 6569 6144
imp 14177 14178
imp 1110 14179
= 6576 1124
imp 6575 14181
imp 1110 14182
all 14183
+ 1073 1073
= 14185 8
+ 1132 1132
= 14187 372
imp 14186 14188
imp 1129 14189
all 14190
all 14191
spec 1149 1033 1159
spec 14192 1 14193
spec 14184 6126 14194
spec 14180 8 14195
mp 1110 14196 1164
= 6606 6139
= 6608 6192
imp 14198 14199
imp 1110 14200
= 6615 1124
imp 6614 14202
imp 1110 14203
all 14204
+ 1072 1072
= 14206 8
+ 1187 1187
= 14208 372
imp 14207 14209
imp 1129 14210
all 14211
all 14212
spec 12184 1032 12185
spec 14213 1 14214
spec 14205 6125 14215
spec 14201 20 14216
mp 1110 14217 1164
spec 6641 113 6671
mp 6637 14219 6681
mp 1110 14220 1164
mp 6600 14218 14221
mp 6561 14197 14222
mp 14142 14176 14223
= 6026 1251
imp 1768 14225
imp 1249 14226
= 6082 11
imp 2521 14228
imp 1255 14229
all 14230
spec 1267 113 1268
spec 14231 1035 14232
spec 14227 1035 14233
mp 1247 14234 1329
mp 1247 14235 1329
subst 6279 14140 14005 14224 14236
mp 14127 14139 14237
subst 14004 14006 13855 14126 14238
mp 13981 14003 14239
mp 1761 14240 1832
subst 13841 13856 13753 13980 14241
mp 13840 13854 14242
subst 13751 13754 13457 13839 14243
spec 353 13400 593
subst 13748 13749 13457 14244 14245
mp 13724 13747 14246
mp 2016 14247 2680
subst 13456 13606 13457 13723 14248
subst 13456 13457 13447 13605 14249
mp 13453 13454 14250
intro 14251
mp 13411 13451 14252
= 11958 13391
imp 14254 95
all 14255
imp 14256 95
= 11975 13412
imp 14258 95
all 14259
imp 14260 95
+ 13412 8
= 13421 14262
imp 14263 95
all 14264
imp 14265 95
imp 2796 14266
imp 14261 14267
+ 13588 0
= 14269 13432
imp 14270 95
all 14271
imp 14272 95
+ 13590 0
+ 13432 8
= 14274 14275
imp 14276 95
all 14277
imp 14278 95
imp 109 14279
imp 14273 14280
all 14281
s 13235
+ 12596 14283
+ 14284 0
= 14285 113
imp 14286 95
all 14287
imp 14288 95
+ 14284 20
+ 14290 0
= 14291 136
imp 14292 95
all 14293
imp 14294 95
imp 109 14295
imp 14289 14296
all 14297
all 14298
spec 145 12001 593
spec 14299 13399 14300
spec 14282 113 14301
spec 14268 0 14302
spec 12581 6011 12614
mp 12570 14304 12623
mp 13379 14305 593
mp 14257 14303 14306
mp 13388 14307 593
mp 13407 14253 14308
mp 13398 13401 14309
intro 14310
mp 13389 13390 14311
intro 14312
intro 14313
gen 14314
gen 14315
gen 14316
gen 14317
spec 13384 237 14318
spec 13375 128 14319
spec 13362 20 14320
spec 13353 0 14321
mp 547 14322 593
mp 561 14323 593
mp 11882 593 14324
* 237 57
+ 14326 0
= 14327 546
spec 11885 57 593
* 362 57
+ 14330 0
= 14331 540
imp 541 14332
* 598 57
+ 14334 0
= 14335 595
imp 11898 14336
all 14337
* 615 57
+ 14339 0
= 14340 6000
imp 11902 14341
all 14342
all 14343
* 113 57
+ 14345 0
= 14346 6000
imp 11909 14347
all 14348
all 14349
all 14350
* 128 57
+ 14352 8
= 11916 14353
imp 14354 95
all 14355
imp 14356 95
+ 14353 0
= 14358 6061
imp 14359 95
all 14360
imp 14361 95
+ 14326 20
+ 14363 0
= 14364 8
imp 14365 95
all 14366
imp 14367 95
= 11 14363
imp 14369 95
all 14370
imp 14371 95
= 14353 0
imp 14372 14373
imp 14368 14374
spec 206 14346 593
spec 14375 6000 14376
= 11928 14353
imp 14378 95
all 14379
imp 14380 95
imp 14381 95
spec 11945 14346 11946
+ 6061 14353
s 14384
+ 14385 0
= 14386 14384
imp 14387 95
all 14388
imp 14389 95
+ 6000 14346
spec 173 14391 593
= 11958 14384
imp 14393 95
all 14394
imp 14395 95
= 14386 11957
imp 14397 95
all 14398
imp 14399 95
+ 6083 14363
s 14401
+ 14402 0
= 14403 11970
imp 14404 95
all 14405
imp 14406 95
= 14403 8
imp 14408 95
all 14409
imp 14410 95
imp 11979 14411
imp 14407 14412
+ 14330 113
+ 11986 14414
s 14415
+ 14416 0
= 14417 20
imp 14418 95
all 14419
imp 14420 95
= 14417 8
imp 14422 95
all 14423
imp 14424 95
imp 109 14425
imp 14421 14426
all 14427
s 14391
spec 126 14429 593
spec 14428 12001 14430
spec 14413 14391 14431
+ 14429 1
= 14433 12001
spec 14398 1 593
+ 14385 1
= 14436 0
= 14429 737
= 14385 2018
= 14436 2021
imp 2020 14440
imp 14439 14441
= 14402 8
+ 14402 1
= 14444 11
imp 2020 14445
imp 14443 14446
all 14447
= 14416 8
+ 14416 20
= 14450 11
imp 281 14451
imp 14449 14452
all 14453
all 14454
spec 351 14429 593
spec 14455 1 14456
spec 14448 737 14457
spec 14442 1934 14458
= 14385 0
+ 57 14391
+ 57 14384
= 14462 0
= 14391 2048
= 14384 0
= 14462 1527
imp 14465 14466
imp 1525 14467
= 14401 0
+ 57 14401
= 14470 11
imp 14469 14471
imp 1531 14472
all 14473
spec 1543 14391 1544
spec 14474 1336 14475
spec 14468 2048 14476
mp 1523 14477 1591
+ 12208 12013
+ 12215 12020
= 14480 2056
imp 12856 14481
imp 855 14482
+ 12223 12028
= 14484 784
imp 12862 14485
imp 855 14486
all 14487
+ 12232 12037
= 14489 372
imp 12869 14490
imp 874 14491
all 14492
all 14493
spec 12453 1034 12454
spec 14494 57 14495
spec 14488 2047 14496
spec 14483 0 14497
mp 855 14498 923
mp 12854 14499 12938
= 14346 12013
= 14384 12532
imp 14373 14502
imp 12531 14503
= 14363 0
= 14401 11
imp 14505 14506
imp 12536 14507
all 14508
spec 12547 14346 12548
spec 14509 12208 14510
spec 14504 12013 14511
mp 12267 14512 12342
= 14345 1035
= 14352 1248
= 14353 1251
imp 105 14516
imp 14515 14517
= 14326 8
= 14363 11
imp 281 14520
imp 14519 14521
all 14522
= 14330 8
+ 14330 20
= 14525 11
imp 281 14526
imp 14524 14527
all 14528
all 14529
spec 351 14345 593
spec 14530 0 14531
spec 14523 1035 14532
spec 14518 1594 14533
= 14352 0
= 753 0
* 57 1035
* 57 1034
= 14538 1034
* 57 1
= 14540 1
* 57 1045
= 14542 1045
* 57 1051
= 14544 1051
imp 14543 14545
imp 14541 14546
* 57 1059
= 14548 8
* 57 1065
= 14550 1124
imp 14549 14551
imp 14541 14552
all 14553
= 14540 20
* 57 1074
= 14556 8
* 57 1080
= 14558 372
imp 14557 14559
imp 14555 14560
all 14561
all 14562
= 733 8
* 57 815
= 14565 372
imp 14564 14566
imp 14555 14567
all 14568
all 14569
all 14570
= 753 20
* 57 396
= 14573 372
imp 14564 14574
imp 14572 14575
all 14576
all 14577
all 14578
all 14579
spec 405 57 593
spec 14580 1 14581
spec 14571 1034 14582
spec 14563 1 14583
spec 14554 1034 14584
spec 14547 0 14585
spec 52 57 593
mp 14541 14586 14587
* 57 1033
= 14589 1033
* 57 1044
= 14591 1044
* 57 1113
= 14593 1113
imp 14592 14594
imp 14541 14595
* 57 1058
= 14597 8
* 57 1121
= 14599 1124
imp 14598 14600
imp 14541 14601
all 14602
* 57 1073
= 14604 8
* 57 1132
= 14606 372
imp 14605 14607
imp 14555 14608
all 14609
all 14610
spec 14571 1033 14582
spec 14611 1 14612
spec 14603 1033 14613
spec 14596 8 14614
mp 14541 14615 14587
* 57 1032
= 14617 1032
* 57 1043
= 14619 1043
* 57 1170
= 14621 1170
imp 14620 14622
imp 14541 14623
* 57 1057
= 14625 8
* 57 1178
= 14627 1124
imp 14626 14628
imp 14541 14629
all 14630
* 57 1072
= 14632 8
* 57 1187
= 14634 372
imp 14633 14635
imp 14555 14636
all 14637
all 14638
spec 14571 1032 14582
spec 14639 1 14640
spec 14631 1032 14641
spec 14624 20 14642
mp 14541 14643 14587
* 57 57
= 14645 57
* 57 1211
= 14647 1211
imp 14541 14648
imp 14646 14649
= 14540 8
= 14647 784
imp 14651 14652
imp 14646 14653
all 14654
= 14645 20
= 14647 372
imp 14651 14657
imp 14656 14658
all 14659
all 14660
* 57 888
= 14662 372
imp 14564 14663
imp 14656 14664
all 14665
all 14666
all 14667
spec 14580 57 14581
spec 14668 1 14669
spec 14661 57 14670
spec 14655 1 14671
spec 14650 113 14672
spec 59 57 593
mp 14646 14673 14674
mp 14541 14675 14587
mp 14618 14644 14676
mp 14590 14616 14677
mp 14539 14588 14678
= 753 61
imp 1768 14680
imp 1576 14681
= 771 65
imp 2521 14683
imp 1531 14684
all 14685
= 732 65
imp 281 14687
imp 1531 14688
all 14689
all 14690
spec 389 57 593
spec 14691 113 14692
spec 14686 57 14693
spec 14682 1035 14694
mp 1576 14695 1587
mp 1247 14696 1329
subst 14536 14537 1035 14679 14697
* 0 128
= 395 14699
spec 72 113 593
spec 14700 57 14701
subst 14535 733 1035 14698 14702
mp 14514 14534 14703
mp 1761 14704 1832
subst 14373 12117 12013 12193 14705
mp 14501 14513 14706
subst 14465 14479 2048 14500 14707
mp 14464 14478 14708
subst 14463 2049 737 2186 14709
spec 353 14391 593
subst 14460 14461 737 14710 14711
mp 14438 14459 14712
mp 2016 14713 2680
subst 14437 1935 737 2015 14714
subst 14437 737 12001 12351 14715
mp 14434 14435 14716
intro 14717
mp 14400 14432 14718
spec 12581 14346 12614
mp 12570 14720 12623
mp 14381 14721 593
mp 14396 14719 14722
mp 14390 14392 14723
intro 14724
mp 14382 14383 14725
mp 14362 14377 14726
s 14353
+ 14728 0
= 14729 6061
imp 14730 95
all 14731
imp 14732 95
imp 14733 95
s 14363
+ 14735 0
= 14736 8
imp 14737 95
all 14738
imp 14739 95
imp 14740 95
imp 14741 14372
spec 343 14346 593
spec 14742 6000 14743
+ 7303 6061
s 14745
+ 14746 0
= 14747 14745
imp 14748 95
all 14749
imp 14750 95
+ 114 6000
spec 173 14752 593
+ 6061 14728
+ 14754 0
= 14755 14745
imp 14756 95
all 14757
imp 14758 95
= 14747 14754
imp 14760 95
all 14761
imp 14762 95
+ 3865 6083
s 14764
+ 14765 0
+ 6083 14735
= 14766 14767
imp 14768 95
all 14769
imp 14770 95
+ 14767 0
= 14772 8
imp 14773 95
all 14774
imp 14775 95
= 14766 8
imp 14777 95
all 14778
imp 14779 95
imp 14776 14780
imp 14771 14781
+ 12104 11986
s 14783
+ 14784 0
= 14785 20
imp 14786 95
all 14787
imp 14788 95
= 14785 8
imp 14790 95
all 14791
imp 14792 95
imp 109 14793
imp 14789 14794
all 14795
s 14346
+ 6000 14797
s 14752
spec 126 14799 593
spec 14796 14798 14800
spec 14782 14752 14801
+ 14799 1
= 14803 14798
spec 14761 1 593
+ 14746 1
= 14806 0
= 0 14754
= 14754 0
+ 61 11237
+ 12208 14810
+ 12207 11237
= 14812 736
+ 12212 11242
= 14814 762
+ 61 11242
+ 12215 14816
= 14817 767
imp 14815 14818
imp 855 14819
+ 12220 11254
= 14821 8
+ 61 11254
+ 12223 14823
= 14824 784
imp 14822 14825
imp 855 14826
all 14827
+ 12229 11263
= 14829 8
+ 61 11263
+ 12232 14831
= 14832 372
imp 14830 14833
imp 874 14834
all 14835
all 14836
spec 12453 11237 12454
spec 14837 57 14838
spec 14828 736 14839
spec 14820 0 14840
mp 855 14841 923
+ 1337 11236
= 14843 735
+ 1345 8527
= 14845 755
+ 7015 11282
= 14847 861
imp 14846 14848
imp 752 14849
+ 1357 8536
= 14851 8
+ 7023 11290
= 14853 784
imp 14852 14854
imp 752 14855
all 14856
+ 1370 8547
= 14858 8
+ 12253 11298
= 14860 372
imp 14859 14861
imp 789 14862
all 14863
all 14864
spec 12492 11236 12493
spec 14865 57 14866
spec 14857 735 14867
spec 14850 8 14868
mp 752 14869 850
+ 744 734
= 14871 734
+ 758 754
= 14873 754
+ 1452 7475
= 14875 929
imp 14874 14876
imp 752 14877
+ 776 772
= 14879 8
+ 1460 8057
= 14881 784
imp 14880 14882
imp 752 14883
all 14884
+ 795 791
= 14886 8
+ 1469 8677
= 14888 372
imp 14887 14889
imp 789 14890
all 14891
all 14892
spec 12520 734 12521
spec 14893 57 14894
spec 14885 734 14895
spec 14878 20 14896
mp 752 14897 850
+ 971 970
= 14899 970
imp 855 14900
imp 855 14901
= 14899 784
imp 1217 14903
imp 855 14904
all 14905
= 14899 372
imp 1217 14907
imp 874 14908
all 14909
all 14910
spec 2502 57 2503
spec 14911 57 14912
spec 14906 57 14913
spec 14902 113 14914
mp 855 14915 923
mp 855 14916 923
mp 14872 14898 14917
mp 14844 14870 14918
mp 14813 14842 14919
= 14797 14810
= 14728 0
= 14754 12532
imp 14922 14923
imp 12531 14924
= 14735 0
= 14767 11
imp 14926 14927
imp 12536 14928
all 14929
spec 12547 14797 12548
spec 14930 12208 14931
spec 14925 14810 14932
mp 12267 14933 12342
+ 57 14346
+ 57 14353
= 14936 0
+ 1336 12013
+ 1349 12020
= 14939 14816
imp 11360 14940
imp 855 14941
+ 1361 12028
= 14943 784
imp 11366 14944
imp 855 14945
all 14946
+ 1374 12037
= 14948 372
imp 11373 14949
imp 874 14950
all 14951
all 14952
spec 1395 1034 1396
spec 14953 57 14954
spec 14947 11237 14955
spec 14942 0 14956
mp 855 14957 923
mp 11358 14958 11434
= 14936 1527
imp 14373 14960
imp 1525 14961
+ 57 14363
= 14963 11
imp 14505 14964
imp 1531 14965
all 14966
spec 1543 14346 1544
spec 14967 1336 14968
spec 14962 12013 14969
mp 1523 14970 1591
mp 14501 14971 14706
subst 14937 14938 14810 14959 14972
spec 353 14346 593
subst 14922 14935 14810 14973 14974
mp 14921 14934 14975
subst 14809 14811 737 14920 14976
refl 14798
law 14978
subst 14808 14798 737 14977 14979
= 14799 737
= 14746 2018
= 14806 2021
imp 2020 14983
imp 14982 14984
= 14765 8
+ 14765 1
= 14987 11
imp 2020 14988
imp 14986 14989
all 14990
= 14784 8
+ 14784 20
= 14993 11
imp 281 14994
imp 14992 14995
all 14996
all 14997
spec 351 14799 593
spec 14998 1 14999
spec 14991 737 15000
spec 14985 1934 15001
= 14746 0
+ 57 14752
+ 57 14745
= 15005 0
= 14752 2048
= 14745 0
= 15005 1527
imp 15008 15009
imp 1525 15010
= 14764 0
+ 57 14764
= 15013 11
imp 15012 15014
imp 1531 15015
all 15016
spec 1543 14752 1544
spec 15017 1336 15018
spec 15011 2048 15019
mp 1523 15020 1591
= 14745 12094
imp 7125 15022
imp 12092 15023
= 14764 11
imp 12271 15025
imp 12098 15026
all 15027
spec 12111 6000 12112
spec 15028 12013 15029
spec 15024 12208 15030
mp 12090 15031 12202
mp 12267 15032 12342
subst 15008 13082 2048 13132 15033
mp 15007 15021 15034
subst 15006 2049 737 2186 15035
spec 353 14752 593
subst 15003 15004 737 15036 15037
mp 14981 15002 15038
mp 2016 15039 2680
subst 14807 1935 737 2015 15040
subst 14807 737 14798 14980 15041
mp 14804 14805 15042
intro 15043
mp 14763 14802 15044
= 14772 13269
imp 15046 95
all 15047
imp 15048 95
imp 14740 15049
imp 13268 15050
spec 13289 14797 13306
spec 15051 6000 15052
mp 13263 15053 13321
mp 14733 15054 593
mp 14759 15045 15055
mp 14751 14753 15056
intro 15057
mp 14734 14744 15058
mp 14357 14727 15059
intro 15060
gen 15061
gen 15062
gen 15063
gen 15064
spec 14351 237 15065
spec 14344 128 15066
spec 14338 20 15067
spec 14333 0 15068
mp 547 15069 593
mp 14328 14329 15070
intro 15071
mp 11887 14325 15072
intro 15073
intro 15074
mp 11891 13346 15075
intro 15076
mp 11894 11896 15077
intro 15078
imp 11786 11777
imp 11805 11796
all 15081
spec 219 546 593
spec 15082 237 15083
spec 15080 0 15084
mp 11773 15085 593
mp 544 15086 593
mp 547 15079 15087
intro 15088
intro 15089
mp 563 11876 15090
intro 15091
mp 554 593 593
intro 15093
intro 15094
mp 11772 593 15095
intro 15096
dne 15097
mp 554 15092 15098
intro 15099
mp 548 593 593
intro 15101
intro 15102
mp 11772 593 15103
intro 15104
dne 15105
mp 548 15100 15106
intro 15107
mp 539 593 593
intro 15109
intro 15110
mp 11840 593 15111
intro 15112
dne 15113
mp 539 15108 15114
intro 15115
mp 533 593 593
intro 15117
intro 15118
mp 11840 593 15119
intro 15120
dne 15121
mp 533 15116 15122
intro 15123
mp 11622 593 593
intro 15125
intro 15126
mp 11624 593 15127
intro 15128
dne 15129
mp 522 15130 593
mp 526 593 593
intro 15132
intro 15133
mp 11620 15131 15134
intro 15135
dne 15136
intro 15137
mp 527 15124 15138
intro 15139
intro 15140
intro 15141
intro 15142
intro 15143
gen 15144
gen 15145
gen 15146
gen 15147
gen 15148
gen 15149
intro 15150
imp 293 183
+ 149 0
= 15153 128
imp 15154 95
imp 457 15155
imp 15156 95
imp 15157 95
all 15158
imp 15159 95
imp 299 15160
imp 15161 95
imp 15152 15162
imp 15163 95
imp 15164 95
all 15165
= 438 237
imp 15167 95
imp 322 15168
imp 15169 95
imp 15170 95
all 15171
imp 15172 95
imp 479 15173
imp 15174 95
imp 475 15175
imp 15176 95
imp 15177 95
all 15178
imp 15179 95
spec 487 20 593
spec 15180 8 15181
= 28 128
imp 15183 95
all 15184
imp 15185 95
+ 8 76
= 15187 113
spec 15184 76 593
+ 20 149
= 15190 0
imp 11910 452
= 221 128
imp 15193 95
all 15194
imp 15195 95
= 148 237
imp 15197 95
imp 273 15198
imp 15199 95
imp 15200 95
all 15201
imp 15202 95
imp 15196 15203
imp 15204 95
imp 15192 15205
imp 15206 95
= 0 128
imp 11910 15208
+ 395 8
= 15210 237
imp 15211 95
all 15212
imp 15213 95
imp 15214 95
imp 457 15215
imp 15216 95
imp 15196 15217
imp 15218 95
imp 15209 15219
imp 15220 95
imp 15221 15154
imp 15207 15222
= 128 1
imp 15224 452
= 221 237
imp 15226 95
all 15227
imp 15228 95
* 237 20
+ 15230 0
= 15231 362
imp 15232 95
imp 11882 15233
imp 15234 95
imp 15235 95
all 15236
imp 15237 95
imp 15229 15238
imp 15239 95
imp 15225 15240
imp 15241 95
= 0 237
imp 15224 15243
+ 369 8
= 15245 362
imp 15246 95
all 15247
imp 15248 95
imp 15249 95
imp 273 15250
imp 15251 95
imp 15229 15252
imp 15253 95
imp 15244 15254
imp 15255 95
imp 15256 276
imp 15242 15257
all 15258
= 458 598
imp 15260 95
imp 457 15261
imp 15262 95
imp 15263 95
all 15264
imp 15265 95
imp 299 15266
imp 15267 95
imp 453 15268
imp 15269 95
= 0 362
imp 293 15271
= 323 598
imp 15273 95
all 15274
imp 15275 95
imp 15276 95
imp 322 15277
imp 15278 95
imp 299 15279
imp 15280 95
imp 15272 15281
imp 15282 95
= 438 362
imp 15283 15284
imp 15270 15285
all 15286
all 15287
spec 500 113 593
spec 15288 20 15289
spec 15259 0 15290
spec 15223 8 15291
mp 15164 15292 593
mp 316 15293 593
* 0 20
+ 15295 8
+ 149 20
= 0 15297
= 15297 45
* 0 113
= 304 15300
spec 72 20 593
spec 15301 0 15302
refl 372
law 15304
subst 15299 76 15295 15303 15305
subst 15298 372 15296 15306 15305
+ 8 15295
= 28 45
spec 18 8 593
spec 15309 15295 15310
= 15190 28
refl 15187
law 15313
subst 15312 76 15295 15303 15314
subst 15191 15308 15296 15311 15315
subst 15191 15296 372 15307 15316
subst 15191 372 113 15294 15317
mp 15188 15189 15318
intro 15319
mp 15186 593 15320
intro 15321
gen 15322
mp 15166 15182 15323
intro 15324
dne 15325
intro 15326
gen 15327
gen 15328
gen 15329
mp 518 15151 15330
intro 15331
imp 293 95
imp 11910 293
+ 264 0
= 15335 237
imp 15336 95
imp 273 15337
imp 15338 95
imp 15339 95
all 15340
imp 15341 95
imp 15196 15342
imp 15343 95
imp 15334 15344
imp 15345 95
imp 15221 462
imp 15346 15347
imp 15196 15348
imp 15256 279
imp 15242 15350
imp 15229 15351
all 15352
imp 15284 95
imp 322 15354
imp 15355 95
imp 15283 15356
imp 15270 15357
imp 299 15358
all 15359
all 15360
spec 494 113 593
spec 15361 20 15362
spec 15353 8 15363
spec 15349 0 15364
= 1 20
imp 15366 95
= 5 113
imp 15368 95
all 15369
imp 15370 95
imp 2020 95
imp 15372 225
imp 103 15373
spec 202 1 593
spec 15374 20 15375
spec 103 20 593
mp 15371 15376 15377
subst 183 1 20 593 2676
mp 293 593 15379
intro 15380
mp 15367 15378 15381
mp 299 15365 15382
mp 469 15383 593
mp 334 15384 593
mp 439 593 593
intro 15386
intro 15387
mp 441 15385 15388
intro 15389
dne 15390
mp 439 593 15391
intro 15392
+ 383 8
= 15394 0
mp 318 593 593
intro 15396
intro 15397
mp 333 593 15398
intro 15399
dne 15400
mp 293 15401 593
spec 6 0 593
= 15394 16
= 383 0
= 383 15295
refl 75
law 15407
subst 15406 20 1 593 15408
subst 15405 740 1 1312 15409
refl 438
law 15411
subst 15404 75 1 15410 15412
subst 15395 5 0 15403 15413
subst 15395 0 113 15402 15414
mp 439 593 15415
intro 15416
mp 15333 15393 15417
intro 15418
dne 15419
intro 15420
intro 15421
gen 15422
gen 15423
gen 15424
gen 15425
mp 501 15332 15426
intro 15427
mp 466 593 593
intro 15429
intro 15430
mp 468 593 15431
intro 15432
dne 15433
mp 299 15434 593
= 161 128
imp 15436 95
all 15437
imp 15438 95
= 15394 128
imp 15440 95
imp 15439 15441
imp 15442 95
+ 395 20
= 15444 237
imp 15445 95
all 15446
imp 15447 95
imp 15448 95
imp 15439 15449
imp 15450 95
imp 263 15446
imp 15452 95
+ 391 0
= 15454 362
imp 15455 95
imp 11882 15456
imp 15457 95
= 8 20
imp 15459 95
imp 1014 15460
= 161 237
imp 15462 95
all 15463
imp 15464 95
+ 264 8
= 15466 237
imp 15467 95
imp 15465 15468
imp 15469 95
= 259 362
imp 15471 95
all 15472
imp 15473 95
+ 391 20
= 15475 362
imp 15476 95
imp 15474 15477
imp 15478 95
* 237 8
+ 15480 0
= 15481 362
imp 15482 95
imp 11882 15483
imp 15484 95
imp 2631 282
imp 15486 95
imp 15485 15487
imp 15479 15488
= 236 598
imp 15490 95
all 15491
imp 15492 95
* 362 237
+ 15494 113
= 15495 598
imp 15496 95
imp 15493 15497
imp 15498 95
* 362 8
+ 15500 0
= 15501 598
imp 15502 95
imp 2834 15503
imp 15504 95
imp 1014 95
imp 1255 15506
imp 15507 95
imp 15505 15508
imp 15499 15509
all 15510
= 259 615
imp 15512 95
all 15513
imp 15514 95
* 598 362
+ 15516 20
= 15517 615
imp 15518 95
imp 15515 15519
imp 15520 95
* 598 8
+ 15522 0
= 15523 615
imp 15524 95
imp 11686 15525
imp 15526 95
imp 1261 282
imp 15528 95
imp 15527 15529
imp 15521 15530
all 15531
all 15532
* 615 113
+ 15534 20
= 15535 633
imp 15536 95
imp 8230 15537
imp 15538 95
* 615 8
+ 15540 0
= 15541 633
imp 15542 95
imp 13371 15543
imp 15544 95
imp 15545 284
imp 15539 15546
all 15547
all 15548
all 15549
= 265 2891
imp 15551 95
imp 263 15552
imp 15553 95
= 275 2891
imp 15555 95
imp 273 15556
imp 15557 95
imp 15558 284
imp 15554 15559
all 15560
all 15561
all 15562
all 15563
spec 291 237 593
spec 15564 128 15565
spec 15550 113 15566
spec 15533 8 15567
spec 15511 0 15568
spec 15489 20 15569
mp 15470 15570 593
mp 15453 15571 593
mp 15459 593 593
intro 15573
intro 15574
mp 15461 15572 15575
intro 15576
dne 15577
subst 15458 8 20 15578 593
intro 15579
mp 263 593 593
mp 15445 15581 593
intro 15582
mp 15453 15580 15583
mp 269 593 15584
intro 15585
gen 15586
mp 15447 593 15587
intro 15588
dne 15589
intro 15590
mp 15448 593 593
intro 15592
intro 15593
mp 15450 593 15594
intro 15595
dne 15596
mp 15448 15591 15597
intro 15598
mp 15439 593 593
intro 15600
intro 15601
mp 15450 593 15602
intro 15603
dne 15604
mp 15439 15599 15605
intro 15606
= 8 128
imp 11910 15608
imp 15196 15451
imp 15610 95
imp 15609 15611
mp 15610 593 593
intro 15613
intro 15614
mp 15612 593 15615
intro 15616
dne 15617
mp 15196 15618 593
mp 15451 15607 15619
intro 15620
mp 459 593 593
intro 15622
intro 15623
mp 461 593 15624
intro 15625
dne 15626
mp 459 15621 15627
intro 15628
mp 457 593 593
intro 15630
intro 15631
mp 461 593 15632
intro 15633
dne 15634
mp 457 15629 15635
intro 15636
mp 462 15637 593
mp 15443 593 15638
intro 15639
gen 15640
mp 464 15435 15641
intro 15642
dne 15643
intro 15644
intro 15645
intro 15646
gen 15647
gen 15648
gen 15649
gen 15650
mp 495 15428 15651
intro 15652
= 438 128
imp 15654 95
imp 322 15655
imp 15656 95
imp 15657 95
all 15658
imp 15659 95
imp 15660 95
all 15661
imp 15662 95
imp 225 15663
spec 450 8 593
spec 15664 0 15665
spec 15374 0 15375
spec 103 0 593
mp 103 15667 15668
subst 183 1 0 593 2676
mp 183 593 15670
intro 15671
mp 15372 15669 15672
mp 225 15666 15673
imp 15166 95
imp 11910 183
imp 279 95
all 15677
imp 15678 95
imp 15196 15679
imp 15680 95
imp 15676 15681
imp 15682 95
imp 15683 95
all 15684
imp 15685 95
spec 15684 8 593
imp 462 15346
imp 279 15242
all 15689
imp 15356 15270
all 15691
all 15692
spec 473 113 593
spec 15693 20 15694
spec 15690 8 15695
spec 15688 0 15696
mp 442 15697 593
mp 469 15687 15698
intro 15699
mp 15686 593 15700
intro 15701
gen 15702
mp 444 593 15703
intro 15704
dne 15705
mp 15675 593 15706
intro 15707
gen 15708
mp 447 15674 15709
intro 15710
dne 15711
mp 486 593 15712
intro 15713
imp 183 2670
* 8 1
+ 15716 0
= 15717 20
imp 15718 95
imp 231 15719
imp 15720 95
imp 15721 95
all 15722
imp 15723 95
imp 225 15724
imp 15725 95
imp 15715 15726
imp 15727 95
spec 484 1 593
intro 2676
mp 15715 593 15730
imp 225 15372
spec 181 1 593
spec 15732 0 15733
mp 225 15734 593
subst 10488 0 1 593 10490
mp 2020 15735 15736
intro 15737
dne 15738
intro 15739
mp 15725 15731 15740
intro 15741
mp 15728 15729 15742
intro 15743
mp 486 593 15744
intro 15745
mp 184 15714 15746
intro 15747
dne 15748
gen 15749
gen 15750
mp 488 15653 15751
intro 15752
spec 15732 20 15733
= 221 160
imp 15755 95
all 15756
imp 15757 95
imp 178 225
imp 15758 15759
imp 109 225
imp 479 15761
all 15762
spec 126 57 593
spec 15763 185 15764
spec 15760 20 15765
imp 103 418
spec 167 1 593
spec 15767 0 15768
mp 103 15769 15668
mp 418 15766 15770
mp 322 593 593
intro 15772
intro 15773
mp 441 593 15774
intro 15775
dne 15776
mp 322 15771 15777
mp 299 15754 15778
refl 20
law 15780
subst 317 20 1 593 15781
mp 15366 15779 15782
intro 15783
dne 15784
intro 15785
mp 453 593 15786
spec 463 0 593
mp 442 15788 593
intro 15789
intro 15790
mp 466 15787 15791
intro 15792
intro 15793
gen 15794
gen 15795
gen 15796
gen 15797
mp 474 15753 15798
intro 15799
spec 226 0 593
mp 225 15801 593
imp 15160 95
all 15803
imp 15804 95
imp 15173 95
all 15806
imp 15807 95
refl 8
law 15809
subst 502 8 185 593 15810
= 10 160
imp 15812 95
all 15813
imp 15814 95
* 160 0
+ 15816 8
= 15817 128
imp 15818 95
all 15819
imp 15820 95
imp 15821 95
imp 15815 15822
imp 15823 95
imp 15824 95
all 15825
spec 436 0 593
spec 435 20 15827
= 10 235
imp 15829 95
all 15830
imp 15831 95
* 258 8
+ 15833 0
= 15834 237
imp 15835 95
imp 15832 15836
imp 15837 95
imp 15838 95
all 15839
imp 15840 95
imp 15841 95
all 15842
imp 15843 95
= 10 238
imp 15845 95
all 15846
imp 15847 95
+ 243 0
= 15849 362
imp 15850 95
imp 15848 15851
imp 15852 95
imp 15853 95
all 15854
imp 15855 95
imp 15856 95
all 15857
imp 15858 95
spec 15857 0 593
= 161 258
imp 15861 95
all 15862
imp 15863 95
imp 15864 15819
imp 15865 95
spec 15839 8 593
mp 15864 593 593
mp 15818 15868 593
intro 15869
mp 15866 15867 15870
intro 15871
mp 15841 15860 15872
intro 15873
mp 15859 593 15874
intro 15875
gen 15876
mp 15820 593 15877
intro 15878
dne 15879
intro 15880
mp 15821 593 593
intro 15882
intro 15883
mp 15823 593 15884
intro 15885
dne 15886
mp 15821 15881 15887
intro 15888
mp 15815 593 593
intro 15890
intro 15891
mp 15823 593 15892
intro 15893
dne 15894
mp 15815 15889 15895
intro 15896
mp 15824 15897 593
mp 15844 593 15898
intro 15899
gen 15900
mp 15826 15828 15901
intro 15902
dne 15903
subst 15808 185 8 15811 15904
mp 15805 593 15905
intro 15906
gen 15907
mp 188 15802 15908
intro 15909
dne 15910
intro 15911
gen 15912
gen 15913
mp 451 15800 15914
intro 15915
= 425 160
imp 15917 95
all 15918
imp 15919 95
imp 15920 95
imp 423 15921
imp 15922 95
imp 15923 95
all 15924
imp 15925 95
imp 435 15926
all 15927
= 15817 1
imp 15929 95
all 15930
imp 15931 95
imp 15932 95
imp 15815 15933
imp 15934 95
imp 15935 95
all 15936
imp 15937 95
ind 435
+ 64 1
= 15940 1
imp 15941 95
all 15942
imp 15943 95
imp 15944 95
imp 418 15945
imp 15946 95
spec 15936 1 593
spec 418 0 593
mp 418 593 15949
* 185 1
+ 15951 1
= 15952 1
spec 15942 1 593
* 9 1
+ 15955 1
= 15956 0
mul0 185
law 15958
add0 15951
law 15960
subst 15957 15951 1 15959 15961
mp 15953 15954 15962
intro 15963
mp 15944 15950 15964
intro 15965
mp 15947 15948 15966
intro 15967
mp 15938 15939 15968
+ 246 8
= 15970 258
imp 15971 95
all 15972
imp 15973 95
imp 15974 95
imp 15832 15975
imp 15976 95
imp 15977 95
all 15978
imp 15979 95
mp 429 593 593
intro 15981
intro 15982
mp 431 593 15983
intro 15984
dne 15985
* 238 0
+ 15987 8
= 15988 235
imp 15989 95
all 15990
imp 15991 95
imp 15992 95
imp 15848 15993
imp 15994 95
imp 15995 95
all 15996
imp 15997 95
= 9 258
imp 15999 95
s 160
+ 16001 0
= 16002 235
imp 16003 95
all 16004
imp 16005 95
+ 246 160
= 16007 258
imp 16008 95
all 16009
imp 16010 95
imp 16011 95
imp 16006 16012
imp 16013 95
spec 15996 9 593
= 161 235
imp 16016 95
all 16017
imp 16018 95
imp 6392 95
s 258
+ 16021 0
= 16022 8
imp 16023 95
all 16024
imp 16025 95
imp 16020 16026
imp 7381 16027
spec 202 9 593
spec 16028 258 16029
mp 16019 16030 593
mp 16000 16031 593
mp 16006 593 16032
+ 424 9
= 16034 160
spec 16009 0 593
+ 243 160
= 16037 0
s 425
+ 243 20
s 16040
= 16041 185
refl 16039
law 16043
subst 16042 425 20 593 16044
addS 424 8
law 16046
subst 16038 16039 160 16045 16047
mp 16035 16036 16048
intro 16049
mp 16011 16033 16050
intro 16051
mp 16014 16015 16052
intro 16053
mp 15998 593 16054
intro 16055
= 221 235
imp 16057 95
all 16058
imp 16059 95
+ 246 1
= 16061 258
imp 16062 95
all 16063
imp 16064 95
imp 16065 95
imp 16060 16066
imp 16067 95
spec 15996 1 593
spec 418 113 593
mp 16060 593 16070
* 258 185
+ 16072 1
= 16073 160
spec 16063 185 593
* 235 9
+ 16076 1
= 16077 0
+ 424 258
+ 243 235
= 16080 0
+ 70 0
+ 70 160
= 16082 16083
= 0 235
= 0 160
refl 9
law 16087
subst 16086 9 258 593 16088
refl 258
law 16090
subst 16085 258 9 16089 16091
+ 64 9
refl 16093
law 16094
subst 16084 9 258 16092 16095
subst 16081 16034 160 16048 16096
mulS 258 0
law 16098
add0 16072
law 16100
subst 16078 16072 16079 16099 16101
subst 16078 16079 160 16097 16102
mp 16074 16075 16103
intro 16104
mp 16065 16071 16105
intro 16106
mp 16068 16069 16107
intro 16108
mp 15998 593 16109
intro 16110
mp 16000 16056 16111
intro 16112
dne 16113
mp 15998 593 16114
intro 16115
gen 16116
mp 428 15986 16117
intro 16118
dne 16119
intro 16120
mp 423 593 593
intro 16122
intro 16123
mp 431 593 16124
intro 16125
dne 16126
mp 423 16121 16127
mp 15980 593 16128
intro 16129
gen 16130
mp 434 593 16131
intro 16132
dne 16133
intro 16134
gen 16135
mp 15928 15969 16136
gen 16137
mp 437 15916 16138
intro 16139
gen 15770
mp 419 16140 16141
intro 16142
imp 118 95
= 16 20
spec 408 8 593
mp 212 593 593
intro 16147
intro 16148
mp 215 593 16149
intro 16150
dne 16151
imp 13389 8268
spec 198 20 593
spec 16153 8 16154
mp 16144 16155 593
mp 211 16152 16156
spec 18 0 593
spec 17 8 16158
subst 7119 11 20 16157 16159
mp 16145 16146 16160
intro 16161
mp 410 593 16162
intro 16163
mp 213 593 593
intro 16165
intro 16166
mp 215 593 16167
intro 16168
dne 16169
mp 118 16170 593
subst 10488 0 1 16171 10490
subst 8268 1 0 16172 15377
mp 410 593 16173
intro 16174
mp 16144 16164 16175
intro 16176
dne 16177
intro 16178
gen 16179
gen 16180
gen 16181
mp 414 16143 16182
intro 16183
+ 15480 128
* 362 16185
= 16186 0
* 391 0
+ 16188 393
* 15494 8
* 362 128
+ 16190 16191
= 16192 0
+ 76 393
+ 149 16191
= 16195 15153
refl 16194
law 16197
subst 16196 393 8 593 16198
+ 70 16191
= 16192 16200
refl 16189
law 16202
subst 16201 391 20 593 16203
subst 16193 16194 372 16199 16204
* 128 237
* 0 16206
* 113 237
+ 16207 16208
= 0 16192
+ 16207 393
* 237 362
* 8 16212
+ 16213 16191
+ 16213 0
= 16214 16215
* 0 362
= 367 16217
spec 72 237 593
spec 16218 113 16219
refl 16211
law 16221
subst 16216 393 16208 16220 16222
+ 0 16191
= 16192 16224
= 16190 0
* 16206 0
* 16212 8
= 16228 0
* 0 237
* 128 16230
* 8 362
* 237 16232
= 16233 0
* 14699 237
* 8 237
* 16236 0
* 8 369
= 16237 16238
spec 92 0 593
spec 91 128 16240
spec 16239 237 16241
* 395 237
* 15480 362
= 16244 16217
= 369 16230
spec 72 128 593
spec 16246 0 16247
refl 16243
law 16249
subst 16245 395 14699 16248 16250
= 0 16244
* 15480 0
* 237 65
= 16253 16254
* 15500 0
* 362 65
= 16256 16257
all 16258
spec 92 128 593
spec 16259 0 16260
spec 16255 237 16261
subst 16252 16243 16231 16262 16250
subst 16234 16243 16235 16251 16263
subst 16234 16235 16207 16242 16264
* 128 369
* 237 15500
= 16267 369
spec 16218 0 16219
refl 16266
law 16270
subst 16268 369 16230 16269 16271
* 16212 0
* 237 367
= 16273 16274
spec 16259 237 16260
spec 16275 0 16276
subst 16229 16266 16231 16272 16277
subst 16229 16231 16207 16265 16278
= 16190 70
spec 16218 128 16219
refl 16188
law 16282
subst 16280 391 16206 16281 16283
subst 16226 16227 16207 16279 16284
subst 16225 16188 16207 16285 16203
subst 16193 16211 16209 16223 16286
subst 16210 16189 16209 16287 16203
+ 14699 113
* 237 16289
+ 16236 128
* 362 16291
= 16292 0
* 237 14699
+ 16294 393
* 362 16236
+ 16296 16191
= 16297 0
= 16297 16224
= 16296 0
* 0 391
* 8 15494
= 16302 65
refl 16301
law 16304
subst 16303 391 16206 16281 16305
* 16230 128
* 16232 0
* 8 367
= 16308 16309
spec 91 237 16240
spec 16310 128 16311
* 369 128
* 15500 237
= 16314 16230
refl 16313
law 16316
subst 16315 369 16230 16269 16317
= 0 16314
* 15522 0
* 598 65
= 16320 16321
all 16322
spec 92 237 593
spec 16323 0 16324
spec 16258 128 16325
subst 16319 16313 16294 16326 16317
subst 16300 16313 16307 16318 16327
subst 16300 16307 16301 16312 16328
subst 16300 16301 16207 16306 16329
refl 16295
law 16331
subst 16299 16294 16207 16330 16332
subst 16298 16211 16209 16223 16333
+ 16236 0
* 362 16335
+ 16296 367
= 16336 16337
* 598 11
+ 15522 11633
= 16339 16340
all 16341
spec 80 237 593
spec 16342 14699 16343
spec 16338 113 16344
subst 16293 16295 16209 16334 16345
= 16186 367
+ 0 128
= 16185 16348
refl 396
law 16350
subst 16349 395 14699 16248 16351
refl 397
law 16353
subst 16347 396 16289 16352 16354
subst 16187 16290 16209 16346 16355
subst 16187 16209 16189 16288 16356
subst 16187 16189 372 16205 16357
intro 16358
intro 16359
gen 16360
gen 16361
gen 16362
gen 16363
gen 16364
gen 16365
mp 406 16184 16366
intro 16367
= 264 0
* 8 20
* 20 113
= 16371 76
refl 16370
law 16373
subst 16372 20 0 593 16374
= 264 15300
refl 383
law 16377
subst 16376 113 8 593 16378
subst 16369 16370 65 16375 16379
intro 16380
intro 16381
gen 16382
gen 16383
gen 16384
gen 16385
mp 390 16368 16386
intro 16387
+ 15522 237
+ 15500 128
+ 16389 16390
= 16391 0
* 363 0
+ 16393 365
+ 598 362
* 16395 8
+ 16396 8320
= 16397 0
+ 76 365
+ 149 8320
= 16400 15153
refl 16399
law 16402
subst 16401 365 8 593 16403
+ 70 8320
= 16397 16405
refl 16394
law 16407
subst 16406 363 20 593 16408
subst 16398 16399 372 16404 16409
+ 16217 6083
+ 16230 16411
= 0 16397
+ 16230 16217
+ 16414 6083
* 8 598
+ 16232 16416
+ 16417 0
+ 16416 0
+ 16232 16419
= 16418 16420
* 20 598
+ 16422 8
+ 16423 0
+ 16422 11
= 16424 16425
all 16426
spec 26 16230 593
spec 16427 16217 16428
spec 16421 6083 16429
+ 16414 365
+ 16417 8320
= 16432 16418
+ 0 237
= 545 16434
spec 18 128 593
spec 16435 113 16436
refl 16431
law 16438
subst 16433 365 6083 16437 16439
+ 0 8320
= 16397 16441
= 16396 0
* 13235 0
+ 362 598
* 16445 8
= 16446 0
+ 369 367
+ 15500 15522
= 16449 0
+ 16230 367
+ 16232 15522
+ 16232 0
= 16452 16453
* 0 598
= 11633 16455
spec 72 362 593
spec 16456 0 16457
refl 16451
law 16459
subst 16454 367 16217 16458 16460
+ 0 15522
= 16449 16462
refl 16448
law 16464
subst 16463 369 16230 16269 16465
subst 16450 16451 16414 16461 16466
* 16445 0
+ 367 11633
= 16468 16469
* 5904 0
+ 11633 65
= 16471 16472
all 16473
spec 86 237 593
spec 16474 362 16475
spec 16470 0 16476
subst 16447 16448 16414 16467 16477
= 16396 70
+ 0 598
= 2773 16480
spec 18 362 593
spec 16481 237 16482
refl 16393
law 16484
subst 16479 363 13235 16483 16485
subst 16443 16444 16414 16478 16486
subst 16442 16393 16414 16487 16408
subst 16398 16431 16415 16440 16488
subst 16398 16415 16412 16430 16489
subst 16413 16394 16412 16490 16408
+ 16217 128
+ 16230 113
+ 16492 16493
+ 16416 237
+ 16232 128
+ 16495 16496
= 16497 0
+ 16230 6083
+ 16217 16499
+ 16416 16453
= 16501 16420
* 20 615
+ 16503 11
+ 16503 0
+ 8 16505
= 16504 16506
all 16507
spec 37 16217 593
spec 16508 16230 16509
spec 16502 6083 16510
+ 128 16493
+ 16217 16512
+ 237 16496
+ 16416 16514
= 16515 16419
= 16514 0
+ 16230 365
+ 16232 8320
= 16519 16453
refl 16518
law 16521
subst 16520 365 6083 16437 16522
+ 237 16453
+ 16232 545
= 16524 16525
+ 362 11
+ 8 534
= 16527 16528
all 16529
spec 37 128 593
spec 16530 16230 16531
spec 16526 113 16532
subst 16517 16518 16499 16523 16533
refl 16513
law 16535
subst 16516 16512 16499 16534 16536
+ 16495 0
+ 16416 545
= 16538 16539
+ 16503 8
+ 16541 0
= 16542 16504
all 16543
spec 26 16217 593
spec 16544 128 16545
spec 16540 16493 16546
subst 16498 16513 16500 16537 16547
subst 16498 16500 16412 16511 16548
+ 16492 370
+ 16495 16390
= 16551 16538
= 16390 16348
refl 370
law 16554
subst 16553 369 16230 16269 16555
refl 16550
law 16557
subst 16552 370 16493 16556 16558
+ 0 16390
= 16391 16560
= 16389 16434
refl 368
law 16563
subst 16562 367 16217 16458 16564
refl 371
law 16566
subst 16561 368 16492 16565 16567
subst 16392 16550 16494 16559 16568
subst 16392 16494 16412 16549 16569
subst 16392 16412 16394 16491 16570
subst 16392 16394 372 16410 16571
intro 16572
intro 16573
gen 16574
gen 16575
gen 16576
gen 16577
gen 16578
gen 16579
gen 16580
mp 382 16388 16581
intro 16582
+ 743 8
= 0 16584
= 16584 0
= 16584 16
refl 356
law 16588
subst 16587 355 1 1301 16589
subst 16586 5 0 15403 16590
subst 16585 356 0 16591 16589
subst 281 0 356 16592 593
intro 16593
gen 16594
gen 16595
gen 16596
mp 361 16583 16597
intro 16598
+ 0 57
spec 17 57 16158
+ 8 57
= 0 16602
= 16602 0
s 2
= 7986 185
refl 16605
law 16607
subst 16606 2 0 1780 16608
addS 0 1
law 16610
subst 16604 16605 185 16609 16611
refl 16600
law 16613
subst 16603 16600 185 16612 16614
subst 7537 16600 221 16601 16615
gen 16616
mp 354 16599 16617
intro 16618
= 6061 28
refl 6000
law 16621
subst 16620 20 0 593 16622
+ 0 113
= 365 16624
refl 345
law 16626
subst 16625 113 8 593 16627
subst 10138 6000 11 16623 16628
intro 16629
intro 16630
gen 16631
gen 16632
gen 16633
gen 16634
mp 352 16619 16635
intro 16636
imp 196 95
spec 232 8 8270
mp 16638 16639 593
mp 178 593 16640
intro 16641
dne 16642
intro 16643
gen 16644
gen 16645
mp 344 16637 16646
intro 16647
imp 7302 307
imp 16649 95
= 113 20
imp 16651 95
imp 105 16652
+ 274 113
= 16654 237
imp 16655 95
imp 7313 16656
imp 16657 95
+ 15230 128
= 16659 362
imp 16660 95
imp 5978 16661
imp 16662 95
imp 1768 95
imp 40 16664
imp 16665 95
imp 15485 16666
imp 16663 16667
* 362 113
+ 16669 237
= 16670 598
imp 16671 95
imp 5982 16672
imp 16673 95
imp 2521 95
imp 280 16675
imp 16676 95
imp 15505 16677
imp 16674 16678
all 16679
* 598 128
+ 16681 20
= 16682 615
imp 16683 95
imp 15515 16684
imp 16685 95
imp 15527 15487
imp 16686 16687
all 16688
all 16689
spec 15550 8 15566
spec 16690 113 16691
spec 16680 0 16692
spec 16668 20 16693
mp 16658 16694 593
mp 15453 16695 593
mp 16651 593 593
intro 16697
intro 16698
mp 16653 16696 16699
intro 16700
dne 16701
intro 16702
mp 15453 16703 15583
mp 16651 593 16704
intro 16705
gen 16706
mp 15447 593 16707
intro 16708
dne 16709
intro 16710
mp 15448 16711 15597
intro 16712
mp 15439 16713 15605
intro 16714
= 1 113
imp 16716 95
= 5 128
imp 16718 95
all 16719
imp 16720 95
spec 15374 113 15375
spec 103 113 593
mp 16721 16722 16723
subst 183 1 113 593 2676
mp 11910 593 16725
intro 16726
mp 16717 16724 16727
mp 15196 15618 16728
mp 15451 16715 16729
intro 16730
mp 7302 593 593
mp 306 16732 593
intro 16733
mp 16650 16731 16734
mp 40 593 16735
intro 16736
gen 16737
mp 308 593 16738
intro 16739
dne 16740
intro 16741
mp 309 593 593
intro 16743
intro 16744
mp 311 593 16745
intro 16746
dne 16747
mp 309 16742 16748
intro 16749
mp 303 593 593
intro 16751
intro 16752
mp 311 593 16753
intro 16754
dne 16755
mp 303 16750 16756
intro 16757
mp 313 593 593
intro 16759
intro 16760
mp 315 593 16761
intro 16762
dne 16763
mp 299 16764 15382
mp 312 16758 16765
mp 105 593 16766
intro 16767
subst 10488 0 113 15402 10490
mp 295 593 593
intro 16770
intro 16771
mp 315 593 16772
intro 16773
dne 16774
mp 293 16775 593
subst 281 113 0 16769 16776
mp 105 593 16777
intro 16778
mp 15333 16768 16779
intro 16780
dne 16781
intro 16782
intro 16783
gen 16784
gen 16785
gen 16786
gen 16787
mp 340 16648 16788
intro 16789
= 237 185
imp 16791 95
all 16792
spec 226 128 593
= 221 258
imp 16795 95
all 16796
imp 16797 95
imp 8251 225
imp 16060 16799
spec 15763 160 15764
spec 16800 128 16801
spec 15767 20 15768
mp 15371 16803 15377
mp 16798 16802 16804
intro 15581
intro 16806
mp 268 593 16807
intro 16808
dne 16809
mp 263 16805 16810
mp 15229 16794 16811
= 128 20
imp 280 95
imp 16813 16814
imp 16815 95
= 236 9
imp 16817 95
all 16818
imp 16819 95
* 185 128
+ 16821 113
= 16822 362
imp 16823 95
imp 16820 16824
imp 16825 95
* 185 20
+ 16827 8
= 16828 362
imp 16829 95
imp 165 16830
imp 16831 95
= 114 237
imp 16833 95
all 16834
imp 16835 95
= 545 113
imp 16837 95
all 16838
imp 16839 95
= 11 362
imp 16841 95
all 16842
imp 16843 95
imp 16844 2521
imp 10445 16845
spec 206 128 593
spec 16846 20 16847
= 259 160
imp 16849 95
all 16850
imp 16851 95
* 9 113
+ 16853 20
= 16854 598
+ 64 128
= 16856 598
imp 16857 8268
imp 16855 16858
imp 16852 16859
= 236 258
imp 16861 95
all 16862
imp 16863 95
* 160 8
+ 16865 113
= 16866 615
+ 15816 237
= 16868 615
imp 16869 196
imp 16867 16870
imp 16864 16871
all 16872
= 582 235
imp 16874 95
all 16875
imp 16876 95
+ 15833 128
= 16878 633
+ 424 20
= 16880 633
imp 16881 196
imp 16879 16882
imp 16877 16883
all 16884
all 16885
= 244 2891
= 247 2891
imp 16888 196
imp 16887 16889
imp 242 16890
all 16891
all 16892
all 16893
= 244 2916
= 247 2916
imp 16896 196
imp 16895 16897
imp 242 16898
all 16899
all 16900
all 16901
all 16902
spec 256 362 593
spec 16903 0 16904
spec 16894 8 16905
spec 16886 113 16906
spec 16873 20 16907
spec 16860 128 16908
mp 165 16909 593
mp 16829 16910 593
mp 16823 16911 593
mp 16840 16848 16912
= 582 160
imp 16914 95
all 16915
imp 16916 95
* 9 237
+ 16918 128
= 16919 598
+ 64 20
= 16921 598
imp 16922 16844
imp 16920 16923
imp 16917 16924
= 604 258
imp 16926 95
all 16927
imp 16928 95
+ 16865 237
= 16930 615
+ 15816 113
= 16932 615
imp 16933 196
imp 16931 16934
imp 16929 16935
all 16936
= 621 235
imp 16938 95
all 16939
imp 16940 95
+ 15833 362
= 16942 633
imp 16943 16882
imp 16941 16944
all 16945
all 16946
spec 16894 113 16905
spec 16947 8 16948
spec 16937 128 16949
spec 16925 20 16950
mp 16820 16951 593
mp 16823 16952 593
mp 16829 16953 593
mp 16836 16913 16954
mp 16813 593 16955
+ 16821 8
= 16822 16957
= 16348 45
imp 16959 16813
= 16434 16
imp 16961 1255
all 16962
spec 49 113 593
spec 16963 8 16964
spec 16960 16821 16965
= 16919 0
= 598 0
= 16854 16921
refl 128
law 16970
subst 15243 128 20 16955 16971
refl 16828
law 16973
subst 16969 20 128 16972 16974
= 0 16854
subst 16976 16828 362 593 16974
subst 16968 16828 16957 16975 16977
subst 16967 362 16957 16978 593
mp 16958 16966 16979
mp 280 16956 16980
intro 16981
intro 16982
mp 16829 593 593
intro 16984
intro 16985
mp 16831 593 16986
intro 16987
dne 16988
mp 16829 16983 16989
intro 16990
mp 165 593 593
intro 16992
intro 16993
mp 16831 593 16994
intro 16995
dne 16996
mp 165 16991 16997
intro 16998
+ 15300 20
= 17000 598
imp 17001 95
imp 7381 17002
imp 17003 95
subst 17004 237 185 593 593
mp 16832 16999 17005
intro 17006
mp 16823 593 593
intro 17008
intro 17009
mp 16825 593 17010
intro 17011
dne 17012
mp 16823 17007 17013
intro 17014
mp 16820 593 593
intro 17016
intro 17017
mp 16825 593 17018
intro 17019
dne 17020
mp 16820 17015 17021
intro 17022
+ 16230 128
= 17024 598
imp 17025 95
imp 11191 17026
imp 17027 95
subst 17028 237 185 593 593
mp 16826 17023 17029
mp 16816 593 17030
intro 17031
gen 17032
mp 16793 16812 17033
intro 17034
dne 17035
intro 17036
intro 17037
gen 17038
gen 17039
gen 17040
gen 17041
gen 17042
gen 17043
mp 292 16790 17044
intro 17045
* 238 20
+ 17047 128
s 17048
+ 17049 0
= 17050 17048
imp 17051 95
all 17052
imp 17053 95
spec 173 244 593
* 238 8
+ 17056 113
+ 17057 0
= 17058 17048
imp 17059 95
all 17060
imp 17061 95
= 17050 17057
imp 17063 95
all 17064
imp 17065 95
* 603 113
+ 17067 237
s 17068
+ 17069 0
* 603 20
+ 17071 128
= 17070 17072
imp 17073 95
all 17074
imp 17075 95
+ 17072 0
= 17077 8
imp 17078 95
all 17079
imp 17080 95
= 17070 8
imp 17082 95
all 17083
imp 17084 95
imp 17081 17085
imp 17076 17086
* 620 128
+ 17088 362
s 17089
+ 17090 0
= 17091 20
imp 17092 95
all 17093
imp 17094 95
= 17091 8
imp 17096 95
all 17097
imp 17098 95
imp 109 17099
imp 17095 17100
all 17101
s 244
spec 126 17103 593
spec 17102 247 17104
spec 17087 244 17105
+ 17047 238
+ 17107 0
= 17108 17057
imp 17109 95
all 17110
imp 17111 95
= 17050 17107
imp 17113 95
all 17114
imp 17115 95
+ 17067 603
= 17070 17117
imp 17118 95
all 17119
imp 17120 95
+ 17117 0
= 17122 8
imp 17123 95
all 17124
imp 17125 95
imp 17126 17085
imp 17121 17127
spec 17102 16080 17104
spec 17128 247 17129
+ 17047 235
+ 17131 0
= 17132 17107
imp 17133 95
all 17134
imp 17135 95
= 17050 17131
imp 17137 95
all 17138
imp 17139 95
+ 17067 238
= 17070 17141
imp 17142 95
all 17143
imp 17144 95
+ 17141 0
= 17146 8
imp 17147 95
all 17148
imp 17149 95
imp 17150 17085
imp 17145 17151
+ 243 258
spec 17102 17153 17104
spec 17152 16080 17154
= 17103 17153
= 17049 0
imp 17157 17085
spec 111 17103 593
spec 17158 17153 17159
= 0 17131
addS 243 113
law 17162
refl 17153
law 17164
subst 17161 17153 17103 17163 17165
mp 17156 17160 17166
mp 17140 17155 17167
+ 17047 0
= 17169 17047
imp 17170 95
all 17171
imp 17172 95
+ 17067 0
= 17174 17067
imp 17175 95
all 17176
imp 17177 95
+ 17067 8
= 17146 17179
imp 17180 95
all 17181
imp 17182 95
imp 11191 17183
imp 17178 17184
+ 17088 0
= 17186 17088
imp 17187 95
all 17188
imp 17189 95
+ 17088 20
+ 17191 0
+ 17088 8
= 17192 17193
imp 17194 95
all 17195
imp 17196 95
imp 109 17197
imp 17190 17198
all 17199
* 2872 237
+ 17201 0
= 17202 113
imp 17203 95
all 17204
imp 17205 95
+ 17201 20
+ 17207 0
= 17208 136
imp 17209 95
all 17210
imp 17211 95
imp 109 17212
imp 17206 17213
all 17214
all 17215
spec 145 243 593
spec 17216 243 17217
spec 17200 258 17218
spec 17185 235 17219
spec 98 243 593
mp 17173 17220 17221
mp 242 17222 593
mp 17136 17168 17223
mp 17116 17130 17224
+ 17056 0
= 17226 17057
imp 17227 95
all 17228
imp 17229 95
= 17108 17056
imp 17231 95
all 17232
imp 17233 95
= 17122 17071
imp 17235 95
all 17236
imp 17237 95
+ 17071 0
= 17239 8
imp 17240 95
all 17241
imp 17242 95
imp 17243 17126
imp 17238 17244
+ 17088 620
+ 17246 0
= 17247 20
imp 17248 95
all 17249
imp 17250 95
= 17247 8
imp 17252 95
all 17253
imp 17254 95
imp 109 17255
imp 17251 17256
all 17257
spec 126 16080 593
spec 17258 246 17259
spec 17245 247 17260
* 238 160
+ 17262 0
= 17263 17056
imp 17264 95
all 17265
imp 17266 95
= 17108 17262
imp 17268 95
all 17269
imp 17270 95
* 603 258
= 17122 17272
imp 17273 95
all 17274
imp 17275 95
+ 17272 0
= 17277 8
imp 17278 95
all 17279
imp 17280 95
imp 17281 17126
imp 17276 17282
spec 17258 16076 17259
spec 17283 246 17284
= 16080 16076
= 17107 0
imp 17287 17126
spec 111 16080 593
spec 17288 16076 17289
= 0 17262
mulS 235 8
law 17292
refl 16076
law 17294
subst 17291 16076 16080 17293 17295
mp 17286 17290 17296
mp 17271 17285 17297
= 582 238
imp 17299 95
all 17300
imp 17301 95
= 604 603
imp 17303 95
all 17304
imp 17305 95
* 603 8
= 17277 17307
imp 17308 95
all 17309
imp 17310 95
imp 7381 17311
imp 17306 17312
= 621 620
imp 17314 95
all 17315
imp 17316 95
* 620 20
+ 17318 0
* 620 8
= 17319 17320
imp 17321 95
all 17322
imp 17323 95
imp 109 17324
imp 17317 17325
all 17326
= 2873 113
imp 17328 95
all 17329
imp 17330 95
* 2872 20
+ 17332 0
= 17333 149
imp 17334 95
all 17335
imp 17336 95
imp 109 17337
imp 17331 17338
all 17339
all 17340
spec 158 235 593
spec 17341 235 17342
spec 17327 9 17343
spec 17313 0 17344
spec 98 235 593
mp 17302 17345 17346
mp 178 17347 593
mp 17267 17298 17348
mp 17234 17261 17349
= 247 247
spec 17228 20 593
refl 247
law 17353
mp 17351 17352 17354
intro 17355
mp 17230 17350 17356
mp 17112 17225 17357
mp 17066 17106 17358
= 247 244
= 17057 0
imp 17361 17081
spec 111 247 593
spec 17362 244 17363
= 0 17048
refl 244
law 17366
subst 17365 244 237 593 17367
subst 17361 237 244 17368 593
mp 17360 17364 17369
mp 17062 17359 17370
mp 17054 17055 17371
intro 17372
mp 178 17373 16640
intro 17374
dne 17375
intro 17376
intro 17377
intro 17378
gen 17379
gen 17380
gen 17381
gen 17382
gen 17383
gen 17384
mp 257 17046 17385
intro 17386
imp 10488 95
spec 202 0 593
spec 201 8 17389
imp 656 410
spec 198 8 593
spec 17391 0 17392
mp 192 17393 593
mp 196 17390 17394
subst 10488 0 8 593 10490
mp 105 5947 17396
mp 109 593 17397
intro 17398
mp 17388 17395 17399
intro 17400
gen 17401
gen 17402
mp 234 17387 17403
intro 17404
spec 190 0 593
mp 184 17406 15738
intro 17407
gen 17408
mp 227 17405 17409
intro 17410
mp 211 16152 593
intro 17412
intro 17413
gen 17414
gen 17415
gen 17416
mp 220 17411 17417
intro 17418
= 161 20
imp 17420 95
all 17421
imp 17422 95
spec 173 8 593
imp 109 7381
imp 641 17425
= 236 20
imp 17427 95
all 17428
imp 17429 95
imp 109 8251
imp 17430 17431
all 17432
spec 126 9 593
spec 17433 0 17434
spec 17426 8 17435
imp 282 7381
imp 122 17437
spec 202 8 593
spec 17438 0 17439
mp 109 17440 593
mp 179 17441 593
mp 178 17436 17442
mp 196 17443 593
mp 17423 17424 17444
intro 17445
dne 17446
intro 17447
intro 17448
gen 17449
gen 17450
mp 207 17419 17451
intro 17452
mp 184 17406 593
spec 7894 0 593
+ 235 8
= 17456 0
= 0 134
refl 136
law 17459
subst 17458 136 20 593 17460
subst 317 20 136 17461 15781
= 17456 129
+ 57 16624
+ 113 185
+ 128 9
= 0 17466
= 17466 0
+ 113 221
+ 128 6393
= 17470 0
+ 57 114
+ 57 7303
= 17473 221
= 129 16348
spec 18 113 593
spec 17475 0 17476
refl 17472
law 17478
subst 17474 114 16624 17477 17479
+ 128 221
+ 57 129
= 17481 17482
+ 237 11
+ 8 545
= 17484 17485
all 17486
spec 37 113 593
spec 17487 57 17488
spec 17483 0 17489
subst 17471 17472 17464 17480 17490
= 17466 129
refl 17465
law 17493
subst 17492 185 221 16616 17494
subst 17468 17469 17464 17491 17495
subst 17467 17465 17464 17496 17494
+ 986 0
+ 3956 8
= 17499 0
+ 3956 0
= 17501 17482
+ 6393 0
= 17503 7784
all 17504
spec 26 57 593
spec 17505 113 17506
spec 17502 0 17507
subst 17500 17472 17464 17480 17508
= 17456 16
+ 113 57
spec 17475 57 17476
+ 128 57
= 0 17513
= 17513 0
= 7972 185
refl 7954
law 17517
subst 17516 1287 113 1289 17518
addS 113 1
law 17520
subst 17515 7954 258 17519 17521
refl 17511
law 17523
subst 17514 17511 258 17522 17524
subst 11343 17511 986 17512 17525
refl 259
law 17527
subst 17510 258 986 17526 17528
subst 17457 17498 17464 17509 17529
subst 17457 17464 17465 17497 17530
subst 17463 185 8 15811 17531
subst 17457 136 20 17462 17532
mp 638 17455 17533
intro 17534
mp 7896 593 17535
intro 17536
gen 17537
mp 188 17454 17538
intro 17539
dne 17540
mp 641 593 17541
intro 17542
= 113 114
= 0 1287
refl 1847
law 17546
subst 17545 1847 20 1849 17547
subst 17544 1 0 15736 17548
subst 1014 28 8 593 17549
mp 40 593 17550
intro 17551
dne 17552
mp 641 593 17553
intro 17554
mp 184 17543 17555
intro 17556
dne 17557
mp 641 593 17558
intro 17559
gen 17560
mp 108 593 17561
intro 17562
dne 17563
intro 17564
intro 17565
gen 17566
gen 17567
mp 203 17453 17568
intro 17569
= 11 160
imp 17571 95
all 17572
imp 17573 95
imp 341 17574
all 17575
imp 198 17576
all 17577
imp 103 95
= 11 1
imp 17580 95
all 17581
imp 17582 95
imp 17579 17583
all 17584
ind 198
mp 103 593 15668
intro 17587
dne 17588
intro 17589
gen 17590
mp 17585 17586 17591
= 28 258
imp 17593 95
all 17594
imp 17595 95
= 11 235
imp 17597 95
all 17598
imp 17599 95
spec 167 0 593
spec 166 20 17601
spec 16153 0 593
imp 13388 16820
spec 167 20 593
spec 17604 0 17605
mp 122 17606 593
subst 8251 185 8 15811 17607
mp 641 593 17608
intro 17609
mp 656 17603 17610
mp 410 17602 17611
subst 17600 185 8 15811 17612
mp 17596 593 17613
intro 17614
gen 17615
mp 188 17454 17616
intro 17617
dne 17618
mp 17574 593 17619
intro 17620
= 11 258
imp 17622 95
all 17623
imp 17624 95
spec 103 9 593
subst 17625 1 0 15736 17626
mp 17574 593 17627
intro 17628
mp 184 17621 17629
intro 17630
dne 17631
intro 17632
gen 17633
intro 17634
gen 17635
mp 17578 17592 17636
mp 199 17570 17637
intro 17638
= 185 1
imp 17640 95
= 9 185
imp 17642 95
all 17643
imp 17644 95
imp 17641 17645
imp 190 17646
all 17647
imp 2670 95
= 1 185
imp 17650 95
all 17651
imp 17652 95
imp 17649 17653
ind 190
mp 2670 593 2676
intro 17656
dne 17657
intro 17658
mp 17654 17655 17659
= 185 185
spec 17643 0 593
refl 185
law 17663
mp 17661 17662 17664
intro 17665
intro 17666
intro 17667
gen 17668
mp 17648 17660 17669
mp 191 17639 17670
intro 17671
mp 178 17436 593
spec 111 0 593
spec 110 8 17674
subst 502 8 0 593 15810
mp 10488 17675 17676
mp 196 17673 17677
mp 17423 17424 17678
intro 17679
intro 17680
gen 17681
gen 17682
mp 182 17672 17683
intro 17684
nz 0
law 17686
+ 8 185
= 17688 1902
+ 0 9
= 17690 2
= 9 1
imp 17691 17692
+ 0 160
= 17694 16
imp 17695 7526
all 17696
spec 49 185 593
spec 17697 1 17698
spec 17693 8 17699
+ 20 9
= 17701 0
= 0 1847
refl 1902
law 17704
subst 17703 1902 8 1904 17705
subst 6296 8 1902 17706 593
+ 57 16
= 0 6050
+ 1538 8
= 17710 0
= 7785 221
spec 15309 0 15310
refl 7784
law 17714
subst 17712 11 16 17713 17715
+ 1538 0
+ 57 28
= 17717 17718
spec 17505 8 17506
spec 17719 0 17720
subst 17711 7784 17708 17716 17721
= 6050 16
spec 15309 57 15310
+ 20 57
= 0 17725
= 17725 0
= 7937 185
refl 7986
law 17729
subst 17728 1902 8 1904 17730
addS 8 1
law 17732
subst 17727 7986 9 17731 17733
refl 16602
law 17735
subst 17726 16602 9 17734 17736
subst 6392 16602 6393 17724 17737
refl 10
law 17739
subst 17723 9 6393 17738 17740
subst 6296 17503 17708 17722 17741
subst 17709 10 17708 17742 17740
+ 8 221
+ 20 6393
= 17745 0
+ 20 221
= 17747 17718
+ 113 11
+ 8 114
= 17749 17750
all 17751
spec 37 8 593
spec 17752 57 17753
spec 17748 0 17754
subst 17746 7784 17708 17716 17755
= 17701 28
refl 17688
law 17758
subst 17757 185 221 16616 17759
subst 17702 17744 17708 17756 17760
subst 17702 17708 10 17743 17761
subst 17702 10 1902 17707 17762
mp 17689 17700 17763
mp 17640 17687 17764
mp 95 593 17765
intro 17766
gen 17767
mp 171 593 17768
intro 17769
dne 17770
intro 17771
gen 17772
mp 174 17685 17773
intro 17774
spec 16850 0 593
+ 258 8
= 17777 185
= 0 136
refl 28
law 17780
subst 17779 28 8 593 17781
subst 502 8 28 17782 15810
= 17777 0
s 28
s 136
= 0 17786
= 17786 0
+ 45 57
+ 630 57
= 17790 0
+ 0 1538
= 17744 7784
spec 37 0 593
spec 36 57 17794
spec 17793 20 17795
+ 0 17725
+ 8 17511
= 17798 11
= 114 16624
spec 18 20 593
spec 17800 57 17801
refl 17797
law 17803
subst 17799 17725 1538 17802 17804
= 11165 17750
spec 26 0 593
spec 25 20 17807
spec 17806 57 17808
subst 17791 17797 17792 17805 17809
subst 17791 17792 1331 17796 17810
= 0 17790
+ 45 1
s 17813
+ 630 1
s 17815
= 17816 185
add0 45
law 17818
refl 17814
law 17820
subst 17817 17813 45 17819 17821
addS 45 1
law 17823
subst 17791 17814 719 17822 17824
refl 17789
law 17826
subst 17812 17789 719 17825 17827
= 17786 185
spec 17800 0 17801
refl 17785
law 17831
subst 17829 28 45 17830 17832
subst 17788 719 17789 17828 17833
subst 17788 17789 1331 17811 17834
subst 17787 17785 1331 17835 17832
+ 986 8
= 17837 0
+ 57 136
= 17839 221
refl 17718
law 17841
subst 17840 28 45 17830 17842
= 17498 17472
spec 17505 20 17506
spec 17844 0 17845
subst 17838 17718 1331 17843 17846
= 17777 16
= 0 17511
= 17511 0
= 7954 185
refl 7937
law 17852
subst 17851 1847 20 1849 17853
addS 20 1
law 17855
subst 17850 7937 160 17854 17856
refl 17725
law 17858
subst 17849 17725 160 17857 17859
subst 7527 17725 1538 17802 17860
refl 161
law 17862
subst 17848 160 1538 17861 17863
subst 17784 17717 1331 17847 17864
subst 17784 1331 17785 17836 17865
subst 17778 28 8 17783 17866
mp 162 17776 17867
intro 17868
mp 16852 593 17869
intro 17870
gen 17871
mp 108 593 17872
intro 17873
dne 17874
intro 17875
gen 17876
gen 17877
mp 168 17775 17878
intro 17879
+ 393 0
= 17881 147
imp 17882 95
all 17883
imp 17884 95
+ 16191 0
= 17886 393
imp 17887 95
all 17888
imp 17889 95
* 8 113
+ 17891 395
+ 393 17892
= 17893 147
spec 17888 17892 593
* 20 128
+ 17896 70
+ 16191 17897
= 17898 15300
= 0 1262
refl 2956
law 17901
subst 17900 2956 128 593 17902
subst 15243 128 2956 17903 16971
* 1262 8
+ 17896 17905
+ 16191 17906
* 1262 0
= 17907 17908
subst 13317 114 20 593 13319
subst 317 20 114 17910 15781
= 17907 0
+ 17891 16208
+ 16230 17913
+ 70 17914
* 2956 114
* 1262 7303
= 0 17917
= 17917 0
+ 8 237
* 17920 16624
+ 20 362
+ 8 128
* 17922 17923
= 17924 0
+ 70 17891
+ 16230 16208
+ 17926 17927
+ 16370 17896
* 128 362
+ 16232 17930
+ 17929 17931
= 17932 0
+ 17891 17927
+ 70 17934
+ 17896 17931
+ 16370 17936
+ 16370 0
= 17937 17938
+ 17896 16453
+ 17896 0
+ 16232 17941
= 17940 17942
+ 16208 11
+ 16208 0
+ 8 17945
= 17944 17946
all 17947
spec 37 17891 593
spec 17948 16230 17949
spec 17943 16208 17950
refl 17935
law 17952
subst 17939 17934 17914 17951 17953
+ 17929 0
+ 16370 17941
= 17955 17956
+ 16371 8
+ 17958 0
+ 16371 11
= 17959 17960
all 17961
spec 26 70 593
spec 17962 17891 17963
spec 17957 17927 17964
subst 17933 17935 17915 17954 17965
* 8 16624
* 237 16624
+ 17967 17968
* 20 17923
* 362 17923
+ 17970 17971
= 17972 0
+ 17926 17968
+ 17929 17971
= 17975 17955
= 17971 0
+ 369 393
+ 15500 16191
= 17979 0
+ 16230 393
+ 16232 16191
= 17982 16453
refl 17981
law 17984
subst 17983 393 16208 16220 17985
= 17979 16224
refl 17978
law 17988
subst 17987 369 16230 16269 17989
subst 17980 17981 17927 17986 17990
* 362 11
+ 15500 367
= 17992 17993
spec 16342 0 16343
spec 17994 113 17995
subst 17977 17978 17927 17991 17996
refl 17974
law 17998
subst 17976 17968 17927 17997 17999
+ 0 17971
= 17972 18001
= 17970 0
+ 65 17891
+ 75 17896
+ 0 17896
= 18005 18006
= 76 15295
spec 72 8 593
spec 18008 0 18009
refl 18004
law 18011
subst 18007 65 70 18010 18012
* 113 11
+ 149 304
= 18014 18015
all 18016
spec 80 8 593
spec 18017 0 18018
spec 78 113 18019
subst 18003 18004 17926 18013 18020
refl 17969
law 18022
subst 18002 17967 17926 18021 18023
subst 17973 17974 17928 18000 18024
* 17922 0
+ 76 367
= 18026 18027
* 136 0
+ 304 65
= 18029 18030
all 18031
spec 86 8 593
spec 18032 237 18033
spec 18028 16624 18034
subst 17925 17969 17928 18025 18035
subst 17925 17928 17915 17966 18036
* 17920 114
* 17922 7303
= 18039 18026
refl 18038
law 18041
subst 18040 114 16624 17477 18042
* 0 7303
= 17917 18044
+ 0 362
= 534 18046
spec 18 237 593
spec 18047 8 18048
refl 17916
law 18050
subst 18045 2956 17920 18049 18051
subst 17919 18038 17921 18043 18052
subst 17919 17921 17915 18037 18053
subst 17918 17916 17915 18054 18051
+ 16230 17891
+ 70 18056
+ 16208 18057
+ 16232 17896
+ 16370 18059
+ 17930 18060
= 18061 0
+ 16208 18056
+ 70 18063
+ 17930 18059
+ 16370 18065
= 18066 17938
= 18065 0
+ 16208 17891
+ 16230 18069
+ 17930 17896
+ 16232 18071
= 18072 16453
+ 17930 0
+ 0 17930
= 18074 18075
spec 18 16208 593
spec 18076 17891 18077
refl 18070
law 18079
subst 18073 18069 17913 18078 18080
+ 17930 16453
+ 16232 18074
= 18082 18083
* 237 598
+ 18085 11
+ 18085 0
+ 8 18087
= 18086 18088
all 18089
spec 37 16208 593
spec 18090 16230 18091
spec 18084 17891 18092
subst 18068 18070 17914 18081 18093
refl 18064
law 18095
subst 18067 18063 17914 18094 18096
+ 17930 17938
+ 16370 18074
= 18098 18099
spec 18090 70 18091
spec 18100 18056 18101
subst 18062 18064 17915 18097 18102
* 2956 0
+ 17891 18104
+ 16208 18105
+ 17930 17906
= 18107 18074
= 17906 0
+ 70 16230
+ 17891 18110
+ 16370 16232
+ 17896 18112
= 18113 0
+ 17891 16230
+ 70 18115
+ 17896 16232
+ 16370 18117
= 18118 17938
= 17941 18006
spec 18 17891 593
spec 18120 16230 18121
refl 18116
law 18123
subst 18119 18115 18056 18122 18124
+ 17896 17938
= 18126 17956
spec 17948 70 17949
spec 18127 16230 18128
subst 18114 18116 18057 18125 18129
= 17906 17941
= 17905 0
* 17920 0
* 17922 8
= 18134 0
+ 65 369
+ 75 15500
= 18137 0
+ 70 369
+ 16370 15500
= 18140 17938
refl 18139
law 18142
subst 18141 369 16230 16269 18143
+ 0 15500
= 18137 18145
refl 18136
law 18147
subst 18146 65 70 18010 18148
subst 18138 18139 18110 18144 18149
spec 18028 0 18034
subst 18135 18136 18110 18150 18151
= 17905 70
refl 18104
law 18154
subst 18153 2956 17920 18049 18155
subst 18132 18133 18110 18152 18156
refl 18105
law 18158
subst 18131 18104 18110 18157 18159
subst 18109 18111 18057 18130 18160
refl 18106
law 18162
subst 18108 18105 18057 18161 18163
+ 0 17906
= 17907 18165
+ 393 18105
refl 18167
law 18168
subst 18166 393 16208 16220 18169
subst 17912 18106 18058 18164 18170
subst 17912 18058 17915 18103 18171
subst 17912 17915 17916 18055 18172
subst 17909 114 20 17911 18173
subst 17899 2956 128 17904 18174
mp 17894 17895 18175
intro 18176
mp 17890 593 18177
intro 18178
gen 18179
mp 117 593 18180
intro 18181
dne 18182
mp 17885 593 18183
intro 18184
gen 18185
mp 132 593 18186
intro 18187
dne 18188
intro 18189
intro 18190
gen 18191
gen 18192
gen 18193
gen 18194
mp 159 17880 18195
intro 18196
+ 237 113
+ 18198 0
= 18199 134
imp 18200 95
all 18201
imp 18202 95
+ 362 128
+ 18204 0
= 18205 18198
imp 18206 95
all 18207
imp 18208 95
+ 18198 11
= 18210 134
spec 18207 11 593
+ 18204 21
= 18213 16624
= 18213 2764
= 18213 0
+ 8 540
+ 0 18217
+ 2956 114
+ 1262 7303
= 0 18220
= 18220 0
+ 17920 16624
+ 17922 17923
= 18224 0
+ 8 11752
spec 17752 0 17753
spec 35 540 18227
+ 237 16624
+ 8 18229
+ 362 17923
+ 20 18231
= 18232 28
= 18231 0
+ 0 18198
+ 8 18204
= 18236 11
spec 18047 113 18048
refl 18235
law 18239
subst 18237 18198 540 18238 18240
+ 598 11
+ 8 2773
= 18242 18243
all 18244
spec 37 237 593
spec 18245 0 18246
spec 16529 113 18247
subst 18234 18235 11752 18241 18248
refl 18230
law 18250
subst 18233 18229 11752 18249 18251
+ 17922 0
+ 20 534
= 18253 18254
+ 136 0
= 18256 17749
all 18257
spec 26 8 593
spec 18258 237 18259
spec 18255 16624 18260
subst 18225 18230 18226 18252 18261
subst 18225 18226 18218 18228 18262
+ 17920 114
+ 17922 7303
= 18265 18253
refl 18264
law 18267
subst 18266 114 16624 17477 18268
+ 0 7303
= 18220 18270
refl 18219
law 18272
subst 18271 2956 17920 18049 18273
subst 18222 18264 18223 18269 18274
subst 18222 18223 18218 18263 18275
subst 18221 18219 18218 18276 18273
+ 540 16
+ 2718 6000
= 18279 0
+ 0 17920
+ 113 18281
+ 8 17922
+ 128 18283
= 18284 0
+ 113 17920
+ 0 18286
+ 128 17922
+ 8 18288
= 18289 11
+ 128 28
+ 20 129
= 18291 18292
spec 17487 8 17488
spec 18293 237 18294
refl 18287
law 18296
subst 18290 18286 18217 18295 18297
+ 128 11
+ 8 129
= 18299 18300
spec 17487 0 17488
spec 18301 17920 18302
subst 18285 18287 18218 18298 18303
+ 237 16
+ 113 18305
+ 362 6000
+ 128 18307
= 18308 129
= 18307 0
+ 0 2956
+ 8 1262
= 18312 11
refl 18311
law 18314
subst 18313 2956 17920 18049 18315
spec 16529 8 18247
subst 18310 18311 18281 18316 18317
refl 18306
law 18319
subst 18309 18305 18281 18318 18320
+ 128 534
= 11778 18322
+ 2956 0
= 18324 17484
all 18325
spec 26 113 593
spec 18326 237 18327
spec 18323 16 18328
subst 18280 18306 18282 18321 18329
subst 18280 18282 18218 18304 18330
+ 540 11
+ 2718 21
= 18333 11778
refl 18332
law 18335
subst 18334 11 16 17713 18336
+ 0 21
= 18213 18338
refl 18210
law 18340
subst 18339 18198 540 18238 18341
subst 18216 18332 18278 18337 18342
subst 18216 18278 18218 18331 18343
subst 18216 18218 18219 18277 18344
subst 18215 114 20 17911 18345
subst 18214 2956 128 17904 18346
mp 18211 18212 18347
intro 18348
mp 18209 593 18349
intro 18350
gen 18351
mp 117 593 18352
intro 18353
dne 18354
mp 18203 593 18355
intro 18356
gen 18357
mp 132 593 18358
intro 18359
dne 18360
intro 18361
intro 18362
gen 18363
gen 18364
gen 18365
gen 18366
mp 146 18197 18367
intro 18368
= 129 20
imp 18370 95
all 18371
imp 18372 95
= 18299 20
spec 16838 11 593
+ 237 21
= 18376 0
= 18376 16
= 0 3865
refl 7303
law 18380
subst 18379 7303 113 593 18381
refl 113
law 18383
subst 15208 113 7303 18382 18384
+ 0 17923
= 0 13269
= 13269 0
+ 17923 0
+ 20 237
+ 18390 8
= 18391 0
+ 8 16348
spec 35 128 18227
+ 20 2956
= 18395 28
spec 16435 0 16436
refl 18300
law 18398
subst 18396 129 16348 18397 18399
+ 18390 0
+ 20 545
= 18401 18402
spec 18258 128 18259
spec 18403 0 18404
subst 18392 18300 18393 18400 18405
subst 18392 18393 18386 18394 18406
= 13269 16
spec 16435 8 16436
refl 12566
law 18410
subst 18408 7303 17923 18409 18411
subst 18388 18389 18386 18407 18412
subst 18387 12566 18386 18413 18411
+ 128 16
+ 237 6000
= 18416 0
+ 8 3865
= 18418 11
refl 18270
law 18420
subst 18419 7303 17923 18409 18421
spec 16530 0 16531
spec 17486 8 18423
subst 18417 18270 18386 18422 18424
= 18376 545
refl 18299
law 18427
subst 18426 11 16 17713 18428
subst 18377 18415 18386 18425 18429
subst 18377 18386 12566 18414 18430
subst 18378 7303 113 18385 18431
subst 18377 114 20 17911 18432
mp 18374 18375 18433
intro 18434
mp 16840 593 18435
intro 18436
gen 18437
mp 117 593 18438
intro 18439
dne 18440
mp 18373 593 18441
intro 18442
gen 18443
mp 117 593 18444
intro 18445
dne 18446
intro 18447
intro 18448
gen 18449
gen 18450
gen 18451
mp 127 18369 18452
intro 18453
= 1902 0
spec 107 1 593
subst 8104 8 0 593 1904
mp 18455 18456 18457
intro 18458
intro 18459
gen 18460
gen 18461
mp 112 18454 18462
intro 18463
spec 101 0 593
mp 6 18465 15403
intro 18466
gen 18467
mp 104 18464 18468
intro 18469
spec 96 1 593
mp 3 18471 1780
intro 18472
gen 18473
mp 99 18470 18474
intro 18475
* 75 185
* 8 185
* 20 18478
= 18477 18479
imp 90 18480
all 18481
* 65 1
* 8 51
= 18483 18484
ind 90
* 75 1
= 18487 0
* 20 1
= 18489 76
= 0 15716
mul0 0
law 18492
refl 51
law 18494
subst 18491 51 1 18493 18495
refl 15716
law 18497
subst 18490 1 51 18496 18498
= 0 18489
mul0 8
law 18501
subst 18500 15716 1 18502 18498
subst 2020 15716 18484 18499 18503
mul0 65
law 18505
subst 18488 1 18484 18504 18506
mp 18485 18486 18507
* 383 9
= 18509 0
+ 88 75
* 383 8
+ 18512 383
= 18513 0
+ 89 75
* 113 75
+ 18516 383
= 18517 0
+ 65 8
* 20 18519
+ 75 20
* 113 18521
= 18522 304
* 20 9
= 0 18524
mulS 8 0
law 18526
refl 18478
law 18528
subst 18525 18478 18519 18527 18529
refl 18520
law 18531
subst 18523 18519 18478 18530 18532
= 0 18522
* 113 438
+ 18516 304
= 18535 18536
* 128 11
+ 274 395
= 18538 18539
all 18540
spec 80 20 593
spec 18541 65 18542
spec 18537 8 18543
subst 18534 18520 18515 18544 18532
subst 18518 18520 18479 18533 18545
+ 0 383
= 18513 18547
refl 18511
law 18549
subst 18548 88 89 593 18550
subst 18514 18515 18479 18546 18551
mulS 75 0
law 18553
subst 18510 18511 18479 18552 18554
intro 18555
gen 18556
mp 18482 18508 18557
gen 18558
gen 18559
mp 93 18476 18560
intro 18561
* 345 8
= 18563 0
* 0 21
* 8 345
= 18566 0
+ 15295 70
+ 17891 16370
= 18569 0
+ 76 70
+ 149 16370
= 18572 15153
spec 72 0 593
spec 71 8 18574
refl 18571
law 18576
subst 18573 70 65 18575 18577
+ 0 16370
= 18569 18579
spec 71 20 18574
refl 18568
law 18582
subst 18580 15295 76 18581 18583
subst 18570 18571 83 18578 18584
* 8 114
+ 17891 65
= 18586 18587
spec 80 0 593
spec 79 20 18589
spec 18588 8 18590
subst 18567 18568 83 18585 18591
* 345 0
* 0 345
= 18593 18594
spec 72 21 593
spec 18595 0 18596
subst 18564 18565 83 18592 18597
gen 18598
gen 18599
gen 18600
mp 87 18562 18601
intro 18602
* 20 17688
* 20 185
+ 75 18605
= 18604 18606
imp 78 18607
all 18608
* 8 2
+ 65 15716
= 18610 18611
ind 78
* 20 1902
= 18614 0
= 75 0
+ 65 1
+ 75 1
= 18618 438
refl 18617
law 18620
subst 18619 1 15716 18503 18621
= 0 18618
add0 65
law 18624
subst 18623 18617 65 18625 18621
subst 18616 18617 18611 18622 18626
= 18614 76
refl 18610
law 18629
subst 18628 2 0 1780 18630
subst 18615 65 18611 18627 18631
mp 18612 18613 18632
* 113 17701
= 18634 0
* 20 12
* 113 7386
= 18637 0
+ 74 20
* 113 21
+ 18640 113
= 18641 0
+ 77 20
+ 383 149
+ 18644 113
= 18645 0
+ 76 20
+ 75 18647
+ 149 113
+ 383 18649
= 18650 458
* 113 9
= 0 18652
mulS 20 0
law 18654
refl 18605
law 18656
subst 18653 18605 18647 18655 18657
refl 18648
law 18659
subst 18651 18647 18605 18658 18660
+ 18644 0
+ 383 15153
= 18662 18663
+ 15466 0
+ 264 11
= 18665 18666
all 18667
spec 26 75 593
spec 18668 76 18669
spec 18664 20 18670
subst 18646 18648 18606 18661 18671
= 18641 16624
refl 18639
law 18674
subst 18673 74 77 593 18675
subst 18642 18643 18606 18672 18676
mulS 20 11
law 18678
subst 18638 18639 18606 18677 18679
= 18634 304
addS 8 0
law 18682
refl 18604
law 18684
subst 18681 17688 12 18683 18685
subst 18635 18636 18606 18680 18686
intro 18687
gen 18688
mp 18609 18633 18689
gen 18690
gen 18691
mp 81 18603 18692
intro 18693
* 185 8
= 18478 18695
imp 71 18696
all 18697
= 51 54
ind 71
= 15716 0
= 0 740
refl 54
law 18703
subst 18702 54 1 1323 18704
subst 18701 1 54 18705 18493
mp 18699 18700 18706
= 18524 0
= 18521 0
+ 70 8
* 9 20
= 0 18711
spec 68 0 593
spec 67 8 18713
refl 18695
law 18715
subst 18712 18695 18710 18714 18716
= 18521 45
refl 18519
law 18719
subst 18718 65 70 593 18720
subst 18709 18710 18695 18717 18721
subst 18708 18519 18695 18722 18527
intro 18723
gen 18724
mp 18698 18707 18725
gen 18726
mp 73 18694 18727
intro 18728
* 9 185
+ 18478 185
= 18730 18731
imp 67 18732
all 18733
+ 51 1
= 15951 18735
ind 67
= 15955 0
+ 15716 1
= 0 18739
add0 51
law 18741
refl 18735
law 18743
subst 18740 18735 51 18742 18744
subst 2020 51 18735 18745 18496
subst 18738 1 18735 18746 15959
mp 18736 18737 18747
* 160 9
= 18749 0
+ 16865 160
= 18751 0
+ 66 9
+ 75 8
+ 18754 160
= 18755 0
+ 66 8
s 18757
+ 18754 20
s 18759
= 18760 0
+ 18519 0
s 18762
+ 18521 8
s 18764
= 18765 0
+ 18519 185
+ 18521 9
= 18768 17690
refl 18767
law 18770
subst 18769 18519 18478 18530 18771
= 0 18768
addS 18519 0
law 18774
subst 18773 18767 18763 18775 18771
subst 18766 18767 18731 18772 18776
= 18760 185
+ 18754 0
+ 438 8
= 18779 18780
+ 15394 0
+ 458 8
= 18782 18783
all 18784
spec 32 65 593
spec 18785 0 18786
spec 18781 8 18787
refl 18758
law 18789
subst 18778 18757 18762 18788 18790
subst 18761 18763 18731 18777 18791
addS 66 8
law 18793
subst 18756 18758 18731 18792 18794
= 18751 17694
subst 18796 64 66 593 16095
subst 18752 18753 18731 18795 18797
mulS 9 0
law 18799
subst 18750 16093 18731 18798 18800
intro 18801
gen 18802
mp 18734 18748 18803
gen 18804
mp 69 18729 18805
intro 18806
* 57 185
= 18808 185
imp 62 18809
all 18810
ind 62
mul0 57
law 18813
mp 14541 18812 18814
* 57 9
= 18816 0
= 7449 0
s 1211
s 7619
= 18820 0
s 61
s 731
= 18823 185
refl 18822
law 18825
subst 18824 61 0 593 18826
= 18820 185
add0 61
law 18829
refl 18819
law 18831
subst 18828 1211 61 18830 18832
subst 18821 18822 185 18827 18833
addS 61 1
law 18835
subst 18818 18819 185 18834 18836
mulS 57 0
law 18838
subst 18817 970 185 18837 18839
intro 18840
gen 18841
mp 18811 18815 18842
mp 63 18807 18843
intro 18844
* 8 57
= 18846 0
+ 51 0
+ 15716 8
= 18849 0
= 18849 16
refl 18848
law 18852
subst 18851 51 1 18493 18853
subst 18850 5 0 15403 18854
mulS 0 1
law 18856
subst 18847 18848 0 18855 18857
gen 18858
mp 60 18845 18859
intro 18860
* 1 185
= 18862 1
imp 55 18863
all 18864
* 1 1
= 18866 1
ind 55
mul0 1
law 18869
mp 18867 18868 18870
* 1 9
= 18872 0
= 7540 0
add0 54
law 18875
subst 18874 54 1 593 18876
mulS 1 0
law 18878
subst 18873 971 1 18877 18879
intro 18880
gen 18881
mp 18865 18871 18882
mp 56 18861 18883
intro 18884
gen 18493
mp 53 18885 18886
intro 18887
= 114 28
imp 18889 16651
= 129 11
imp 18891 2631
all 18892
spec 43 20 593
spec 18893 8 18894
spec 18890 0 18895
= 136 0
subst 1526 16 11 16159 593
subst 18897 45 11 18898 17830
mp 39 18896 18899
intro 18900
gen 18901
gen 18902
gen 18903
mp 50 18888 18904
intro 18905
+ 20 185
= 18907 17688
imp 18908 40
imp 41 18909
all 18910
= 1902 2
imp 18912 105
ind 41
subst 8104 2 0 1780 593
subst 281 1902 0 18915 17706
intro 18916
mp 18913 18914 18917
= 17785 12
inj 28 11
law 18920
+ 113 9
= 18922 0
subst 18923 17688 12 18683 593
= 0 18922
addS 20 0
law 18926
refl 18907
law 18928
subst 18925 18907 17785 18927 18929
subst 17788 18907 12 18924 18930
mp 18919 18921 18931
mp 39 593 18932
intro 18933
intro 18934
gen 18935
mp 18911 18918 18936
gen 18937
gen 18938
mp 44 18906 18939
intro 18940
+ 113 21
= 18942 0
= 2753 0
+ 20 114
= 11916 18945
spec 18258 20 18259
spec 18946 0 18947
= 2753 16
spec 17800 8 17801
refl 22
law 18951
subst 18949 21 6000 18950 18952
subst 18944 11955 34 18948 18953
= 0 2753
+ 113 28
= 11102 18956
= 12566 18299
all 18958
spec 26 20 593
spec 18959 8 18960
spec 18957 0 18961
subst 18955 22 23 18962 18952
subst 18943 22 34 18954 18963
gen 18964
gen 18965
gen 18966
mp 38 18941 18967
intro 18968
+ 20 16
+ 136 20
= 0 18971
spec 18959 0 18960
spec 18257 8 18973
refl 29
law 18975
subst 18972 29 18970 18974 18976
= 18942 114
refl 23
law 18979
subst 18978 11 16 17713 18980
subst 18943 18970 29 18977 18981
subst 18944 23 29 18982 18962
gen 18983
gen 18984
gen 18985
mp 33 18969 18986
intro 18987
+ 21 185
+ 20 17688
= 18989 18990
imp 24 18991
all 18992
+ 11 1
+ 8 2
= 18994 18995
ind 24
+ 21 1
= 18998 0
= 21 28
= 0 1902
refl 2
law 19002
subst 19001 2 0 1780 19003
subst 19000 0 2 19004 2802
add0 11
law 19006
subst 18999 11 18995 19005 19007
mp 18996 18997 19008
+ 345 9
= 19010 0
s 22
s 2753
= 19013 0
s 23
s 18942
= 19016 0
+ 20 12
+ 113 7386
= 19019 114
= 0 17701
subst 19021 17688 12 18683 17759
refl 19018
law 19023
subst 19020 12 17688 19022 19024
= 0 19019
addS 20 11
law 19027
subst 19026 19018 19015 19028 19024
subst 19017 19018 18990 19025 19029
= 19013 185
refl 19012
law 19032
subst 19031 22 23 593 19033
subst 19014 19015 18990 19030 19034
addS 21 0
law 19036
subst 19011 19012 18990 19035 19037
intro 19038
gen 19039
mp 18993 19009 19040
gen 19041
gen 19042
mp 27 18988 19043
intro 19044
= 17688 7985
imp 17 19046
all 19047
= 2 5
ind 17
= 0 1896
refl 5
law 19052
subst 19051 5 0 15403 19053
subst 18455 0 5 19054 1780
mp 19049 19050 19055
s 16
spec 14 0 593
spec 13 8 19058
subst 7995 7985 19057 19059 8033
= 7386 185
refl 12
law 19062
subst 19061 11 16 593 19063
subst 7783 19057 7985 19060 19064
subst 17702 12 7985 19065 18683
intro 19066
gen 19067
mp 19048 19056 19068
gen 19069
mp 19 19045 19070
intro 19071
+ 9 185
s 17688
= 19073 19074
imp 13 19075
all 19076
+ 185 1
= 19078 16605
ind 13
+ 9 1
= 19081 0
subst 17642 0 2 19004 17664
add0 185
law 19084
subst 19082 185 16605 19083 19085
mp 19079 19080 19086
+ 160 9
= 19088 0
s 10
s 6050
= 19091 0
s 12
s 7386
= 19094 185
refl 19093
law 19096
subst 19095 12 17688 19022 19097
= 19091 185
refl 19090
law 19100
subst 19099 10 12 593 19101
subst 19092 19093 19074 19098 19102
addS 9 0
law 19104
subst 19089 19090 19074 19103 19105
intro 19106
gen 19107
mp 19077 19087 19108
gen 19109
mp 15 19072 19110
intro 19111
+ 1 185
= 19113 185
imp 6 19114
all 19115
ind 6
mp 1110 19117 1786
+ 1 9
= 19119 0
s 5
s 1896
= 19122 185
refl 19121
law 19124
subst 19123 5 0 593 19125
addS 1 0
law 19127
subst 19120 19121 185 19126 19128
intro 19129
gen 19130
mp 19116 19118 19131
mp 7 19112 19132
intro 19133
gen 1780
mp 4 19134 19135"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → ((n2 + n3) = n0)) → ((((∀ n6 : Nat, (((n0 + n6) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → (((((n0 = 0) → (n4 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((n0 * n6) + n4) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (n3 + n1)) → False)) → False) → ((n0 + n5) = (n3 + n1))) → ((((∀ n6 : Nat, ((((n3 + n1) + n6) = n0) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = n0) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n4) → False)) → False)) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n2 + n6) = n0)) → ((n2 + n3) = n0)) ∧ ((∃ n6 : Nat, ((n0 + n6) = n2)) → (n3 = 0))) → ((((n0 = 0) → (n4 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = n0)) ∧ (∃ n6 : Nat, (((n0 * n6) + n4) = (n3 + n1)))))) → ((((∃ n6 : Nat, ((n0 + n6) = (n3 + n1))) → ((n0 + n5) = (n3 + n1))) ∧ ((∃ n6 : Nat, (((n3 + n1) + n6) = n0)) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = n0)) → (((∃ n6 : Nat, (((Nat.succ n1) + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n2))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n2)) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n4))))))))))))))) :=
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
