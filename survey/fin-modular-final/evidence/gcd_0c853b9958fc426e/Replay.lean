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
  peanis_table% "v n5
z
s 1
+ 0 2
= 3 1
v n2
= 5 1
imp 4 6
v n0
+ 2 8
v n6
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n3
s 17
+ 18 8
= 19 11
imp 20 13
all 21
imp 22 13
* 11 8
+ 24 17
= 25 1
imp 26 13
all 27
imp 28 13
imp 29 13
imp 23 30
imp 31 13
imp 16 32
imp 33 13
imp 7 34
imp 35 13
= 9 0
imp 37 13
all 38
imp 39 13
v n1
+ 2 41
v n4
= 42 43
imp 40 44
+ 0 8
= 46 2
imp 47 13
all 48
imp 49 13
= 41 1
imp 50 51
imp 52 13
imp 45 53
imp 54 13
+ 11 8
= 56 1
imp 57 13
all 58
imp 59 13
+ 3 8
= 61 1
imp 60 62
+ 1 8
= 64 11
imp 65 13
all 66
imp 67 13
= 8 1
imp 68 69
imp 70 13
imp 63 71
imp 72 13
s 0
+ 74 8
= 75 11
imp 76 13
all 77
imp 78 13
s 43
+ 80 8
= 81 11
imp 82 13
all 83
imp 84 13
= 43 5
imp 86 13
s 5
+ 88 8
= 89 43
imp 90 13
all 91
imp 92 13
= 46 43
imp 94 13
all 95
imp 96 13
imp 93 97
imp 97 93
imp 99 13
imp 98 100
imp 101 13
imp 87 102
imp 85 103
imp 79 104
imp 73 105
imp 55 106
imp 36 107
all 108
all 109
all 110
all 111
all 112
all 113"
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
= 11 8
bot
imp 82 83
all 84
imp 85 83
all 86
= 5 8
imp 88 83
all 89
imp 90 83
all 91
= 8 0
= 28 8
imp 94 83
all 95
imp 96 83
imp 93 97
all 98
all 99
v n3
+ 101 0
= 102 20
imp 103 83
all 104
imp 105 83
= 102 8
imp 107 83
all 108
imp 109 83
imp 97 110
imp 106 111
all 112
all 113
all 114
v n4
+ 116 0
= 117 101
imp 118 83
all 119
imp 120 83
+ 116 20
+ 122 0
+ 101 8
= 123 124
imp 125 83
all 126
imp 127 83
imp 97 128
imp 121 129
all 130
all 131
all 132
all 133
* 116 20
+ 135 0
* 101 8
= 136 137
imp 138 83
all 139
imp 140 83
imp 97 141
imp 121 142
all 143
all 144
all 145
all 146
s 20
+ 148 0
= 149 9
imp 150 83
all 151
imp 152 83
imp 97 153
all 154
all 155
= 10 8
imp 157 83
all 158
imp 159 83
imp 160 83
all 161
= 149 8
imp 163 83
all 164
imp 165 83
imp 93 83
imp 166 167
all 168
all 169
= 0 1
imp 171 83
s 0
= 8 173
imp 174 83
all 175
imp 176 83
imp 172 177
all 178
imp 97 83
= 11 20
imp 181 83
all 182
imp 183 83
imp 180 184
all 185
all 186
imp 167 166
imp 97 188
all 189
all 190
imp 184 93
imp 97 192
all 193
all 194
= 28 101
imp 196 83
all 197
imp 198 83
imp 199 181
imp 106 171
imp 201 83
imp 200 202
imp 203 83
imp 204 200
all 205
all 206
all 207
+ 54 0
= 209 8
imp 210 83
all 211
imp 212 83
imp 213 177
all 214
= 10 20
imp 216 83
all 217
imp 218 83
imp 180 219
all 220
all 221
s 116
+ 223 0
v n5
s 225
= 224 226
imp 227 83
all 228
imp 229 83
* 223 8
+ 231 101
= 232 225
* 223 0
+ 234 20
= 235 225
imp 236 184
imp 233 237
imp 230 238
all 239
all 240
all 241
all 242
all 243
all 244
s 101
+ 246 0
= 247 225
imp 248 83
all 249
imp 250 83
* 116 101
+ 252 20
= 253 225
imp 254 83
imp 251 255
imp 256 83
= 10 225
imp 258 83
all 259
imp 260 83
* 116 8
+ 262 0
= 263 225
imp 264 83
imp 261 265
imp 266 83
= 101 8
= 20 0
imp 269 83
imp 268 270
imp 271 83
imp 267 272
imp 257 273
all 274
all 275
all 276
all 277
all 278
all 279
= 20 1
= 8 101
imp 281 282
= 209 101
imp 284 83
all 285
imp 286 83
= 149 101
imp 288 83
all 289
imp 290 83
* 101 0
+ 292 20
= 293 116
imp 294 83
all 295
imp 296 83
imp 297 83
imp 291 298
imp 299 83
imp 287 300
imp 301 83
imp 283 302
imp 303 83
= 0 101
imp 281 305
= 10 101
imp 307 83
all 308
imp 309 83
+ 292 8
= 311 116
imp 312 83
all 313
imp 314 83
imp 315 83
imp 310 316
imp 317 83
imp 287 318
imp 319 83
imp 306 320
imp 321 83
imp 322 93
imp 304 323
all 324
all 325
all 326
all 327
imp 166 83
imp 329 184
all 330
all 331
+ 101 20
= 333 11
imp 269 334
imp 268 335
all 336
all 337
all 338
all 339
= 173 209
all 341
* 1 20
+ 343 0
= 8 344
imp 93 345
all 346
all 347
all 348
v n6
+ 350 225
= 351 20
+ 116 101
= 353 8
* 350 0
+ 355 116
* 225 0
+ 357 101
+ 356 358
+ 70 8
= 359 360
imp 354 361
imp 352 362
all 363
all 364
all 365
all 366
all 367
all 368
all 369
= 209 9
imp 371 83
all 372
imp 373 83
all 374
= 10 246
imp 376 83
all 377
imp 378 83
* 246 0
+ 380 8
= 381 20
imp 382 83
all 383
imp 384 83
imp 385 83
imp 379 386
imp 387 83
imp 388 83
all 389
imp 390 83
all 391
all 392
+ 69 0
= 394 101
imp 395 83
imp 310 396
imp 397 83
imp 398 83
all 399
imp 400 83
imp 401 83
all 402
imp 403 83
imp 213 404
all 405
all 406
= 8 1
imp 281 408
= 10 116
imp 410 83
all 411
imp 412 83
* 101 20
+ 414 0
= 415 116
imp 416 83
imp 413 417
imp 418 83
imp 419 83
all 420
imp 421 83
imp 287 422
imp 423 83
imp 409 424
imp 425 83
imp 398 426
all 427
all 428
all 429
all 430
imp 408 171
= 209 20
imp 433 83
all 434
imp 435 83
imp 436 401
imp 437 83
imp 432 438
imp 439 83
imp 440 83
all 441
imp 442 83
all 443
all 444
imp 322 398
imp 426 446
imp 287 447
all 448
all 449
all 450
all 451
imp 322 395
imp 426 453
all 454
all 455
all 456
all 457
= 0 20
imp 408 459
= 360 101
imp 461 83
all 462
imp 463 83
imp 464 83
imp 219 465
imp 466 83
imp 436 467
imp 468 83
imp 460 469
imp 470 83
= 11 101
imp 472 83
all 473
imp 474 83
imp 471 475
all 476
all 477
all 478
imp 204 475
all 480
all 481
all 482
= 360 1
imp 484 83
all 485
imp 486 83
imp 487 83
imp 219 488
imp 489 83
imp 436 490
imp 491 83
imp 432 492
imp 493 83
imp 494 171
all 495
all 496
+ 350 54
= 209 498
imp 499 83
all 500
imp 501 83
= 247 498
imp 503 83
all 504
imp 505 83
imp 502 506
= 209 225
imp 508 83
all 509
imp 510 83
+ 54 8
= 512 116
imp 511 513
+ 225 0
= 515 54
imp 516 83
all 517
imp 518 83
imp 519 408
+ 498 0
= 521 1
imp 522 83
all 523
imp 524 83
+ 225 54
+ 526 0
= 527 1
imp 525 528
= 5 498
imp 530 83
all 531
imp 532 83
imp 533 171
+ 498 498
= 209 535
imp 536 83
all 537
imp 538 83
imp 539 269
imp 525 540
= 102 1
imp 542 83
all 543
imp 544 83
= 28 225
imp 546 83
all 547
imp 548 83
= 11 1
imp 550 83
all 551
imp 552 83
imp 502 281
= 515 116
imp 555 83
all 556
imp 557 83
= 149 116
imp 559 83
all 560
imp 561 83
imp 558 562
imp 562 558
hyp
imp 511 83
+ 226 0
= 567 54
imp 568 83
all 569
imp 570 83
s 350
+ 572 0
= 573 54
imp 574 83
all 575
imp 576 83
+ 350 0
= 578 8
imp 579 83
all 580
imp 581 83
imp 577 582
= 149 54
imp 584 83
all 585
imp 586 83
imp 587 97
all 588
imp 219 83
spec 331 0 565
spec 330 8 591
+ 54 20
s 593
+ 594 0
= 595 593
imp 596 83
all 597
imp 598 83
spec 161 512 565
+ 148 9
+ 601 0
= 602 593
imp 603 83
all 604
imp 605 83
= 595 601
imp 607 83
all 608
imp 609 83
+ 54 101
s 611
+ 612 0
+ 246 148
= 613 614
imp 615 83
all 616
imp 617 83
+ 614 0
= 619 8
imp 620 83
all 621
imp 622 83
= 613 8
imp 624 83
all 625
imp 626 83
imp 623 627
imp 618 628
+ 54 116
s 630
+ 631 0
= 632 20
imp 633 83
all 634
imp 635 83
= 632 8
imp 637 83
all 638
imp 639 83
imp 97 640
imp 636 641
all 642
+ 9 173
s 512
spec 114 645 565
spec 643 644 646
spec 629 512 647
+ 645 0
= 649 644
spec 608 0 565
+ 594 8
= 652 0
* 54 8
s 54
+ 654 655
+ 55 656
= 0 601
= 601 0
+ 654 54
+ 51 660
* 1 8
+ 662 54
+ 55 663
+ 661 664
+ 660 663
= 666 656
+ 1 54
= 668 54
* 54 20
+ 670 54
+ 343 54
+ 671 672
+ 670 655
= 673 674
+ 51 671
+ 55 672
+ 676 677
+ 55 674
= 678 679
imp 675 680
imp 669 681
* 54 101
+ 683 54
* 1 101
+ 685 54
+ 684 686
= 687 8
+ 51 684
+ 55 686
+ 689 690
+ 55 8
= 691 692
imp 688 693
imp 669 694
all 695
= 668 20
* 54 116
+ 698 54
* 1 116
+ 700 54
+ 699 701
= 702 8
+ 51 699
+ 55 701
+ 704 705
= 706 360
imp 703 707
imp 697 708
all 709
all 710
* 54 225
+ 712 54
+ 713 101
= 714 8
+ 51 713
+ 55 101
+ 716 717
= 718 360
imp 715 719
imp 697 720
all 721
all 722
all 723
+ 51 116
+ 725 717
= 726 360
imp 354 727
imp 697 728
all 729
all 730
all 731
all 732
+ 1 225
= 734 20
+ 725 358
= 736 360
imp 354 737
imp 735 738
all 739
all 740
all 741
all 742
all 743
spec 369 1 565
spec 744 54 745
spec 733 660 746
spec 724 663 747
spec 711 54 748
spec 696 656 749
spec 682 0 750
spec 6 54 565
mp 669 751 752
+ 54 54
= 754 655
+ 54 1
= 756 54
+ 55 54
+ 51 54
+ 758 759
+ 55 655
= 760 761
imp 755 762
imp 757 763
= 754 8
= 760 692
imp 765 766
imp 757 767
all 768
= 756 20
= 760 360
imp 765 771
imp 770 772
all 773
all 774
= 611 8
+ 51 101
+ 758 777
= 778 360
imp 776 779
imp 770 780
all 781
all 782
all 783
+ 55 116
+ 785 777
= 786 360
imp 354 787
imp 770 788
all 789
all 790
all 791
all 792
+ 54 225
= 794 20
+ 785 358
= 796 360
imp 354 797
imp 795 798
all 799
all 800
all 801
all 802
all 803
spec 369 54 565
spec 804 1 805
spec 793 54 806
spec 784 54 807
spec 775 54 808
spec 769 655 809
spec 764 8 810
spec 3 54 565
mp 757 811 812
= 754 0
s 756
= 815 173
refl 815
law 817
subst 816 756 54 812 818
addS 54 1
law 820
subst 814 815 655 819 821
mp 755 813 822
mp 667 753 823
= 173 664
= 9 661
+ 662 671
= 148 827
= 9 0
+ 827 0
= 601 830
imp 829 831
imp 828 832
= 246 8
= 148 0
= 614 11
imp 835 836
imp 834 837
all 838
= 223 8
+ 223 20
= 841 11
imp 269 842
imp 840 843
all 844
all 845
spec 339 9 565
spec 846 173 847
spec 839 661 848
spec 833 664 849
= 593 0
+ 51 663
+ 654 1
+ 51 853
+ 852 854
+ 663 853
= 856 660
+ 1 1
= 858 1
+ 670 1
+ 672 860
= 861 671
+ 51 672
+ 51 860
+ 863 864
= 865 676
imp 862 866
imp 859 867
+ 683 1
+ 686 869
= 870 8
+ 51 686
+ 51 869
+ 872 873
+ 51 8
= 874 875
imp 871 876
imp 859 877
all 878
= 858 20
+ 698 1
+ 701 881
= 882 8
+ 51 701
+ 51 881
+ 884 885
= 886 360
imp 883 887
imp 880 888
all 889
all 890
* 1 225
+ 892 54
+ 893 101
= 894 8
+ 51 893
+ 896 777
= 897 360
imp 895 898
imp 880 899
all 900
all 901
all 902
+ 725 777
= 904 360
imp 354 905
imp 880 906
all 907
all 908
all 909
all 910
spec 744 1 745
spec 911 663 912
spec 903 853 913
spec 891 1 914
spec 879 660 915
spec 868 0 916
spec 3 1 565
mp 859 917 918
+ 55 1
+ 759 920
= 921 758
imp 757 922
imp 669 923
= 756 8
= 921 692
imp 925 926
imp 669 927
all 928
= 921 360
imp 925 930
imp 697 931
all 932
all 933
+ 759 717
= 935 360
imp 776 936
imp 697 937
all 938
all 939
all 940
spec 733 54 746
spec 941 1 942
spec 934 54 943
spec 929 54 944
spec 924 8 945
mp 669 946 752
mp 757 947 812
mp 857 919 948
= 8 854
= 54 852
+ 662 672
= 54 952
+ 952 0
= 593 954
imp 269 955
imp 953 956
= 54 8
= 101 0
= 611 11
imp 959 960
imp 958 961
all 962
= 593 11
imp 269 964
imp 958 965
all 966
all 967
spec 339 54 565
spec 968 8 969
spec 963 852 970
spec 957 854 971
= 54 663
= 54 0
+ 662 0
= 54 975
imp 974 976
spec 348 0 565
spec 347 54 978
spec 977 663 979
= 54 54
= 54 344
imp 974 982
+ 685 0
= 8 984
imp 93 985
all 986
spec 348 8 565
spec 987 54 988
spec 983 54 989
refl 54
law 991
mp 981 990 992
mp 973 980 993
mp 951 972 994
+ 662 860
= 0 996
= 996 0
+ 1 8
spec 6 8 565
+ 1 853
+ 1 860
= 1002 5
= 860 0
+ 8 1
add0 8
law 1006
= 860 2
spec 56 8 565
refl 853
law 1010
subst 1008 654 8 1009 1011
subst 1004 1005 8 1007 1012
refl 1001
law 1014
subst 1003 853 8 1013 1015
+ 0 860
= 996 1017
spec 52 0 565
refl 854
law 1020
subst 1018 51 1 1019 1021
subst 998 1001 999 1016 1022
subst 998 999 8 1000 1023
subst 997 854 8 1024 1021
mp 950 995 1025
subst 851 855 661 949 1026
spec 341 8 565
subst 835 512 661 1027 1028
mp 826 850 1029
= 512 0
+ 662 1
+ 55 1032
+ 852 1033
+ 663 1032
= 1035 663
+ 343 1
+ 672 1037
= 1038 672
+ 55 1037
+ 863 1040
= 1041 677
imp 1039 1042
imp 669 1043
+ 685 1
+ 686 1045
= 1046 8
+ 55 1045
+ 872 1048
= 1049 692
imp 1047 1050
imp 669 1051
all 1052
+ 700 1
+ 701 1054
= 1055 8
+ 55 1054
+ 884 1057
= 1058 360
imp 1056 1059
imp 697 1060
all 1061
all 1062
+ 896 717
= 1064 360
imp 895 1065
imp 697 1066
all 1067
all 1068
all 1069
spec 733 663 746
spec 1070 1032 1071
spec 1063 54 1072
spec 1053 663 1073
spec 1044 0 1074
mp 669 1075 752
+ 51 1
+ 759 1077
= 1078 759
imp 757 1079
imp 859 1080
= 1078 875
imp 925 1082
imp 859 1083
all 1084
= 1078 360
imp 925 1086
imp 880 1087
all 1088
all 1089
+ 759 777
= 1091 360
imp 776 1092
imp 880 1093
all 1094
all 1095
all 1096
spec 911 54 912
spec 1097 1 1098
spec 1090 1 1099
spec 1085 54 1100
spec 1081 8 1101
mp 859 1102 918
mp 757 1103 812
mp 1036 1076 1104
= 0 1033
= 512 954
imp 93 1107
imp 953 1108
spec 968 0 969
spec 967 852 1110
spec 1109 1033 1111
mp 951 1112 994
+ 654 1037
= 0 1114
= 1114 0
add0 0
law 1117
+ 0 1032
+ 8 1037
= 1120 11
= 1037 0
add0 1
law 1123
= 1037 2
spec 52 8 565
refl 1032
law 1127
subst 1125 662 1 1126 1128
subst 1122 858 1 1124 1129
refl 1119
law 1131
subst 1121 1032 1 1130 1132
+ 0 1037
= 1114 1134
spec 56 0 565
refl 1033
law 1137
subst 1135 55 0 1136 1138
subst 1116 1119 2 1133 1139
subst 1116 2 0 1118 1140
subst 1115 1033 0 1141 1138
mp 1106 1113 1142
subst 1031 1034 664 1105 1143
spec 341 0 565
subst 829 209 664 1144 1145
mp 825 1030 1146
subst 659 665 657 824 1147
refl 644
law 1149
subst 658 644 657 1148 1150
+ 51 656
+ 1152 1033
+ 656 1032
= 1154 656
+ 674 1037
= 1156 674
+ 51 674
+ 1158 1040
= 1159 679
imp 1157 1160
imp 669 1161
+ 683 655
+ 1163 1045
= 1164 8
+ 51 1163
+ 1166 1048
= 1167 692
imp 1165 1168
imp 669 1169
all 1170
+ 698 655
+ 1172 1054
= 1173 8
+ 51 1172
+ 1175 1057
= 1176 360
imp 1174 1177
imp 697 1178
all 1179
all 1180
+ 712 655
+ 1182 101
= 1183 8
+ 51 1182
+ 1185 717
= 1186 360
imp 1184 1187
imp 697 1188
all 1189
all 1190
all 1191
spec 733 656 746
spec 1192 1032 1193
spec 1181 54 1194
spec 1171 656 1195
spec 1162 0 1196
mp 669 1197 752
+ 655 1
= 1199 655
+ 761 1077
= 1201 761
imp 1200 1202
imp 757 1203
= 1199 8
= 1201 692
imp 1205 1206
imp 757 1207
all 1208
= 1201 360
imp 1205 1210
imp 770 1211
all 1212
all 1213
+ 655 101
= 1215 8
+ 761 777
= 1217 360
imp 1216 1218
imp 770 1219
all 1220
all 1221
all 1222
spec 793 655 806
spec 1223 1 1224
spec 1214 54 1225
spec 1209 655 1226
spec 1204 8 1227
mp 757 1228 812
spec 3 655 565
mp 1200 1229 1230
mp 1155 1198 1231
= 645 1152
+ 662 674
= 594 1234
+ 1234 0
= 652 1236
imp 93 1237
imp 1235 1238
= 612 8
+ 612 20
= 1241 11
imp 269 1242
imp 1240 1243
all 1244
= 631 8
+ 631 20
= 1247 11
imp 269 1248
imp 1246 1249
all 1250
all 1251
spec 339 645 565
spec 1252 0 1253
spec 1245 1152 1254
spec 1239 1033 1255
= 594 0
+ 54 512
+ 54 593
= 1259 0
+ 852 661
+ 663 660
= 1262 656
+ 672 671
= 1264 674
+ 863 676
= 1266 1158
imp 1265 1267
imp 859 1268
+ 686 684
= 1270 8
+ 872 689
= 1272 875
imp 1271 1273
imp 859 1274
all 1275
+ 701 699
= 1277 8
+ 884 704
= 1279 360
imp 1278 1280
imp 880 1281
all 1282
all 1283
spec 903 660 913
spec 1284 1 1285
spec 1276 656 1286
spec 1269 0 1287
mp 859 1288 918
+ 759 758
= 1290 761
imp 755 1291
imp 669 1292
= 1290 692
imp 765 1294
imp 669 1295
all 1296
= 1290 360
imp 765 1298
imp 697 1299
all 1300
all 1301
spec 941 54 942
spec 1302 54 1303
spec 1297 655 1304
spec 1293 8 1305
mp 669 1306 752
mp 755 1307 822
mp 1263 1289 1308
= 512 661
= 1259 954
imp 851 1311
imp 953 1312
= 611 0
+ 54 611
= 1315 11
imp 1314 1316
imp 958 1317
all 1318
spec 968 512 969
spec 1319 852 1320
spec 1313 661 1321
mp 951 1322 994
mp 1310 1323 1027
subst 1260 1261 1152 1309 1324
spec 341 512 565
subst 1257 1258 1152 1325 1326
mp 1233 1256 1327
mp 1106 1328 1142
subst 653 1153 657 1232 1329
subst 653 657 644 1151 1330
mp 650 651 1331
intro 1332
mp 610 648 1333
= 247 54
imp 1335 83
all 1336
imp 1337 83
= 619 512
imp 1339 83
all 1340
imp 1341 83
imp 166 1342
imp 1338 1343
= 224 54
imp 1345 83
all 1346
imp 1347 83
+ 841 0
= 1349 512
imp 1350 83
all 1351
imp 1352 83
imp 97 1353
imp 1348 1354
all 1355
= 567 101
imp 1357 83
all 1358
imp 1359 83
+ 226 20
+ 1361 0
= 1362 124
imp 1363 83
all 1364
imp 1365 83
imp 97 1366
imp 1360 1367
all 1368
all 1369
spec 133 9 565
spec 1370 54 1371
spec 1356 173 1372
spec 1344 8 1373
mp 587 1374 565
mp 219 1375 565
mp 606 1334 1376
mp 599 600 1377
intro 1378
mp 590 592 1379
intro 1380
gen 1381
gen 1382
spec 589 116 1383
spec 583 101 1384
mp 571 1385 565
intro 1386
imp 213 83
= 10 54
imp 1389 83
all 1390
imp 1391 83
imp 1388 1392
spec 221 54 565
spec 1393 116 1394
mp 566 1395 565
mp 571 1387 1396
mp 558 565 1397
intro 1398
= 578 225
imp 1400 83
all 1401
imp 1402 83
imp 508 1403
imp 261 1404
= 209 350
v n7
+ 1407 0
= 1408 20
imp 1409 83
all 1410
imp 1411 83
imp 1406 1412
imp 219 1413
all 1414
imp 433 106
imp 219 1416
all 1417
all 1418
imp 291 83
= 247 8
imp 1421 83
all 1422
imp 1423 83
imp 1424 83
imp 1425 475
spec 331 8 565
spec 1426 20 1427
+ 20 512
+ 1429 101
s 1430
+ 1431 0
= 1432 1430
imp 1433 83
all 1434
imp 1435 83
+ 8 209
+ 1437 20
spec 161 1438 565
+ 9 101
+ 1440 148
+ 1441 0
= 1442 1430
imp 1443 83
all 1444
imp 1445 83
= 1432 1441
imp 1447 83
all 1448
imp 1449 83
+ 101 593
+ 1451 116
s 1452
+ 1453 0
+ 148 116
+ 1455 246
= 1454 1456
imp 1457 83
all 1458
imp 1459 83
+ 1456 0
= 1461 8
imp 1462 83
all 1463
imp 1464 83
= 1454 8
imp 1466 83
all 1467
imp 1468 83
imp 1465 1469
imp 1460 1470
+ 116 611
+ 1472 225
s 1473
+ 1474 0
= 1475 20
imp 1476 83
all 1477
imp 1478 83
= 1475 8
imp 1480 83
all 1481
imp 1482 83
imp 97 1483
imp 1479 1484
all 1485
+ 173 20
+ 1487 9
s 1438
spec 114 1489 565
spec 1486 1488 1490
spec 1471 1438 1491
+ 1489 1
= 1493 1488
spec 1448 1 565
+ 1431 1
= 1496 0
+ 654 674
+ 55 1498
= 0 1441
= 1441 0
+ 55 827
+ 654 672
+ 51 1503
+ 1502 1504
+ 827 1503
= 1506 1498
+ 343 684
+ 670 686
+ 1508 1509
+ 670 1163
= 1510 1511
+ 55 1508
+ 51 1509
+ 1513 1514
+ 55 1511
= 1515 1516
imp 1512 1517
imp 757 1518
+ 685 699
+ 683 701
+ 1520 1521
= 1522 8
+ 55 1520
+ 51 1521
+ 1524 1525
= 1526 692
imp 1523 1527
imp 757 1528
all 1529
+ 700 713
+ 698 893
+ 1531 1532
= 1533 8
+ 55 1531
+ 51 1532
+ 1535 1536
= 1537 360
imp 1534 1538
imp 770 1539
all 1540
all 1541
* 54 350
+ 1543 54
+ 892 1544
+ 1545 101
= 1546 8
+ 55 1545
+ 1548 777
= 1549 360
imp 1547 1550
imp 770 1551
all 1552
all 1553
all 1554
spec 793 827 806
spec 1555 1503 1556
spec 1542 54 1557
spec 1530 1498 1558
spec 1519 0 1559
mp 757 1560 812
= 687 1163
+ 55 1163
= 691 1563
imp 1562 1564
imp 669 1565
= 706 692
imp 703 1567
imp 669 1568
all 1569
+ 713 893
= 1571 8
+ 55 893
+ 716 1573
= 1574 360
imp 1572 1575
imp 697 1576
all 1577
all 1578
+ 1544 101
= 1580 8
+ 51 1544
+ 1582 717
= 1583 360
imp 1581 1584
imp 697 1585
all 1586
all 1587
all 1588
spec 733 671 746
spec 1589 672 1590
spec 1579 54 1591
spec 1570 674 1592
spec 1566 8 1593
mp 669 1594 752
spec 764 20 810
mp 757 1596 812
mp 755 1597 822
mp 675 1595 1598
mp 1507 1561 1599
= 9 1504
= 1487 1502
+ 654 1508
= 1440 1603
+ 1603 0
= 1441 1605
imp 835 1606
imp 1604 1607
= 1455 8
= 246 0
= 1456 11
imp 1610 1611
imp 1609 1612
all 1613
+ 246 225
= 1615 8
+ 1615 20
= 1617 11
imp 269 1618
imp 1616 1619
all 1620
all 1621
spec 339 1487 565
spec 1622 9 1623
spec 1614 1502 1624
spec 1608 1504 1625
= 1440 0
+ 55 952
+ 51 996
+ 1628 1629
+ 952 996
= 1631 827
+ 343 686
+ 343 869
+ 1633 1634
= 1635 1508
+ 55 1633
+ 51 1634
+ 1637 1638
= 1639 1513
imp 1636 1640
imp 757 1641
+ 685 701
+ 685 881
+ 1643 1644
= 1645 8
+ 55 1643
+ 51 1644
+ 1647 1648
= 1649 692
imp 1646 1650
imp 757 1651
all 1652
+ 700 893
+ 712 1
+ 700 1655
+ 1654 1656
= 1657 8
+ 55 1654
+ 51 1656
+ 1659 1660
= 1661 360
imp 1658 1662
imp 770 1663
all 1664
all 1665
* 1 350
+ 1667 54
+ 892 1668
+ 1669 101
= 1670 8
+ 55 1669
+ 1672 777
= 1673 360
imp 1671 1674
imp 770 1675
all 1676
all 1677
all 1678
spec 793 952 806
spec 1679 996 1680
spec 1666 54 1681
spec 1653 827 1682
spec 1642 0 1683
mp 757 1684 812
= 870 684
= 874 689
imp 1686 1687
imp 859 1688
= 886 875
imp 883 1690
imp 859 1691
all 1692
+ 893 1655
= 1694 8
+ 51 1655
+ 896 1696
= 1697 360
imp 1695 1698
imp 880 1699
all 1700
all 1701
+ 1668 101
= 1703 8
+ 51 1668
+ 1705 777
= 1706 360
imp 1704 1707
imp 880 1708
all 1709
all 1710
all 1711
spec 911 672 912
spec 1712 860 1713
spec 1702 1 1714
spec 1693 671 1715
spec 1689 8 1716
mp 859 1717 918
spec 924 20 945
mp 669 1719 752
mp 757 1720 812
mp 862 1718 1721
mp 1632 1685 1722
= 20 1629
= 173 1628
+ 654 1633
= 9 1726
+ 1726 0
= 1440 1728
imp 959 1729
imp 1727 1730
= 148 8
= 116 0
= 1455 11
imp 1733 1734
imp 1732 1735
all 1736
+ 246 20
= 1738 11
imp 269 1739
imp 834 1740
all 1741
all 1742
spec 339 173 565
spec 1743 20 1744
spec 1737 1628 1745
spec 1731 1629 1746
+ 51 952
+ 662 1037
+ 55 1749
+ 1748 1750
+ 952 1749
= 1752 952
+ 343 1045
+ 1633 1754
= 1755 1633
+ 51 1633
+ 55 1754
+ 1757 1758
= 1759 1637
imp 1756 1760
imp 669 1761
+ 685 1054
+ 1643 1763
= 1764 8
+ 51 1643
+ 55 1763
+ 1766 1767
= 1768 692
imp 1765 1769
imp 669 1770
all 1771
+ 892 1
+ 700 1773
+ 1654 1774
= 1775 8
+ 51 1654
+ 55 1774
+ 1777 1778
= 1779 360
imp 1776 1780
imp 697 1781
all 1782
all 1783
+ 51 1669
+ 1785 717
= 1786 360
imp 1671 1787
imp 697 1788
all 1789
all 1790
all 1791
spec 733 952 746
spec 1792 1749 1793
spec 1784 54 1794
spec 1772 952 1795
spec 1762 0 1796
mp 669 1797 752
= 1046 686
+ 51 1045
+ 872 1800
= 1801 872
imp 1799 1802
imp 859 1803
+ 51 1054
+ 884 1805
= 1806 875
imp 1056 1807
imp 859 1808
all 1809
+ 893 1773
= 1811 8
+ 51 1773
+ 896 1813
= 1814 360
imp 1812 1815
imp 880 1816
all 1817
all 1818
spec 1712 1037 1713
spec 1819 1 1820
spec 1810 672 1821
spec 1804 8 1822
mp 859 1823 918
spec 1081 20 1101
mp 859 1825 918
mp 757 1826 812
mp 1039 1824 1827
mp 1753 1798 1828
= 0 1750
= 54 1748
+ 662 1633
= 54 1832
+ 1832 0
= 512 1834
imp 93 1835
imp 1833 1836
spec 967 1748 1110
spec 1837 1750 1838
spec 977 952 979
= 54 672
spec 983 672 989
= 54 984
imp 974 1843
+ 700 0
= 8 1845
imp 93 1846
all 1847
spec 348 20 565
spec 1848 54 1849
spec 1844 54 1850
mp 981 1851 992
mp 1841 1842 1852
mp 953 1840 1853
mp 1831 1839 1854
+ 654 1754
= 0 1856
= 1856 0
+ 0 1749
+ 8 1754
= 1860 11
= 1754 0
+ 1 1037
+ 1 1045
= 1864 5
= 1045 0
= 1045 2
spec 52 20 565
refl 1037
law 1869
subst 1867 343 1 1868 1870
subst 1866 858 1 1124 1871
refl 1863
law 1873
subst 1865 1037 1 1872 1874
+ 0 1045
= 1754 1876
refl 1749
law 1878
subst 1877 662 1 1126 1879
subst 1862 1863 858 1875 1880
subst 1862 858 1 1124 1881
refl 1859
law 1883
subst 1861 1749 1 1882 1884
+ 0 1754
= 1856 1886
refl 1750
law 1888
subst 1887 55 0 1136 1889
subst 1858 1859 2 1885 1890
subst 1858 2 0 1118 1891
subst 1857 1750 0 1892 1889
mp 1830 1855 1893
subst 1031 1751 1628 1829 1894
subst 829 209 1628 1895 1145
mp 1725 1747 1896
+ 662 1634
= 0 1898
= 1898 0
+ 1 20
spec 6 20 565
+ 1 996
+ 1 1634
= 1904 5
= 1634 0
+ 1 869
= 1907 5
= 869 0
+ 20 1
add0 20
law 1911
= 869 2
spec 56 20 565
refl 860
law 1915
subst 1913 670 20 1914 1916
subst 1909 1910 20 1912 1917
refl 1002
law 1919
subst 1908 860 20 1918 1920
+ 0 869
= 1634 1922
refl 996
law 1924
subst 1923 662 1 1126 1925
subst 1906 1002 1901 1921 1926
subst 1906 1901 20 1902 1927
refl 1903
law 1929
subst 1905 996 20 1928 1930
+ 0 1634
= 1898 1932
refl 1629
law 1934
subst 1933 51 1 1019 1935
subst 1900 1903 1901 1931 1936
subst 1900 1901 20 1902 1937
subst 1899 1629 20 1938 1935
mp 1724 1897 1939
subst 1627 1630 1502 1723 1940
mp 1602 1626 1941
+ 51 1114
+ 1748 1943
+ 952 1114
= 1945 1503
+ 670 1045
+ 1633 1947
= 1948 1509
+ 51 1947
+ 1757 1950
= 1951 1514
imp 1949 1952
imp 859 1953
+ 683 1054
+ 1643 1955
= 1956 8
+ 51 1955
+ 1766 1958
= 1959 875
imp 1957 1960
imp 859 1961
all 1962
+ 698 1773
+ 1654 1964
= 1965 8
+ 51 1964
+ 1777 1967
= 1968 360
imp 1966 1969
imp 880 1970
all 1971
all 1972
+ 1785 777
= 1974 360
imp 1671 1975
imp 880 1976
all 1977
all 1978
all 1979
spec 911 952 912
spec 1980 1114 1981
spec 1973 1 1982
spec 1963 1503 1983
spec 1954 0 1984
mp 859 1985 918
= 1049 690
imp 1799 1987
imp 669 1988
= 1058 692
imp 1056 1990
imp 669 1991
all 1992
+ 55 1773
+ 896 1994
= 1995 360
imp 1812 1996
imp 697 1997
all 1998
all 1999
+ 1705 717
= 2001 360
imp 1704 2002
imp 697 2003
all 2004
all 2005
all 2006
spec 733 672 746
spec 2007 1037 2008
spec 2000 54 2009
spec 1993 672 2010
spec 1989 8 2011
mp 669 2012 752
mp 1039 2013 1827
mp 1946 1986 2014
= 8 1943
= 593 1834
imp 269 2017
imp 1833 2018
spec 963 1748 970
spec 2019 1943 2020
mp 1831 2021 1854
+ 662 1947
= 0 2023
= 2023 0
+ 1 1114
+ 1 1947
= 2027 5
= 1947 0
+ 20 1045
= 2030 28
refl 1120
law 2032
subst 2031 1037 1 1872 2033
= 1947 1876
refl 1114
law 2036
subst 2035 654 8 1009 2037
subst 2029 1120 1005 2034 2038
subst 2029 1005 8 1007 2039
refl 2026
law 2041
subst 2028 1114 8 2040 2042
+ 0 1947
= 2023 2044
refl 1943
law 2046
subst 2045 51 1 1019 2047
subst 2025 2026 999 2043 2048
subst 2025 999 8 1000 2049
subst 2024 1943 8 2050 2047
mp 2016 2022 2051
subst 851 1944 1504 2015 2052
subst 835 512 1504 2053 1028
mp 1601 1942 2054
subst 1501 1505 1499 1600 2055
refl 1488
law 2057
subst 1500 1488 1499 2056 2058
+ 51 1749
+ 1499 2060
+ 1498 1749
= 2062 1498
+ 1511 1754
= 2064 1511
+ 51 1754
+ 1516 2066
= 2067 1516
imp 2065 2068
imp 757 2069
+ 683 1172
+ 2071 1763
= 2072 8
+ 55 2071
+ 51 1763
+ 2074 2075
= 2076 692
imp 2073 2077
imp 757 2078
all 2079
+ 698 1182
+ 2081 1774
= 2082 8
+ 55 2081
+ 51 1774
+ 2084 2085
= 2086 360
imp 2083 2087
imp 770 2088
all 2089
all 2090
+ 1543 655
+ 712 2092
+ 2093 101
= 2094 8
+ 55 2093
+ 2096 777
= 2097 360
imp 2095 2098
imp 770 2099
all 2100
all 2101
all 2102
spec 793 1498 806
spec 2103 1749 2104
spec 2091 54 2105
spec 2080 1498 2106
spec 2070 0 2107
mp 757 2108 812
= 1164 1163
+ 1563 1800
= 2111 1563
imp 2110 2112
imp 757 2113
+ 55 1172
+ 2115 1805
= 2116 692
imp 1174 2117
imp 757 2118
all 2119
+ 1182 1773
= 2121 8
+ 55 1182
+ 2123 1813
= 2124 360
imp 2122 2125
imp 770 2126
all 2127
all 2128
+ 2092 101
= 2130 8
+ 55 2092
+ 2132 777
= 2133 360
imp 2131 2134
imp 770 2135
all 2136
all 2137
all 2138
spec 793 674 806
spec 2139 1037 2140
spec 2129 54 2141
spec 2120 674 2142
spec 2114 8 2143
mp 757 2144 812
spec 1204 20 1227
mp 757 2146 812
mp 1200 2147 1230
mp 1157 2145 2148
mp 2063 2109 2149
= 1 2060
= 1489 1499
+ 654 1511
= 1431 2153
= 1 0
+ 2153 0
= 1496 2156
imp 2155 2157
imp 2154 2158
= 1453 8
+ 1453 1
= 2161 11
imp 2155 2162
imp 2160 2163
all 2164
= 1474 8
+ 1474 20
= 2167 11
imp 269 2168
imp 2166 2169
all 2170
all 2171
spec 339 1489 565
spec 2172 1 2173
spec 2165 1499 2174
spec 2159 2060 2175
= 1431 0
+ 54 1438
+ 54 1430
= 2179 0
+ 654 671
+ 55 2181
+ 1748 2182
+ 952 2181
= 2184 1498
+ 670 684
+ 1633 2186
= 2187 1511
+ 55 2186
+ 1757 2189
= 2190 1516
imp 2188 2191
imp 669 2192
+ 683 699
+ 1643 2194
= 2195 8
+ 55 2194
+ 1766 2197
= 2198 692
imp 2196 2199
imp 669 2200
all 2201
+ 698 713
+ 1654 2203
= 2204 8
+ 55 2203
+ 1777 2206
= 2207 360
imp 2205 2208
imp 697 2209
all 2210
all 2211
spec 1792 2181 1793
spec 2212 54 2213
spec 2202 1498 2214
spec 2193 0 2215
mp 669 2216 752
= 1270 1163
+ 55 684
+ 872 2219
= 2220 1563
imp 2218 2221
imp 669 2222
+ 55 699
+ 884 2224
= 2225 692
imp 1278 2226
imp 669 2227
all 2228
+ 893 713
= 2230 8
+ 55 713
+ 896 2232
= 2233 360
imp 2231 2234
imp 697 2235
all 2236
all 2237
spec 2007 671 2008
spec 2238 54 2239
spec 2229 674 2240
spec 2223 8 2241
mp 669 2242 752
spec 1293 20 1305
mp 669 2244 752
mp 755 2245 822
mp 1265 2243 2246
mp 2185 2217 2247
= 1438 2182
= 1430 0
= 2179 1834
imp 2250 2251
imp 1833 2252
= 1452 0
+ 54 1452
= 2255 11
imp 2254 2256
imp 958 2257
all 2258
spec 968 1438 969
spec 2259 1748 2260
spec 2253 2182 2261
mp 1831 2262 1854
+ 55 1503
+ 2264 1629
+ 1503 996
= 2266 2181
+ 1509 1634
= 2268 2186
+ 55 1509
+ 2270 1638
= 2271 2189
imp 2269 2272
imp 757 2273
+ 1521 1644
= 2275 8
+ 55 1521
+ 2277 1648
= 2278 692
imp 2276 2279
imp 757 2280
all 2281
+ 1532 1656
= 2283 8
+ 55 1532
+ 2285 1660
= 2286 360
imp 2284 2287
imp 770 2288
all 2289
all 2290
+ 712 1668
+ 2292 101
= 2293 8
+ 55 2292
+ 2295 777
= 2296 360
imp 2294 2297
imp 770 2298
all 2299
all 2300
all 2301
spec 793 1503 806
spec 2302 996 2303
spec 2291 54 2304
spec 2282 2181 2305
spec 2274 0 2306
mp 757 2307 812
+ 690 873
= 2309 2219
imp 1686 2310
imp 757 2311
+ 705 885
= 2313 692
imp 883 2314
imp 757 2315
all 2316
+ 1573 1696
= 2318 360
imp 1695 2319
imp 770 2320
all 2321
all 2322
+ 55 1668
+ 2324 777
= 2325 360
imp 1704 2326
imp 770 2327
all 2328
all 2329
all 2330
spec 793 672 806
spec 2331 860 2332
spec 2323 54 2333
spec 2317 671 2334
spec 2312 8 2335
mp 757 2336 812
mp 862 2337 1721
mp 2267 2308 2338
= 1437 2264
+ 654 1509
= 1429 2341
+ 2341 0
= 1430 2343
imp 959 2344
imp 2342 2345
= 1451 8
= 1452 11
imp 1733 2348
imp 2347 2349
all 2350
= 1472 8
+ 1472 20
= 2353 11
imp 269 2354
imp 2352 2355
all 2356
all 2357
spec 339 1437 565
spec 2358 20 2359
spec 2351 2264 2360
spec 2346 1629 2361
= 1429 0
+ 1943 1628
+ 1114 952
= 2365 1503
+ 1947 1633
= 2367 1509
+ 1950 1637
= 2369 2270
imp 2368 2370
imp 669 2371
+ 1955 1643
= 2373 8
+ 1958 1647
= 2375 692
imp 2374 2376
imp 669 2377
all 2378
+ 1964 1654
= 2380 8
+ 1967 1659
= 2382 360
imp 2381 2383
imp 697 2384
all 2385
all 2386
+ 1667 1
+ 712 2388
+ 2389 101
= 2390 8
+ 51 2389
+ 2392 717
= 2393 360
imp 2391 2394
imp 697 2395
all 2396
all 2397
all 2398
spec 733 1114 746
spec 2399 952 2400
spec 2387 54 2401
spec 2379 1503 2402
spec 2372 0 2403
mp 669 2404 752
+ 1037 672
= 2406 672
+ 1045 686
= 2408 686
+ 1048 872
= 2410 690
imp 2409 2411
imp 757 2412
+ 1054 701
= 2414 8
+ 1057 884
= 2416 692
imp 2415 2417
imp 757 2418
all 2419
+ 1773 893
= 2421 8
+ 1994 896
= 2423 360
imp 2422 2424
imp 770 2425
all 2426
all 2427
+ 2388 101
= 2429 8
+ 55 2388
+ 2431 777
= 2432 360
imp 2430 2433
imp 770 2434
all 2435
all 2436
all 2437
spec 793 1037 806
spec 2438 672 2439
spec 2428 54 2440
spec 2420 672 2441
spec 2413 8 2442
mp 757 2443 812
+ 1077 759
= 2445 759
imp 669 2446
imp 859 2447
= 668 8
= 2445 875
imp 2449 2450
imp 859 2451
all 2452
= 2445 360
imp 2449 2454
imp 880 2455
all 2456
all 2457
+ 1 101
= 2459 8
+ 1077 777
= 2461 360
imp 2460 2462
imp 880 2463
all 2464
all 2465
all 2466
spec 911 1 912
spec 2467 54 2468
spec 2458 1 2469
spec 2453 54 2470
spec 2448 20 2471
mp 859 2472 918
mp 669 2473 752
mp 2407 2444 2474
mp 2366 2405 2475
= 209 1628
= 20 2023
+ 2023 0
= 1429 2479
imp 1031 2480
imp 2478 2481
= 1451 11
imp 851 2483
imp 268 2484
all 2485
= 116 8
= 122 11
imp 269 2488
imp 2487 2489
all 2490
all 2491
spec 339 8 565
spec 2492 209 2493
spec 2486 1943 2494
spec 2482 1628 2495
mp 2016 2496 2051
mp 2477 2497 1895
subst 2363 2364 2264 2476 2498
mp 2340 2362 2499
mp 1724 2500 1939
subst 2250 2265 2182 2339 2501
mp 2249 2263 2502
subst 2180 2183 1499 2248 2503
spec 341 1438 565
subst 2177 2178 1499 2504 2505
mp 2152 2176 2506
= 1 1749
= 1 975
imp 2155 2509
spec 347 1 978
spec 2510 1749 2511
= 1 1037
= 1 344
imp 2155 2514
spec 987 1 988
spec 2515 1037 2516
= 1 1
= 1 984
imp 2155 2519
spec 1848 1 1849
spec 2520 1 2521
refl 1
law 2523
mp 2518 2522 2524
mp 2513 2517 2525
mp 2508 2512 2526
mp 2151 2507 2527
subst 1497 2061 1499 2150 2528
subst 1497 1499 1488 2059 2529
mp 1494 1495 2530
intro 2531
mp 1450 1492 2532
+ 1440 0
= 2534 1429
imp 2535 83
all 2536
imp 2537 83
+ 1455 0
= 2539 1451
imp 2540 83
all 2541
imp 2542 83
+ 1451 8
= 1461 2544
imp 2545 83
all 2546
imp 2547 83
imp 1424 2548
imp 2543 2549
+ 1615 0
= 2551 1472
imp 2552 83
all 2553
imp 2554 83
+ 1617 0
+ 1472 8
= 2556 2557
imp 2558 83
all 2559
imp 2560 83
imp 97 2561
imp 2555 2562
all 2563
+ 223 350
+ 2565 0
= 2566 101
imp 2567 83
all 2568
imp 2569 83
+ 2565 20
+ 2571 0
= 2572 124
imp 2573 83
all 2574
imp 2575 83
imp 97 2576
imp 2570 2577
all 2578
all 2579
spec 133 1487 565
spec 2580 1437 2581
spec 2564 9 2582
spec 2550 20 2583
= 102 512
imp 2585 83
all 2586
imp 2587 83
= 117 8
imp 2589 83
all 2590
imp 2591 83
= 2539 124
imp 2593 83
all 2594
imp 2595 83
imp 2592 2596
imp 291 2597
= 247 116
imp 2599 83
all 2600
imp 2601 83
+ 1738 0
+ 116 8
= 2603 2604
imp 2605 83
all 2606
imp 2607 83
imp 97 2608
imp 2602 2609
all 2610
= 224 101
imp 2612 83
all 2613
imp 2614 83
= 1349 124
imp 2616 83
all 2617
imp 2618 83
imp 97 2619
imp 2615 2620
all 2621
all 2622
spec 133 173 565
spec 2623 8 2624
spec 2611 20 2625
spec 2598 209 2626
mp 219 2627 565
= 20 209
imp 959 2592
spec 99 20 565
spec 2630 209 2631
= 0 512
refl 209
law 2634
subst 2633 209 20 565 2635
mp 2629 2632 2636
mp 2588 2628 2637
mp 2538 2584 2638
mp 291 2639 565
mp 1446 2533 2640
mp 1436 1439 2641
intro 2642
mp 1420 1428 2643
intro 2644
intro 2645
gen 2646
gen 2647
gen 2648
spec 1419 116 2649
spec 1415 101 2650
spec 1405 8 2651
mp 562 2652 565
mp 513 2653 565
intro 2654
mp 511 565 565
mp 513 2655 2656
mp 558 565 2657
intro 2658
mp 566 1399 2659
intro 2660
dne 2661
intro 2662
= 567 498
imp 2664 83
all 2665
imp 2666 83
+ 1407 54
= 10 2668
imp 2669 83
all 2670
imp 2671 83
= 5 2668
imp 2673 83
all 2674
imp 2675 83
imp 2672 2676
+ 20 54
= 10 2678
imp 2679 83
all 2680
imp 2681 83
= 5 2678
imp 2683 83
all 2684
imp 2685 83
imp 2682 2686
all 2687
s 2678
+ 2689 0
= 2690 1
imp 2691 83
all 2692
imp 2693 83
imp 2694 83
+ 101 54
s 2696
+ 2697 0
= 2698 8
imp 2699 83
all 2700
imp 2701 83
imp 2702 83
= 11 2696
imp 2704 83
all 2705
imp 2706 83
imp 2703 2707
+ 8 54
spec 331 2709 565
spec 2708 1 2710
= 209 1
imp 2712 83
all 2713
imp 2714 83
spec 161 1 565
= 209 2689
imp 2717 83
all 2718
imp 2719 83
= 209 2697
imp 2721 83
all 2722
imp 2723 83
imp 2702 213
imp 2724 2725
imp 97 213
imp 436 2727
all 2728
s 2709
spec 114 54 565
spec 2729 2730 2731
spec 2726 1 2732
= 1258 2730
spec 2718 512 565
= 0 2689
= 2689 0
+ 54 2709
+ 54 2678
= 2739 0
= 2709 661
= 2678 0
= 2739 954
imp 2742 2743
imp 953 2744
= 2696 0
+ 54 2696
= 2747 11
imp 2746 2748
imp 958 2749
all 2750
spec 968 2709 969
spec 2751 852 2752
spec 2745 661 2753
mp 951 2754 994
+ 854 852
+ 853 663
= 2757 660
+ 860 672
= 2759 671
+ 864 863
= 2761 676
imp 2760 2762
imp 859 2763
+ 869 686
= 2765 8
+ 873 872
= 2767 875
imp 2766 2768
imp 859 2769
all 2770
+ 881 701
= 2772 8
+ 885 884
= 2774 360
imp 2773 2775
imp 880 2776
all 2777
all 2778
+ 1655 101
= 2780 8
+ 1696 777
= 2782 360
imp 2781 2783
imp 880 2784
all 2785
all 2786
all 2787
spec 911 853 912
spec 2788 663 2789
spec 2779 1 2790
spec 2771 660 2791
spec 2764 0 2792
mp 859 2793 918
+ 920 759
= 2795 758
imp 669 2796
imp 757 2797
= 2795 692
imp 2449 2799
imp 757 2800
all 2801
= 2795 360
imp 2449 2803
imp 770 2804
all 2805
all 2806
+ 920 777
= 2808 360
imp 2460 2809
imp 770 2810
all 2811
all 2812
all 2813
spec 793 1 806
spec 2814 54 2815
spec 2807 54 2816
spec 2802 54 2817
spec 2798 8 2818
mp 757 2819 812
mp 669 2820 752
mp 2758 2794 2821
= 20 996
+ 996 0
= 2678 2824
imp 974 2825
imp 2823 2826
= 2696 11
imp 974 2828
imp 268 2829
all 2830
spec 2492 54 2493
spec 2831 854 2832
spec 2827 852 2833
mp 950 2834 1025
mp 951 2835 994
subst 2742 2756 661 2822 2836
mp 2741 2755 2837
subst 2740 1261 1152 1309 2838
spec 341 2709 565
subst 2737 2738 1152 2839 2840
refl 2730
law 2842
subst 2736 2730 1152 2841 2843
= 756 0
+ 51 1032
+ 852 2846
+ 51 1037
+ 863 2848
= 2849 863
imp 1039 2850
imp 859 2851
= 1801 875
imp 1047 2853
imp 859 2854
all 2855
= 1806 360
imp 1056 2857
imp 880 2858
all 2859
all 2860
spec 903 1032 913
spec 2861 1 2862
spec 2856 663 2863
spec 2852 0 2864
mp 859 2865 918
mp 1036 2866 1104
= 1 2846
= 756 954
imp 2155 2869
imp 953 2870
= 756 11
imp 2155 2872
imp 958 2873
all 2874
spec 968 1 969
spec 2875 852 2876
spec 2871 2846 2877
mp 951 2878 994
= 1 1032
spec 2510 1032 2511
spec 2515 1 2516
mp 2518 2882 2524
mp 2880 2881 2883
mp 2868 2879 2884
subst 2845 2847 852 2867 2885
spec 341 1 565
subst 974 756 852 2886 2887
mp 951 1322 2888
mp 1310 2889 1027
subst 1260 1261 1152 1309 2890
subst 1260 1152 2730 2844 2891
mp 2734 2735 2892
intro 2893
mp 2720 2733 2894
mp 2694 2895 565
mp 2715 2716 2896
intro 2897
mp 2695 2711 2898
intro 2899
gen 2900
gen 2901
spec 2688 225 2902
spec 2677 116 2903
mp 2667 2904 565
mp 533 565 2905
mp 171 2663 2906
intro 2907
= 209 2668
imp 2909 83
all 2910
imp 2911 83
imp 2672 2912
= 209 2678
imp 2914 83
all 2915
imp 2916 83
imp 2682 2917
all 2918
+ 2678 0
= 2920 1
imp 2921 83
all 2922
imp 2923 83
imp 2924 83
+ 2696 0
= 2926 8
imp 2927 83
all 2928
imp 2929 83
imp 2930 83
= 10 2696
imp 2932 83
all 2933
imp 2934 83
imp 2931 2935
spec 221 2709 565
spec 2936 1 2937
= 209 2696
imp 2939 83
all 2940
imp 2941 83
imp 2930 213
imp 2942 2943
spec 2729 2709 2731
spec 2944 1 2945
= 512 2709
spec 2915 8 565
= 0 2678
refl 2709
law 2950
subst 2949 2709 661 2837 2951
mp 951 972 2888
mp 950 2953 1025
subst 851 855 661 949 2954
subst 851 661 2709 2952 2955
mp 2947 2948 2956
intro 2957
mp 2917 2946 2958
mp 2924 2959 565
mp 2715 2716 2960
intro 2961
mp 2925 2938 2962
intro 2963
gen 2964
gen 2965
spec 2919 225 2966
spec 2913 116 2967
mp 2667 2968 565
mp 502 565 2969
mp 506 2908 2970
intro 2971
mp 564 565 2972
= 116 20
= 225 0
imp 577 2975
imp 553 2976
imp 587 93
imp 553 2978
all 2979
imp 475 269
imp 110 2981
spec 194 8 565
spec 2982 0 2983
mp 97 2984 1380
spec 1426 0 1427
s 999
+ 2987 0
= 2988 999
imp 2989 83
all 2990
imp 2991 83
spec 161 5 565
+ 8 148
+ 2994 0
= 2995 999
imp 2996 83
all 2997
imp 2998 83
= 2988 2994
imp 3000 83
all 3001
imp 3002 83
s 1901
+ 3004 0
+ 20 246
= 3005 3006
imp 3007 83
all 3008
imp 3009 83
+ 3006 0
= 3011 8
imp 3012 83
all 3013
imp 3014 83
= 3005 8
imp 3016 83
all 3017
imp 3018 83
imp 3015 3019
imp 3010 3020
s 2459
+ 3022 0
= 3023 20
imp 3024 83
all 3025
imp 3026 83
= 3023 8
imp 3028 83
all 3029
imp 3030 83
imp 97 3031
imp 3027 3032
all 3033
+ 0 9
s 5
spec 114 3036 565
spec 3034 3035 3037
spec 3021 5 3038
+ 3036 8
= 3040 3035
spec 3001 8 565
+ 2987 20
= 3043 0
+ 55 660
= 0 2994
= 2994 0
+ 1033 661
+ 1032 660
= 3049 660
+ 1037 671
= 3051 671
+ 1040 676
+ 55 671
= 3053 3054
imp 3052 3055
imp 757 3056
+ 1045 684
= 3058 8
+ 1048 689
= 3060 692
imp 3059 3061
imp 757 3062
all 3063
+ 1054 699
= 3065 8
+ 1057 704
= 3067 360
imp 3066 3068
imp 770 3069
all 3070
all 3071
+ 1773 101
= 3073 8
+ 1994 777
= 3075 360
imp 3074 3076
imp 770 3077
all 3078
all 3079
all 3080
spec 793 1032 806
spec 3081 660 3082
spec 3072 54 3083
spec 3064 660 3084
spec 3057 0 3085
mp 757 3086 812
+ 1077 758
= 3088 758
imp 669 3089
imp 669 3090
= 3088 692
imp 2449 3092
imp 669 3093
all 3094
= 3088 360
imp 2449 3096
imp 697 3097
all 3098
all 3099
+ 1077 717
= 3101 360
imp 2460 3102
imp 697 3103
all 3104
all 3105
all 3106
spec 733 1 746
spec 3107 54 3108
spec 3100 54 3109
spec 3095 54 3110
spec 3091 8 3111
mp 669 3112 752
mp 669 3113 752
mp 3050 3087 3114
= 8 1114
+ 1114 0
= 2994 3117
imp 835 3118
imp 3116 3119
= 3006 11
imp 1610 3121
imp 40 3122
all 3123
spec 339 0 565
spec 338 9 3125
spec 3124 1033 3126
spec 3120 661 3127
mp 1106 3128 1142
mp 826 3129 1029
subst 3047 3048 3045 3115 3130
refl 3035
law 3132
subst 3046 3035 3045 3131 3133
+ 664 854
+ 677 864
= 3136 3054
imp 862 3137
imp 757 3138
= 2309 692
imp 871 3140
imp 757 3141
all 3142
= 2313 360
imp 883 3144
imp 770 3145
all 3146
all 3147
+ 1573 777
= 3149 360
imp 895 3150
imp 770 3151
all 3152
all 3153
all 3154
spec 793 663 806
spec 3155 853 3156
spec 3148 54 3157
spec 3143 660 3158
spec 3139 0 3159
mp 757 3160 812
mp 857 3161 948
= 3036 664
= 2987 1503
+ 1503 0
= 3043 3165
imp 269 3166
imp 3164 3167
= 3004 8
+ 3004 101
= 3170 11
imp 959 3171
imp 3169 3172
all 3173
= 3022 8
+ 3022 20
= 3176 11
imp 269 3177
imp 3175 3178
all 3179
all 3180
spec 339 3036 565
spec 3181 8 3182
spec 3174 664 3183
spec 3168 854 3184
= 2987 0
+ 54 5
+ 54 999
= 3188 0
= 5 1033
= 999 0
= 3188 954
imp 3191 3192
imp 953 3193
= 1901 0
+ 54 1901
= 3196 11
imp 3195 3197
imp 958 3198
all 3199
spec 968 5 969
spec 3200 852 3201
spec 3194 1033 3202
mp 951 3203 994
+ 2846 1033
+ 1032 1032
= 3206 1032
+ 1037 1037
= 3208 1037
+ 2848 1040
= 3210 1040
imp 3209 3211
imp 669 3212
+ 1045 1045
= 3214 8
+ 1800 1048
= 3216 692
imp 3215 3217
imp 669 3218
all 3219
+ 1054 1054
= 3221 8
+ 1805 1057
= 3223 360
imp 3222 3224
imp 697 3225
all 3226
all 3227
+ 1813 717
= 3229 360
imp 3074 3230
imp 697 3231
all 3232
all 3233
all 3234
spec 733 1032 746
spec 3235 1032 3236
spec 3228 54 3237
spec 3220 1032 3238
spec 3213 0 3239
mp 669 3240 752
+ 1077 1077
= 3242 1077
imp 859 3243
imp 859 3244
= 858 8
= 3242 875
imp 3246 3247
imp 859 3248
all 3249
= 3242 360
imp 3246 3251
imp 880 3252
all 3253
all 3254
spec 2467 1 2468
spec 3255 1 3256
spec 3250 1 3257
spec 3245 8 3258
mp 859 3259 918
mp 859 3260 918
mp 3207 3241 3261
+ 1749 0
= 999 3263
imp 93 3264
imp 2508 3265
= 1 8
= 1901 11
imp 269 3268
imp 3267 3269
all 3270
all 3271
spec 339 1 565
spec 3272 0 3273
spec 3271 2846 3274
spec 3266 1033 3275
mp 2868 3276 2884
mp 1106 3277 1142
subst 3191 3205 1033 3262 3278
mp 3190 3204 3279
subst 3189 1034 664 1105 3280
spec 341 5 565
subst 3186 3187 664 3281 3282
mp 3163 3185 3283
mp 950 3284 1025
subst 3044 3135 3045 3162 3285
subst 3044 3045 3035 3134 3286
mp 3041 3042 3287
intro 3288
mp 3003 3039 3289
= 28 1
imp 3291 83
all 3292
imp 3293 83
= 3011 999
imp 3295 83
all 3296
imp 3297 83
imp 1424 3298
imp 3294 3299
+ 333 0
= 3301 999
imp 3302 83
all 3303
imp 3304 83
imp 97 3305
imp 545 3306
all 3307
spec 133 0 565
spec 132 1 3309
spec 3308 9 3310
spec 3300 0 3311
mp 553 3312 565
mp 166 3313 565
mp 2999 3290 3314
mp 2992 2993 3315
intro 3316
mp 329 2986 3317
mp 184 2985 3318
intro 3319
intro 3320
gen 3321
gen 3322
spec 2980 116 3323
spec 2977 20 3324
mp 545 3325 565
mp 571 3326 565
mp 2974 565 3327
intro 3328
dne 3329
intro 3330
mp 571 3331 1396
mp 562 565 3332
intro 3333
imp 508 261
imp 1403 3335
imp 1406 219
imp 1412 3337
all 3338
imp 433 219
imp 106 3340
all 3341
all 3342
imp 110 83
imp 3344 310
spec 221 8 565
spec 3345 0 3346
+ 20 101
+ 3348 8
s 3349
+ 3350 0
= 3351 3349
imp 3352 83
all 3353
imp 3354 83
+ 8 20
+ 3356 0
spec 161 3357 565
+ 101 512
+ 3359 20
+ 3360 0
= 3361 3349
imp 3362 83
all 3363
imp 3364 83
= 3351 3360
imp 3366 83
all 3367
imp 3368 83
+ 101 116
+ 3370 20
s 3371
+ 3372 0
+ 116 593
+ 3374 101
= 3373 3375
imp 3376 83
all 3377
imp 3378 83
+ 3375 0
= 3380 8
imp 3381 83
all 3382
imp 3383 83
= 3373 8
imp 3385 83
all 3386
imp 3387 83
imp 3384 3388
imp 3379 3389
+ 116 225
+ 3391 101
s 3392
+ 3393 0
= 3394 20
imp 3395 83
all 3396
imp 3397 83
= 3394 8
imp 3399 83
all 3400
imp 3401 83
imp 97 3402
imp 3398 3403
all 3404
+ 20 209
+ 3406 8
s 3357
spec 114 3408 565
spec 3405 3407 3409
spec 3390 3357 3410
+ 3408 1
= 3412 3407
spec 3367 1 565
+ 3350 1
= 3415 0
= 0 3360
= 3360 0
+ 1502 1943
+ 827 1114
= 3420 2181
+ 1508 1947
= 3422 2186
+ 1513 1950
= 3424 2189
imp 3423 3425
imp 757 3426
+ 1520 1955
= 3428 8
+ 1524 1958
= 3430 692
imp 3429 3431
imp 757 3432
all 3433
+ 1531 1964
= 3435 8
+ 1535 1967
= 3437 360
imp 3436 3438
imp 770 3439
all 3440
all 3441
spec 1555 1114 1556
spec 3442 54 3443
spec 3434 2181 3444
spec 3427 0 3445
mp 757 3446 812
+ 671 1037
= 3448 671
+ 684 1045
= 3450 684
+ 689 1048
= 3452 2219
imp 3451 3453
imp 669 3454
+ 699 1054
= 3456 8
+ 704 1057
= 3458 692
imp 3457 3459
imp 669 3460
all 3461
+ 713 1773
= 3463 8
+ 716 1994
= 3465 360
imp 3464 3466
imp 697 3467
all 3468
all 3469
spec 1589 1037 1590
spec 3470 54 3471
spec 3462 671 3472
spec 3455 8 3473
mp 669 3474 752
+ 758 1077
= 3476 758
imp 757 3477
imp 757 3478
= 3476 692
imp 925 3480
imp 757 3481
all 3482
= 3476 360
imp 925 3484
imp 770 3485
all 3486
all 3487
spec 784 1 807
spec 3488 54 3489
spec 3483 54 3490
spec 3479 20 3491
mp 757 3492 812
mp 757 3493 812
mp 3449 3475 3494
mp 3421 3447 3495
= 3406 1502
= 3359 1603
= 3360 1605
imp 269 3499
imp 3498 3500
= 3374 8
= 3375 11
imp 959 3503
imp 3502 3504
all 3505
+ 225 611
= 3507 8
+ 3507 20
= 3509 11
imp 269 3510
imp 3508 3511
all 3512
all 3513
spec 339 3406 565
spec 3514 8 3515
spec 3506 1502 3516
spec 3501 1943 3517
= 3359 0
+ 1629 1628
+ 996 952
= 3521 827
+ 1634 1633
= 3523 1508
+ 1638 1637
= 3525 1513
imp 3524 3526
imp 669 3527
+ 1644 1643
= 3529 8
+ 1648 1647
= 3531 692
imp 3530 3532
imp 669 3533
all 3534
+ 1656 1654
= 3536 8
+ 1660 1659
= 3538 360
imp 3537 3539
imp 697 3540
all 3541
all 3542
+ 1543 1
+ 892 3544
+ 3545 101
= 3546 8
+ 51 3545
+ 3548 717
= 3549 360
imp 3547 3550
imp 697 3551
all 3552
all 3553
all 3554
spec 733 996 746
spec 3555 952 3556
spec 3543 54 3557
spec 3535 827 3558
spec 3528 0 3559
mp 669 3560 752
= 2765 684
= 2767 689
imp 3562 3563
imp 859 3564
= 2774 875
imp 2773 3566
imp 859 3567
all 3568
+ 1655 893
= 3570 8
+ 1696 896
= 3572 360
imp 3571 3573
imp 880 3574
all 3575
all 3576
+ 3544 101
= 3578 8
+ 51 3544
+ 3580 777
= 3581 360
imp 3579 3582
imp 880 3583
all 3584
all 3585
all 3586
spec 911 860 912
spec 3587 672 3588
spec 3577 1 3589
spec 3569 671 3590
spec 3565 8 3591
mp 859 3592 918
spec 2798 20 2818
mp 757 3594 812
mp 669 3595 752
mp 2760 3593 3596
mp 3522 3561 3597
= 101 1898
+ 1898 0
= 3359 3600
imp 1031 3601
imp 3599 3602
= 3374 11
imp 851 3604
imp 2487 3605
all 3606
= 225 8
+ 225 20
= 3609 11
imp 269 3610
imp 3608 3611
all 3612
all 3613
spec 339 20 565
spec 3614 209 3615
spec 3607 1629 3616
spec 3603 1628 3617
mp 1724 3618 1939
mp 2477 3619 1895
subst 3519 3520 1502 3598 3620
mp 3497 3518 3621
mp 2016 3622 2051
subst 3418 3419 2182 3496 3623
refl 3407
law 3625
subst 3417 3407 2182 3624 3626
+ 2182 2060
+ 2181 1749
= 3629 2181
+ 2186 1754
= 3631 2186
+ 2189 2066
= 3633 2189
imp 3632 3634
imp 757 3635
+ 2194 1763
= 3637 8
+ 2197 2075
= 3639 692
imp 3638 3640
imp 757 3641
all 3642
+ 2203 1774
= 3644 8
+ 2206 2085
= 3646 360
imp 3645 3647
imp 770 3648
all 3649
all 3650
+ 712 1544
+ 3652 101
= 3653 8
+ 55 3652
+ 3655 777
= 3656 360
imp 3654 3657
imp 770 3658
all 3659
all 3660
all 3661
spec 793 2181 806
spec 3662 1749 3663
spec 3651 54 3664
spec 3643 2181 3665
spec 3636 0 3666
mp 757 3667 812
+ 2219 1800
= 3669 2219
imp 3451 3670
imp 757 3671
+ 2224 1805
= 3673 692
imp 3457 3674
imp 757 3675
all 3676
+ 2232 1813
= 3678 360
imp 3464 3679
imp 770 3680
all 3681
all 3682
+ 55 1544
+ 3684 777
= 3685 360
imp 1581 3686
imp 770 3687
all 3688
all 3689
all 3690
spec 793 671 806
spec 3691 1037 3692
spec 3683 54 3693
spec 3677 671 3694
spec 3672 8 3695
mp 757 3696 812
mp 3449 3697 3494
mp 3630 3668 3698
= 3408 2182
+ 654 2186
= 3350 3701
+ 3701 0
= 3415 3703
imp 2155 3704
imp 3702 3705
= 3372 8
+ 3372 1
= 3708 11
imp 2155 3709
imp 3707 3710
all 3711
= 3393 8
+ 3393 20
= 3714 11
imp 269 3715
imp 3713 3716
all 3717
all 3718
spec 339 3408 565
spec 3719 1 3720
spec 3712 2182 3721
spec 3706 2060 3722
= 3350 0
+ 54 3357
+ 54 3349
= 3726 0
+ 654 860
+ 55 3728
+ 1748 3729
+ 952 3728
= 3731 2181
+ 670 869
+ 1633 3733
= 3734 2186
+ 55 3733
+ 1757 3736
= 3737 2189
imp 3735 3738
imp 669 3739
+ 683 881
+ 1643 3741
= 3742 8
+ 55 3741
+ 1766 3744
= 3745 692
imp 3743 3746
imp 669 3747
all 3748
+ 698 1655
+ 1654 3750
= 3751 8
+ 55 3750
+ 1777 3753
= 3754 360
imp 3752 3755
imp 697 3756
all 3757
all 3758
spec 1792 3728 1793
spec 3759 54 3760
spec 3749 2181 3761
spec 3740 0 3762
mp 669 3763 752
+ 55 869
+ 872 3765
= 3766 2219
imp 1686 3767
imp 669 3768
+ 55 881
+ 884 3770
= 3771 692
imp 883 3772
imp 669 3773
all 3774
+ 55 1655
+ 896 3776
= 3777 360
imp 1695 3778
imp 697 3779
all 3780
all 3781
spec 2007 860 2008
spec 3782 54 3783
spec 3775 671 3784
spec 3769 8 3785
mp 669 3786 752
mp 862 3787 1721
mp 3732 3764 3788
= 3357 3729
= 3349 0
= 3726 1834
imp 3791 3792
imp 1833 3793
= 3371 0
+ 54 3371
= 3796 11
imp 3795 3797
imp 958 3798
all 3799
spec 968 3357 969
spec 3800 1748 3801
spec 3794 3729 3802
mp 1831 3803 1854
+ 51 3728
+ 3805 1750
+ 3728 1749
= 3807 3728
+ 3733 1754
= 3809 3733
+ 51 3733
+ 3811 1758
= 3812 3736
imp 3810 3813
imp 669 3814
+ 3741 1763
= 3816 8
+ 51 3741
+ 3818 1767
= 3819 692
imp 3817 3820
imp 669 3821
all 3822
+ 3750 1774
= 3824 8
+ 51 3750
+ 3826 1778
= 3827 360
imp 3825 3828
imp 697 3829
all 3830
all 3831
+ 712 3544
+ 3833 101
= 3834 8
+ 51 3833
+ 3836 717
= 3837 360
imp 3835 3838
imp 697 3839
all 3840
all 3841
all 3842
spec 733 3728 746
spec 3843 1749 3844
spec 3832 54 3845
spec 3823 3728 3846
spec 3815 0 3847
mp 669 3848 752
+ 860 1037
= 3850 860
+ 869 1045
= 3852 869
+ 3765 1800
= 3854 3765
imp 3853 3855
imp 757 3856
+ 881 1054
= 3858 8
+ 3770 1805
= 3860 692
imp 3859 3861
imp 757 3862
all 3863
+ 1655 1773
= 3865 8
+ 3776 1813
= 3867 360
imp 3866 3868
imp 770 3869
all 3870
all 3871
+ 55 3544
+ 3873 777
= 3874 360
imp 3579 3875
imp 770 3876
all 3877
all 3878
all 3879
spec 793 860 806
spec 3880 1037 3881
spec 3872 54 3882
spec 3864 860 3883
spec 3857 8 3884
mp 757 3885 812
+ 920 1077
= 3887 920
imp 859 3888
imp 757 3889
= 3887 692
imp 3246 3891
imp 757 3892
all 3893
= 3887 360
imp 3246 3895
imp 770 3896
all 3897
all 3898
spec 2814 1 2815
spec 3899 54 3900
spec 3894 1 3901
spec 3890 20 3902
mp 757 3903 812
mp 859 3904 918
mp 3851 3886 3905
mp 3808 3849 3906
= 3356 3805
+ 662 3733
= 3348 3909
+ 3909 0
= 3349 3911
imp 93 3912
imp 3910 3913
= 3370 8
= 3371 11
imp 269 3916
imp 3915 3917
all 3918
= 3391 8
+ 3391 20
= 3921 11
imp 269 3922
imp 3920 3923
all 3924
all 3925
spec 339 3356 565
spec 3926 0 3927
spec 3919 3805 3928
spec 3914 1750 3929
= 3348 0
+ 1943 1629
+ 1114 996
= 3933 3728
+ 1947 1634
= 3935 3733
+ 1950 1638
= 3937 3811
imp 3936 3938
imp 859 3939
+ 1955 1644
= 3941 8
+ 1958 1648
= 3943 875
imp 3942 3944
imp 859 3945
all 3946
+ 1964 1656
= 3948 8
+ 1967 1660
= 3950 360
imp 3949 3951
imp 880 3952
all 3953
all 3954
+ 2392 777
= 3956 360
imp 2391 3957
imp 880 3958
all 3959
all 3960
all 3961
spec 911 1114 912
spec 3962 996 3963
spec 3955 1 3964
spec 3947 3728 3965
spec 3940 0 3966
mp 859 3967 918
+ 1037 860
= 3969 860
+ 1045 869
= 3971 869
+ 1048 873
= 3973 3765
imp 3972 3974
imp 757 3975
+ 1054 881
= 3977 8
+ 1057 885
= 3979 692
imp 3978 3980
imp 757 3981
all 3982
+ 1773 1655
= 3984 8
+ 1994 1696
= 3986 360
imp 3985 3987
imp 770 3988
all 3989
all 3990
spec 2438 860 2439
spec 3991 54 3992
spec 3983 860 3993
spec 3976 8 3994
mp 757 3995 812
+ 1077 920
= 3997 920
imp 859 3998
imp 669 3999
= 3997 692
imp 3246 4001
imp 669 4002
all 4003
= 3997 360
imp 3246 4005
imp 697 4006
all 4007
all 4008
spec 3107 1 3108
spec 4009 54 4010
spec 4004 1 4011
spec 4000 20 4012
mp 669 4013 752
mp 859 4014 918
mp 3970 3996 4015
mp 3934 3968 4016
= 3348 2479
imp 959 4018
imp 2478 4019
= 3370 11
imp 1733 4021
imp 268 4022
all 4023
spec 2492 20 2493
spec 4024 1943 4025
spec 4020 1629 4026
mp 2016 4027 2051
mp 1724 4028 1939
subst 3931 3932 3805 4017 4029
mp 3908 3930 4030
mp 1830 4031 1893
subst 3791 3806 3729 3907 4032
mp 3790 3804 4033
subst 3727 3730 2182 3789 4034
spec 341 3357 565
subst 3724 3725 2182 4035 4036
mp 3700 3723 4037
mp 2151 4038 2527
subst 3416 3628 2182 3699 4039
subst 3416 2182 3407 3627 4040
mp 3413 3414 4041
intro 4042
mp 3369 3411 4043
+ 3359 0
= 4045 3348
imp 4046 83
all 4047
imp 4048 83
+ 3374 0
= 4050 3370
imp 4051 83
all 4052
imp 4053 83
+ 3370 8
= 3380 4055
imp 4056 83
all 4057
imp 4058 83
imp 110 4059
imp 4054 4060
+ 3507 0
= 4062 3391
imp 4063 83
all 4064
imp 4065 83
+ 3509 0
+ 3391 8
= 4067 4068
imp 4069 83
all 4070
imp 4071 83
imp 97 4072
imp 4066 4073
all 4074
+ 350 630
+ 4076 0
= 4077 101
imp 4078 83
all 4079
imp 4080 83
+ 4076 20
+ 4082 0
= 4083 124
imp 4084 83
all 4085
imp 4086 83
imp 97 4087
imp 4081 4088
all 4089
all 4090
spec 133 3406 565
spec 4091 3356 4092
spec 4075 8 4093
spec 4061 0 4094
+ 512 0
= 4096 101
imp 4097 83
all 4098
imp 4099 83
+ 593 0
= 4101 8
imp 4102 83
all 4103
imp 4104 83
= 4050 124
imp 4106 83
all 4107
imp 4108 83
imp 4105 4109
imp 121 4110
+ 3609 0
= 4112 2604
imp 4113 83
all 4114
imp 4115 83
imp 97 4116
imp 558 4117
all 4118
= 578 101
imp 4120 83
all 4121
imp 4122 83
+ 350 20
+ 4124 0
= 4125 124
imp 4126 83
all 4127
imp 4128 83
imp 97 4129
imp 4123 4130
all 4131
all 4132
spec 133 20 565
spec 4133 8 4134
spec 4119 209 4135
spec 4111 20 4136
mp 106 4137 565
imp 1031 4105
spec 99 209 565
spec 4139 20 4140
mp 433 4141 565
mp 4100 4138 4142
mp 4049 4095 4143
mp 97 4144 565
mp 3365 4044 4145
mp 3355 3358 4146
intro 4147
mp 180 3347 4148
intro 4149
intro 4150
gen 4151
gen 4152
gen 4153
spec 3343 116 4154
spec 3339 101 4155
spec 3336 8 4156
mp 558 4157 565
mp 513 4158 565
intro 4159
mp 513 4160 2656
mp 562 565 4161
intro 4162
mp 566 3334 4163
intro 4164
dne 4165
intro 4166
mp 171 4167 2906
intro 4168
mp 506 4169 2970
intro 4170
mp 563 2973 4171
intro 4172
intro 4173
= 526 1
imp 4175 2518
* 498 0
+ 4177 1
= 4178 1
imp 4179 83
all 4180
imp 4181 83
imp 4182 83
imp 502 4183
imp 4184 83
imp 502 4185
imp 4186 83
imp 4176 4187
imp 4188 83
imp 4175 281
+ 4177 101
= 4191 1
imp 4192 83
all 4193
imp 4194 83
imp 4195 83
imp 506 4196
imp 4197 83
imp 502 4198
imp 4199 83
imp 4190 4200
imp 4201 83
= 498 1
= 101 1
imp 4203 4204
= 224 2668
imp 4206 83
all 4207
imp 4208 83
* 2668 0
+ 4210 116
= 4211 1
imp 4212 83
all 4213
imp 4214 83
imp 4215 83
imp 4209 4216
imp 4217 83
imp 2912 4218
imp 4219 83
imp 4205 4220
imp 4221 83
imp 4203 171
+ 4210 8
= 4224 1
imp 4225 83
all 4226
imp 4227 83
imp 4228 83
imp 2672 4229
imp 4230 83
imp 2912 4231
imp 4232 83
imp 4223 4233
imp 4234 83
imp 4235 959
imp 4222 4236
= 2668 1
imp 4238 408
v n8
+ 4240 54
= 209 4241
imp 4242 83
all 4243
imp 4244 83
= 149 4241
imp 4246 83
all 4247
imp 4248 83
* 4241 0
+ 4250 20
= 4251 1
imp 4252 83
all 4253
imp 4254 83
imp 4255 83
imp 4249 4256
imp 4257 83
imp 4245 4258
imp 4259 83
imp 4239 4260
imp 4261 83
imp 4238 171
= 10 4241
imp 4264 83
all 4265
imp 4266 83
+ 4250 8
= 4268 1
imp 4269 83
all 4270
imp 4271 83
imp 4272 83
imp 4267 4273
imp 4274 83
imp 4245 4275
imp 4276 83
imp 4263 4277
imp 4278 83
imp 4279 93
imp 4262 4280
all 4281
= 293 1
imp 4283 83
all 4284
imp 4285 83
imp 4286 83
imp 291 4287
imp 4288 83
imp 287 4289
imp 4290 83
imp 409 4291
imp 4292 83
imp 281 171
= 311 1
imp 4295 83
all 4296
imp 4297 83
imp 4298 83
imp 310 4299
imp 4300 83
imp 287 4301
imp 4302 83
imp 4294 4303
imp 4304 83
imp 4305 93
imp 4293 4306
all 4307
all 4308
spec 327 1 565
spec 4309 526 4310
spec 4282 20 4311
spec 4237 1 4312
mp 4202 4313 565
intro 2524
mp 4176 565 4315
mp 502 565 565
* 526 1
+ 4318 1
= 4319 1
spec 4180 1 565
* 498 1
+ 4322 1
= 4323 0
= 4323 2
= 4322 0
* 794 1
mul0 794
law 4328
* 0 1
= 4322 4330
+ 0 350
= 578 4332
spec 18 225 565
spec 4333 54 4334
refl 4318
law 4336
subst 4331 526 794 4335 4337
subst 4326 4327 1 4329 4338
refl 4319
law 4340
subst 4325 4318 1 4339 4341
subst 4324 858 1 1124 4342
mp 4320 4321 4343
intro 4344
mp 4182 4317 4345
intro 4346
intro 4347
mp 4186 4316 4348
intro 4349
mp 4189 4314 4350
intro 4351
mp 554 4174 4352
intro 4353
imp 4235 171
spec 496 526 565
spec 4355 20 4356
mp 4202 4357 565
mp 281 4354 4358
intro 4359
imp 534 83
imp 529 4361
imp 4362 83
+ 2668 0
= 4364 1
imp 4365 83
all 4366
imp 4367 83
imp 4368 522
imp 2676 171
imp 4370 83
imp 4369 4371
imp 4372 83
imp 4373 553
imp 3294 550
= 5 20
imp 4376 83
all 4377
imp 4378 83
imp 4379 171
imp 4380 83
imp 4375 4381
imp 4382 83
imp 4383 553
all 4384
spec 482 1 565
spec 4385 526 4386
spec 4374 0 4387
mp 4363 4388 565
mp 553 4360 4389
intro 4390
imp 520 83
imp 514 4392
imp 4393 83
imp 1406 83
all 4395
imp 4396 83
imp 4397 508
= 578 54
imp 4399 83
all 4400
imp 4401 83
imp 4402 171
imp 4403 83
imp 4398 4404
imp 4405 83
= 11 350
imp 4407 83
all 4408
imp 4409 83
imp 4406 4410
= 28 1407
imp 4412 83
all 4413
imp 4414 83
imp 4415 4407
imp 1412 171
imp 4417 83
imp 4416 4418
imp 4419 83
= 11 1407
imp 4421 83
all 4422
imp 4423 83
imp 4420 4424
all 4425
spec 482 116 565
spec 4426 54 4427
spec 4411 8 4428
mp 4394 4429 565
mp 549 4391 4430
intro 4431
imp 4235 553
imp 494 553
all 4434
spec 478 1 565
spec 4435 526 4436
spec 4433 20 4437
mp 4202 4438 565
mp 545 4432 4439
intro 4440
imp 4175 171
= 10 498
imp 4443 83
all 4444
imp 4445 83
+ 4177 8
= 4447 1
imp 4448 83
all 4449
imp 4450 83
imp 4451 83
imp 4446 4452
imp 4453 83
imp 502 4454
imp 4455 83
imp 4442 4456
imp 4457 83
spec 4237 0 4312
mp 4202 4459 565
imp 522 171
+ 2709 0
= 4462 1
imp 4463 171
all 4464
spec 194 0 565
spec 193 1 4466
imp 1388 553
spec 331 1 565
spec 4468 0 4469
+ 2678 8
+ 4471 0
= 4472 1
imp 4473 83
all 4474
imp 4475 83
= 209 4471
imp 4477 83
all 4478
imp 4479 83
+ 2696 20
= 209 4481
imp 4482 83
all 4483
imp 4484 83
+ 4481 0
= 4486 8
imp 4487 83
all 4488
imp 4489 83
imp 4490 213
imp 4485 4491
spec 2729 4462 2731
spec 4492 1 4493
+ 54 16
= 4495 4462
spec 4478 16 565
+ 54 3356
= 4498 0
= 0 4471
= 4471 0
+ 661 1033
+ 660 1032
= 4503 660
+ 676 1040
= 4505 3054
imp 3449 4506
imp 669 4507
= 3450 8
= 3452 692
imp 4509 4510
imp 669 4511
all 4512
= 3458 360
imp 3457 4514
imp 697 4515
all 4516
all 4517
spec 724 1032 747
spec 4518 54 4519
spec 4513 660 4520
spec 4508 0 4521
mp 669 4522 752
spec 3479 8 3491
mp 757 4524 812
mp 757 4525 812
mp 4504 4523 4526
= 2678 827
= 4471 830
imp 93 4529
imp 4528 4530
= 2696 8
= 4481 11
imp 269 4533
imp 4532 4534
all 4535
+ 116 54
= 4537 8
+ 4537 20
= 4539 11
imp 269 4540
imp 4538 4541
all 4542
all 4543
spec 339 2709 565
spec 4544 0 4545
spec 4536 661 4546
spec 4531 1033 4547
mp 2741 4548 2837
mp 1106 4549 1142
subst 4501 4502 3045 4527 4550
refl 4462
law 4552
subst 4500 4462 3045 4551 4553
+ 55 853
+ 852 4555
+ 55 860
+ 863 4557
= 4558 3054
imp 862 4559
imp 669 4560
= 3766 692
imp 871 4562
imp 669 4563
all 4564
= 3771 360
imp 883 4566
imp 697 4567
all 4568
all 4569
spec 1070 853 1071
spec 4570 54 4571
spec 4565 660 4572
spec 4561 0 4573
mp 669 4574 752
mp 857 4575 948
= 16 4555
= 3356 0
= 4498 954
imp 4578 4579
imp 953 4580
+ 54 3348
= 4582 11
imp 3931 4583
imp 958 4584
all 4585
spec 968 16 969
spec 4586 852 4587
spec 4581 4555 4588
mp 951 4589 2888
+ 1033 854
+ 1032 853
= 4592 853
+ 1040 864
= 4594 4557
imp 3970 4595
imp 757 4596
= 3971 8
= 3973 692
imp 4598 4599
imp 757 4600
all 4601
= 3979 360
imp 3978 4603
imp 770 4604
all 4605
all 4606
spec 3081 853 3082
spec 4607 54 4608
spec 4602 853 4609
spec 4597 0 4610
mp 757 4611 812
spec 4000 8 4012
mp 669 4613 752
mp 859 4614 918
mp 4593 4612 4615
= 3356 3117
imp 269 4617
imp 3116 4618
= 3348 11
imp 959 4620
imp 40 4621
all 4622
spec 338 8 3125
spec 4623 1033 4624
spec 4619 854 4625
mp 1106 4626 1142
mp 950 4627 1025
subst 4578 4591 4555 4616 4628
mp 4577 4590 4629
subst 4499 4556 3045 4576 4630
subst 4499 3045 4462 4554 4631
mp 4496 4497 4632
intro 4633
mp 4480 4494 4634
imp 4501 4490
spec 99 4462 565
spec 4636 1 4637
mp 4463 4638 565
mp 4476 4635 4639
mp 2715 2716 4640
intro 4641
mp 1388 4470 4642
mp 553 4467 4643
= 10 1
imp 4645 83
all 4646
imp 4647 83
imp 4648 83
spec 330 1 591
mp 4649 4650 4642
mp 91 4644 4651
intro 4652
gen 4653
gen 4654
spec 4465 225 4655
spec 4461 0 4656
mp 528 4657 565
intro 4658
mp 4442 565 4659
imp 522 2672
imp 4463 2682
all 4662
= 2920 8
imp 4664 83
all 4665
imp 4666 83
imp 4667 83
spec 2936 0 2937
mp 4668 4669 4642
intro 4670
gen 4671
gen 4672
spec 4663 225 4673
spec 4661 0 4674
mp 528 4675 565
mp 4446 565 4676
* 526 54
+ 4678 0
= 4679 1
spec 4449 54 565
* 498 54
+ 4682 0
= 4683 1
imp 522 4684
* 2709 54
+ 4686 0
= 4687 1
imp 4463 4688
all 4689
* 2678 54
+ 4691 8
= 5 4692
imp 4693 83
all 4694
imp 4695 83
+ 4692 0
= 4697 1
imp 4698 83
all 4699
imp 4700 83
* 2696 54
+ 4702 20
+ 4703 0
= 4704 8
imp 4705 83
all 4706
imp 4707 83
= 11 4703
imp 4709 83
all 4710
imp 4711 83
= 4692 0
imp 4712 4713
imp 4708 4714
spec 194 4687 565
spec 4715 1 4716
= 209 4692
imp 4718 83
all 4719
imp 4720 83
imp 4721 83
spec 4468 4687 4469
mp 4722 4723 4642
mp 4701 4717 4724
s 4692
+ 4726 0
= 4727 1
imp 4728 83
all 4729
imp 4730 83
imp 4731 83
s 4703
+ 4733 0
= 4734 8
imp 4735 83
all 4736
imp 4737 83
imp 4738 83
imp 4739 4712
spec 331 4687 565
spec 4740 1 4741
mp 4732 4742 4642
mp 4696 4725 4743
intro 4744
gen 4745
gen 4746
spec 4690 225 4747
spec 4685 0 4748
mp 528 4749 565
mp 4680 4681 4750
intro 4751
mp 4451 4677 4752
intro 4753
intro 4754
mp 4455 4660 4755
intro 4756
mp 4458 4460 4757
intro 4758
imp 4373 4369
imp 4383 4375
all 4761
spec 207 1 565
spec 4762 526 4763
spec 4760 0 4764
mp 4363 4765 565
mp 525 4766 565
mp 528 4759 4767
intro 4768
intro 4769
mp 541 4441 4770
intro 4771
mp 534 565 565
intro 4773
intro 4774
mp 4362 565 4775
intro 4776
dne 4777
mp 534 4772 4778
intro 4779
mp 529 565 565
intro 4781
intro 4782
mp 4362 565 4783
intro 4784
dne 4785
mp 529 4780 4786
intro 4787
mp 520 565 565
intro 4789
intro 4790
mp 4393 565 4791
intro 4792
dne 4793
mp 520 4788 4794
intro 4795
mp 514 565 565
intro 4797
intro 4798
mp 4393 565 4799
intro 4800
dne 4801
mp 514 4796 4802
intro 4803
mp 4199 565 565
intro 4805
intro 4806
mp 4201 565 4807
intro 4808
dne 4809
mp 502 4810 565
mp 506 565 565
intro 4812
intro 4813
mp 4197 4811 4814
intro 4815
dne 4816
intro 4817
mp 507 4804 4818
intro 4819
intro 4820
intro 4821
intro 4822
intro 4823
intro 4824
gen 4825
gen 4826
gen 4827
gen 4828
gen 4829
gen 4830
intro 4831
imp 408 2518
+ 70 1
= 4834 1
imp 4835 83
all 4836
imp 4837 83
imp 4838 83
imp 436 4839
imp 4840 83
imp 436 4841
imp 4842 83
imp 4833 4843
imp 4844 83
imp 4204 408
= 209 116
imp 4847 83
all 4848
imp 4849 83
* 116 0
+ 4851 20
= 4852 1
imp 4853 83
all 4854
imp 4855 83
imp 4856 83
imp 562 4857
imp 4858 83
imp 4850 4859
imp 4860 83
imp 4846 4861
imp 4862 83
imp 4204 171
+ 4851 8
= 4865 1
imp 4866 83
all 4867
imp 4868 83
imp 4869 83
imp 413 4870
imp 4871 83
imp 4850 4872
imp 4873 83
imp 4864 4874
imp 4875 83
imp 4876 93
imp 4863 4877
all 4878
spec 4309 8 4310
spec 4879 0 4880
spec 4307 1 4881
mp 494 4882 565
mp 4833 565 4315
mp 436 565 565
* 8 1
+ 4886 1
= 4887 1
spec 4836 1 565
* 20 1
+ 4890 1
= 4891 0
= 4891 2
mul0 8
law 4894
refl 4887
law 4896
subst 4893 4886 1 4895 4897
subst 4892 858 1 1124 4898
mp 4888 4889 4899
intro 4900
mp 4838 4885 4901
intro 4902
intro 4903
mp 4842 4884 4904
intro 4905
mp 4845 4883 4906
intro 4907
gen 4908
gen 4909
mp 497 4832 4910
intro 4911
imp 106 83
= 16 20
spec 473 8 565
mp 200 565 565
intro 4916
intro 4917
mp 203 565 4918
intro 4919
dne 4920
imp 2592 83
= 11 116
imp 4923 83
all 4924
imp 4925 83
imp 4922 4926
spec 186 20 565
spec 4927 8 4928
mp 4913 4929 565
mp 199 4921 4930
spec 18 0 565
spec 17 8 4932
subst 4578 11 20 4931 4933
mp 4914 4915 4934
intro 4935
mp 475 565 4936
intro 4937
= 0 8
mp 201 565 565
intro 4940
intro 4941
mp 203 565 4942
intro 4943
dne 4944
mp 106 4945 565
refl 0
law 4947
subst 4939 0 1 4946 4948
spec 91 20 565
subst 4926 1 0 4949 4950
mp 475 565 4951
intro 4952
mp 4913 4938 4953
intro 4954
dne 4955
intro 4956
gen 4957
gen 4958
gen 4959
mp 483 4912 4960
intro 4961
+ 137 0
= 4963 116
imp 4964 83
imp 413 4965
imp 4966 83
imp 4967 83
all 4968
imp 4969 83
imp 287 4970
imp 4971 83
imp 4294 4972
imp 4973 83
imp 4974 83
all 4975
= 394 225
imp 4977 83
imp 310 4978
imp 4979 83
imp 4980 83
all 4981
imp 4982 83
imp 436 4983
imp 4984 83
imp 432 4985
imp 4986 83
imp 4987 83
all 4988
imp 4989 83
spec 444 20 565
spec 4990 8 4991
= 28 116
imp 4993 83
all 4994
imp 4995 83
+ 8 70
= 4997 101
spec 4994 70 565
+ 20 137
= 5000 0
= 136 225
imp 5002 83
imp 261 5003
imp 5004 83
imp 5005 83
all 5006
imp 5007 83
imp 4850 5008
imp 5009 83
imp 4846 5010
imp 5011 83
= 0 116
imp 4204 5013
= 4865 225
imp 5015 83
all 5016
imp 5017 83
imp 5018 83
imp 413 5019
imp 5020 83
imp 4850 5021
imp 5022 83
imp 5014 5023
imp 5024 83
imp 5025 4964
imp 5012 5026
= 116 1
imp 5028 408
= 10 350
imp 5030 83
all 5031
imp 5032 83
* 225 20
+ 5034 0
= 5035 350
imp 5036 83
imp 5033 5037
imp 5038 83
imp 5039 83
all 5040
imp 5041 83
imp 511 5042
imp 5043 83
imp 5029 5044
imp 5045 83
= 0 225
imp 5028 5047
+ 357 8
= 5049 350
imp 5050 83
all 5051
imp 5052 83
imp 5053 83
imp 261 5054
imp 5055 83
imp 511 5056
imp 5057 83
imp 5048 5058
imp 5059 83
imp 5060 264
imp 5046 5061
all 5062
= 415 1407
imp 5064 83
imp 413 5065
imp 5066 83
imp 5067 83
all 5068
imp 5069 83
imp 287 5070
imp 5071 83
imp 409 5072
imp 5073 83
= 0 350
imp 281 5075
= 311 1407
imp 5077 83
all 5078
imp 5079 83
imp 5080 83
imp 310 5081
imp 5082 83
imp 287 5083
imp 5084 83
imp 5076 5085
imp 5086 83
= 394 350
imp 5087 5088
imp 5074 5089
all 5090
all 5091
spec 457 101 565
spec 5092 20 5093
spec 5063 0 5094
spec 5027 8 5095
mp 4974 5096 565
mp 304 5097 565
* 0 20
+ 5099 8
+ 137 20
= 0 5101
= 5101 45
* 0 101
= 292 5104
spec 66 20 565
spec 5105 0 5106
refl 360
law 5108
subst 5103 70 5099 5107 5109
subst 5102 360 5100 5110 5109
+ 8 5099
= 28 45
spec 18 8 565
spec 5113 5099 5114
= 5000 28
refl 4997
law 5117
subst 5116 70 5099 5107 5118
subst 5001 5112 5100 5115 5119
subst 5001 5100 360 5111 5120
subst 5001 360 101 5098 5121
mp 4998 4999 5122
intro 5123
mp 4996 565 5124
intro 5125
gen 5126
mp 4976 4992 5127
intro 5128
dne 5129
intro 5130
gen 5131
gen 5132
gen 5133
mp 479 4962 5134
intro 5135
imp 281 83
imp 4204 281
+ 252 0
= 5139 225
imp 5140 83
imp 261 5141
imp 5142 83
imp 5143 83
all 5144
imp 5145 83
imp 4850 5146
imp 5147 83
imp 5138 5148
imp 5149 83
imp 5025 419
imp 5150 5151
imp 4850 5152
imp 5060 267
imp 5046 5154
imp 511 5155
all 5156
imp 5088 83
imp 310 5158
imp 5159 83
imp 5087 5160
imp 5074 5161
imp 287 5162
all 5163
all 5164
spec 451 101 565
spec 5165 20 5166
spec 5157 8 5167
spec 5153 0 5168
= 1 20
imp 5170 83
= 5 101
imp 5172 83
all 5173
imp 5174 83
imp 2155 83
imp 5176 213
imp 91 5177
spec 190 1 565
spec 5178 20 5179
mp 5175 5180 4950
subst 171 1 20 565 2524
mp 281 565 5182
intro 5183
mp 5171 5181 5184
mp 287 5169 5185
mp 426 5186 565
mp 322 5187 565
mp 395 565 565
intro 5189
intro 5190
mp 397 5188 5191
intro 5192
dne 5193
mp 395 565 5194
intro 5195
+ 414 8
= 5197 0
mp 306 565 565
intro 5199
intro 5200
mp 321 565 5201
intro 5202
dne 5203
mp 281 5204 565
spec 6 0 565
= 5197 16
= 414 0
= 414 5099
refl 69
law 5210
subst 5209 20 1 565 5211
subst 5208 662 1 1126 5212
refl 394
law 5214
subst 5207 69 1 5213 5215
subst 5198 5 0 5206 5216
subst 5198 0 101 5205 5217
mp 395 565 5218
intro 5219
mp 5137 5196 5220
intro 5221
dne 5222
intro 5223
intro 5224
gen 5225
gen 5226
gen 5227
gen 5228
mp 458 5136 5229
intro 5230
mp 423 565 565
intro 5232
intro 5233
mp 425 565 5234
intro 5235
dne 5236
mp 287 5237 565
= 5197 116
imp 5239 83
imp 562 5240
imp 5241 83
= 4852 225
imp 5243 83
all 5244
imp 5245 83
imp 5246 83
imp 562 5247
imp 5248 83
imp 251 5244
imp 5250 83
* 225 116
+ 5252 0
= 5253 350
imp 5254 83
imp 5033 5255
imp 5256 83
= 8 20
imp 5258 83
imp 959 5259
= 149 225
imp 5261 83
all 5262
imp 5263 83
+ 252 8
= 5265 225
imp 5266 83
imp 5264 5267
imp 5268 83
= 247 350
imp 5270 83
all 5271
imp 5272 83
+ 5252 20
= 5274 350
imp 5275 83
imp 5273 5276
imp 5277 83
* 225 8
+ 5279 0
= 5280 350
imp 5281 83
imp 5033 5282
imp 5283 83
imp 2487 270
imp 5285 83
imp 5284 5286
imp 5278 5287
= 224 1407
imp 5289 83
all 5290
imp 5291 83
* 350 225
+ 5293 101
= 5294 1407
imp 5295 83
imp 5292 5296
imp 5297 83
= 10 1407
imp 5299 83
all 5300
imp 5301 83
* 350 8
+ 5303 0
= 5304 1407
imp 5305 83
imp 5302 5306
imp 5307 83
imp 959 83
imp 3608 5309
imp 5310 83
imp 5308 5311
imp 5298 5312
all 5313
= 247 4240
imp 5315 83
all 5316
imp 5317 83
* 1407 350
+ 5319 20
= 5320 4240
imp 5321 83
imp 5318 5322
imp 5323 83
= 10 4240
imp 5325 83
all 5326
imp 5327 83
* 1407 8
+ 5329 0
= 5330 4240
imp 5331 83
imp 5328 5332
imp 5333 83
= 350 8
imp 5335 270
imp 5336 83
imp 5334 5337
imp 5324 5338
all 5339
all 5340
v n9
= 247 5342
imp 5343 83
all 5344
imp 5345 83
* 4240 101
+ 5347 20
= 5348 5342
imp 5349 83
imp 5346 5350
imp 5351 83
= 10 5342
imp 5353 83
all 5354
imp 5355 83
* 4240 8
+ 5357 0
= 5358 5342
imp 5359 83
imp 5356 5360
imp 5361 83
imp 5362 272
imp 5352 5363
all 5364
all 5365
all 5366
v n10
= 253 5368
imp 5369 83
imp 251 5370
imp 5371 83
= 263 5368
imp 5373 83
imp 261 5374
imp 5375 83
imp 5376 272
imp 5372 5377
all 5378
all 5379
all 5380
all 5381
spec 279 225 565
spec 5382 116 5383
spec 5367 101 5384
spec 5341 8 5385
spec 5314 0 5386
spec 5288 20 5387
mp 5269 5388 565
mp 5251 5389 565
mp 5258 565 565
intro 5391
intro 5392
mp 5260 5390 5393
intro 5394
dne 5395
subst 5257 8 20 5396 565
intro 5397
mp 251 565 565
mp 5243 5399 565
intro 5400
mp 5251 5398 5401
mp 257 565 5402
intro 5403
gen 5404
mp 5245 565 5405
intro 5406
dne 5407
intro 5408
mp 5246 565 565
intro 5410
intro 5411
mp 5248 565 5412
intro 5413
dne 5414
mp 5246 5409 5415
intro 5416
mp 562 565 565
intro 5418
intro 5419
mp 5248 565 5420
intro 5421
dne 5422
mp 562 5417 5423
intro 5424
= 8 116
imp 4204 5426
imp 4850 5249
imp 5428 83
imp 5427 5429
mp 5428 565 565
intro 5431
intro 5432
mp 5430 565 5433
intro 5434
dne 5435
mp 4850 5436 565
mp 5249 5425 5437
intro 5438
mp 416 565 565
intro 5440
intro 5441
mp 418 565 5442
intro 5443
dne 5444
mp 416 5439 5445
intro 5446
mp 413 565 565
intro 5448
intro 5449
mp 418 565 5450
intro 5451
dne 5452
mp 413 5447 5453
intro 5454
mp 419 5455 565
mp 5242 565 5456
intro 5457
gen 5458
mp 421 5238 5459
intro 5460
dne 5461
intro 5462
intro 5463
intro 5464
gen 5465
gen 5466
gen 5467
gen 5468
mp 452 5231 5469
intro 5470
= 394 116
imp 5472 83
imp 310 5473
imp 5474 83
imp 5475 83
all 5476
imp 5477 83
imp 5478 83
all 5479
imp 5480 83
imp 213 5481
spec 406 8 565
spec 5482 0 5483
spec 5178 0 5179
spec 91 0 565
mp 91 5485 5486
subst 171 1 0 565 2524
mp 171 565 5488
intro 5489
mp 5176 5487 5490
mp 213 5484 5491
imp 4976 83
imp 267 83
all 5494
imp 5495 83
imp 4850 5496
imp 5497 83
imp 4864 5498
imp 5499 83
imp 5500 83
all 5501
imp 5502 83
spec 5501 8 565
imp 419 5150
imp 267 5046
all 5506
imp 5160 5074
all 5508
all 5509
spec 430 101 565
spec 5510 20 5511
spec 5507 8 5512
spec 5505 0 5513
mp 398 5514 565
mp 426 5504 5515
intro 5516
mp 5503 565 5517
intro 5518
gen 5519
mp 400 565 5520
intro 5521
dne 5522
mp 5493 565 5523
intro 5524
gen 5525
mp 403 5492 5526
intro 5527
dne 5528
mp 443 565 5529
intro 5530
imp 171 2518
+ 4886 0
= 5533 20
imp 5534 83
imp 219 5535
imp 5536 83
imp 5537 83
all 5538
imp 5539 83
imp 213 5540
imp 5541 83
imp 5532 5542
imp 5543 83
spec 441 1 565
mp 5532 565 4315
imp 213 5176
spec 169 1 565
spec 5547 0 5548
mp 213 5549 565
subst 4939 0 1 565 4948
mp 2155 5550 5551
intro 5552
dne 5553
intro 5554
mp 5541 5546 5555
intro 5556
mp 5544 5545 5557
intro 5558
mp 443 565 5559
intro 5560
mp 172 5531 5561
intro 5562
dne 5563
gen 5564
gen 5565
mp 445 5471 5566
intro 5567
spec 5547 20 5548
= 209 148
imp 5570 83
all 5571
imp 5572 83
imp 166 213
imp 5573 5574
spec 2729 173 2731
spec 5575 20 5576
imp 91 374
spec 155 1 565
spec 5578 0 5579
mp 91 5580 5486
mp 374 5577 5581
mp 310 565 565
intro 5583
intro 5584
mp 397 565 5585
intro 5586
dne 5587
mp 310 5582 5588
mp 287 5569 5589
refl 20
law 5591
subst 305 20 1 565 5592
mp 5170 5590 5593
intro 5594
dne 5595
intro 5596
mp 409 565 5597
spec 420 0 565
mp 398 5599 565
intro 5600
intro 5601
mp 423 5598 5602
intro 5603
intro 5604
gen 5605
gen 5606
gen 5607
gen 5608
mp 431 5568 5609
intro 5610
spec 214 0 565
mp 213 5612 565
imp 4970 83
all 5614
imp 5615 83
imp 4983 83
all 5617
imp 5618 83
refl 8
law 5620
subst 459 8 173 565 5621
= 10 148
imp 5623 83
all 5624
imp 5625 83
* 148 0
+ 5627 8
= 5628 116
imp 5629 83
all 5630
imp 5631 83
imp 5632 83
imp 5626 5633
imp 5634 83
imp 5635 83
all 5636
spec 392 0 565
spec 391 20 5638
= 10 223
imp 5640 83
all 5641
imp 5642 83
* 246 8
+ 5644 0
= 5645 225
imp 5646 83
imp 5643 5647
imp 5648 83
imp 5649 83
all 5650
imp 5651 83
imp 5652 83
all 5653
imp 5654 83
= 10 226
imp 5656 83
all 5657
imp 5658 83
+ 231 0
= 5660 350
imp 5661 83
imp 5659 5662
imp 5663 83
imp 5664 83
all 5665
imp 5666 83
imp 5667 83
all 5668
imp 5669 83
spec 5668 0 565
= 149 246
imp 5672 83
all 5673
imp 5674 83
imp 5675 5630
imp 5676 83
spec 5650 8 565
mp 5675 565 565
mp 5629 5679 565
intro 5680
mp 5677 5678 5681
intro 5682
mp 5652 5671 5683
intro 5684
mp 5670 565 5685
intro 5686
gen 5687
mp 5631 565 5688
intro 5689
dne 5690
intro 5691
mp 5632 565 565
intro 5693
intro 5694
mp 5634 565 5695
intro 5696
dne 5697
mp 5632 5692 5698
intro 5699
mp 5626 565 565
intro 5701
intro 5702
mp 5634 565 5703
intro 5704
dne 5705
mp 5626 5700 5706
intro 5707
mp 5635 5708 565
mp 5655 565 5709
intro 5710
gen 5711
mp 5637 5639 5712
intro 5713
dne 5714
subst 5619 173 8 5622 5715
mp 5616 565 5716
intro 5717
gen 5718
mp 176 5613 5719
intro 5720
dne 5721
intro 5722
gen 5723
gen 5724
mp 407 5611 5725
intro 5726
= 381 148
imp 5728 83
all 5729
imp 5730 83
imp 5731 83
imp 379 5732
imp 5733 83
imp 5734 83
all 5735
imp 5736 83
imp 391 5737
all 5738
= 5628 1
imp 5740 83
all 5741
imp 5742 83
imp 5743 83
imp 5626 5744
imp 5745 83
imp 5746 83
all 5747
imp 5748 83
ind 391
+ 58 1
= 5751 1
imp 5752 83
all 5753
imp 5754 83
imp 5755 83
imp 374 5756
imp 5757 83
spec 5747 1 565
spec 374 0 565
mp 374 565 5760
* 173 1
+ 5762 1
= 5763 1
spec 5753 1 565
* 9 1
+ 5766 1
= 5767 0
mul0 173
law 5769
add0 5762
law 5771
subst 5768 5762 1 5770 5772
mp 5764 5765 5773
intro 5774
mp 5755 5761 5775
intro 5776
mp 5758 5759 5777
intro 5778
mp 5749 5750 5779
+ 234 8
= 5781 246
imp 5782 83
all 5783
imp 5784 83
imp 5785 83
imp 5643 5786
imp 5787 83
imp 5788 83
all 5789
imp 5790 83
mp 385 565 565
intro 5792
intro 5793
mp 387 565 5794
intro 5795
dne 5796
* 226 0
+ 5798 8
= 5799 223
imp 5800 83
all 5801
imp 5802 83
imp 5803 83
imp 5659 5804
imp 5805 83
imp 5806 83
all 5807
imp 5808 83
= 9 246
imp 5810 83
s 148
+ 5812 0
= 5813 223
imp 5814 83
all 5815
imp 5816 83
+ 234 148
= 5818 246
imp 5819 83
all 5820
imp 5821 83
imp 5822 83
imp 5817 5823
imp 5824 83
spec 5807 9 565
= 149 223
imp 5827 83
all 5828
imp 5829 83
imp 835 83
s 246
+ 5832 0
= 5833 8
imp 5834 83
all 5835
imp 5836 83
imp 5831 5837
imp 1424 5838
spec 190 9 565
spec 5839 246 5840
mp 5830 5841 565
mp 5811 5842 565
mp 5817 565 5843
+ 380 9
= 5845 148
spec 5820 0 565
+ 231 148
= 5848 0
s 381
+ 231 20
s 5851
= 5852 173
refl 5850
law 5854
subst 5853 381 20 565 5855
addS 380 8
law 5857
subst 5849 5850 148 5856 5858
mp 5846 5847 5859
intro 5860
mp 5822 5844 5861
intro 5862
mp 5825 5826 5863
intro 5864
mp 5809 565 5865
intro 5866
= 209 223
imp 5868 83
all 5869
imp 5870 83
+ 234 1
= 5872 246
imp 5873 83
all 5874
imp 5875 83
imp 5876 83
imp 5871 5877
imp 5878 83
spec 5807 1 565
spec 374 101 565
mp 5871 565 5881
* 246 173
+ 5883 1
= 5884 148
spec 5874 173 565
* 223 9
+ 5887 1
= 5888 0
+ 380 246
+ 231 223
= 5891 0
+ 64 0
+ 64 148
= 5893 5894
= 0 223
= 0 148
refl 9
law 5898
subst 5897 9 246 565 5899
refl 246
law 5901
subst 5896 246 9 5900 5902
+ 58 9
refl 5904
law 5905
subst 5895 9 246 5903 5906
subst 5892 5845 148 5859 5907
mulS 246 0
law 5909
add0 5883
law 5911
subst 5889 5883 5890 5910 5912
subst 5889 5890 148 5908 5913
mp 5885 5886 5914
intro 5915
mp 5876 5882 5916
intro 5917
mp 5879 5880 5918
intro 5919
mp 5809 565 5920
intro 5921
mp 5811 5867 5922
intro 5923
dne 5924
mp 5809 565 5925
intro 5926
gen 5927
mp 384 5797 5928
intro 5929
dne 5930
intro 5931
mp 379 565 565
intro 5933
intro 5934
mp 387 565 5935
intro 5936
dne 5937
mp 379 5932 5938
mp 5791 565 5939
intro 5940
gen 5941
mp 390 565 5942
intro 5943
dne 5944
intro 5945
gen 5946
mp 5739 5780 5947
gen 5948
mp 393 5727 5949
intro 5950
gen 5581
mp 375 5951 5952
intro 5953
+ 5329 225
+ 5303 116
+ 5955 5956
= 5957 0
* 351 0
+ 5959 353
+ 1407 350
* 5961 8
+ 225 116
+ 5962 5963
= 5964 0
+ 70 353
+ 137 5963
= 5967 4963
refl 5966
law 5969
subst 5968 353 8 565 5970
+ 64 5963
= 5964 5972
refl 5960
law 5974
subst 5973 351 20 565 5975
subst 5965 5966 360 5971 5976
* 0 225
* 0 350
+ 5979 3370
+ 5978 5980
= 0 5964
+ 5978 5979
+ 5983 3370
* 8 350
* 8 1407
+ 5985 5986
+ 5987 0
+ 5986 0
+ 5985 5989
= 5988 5990
* 20 1407
+ 5992 8
+ 5993 0
+ 5992 11
= 5994 5995
all 5996
spec 26 5978 565
spec 5997 5979 5998
spec 5991 3370 5999
+ 5983 353
+ 5987 5963
= 6002 5988
+ 0 225
= 515 6004
spec 18 116 565
spec 6005 101 6006
refl 6001
law 6008
subst 6003 353 3370 6007 6009
+ 0 5963
= 5964 6011
= 5962 0
+ 225 350
* 6014 0
+ 350 1407
* 6016 8
= 6017 0
+ 357 355
+ 5303 5329
= 6020 0
+ 5978 355
+ 5985 5329
+ 5985 0
= 6023 6024
* 1407 0
* 0 1407
= 6026 6027
spec 66 350 565
spec 6028 0 6029
refl 6022
law 6031
subst 6025 355 5979 6030 6032
+ 0 5329
= 6020 6034
= 355 5979
spec 66 225 565
spec 6036 0 6037
refl 6019
law 6039
subst 6035 357 5978 6038 6040
subst 6021 6022 5983 6033 6041
* 6016 0
+ 355 6026
= 6043 6044
+ 1407 8
* 6046 0
+ 6026 59
= 6047 6048
all 6049
spec 80 225 565
spec 6050 350 6051
spec 6045 0 6052
subst 6018 6019 5983 6042 6053
= 5962 64
+ 0 1407
= 1408 6056
spec 18 350 565
spec 6057 225 6058
refl 5959
law 6060
subst 6055 351 6014 6059 6061
subst 6013 6015 5983 6054 6062
subst 6012 5959 5983 6063 5975
subst 5965 6001 5984 6010 6064
subst 5965 5984 5981 6000 6065
subst 5982 5960 5981 6066 5975
+ 5979 116
+ 5978 101
+ 6068 6069
+ 5986 225
+ 5985 116
+ 6071 6072
= 6073 0
+ 5978 3370
+ 5979 6075
+ 5986 6024
= 6077 5990
* 20 4240
+ 6079 11
+ 6079 0
+ 8 6081
= 6080 6082
all 6083
spec 37 5979 565
spec 6084 5978 6085
spec 6078 3370 6086
+ 116 6069
+ 5979 6088
+ 225 6072
+ 5986 6090
= 6091 5989
= 6090 0
+ 5978 353
+ 5985 5963
= 6095 6024
refl 6094
law 6097
subst 6096 353 3370 6007 6098
+ 225 6024
+ 5985 515
= 6100 6101
+ 350 11
+ 8 578
= 6103 6104
all 6105
spec 37 116 565
spec 6106 5978 6107
spec 6102 101 6108
subst 6093 6094 6075 6099 6109
refl 6089
law 6111
subst 6092 6088 6075 6110 6112
+ 6071 0
+ 5986 515
= 6114 6115
+ 6079 8
+ 6117 0
= 6118 6080
all 6119
spec 26 5979 565
spec 6120 116 6121
spec 6116 6069 6122
subst 6074 6089 6076 6113 6123
subst 6074 6076 5981 6087 6124
+ 6068 358
+ 6071 5956
= 6127 6114
+ 0 116
= 5956 6129
refl 358
law 6131
subst 6130 357 5978 6038 6132
refl 6126
law 6134
subst 6128 358 6069 6133 6135
+ 0 5956
= 5957 6137
= 5955 6004
refl 356
law 6140
subst 6139 355 5979 6030 6141
refl 359
law 6143
subst 6138 356 6068 6142 6144
subst 5958 6126 6070 6136 6145
subst 5958 6070 5981 6125 6146
subst 5958 5981 5960 6067 6147
subst 5958 5960 360 5977 6148
intro 6149
intro 6150
gen 6151
gen 6152
gen 6153
gen 6154
gen 6155
gen 6156
gen 6157
mp 370 5954 6158
intro 6159
+ 685 8
= 0 6161
= 6161 0
= 6161 16
refl 344
law 6165
subst 6164 343 1 1868 6166
subst 6163 5 0 5206 6167
subst 6162 344 0 6168 6166
subst 269 0 344 6169 565
intro 6170
gen 6171
gen 6172
gen 6173
mp 349 6160 6174
intro 6175
+ 0 54
spec 17 54 4932
= 0 2709
= 2709 0
s 2
s 1005
= 6182 173
refl 6181
law 6184
subst 6183 2 0 1118 6185
addS 0 1
law 6187
subst 6180 6181 173 6186 6188
refl 6177
law 6190
subst 6179 6177 173 6189 6191
subst 829 6177 209 6178 6192
gen 6193
mp 342 6176 6194
intro 6195
= 353 0
= 3348 28
refl 3356
law 6199
subst 6198 20 0 565 6200
+ 0 101
= 353 6202
refl 333
law 6204
subst 6203 101 8 565 6205
subst 6197 3356 11 6201 6206
intro 6207
intro 6208
gen 6209
gen 6210
gen 6211
gen 6212
mp 340 6196 6213
intro 6214
imp 184 83
spec 221 0 565
spec 220 8 6217
mp 6216 6218 565
mp 166 565 6219
intro 6220
dne 6221
intro 6222
gen 6223
gen 6224
mp 332 6215 6225
intro 6226
imp 2602 295
imp 6228 83
= 101 20
imp 6230 83
imp 93 6231
= 224 225
imp 6233 83
all 6234
imp 6235 83
+ 262 101
= 6237 225
imp 6238 83
imp 6236 6239
imp 6240 83
= 567 350
imp 6242 83
all 6243
imp 6244 83
+ 5034 116
= 6246 350
imp 6247 83
imp 6245 6248
imp 6249 83
imp 1733 83
imp 40 6251
imp 6252 83
imp 5284 6253
imp 6250 6254
= 573 1407
imp 6256 83
all 6257
imp 6258 83
* 350 101
+ 6260 225
= 6261 1407
imp 6262 83
imp 6259 6263
imp 6264 83
imp 2975 83
imp 268 6266
imp 6267 83
imp 5308 6268
imp 6265 6269
all 6270
* 1407 116
+ 6272 20
= 6273 4240
imp 6274 83
imp 5318 6275
imp 6276 83
imp 5334 5286
imp 6277 6278
all 6279
all 6280
spec 5367 8 5384
spec 6281 101 6282
spec 6271 0 6283
spec 6255 20 6284
mp 6241 6285 565
mp 5251 6286 565
mp 6230 565 565
intro 6288
intro 6289
mp 6232 6287 6290
intro 6291
dne 6292
intro 6293
mp 5251 6294 5401
mp 6230 565 6295
intro 6296
gen 6297
mp 5245 565 6298
intro 6299
dne 6300
intro 6301
mp 5246 6302 5415
intro 6303
mp 562 6304 5423
intro 6305
= 1 101
imp 6307 83
= 5 116
imp 6309 83
all 6310
imp 6311 83
spec 5178 101 5179
spec 91 101 565
mp 6312 6313 6314
subst 171 1 101 565 2524
mp 4204 565 6316
intro 6317
mp 6308 6315 6318
mp 4850 5436 6319
mp 5249 6306 6320
intro 6321
mp 2602 565 565
mp 294 6323 565
intro 6324
mp 6229 6322 6325
mp 40 565 6326
intro 6327
gen 6328
mp 296 565 6329
intro 6330
dne 6331
intro 6332
mp 297 565 565
intro 6334
intro 6335
mp 299 565 6336
intro 6337
dne 6338
mp 297 6333 6339
intro 6340
mp 291 565 565
intro 6342
intro 6343
mp 299 565 6344
intro 6345
dne 6346
mp 291 6341 6347
intro 6348
mp 301 565 565
intro 6350
intro 6351
mp 303 565 6352
intro 6353
dne 6354
mp 287 6355 5185
mp 300 6349 6356
mp 93 565 6357
intro 6358
subst 4939 0 101 5205 4948
mp 283 565 565
intro 6361
intro 6362
mp 303 565 6363
intro 6364
dne 6365
mp 281 6366 565
subst 269 101 0 6360 6367
mp 93 565 6368
intro 6369
mp 5137 6359 6370
intro 6371
dne 6372
intro 6373
intro 6374
gen 6375
gen 6376
gen 6377
gen 6378
mp 328 6227 6379
intro 6380
= 225 173
imp 6382 83
all 6383
spec 214 116 565
= 209 246
imp 6386 83
all 6387
imp 6388 83
= 224 8
imp 6390 83
all 6391
imp 6392 83
imp 6393 213
imp 5871 6394
spec 2729 148 2731
spec 6395 116 6396
spec 5578 20 5579
mp 5175 6398 4950
mp 6389 6397 6399
intro 5399
intro 6401
mp 256 565 6402
intro 6403
dne 6404
mp 251 6400 6405
mp 511 6385 6406
imp 268 83
imp 2974 6408
imp 6409 83
= 224 9
imp 6411 83
all 6412
imp 6413 83
* 173 116
+ 6415 101
= 6416 350
imp 6417 83
imp 6414 6418
imp 6419 83
* 173 20
+ 6421 8
= 6422 350
imp 6423 83
imp 153 6424
imp 6425 83
= 102 225
imp 6427 83
all 6428
imp 6429 83
= 515 101
imp 6431 83
all 6432
imp 6433 83
imp 4410 2975
imp 582 6435
spec 194 116 565
spec 6436 20 6437
= 247 148
imp 6439 83
all 6440
imp 6441 83
* 9 101
+ 6443 20
= 6444 1407
+ 58 116
= 6446 1407
imp 6447 4926
imp 6445 6448
imp 6442 6449
= 224 246
imp 6451 83
all 6452
imp 6453 83
* 148 8
+ 6455 101
= 6456 4240
+ 5627 225
= 6458 4240
imp 6459 184
imp 6457 6460
imp 6454 6461
all 6462
= 567 223
imp 6464 83
all 6465
imp 6466 83
+ 5644 116
= 6468 5342
+ 380 20
= 6470 5342
imp 6471 184
imp 6469 6472
imp 6467 6473
all 6474
all 6475
= 232 5368
= 235 5368
imp 6478 184
imp 6477 6479
imp 230 6480
all 6481
all 6482
all 6483
v n11
= 232 6485
= 235 6485
imp 6487 184
imp 6486 6488
imp 230 6489
all 6490
all 6491
all 6492
all 6493
spec 244 350 565
spec 6494 0 6495
spec 6484 8 6496
spec 6476 101 6497
spec 6463 20 6498
spec 6450 116 6499
mp 153 6500 565
mp 6423 6501 565
mp 6417 6502 565
mp 6434 6438 6503
= 567 148
imp 6505 83
all 6506
imp 6507 83
* 9 225
+ 6509 116
= 6510 1407
+ 58 20
= 6512 1407
imp 6513 4410
imp 6511 6514
imp 6508 6515
= 573 246
imp 6517 83
all 6518
imp 6519 83
+ 6455 225
= 6521 4240
+ 5627 101
= 6523 4240
imp 6524 184
imp 6522 6525
imp 6520 6526
all 6527
s 1407
+ 6529 0
= 6530 223
imp 6531 83
all 6532
imp 6533 83
+ 5644 350
= 6535 5342
imp 6536 6472
imp 6534 6537
all 6538
all 6539
spec 6484 101 6496
spec 6540 8 6541
spec 6528 116 6542
spec 6516 20 6543
mp 6414 6544 565
mp 6417 6545 565
mp 6423 6546 565
mp 6430 6504 6547
mp 2974 565 6548
+ 6415 8
= 6416 6550
= 6129 45
imp 6552 2974
= 6004 16
imp 6554 3608
all 6555
spec 49 101 565
spec 6556 8 6557
spec 6553 6415 6558
= 6510 0
= 1407 0
= 6444 6512
refl 116
law 6563
subst 5047 116 20 6548 6564
refl 6422
law 6566
subst 6562 20 116 6565 6567
= 0 6444
subst 6569 6422 350 565 6567
subst 6561 6422 6550 6568 6570
subst 6560 350 6550 6571 565
mp 6551 6559 6572
mp 268 6549 6573
intro 6574
intro 6575
mp 6423 565 565
intro 6577
intro 6578
mp 6425 565 6579
intro 6580
dne 6581
mp 6423 6576 6582
intro 6583
mp 153 565 565
intro 6585
intro 6586
mp 6425 565 6587
intro 6588
dne 6589
mp 153 6584 6590
intro 6591
+ 5104 20
= 6593 1407
imp 6594 83
imp 1424 6595
imp 6596 83
subst 6597 225 173 565 565
mp 6426 6592 6598
intro 6599
mp 6417 565 565
intro 6601
intro 6602
mp 6419 565 6603
intro 6604
dne 6605
mp 6417 6600 6606
intro 6607
mp 6414 565 565
intro 6609
intro 6610
mp 6419 565 6611
intro 6612
dne 6613
mp 6414 6608 6614
intro 6615
= 567 8
imp 6617 83
all 6618
imp 6619 83
+ 5978 116
= 6621 1407
imp 6622 83
imp 6620 6623
imp 6624 83
subst 6625 225 173 565 565
mp 6420 6616 6626
mp 6410 565 6627
intro 6628
gen 6629
mp 6384 6407 6630
intro 6631
dne 6632
intro 6633
intro 6634
gen 6635
gen 6636
gen 6637
gen 6638
gen 6639
gen 6640
mp 280 6381 6641
intro 6642
* 226 20
+ 6644 116
s 6645
+ 6646 0
= 6647 6645
imp 6648 83
all 6649
imp 6650 83
spec 161 232 565
* 226 8
+ 6653 101
+ 6654 0
= 6655 6645
imp 6656 83
all 6657
imp 6658 83
= 6647 6654
imp 6660 83
all 6661
imp 6662 83
* 572 101
+ 6664 225
s 6665
+ 6666 0
* 572 20
+ 6668 116
= 6667 6669
imp 6670 83
all 6671
imp 6672 83
+ 6669 0
= 6674 8
imp 6675 83
all 6676
imp 6677 83
= 6667 8
imp 6679 83
all 6680
imp 6681 83
imp 6678 6682
imp 6673 6683
* 6529 116
+ 6685 350
s 6686
+ 6687 0
= 6688 20
imp 6689 83
all 6690
imp 6691 83
= 6688 8
imp 6693 83
all 6694
imp 6695 83
imp 97 6696
imp 6692 6697
all 6698
s 232
spec 114 6700 565
spec 6699 235 6701
spec 6684 232 6702
+ 6644 226
+ 6704 0
= 6705 6654
imp 6706 83
all 6707
imp 6708 83
= 6647 6704
imp 6710 83
all 6711
imp 6712 83
+ 6664 572
= 6667 6714
imp 6715 83
all 6716
imp 6717 83
+ 6714 0
= 6719 8
imp 6720 83
all 6721
imp 6722 83
imp 6723 6682
imp 6718 6724
spec 6699 5891 6701
spec 6725 235 6726
+ 6644 223
+ 6728 0
= 6729 6704
imp 6730 83
all 6731
imp 6732 83
= 6647 6728
imp 6734 83
all 6735
imp 6736 83
+ 6664 226
= 6667 6738
imp 6739 83
all 6740
imp 6741 83
+ 6738 0
= 6743 8
imp 6744 83
all 6745
imp 6746 83
imp 6747 6682
imp 6742 6748
+ 231 246
spec 6699 6750 6701
spec 6749 5891 6751
= 6700 6750
= 6646 0
imp 6754 6682
spec 99 6700 565
spec 6755 6750 6756
= 0 6728
addS 231 101
law 6759
refl 6750
law 6761
subst 6758 6750 6700 6760 6762
mp 6753 6757 6763
mp 6737 6752 6764
+ 6644 0
= 6766 6644
imp 6767 83
all 6768
imp 6769 83
+ 6664 0
= 6771 6664
imp 6772 83
all 6773
imp 6774 83
+ 6664 8
= 6743 6776
imp 6777 83
all 6778
imp 6779 83
imp 6620 6780
imp 6775 6781
+ 6685 0
= 6783 6685
imp 6784 83
all 6785
imp 6786 83
+ 6685 20
+ 6788 0
+ 6685 8
= 6789 6790
imp 6791 83
all 6792
imp 6793 83
imp 97 6794
imp 6787 6795
all 6796
s 4240
* 6798 225
+ 6799 0
= 6800 101
imp 6801 83
all 6802
imp 6803 83
+ 6799 20
+ 6805 0
= 6806 124
imp 6807 83
all 6808
imp 6809 83
imp 97 6810
imp 6804 6811
all 6812
all 6813
spec 133 231 565
spec 6814 231 6815
spec 6797 246 6816
spec 6782 223 6817
spec 86 231 565
mp 6770 6818 6819
mp 230 6820 565
mp 6733 6765 6821
mp 6713 6727 6822
+ 6653 0
= 6824 6654
imp 6825 83
all 6826
imp 6827 83
= 6705 6653
imp 6829 83
all 6830
imp 6831 83
= 6719 6668
imp 6833 83
all 6834
imp 6835 83
+ 6668 0
= 6837 8
imp 6838 83
all 6839
imp 6840 83
imp 6841 6723
imp 6836 6842
+ 6685 6529
+ 6844 0
= 6845 20
imp 6846 83
all 6847
imp 6848 83
= 6845 8
imp 6850 83
all 6851
imp 6852 83
imp 97 6853
imp 6849 6854
all 6855
spec 114 5891 565
spec 6856 234 6857
spec 6843 235 6858
* 226 148
+ 6860 0
= 6861 6653
imp 6862 83
all 6863
imp 6864 83
= 6705 6860
imp 6866 83
all 6867
imp 6868 83
* 572 246
= 6719 6870
imp 6871 83
all 6872
imp 6873 83
+ 6870 0
= 6875 8
imp 6876 83
all 6877
imp 6878 83
imp 6879 6723
imp 6874 6880
spec 6856 5887 6857
spec 6881 234 6882
= 5891 5887
= 6704 0
imp 6885 6723
spec 99 5891 565
spec 6886 5887 6887
= 0 6860
mulS 223 8
law 6890
refl 5887
law 6892
subst 6889 5887 5891 6891 6893
mp 6884 6888 6894
mp 6869 6883 6895
= 567 226
imp 6897 83
all 6898
imp 6899 83
= 573 572
imp 6901 83
all 6902
imp 6903 83
* 572 8
= 6875 6905
imp 6906 83
all 6907
imp 6908 83
imp 1424 6909
imp 6904 6910
= 6530 6529
imp 6912 83
all 6913
imp 6914 83
* 6529 20
+ 6916 0
* 6529 8
= 6917 6918
imp 6919 83
all 6920
imp 6921 83
imp 97 6922
imp 6915 6923
all 6924
+ 6798 0
= 6926 101
imp 6927 83
all 6928
imp 6929 83
* 6798 20
+ 6931 0
= 6932 137
imp 6933 83
all 6934
imp 6935 83
imp 97 6936
imp 6930 6937
all 6938
all 6939
spec 146 223 565
spec 6940 223 6941
spec 6925 9 6942
spec 6911 0 6943
spec 86 223 565
mp 6900 6944 6945
mp 166 6946 565
mp 6865 6896 6947
mp 6832 6859 6948
= 235 235
spec 6826 20 565
refl 235
law 6952
mp 6950 6951 6953
intro 6954
mp 6828 6949 6955
mp 6709 6823 6956
mp 6663 6703 6957
= 235 232
= 6654 0
imp 6960 6678
spec 99 235 565
spec 6961 232 6962
= 0 6645
refl 232
law 6965
subst 6964 232 225 565 6966
subst 6960 225 232 6967 565
mp 6959 6963 6968
mp 6659 6958 6969
mp 6651 6652 6970
intro 6971
mp 166 6972 6219
intro 6973
dne 6974
intro 6975
intro 6976
intro 6977
gen 6978
gen 6979
gen 6980
gen 6981
gen 6982
gen 6983
mp 245 6643 6984
intro 6985
imp 4939 83
spec 190 0 565
spec 189 8 6988
imp 3344 475
spec 186 8 565
spec 6990 0 6991
mp 180 6992 565
mp 184 6989 6993
imp 269 110
spec 99 8 565
spec 6995 0 6996
subst 4939 0 8 565 4948
mp 93 6997 6998
mp 97 565 6999
intro 7000
mp 6987 6994 7001
intro 7002
gen 7003
gen 7004
mp 222 6986 7005
intro 7006
spec 178 0 565
mp 172 7008 5553
intro 7009
gen 7010
mp 215 7007 7011
intro 7012
mp 199 4921 565
intro 7014
intro 7015
gen 7016
gen 7017
gen 7018
mp 208 7013 7019
intro 7020
= 149 20
imp 7022 83
all 7023
imp 7024 83
spec 161 8 565
= 247 20
imp 7027 83
all 7028
imp 7029 83
imp 97 1424
imp 7030 7031
= 224 20
imp 7033 83
all 7034
imp 7035 83
imp 97 6393
imp 7036 7037
all 7038
spec 114 9 565
spec 7039 0 7040
spec 7032 8 7041
imp 270 1424
imp 110 7043
spec 190 8 565
spec 7044 0 7045
mp 97 7046 565
mp 167 7047 565
mp 166 7042 7048
mp 184 7049 565
mp 7025 7026 7050
intro 7051
dne 7052
intro 7053
intro 7054
gen 7055
gen 7056
mp 195 7021 7057
intro 7058
mp 172 7008 565
spec 2613 0 565
+ 223 8
= 7062 0
= 0 122
refl 124
law 7065
subst 7064 124 20 565 7066
subst 305 20 124 7067 5592
= 7062 117
+ 54 6202
+ 101 173
+ 116 9
= 0 7072
= 7072 0
+ 101 209
+ 116 512
= 7076 0
+ 54 102
+ 54 2604
= 7079 209
= 117 6129
spec 18 101 565
spec 7081 0 7082
refl 7078
law 7084
subst 7080 102 6202 7083 7085
+ 116 209
+ 54 117
= 7087 7088
+ 225 11
+ 8 515
= 7090 7091
all 7092
spec 37 101 565
spec 7093 54 7094
spec 7089 0 7095
subst 7077 7078 7070 7086 7096
= 7072 117
refl 7071
law 7099
subst 7098 173 209 6193 7100
subst 7074 7075 7070 7097 7101
subst 7073 7071 7070 7102 7100
+ 611 0
+ 630 8
= 7105 0
+ 630 0
= 7107 7088
+ 54 11
= 4096 7109
all 7110
spec 26 54 565
spec 7111 101 7112
spec 7108 0 7113
subst 7106 7078 7070 7086 7114
= 7062 16
= 223 0
spec 7081 54 7082
= 0 4537
= 4537 0
+ 101 1
s 7121
+ 116 1
s 7123
= 7124 173
add0 101
law 7126
refl 7122
law 7128
subst 7125 7121 101 7127 7129
addS 101 1
law 7131
subst 7120 7122 246 7130 7132
refl 2696
law 7134
subst 7119 2696 246 7133 7135
subst 7117 2696 611 7118 7136
refl 247
law 7138
subst 7116 246 611 7137 7139
subst 7063 7104 7070 7115 7140
subst 7063 7070 7071 7103 7141
subst 7069 173 8 5622 7142
subst 7063 124 20 7068 7143
mp 7027 7061 7144
intro 7145
mp 2615 565 7146
intro 7147
gen 7148
mp 176 7060 7149
intro 7150
dne 7151
mp 7030 565 7152
intro 7153
= 101 102
= 0 7121
refl 1910
law 7157
subst 7156 1910 20 1912 7158
subst 7155 1 0 5551 7159
subst 959 28 8 565 7160
mp 40 565 7161
intro 7162
dne 7163
mp 7030 565 7164
intro 7165
mp 172 7154 7166
intro 7167
dne 7168
mp 7030 565 7169
intro 7170
gen 7171
mp 96 565 7172
intro 7173
dne 7174
intro 7175
intro 7176
gen 7177
gen 7178
mp 191 7059 7179
intro 7180
= 11 148
imp 7182 83
all 7183
imp 7184 83
imp 329 7185
all 7186
imp 186 7187
all 7188
imp 91 83
imp 7190 553
all 7191
ind 186
mp 91 565 5486
intro 7194
dne 7195
intro 7196
gen 7197
mp 7192 7193 7198
= 28 246
imp 7200 83
all 7201
imp 7202 83
= 11 223
imp 7204 83
all 7205
imp 7206 83
spec 155 0 565
spec 154 20 7208
spec 4927 0 565
imp 2592 6414
spec 155 20 565
spec 7211 0 7212
mp 110 7213 565
subst 6393 173 8 5622 7214
mp 7030 565 7215
intro 7216
mp 3344 7210 7217
mp 475 7209 7218
subst 7207 173 8 5622 7219
mp 7203 565 7220
intro 7221
gen 7222
mp 176 7060 7223
intro 7224
dne 7225
mp 7185 565 7226
intro 7227
= 11 246
imp 7229 83
all 7230
imp 7231 83
spec 91 9 565
subst 7232 1 0 5551 7233
mp 7185 565 7234
intro 7235
mp 172 7228 7236
intro 7237
dne 7238
intro 7239
gen 7240
intro 7241
gen 7242
mp 7189 7199 7243
mp 187 7181 7244
intro 7245
= 173 1
imp 7247 83
= 9 173
imp 7249 83
all 7250
imp 7251 83
imp 7248 7252
imp 178 7253
all 7254
imp 2518 83
= 1 173
imp 7257 83
all 7258
imp 7259 83
imp 7256 7260
ind 178
mp 2518 565 2524
intro 7263
dne 7264
intro 7265
mp 7261 7262 7266
= 173 173
spec 7250 0 565
refl 173
law 7270
mp 7268 7269 7271
intro 7272
intro 7273
intro 7274
gen 7275
mp 7255 7267 7276
mp 179 7246 7277
intro 7278
mp 166 7042 565
spec 99 0 565
spec 98 8 7281
subst 459 8 0 565 5621
mp 4939 7282 7283
mp 184 7280 7284
mp 7025 7026 7285
intro 7286
intro 7287
gen 7288
gen 7289
mp 170 7279 7290
intro 7291
nz 0
law 7293
+ 8 173
= 7295 1005
= 3035 2
= 9 1
imp 7297 7298
+ 0 148
= 7300 16
imp 7301 1732
all 7302
spec 49 173 565
spec 7303 1 7304
spec 7299 8 7305
+ 20 9
= 7307 0
+ 148 8
= 7309 0
= 0 1910
refl 1005
law 7312
subst 7311 1005 8 1007 7313
subst 7310 8 1005 7314 565
= 0 7309
+ 593 8
= 7317 0
+ 54 21
= 7319 209
spec 5113 0 5114
refl 7109
law 7322
subst 7320 11 16 7321 7323
+ 54 28
= 4101 7325
spec 7111 8 7112
spec 7326 0 7327
subst 7318 7109 4495 7324 7328
= 7309 16
spec 5113 54 5114
s 1910
= 7332 173
refl 6182
law 7334
subst 7333 1005 8 1007 7335
addS 8 1
law 7337
subst 2742 6182 9 7336 7338
subst 2949 2709 9 7339 2951
subst 835 2709 512 7331 7340
refl 10
law 7342
subst 7330 9 512 7341 7343
subst 7310 4096 4495 7329 7344
subst 7316 10 4495 7345 7343
= 3406 7325
+ 101 11
+ 8 102
= 7348 7349
all 7350
spec 37 8 565
spec 7351 54 7352
spec 7347 0 7353
subst 2363 7109 4495 7324 7354
= 7307 28
refl 7295
law 7357
subst 7356 173 209 6193 7358
subst 7308 1437 4495 7355 7359
subst 7308 4495 10 7346 7360
subst 7308 10 1005 7315 7361
mp 7296 7306 7362
mp 7247 7294 7363
mp 83 565 7364
intro 7365
gen 7366
mp 159 565 7367
intro 7368
dne 7369
intro 7370
gen 7371
mp 162 7292 7372
intro 7373
spec 6440 0 565
+ 246 8
= 7376 173
= 0 124
refl 28
law 7379
subst 7378 28 8 565 7380
subst 459 8 28 7381 5621
= 7376 0
+ 54 45
s 28
s 124
= 0 7386
= 7386 0
+ 45 54
+ 8 101
+ 7390 54
= 7391 0
+ 0 593
= 1437 7109
spec 37 0 565
spec 36 54 7395
spec 7394 20 7396
+ 0 2678
+ 8 2696
= 7399 11
= 102 6202
spec 18 20 565
spec 7401 54 7402
refl 7398
law 7404
subst 7400 2678 593 7403 7405
+ 7390 0
= 7407 7349
spec 26 0 565
spec 25 20 7409
spec 7408 54 7410
subst 7392 7398 7393 7406 7411
subst 7392 7393 7384 7397 7412
s 45
= 0 7391
+ 45 1
s 7416
+ 7390 1
s 7418
= 7419 173
add0 45
law 7421
refl 7417
law 7423
subst 7420 7416 45 7422 7424
addS 45 1
law 7426
subst 7392 7417 7414 7425 7427
refl 7389
law 7429
subst 7415 7389 7414 7428 7430
= 7386 173
spec 7401 0 7402
refl 7385
law 7434
subst 7432 28 45 7433 7435
subst 7388 7414 7389 7431 7436
subst 7388 7389 7384 7413 7437
subst 7387 7385 7384 7438 7435
+ 611 8
= 7440 0
+ 54 124
= 7442 209
refl 7325
law 7444
subst 7443 28 45 7433 7445
= 7104 7078
spec 7111 20 7112
spec 7447 0 7448
subst 7441 7325 7384 7446 7449
= 7376 16
= 0 2696
= 7122 173
refl 7332
law 7454
subst 7453 1910 20 1912 7455
addS 20 1
law 7457
subst 2746 7332 148 7456 7458
refl 2678
law 7460
subst 7452 2678 148 7459 7461
subst 1610 2678 593 7403 7462
refl 149
law 7464
subst 7451 148 593 7463 7465
subst 7383 4101 7384 7450 7466
subst 7383 7384 7385 7439 7467
subst 7377 28 8 7382 7468
mp 150 7375 7469
intro 7470
mp 6442 565 7471
intro 7472
gen 7473
mp 96 565 7474
intro 7475
dne 7476
intro 7477
gen 7478
gen 7479
mp 156 7374 7480
intro 7481
* 225 101
+ 7483 0
= 7484 135
imp 7485 83
all 7486
imp 7487 83
* 350 116
+ 7489 0
= 7490 7483
imp 7491 83
all 7492
imp 7493 83
* 8 101
+ 7495 4851
+ 7483 7496
= 7497 135
spec 7492 7496 565
* 20 116
+ 7500 64
+ 7489 7501
= 7502 5104
+ 225 8
= 0 4124
refl 7504
law 7506
subst 7505 7504 116 565 7507
subst 5047 116 7504 7508 6564
* 4124 8
+ 7500 7510
+ 7489 7511
* 4124 0
= 7512 7513
= 0 2604
refl 102
law 7516
subst 7515 102 20 565 7517
subst 305 20 102 7518 5592
= 7512 0
* 101 225
+ 7495 7521
+ 5978 7522
+ 64 7523
* 7504 102
* 4124 2604
= 0 7526
= 7526 0
+ 8 225
* 7529 6202
+ 20 350
+ 8 116
* 7531 7532
= 7533 0
+ 64 7495
+ 5978 7521
+ 7535 7536
* 8 20
+ 7538 7500
* 116 350
+ 5985 7540
+ 7539 7541
= 7542 0
+ 7495 7536
+ 64 7544
+ 7500 7541
+ 7538 7546
+ 7538 0
= 7547 7548
+ 7500 6024
+ 7500 0
+ 5985 7551
= 7550 7552
+ 7521 11
+ 7521 0
+ 8 7555
= 7554 7556
all 7557
spec 37 7495 565
spec 7558 5978 7559
spec 7553 7521 7560
refl 7545
law 7562
subst 7549 7544 7523 7561 7563
+ 7539 0
+ 7538 7551
= 7565 7566
* 20 101
+ 7568 8
+ 7569 0
+ 7568 11
= 7570 7571
all 7572
spec 26 64 565
spec 7573 7495 7574
spec 7567 7536 7575
subst 7543 7545 7524 7564 7576
* 8 6202
* 225 6202
+ 7578 7579
* 20 7532
* 350 7532
+ 7581 7582
= 7583 0
+ 7535 7579
+ 7539 7582
= 7586 7565
= 7582 0
+ 357 7483
+ 5303 7489
= 7590 0
+ 5978 7483
+ 5985 7489
= 7593 6024
spec 6036 101 6037
refl 7592
law 7596
subst 7594 7483 7521 7595 7597
+ 0 7489
= 7590 7599
refl 7589
law 7601
subst 7600 357 5978 6038 7602
subst 7591 7592 7536 7598 7603
* 350 11
+ 5303 355
= 7605 7606
* 1407 11
+ 5329 6026
= 7608 7609
all 7610
spec 74 225 565
spec 7611 0 7612
spec 7607 101 7613
subst 7588 7589 7536 7604 7614
refl 7585
law 7616
subst 7587 7579 7536 7615 7617
+ 0 7582
= 7583 7619
= 7581 0
+ 59 7495
+ 69 7500
+ 0 7500
= 7623 7624
= 70 5099
spec 66 8 565
spec 7626 0 7627
refl 7622
law 7629
subst 7625 59 64 7628 7630
* 101 11
+ 137 292
= 7632 7633
all 7634
spec 74 8 565
spec 7635 0 7636
spec 72 101 7637
subst 7621 7622 7535 7631 7638
refl 7580
law 7640
subst 7620 7578 7535 7639 7641
subst 7584 7585 7537 7618 7642
* 7531 0
+ 70 355
= 7644 7645
* 124 0
+ 292 59
= 7647 7648
all 7649
spec 80 8 565
spec 7650 225 7651
spec 7646 6202 7652
subst 7534 7580 7537 7643 7653
subst 7534 7537 7524 7577 7654
* 7529 102
* 7531 2604
= 7657 7644
refl 7656
law 7659
subst 7658 102 6202 7083 7660
* 0 2604
= 7526 7662
spec 4333 8 4334
refl 7525
law 7665
subst 7663 7504 7529 7664 7666
subst 7528 7656 7530 7661 7667
subst 7528 7530 7524 7655 7668
subst 7527 7525 7524 7669 7666
+ 5978 7495
+ 64 7671
+ 7521 7672
+ 5985 7500
+ 7538 7674
+ 7540 7675
= 7676 0
+ 7521 7671
+ 64 7678
+ 7540 7674
+ 7538 7680
= 7681 7548
= 7680 0
+ 7521 7495
+ 5978 7684
+ 7540 7500
+ 5985 7686
= 7687 6024
+ 7540 0
+ 0 7540
= 7689 7690
spec 18 7521 565
spec 7691 7495 7692
refl 7685
law 7694
subst 7688 7684 7522 7693 7695
+ 7540 6024
+ 5985 7689
= 7697 7698
* 225 1407
+ 7700 11
+ 7700 0
+ 8 7702
= 7701 7703
all 7704
spec 37 7521 565
spec 7705 5978 7706
spec 7699 7495 7707
subst 7683 7685 7523 7696 7708
refl 7679
law 7710
subst 7682 7678 7523 7709 7711
+ 7540 7548
+ 7538 7689
= 7713 7714
spec 7705 64 7706
spec 7715 7671 7716
subst 7677 7679 7524 7712 7717
* 7504 0
+ 7495 7719
+ 7521 7720
+ 7540 7511
= 7722 7689
= 7511 0
+ 64 5978
+ 7495 7725
+ 7538 5985
+ 7500 7727
= 7728 0
+ 7495 5978
+ 64 7730
+ 7500 5985
+ 7538 7732
= 7733 7548
= 7551 7624
spec 18 7495 565
spec 7735 5978 7736
refl 7731
law 7738
subst 7734 7730 7671 7737 7739
+ 7500 7548
= 7741 7566
spec 7558 64 7559
spec 7742 5978 7743
subst 7729 7731 7672 7740 7744
= 7511 7551
= 7510 0
* 7529 0
* 7531 8
= 7749 0
+ 59 357
+ 69 5303
= 7752 0
+ 64 357
+ 7538 5303
= 7755 7548
refl 7754
law 7757
subst 7756 357 5978 6038 7758
+ 0 5303
= 7752 7760
refl 7751
law 7762
subst 7761 59 64 7628 7763
subst 7753 7754 7725 7759 7764
spec 7646 0 7652
subst 7750 7751 7725 7765 7766
= 7510 64
refl 7719
law 7769
subst 7768 7504 7529 7664 7770
subst 7747 7748 7725 7767 7771
refl 7720
law 7773
subst 7746 7719 7725 7772 7774
subst 7724 7726 7672 7745 7775
refl 7721
law 7777
subst 7723 7720 7672 7776 7778
+ 0 7511
= 7512 7780
+ 7483 7720
refl 7782
law 7783
subst 7781 7483 7521 7595 7784
subst 7520 7721 7673 7779 7785
subst 7520 7673 7524 7718 7786
subst 7520 7524 7525 7670 7787
subst 7514 102 20 7519 7788
subst 7503 7504 116 7509 7789
mp 7498 7499 7790
intro 7791
mp 7494 565 7792
intro 7793
gen 7794
mp 105 565 7795
intro 7796
dne 7797
mp 7488 565 7798
intro 7799
gen 7800
mp 120 565 7801
intro 7802
dne 7803
intro 7804
intro 7805
gen 7806
gen 7807
gen 7808
gen 7809
mp 147 7482 7810
intro 7811
+ 225 101
+ 7813 0
= 7814 122
imp 7815 83
all 7816
imp 7817 83
+ 350 116
+ 7819 0
= 7820 7813
imp 7821 83
all 7822
imp 7823 83
+ 7813 11
= 7825 122
spec 7822 11 565
+ 7819 21
= 7828 6202
= 7828 4125
= 7828 0
+ 101 225
+ 8 7832
+ 0 7833
+ 7504 102
+ 4124 2604
= 0 7836
= 7836 0
+ 7529 6202
+ 7531 7532
= 7840 0
+ 0 7832
+ 8 7842
spec 7351 0 7352
spec 35 7832 7844
+ 225 6202
+ 8 7846
+ 350 7532
+ 20 7848
= 7849 28
= 7848 0
+ 0 7813
+ 8 7819
= 7853 11
spec 4333 101 4334
refl 7852
law 7856
subst 7854 7813 7832 7855 7857
+ 1407 11
+ 8 1408
= 7859 7860
all 7861
spec 37 225 565
spec 7862 0 7863
spec 6105 101 7864
subst 7851 7852 7842 7858 7865
refl 7847
law 7867
subst 7850 7846 7842 7866 7868
+ 7531 0
+ 20 578
= 7870 7871
+ 124 0
= 7873 7348
all 7874
spec 26 8 565
spec 7875 225 7876
spec 7872 6202 7877
subst 7841 7847 7843 7869 7878
subst 7841 7843 7834 7845 7879
+ 7529 102
+ 7531 2604
= 7882 7870
refl 7881
law 7884
subst 7883 102 6202 7083 7885
+ 0 2604
= 7836 7887
refl 7835
law 7889
subst 7888 7504 7529 7664 7890
subst 7838 7881 7839 7886 7891
subst 7838 7839 7834 7880 7892
subst 7837 7835 7834 7893 7890
+ 7832 16
+ 116 350
+ 7896 3356
= 7897 0
+ 0 7529
+ 101 7899
+ 8 7531
+ 116 7901
= 7902 0
+ 101 7529
+ 0 7904
+ 116 7531
+ 8 7906
= 7907 11
+ 116 28
+ 20 117
= 7909 7910
spec 7093 8 7094
spec 7911 225 7912
refl 7905
law 7914
subst 7908 7904 7833 7913 7915
+ 116 11
+ 8 117
= 7917 7918
spec 7093 0 7094
spec 7919 7529 7920
subst 7903 7905 7834 7916 7921
+ 225 16
+ 101 7923
+ 350 3356
+ 116 7925
= 7926 117
= 7925 0
+ 0 7504
+ 8 4124
= 7930 11
refl 7929
law 7932
subst 7931 7504 7529 7664 7933
spec 6105 8 7864
subst 7928 7929 7899 7934 7935
refl 7924
law 7937
subst 7927 7923 7899 7936 7938
+ 7896 0
+ 116 578
= 7940 7941
+ 7504 0
= 7943 7090
all 7944
spec 26 101 565
spec 7945 225 7946
spec 7942 16 7947
subst 7898 7924 7900 7939 7948
subst 7898 7900 7834 7922 7949
+ 7832 11
+ 7896 21
= 7952 7940
refl 7951
law 7954
subst 7953 11 16 7321 7955
+ 0 21
= 7828 7957
refl 7825
law 7959
subst 7958 7813 7832 7855 7960
subst 7831 7951 7895 7956 7961
subst 7831 7895 7834 7950 7962
subst 7831 7834 7835 7894 7963
subst 7830 102 20 7519 7964
subst 7829 7504 116 7509 7965
mp 7826 7827 7966
intro 7967
mp 7824 565 7968
intro 7969
gen 7970
mp 105 565 7971
intro 7972
dne 7973
mp 7818 565 7974
intro 7975
gen 7976
mp 120 565 7977
intro 7978
dne 7979
intro 7980
intro 7981
gen 7982
gen 7983
gen 7984
gen 7985
mp 134 7812 7986
intro 7987
= 117 20
imp 7989 83
all 7990
imp 7991 83
= 7917 20
spec 6432 11 565
+ 225 21
= 7995 0
= 7995 16
= 0 3609
refl 2604
law 7999
subst 7998 2604 101 565 8000
refl 101
law 8002
subst 5013 101 2604 8001 8003
+ 0 7532
+ 2604 0
+ 3609 8
= 0 8007
= 8007 0
+ 7532 0
+ 20 225
+ 8011 8
= 8012 0
+ 8 6129
spec 35 116 7844
+ 20 7504
= 8016 28
spec 6005 0 6006
refl 7918
law 8019
subst 8017 117 6129 8018 8020
+ 8011 0
+ 20 515
= 8022 8023
spec 7875 116 7876
spec 8024 0 8025
subst 8013 7918 8014 8021 8026
subst 8013 8014 8005 8015 8027
= 8007 16
spec 6005 8 6006
refl 8006
law 8031
subst 8029 2604 7532 8030 8032
subst 8009 8010 8005 8028 8033
subst 8008 8006 8005 8034 8032
+ 116 16
+ 225 3356
= 8037 0
+ 8 3609
= 8039 11
refl 7887
law 8041
subst 8040 2604 7532 8030 8042
spec 6106 0 6107
spec 7092 8 8044
subst 8038 7887 8005 8043 8045
= 7995 515
refl 7917
law 8048
subst 8047 11 16 7321 8049
subst 7996 8036 8005 8046 8050
subst 7996 8005 8006 8035 8051
subst 7997 2604 101 8004 8052
subst 7996 102 20 7519 8053
mp 7993 7994 8054
intro 8055
mp 6434 565 8056
intro 8057
gen 8058
mp 105 565 8059
intro 8060
dne 8061
mp 7992 565 8062
intro 8063
gen 8064
mp 105 565 8065
intro 8066
dne 8067
intro 8068
intro 8069
gen 8070
gen 8071
gen 8072
mp 115 7988 8073
intro 8074
= 1005 0
spec 95 1 565
= 1910 0
subst 8078 8 0 565 1007
mp 8076 8077 8079
intro 8080
intro 8081
gen 8082
gen 8083
mp 100 8075 8084
intro 8085
spec 89 0 565
mp 6 8087 5206
intro 8088
gen 8089
mp 92 8086 8090
intro 8091
spec 84 1 565
mp 3 8093 1118
intro 8094
gen 8095
mp 87 8092 8096
intro 8097
* 333 8
= 8099 0
* 0 21
* 8 333
= 8102 0
+ 5099 64
+ 7495 7538
= 8105 0
+ 70 64
+ 137 7538
= 8108 4963
spec 66 0 565
spec 65 8 8110
refl 8107
law 8112
subst 8109 64 59 8111 8113
+ 0 7538
= 8105 8115
spec 65 20 8110
refl 8104
law 8118
subst 8116 5099 70 8117 8119
subst 8106 8107 77 8114 8120
* 8 102
+ 7495 59
= 8122 8123
spec 74 0 565
spec 73 20 8125
spec 8124 8 8126
subst 8103 8104 77 8121 8127
* 333 0
* 0 333
= 8129 8130
spec 66 21 565
spec 8131 0 8132
subst 8100 8101 77 8128 8133
gen 8134
gen 8135
gen 8136
mp 81 8098 8137
intro 8138
* 20 7295
* 20 173
+ 69 8141
= 8140 8142
imp 72 8143
all 8144
* 8 2
+ 59 4886
= 8146 8147
ind 72
* 20 1005
= 8150 0
= 69 0
+ 59 1
+ 69 1
= 8154 394
= 0 4890
refl 4886
law 8157
subst 8156 4886 1 4895 8158
refl 8153
law 8160
subst 8155 1 4886 8159 8161
= 0 8154
add0 59
law 8164
subst 8163 8153 59 8165 8161
subst 8152 8153 8147 8162 8166
= 8150 70
refl 8146
law 8169
subst 8168 2 0 1118 8170
subst 8151 59 8147 8167 8171
mp 8148 8149 8172
* 101 7307
= 8174 0
* 20 12
s 21
* 101 8177
= 8178 0
+ 68 20
* 101 21
+ 8181 101
= 8182 0
+ 71 20
+ 414 137
+ 8185 101
= 8186 0
+ 70 20
+ 69 8188
+ 137 101
+ 414 8190
= 8191 415
* 101 9
= 0 8193
mulS 20 0
law 8195
refl 8141
law 8197
subst 8194 8141 8188 8196 8198
refl 8189
law 8200
subst 8192 8188 8141 8199 8201
+ 8185 0
+ 414 4963
= 8203 8204
+ 5265 0
+ 252 11
= 8206 8207
all 8208
spec 26 69 565
spec 8209 70 8210
spec 8205 20 8211
subst 8187 8189 8142 8202 8212
= 8182 6202
refl 8180
law 8215
subst 8214 68 71 565 8216
subst 8183 8184 8142 8213 8217
mulS 20 11
law 8219
subst 8179 8180 8142 8218 8220
= 8174 292
addS 8 0
law 8223
refl 8140
law 8225
subst 8222 7295 12 8224 8226
subst 8175 8176 8142 8221 8227
intro 8228
gen 8229
mp 8145 8173 8230
gen 8231
gen 8232
mp 75 8139 8233
intro 8234
* 8 173
* 173 8
= 8236 8237
imp 65 8238
all 8239
= 4330 51
ind 65
= 4886 0
= 0 662
refl 51
law 8245
subst 8244 51 1 1019 8246
mul0 0
law 8248
subst 8243 1 51 8247 8249
mp 8241 8242 8250
* 20 9
= 8252 0
+ 59 8
+ 69 20
= 8255 0
+ 64 8
* 9 20
= 0 8258
spec 62 0 565
spec 61 8 8260
refl 8237
law 8262
subst 8259 8237 8257 8261 8263
= 8255 45
refl 8254
law 8266
subst 8265 59 64 565 8267
subst 8256 8257 8237 8264 8268
mulS 8 0
law 8270
subst 8253 8254 8237 8269 8271
intro 8272
gen 8273
mp 8240 8251 8274
gen 8275
mp 67 8235 8276
intro 8277
* 9 173
+ 8236 173
= 8279 8280
imp 61 8281
all 8282
+ 4330 1
= 5762 8284
ind 61
= 5766 0
= 0 4887
add0 4330
law 8289
refl 8284
law 8291
subst 8288 8284 4330 8290 8292
= 0 4886
refl 4330
law 8295
subst 8294 4330 1 8249 8296
subst 2155 4330 8284 8293 8297
subst 8287 1 8284 8298 5770
mp 8285 8286 8299
* 148 9
= 8301 0
+ 6455 148
= 8303 0
+ 60 9
+ 69 8
+ 8306 148
= 8307 0
+ 60 8
s 8309
+ 8306 20
s 8311
= 8312 0
+ 8254 0
s 8314
+ 8255 8
s 8316
= 8317 0
+ 8254 173
+ 8255 9
= 8320 3035
= 0 8252
refl 8236
law 8323
subst 8322 8236 8254 8271 8324
refl 8319
law 8326
subst 8321 8254 8236 8325 8327
= 0 8320
addS 8254 0
law 8330
subst 8329 8319 8315 8331 8327
subst 8318 8319 8280 8328 8332
= 8312 173
+ 8306 0
+ 394 8
= 8335 8336
+ 5197 0
+ 415 8
= 8338 8339
all 8340
spec 32 59 565
spec 8341 0 8342
spec 8337 8 8343
refl 8310
law 8345
subst 8334 8309 8314 8344 8346
subst 8313 8315 8280 8333 8347
addS 60 8
law 8349
subst 8308 8310 8280 8348 8350
= 8303 7300
subst 8352 58 60 565 5906
subst 8304 8305 8280 8351 8353
mulS 9 0
law 8355
subst 8302 5904 8280 8354 8356
intro 8357
gen 8358
mp 8283 8300 8359
gen 8360
mp 63 8278 8361
intro 8362
* 54 173
= 8364 173
imp 56 8365
all 8366
* 54 1
= 8368 1
ind 56
mul0 54
law 8371
mp 8369 8370 8372
* 54 9
= 8374 0
= 660 0
s 920
s 853
= 8378 0
s 55
s 654
= 8381 173
refl 8380
law 8383
subst 8382 55 0 565 8384
= 8378 173
add0 55
law 8387
refl 8377
law 8389
subst 8386 920 55 8388 8390
subst 8379 8380 173 8385 8391
addS 55 1
law 8393
subst 8376 8377 173 8392 8394
mulS 54 0
law 8396
subst 8375 758 173 8395 8397
intro 8398
gen 8399
mp 8367 8373 8400
mp 57 8363 8401
intro 8402
* 1 173
= 8404 1
imp 52 8405
all 8406
* 1 1
= 8408 1
ind 52
mul0 1
law 8411
mp 8409 8410 8412
* 1 9
= 8414 0
= 1032 0
add0 51
law 8417
subst 8416 51 1 565 8418
mulS 1 0
law 8420
subst 8415 1077 1 8419 8421
intro 8422
gen 8423
mp 8407 8413 8424
mp 53 8403 8425
intro 8426
= 102 28
imp 8428 6230
= 117 11
imp 8430 2487
all 8431
spec 43 20 565
spec 8432 8 8433
spec 8429 0 8434
= 124 0
= 7390 0
subst 8437 16 11 4933 565
subst 8436 45 11 8438 7433
mp 39 8435 8439
intro 8440
gen 8441
gen 8442
gen 8443
mp 50 8427 8444
intro 8445
+ 20 173
= 8447 7295
imp 8448 40
imp 41 8449
all 8450
= 1005 2
imp 8452 93
ind 41
subst 8078 2 0 1118 565
subst 269 1005 0 8455 7314
intro 8456
mp 8453 8454 8457
= 7385 12
inj 28 11
law 8460
+ 101 9
= 8462 0
subst 8463 7295 12 8224 565
= 0 8462
addS 20 0
law 8466
refl 8447
law 8468
subst 8465 8447 7385 8467 8469
subst 7388 8447 12 8464 8470
mp 8459 8461 8471
mp 39 565 8472
intro 8473
intro 8474
gen 8475
mp 8451 8458 8476
gen 8477
gen 8478
mp 44 8446 8479
intro 8480
+ 101 21
= 8482 0
+ 333 8
= 8484 0
+ 3348 0
+ 20 102
= 8486 8487
spec 7875 20 7876
spec 8488 0 8489
= 8484 16
spec 7401 8 7402
refl 22
law 8493
subst 8491 21 3356 8492 8494
subst 8485 3357 34 8490 8495
= 0 8484
+ 101 28
= 3301 8498
= 8006 7917
all 8500
spec 26 20 565
spec 8501 8 8502
spec 8499 0 8503
subst 8497 22 23 8504 8494
subst 8483 22 34 8496 8505
gen 8506
gen 8507
gen 8508
mp 38 8481 8509
intro 8510
+ 20 16
+ 124 20
= 0 8513
spec 8501 0 8502
spec 7874 8 8515
refl 29
law 8517
subst 8514 29 8512 8516 8518
= 8482 102
refl 23
law 8521
subst 8520 11 16 7321 8522
subst 8483 8512 29 8519 8523
subst 8485 23 29 8524 8504
gen 8525
gen 8526
gen 8527
mp 33 8511 8528
intro 8529
+ 21 173
+ 20 7295
= 8531 8532
imp 24 8533
all 8534
+ 11 1
+ 8 2
= 8536 8537
ind 24
+ 21 1
= 8540 0
= 21 28
= 0 1005
refl 2
law 8544
subst 8543 2 0 1118 8545
refl 11
law 8547
subst 8542 0 2 8546 8548
add0 11
law 8550
subst 8541 11 8537 8549 8551
mp 8538 8539 8552
+ 333 9
= 8554 0
s 22
s 8484
= 8557 0
s 23
s 8482
= 8560 0
+ 20 12
+ 101 8177
= 8563 102
= 0 7307
subst 8565 7295 12 8224 7358
refl 8562
law 8567
subst 8564 12 7295 8566 8568
= 0 8563
addS 20 11
law 8571
subst 8570 8562 8559 8572 8568
subst 8561 8562 8532 8569 8573
= 8557 173
refl 8556
law 8576
subst 8575 22 23 565 8577
subst 8558 8559 8532 8574 8578
addS 21 0
law 8580
subst 8555 8556 8532 8579 8581
intro 8582
gen 8583
mp 8535 8553 8584
gen 8585
gen 8586
mp 27 8530 8587
intro 8588
+ 173 8
= 7295 8590
imp 17 8591
all 8592
= 2 5
ind 17
= 0 999
refl 5
law 8597
subst 8596 5 0 5206 8598
subst 8076 0 5 8599 1118
mp 8594 8595 8600
= 8177 0
s 16
+ 9 20
= 0 8604
spec 14 0 565
spec 13 8 8606
refl 8590
law 8608
subst 8605 8590 8603 8607 8609
= 8177 173
refl 12
law 8612
subst 8611 11 16 565 8613
subst 8602 8603 8590 8610 8614
subst 7308 12 8590 8615 8224
intro 8616
gen 8617
mp 8593 8601 8618
gen 8619
mp 19 8589 8620
intro 8621
s 7295
= 644 8623
imp 13 8624
all 8625
+ 173 1
= 8627 6181
ind 13
+ 9 1
= 8630 0
subst 7249 0 2 8546 7271
add0 173
law 8633
subst 8631 173 6181 8632 8634
mp 8628 8629 8635
s 10
s 7309
= 8638 0
s 12
s 8177
= 8641 173
refl 8640
law 8643
subst 8642 12 7295 8566 8644
= 8638 173
refl 8637
law 8647
subst 8646 10 12 565 8648
subst 8639 8640 8623 8645 8649
addS 9 0
law 8651
subst 659 8637 8623 8650 8652
intro 8653
gen 8654
mp 8626 8636 8655
gen 8656
mp 15 8622 8657
intro 8658
+ 1 173
= 8660 173
imp 6 8661
all 8662
ind 6
mp 859 8664 1124
+ 1 9
= 8666 0
= 2987 173
refl 3036
law 8669
subst 8668 5 0 565 8670
addS 1 0
law 8672
subst 8667 3036 173 8671 8673
intro 8674
gen 8675
mp 8663 8665 8676
mp 7 8659 8677
intro 8678
gen 1118
mp 4 8679 8680"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 4
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 4 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) * n6) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = 0) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = 0)) → ((((∀ n6 : Nat, (((0 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n3) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False)) → ((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (n0 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) * n6) + n3) = 0))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = 0)) → (((n0 + (Nat.succ 0)) + n5) = 0)) ∧ ((∃ n6 : Nat, ((0 + n6) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (n0 + (Nat.succ 0)))) → (((n1 = n3) → False) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (∃ n6 : Nat, ((n1 + n6) = n2))) ∧ ((∃ n6 : Nat, ((n1 + n6) = n2)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)))))))))))))))) :=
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
