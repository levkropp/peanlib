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
  peanis_table% "v n3
z
s 1
+ 0 2
= 3 1
v n1
= 5 0
imp 4 6
v n0
+ 2 8
v n4
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n2
s 17
+ 18 8
= 19 11
imp 20 13
all 21
imp 22 13
* 11 8
+ 24 17
= 25 10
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
+ 11 8
= 37 10
imp 38 13
all 39
imp 40 13
+ 3 8
= 42 0
imp 41 43
+ 10 8
= 45 11
imp 46 13
all 47
imp 48 13
= 8 1
imp 49 50
imp 51 13
imp 44 52
imp 53 13
s 0
+ 55 8
= 56 11
imp 57 13
all 58
imp 59 13
+ 0 8
= 61 17
imp 62 13
all 63
imp 64 13
imp 60 65
imp 54 66
imp 36 67
all 68
all 69
all 70
all 71"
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
+ 116 54
= 209 484
imp 485 83
all 486
imp 487 83
= 149 484
imp 489 83
all 490
imp 491 83
imp 488 492
+ 484 0
= 494 116
imp 495 83
all 496
imp 497 83
+ 101 54
+ 499 0
= 500 101
imp 498 501
= 117 484
imp 503 83
all 504
imp 505 83
imp 506 171
+ 484 484
= 224 508
imp 509 83
all 510
imp 511 83
imp 512 93
imp 498 513
= 28 116
imp 515 83
all 516
imp 517 83
= 11 116
imp 519 83
all 520
imp 521 83
= 224 484
imp 523 83
all 524
imp 525 83
imp 526 282
= 247 484
imp 528 83
all 529
imp 530 83
+ 225 54
= 224 532
imp 533 83
all 534
imp 535 83
= 0 116
= 117 8
imp 538 83
all 539
imp 540 83
imp 537 541
imp 536 542
+ 350 54
= 149 544
imp 545 83
all 546
imp 547 83
= 0 225
imp 549 97
imp 548 550
all 551
= 149 499
imp 553 83
all 554
imp 555 83
imp 459 97
imp 556 557
all 558
all 559
imp 219 83
hyp
spec 331 0 562
spec 330 8 563
+ 499 8
+ 565 20
s 566
+ 567 0
= 568 566
imp 569 83
all 570
imp 571 83
+ 20 54
+ 573 0
+ 574 8
spec 161 575 562
+ 148 101
+ 577 9
+ 578 0
= 579 566
imp 580 83
all 581
imp 582 83
= 568 578
imp 584 83
all 585
imp 586 83
+ 484 20
+ 588 101
s 589
+ 590 0
+ 246 116
+ 592 148
= 591 593
imp 594 83
all 595
imp 596 83
+ 593 0
= 598 8
imp 599 83
all 600
imp 601 83
= 591 8
imp 603 83
all 604
imp 605 83
imp 602 606
imp 597 607
+ 532 101
+ 609 116
s 610
+ 611 0
= 612 20
imp 613 83
all 614
imp 615 83
= 612 8
imp 617 83
all 618
imp 619 83
imp 97 620
imp 616 621
all 622
+ 9 20
+ 624 173
s 575
spec 114 626 562
spec 623 625 627
spec 608 575 628
+ 626 1
= 630 625
spec 585 1 562
+ 567 1
= 633 0
* 54 8
* 54 20
s 54
+ 636 637
+ 635 638
+ 55 639
= 0 578
= 578 0
+ 636 54
+ 635 643
+ 51 644
* 1 8
+ 343 54
+ 646 647
+ 55 648
+ 645 649
+ 644 648
= 651 639
+ 1 54
= 653 54
* 54 101
+ 655 54
+ 636 656
* 1 101
+ 658 54
+ 343 659
+ 657 660
+ 655 637
+ 636 662
= 661 663
+ 51 657
+ 55 660
+ 665 666
+ 55 663
= 667 668
imp 664 669
imp 654 670
* 54 116
+ 672 54
+ 655 673
* 1 116
+ 675 54
+ 658 676
+ 674 677
= 678 8
+ 51 674
+ 55 677
+ 680 681
+ 55 8
= 682 683
imp 679 684
imp 654 685
all 686
= 653 20
* 54 225
+ 689 54
+ 672 690
* 1 225
+ 692 54
+ 675 693
+ 691 694
= 695 8
+ 51 691
+ 55 694
+ 697 698
= 699 360
imp 696 700
imp 688 701
all 702
all 703
* 54 350
+ 705 54
+ 689 706
+ 707 101
= 708 8
+ 51 707
+ 55 101
+ 710 711
= 712 360
imp 709 713
imp 688 714
all 715
all 716
all 717
+ 51 116
+ 719 711
= 720 360
imp 354 721
imp 688 722
all 723
all 724
all 725
all 726
+ 1 225
= 728 20
+ 719 358
= 730 360
imp 354 731
imp 729 732
all 733
all 734
all 735
all 736
all 737
spec 369 1 562
spec 738 54 739
spec 727 644 740
spec 718 648 741
spec 704 54 742
spec 687 639 743
spec 671 0 744
spec 6 54 562
mp 654 745 746
+ 643 647
= 748 638
+ 54 1
= 750 54
+ 656 659
= 752 662
+ 55 656
+ 51 659
+ 754 755
+ 55 662
= 756 757
imp 753 758
imp 751 759
+ 673 676
= 761 8
+ 55 673
+ 51 676
+ 763 764
= 765 683
imp 762 766
imp 751 767
all 768
= 750 20
+ 690 693
= 771 8
+ 55 690
+ 51 693
+ 773 774
= 775 360
imp 772 776
imp 770 777
all 778
all 779
+ 706 101
= 781 8
+ 55 706
+ 51 101
+ 783 784
= 785 360
imp 782 786
imp 770 787
all 788
all 789
all 790
+ 55 116
+ 792 784
= 793 360
imp 354 794
imp 770 795
all 796
all 797
all 798
all 799
+ 54 225
= 801 20
+ 792 358
= 803 360
imp 354 804
imp 802 805
all 806
all 807
all 808
all 809
all 810
spec 369 54 562
spec 811 1 812
spec 800 643 813
spec 791 647 814
spec 780 54 815
spec 769 638 816
spec 760 8 817
spec 3 54 562
mp 751 818 819
+ 54 54
= 821 637
+ 55 54
+ 51 54
+ 823 824
+ 55 637
= 825 826
imp 822 827
imp 751 828
= 821 8
= 825 683
imp 830 831
imp 751 832
all 833
= 825 360
imp 830 835
imp 770 836
all 837
all 838
+ 54 101
= 840 8
+ 823 784
= 842 360
imp 841 843
imp 770 844
all 845
all 846
all 847
spec 800 54 813
spec 848 54 849
spec 839 54 850
spec 834 637 851
spec 829 20 852
mp 751 853 819
= 821 0
s 750
= 856 173
refl 856
law 858
subst 857 750 54 819 859
addS 54 1
law 861
subst 855 856 637 860 862
mp 822 854 863
mp 749 820 864
mp 652 747 865
= 173 649
= 624 645
+ 646 657
= 577 869
= 9 0
+ 869 0
= 578 872
imp 871 873
imp 870 874
= 592 8
= 148 0
= 593 11
imp 877 878
imp 876 879
all 880
+ 223 225
= 882 8
+ 882 20
= 884 11
imp 269 885
imp 883 886
all 887
all 888
spec 339 624 562
spec 889 173 890
spec 881 645 891
spec 875 649 892
= 577 0
+ 635 647
+ 51 895
+ 636 1
+ 646 897
+ 51 898
+ 896 899
+ 895 898
= 901 644
+ 1 1
= 903 1
+ 636 659
+ 655 1
+ 343 906
+ 905 907
= 908 657
+ 51 905
+ 51 907
+ 910 911
= 912 665
imp 909 913
imp 904 914
+ 655 676
+ 672 1
+ 658 917
+ 916 918
= 919 8
+ 51 916
+ 51 918
+ 921 922
+ 51 8
= 923 924
imp 920 925
imp 904 926
all 927
= 903 20
+ 672 693
+ 689 1
+ 675 931
+ 930 932
= 933 8
+ 51 930
+ 51 932
+ 935 936
= 937 360
imp 934 938
imp 929 939
all 940
all 941
* 1 350
+ 943 54
+ 689 944
+ 945 101
= 946 8
+ 51 945
+ 948 784
= 949 360
imp 947 950
imp 929 951
all 952
all 953
all 954
+ 719 784
= 956 360
imp 354 957
imp 929 958
all 959
all 960
all 961
all 962
spec 738 1 739
spec 963 895 964
spec 955 898 965
spec 942 1 966
spec 928 644 967
spec 915 0 968
spec 3 1 562
mp 904 969 970
+ 647 897
= 972 643
+ 659 906
= 974 656
+ 55 659
+ 51 906
+ 976 977
= 978 754
imp 975 979
imp 751 980
+ 676 917
= 982 8
+ 55 676
+ 51 917
+ 984 985
= 986 683
imp 983 987
imp 751 988
all 989
+ 693 931
= 991 8
+ 55 693
+ 51 931
+ 993 994
= 995 360
imp 992 996
imp 770 997
all 998
all 999
+ 944 101
= 1001 8
+ 55 944
+ 1003 784
= 1004 360
imp 1002 1005
imp 770 1006
all 1007
all 1008
all 1009
spec 800 647 813
spec 1010 897 1011
spec 1000 54 1012
spec 990 643 1013
spec 981 8 1014
mp 751 1015 819
+ 55 1
+ 824 1017
= 1018 823
imp 751 1019
imp 654 1020
= 750 8
= 1018 683
imp 1022 1023
imp 654 1024
all 1025
= 1018 360
imp 1022 1027
imp 688 1028
all 1029
all 1030
+ 824 711
= 1032 360
imp 841 1033
imp 688 1034
all 1035
all 1036
all 1037
spec 727 54 740
spec 1038 1 1039
spec 1031 54 1040
spec 1026 54 1041
spec 1021 20 1042
mp 654 1043 746
mp 751 1044 819
mp 973 1016 1045
mp 902 971 1046
= 20 899
= 9 896
+ 646 905
= 148 1050
= 101 0
+ 1050 0
= 577 1053
imp 1052 1054
imp 1051 1055
= 246 8
= 116 0
= 592 11
imp 1058 1059
imp 1057 1060
all 1061
= 223 8
+ 223 20
= 1064 11
imp 269 1065
imp 1063 1066
all 1067
all 1068
spec 339 9 562
spec 1069 20 1070
spec 1062 896 1071
spec 1056 899 1072
+ 54 8
+ 54 20
= 1075 0
+ 51 648
+ 343 1
+ 635 1078
+ 51 1079
+ 1077 1080
+ 648 1079
= 1082 895
+ 658 1
+ 636 1084
+ 660 1085
= 1086 905
+ 51 660
+ 51 1085
+ 1088 1089
= 1090 910
imp 1087 1091
imp 904 1092
+ 675 1
+ 655 1094
+ 677 1095
= 1096 8
+ 51 677
+ 51 1095
+ 1098 1099
= 1100 924
imp 1097 1101
imp 904 1102
all 1103
+ 692 1
+ 672 1105
+ 694 1106
= 1107 8
+ 51 694
+ 51 1106
+ 1109 1110
= 1111 360
imp 1108 1112
imp 929 1113
all 1114
all 1115
+ 692 944
+ 1117 101
= 1118 8
+ 51 1117
+ 1120 784
= 1121 360
imp 1119 1122
imp 929 1123
all 1124
all 1125
all 1126
spec 963 648 964
spec 1127 1079 1128
spec 1116 1 1129
spec 1104 895 1130
spec 1093 0 1131
mp 904 1132 970
+ 647 1078
= 1134 647
+ 659 1084
= 1136 659
+ 55 1084
+ 755 1138
= 1139 976
imp 1137 1140
imp 654 1141
+ 676 1094
= 1143 8
+ 55 1094
+ 764 1145
= 1146 683
imp 1144 1147
imp 654 1148
all 1149
+ 693 1105
= 1151 8
+ 55 1105
+ 774 1153
= 1154 360
imp 1152 1155
imp 688 1156
all 1157
all 1158
+ 51 944
+ 1160 711
= 1161 360
imp 1002 1162
imp 688 1163
all 1164
all 1165
all 1166
spec 727 647 740
spec 1167 1078 1168
spec 1159 54 1169
spec 1150 647 1170
spec 1142 8 1171
mp 654 1172 746
+ 51 1
+ 824 1174
= 1175 824
imp 751 1176
imp 904 1177
= 1175 924
imp 1022 1179
imp 904 1180
all 1181
= 1175 360
imp 1022 1183
imp 929 1184
all 1185
all 1186
+ 824 784
= 1188 360
imp 841 1189
imp 929 1190
all 1191
all 1192
all 1193
spec 963 54 964
spec 1194 1 1195
spec 1187 1 1196
spec 1182 54 1197
spec 1178 20 1198
mp 904 1199 970
mp 751 1200 819
mp 1135 1173 1201
mp 1083 1133 1202
= 8 1080
= 54 1077
+ 646 660
= 54 1206
+ 1206 0
= 1075 1208
imp 269 1209
imp 1207 1210
= 54 8
= 840 11
imp 1052 1213
imp 1212 1214
all 1215
= 1075 11
imp 269 1217
imp 1212 1218
all 1219
all 1220
spec 339 54 562
spec 1221 8 1222
spec 1216 1077 1223
spec 1211 1080 1224
= 54 648
= 54 0
+ 646 0
= 54 1228
imp 1227 1229
spec 348 0 562
spec 347 54 1231
spec 1230 648 1232
= 54 647
= 54 344
imp 1227 1235
+ 658 0
= 8 1237
imp 93 1238
all 1239
spec 348 8 562
spec 1240 54 1241
spec 1236 647 1242
= 54 54
= 54 1237
imp 1227 1245
+ 675 0
= 8 1247
imp 93 1248
all 1249
spec 348 20 562
spec 1250 54 1251
spec 1246 54 1252
refl 54
law 1254
mp 1244 1253 1255
mp 1234 1243 1256
mp 1226 1233 1257
mp 1205 1225 1258
+ 646 1085
= 0 1260
= 1260 0
+ 1 8
spec 6 8 562
+ 1 1079
+ 1 1085
= 1266 5
= 1085 0
+ 8 1
add0 8
law 1270
+ 8 1078
+ 20 1084
= 1273 28
= 1084 0
add0 1
law 1276
= 1084 2
spec 52 20 562
refl 1078
law 1280
subst 1278 343 1 1279 1281
subst 1275 903 1 1277 1282
refl 1272
law 1284
subst 1274 1078 1 1283 1285
+ 0 1084
= 1085 1287
spec 56 8 562
refl 1079
law 1290
subst 1288 635 8 1289 1291
subst 1268 1272 1269 1286 1292
subst 1268 1269 8 1271 1293
refl 1265
law 1295
subst 1267 1079 8 1294 1296
+ 0 1085
= 1260 1298
spec 52 0 562
refl 1080
law 1301
subst 1299 51 1 1300 1302
subst 1262 1265 1263 1297 1303
subst 1262 1263 8 1264 1304
subst 1261 1080 8 1305 1302
mp 1204 1259 1306
subst 1076 1081 896 1203 1307
spec 341 8 562
subst 877 1074 896 1308 1309
mp 1049 1073 1310
+ 646 907
= 0 1312
= 1312 0
+ 1 20
spec 6 20 562
+ 1 898
+ 1 907
= 1318 5
= 907 0
+ 1 897
+ 1 906
= 1322 5
= 906 0
+ 20 1
add0 20
law 1326
= 906 2
spec 56 20 562
refl 897
law 1330
subst 1328 636 20 1329 1331
subst 1324 1325 20 1327 1332
refl 1321
law 1334
subst 1323 897 20 1333 1335
+ 0 906
= 907 1337
spec 52 8 562
refl 898
law 1340
subst 1338 646 1 1339 1341
subst 1320 1321 1315 1336 1342
subst 1320 1315 20 1316 1343
refl 1317
law 1345
subst 1319 898 20 1344 1346
+ 0 907
= 1312 1348
refl 899
law 1350
subst 1349 51 1 1300 1351
subst 1314 1317 1315 1347 1352
subst 1314 1315 20 1316 1353
subst 1313 899 20 1354 1351
mp 1048 1311 1355
subst 894 900 645 1047 1356
mp 868 893 1357
= 1074 0
+ 646 1078
+ 55 1360
+ 1077 1361
+ 648 1360
= 1363 648
+ 343 1084
+ 660 1365
= 1366 660
+ 55 1365
+ 1088 1368
= 1369 666
imp 1367 1370
imp 654 1371
+ 658 1094
+ 677 1373
= 1374 8
+ 55 1373
+ 1098 1376
= 1377 683
imp 1375 1378
imp 654 1379
all 1380
+ 675 1105
+ 694 1382
= 1383 8
+ 55 1382
+ 1109 1385
= 1386 360
imp 1384 1387
imp 688 1388
all 1389
all 1390
+ 1120 711
= 1392 360
imp 1119 1393
imp 688 1394
all 1395
all 1396
all 1397
spec 727 648 740
spec 1398 1360 1399
spec 1391 54 1400
spec 1381 648 1401
spec 1372 0 1402
mp 654 1403 746
+ 51 1084
+ 755 1405
= 1406 755
imp 1137 1407
imp 904 1408
+ 51 1094
+ 764 1410
= 1411 924
imp 1144 1412
imp 904 1413
all 1414
+ 51 1105
+ 774 1416
= 1417 360
imp 1152 1418
imp 929 1419
all 1420
all 1421
+ 1160 784
= 1423 360
imp 1002 1424
imp 929 1425
all 1426
all 1427
all 1428
spec 963 647 964
spec 1429 1078 1430
spec 1422 1 1431
spec 1415 647 1432
spec 1409 8 1433
mp 904 1434 970
mp 1135 1435 1201
mp 1364 1404 1436
= 0 1361
= 1074 1208
imp 93 1439
imp 1207 1440
spec 1221 0 1222
spec 1220 1077 1442
spec 1441 1361 1443
mp 1205 1444 1258
+ 635 1365
= 0 1446
= 1446 0
add0 0
law 1449
+ 0 1360
+ 8 1365
= 1452 11
= 1365 0
+ 1 1078
+ 1 1084
= 1456 5
refl 1455
law 1458
subst 1457 1078 1 1283 1459
= 1365 1287
refl 1360
law 1462
subst 1461 646 1 1339 1463
subst 1454 1455 903 1460 1464
subst 1454 903 1 1277 1465
refl 1451
law 1467
subst 1453 1360 1 1466 1468
+ 0 1365
= 1446 1470
spec 56 0 562
refl 1361
law 1473
subst 1471 55 0 1472 1474
subst 1448 1451 2 1469 1475
subst 1448 2 0 1450 1476
subst 1447 1361 0 1477 1474
mp 1438 1445 1478
subst 1359 1362 649 1437 1479
spec 341 0 562
subst 871 209 649 1480 1481
mp 867 1358 1482
subst 642 650 640 866 1483
refl 625
law 1485
subst 641 625 640 1484 1486
+ 51 1360
+ 640 1488
+ 639 1360
= 1490 639
+ 663 1365
= 1492 663
+ 51 1365
+ 668 1494
= 1495 668
imp 1493 1496
imp 751 1497
+ 672 637
+ 655 1499
+ 1500 1373
= 1501 8
+ 55 1500
+ 51 1373
+ 1503 1504
= 1505 683
imp 1502 1506
imp 751 1507
all 1508
+ 689 637
+ 672 1510
+ 1511 1382
= 1512 8
+ 55 1511
+ 51 1382
+ 1514 1515
= 1516 360
imp 1513 1517
imp 770 1518
all 1519
all 1520
+ 705 637
+ 689 1522
+ 1523 101
= 1524 8
+ 55 1523
+ 1526 784
= 1527 360
imp 1525 1528
imp 770 1529
all 1530
all 1531
all 1532
spec 800 639 813
spec 1533 1360 1534
spec 1521 54 1535
spec 1509 639 1536
spec 1498 0 1537
mp 751 1538 819
+ 638 1078
= 1540 638
+ 662 1084
= 1542 662
+ 757 1405
= 1544 757
imp 1543 1545
imp 751 1546
+ 1499 1094
= 1548 8
+ 55 1499
+ 1550 1410
= 1551 683
imp 1549 1552
imp 751 1553
all 1554
+ 1510 1105
= 1556 8
+ 55 1510
+ 1558 1416
= 1559 360
imp 1557 1560
imp 770 1561
all 1562
all 1563
+ 1522 101
= 1565 8
+ 55 1522
+ 1567 784
= 1568 360
imp 1566 1569
imp 770 1570
all 1571
all 1572
all 1573
spec 800 638 813
spec 1574 1078 1575
spec 1564 54 1576
spec 1555 638 1577
spec 1547 8 1578
mp 751 1579 819
+ 637 1
= 1581 637
+ 826 1174
= 1583 826
imp 1582 1584
imp 751 1585
= 1581 8
= 1583 683
imp 1587 1588
imp 751 1589
all 1590
= 1583 360
imp 1587 1592
imp 770 1593
all 1594
all 1595
+ 637 101
= 1597 8
+ 826 784
= 1599 360
imp 1598 1600
imp 770 1601
all 1602
all 1603
all 1604
spec 800 637 813
spec 1605 1 1606
spec 1596 54 1607
spec 1591 637 1608
spec 1586 20 1609
mp 751 1610 819
spec 3 637 562
mp 1582 1611 1612
mp 1541 1580 1613
mp 1491 1539 1614
= 1 1488
= 626 640
+ 635 663
= 567 1618
= 1 0
+ 1618 0
= 633 1621
imp 1620 1622
imp 1619 1623
= 590 8
+ 590 1
= 1626 11
imp 1620 1627
imp 1625 1628
all 1629
= 611 8
+ 611 20
= 1632 11
imp 269 1633
imp 1631 1634
all 1635
all 1636
spec 339 626 562
spec 1637 1 1638
spec 1630 640 1639
spec 1624 1488 1640
= 567 0
+ 54 575
+ 54 566
= 1644 0
+ 55 644
+ 1077 1646
+ 648 644
= 1648 639
+ 660 657
= 1650 663
+ 55 657
+ 1088 1652
= 1653 668
imp 1651 1654
imp 654 1655
+ 677 674
= 1657 8
+ 55 674
+ 1098 1659
= 1660 683
imp 1658 1661
imp 654 1662
all 1663
+ 694 691
= 1665 8
+ 55 691
+ 1109 1667
= 1668 360
imp 1666 1669
imp 688 1670
all 1671
all 1672
spec 1398 644 1399
spec 1673 54 1674
spec 1664 639 1675
spec 1656 0 1676
mp 654 1677 746
+ 647 643
= 1679 638
+ 659 656
= 1681 662
+ 755 754
= 1683 757
imp 1682 1684
imp 654 1685
+ 676 673
= 1687 8
+ 764 763
= 1689 683
imp 1688 1690
imp 654 1691
all 1692
+ 693 690
= 1694 8
+ 774 773
= 1696 360
imp 1695 1697
imp 688 1698
all 1699
all 1700
spec 1167 643 1168
spec 1701 54 1702
spec 1693 638 1703
spec 1686 8 1704
mp 654 1705 746
+ 824 823
= 1707 826
imp 822 1708
imp 654 1709
= 1707 683
imp 830 1711
imp 654 1712
all 1713
= 1707 360
imp 830 1715
imp 688 1716
all 1717
all 1718
spec 1038 54 1039
spec 1719 54 1720
spec 1714 637 1721
spec 1710 20 1722
mp 654 1723 746
mp 822 1724 863
mp 1680 1706 1725
mp 1649 1678 1726
= 575 1646
= 566 0
= 1644 1208
imp 1729 1730
imp 1207 1731
= 589 0
+ 54 589
= 1734 11
imp 1733 1735
imp 1212 1736
all 1737
spec 1221 575 1222
spec 1738 1077 1739
spec 1732 1646 1740
mp 1205 1741 1258
+ 646 643
+ 55 1743
+ 1744 1080
+ 1743 1079
= 1746 644
+ 343 656
+ 1748 1085
= 1749 657
+ 55 1748
+ 1751 1089
= 1752 1652
imp 1750 1753
imp 751 1754
+ 658 673
+ 1756 1095
= 1757 8
+ 55 1756
+ 1759 1099
= 1760 683
imp 1758 1761
imp 751 1762
all 1763
+ 675 690
+ 1765 1106
= 1766 8
+ 55 1765
+ 1768 1110
= 1769 360
imp 1767 1770
imp 770 1771
all 1772
all 1773
+ 692 706
+ 1775 101
= 1776 8
+ 55 1775
+ 1778 784
= 1779 360
imp 1777 1780
imp 770 1781
all 1782
all 1783
all 1784
spec 800 1743 813
spec 1785 1079 1786
spec 1774 54 1787
spec 1764 644 1788
spec 1755 0 1789
mp 751 1790 819
+ 643 1078
= 1792 643
+ 656 1084
= 1794 656
+ 51 656
+ 1796 1138
= 1797 754
imp 1795 1798
imp 654 1799
+ 673 1094
= 1801 8
+ 51 673
+ 1803 1145
= 1804 683
imp 1802 1805
imp 654 1806
all 1807
+ 690 1105
= 1809 8
+ 51 690
+ 1811 1153
= 1812 360
imp 1810 1813
imp 688 1814
all 1815
all 1816
+ 51 706
+ 1818 711
= 1819 360
imp 782 1820
imp 688 1821
all 1822
all 1823
all 1824
spec 727 643 740
spec 1825 1078 1826
spec 1817 54 1827
spec 1808 643 1828
spec 1800 8 1829
mp 654 1830 746
+ 823 1174
= 1832 823
imp 751 1833
imp 751 1834
= 1832 683
imp 1022 1836
imp 751 1837
all 1838
= 1832 360
imp 1022 1840
imp 770 1841
all 1842
all 1843
spec 848 1 849
spec 1844 54 1845
spec 1839 54 1846
spec 1835 20 1847
mp 751 1848 819
mp 751 1849 819
mp 1793 1831 1850
mp 1747 1791 1851
= 574 1744
+ 635 1748
= 565 1854
+ 1854 0
= 566 1856
imp 269 1857
imp 1855 1858
= 588 8
= 589 11
imp 1052 1861
imp 1860 1862
all 1863
= 609 8
+ 609 20
= 1866 11
imp 269 1867
imp 1865 1868
all 1869
all 1870
spec 339 574 562
spec 1871 8 1872
spec 1864 1744 1873
spec 1859 1080 1874
= 565 0
+ 51 1743
+ 1877 1361
+ 1743 1360
= 1879 1743
+ 1748 1365
= 1881 1748
+ 51 1748
+ 1883 1368
= 1884 1751
imp 1882 1885
imp 654 1886
+ 1756 1373
= 1888 8
+ 51 1756
+ 1890 1376
= 1891 683
imp 1889 1892
imp 654 1893
all 1894
+ 1765 1382
= 1896 8
+ 51 1765
+ 1898 1385
= 1899 360
imp 1897 1900
imp 688 1901
all 1902
all 1903
+ 51 1775
+ 1905 711
= 1906 360
imp 1777 1907
imp 688 1908
all 1909
all 1910
all 1911
spec 727 1743 740
spec 1912 1360 1913
spec 1904 54 1914
spec 1895 1743 1915
spec 1887 0 1916
mp 654 1917 746
+ 1796 1405
= 1919 1796
imp 1795 1920
imp 904 1921
+ 1803 1410
= 1923 924
imp 1802 1924
imp 904 1925
all 1926
+ 1811 1416
= 1928 360
imp 1810 1929
imp 929 1930
all 1931
all 1932
+ 1818 784
= 1934 360
imp 782 1935
imp 929 1936
all 1937
all 1938
all 1939
spec 963 643 964
spec 1940 1078 1941
spec 1933 1 1942
spec 1927 643 1943
spec 1922 8 1944
mp 904 1945 970
mp 1793 1946 1850
mp 1880 1918 1947
= 573 1877
+ 646 1748
= 499 1950
+ 1950 0
= 565 1952
imp 93 1953
imp 1951 1954
= 484 8
= 588 11
imp 269 1957
imp 1956 1958
all 1959
= 532 8
+ 532 20
= 1962 11
imp 269 1963
imp 1961 1964
all 1965
all 1966
spec 339 573 562
spec 1967 0 1968
spec 1960 1877 1969
spec 1955 1361 1970
= 499 0
+ 899 1077
+ 898 648
= 1974 1743
+ 907 660
= 1976 1748
+ 911 1088
= 1978 1883
imp 1977 1979
imp 904 1980
+ 918 677
= 1982 8
+ 922 1098
= 1984 924
imp 1983 1985
imp 904 1986
all 1987
+ 932 694
= 1989 8
+ 936 1109
= 1991 360
imp 1990 1992
imp 929 1993
all 1994
all 1995
+ 705 1
+ 692 1997
+ 1998 101
= 1999 8
+ 51 1998
+ 2001 784
= 2002 360
imp 2000 2003
imp 929 2004
all 2005
all 2006
all 2007
spec 963 898 964
spec 2008 648 2009
spec 1996 1 2010
spec 1988 1743 2011
spec 1981 0 2012
mp 904 2013 970
+ 897 647
= 2015 643
+ 906 659
= 2017 656
+ 977 755
= 2019 1796
imp 2018 2020
imp 904 2021
+ 917 676
= 2023 8
+ 985 764
= 2025 924
imp 2024 2026
imp 904 2027
all 2028
+ 931 693
= 2030 8
+ 994 774
= 2032 360
imp 2031 2033
imp 929 2034
all 2035
all 2036
+ 1997 101
= 2038 8
+ 51 1997
+ 2040 784
= 2041 360
imp 2039 2042
imp 929 2043
all 2044
all 2045
all 2046
spec 963 897 964
spec 2047 647 2048
spec 2037 1 2049
spec 2029 643 2050
spec 2022 8 2051
mp 904 2052 970
+ 1017 824
= 2054 823
imp 654 2055
imp 751 2056
= 653 8
= 2054 683
imp 2058 2059
imp 751 2060
all 2061
= 2054 360
imp 2058 2063
imp 770 2064
all 2065
all 2066
+ 1 101
= 2068 8
+ 1017 784
= 2070 360
imp 2069 2071
imp 770 2072
all 2073
all 2074
all 2075
spec 800 1 813
spec 2076 54 2077
spec 2067 54 2078
spec 2062 54 2079
spec 2057 20 2080
mp 751 2081 819
mp 654 2082 746
mp 2016 2053 2083
mp 1975 2014 2084
= 101 1312
+ 1312 0
= 499 2087
imp 1227 2088
imp 2086 2089
= 116 8
= 484 11
imp 1227 2092
imp 2091 2093
all 2094
= 225 8
+ 225 20
= 2097 11
imp 269 2098
imp 2096 2099
all 2100
all 2101
spec 339 20 562
spec 2102 54 2103
spec 2095 899 2104
spec 2090 1077 2105
mp 1048 2106 1355
mp 1205 2107 1258
subst 1972 1973 1877 2085 2108
mp 1949 1971 2109
mp 1438 2110 1478
subst 1876 1878 1744 1948 2111
mp 1853 1875 2112
mp 1204 2113 1306
subst 1729 1745 1646 1852 2114
mp 1728 1742 2115
subst 1645 1647 640 1727 2116
spec 341 575 562
subst 1642 1643 640 2117 2118
mp 1617 1641 2119
= 1 1360
= 1 1228
imp 1620 2122
spec 347 1 1231
spec 2123 1360 2124
= 1 1078
= 1 344
imp 1620 2127
spec 1240 1 1241
spec 2128 1078 2129
= 1 1
= 1 1237
imp 1620 2132
spec 1250 1 1251
spec 2133 1 2134
refl 1
law 2136
mp 2131 2135 2137
mp 2126 2130 2138
mp 2121 2125 2139
mp 1616 2120 2140
subst 634 1489 640 1615 2141
subst 634 640 625 1487 2142
mp 631 632 2143
intro 2144
mp 587 629 2145
+ 577 0
= 2147 565
imp 2148 83
all 2149
imp 2150 83
+ 592 0
= 2152 588
imp 2153 83
all 2154
imp 2155 83
+ 588 8
= 598 2157
imp 2158 83
all 2159
imp 2160 83
imp 166 2161
imp 2156 2162
+ 882 0
= 2164 609
imp 2165 83
all 2166
imp 2167 83
+ 884 0
+ 609 8
= 2169 2170
imp 2171 83
all 2172
imp 2173 83
imp 97 2174
imp 2168 2175
all 2176
+ 226 350
+ 2178 0
= 2179 101
imp 2180 83
all 2181
imp 2182 83
+ 2178 20
+ 2184 0
= 2185 124
imp 2186 83
all 2187
imp 2188 83
imp 97 2189
imp 2183 2190
all 2191
all 2192
spec 133 624 562
spec 2193 574 2194
spec 2177 173 2195
spec 2163 8 2196
+ 484 8
= 2152 2198
imp 2199 83
all 2200
imp 2201 83
imp 541 2202
imp 531 2203
+ 1064 0
+ 532 8
= 2205 2206
imp 2207 83
all 2208
imp 2209 83
imp 97 2210
imp 536 2211
all 2212
+ 226 0
= 2214 101
imp 2215 83
all 2216
imp 2217 83
+ 226 20
+ 2219 0
= 2220 124
imp 2221 83
all 2222
imp 2223 83
imp 97 2224
imp 2218 2225
all 2226
all 2227
spec 133 9 562
spec 2228 573 2229
spec 2213 20 2230
spec 2204 0 2231
mp 556 2232 562
imp 1052 541
spec 99 20 562
spec 2234 0 2235
= 0 8
refl 0
law 2238
subst 2237 0 20 562 2239
mp 269 2236 2240
mp 110 2233 2241
mp 2151 2197 2242
mp 219 2243 562
mp 583 2146 2244
mp 572 576 2245
intro 2246
mp 561 564 2247
intro 2248
intro 2249
gen 2250
gen 2251
gen 2252
spec 560 101 2253
spec 552 20 2254
spec 543 8 2255
mp 531 2256 562
mp 282 2257 562
intro 2258
= 10 532
imp 2260 83
all 2261
imp 2262 83
= 2214 532
imp 2264 83
all 2265
imp 2266 83
imp 2263 2267
= 10 573
imp 2269 83
all 2270
imp 2271 83
= 149 573
imp 2273 83
all 2274
imp 2275 83
imp 2272 2276
all 2277
= 574 20
imp 2279 83
all 2280
imp 2281 83
imp 2282 83
= 500 8
imp 2284 83
all 2285
imp 2286 83
imp 2287 83
= 10 499
imp 2289 83
all 2290
imp 2291 83
imp 2288 2292
+ 8 54
spec 221 2294 562
spec 2293 8 2295
= 149 20
imp 2297 83
all 2298
imp 2299 83
spec 161 8 562
= 247 499
imp 2302 83
all 2303
imp 2304 83
= 247 8
imp 2306 83
all 2307
imp 2308 83
imp 2287 2309
imp 2305 2310
= 224 20
imp 2312 83
all 2313
imp 2314 83
= 224 8
imp 2316 83
all 2317
imp 2318 83
imp 97 2319
imp 2315 2320
all 2321
spec 114 9 562
spec 2322 2294 2323
spec 2311 8 2324
+ 9 1
= 2326 2294
spec 2274 1 562
+ 148 1
= 2329 0
+ 635 54
+ 51 2331
= 0 573
= 573 0
+ 635 1
+ 51 2335
+ 646 54
+ 51 2337
+ 2336 2338
+ 2335 2337
= 2340 2331
+ 51 897
+ 51 647
+ 2342 2343
+ 51 643
= 2344 2345
imp 2016 2346
imp 904 2347
= 2017 8
= 2019 924
imp 2349 2350
imp 904 2351
all 2352
= 2025 360
imp 2024 2354
imp 929 2355
all 2356
all 2357
+ 931 101
= 2359 8
+ 994 784
= 2361 360
imp 2360 2362
imp 929 2363
all 2364
all 2365
all 2366
spec 963 2335 964
spec 2367 2337 2368
spec 2358 1 2369
spec 2353 2331 2370
spec 2348 0 2371
mp 904 2372 970
spec 2057 8 2080
mp 751 2374 819
mp 654 2375 746
mp 2341 2373 2376
= 54 2338
= 8 2336
= 20 898
+ 898 0
= 573 2381
imp 1227 2382
imp 2380 2383
= 499 11
imp 1227 2385
imp 268 2386
all 2387
= 122 11
imp 269 2389
imp 2091 2390
all 2391
all 2392
spec 339 8 562
spec 2393 54 2394
spec 2388 2336 2395
spec 2384 2338 2396
= 0 898
= 898 0
+ 1 2335
= 1321 5
= 897 0
= 897 2
refl 2335
law 2404
subst 2403 635 8 1289 2405
subst 2402 1269 8 1271 2406
refl 2400
law 2408
subst 2401 2335 8 2407 2409
+ 0 897
= 898 2411
refl 2336
law 2413
subst 2412 51 1 1300 2414
subst 2399 2400 1263 2410 2415
subst 2399 1263 8 1264 2416
subst 2398 2336 8 2417 2414
mp 2379 2397 2418
= 54 2337
spec 1230 2337 1232
spec 1236 54 1242
mp 1244 2422 1255
mp 2420 2421 2423
mp 2378 2419 2424
subst 2334 2339 2332 2377 2425
refl 2294
law 2427
subst 2333 2294 2332 2426 2428
+ 646 1
+ 51 2430
+ 2332 2431
+ 2331 2430
= 2433 2331
+ 51 1078
+ 2345 2435
= 2436 2345
imp 1793 2437
imp 904 2438
= 1794 8
= 1919 924
imp 2440 2441
imp 904 2442
all 2443
= 1923 360
imp 1802 2445
imp 929 2446
all 2447
all 2448
+ 690 101
= 2450 8
+ 1811 784
= 2452 360
imp 2451 2453
imp 929 2454
all 2455
all 2456
all 2457
spec 963 2331 964
spec 2458 2430 2459
spec 2449 1 2460
spec 2444 2331 2461
spec 2439 0 2462
mp 904 2463 970
spec 1835 8 1847
mp 751 2465 819
mp 751 2466 819
mp 2434 2464 2467
= 1 2431
= 9 2332
= 148 1743
+ 1743 0
= 2329 2472
imp 1620 2473
imp 2471 2474
+ 246 1
= 2476 11
imp 1620 2477
imp 1057 2478
all 2479
spec 1069 1 1070
spec 2480 2332 2481
spec 2475 2431 2482
+ 2338 2336
+ 2337 2335
= 2485 2331
+ 2343 2342
= 2487 2345
imp 973 2488
imp 904 2489
= 974 8
+ 755 977
= 2492 924
imp 2491 2493
imp 904 2494
all 2495
+ 764 985
= 2497 360
imp 983 2498
imp 929 2499
all 2500
all 2501
+ 693 101
= 2503 8
+ 774 784
= 2505 360
imp 2504 2506
imp 929 2507
all 2508
all 2509
all 2510
spec 963 2337 964
spec 2511 2335 2512
spec 2502 1 2513
spec 2496 2331 2514
spec 2490 0 2515
mp 904 2516 970
spec 1021 8 1042
mp 654 2518 746
mp 751 2519 819
mp 2486 2517 2520
+ 648 0
= 1075 2522
imp 269 2523
imp 1226 2524
spec 1216 2338 1223
spec 2525 2336 2526
mp 2378 2527 2424
mp 2379 2528 2418
subst 1076 2484 2332 2521 2529
subst 877 1074 2332 2530 1309
mp 2470 2483 2531
= 1 2430
spec 2123 2430 2124
spec 2128 1 2129
mp 2131 2535 2137
mp 2533 2534 2536
mp 2469 2532 2537
subst 2330 2432 2332 2468 2538
subst 2330 2332 2294 2429 2539
mp 2327 2328 2540
intro 2541
mp 2276 2325 2542
mp 2282 2543 562
mp 2300 2301 2544
intro 2545
mp 2283 2296 2546
intro 2547
gen 2548
gen 2549
spec 2278 101 2550
spec 2268 20 2551
mp 531 2552 562
mp 526 562 2553
mp 282 2259 2554
intro 2555
+ 225 0
= 2557 532
imp 2558 83
all 2559
imp 2560 83
imp 2263 2561
= 28 573
imp 2563 83
all 2564
imp 2565 83
imp 2272 2566
all 2567
s 573
+ 2569 0
= 2570 20
imp 2571 83
all 2572
imp 2573 83
imp 2574 83
s 499
+ 2576 0
= 2577 8
imp 2578 83
all 2579
imp 2580 83
imp 2581 83
= 11 499
imp 2583 83
all 2584
imp 2585 83
imp 2582 2586
spec 331 2294 562
spec 2587 8 2588
= 149 2569
imp 2590 83
all 2591
imp 2592 83
= 247 2576
imp 2594 83
all 2595
imp 2596 83
imp 2581 2309
imp 2597 2598
s 2294
spec 2322 2600 2323
spec 2599 8 2601
+ 9 54
= 2603 2600
spec 2591 54 562
+ 148 54
= 2606 0
+ 635 637
+ 51 2608
= 0 2569
= 2569 0
+ 54 2294
+ 54 573
= 2613 0
+ 2338 2332
+ 2337 2331
= 2616 2608
+ 2343 2345
+ 51 638
= 2618 2619
imp 1680 2620
imp 904 2621
= 1681 8
+ 755 1796
= 2624 924
imp 2623 2625
imp 904 2626
all 2627
+ 764 1803
= 2629 360
imp 1688 2630
imp 929 2631
all 2632
all 2633
spec 2511 2331 2512
spec 2634 1 2635
spec 2628 2608 2636
spec 2622 0 2637
mp 904 2638 970
spec 1710 8 1722
mp 654 2640 746
mp 822 2641 863
mp 2617 2639 2642
= 2294 2332
= 2613 2522
imp 2334 2645
imp 1226 2646
+ 54 499
= 2648 11
imp 1972 2649
imp 1212 2650
all 2651
spec 1221 2294 1222
spec 2652 2338 2653
spec 2647 2332 2654
mp 2378 2655 2424
mp 2644 2656 2426
subst 2614 2615 2609 2643 2657
spec 341 2294 562
subst 2611 2612 2609 2658 2659
refl 2600
law 2661
subst 2610 2600 2609 2660 2662
+ 2332 2338
+ 2331 2337
= 2665 2608
+ 2345 2343
= 2667 2619
imp 749 2668
imp 904 2669
= 752 8
+ 1796 755
= 2672 924
imp 2671 2673
imp 904 2674
all 2675
+ 1803 764
= 2677 360
imp 762 2678
imp 929 2679
all 2680
all 2681
spec 2458 2337 2459
spec 2682 1 2683
spec 2676 2608 2684
spec 2670 0 2685
mp 904 2686 970
spec 829 8 852
mp 751 2688 819
mp 822 2689 863
mp 2666 2687 2690
= 2606 2472
imp 1227 2692
imp 2471 2693
+ 246 54
= 2695 11
imp 1227 2696
imp 1057 2697
all 2698
spec 1069 54 1070
spec 2699 2332 2700
spec 2694 2338 2701
mp 2470 2702 2531
mp 2378 2703 2424
subst 2607 2664 2609 2691 2704
subst 2607 2609 2600 2663 2705
mp 2604 2605 2706
intro 2707
mp 2593 2602 2708
mp 2574 2709 562
mp 2300 2301 2710
intro 2711
mp 2575 2589 2712
intro 2713
gen 2714
gen 2715
spec 2568 101 2716
spec 2562 20 2717
mp 531 2718 562
mp 506 562 2719
mp 171 2556 2720
intro 2721
= 209 532
imp 2723 83
all 2724
imp 2725 83
imp 2263 2726
= 209 573
imp 2728 83
all 2729
imp 2730 83
imp 2272 2731
all 2732
= 574 1
imp 2734 83
all 2735
imp 2736 83
imp 2737 83
spec 2293 1 2295
= 209 1
imp 2740 83
all 2741
imp 2742 83
spec 161 1 562
= 209 499
imp 2745 83
all 2746
imp 2747 83
imp 2287 213
imp 2748 2749
imp 97 213
imp 436 2751
all 2752
spec 114 54 562
spec 2753 2294 2754
spec 2750 1 2755
= 1074 2294
spec 2729 8 562
= 750 0
+ 2338 2431
+ 2337 2430
= 2761 2337
+ 2343 2435
= 2763 2343
imp 1135 2764
imp 904 2765
= 1136 8
= 1406 924
imp 2767 2768
imp 904 2769
all 2770
= 1411 360
imp 1144 2772
imp 929 2773
all 2774
all 2775
spec 2511 2430 2512
spec 2776 1 2777
spec 2771 2337 2778
spec 2766 0 2779
mp 904 2780 970
spec 1178 8 1198
mp 904 2782 970
mp 751 2783 819
mp 2762 2781 2784
= 750 2522
imp 1620 2786
imp 1226 2787
= 750 11
imp 1620 2789
imp 1212 2790
all 2791
spec 1221 1 1222
spec 2792 2338 2793
spec 2788 2431 2794
mp 2378 2795 2424
mp 2469 2796 2537
subst 2759 2760 2338 2785 2797
spec 341 1 562
subst 1227 750 2338 2798 2799
mp 2378 2527 2800
mp 2379 2801 2418
subst 1076 2484 2332 2521 2802
subst 1076 2332 2294 2429 2803
mp 2757 2758 2804
intro 2805
mp 2731 2756 2806
mp 2737 2807 562
mp 2743 2744 2808
intro 2809
mp 2738 2739 2810
intro 2811
gen 2812
gen 2813
spec 2733 101 2814
spec 2727 20 2815
mp 531 2816 562
mp 488 562 2817
mp 492 2722 2818
intro 2819
= 499 1
= 101 101
imp 2821 2822
* 484 0
+ 2824 116
= 2825 116
imp 2826 83
all 2827
imp 2828 83
imp 2829 83
imp 526 2830
imp 2831 83
imp 488 2832
imp 2833 83
imp 2823 2834
imp 2835 83
imp 2821 282
+ 2824 20
= 2838 116
imp 2839 83
all 2840
imp 2841 83
imp 2842 83
imp 492 2843
imp 2844 83
imp 488 2845
imp 2846 83
imp 2837 2847
imp 2848 83
= 484 1
= 20 116
imp 2850 2851
= 247 532
imp 2853 83
all 2854
imp 2855 83
* 532 0
+ 2857 101
= 2858 225
imp 2859 83
all 2860
imp 2861 83
imp 2862 83
imp 2856 2863
imp 2864 83
imp 2726 2865
imp 2866 83
imp 2852 2867
imp 2868 83
imp 2850 537
+ 2857 8
= 2871 225
imp 2872 83
all 2873
imp 2874 83
imp 2875 83
imp 2263 2876
imp 2877 83
imp 2726 2878
imp 2879 83
imp 2870 2880
imp 2881 83
imp 2882 269
imp 2869 2883
= 532 1
= 8 225
imp 2885 2886
= 209 544
imp 2888 83
all 2889
imp 2890 83
* 544 0
+ 2892 20
= 2893 350
imp 2894 83
all 2895
imp 2896 83
imp 2897 83
imp 548 2898
imp 2899 83
imp 2891 2900
imp 2901 83
imp 2887 2902
imp 2903 83
imp 2885 549
= 10 544
imp 2906 83
all 2907
imp 2908 83
+ 2892 8
= 2910 350
imp 2911 83
all 2912
imp 2913 83
imp 2914 83
imp 2909 2915
imp 2916 83
imp 2891 2917
imp 2918 83
imp 2905 2919
imp 2920 83
imp 2921 93
imp 2904 2922
all 2923
= 8 350
imp 281 2925
v n7
= 293 2927
imp 2928 83
all 2929
imp 2930 83
imp 2931 83
imp 291 2932
imp 2933 83
imp 287 2934
imp 2935 83
imp 2926 2936
imp 2937 83
= 0 350
imp 281 2939
= 311 2927
imp 2941 83
all 2942
imp 2943 83
imp 2944 83
imp 310 2945
imp 2946 83
imp 287 2947
imp 2948 83
imp 2940 2949
imp 2950 83
imp 2951 93
imp 2938 2952
all 2953
all 2954
spec 327 101 562
spec 2955 499 2956
spec 2924 8 2957
spec 2884 101 2958
mp 2849 2959 562
refl 101
law 2961
intro 2962
mp 2823 562 2963
mp 526 562 562
* 499 1
+ 2966 101
= 2967 101
spec 2827 1 562
* 484 1
+ 2970 116
= 2971 0
spec 6 101 562
+ 0 116
= 2971 2974
= 2970 0
* 840 1
mul0 840
law 2978
* 0 1
= 2970 2980
= 117 2974
spec 18 101 562
spec 2982 54 2983
refl 2966
law 2985
subst 2981 499 840 2984 2986
subst 2976 2977 1 2979 2987
refl 2967
law 2989
subst 2975 2966 1 2988 2990
subst 2972 2068 101 2973 2991
mp 2968 2969 2992
intro 2993
mp 2829 2965 2994
intro 2995
intro 2996
mp 2833 2964 2997
intro 2998
mp 2836 2960 2999
intro 3000
mp 527 2820 3001
intro 3002
imp 507 83
imp 502 3004
imp 3005 83
+ 532 0
= 3007 225
imp 3008 83
all 3009
imp 3010 83
imp 3011 495
imp 2561 171
imp 3013 83
imp 3012 3014
imp 3015 83
= 11 225
imp 3017 83
all 3018
imp 3019 83
imp 3016 3020
= 28 350
imp 3022 83
all 3023
imp 3024 83
imp 3025 3017
+ 350 0
= 3027 20
imp 3028 83
all 3029
imp 3030 83
imp 3031 171
imp 3032 83
imp 3026 3033
imp 3034 83
= 11 350
imp 3036 83
all 3037
imp 3038 83
imp 3035 3039
all 3040
spec 482 101 562
spec 3041 499 3042
spec 3021 0 3043
mp 3006 3044 562
mp 522 3003 3045
intro 3046
imp 2882 3020
imp 408 549
= 360 350
imp 3050 83
all 3051
imp 3052 83
imp 3053 83
imp 219 3054
imp 3055 83
imp 436 3056
imp 3057 83
imp 3049 3058
imp 3059 83
imp 3060 3039
all 3061
spec 478 101 562
spec 3062 499 3063
spec 3048 8 3064
mp 2849 3065 562
mp 518 3047 3066
intro 3067
imp 2821 305
= 10 484
imp 3070 83
all 3071
imp 3072 83
+ 2824 8
= 3074 116
imp 3075 83
all 3076
imp 3077 83
imp 3078 83
imp 3073 3079
imp 3080 83
imp 488 3081
imp 3082 83
imp 3069 3083
imp 3084 83
spec 2884 0 2958
mp 2849 3086 562
imp 495 537
+ 2294 0
= 3089 8
imp 3090 2237
all 3091
spec 194 0 562
spec 193 8 3093
imp 2309 83
imp 3095 475
spec 331 8 562
spec 3096 0 3097
+ 573 8
+ 3099 0
= 3100 20
imp 3101 83
all 3102
imp 3103 83
= 149 3099
imp 3105 83
all 3106
imp 3107 83
+ 499 20
= 247 3109
imp 3110 83
all 3111
imp 3112 83
+ 3109 0
= 3114 8
imp 3115 83
all 3116
imp 3117 83
imp 3118 2309
imp 3113 3119
spec 2322 3089 2323
spec 3120 8 3121
= 10 3089
spec 3106 0 562
+ 148 8
= 3125 0
+ 55 2331
= 0 3099
= 3099 0
+ 55 2430
+ 2332 3130
+ 55 1078
+ 2345 3132
+ 55 643
= 3133 3134
imp 1793 3135
imp 654 3136
= 1797 683
imp 2440 3138
imp 654 3139
all 3140
= 1804 360
imp 1802 3142
imp 688 3143
all 3144
all 3145
+ 1811 711
= 3147 360
imp 2451 3148
imp 688 3149
all 3150
all 3151
all 3152
spec 727 2331 740
spec 3153 2430 3154
spec 3146 54 3155
spec 3141 2331 3156
spec 3137 0 3157
mp 654 3158 746
mp 2434 3159 2467
= 0 3130
= 573 1743
= 3099 2472
imp 93 3163
imp 3162 3164
= 499 8
= 3109 11
imp 269 3167
imp 3166 3168
all 3169
all 1960
spec 339 2294 562
spec 3171 0 3172
spec 3170 2332 3173
spec 3165 3130 3174
mp 2644 3175 2426
= 0 1079
= 1079 0
+ 0 2430
= 1272 11
= 1078 0
= 1078 2
refl 2430
law 3183
subst 3182 646 1 1339 3184
subst 3181 903 1 1277 3185
refl 3179
law 3187
subst 3180 2430 1 3186 3188
+ 0 1078
= 1079 3190
refl 3130
law 3192
subst 3191 55 0 1472 3193
subst 3178 3179 2 3189 3194
subst 3178 2 0 1450 3195
subst 3177 3130 0 3196 3193
mp 3161 3176 3197
subst 3129 3131 3127 3160 3198
refl 3089
law 3200
subst 3128 3089 3127 3199 3201
= 3125 2472
imp 93 3203
imp 2471 3204
+ 246 20
= 3206 11
imp 269 3207
imp 1057 3208
all 3209
spec 1069 0 1070
spec 3210 2332 3211
spec 3205 3130 3212
mp 2470 3213 2531
mp 3161 3214 3197
subst 3126 3131 3127 3160 3215
subst 3126 3127 3089 3202 3216
mp 3123 3124 3217
intro 3218
mp 3108 3122 3219
imp 3129 3118
spec 99 3089 562
spec 3221 8 3222
mp 3090 3223 562
mp 3104 3220 3224
mp 2300 2301 3225
intro 3226
mp 329 3098 3227
mp 184 3094 3228
mp 561 564 3227
mp 97 3229 3230
intro 3231
gen 3232
gen 3233
spec 3092 101 3234
spec 3088 0 3235
mp 501 3236 562
intro 3237
mp 3069 562 3238
imp 495 2263
imp 3090 2272
all 3241
= 574 8
imp 3243 83
all 3244
imp 3245 83
imp 3246 83
spec 2293 0 2295
mp 3247 3248 3227
intro 3249
gen 3250
gen 3251
spec 3242 101 3252
spec 3240 0 3253
mp 501 3254 562
mp 3073 562 3255
* 499 54
+ 3257 0
= 3258 101
spec 3076 54 562
* 484 54
+ 3261 0
= 3262 116
imp 495 3263
* 2294 54
+ 3265 0
= 3266 8
imp 3090 3267
all 3268
* 573 54
+ 3270 8
= 28 3271
imp 3272 83
all 3273
imp 3274 83
+ 3271 0
= 3276 20
imp 3277 83
all 3278
imp 3279 83
+ 3257 20
+ 3281 0
= 3282 8
imp 3283 83
all 3284
imp 3285 83
= 11 3281
imp 3287 83
all 3288
imp 3289 83
= 3271 0
imp 3290 3291
imp 3286 3292
spec 194 3266 562
spec 3293 8 3294
= 149 3271
imp 3296 83
all 3297
imp 3298 83
imp 3299 83
spec 3096 3266 3097
mp 3300 3301 3227
mp 3280 3295 3302
s 3271
+ 3304 0
= 3305 20
imp 3306 83
all 3307
imp 3308 83
imp 3309 83
s 3281
+ 3311 0
= 3312 8
imp 3313 83
all 3314
imp 3315 83
imp 3316 83
imp 3317 3290
spec 331 3266 562
spec 3318 8 3319
mp 3310 3320 3227
mp 3275 3303 3321
intro 3322
gen 3323
gen 3324
spec 3269 101 3325
spec 3264 0 3326
mp 501 3327 562
mp 3259 3260 3328
intro 3329
mp 3078 3256 3330
intro 3331
intro 3332
mp 3082 3239 3333
intro 3334
mp 3085 3087 3335
intro 3336
imp 3016 3012
imp 3035 3026
all 3339
spec 207 101 562
spec 3340 499 3341
spec 3338 0 3342
mp 3006 3343 562
mp 498 3344 562
mp 501 3337 3345
intro 3346
intro 3347
mp 514 3068 3348
intro 3349
mp 507 562 562
intro 3351
intro 3352
mp 3005 562 3353
intro 3354
dne 3355
mp 507 3350 3356
intro 3357
mp 502 562 562
intro 3359
intro 3360
mp 3005 562 3361
intro 3362
dne 3363
mp 502 3358 3364
intro 3365
mp 2846 562 562
intro 3367
intro 3368
mp 2848 562 3369
intro 3370
dne 3371
mp 488 3372 562
mp 492 562 562
intro 3374
intro 3375
mp 2844 3373 3376
intro 3377
dne 3378
intro 3379
mp 493 3366 3380
intro 3381
intro 3382
intro 3383
gen 3384
gen 3385
gen 3386
gen 3387
intro 3388
imp 106 83
= 16 20
spec 473 8 562
+ 8 20
= 3393 0
mp 200 562 562
intro 3395
intro 3396
mp 203 562 3397
intro 3398
dne 3399
imp 541 83
imp 3401 522
spec 186 20 562
spec 3402 8 3403
mp 3390 3404 562
mp 199 3400 3405
spec 18 0 562
spec 17 8 3407
subst 3394 11 20 3406 3408
mp 3391 3392 3409
intro 3410
mp 475 562 3411
intro 3412
mp 201 562 562
intro 3414
intro 3415
mp 203 562 3416
intro 3417
dne 3418
mp 106 3419 562
subst 2237 0 1 3420 2239
spec 91 20 562
subst 522 1 0 3421 3422
mp 475 562 3423
intro 3424
mp 3390 3413 3425
intro 3426
dne 3427
intro 3428
gen 3429
gen 3430
gen 3431
mp 483 3389 3432
intro 3433
imp 281 171
+ 137 0
= 3436 116
imp 3437 83
imp 413 3438
imp 3439 83
imp 3440 83
all 3441
imp 3442 83
imp 287 3443
imp 3444 83
imp 3435 3445
imp 3446 83
imp 3447 83
all 3448
= 394 225
imp 3450 83
imp 310 3451
imp 3452 83
imp 3453 83
all 3454
imp 3455 83
imp 436 3456
imp 3457 83
imp 432 3458
imp 3459 83
imp 3460 83
all 3461
imp 3462 83
spec 444 20 562
spec 3463 8 3464
+ 8 70
= 3466 101
spec 516 70 562
+ 20 137
= 3469 0
= 101 1
imp 3471 408
= 209 116
imp 3473 83
all 3474
imp 3475 83
= 136 225
imp 3477 83
imp 261 3478
imp 3479 83
imp 3480 83
all 3481
imp 3482 83
imp 3476 3483
imp 3484 83
imp 3472 3485
imp 3486 83
imp 3471 537
* 116 0
+ 3489 8
= 3490 225
imp 3491 83
all 3492
imp 3493 83
imp 3494 83
imp 413 3495
imp 3496 83
imp 3476 3497
imp 3498 83
imp 3488 3499
imp 3500 83
imp 3501 3437
imp 3487 3502
= 116 1
imp 3504 408
= 209 225
imp 3506 83
all 3507
imp 3508 83
= 10 350
imp 3510 83
all 3511
imp 3512 83
* 225 20
+ 3514 0
= 3515 350
imp 3516 83
imp 3513 3517
imp 3518 83
imp 3519 83
all 3520
imp 3521 83
imp 3509 3522
imp 3523 83
imp 3505 3524
imp 3525 83
imp 3504 549
+ 357 8
= 3528 350
imp 3529 83
all 3530
imp 3531 83
imp 3532 83
imp 261 3533
imp 3534 83
imp 3509 3535
imp 3536 83
imp 3527 3537
imp 3538 83
imp 3539 264
imp 3526 3540
all 3541
= 415 2927
imp 3543 83
imp 413 3544
imp 3545 83
imp 3546 83
all 3547
imp 3548 83
imp 287 3549
imp 3550 83
imp 409 3551
imp 3552 83
= 394 350
imp 2951 3554
imp 3553 3555
all 3556
all 3557
spec 457 101 562
spec 3558 20 3559
spec 3542 0 3560
spec 3503 8 3561
mp 3447 3562 562
mp 304 3563 562
* 0 20
+ 3565 8
+ 137 20
= 0 3567
= 3567 45
* 0 101
= 292 3570
spec 66 20 562
spec 3571 0 3572
refl 360
law 3574
subst 3569 70 3565 3573 3575
subst 3568 360 3566 3576 3575
+ 8 3565
= 28 45
spec 18 8 562
spec 3579 3565 3580
= 3469 28
refl 3466
law 3583
subst 3582 70 3565 3573 3584
subst 3470 3578 3566 3581 3585
subst 3470 3566 360 3577 3586
subst 3470 360 101 3564 3587
mp 3467 3468 3588
intro 3589
mp 518 562 3590
intro 3591
gen 3592
mp 3449 3465 3593
intro 3594
dne 3595
intro 3596
gen 3597
gen 3598
gen 3599
mp 479 3434 3600
intro 3601
imp 281 83
imp 3471 281
+ 252 0
= 3605 225
imp 3606 83
imp 261 3607
imp 3608 83
imp 3609 83
all 3610
imp 3611 83
imp 3476 3612
imp 3613 83
imp 3604 3614
imp 3615 83
imp 3501 419
imp 3616 3617
imp 3476 3618
imp 3539 267
imp 3526 3620
imp 3509 3621
all 3622
imp 3554 83
imp 310 3624
imp 3625 83
imp 2951 3626
imp 3553 3627
imp 287 3628
all 3629
all 3630
spec 451 101 562
spec 3631 20 3632
spec 3623 8 3633
spec 3619 0 3634
= 1 20
imp 3636 83
= 5 101
imp 3638 83
all 3639
imp 3640 83
imp 1620 83
imp 3642 213
imp 91 3643
spec 190 1 562
spec 3644 20 3645
mp 3641 3646 3422
subst 171 1 20 562 2137
mp 281 562 3648
intro 3649
mp 3637 3647 3650
mp 287 3635 3651
mp 426 3652 562
mp 322 3653 562
mp 395 562 562
intro 3655
intro 3656
mp 397 3654 3657
intro 3658
dne 3659
mp 395 562 3660
intro 3661
+ 414 8
= 3663 0
mp 306 562 562
intro 3665
intro 3666
mp 321 562 3667
intro 3668
dne 3669
mp 281 3670 562
spec 6 0 562
= 3663 16
= 414 0
= 414 3565
refl 69
law 3676
subst 3675 20 1 562 3677
subst 3674 646 1 1339 3678
refl 394
law 3680
subst 3673 69 1 3679 3681
subst 3664 5 0 3672 3682
subst 3664 0 101 3671 3683
mp 395 562 3684
intro 3685
mp 3603 3662 3686
intro 3687
dne 3688
intro 3689
intro 3690
gen 3691
gen 3692
gen 3693
gen 3694
mp 458 3602 3695
intro 3696
mp 423 562 562
intro 3698
intro 3699
mp 425 562 3700
intro 3701
dne 3702
mp 287 3703 562
= 149 116
imp 3705 83
all 3706
imp 3707 83
= 3663 116
imp 3709 83
imp 3708 3710
imp 3711 83
+ 3489 20
= 3713 225
imp 3714 83
all 3715
imp 3716 83
imp 3717 83
imp 3708 3718
imp 3719 83
imp 251 3715
imp 3721 83
* 225 116
+ 3723 0
= 3724 350
imp 3725 83
imp 3513 3726
imp 3727 83
= 8 20
imp 3729 83
imp 1052 3730
= 149 225
imp 3732 83
all 3733
imp 3734 83
+ 252 8
= 3736 225
imp 3737 83
imp 3735 3738
imp 3739 83
= 247 350
imp 3741 83
all 3742
imp 3743 83
+ 3723 20
= 3745 350
imp 3746 83
imp 3744 3747
imp 3748 83
* 225 8
+ 3750 0
= 3751 350
imp 3752 83
imp 3513 3753
imp 3754 83
imp 2091 270
imp 3756 83
imp 3755 3757
imp 3749 3758
= 224 2927
imp 3760 83
all 3761
imp 3762 83
* 350 225
+ 3764 101
= 3765 2927
imp 3766 83
imp 3763 3767
imp 3768 83
= 10 2927
imp 3770 83
all 3771
imp 3772 83
* 350 8
+ 3774 0
= 3775 2927
imp 3776 83
imp 3773 3777
imp 3778 83
imp 1052 83
imp 2096 3780
imp 3781 83
imp 3779 3782
imp 3769 3783
all 3784
v n8
= 247 3786
imp 3787 83
all 3788
imp 3789 83
* 2927 350
+ 3791 20
= 3792 3786
imp 3793 83
imp 3790 3794
imp 3795 83
= 10 3786
imp 3797 83
all 3798
imp 3799 83
* 2927 8
+ 3801 0
= 3802 3786
imp 3803 83
imp 3800 3804
imp 3805 83
= 350 8
imp 3807 270
imp 3808 83
imp 3806 3809
imp 3796 3810
all 3811
all 3812
v n9
= 247 3814
imp 3815 83
all 3816
imp 3817 83
* 3786 101
+ 3819 20
= 3820 3814
imp 3821 83
imp 3818 3822
imp 3823 83
= 10 3814
imp 3825 83
all 3826
imp 3827 83
* 3786 8
+ 3829 0
= 3830 3814
imp 3831 83
imp 3828 3832
imp 3833 83
imp 3834 272
imp 3824 3835
all 3836
all 3837
all 3838
v n10
= 253 3840
imp 3841 83
imp 251 3842
imp 3843 83
= 263 3840
imp 3845 83
imp 261 3846
imp 3847 83
imp 3848 272
imp 3844 3849
all 3850
all 3851
all 3852
all 3853
spec 279 225 562
spec 3854 116 3855
spec 3839 101 3856
spec 3813 8 3857
spec 3785 0 3858
spec 3759 20 3859
mp 3740 3860 562
mp 3722 3861 562
mp 3729 562 562
intro 3863
intro 3864
mp 3731 3862 3865
intro 3866
dne 3867
subst 3728 8 20 3868 562
intro 3869
mp 251 562 562
mp 3714 3871 562
intro 3872
mp 3722 3870 3873
mp 257 562 3874
intro 3875
gen 3876
mp 3716 562 3877
intro 3878
dne 3879
intro 3880
mp 3717 562 562
intro 3882
intro 3883
mp 3719 562 3884
intro 3885
dne 3886
mp 3717 3881 3887
intro 3888
mp 3708 562 562
intro 3890
intro 3891
mp 3719 562 3892
intro 3893
dne 3894
mp 3708 3889 3895
intro 3896
= 8 116
imp 3471 3898
imp 3476 3720
imp 3900 83
imp 3899 3901
mp 3900 562 562
intro 3903
intro 3904
mp 3902 562 3905
intro 3906
dne 3907
mp 3476 3908 562
mp 3720 3897 3909
intro 3910
mp 416 562 562
intro 3912
intro 3913
mp 418 562 3914
intro 3915
dne 3916
mp 416 3911 3917
intro 3918
mp 413 562 562
intro 3920
intro 3921
mp 418 562 3922
intro 3923
dne 3924
mp 413 3919 3925
intro 3926
mp 419 3927 562
mp 3712 562 3928
intro 3929
gen 3930
mp 421 3704 3931
intro 3932
dne 3933
intro 3934
intro 3935
intro 3936
gen 3937
gen 3938
gen 3939
gen 3940
mp 452 3697 3941
intro 3942
= 394 116
imp 3944 83
imp 310 3945
imp 3946 83
imp 3947 83
all 3948
imp 3949 83
imp 3950 83
all 3951
imp 3952 83
imp 213 3953
spec 406 8 562
spec 3954 0 3955
spec 3644 0 3645
spec 91 0 562
mp 91 3957 3958
subst 171 1 0 562 2137
mp 171 562 3960
intro 3961
mp 3642 3959 3962
mp 213 3956 3963
imp 3449 83
imp 3471 171
imp 267 83
all 3967
imp 3968 83
imp 3476 3969
imp 3970 83
imp 3966 3971
imp 3972 83
imp 3973 83
all 3974
imp 3975 83
spec 3974 8 562
imp 419 3616
imp 267 3526
all 3979
imp 3626 3553
all 3981
all 3982
spec 430 101 562
spec 3983 20 3984
spec 3980 8 3985
spec 3978 0 3986
mp 398 3987 562
mp 426 3977 3988
intro 3989
mp 3976 562 3990
intro 3991
gen 3992
mp 400 562 3993
intro 3994
dne 3995
mp 3965 562 3996
intro 3997
gen 3998
mp 403 3964 3999
intro 4000
dne 4001
mp 443 562 4002
intro 4003
imp 171 2131
* 8 1
+ 4006 0
= 4007 20
imp 4008 83
imp 219 4009
imp 4010 83
imp 4011 83
all 4012
imp 4013 83
imp 213 4014
imp 4015 83
imp 4005 4016
imp 4017 83
spec 441 1 562
intro 2137
mp 4005 562 4020
imp 213 3642
spec 169 1 562
spec 4022 0 4023
mp 213 4024 562
subst 2237 0 1 562 2239
mp 1620 4025 4026
intro 4027
dne 4028
intro 4029
mp 4015 4021 4030
intro 4031
mp 4018 4019 4032
intro 4033
mp 443 562 4034
intro 4035
mp 172 4004 4036
intro 4037
dne 4038
gen 4039
gen 4040
mp 445 3943 4041
intro 4042
spec 4022 20 4023
= 209 148
imp 4045 83
all 4046
imp 4047 83
imp 166 213
imp 4048 4049
spec 2753 173 2754
spec 4050 20 4051
imp 91 374
spec 155 1 562
spec 4053 0 4054
mp 91 4055 3958
mp 374 4052 4056
mp 310 562 562
intro 4058
intro 4059
mp 397 562 4060
intro 4061
dne 4062
mp 310 4057 4063
mp 287 4044 4064
refl 20
law 4066
subst 305 20 1 562 4067
mp 3636 4065 4068
intro 4069
dne 4070
intro 4071
mp 409 562 4072
spec 420 0 562
mp 398 4074 562
intro 4075
intro 4076
mp 423 4073 4077
intro 4078
intro 4079
gen 4080
gen 4081
gen 4082
gen 4083
mp 431 4043 4084
intro 4085
spec 214 0 562
mp 213 4087 562
imp 3443 83
all 4089
imp 4090 83
imp 3456 83
all 4092
imp 4093 83
refl 8
law 4095
subst 459 8 173 562 4096
= 10 148
imp 4098 83
all 4099
imp 4100 83
* 148 0
+ 4102 8
= 4103 116
imp 4104 83
all 4105
imp 4106 83
imp 4107 83
imp 4101 4108
imp 4109 83
imp 4110 83
all 4111
spec 392 0 562
spec 391 20 4113
= 10 223
imp 4115 83
all 4116
imp 4117 83
* 246 8
+ 4119 0
= 4120 225
imp 4121 83
imp 4118 4122
imp 4123 83
imp 4124 83
all 4125
imp 4126 83
imp 4127 83
all 4128
imp 4129 83
= 10 226
imp 4131 83
all 4132
imp 4133 83
+ 231 0
= 4135 350
imp 4136 83
imp 4134 4137
imp 4138 83
imp 4139 83
all 4140
imp 4141 83
imp 4142 83
all 4143
imp 4144 83
spec 4143 0 562
= 149 246
imp 4147 83
all 4148
imp 4149 83
imp 4150 4105
imp 4151 83
spec 4125 8 562
mp 4150 562 562
mp 4104 4154 562
intro 4155
mp 4152 4153 4156
intro 4157
mp 4127 4146 4158
intro 4159
mp 4145 562 4160
intro 4161
gen 4162
mp 4106 562 4163
intro 4164
dne 4165
intro 4166
mp 4107 562 562
intro 4168
intro 4169
mp 4109 562 4170
intro 4171
dne 4172
mp 4107 4167 4173
intro 4174
mp 4101 562 562
intro 4176
intro 4177
mp 4109 562 4178
intro 4179
dne 4180
mp 4101 4175 4181
intro 4182
mp 4110 4183 562
mp 4130 562 4184
intro 4185
gen 4186
mp 4112 4114 4187
intro 4188
dne 4189
subst 4094 173 8 4097 4190
mp 4091 562 4191
intro 4192
gen 4193
mp 176 4088 4194
intro 4195
dne 4196
intro 4197
gen 4198
gen 4199
mp 407 4086 4200
intro 4201
= 381 148
imp 4203 83
all 4204
imp 4205 83
imp 4206 83
imp 379 4207
imp 4208 83
imp 4209 83
all 4210
imp 4211 83
imp 391 4212
all 4213
= 4103 1
imp 4215 83
all 4216
imp 4217 83
imp 4218 83
imp 4101 4219
imp 4220 83
imp 4221 83
all 4222
imp 4223 83
ind 391
+ 58 1
= 4226 1
imp 4227 83
all 4228
imp 4229 83
imp 4230 83
imp 374 4231
imp 4232 83
spec 4222 1 562
spec 374 0 562
mp 374 562 4235
* 173 1
+ 4237 1
= 4238 1
spec 4228 1 562
* 9 1
+ 4241 1
= 4242 0
mul0 173
law 4244
add0 4237
law 4246
subst 4243 4237 1 4245 4247
mp 4239 4240 4248
intro 4249
mp 4230 4236 4250
intro 4251
mp 4233 4234 4252
intro 4253
mp 4224 4225 4254
+ 234 8
= 4256 246
imp 4257 83
all 4258
imp 4259 83
imp 4260 83
imp 4118 4261
imp 4262 83
imp 4263 83
all 4264
imp 4265 83
mp 385 562 562
intro 4267
intro 4268
mp 387 562 4269
intro 4270
dne 4271
* 226 0
+ 4273 8
= 4274 223
imp 4275 83
all 4276
imp 4277 83
imp 4278 83
imp 4134 4279
imp 4280 83
imp 4281 83
all 4282
imp 4283 83
= 9 246
imp 4285 83
s 148
+ 4287 0
= 4288 223
imp 4289 83
all 4290
imp 4291 83
+ 234 148
= 4293 246
imp 4294 83
all 4295
imp 4296 83
imp 4297 83
imp 4292 4298
imp 4299 83
spec 4282 9 562
= 149 223
imp 4302 83
all 4303
imp 4304 83
imp 877 83
s 246
+ 4307 0
= 4308 8
imp 4309 83
all 4310
imp 4311 83
imp 4306 4312
imp 2309 4313
spec 190 9 562
spec 4314 246 4315
mp 4305 4316 562
mp 4286 4317 562
mp 4292 562 4318
+ 380 9
= 4320 148
spec 4295 0 562
+ 231 148
= 4323 0
s 381
+ 231 20
s 4326
= 4327 173
refl 4325
law 4329
subst 4328 381 20 562 4330
addS 380 8
law 4332
subst 4324 4325 148 4331 4333
mp 4321 4322 4334
intro 4335
mp 4297 4319 4336
intro 4337
mp 4300 4301 4338
intro 4339
mp 4284 562 4340
intro 4341
= 209 223
imp 4343 83
all 4344
imp 4345 83
+ 234 1
= 4347 246
imp 4348 83
all 4349
imp 4350 83
imp 4351 83
imp 4346 4352
imp 4353 83
spec 4282 1 562
spec 374 101 562
mp 4346 562 4356
* 246 173
+ 4358 1
= 4359 148
spec 4349 173 562
* 223 9
+ 4362 1
= 4363 0
+ 380 246
+ 231 223
= 4366 0
+ 64 0
+ 64 148
= 4368 4369
= 0 223
= 0 148
refl 9
law 4373
subst 4372 9 246 562 4374
refl 246
law 4376
subst 4371 246 9 4375 4377
+ 58 9
refl 4379
law 4380
subst 4370 9 246 4378 4381
subst 4367 4320 148 4334 4382
mulS 246 0
law 4384
add0 4358
law 4386
subst 4364 4358 4365 4385 4387
subst 4364 4365 148 4383 4388
mp 4360 4361 4389
intro 4390
mp 4351 4357 4391
intro 4392
mp 4354 4355 4393
intro 4394
mp 4284 562 4395
intro 4396
mp 4286 4342 4397
intro 4398
dne 4399
mp 4284 562 4400
intro 4401
gen 4402
mp 384 4272 4403
intro 4404
dne 4405
intro 4406
mp 379 562 562
intro 4408
intro 4409
mp 387 562 4410
intro 4411
dne 4412
mp 379 4407 4413
mp 4266 562 4414
intro 4415
gen 4416
mp 390 562 4417
intro 4418
dne 4419
intro 4420
gen 4421
mp 4214 4255 4422
gen 4423
mp 393 4202 4424
intro 4425
gen 4056
mp 375 4426 4427
intro 4428
+ 3801 225
+ 3774 116
+ 4430 4431
= 4432 0
* 351 0
+ 4434 353
+ 2927 350
* 4436 8
+ 225 116
+ 4437 4438
= 4439 0
+ 70 353
+ 137 4438
= 4442 3436
refl 4441
law 4444
subst 4443 353 8 562 4445
+ 64 4438
= 4439 4447
refl 4435
law 4449
subst 4448 351 20 562 4450
subst 4440 4441 360 4446 4451
* 0 225
* 0 350
+ 101 116
+ 4454 4455
+ 4453 4456
= 0 4439
+ 4453 4454
+ 4459 4455
* 8 350
* 8 2927
+ 4461 4462
+ 4463 0
+ 4462 0
+ 4461 4465
= 4464 4466
* 20 2927
+ 4468 8
+ 4469 0
+ 4468 11
= 4470 4471
all 4472
spec 26 4453 562
spec 4473 4454 4474
spec 4467 4455 4475
+ 4459 353
+ 4463 4438
= 4478 4464
+ 0 225
= 2557 4480
spec 18 116 562
spec 4481 101 4482
refl 4477
law 4484
subst 4479 353 4455 4483 4485
+ 0 4438
= 4439 4487
= 4437 0
+ 225 350
* 4490 0
+ 350 2927
* 4492 8
= 4493 0
+ 357 355
+ 3774 3801
= 4496 0
+ 4453 355
+ 4461 3801
+ 4461 0
= 4499 4500
* 2927 0
* 0 2927
= 4502 4503
spec 66 350 562
spec 4504 0 4505
refl 4498
law 4507
subst 4501 355 4454 4506 4508
+ 0 3801
= 4496 4510
= 355 4454
spec 66 225 562
spec 4512 0 4513
refl 4495
law 4515
subst 4511 357 4453 4514 4516
subst 4497 4498 4459 4509 4517
* 4492 0
+ 355 4502
= 4519 4520
+ 2927 8
* 4522 0
+ 4502 59
= 4523 4524
all 4525
spec 80 225 562
spec 4526 350 4527
spec 4521 0 4528
subst 4494 4495 4459 4518 4529
= 4437 64
+ 2927 0
+ 0 2927
= 4532 4533
spec 18 350 562
spec 4534 225 4535
refl 4434
law 4537
subst 4531 351 4490 4536 4538
subst 4489 4491 4459 4530 4539
subst 4488 4434 4459 4540 4450
subst 4440 4477 4460 4486 4541
subst 4440 4460 4457 4476 4542
subst 4458 4435 4457 4543 4450
+ 4454 116
+ 4453 101
+ 4545 4546
+ 4462 225
+ 4461 116
+ 4548 4549
= 4550 0
+ 4453 4455
+ 4454 4552
+ 4462 4500
= 4554 4466
* 20 3786
+ 4556 11
+ 4556 0
+ 8 4558
= 4557 4559
all 4560
spec 37 4454 562
spec 4561 4453 4562
spec 4555 4455 4563
+ 116 4546
+ 4454 4565
+ 225 4549
+ 4462 4567
= 4568 4465
= 4567 0
+ 4453 353
+ 4461 4438
= 4572 4500
refl 4571
law 4574
subst 4573 353 4455 4483 4575
+ 225 4500
+ 4461 2557
= 4577 4578
+ 350 11
+ 8 3027
= 4580 4581
all 4582
spec 37 116 562
spec 4583 4453 4584
spec 4579 101 4585
subst 4570 4571 4552 4576 4586
refl 4566
law 4588
subst 4569 4565 4552 4587 4589
+ 4548 0
+ 4462 2557
= 4591 4592
+ 4556 8
+ 4594 0
= 4595 4557
all 4596
spec 26 4454 562
spec 4597 116 4598
spec 4593 4546 4599
subst 4551 4566 4553 4590 4600
subst 4551 4553 4457 4564 4601
+ 4545 358
+ 4548 4431
= 4604 4591
= 4431 2974
refl 358
law 4607
subst 4606 357 4453 4514 4608
refl 4603
law 4610
subst 4605 358 4546 4609 4611
+ 0 4431
= 4432 4613
= 4430 4480
refl 356
law 4616
subst 4615 355 4454 4506 4617
refl 359
law 4619
subst 4614 356 4545 4618 4620
subst 4433 4603 4547 4612 4621
subst 4433 4547 4457 4602 4622
subst 4433 4457 4435 4544 4623
subst 4433 4435 360 4452 4624
intro 4625
intro 4626
gen 4627
gen 4628
gen 4629
gen 4630
gen 4631
gen 4632
gen 4633
mp 370 4429 4634
intro 4635
+ 658 8
= 0 4637
= 4637 0
= 4637 16
refl 344
law 4641
subst 4640 343 1 1279 4642
subst 4639 5 0 3672 4643
subst 4638 344 0 4644 4642
subst 269 0 344 4645 562
intro 4646
gen 4647
gen 4648
gen 4649
mp 349 4636 4650
intro 4651
+ 0 54
spec 17 54 3407
= 0 2294
= 2294 0
s 2
s 1269
= 4658 173
refl 4657
law 4660
subst 4659 2 0 1450 4661
addS 0 1
law 4663
subst 4656 4657 173 4662 4664
refl 4653
law 4666
subst 4655 4653 173 4665 4667
subst 871 4653 209 4654 4668
gen 4669
mp 342 4652 4670
intro 4671
= 353 0
+ 20 101
= 4674 28
refl 3393
law 4676
subst 4675 20 0 562 4677
+ 0 101
= 353 4679
refl 333
law 4681
subst 4680 101 8 562 4682
subst 4673 3393 11 4678 4683
intro 4684
intro 4685
gen 4686
gen 4687
gen 4688
gen 4689
mp 340 4672 4690
intro 4691
imp 184 83
spec 221 0 562
spec 220 8 4694
mp 4693 4695 562
mp 166 562 4696
intro 4697
dne 4698
intro 4699
gen 4700
gen 4701
mp 332 4692 4702
intro 4703
= 247 116
imp 4705 83
all 4706
imp 4707 83
imp 4708 295
imp 4709 83
= 101 20
imp 4711 83
imp 93 4712
= 224 225
imp 4714 83
all 4715
imp 4716 83
+ 262 101
= 4718 225
imp 4719 83
imp 4717 4720
imp 4721 83
= 2214 350
imp 4723 83
all 4724
imp 4725 83
+ 3514 116
= 4727 350
imp 4728 83
imp 4726 4729
imp 4730 83
imp 1058 83
imp 40 4732
imp 4733 83
imp 3755 4734
imp 4731 4735
s 350
+ 4737 0
= 4738 2927
imp 4739 83
all 4740
imp 4741 83
* 350 101
+ 4743 225
= 4744 2927
imp 4745 83
imp 4742 4746
imp 4747 83
= 225 0
imp 4749 83
imp 268 4750
imp 4751 83
imp 3779 4752
imp 4748 4753
all 4754
* 2927 116
+ 4756 20
= 4757 3786
imp 4758 83
imp 3790 4759
imp 4760 83
imp 3806 3757
imp 4761 4762
all 4763
all 4764
spec 3839 8 3856
spec 4765 101 4766
spec 4755 0 4767
spec 4736 20 4768
mp 4722 4769 562
mp 3722 4770 562
mp 4711 562 562
intro 4772
intro 4773
mp 4713 4771 4774
intro 4775
dne 4776
intro 4777
mp 3722 4778 3873
mp 4711 562 4779
intro 4780
gen 4781
mp 3716 562 4782
intro 4783
dne 4784
intro 4785
mp 3717 4786 3887
intro 4787
mp 3708 4788 3895
intro 4789
= 1 101
imp 4791 83
= 5 116
imp 4793 83
all 4794
imp 4795 83
spec 3644 101 3645
spec 91 101 562
mp 4796 4797 4798
subst 171 1 101 562 2137
mp 3471 562 4800
intro 4801
mp 4792 4799 4802
mp 3476 3908 4803
mp 3720 4790 4804
intro 4805
mp 4708 562 562
mp 294 4807 562
intro 4808
mp 4710 4806 4809
mp 40 562 4810
intro 4811
gen 4812
mp 296 562 4813
intro 4814
dne 4815
intro 4816
mp 297 562 562
intro 4818
intro 4819
mp 299 562 4820
intro 4821
dne 4822
mp 297 4817 4823
intro 4824
mp 291 562 562
intro 4826
intro 4827
mp 299 562 4828
intro 4829
dne 4830
mp 291 4825 4831
intro 4832
mp 301 562 562
intro 4834
intro 4835
mp 303 562 4836
intro 4837
dne 4838
mp 287 4839 3651
mp 300 4833 4840
mp 93 562 4841
intro 4842
subst 2237 0 101 3671 2239
mp 283 562 562
intro 4845
intro 4846
mp 303 562 4847
intro 4848
dne 4849
mp 281 4850 562
subst 269 101 0 4844 4851
mp 93 562 4852
intro 4853
mp 3603 4843 4854
intro 4855
dne 4856
intro 4857
intro 4858
gen 4859
gen 4860
gen 4861
gen 4862
mp 328 4704 4863
intro 4864
= 225 173
imp 4866 83
all 4867
spec 214 116 562
= 209 246
imp 4870 83
all 4871
imp 4872 83
imp 2319 213
imp 4346 4874
spec 2753 148 2754
spec 4875 116 4876
spec 4053 20 4054
mp 3641 4878 3422
mp 4873 4877 4879
intro 3871
intro 4881
mp 256 562 4882
intro 4883
dne 4884
mp 251 4880 4885
mp 3509 4869 4886
= 116 20
imp 268 83
imp 4888 4889
imp 4890 83
= 224 9
imp 4892 83
all 4893
imp 4894 83
* 173 116
+ 4896 101
= 4897 350
imp 4898 83
imp 4895 4899
imp 4900 83
* 173 20
+ 4902 8
= 4903 350
imp 4904 83
imp 153 4905
imp 4906 83
= 102 225
imp 4908 83
all 4909
imp 4910 83
= 2557 101
imp 4912 83
all 4913
imp 4914 83
= 3027 8
imp 4916 83
all 4917
imp 4918 83
imp 3039 4749
imp 4919 4920
spec 194 116 562
spec 4921 20 4922
= 247 148
imp 4924 83
all 4925
imp 4926 83
* 9 101
+ 4928 20
= 4929 2927
+ 58 116
= 4931 2927
imp 4932 522
imp 4930 4933
imp 4927 4934
= 224 246
imp 4936 83
all 4937
imp 4938 83
* 148 8
+ 4940 101
= 4941 3786
+ 4102 225
= 4943 3786
imp 4944 184
imp 4942 4945
imp 4939 4946
all 4947
= 2214 223
imp 4949 83
all 4950
imp 4951 83
+ 4119 116
= 4953 3814
+ 380 20
= 4955 3814
imp 4956 184
imp 4954 4957
imp 4952 4958
all 4959
all 4960
= 232 3840
= 235 3840
imp 4963 184
imp 4962 4964
imp 230 4965
all 4966
all 4967
all 4968
v n11
= 232 4970
= 235 4970
imp 4972 184
imp 4971 4973
imp 230 4974
all 4975
all 4976
all 4977
all 4978
spec 244 350 562
spec 4979 0 4980
spec 4969 8 4981
spec 4961 101 4982
spec 4948 20 4983
spec 4935 116 4984
mp 153 4985 562
mp 4904 4986 562
mp 4898 4987 562
mp 4915 4923 4988
= 2214 148
imp 4990 83
all 4991
imp 4992 83
* 9 225
+ 4994 116
= 4995 2927
+ 58 20
= 4997 2927
imp 4998 3039
imp 4996 4999
imp 4993 5000
= 4738 246
imp 5002 83
all 5003
imp 5004 83
+ 4940 225
= 5006 3786
+ 4102 101
= 5008 3786
imp 5009 184
imp 5007 5010
imp 5005 5011
all 5012
s 2927
+ 5014 0
= 5015 223
imp 5016 83
all 5017
imp 5018 83
+ 4119 350
= 5020 3814
imp 5021 4957
imp 5019 5022
all 5023
all 5024
spec 4969 101 4981
spec 5025 8 5026
spec 5013 116 5027
spec 5001 20 5028
mp 4895 5029 562
mp 4898 5030 562
mp 4904 5031 562
mp 4911 4989 5032
mp 4888 562 5033
+ 4896 8
= 4897 5035
= 2974 45
imp 5037 4888
= 4480 16
imp 5039 2096
all 5040
spec 49 101 562
spec 5041 8 5042
spec 5038 4896 5043
= 4995 0
= 2927 0
= 4929 4997
refl 116
law 5048
subst 549 116 20 5033 5049
refl 4903
law 5051
subst 5047 20 116 5050 5052
= 0 4929
subst 5054 4903 350 562 5052
subst 5046 4903 5035 5053 5055
subst 5045 350 5035 5056 562
mp 5036 5044 5057
mp 268 5034 5058
intro 5059
intro 5060
mp 4904 562 562
intro 5062
intro 5063
mp 4906 562 5064
intro 5065
dne 5066
mp 4904 5061 5067
intro 5068
mp 153 562 562
intro 5070
intro 5071
mp 4906 562 5072
intro 5073
dne 5074
mp 153 5069 5075
intro 5076
+ 3570 20
= 5078 2927
imp 5079 83
imp 2309 5080
imp 5081 83
subst 5082 225 173 562 562
mp 4907 5077 5083
intro 5084
mp 4898 562 562
intro 5086
intro 5087
mp 4900 562 5088
intro 5089
dne 5090
mp 4898 5085 5091
intro 5092
mp 4895 562 562
intro 5094
intro 5095
mp 4900 562 5096
intro 5097
dne 5098
mp 4895 5093 5099
intro 5100
= 2214 8
imp 5102 83
all 5103
imp 5104 83
+ 4453 116
= 5106 2927
imp 5107 83
imp 5105 5108
imp 5109 83
subst 5110 225 173 562 562
mp 4901 5101 5111
mp 4891 562 5112
intro 5113
gen 5114
mp 4868 4887 5115
intro 5116
dne 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
gen 5123
gen 5124
gen 5125
mp 280 4865 5126
intro 5127
* 226 20
+ 5129 116
s 5130
+ 5131 0
= 5132 5130
imp 5133 83
all 5134
imp 5135 83
spec 161 232 562
* 226 8
+ 5138 101
+ 5139 0
= 5140 5130
imp 5141 83
all 5142
imp 5143 83
= 5132 5139
imp 5145 83
all 5146
imp 5147 83
* 4737 101
+ 5149 225
s 5150
+ 5151 0
* 4737 20
+ 5153 116
= 5152 5154
imp 5155 83
all 5156
imp 5157 83
+ 5154 0
= 5159 8
imp 5160 83
all 5161
imp 5162 83
= 5152 8
imp 5164 83
all 5165
imp 5166 83
imp 5163 5167
imp 5158 5168
* 5014 116
+ 5170 350
s 5171
+ 5172 0
= 5173 20
imp 5174 83
all 5175
imp 5176 83
= 5173 8
imp 5178 83
all 5179
imp 5180 83
imp 97 5181
imp 5177 5182
all 5183
s 232
spec 114 5185 562
spec 5184 235 5186
spec 5169 232 5187
+ 5129 226
+ 5189 0
= 5190 5139
imp 5191 83
all 5192
imp 5193 83
= 5132 5189
imp 5195 83
all 5196
imp 5197 83
+ 5149 4737
= 5152 5199
imp 5200 83
all 5201
imp 5202 83
+ 5199 0
= 5204 8
imp 5205 83
all 5206
imp 5207 83
imp 5208 5167
imp 5203 5209
spec 5184 4366 5186
spec 5210 235 5211
+ 5129 223
+ 5213 0
= 5214 5189
imp 5215 83
all 5216
imp 5217 83
= 5132 5213
imp 5219 83
all 5220
imp 5221 83
+ 5149 226
= 5152 5223
imp 5224 83
all 5225
imp 5226 83
+ 5223 0
= 5228 8
imp 5229 83
all 5230
imp 5231 83
imp 5232 5167
imp 5227 5233
+ 231 246
spec 5184 5235 5186
spec 5234 4366 5236
= 5185 5235
= 5131 0
imp 5239 5167
spec 99 5185 562
spec 5240 5235 5241
= 0 5213
addS 231 101
law 5244
refl 5235
law 5246
subst 5243 5235 5185 5245 5247
mp 5238 5242 5248
mp 5222 5237 5249
+ 5129 0
= 5251 5129
imp 5252 83
all 5253
imp 5254 83
+ 5149 0
= 5256 5149
imp 5257 83
all 5258
imp 5259 83
+ 5149 8
= 5228 5261
imp 5262 83
all 5263
imp 5264 83
imp 5105 5265
imp 5260 5266
+ 5170 0
= 5268 5170
imp 5269 83
all 5270
imp 5271 83
+ 5170 20
+ 5273 0
+ 5170 8
= 5274 5275
imp 5276 83
all 5277
imp 5278 83
imp 97 5279
imp 5272 5280
all 5281
s 3786
* 5283 225
+ 5284 0
= 5285 101
imp 5286 83
all 5287
imp 5288 83
+ 5284 20
+ 5290 0
= 5291 124
imp 5292 83
all 5293
imp 5294 83
imp 97 5295
imp 5289 5296
all 5297
all 5298
spec 133 231 562
spec 5299 231 5300
spec 5282 246 5301
spec 5267 223 5302
spec 86 231 562
mp 5255 5303 5304
mp 230 5305 562
mp 5218 5250 5306
mp 5198 5212 5307
+ 5138 0
= 5309 5139
imp 5310 83
all 5311
imp 5312 83
= 5190 5138
imp 5314 83
all 5315
imp 5316 83
= 5204 5153
imp 5318 83
all 5319
imp 5320 83
+ 5153 0
= 5322 8
imp 5323 83
all 5324
imp 5325 83
imp 5326 5208
imp 5321 5327
+ 5170 5014
+ 5329 0
= 5330 20
imp 5331 83
all 5332
imp 5333 83
= 5330 8
imp 5335 83
all 5336
imp 5337 83
imp 97 5338
imp 5334 5339
all 5340
spec 114 4366 562
spec 5341 234 5342
spec 5328 235 5343
* 226 148
+ 5345 0
= 5346 5138
imp 5347 83
all 5348
imp 5349 83
= 5190 5345
imp 5351 83
all 5352
imp 5353 83
* 4737 246
= 5204 5355
imp 5356 83
all 5357
imp 5358 83
+ 5355 0
= 5360 8
imp 5361 83
all 5362
imp 5363 83
imp 5364 5208
imp 5359 5365
spec 5341 4362 5342
spec 5366 234 5367
= 4366 4362
= 5189 0
imp 5370 5208
spec 99 4366 562
spec 5371 4362 5372
= 0 5345
mulS 223 8
law 5375
refl 4362
law 5377
subst 5374 4362 4366 5376 5378
mp 5369 5373 5379
mp 5354 5368 5380
= 2214 226
imp 5382 83
all 5383
imp 5384 83
= 4738 4737
imp 5386 83
all 5387
imp 5388 83
* 4737 8
= 5360 5390
imp 5391 83
all 5392
imp 5393 83
imp 2309 5394
imp 5389 5395
= 5015 5014
imp 5397 83
all 5398
imp 5399 83
* 5014 20
+ 5401 0
* 5014 8
= 5402 5403
imp 5404 83
all 5405
imp 5406 83
imp 97 5407
imp 5400 5408
all 5409
+ 5283 0
= 5411 101
imp 5412 83
all 5413
imp 5414 83
* 5283 20
+ 5416 0
= 5417 137
imp 5418 83
all 5419
imp 5420 83
imp 97 5421
imp 5415 5422
all 5423
all 5424
spec 146 223 562
spec 5425 223 5426
spec 5410 9 5427
spec 5396 0 5428
spec 86 223 562
mp 5385 5429 5430
mp 166 5431 562
mp 5350 5381 5432
mp 5317 5344 5433
= 235 235
spec 5311 20 562
refl 235
law 5437
mp 5435 5436 5438
intro 5439
mp 5313 5434 5440
mp 5194 5308 5441
mp 5148 5188 5442
= 235 232
= 5139 0
imp 5445 5163
spec 99 235 562
spec 5446 232 5447
= 0 5130
refl 232
law 5450
subst 5449 232 225 562 5451
subst 5445 225 232 5452 562
mp 5444 5448 5453
mp 5144 5443 5454
mp 5136 5137 5455
intro 5456
mp 166 5457 4696
intro 5458
dne 5459
intro 5460
intro 5461
intro 5462
gen 5463
gen 5464
gen 5465
gen 5466
gen 5467
gen 5468
mp 245 5128 5469
intro 5470
imp 2237 83
spec 190 0 562
spec 189 8 5473
imp 110 83
imp 5475 475
spec 186 8 562
spec 5476 0 5477
mp 180 5478 562
mp 184 5474 5479
imp 269 110
spec 99 8 562
spec 5481 0 5482
subst 2237 0 8 562 2239
mp 93 5483 5484
mp 97 562 5485
intro 5486
mp 5472 5480 5487
intro 5488
gen 5489
gen 5490
mp 222 5471 5491
intro 5492
spec 178 0 562
mp 172 5494 4028
intro 5495
gen 5496
mp 215 5493 5497
intro 5498
mp 199 3400 562
intro 5500
intro 5501
gen 5502
gen 5503
gen 5504
mp 208 5499 5505
intro 5506
= 247 20
imp 5508 83
all 5509
imp 5510 83
imp 97 2309
imp 5511 5512
spec 2322 0 2323
spec 5513 8 5514
imp 270 2309
imp 110 5516
spec 190 8 562
spec 5517 0 5518
mp 97 5519 562
mp 167 5520 562
mp 166 5515 5521
mp 184 5522 562
mp 2300 2301 5523
intro 5524
dne 5525
intro 5526
intro 5527
gen 5528
gen 5529
mp 195 5507 5530
intro 5531
mp 172 5494 562
= 224 101
imp 5534 83
all 5535
imp 5536 83
spec 5535 0 562
+ 223 8
= 5539 0
= 0 122
refl 124
law 5542
subst 5541 124 20 562 5543
subst 305 20 124 5544 4067
= 5539 117
+ 54 4679
+ 101 173
+ 116 9
= 0 5549
= 5549 0
+ 101 209
+ 116 1074
= 5553 0
+ 54 102
+ 116 8
+ 54 5556
= 5557 209
spec 2982 0 2983
refl 5555
law 5560
subst 5558 102 4679 5559 5561
+ 116 209
+ 54 117
= 5563 5564
+ 225 11
+ 8 2557
= 5566 5567
all 5568
spec 37 101 562
spec 5569 54 5570
spec 5565 0 5571
subst 5554 5555 5547 5562 5572
= 5549 117
refl 5548
law 5575
subst 5574 173 209 4669 5576
subst 5551 5552 5547 5573 5577
subst 5550 5548 5547 5578 5576
+ 840 0
+ 54 116
+ 5581 8
= 5582 0
+ 5581 0
= 5584 5564
+ 1074 0
+ 54 11
= 5586 5587
all 5588
spec 26 54 562
spec 5589 101 5590
spec 5585 0 5591
subst 5583 5555 5547 5562 5592
= 5539 16
= 223 0
= 0 484
= 484 0
+ 101 1
s 5598
+ 116 1
s 5600
= 5601 173
add0 101
law 5603
refl 5599
law 5605
subst 5602 5598 101 5604 5606
addS 101 1
law 5608
subst 5597 5599 246 5607 5609
refl 499
law 5611
subst 5596 499 246 5610 5612
subst 5595 499 840 2984 5613
refl 247
law 5615
subst 5594 246 840 5614 5616
subst 5540 5580 5547 5593 5617
subst 5540 5547 5548 5579 5618
subst 5546 173 8 4097 5619
subst 5540 124 20 5545 5620
mp 5508 5538 5621
intro 5622
mp 5537 562 5623
intro 5624
gen 5625
mp 176 5533 5626
intro 5627
dne 5628
mp 5511 562 5629
intro 5630
= 101 102
= 0 5598
refl 1325
law 5634
subst 5633 1325 20 1327 5635
subst 5632 1 0 4026 5636
subst 1052 28 8 562 5637
mp 40 562 5638
intro 5639
dne 5640
mp 5511 562 5641
intro 5642
mp 172 5631 5643
intro 5644
dne 5645
mp 5511 562 5646
intro 5647
gen 5648
mp 96 562 5649
intro 5650
dne 5651
intro 5652
intro 5653
gen 5654
gen 5655
mp 191 5532 5656
intro 5657
= 11 148
imp 5659 83
all 5660
imp 5661 83
imp 329 5662
all 5663
imp 186 5664
all 5665
imp 91 83
= 11 1
imp 5668 83
all 5669
imp 5670 83
imp 5667 5671
all 5672
ind 186
mp 91 562 3958
intro 5675
dne 5676
intro 5677
gen 5678
mp 5673 5674 5679
= 28 246
imp 5681 83
all 5682
imp 5683 83
= 11 223
imp 5685 83
all 5686
imp 5687 83
spec 155 0 562
spec 154 20 5689
spec 3402 0 562
imp 541 4895
spec 155 20 562
spec 5692 0 5693
mp 110 5694 562
subst 2319 173 8 4097 5695
mp 5511 562 5696
intro 5697
mp 5475 5691 5698
mp 475 5690 5699
subst 5688 173 8 4097 5700
mp 5684 562 5701
intro 5702
gen 5703
mp 176 5533 5704
intro 5705
dne 5706
mp 5662 562 5707
intro 5708
= 11 246
imp 5710 83
all 5711
imp 5712 83
spec 91 9 562
subst 5713 1 0 4026 5714
mp 5662 562 5715
intro 5716
mp 172 5709 5717
intro 5718
dne 5719
intro 5720
gen 5721
intro 5722
gen 5723
mp 5666 5680 5724
mp 187 5658 5725
intro 5726
= 173 1
imp 5728 83
= 9 173
imp 5730 83
all 5731
imp 5732 83
imp 5729 5733
imp 178 5734
all 5735
imp 2131 83
= 1 173
imp 5738 83
all 5739
imp 5740 83
imp 5737 5741
ind 178
mp 2131 562 2137
intro 5744
dne 5745
intro 5746
mp 5742 5743 5747
= 173 173
spec 5731 0 562
refl 173
law 5751
mp 5749 5750 5752
intro 5753
intro 5754
intro 5755
gen 5756
mp 5736 5748 5757
mp 179 5727 5758
intro 5759
mp 166 5515 562
spec 99 0 562
spec 98 8 5762
subst 459 8 0 562 4096
mp 2237 5763 5764
mp 184 5761 5765
mp 2300 2301 5766
intro 5767
intro 5768
gen 5769
gen 5770
mp 170 5760 5771
intro 5772
nz 0
law 5774
+ 8 173
= 5776 1269
+ 0 9
= 5778 2
= 9 1
imp 5779 5780
+ 0 148
= 5782 16
= 148 8
imp 5783 5784
all 5785
spec 49 173 562
spec 5786 1 5787
spec 5781 8 5788
+ 20 9
= 5790 0
= 0 1325
refl 1269
law 5793
subst 5792 1269 8 1271 5794
subst 3126 8 1269 5795 562
+ 54 16
= 0 3125
+ 1075 8
= 5799 0
+ 54 21
= 5801 209
spec 3579 0 3580
refl 5587
law 5804
subst 5802 11 16 5803 5805
+ 1075 0
+ 54 28
= 5807 5808
spec 5589 8 5590
spec 5809 0 5810
subst 5800 5587 5797 5806 5811
= 3125 16
spec 3579 54 3580
s 1325
= 5815 173
refl 4658
law 5817
subst 5816 1269 8 1271 5818
addS 8 1
law 5820
subst 2334 4658 9 5819 5821
subst 2333 2294 9 5822 2428
subst 877 2294 1074 5814 5823
refl 10
law 5825
subst 5813 9 1074 5824 5826
subst 3126 5586 5797 5812 5827
subst 5798 10 5797 5828 5826
+ 8 209
+ 20 1074
= 5831 0
+ 20 209
= 5833 5808
+ 101 11
+ 8 102
= 5835 5836
all 5837
spec 37 8 562
spec 5838 54 5839
spec 5834 0 5840
subst 5832 5587 5797 5806 5841
= 5790 28
refl 5776
law 5844
subst 5843 173 209 4669 5845
subst 5791 5830 5797 5842 5846
subst 5791 5797 10 5829 5847
subst 5791 10 1269 5796 5848
mp 5777 5789 5849
mp 5728 5775 5850
mp 83 562 5851
intro 5852
gen 5853
mp 159 562 5854
intro 5855
dne 5856
intro 5857
gen 5858
mp 162 5773 5859
intro 5860
spec 4925 0 562
+ 246 8
= 5863 173
= 0 124
refl 28
law 5866
subst 5865 28 8 562 5867
subst 459 8 28 5868 4096
= 5863 0
+ 54 45
s 28
s 124
= 0 5873
= 5873 0
+ 45 54
+ 8 101
+ 5877 54
= 5878 0
+ 0 1075
= 5830 5587
spec 37 0 562
spec 36 54 5882
spec 5881 20 5883
+ 0 573
+ 8 499
= 5886 11
= 102 4679
spec 18 20 562
spec 5888 54 5889
refl 5885
law 5891
subst 5887 573 1075 5890 5892
+ 5877 0
= 5894 5836
spec 26 0 562
spec 25 20 5896
spec 5895 54 5897
subst 5879 5885 5880 5893 5898
subst 5879 5880 5871 5884 5899
s 45
= 0 5878
+ 45 1
s 5903
+ 5877 1
s 5905
= 5906 173
add0 45
law 5908
refl 5904
law 5910
subst 5907 5903 45 5909 5911
addS 45 1
law 5913
subst 5879 5904 5901 5912 5914
refl 5876
law 5916
subst 5902 5876 5901 5915 5917
= 5873 173
spec 5888 0 5889
refl 5872
law 5921
subst 5919 28 45 5920 5922
subst 5875 5901 5876 5918 5923
subst 5875 5876 5871 5900 5924
subst 5874 5872 5871 5925 5922
+ 840 8
= 5927 0
+ 54 124
= 5929 209
refl 5808
law 5931
subst 5930 28 45 5920 5932
= 5580 5555
spec 5589 20 5590
spec 5934 0 5935
subst 5928 5808 5871 5933 5936
= 5863 16
= 246 0
= 0 499
= 5599 173
refl 5815
law 5942
subst 5941 1325 20 1327 5943
addS 20 1
law 5945
subst 1972 5815 148 5944 5946
refl 573
law 5948
subst 5940 573 148 5947 5949
subst 5939 573 1075 5890 5950
refl 149
law 5952
subst 5938 148 1075 5951 5953
subst 5870 5807 5871 5937 5954
subst 5870 5871 5872 5926 5955
subst 5864 28 8 5869 5956
mp 150 5862 5957
intro 5958
mp 4927 562 5959
intro 5960
gen 5961
mp 96 562 5962
intro 5963
dne 5964
intro 5965
gen 5966
gen 5967
mp 156 5861 5968
intro 5969
* 225 101
+ 5971 0
= 5972 135
imp 5973 83
all 5974
imp 5975 83
* 350 116
+ 5977 0
= 5978 5971
imp 5979 83
all 5980
imp 5981 83
* 8 101
+ 5983 3489
+ 5971 5984
= 5985 135
spec 5980 5984 562
* 20 116
+ 5988 64
+ 5977 5989
= 5990 3570
+ 225 8
+ 350 20
= 0 5993
refl 5992
law 5995
subst 5994 5992 116 562 5996
subst 549 116 5992 5997 5049
* 5993 8
+ 5988 5999
+ 5977 6000
* 5993 0
= 6001 6002
= 0 5556
refl 102
law 6005
subst 6004 102 20 562 6006
subst 305 20 102 6007 4067
= 6001 0
* 101 225
+ 5983 6010
+ 4453 6011
+ 64 6012
* 5992 102
* 5993 5556
= 0 6015
= 6015 0
+ 8 225
* 6018 4679
+ 20 350
+ 8 116
* 6020 6021
= 6022 0
+ 64 5983
+ 4453 6010
+ 6024 6025
* 8 20
+ 6027 5988
* 116 350
+ 4461 6029
+ 6028 6030
= 6031 0
+ 5983 6025
+ 64 6033
+ 5988 6030
+ 6027 6035
+ 6027 0
= 6036 6037
+ 5988 4500
+ 5988 0
+ 4461 6040
= 6039 6041
+ 6010 11
+ 6010 0
+ 8 6044
= 6043 6045
all 6046
spec 37 5983 562
spec 6047 4453 6048
spec 6042 6010 6049
refl 6034
law 6051
subst 6038 6033 6012 6050 6052
+ 6028 0
+ 6027 6040
= 6054 6055
* 20 101
+ 6057 8
+ 6058 0
+ 6057 11
= 6059 6060
all 6061
spec 26 64 562
spec 6062 5983 6063
spec 6056 6025 6064
subst 6032 6034 6013 6053 6065
* 8 4679
* 225 4679
+ 6067 6068
* 20 6021
* 350 6021
+ 6070 6071
= 6072 0
+ 6024 6068
+ 6028 6071
= 6075 6054
= 6071 0
+ 357 5971
+ 3774 5977
= 6079 0
+ 4453 5971
+ 4461 5977
= 6082 4500
spec 4512 101 4513
refl 6081
law 6085
subst 6083 5971 6010 6084 6086
+ 0 5977
= 6079 6088
refl 6078
law 6090
subst 6089 357 4453 4514 6091
subst 6080 6081 6025 6087 6092
* 350 11
+ 3774 355
= 6094 6095
* 2927 11
+ 3801 4502
= 6097 6098
all 6099
spec 74 225 562
spec 6100 0 6101
spec 6096 101 6102
subst 6077 6078 6025 6093 6103
refl 6074
law 6105
subst 6076 6068 6025 6104 6106
+ 0 6071
= 6072 6108
= 6070 0
+ 59 5983
+ 69 5988
+ 0 5988
= 6112 6113
= 70 3565
spec 66 8 562
spec 6115 0 6116
refl 6111
law 6118
subst 6114 59 64 6117 6119
* 101 11
+ 137 292
= 6121 6122
all 6123
spec 74 8 562
spec 6124 0 6125
spec 72 101 6126
subst 6110 6111 6024 6120 6127
refl 6069
law 6129
subst 6109 6067 6024 6128 6130
subst 6073 6074 6026 6107 6131
* 6020 0
+ 70 355
= 6133 6134
* 124 0
+ 292 59
= 6136 6137
all 6138
spec 80 8 562
spec 6139 225 6140
spec 6135 4679 6141
subst 6023 6069 6026 6132 6142
subst 6023 6026 6013 6066 6143
* 6018 102
* 6020 5556
= 6146 6133
refl 6145
law 6148
subst 6147 102 4679 5559 6149
* 0 5556
= 6015 6151
+ 0 350
= 3027 6153
spec 18 225 562
spec 6154 8 6155
refl 6014
law 6157
subst 6152 5992 6018 6156 6158
subst 6017 6145 6019 6150 6159
subst 6017 6019 6013 6144 6160
subst 6016 6014 6013 6161 6158
+ 4453 5983
+ 64 6163
+ 6010 6164
+ 4461 5988
+ 6027 6166
+ 6029 6167
= 6168 0
+ 6010 6163
+ 64 6170
+ 6029 6166
+ 6027 6172
= 6173 6037
= 6172 0
+ 6010 5983
+ 4453 6176
+ 6029 5988
+ 4461 6178
= 6179 4500
+ 6029 0
+ 0 6029
= 6181 6182
spec 18 6010 562
spec 6183 5983 6184
refl 6177
law 6186
subst 6180 6176 6011 6185 6187
+ 6029 4500
+ 4461 6181
= 6189 6190
* 225 2927
+ 6192 11
+ 6192 0
+ 8 6194
= 6193 6195
all 6196
spec 37 6010 562
spec 6197 4453 6198
spec 6191 5983 6199
subst 6175 6177 6012 6188 6200
refl 6171
law 6202
subst 6174 6170 6012 6201 6203
+ 6029 6037
+ 6027 6181
= 6205 6206
spec 6197 64 6198
spec 6207 6163 6208
subst 6169 6171 6013 6204 6209
* 5992 0
+ 5983 6211
+ 6010 6212
+ 6029 6000
= 6214 6181
= 6000 0
+ 64 4453
+ 5983 6217
+ 6027 4461
+ 5988 6219
= 6220 0
+ 5983 4453
+ 64 6222
+ 5988 4461
+ 6027 6224
= 6225 6037
= 6040 6113
spec 18 5983 562
spec 6227 4453 6228
refl 6223
law 6230
subst 6226 6222 6163 6229 6231
+ 5988 6037
= 6233 6055
spec 6047 64 6048
spec 6234 4453 6235
subst 6221 6223 6164 6232 6236
= 6000 6040
= 5999 0
* 6018 0
* 6020 8
= 6241 0
+ 59 357
+ 69 3774
= 6244 0
+ 64 357
+ 6027 3774
= 6247 6037
refl 6246
law 6249
subst 6248 357 4453 4514 6250
+ 0 3774
= 6244 6252
refl 6243
law 6254
subst 6253 59 64 6117 6255
subst 6245 6246 6217 6251 6256
spec 6135 0 6141
subst 6242 6243 6217 6257 6258
= 5999 64
refl 6211
law 6261
subst 6260 5992 6018 6156 6262
subst 6239 6240 6217 6259 6263
refl 6212
law 6265
subst 6238 6211 6217 6264 6266
subst 6216 6218 6164 6237 6267
refl 6213
law 6269
subst 6215 6212 6164 6268 6270
+ 0 6000
= 6001 6272
+ 5971 6212
refl 6274
law 6275
subst 6273 5971 6010 6084 6276
subst 6009 6213 6165 6271 6277
subst 6009 6165 6013 6210 6278
subst 6009 6013 6014 6162 6279
subst 6003 102 20 6008 6280
subst 5991 5992 116 5998 6281
mp 5986 5987 6282
intro 6283
mp 5982 562 6284
intro 6285
gen 6286
mp 105 562 6287
intro 6288
dne 6289
mp 5976 562 6290
intro 6291
gen 6292
mp 120 562 6293
intro 6294
dne 6295
intro 6296
intro 6297
gen 6298
gen 6299
gen 6300
gen 6301
mp 147 5970 6302
intro 6303
+ 225 101
+ 6305 0
= 6306 122
imp 6307 83
all 6308
imp 6309 83
+ 350 116
+ 6311 0
= 6312 6305
imp 6313 83
all 6314
imp 6315 83
+ 6305 11
= 6317 122
spec 6314 11 562
+ 6311 21
= 6320 4679
+ 5993 0
= 6320 6322
= 6320 0
+ 101 225
+ 8 6325
+ 0 6326
+ 5992 102
+ 5993 5556
= 0 6329
= 6329 0
+ 6018 4679
+ 6020 6021
= 6333 0
+ 0 6325
+ 8 6335
spec 5838 0 5839
spec 35 6325 6337
+ 225 4679
+ 8 6339
+ 350 6021
+ 20 6341
= 6342 28
= 6341 0
+ 0 6305
+ 8 6311
= 6346 11
spec 6154 101 6155
refl 6345
law 6349
subst 6347 6305 6325 6348 6350
+ 2927 11
+ 8 4532
= 6352 6353
all 6354
spec 37 225 562
spec 6355 0 6356
spec 4582 101 6357
subst 6344 6345 6335 6351 6358
refl 6340
law 6360
subst 6343 6339 6335 6359 6361
+ 6020 0
+ 20 3027
= 6363 6364
+ 124 0
= 6366 5835
all 6367
spec 26 8 562
spec 6368 225 6369
spec 6365 4679 6370
subst 6334 6340 6336 6362 6371
subst 6334 6336 6327 6338 6372
+ 6018 102
+ 6020 5556
= 6375 6363
refl 6374
law 6377
subst 6376 102 4679 5559 6378
+ 0 5556
= 6329 6380
refl 6328
law 6382
subst 6381 5992 6018 6156 6383
subst 6331 6374 6332 6379 6384
subst 6331 6332 6327 6373 6385
subst 6330 6328 6327 6386 6383
+ 6325 16
+ 116 350
+ 6389 3393
= 6390 0
+ 0 6018
+ 101 6392
+ 8 6020
+ 116 6394
= 6395 0
+ 101 6018
+ 0 6397
+ 116 6020
+ 8 6399
= 6400 11
+ 116 28
+ 20 117
= 6402 6403
spec 5569 8 5570
spec 6404 225 6405
refl 6398
law 6407
subst 6401 6397 6326 6406 6408
+ 116 11
+ 8 117
= 6410 6411
spec 5569 0 5570
spec 6412 6018 6413
subst 6396 6398 6327 6409 6414
+ 225 16
+ 101 6416
+ 350 3393
+ 116 6418
= 6419 117
= 6418 0
+ 0 5992
+ 8 5993
= 6423 11
refl 6422
law 6425
subst 6424 5992 6018 6156 6426
spec 4582 8 6357
subst 6421 6422 6392 6427 6428
refl 6417
law 6430
subst 6420 6416 6392 6429 6431
+ 6389 0
+ 116 3027
= 6433 6434
+ 5992 0
= 6436 5566
all 6437
spec 26 101 562
spec 6438 225 6439
spec 6435 16 6440
subst 6391 6417 6393 6432 6441
subst 6391 6393 6327 6415 6442
+ 6325 11
+ 6389 21
= 6445 6433
refl 6444
law 6447
subst 6446 11 16 5803 6448
+ 0 21
= 6320 6450
refl 6317
law 6452
subst 6451 6305 6325 6348 6453
subst 6324 6444 6388 6449 6454
subst 6324 6388 6327 6443 6455
subst 6324 6327 6328 6387 6456
subst 6323 102 20 6008 6457
subst 6321 5992 116 5998 6458
mp 6318 6319 6459
intro 6460
mp 6316 562 6461
intro 6462
gen 6463
mp 105 562 6464
intro 6465
dne 6466
mp 6310 562 6467
intro 6468
gen 6469
mp 120 562 6470
intro 6471
dne 6472
intro 6473
intro 6474
gen 6475
gen 6476
gen 6477
gen 6478
mp 134 6304 6479
intro 6480
= 117 20
imp 6482 83
all 6483
imp 6484 83
= 6410 20
spec 4913 11 562
+ 225 21
= 6488 0
= 6488 16
= 0 2097
refl 5556
law 6492
subst 6491 5556 101 562 6493
subst 537 101 5556 6494 2962
+ 0 6021
+ 5556 0
+ 2097 8
= 0 6498
= 6498 0
+ 6021 0
+ 20 225
+ 6502 8
= 6503 0
+ 8 2974
spec 35 116 6337
+ 20 5992
= 6507 28
spec 4481 0 4482
refl 6411
law 6510
subst 6508 117 2974 6509 6511
+ 6502 0
+ 20 2557
= 6513 6514
spec 6368 116 6369
spec 6515 0 6516
subst 6504 6411 6505 6512 6517
subst 6504 6505 6496 6506 6518
= 6498 16
spec 4481 8 4482
refl 6497
law 6522
subst 6520 5556 6021 6521 6523
subst 6500 6501 6496 6519 6524
subst 6499 6497 6496 6525 6523
+ 116 16
+ 225 3393
= 6528 0
+ 8 2097
= 6530 11
refl 6380
law 6532
subst 6531 5556 6021 6521 6533
spec 4583 0 4584
spec 5568 8 6535
subst 6529 6380 6496 6534 6536
= 6488 2557
refl 6410
law 6539
subst 6538 11 16 5803 6540
subst 6489 6527 6496 6537 6541
subst 6489 6496 6497 6526 6542
subst 6490 5556 101 6495 6543
subst 6489 102 20 6008 6544
mp 6486 6487 6545
intro 6546
mp 4915 562 6547
intro 6548
gen 6549
mp 105 562 6550
intro 6551
dne 6552
mp 6485 562 6553
intro 6554
gen 6555
mp 105 562 6556
intro 6557
dne 6558
intro 6559
intro 6560
gen 6561
gen 6562
gen 6563
mp 115 6481 6564
intro 6565
= 1269 0
spec 95 1 562
= 1325 0
subst 6569 8 0 562 1271
mp 6567 6568 6570
intro 6571
intro 6572
gen 6573
gen 6574
mp 100 6566 6575
intro 6576
spec 89 0 562
mp 6 6578 3672
intro 6579
gen 6580
mp 92 6577 6581
intro 6582
spec 84 1 562
mp 3 6584 1450
intro 6585
gen 6586
mp 87 6583 6587
intro 6588
* 333 8
= 6590 0
* 0 21
* 8 333
= 6593 0
+ 3565 64
+ 5983 6027
= 6596 0
+ 70 64
+ 137 6027
= 6599 3436
spec 66 0 562
spec 65 8 6601
refl 6598
law 6603
subst 6600 64 59 6602 6604
+ 0 6027
= 6596 6606
spec 65 20 6601
refl 6595
law 6609
subst 6607 3565 70 6608 6610
subst 6597 6598 77 6605 6611
* 8 102
+ 5983 59
= 6613 6614
spec 74 0 562
spec 73 20 6616
spec 6615 8 6617
subst 6594 6595 77 6612 6618
* 333 0
* 0 333
= 6620 6621
spec 66 21 562
spec 6622 0 6623
subst 6591 6592 77 6619 6624
gen 6625
gen 6626
gen 6627
mp 81 6589 6628
intro 6629
* 20 5776
* 20 173
+ 69 6632
= 6631 6633
imp 72 6634
all 6635
* 8 2
+ 59 4006
= 6637 6638
ind 72
* 20 1269
= 6641 0
= 69 0
+ 59 1
+ 69 1
= 6645 394
* 20 1
= 0 6647
mul0 8
law 6649
refl 4006
law 6651
subst 6648 4006 1 6650 6652
refl 6644
law 6654
subst 6646 1 4006 6653 6655
= 0 6645
add0 59
law 6658
subst 6657 6644 59 6659 6655
subst 6643 6644 6638 6656 6660
= 6641 70
refl 6637
law 6663
subst 6662 2 0 1450 6664
subst 6642 59 6638 6661 6665
mp 6639 6640 6666
* 101 5790
= 6668 0
* 20 12
s 21
* 101 6671
= 6672 0
+ 68 20
* 101 21
+ 6675 101
= 6676 0
+ 71 20
+ 414 137
+ 6679 101
= 6680 0
+ 70 20
+ 69 6682
+ 137 101
+ 414 6684
= 6685 415
* 101 9
= 0 6687
mulS 20 0
law 6689
refl 6632
law 6691
subst 6688 6632 6682 6690 6692
refl 6683
law 6694
subst 6686 6682 6632 6693 6695
+ 6679 0
+ 414 3436
= 6697 6698
+ 3736 0
+ 252 11
= 6700 6701
all 6702
spec 26 69 562
spec 6703 70 6704
spec 6699 20 6705
subst 6681 6683 6633 6696 6706
= 6676 4679
refl 6674
law 6709
subst 6708 68 71 562 6710
subst 6677 6678 6633 6707 6711
mulS 20 11
law 6713
subst 6673 6674 6633 6712 6714
= 6668 292
addS 8 0
law 6717
refl 6631
law 6719
subst 6716 5776 12 6718 6720
subst 6669 6670 6633 6715 6721
intro 6722
gen 6723
mp 6636 6667 6724
gen 6725
gen 6726
mp 75 6630 6727
intro 6728
* 8 173
* 173 8
= 6730 6731
imp 65 6732
all 6733
= 2980 51
ind 65
= 4006 0
= 0 646
refl 51
law 6739
subst 6738 51 1 1300 6740
mul0 0
law 6742
subst 6737 1 51 6741 6743
mp 6735 6736 6744
* 20 9
= 6746 0
+ 59 8
+ 69 20
= 6749 0
+ 64 8
* 9 20
= 0 6752
spec 62 0 562
spec 61 8 6754
refl 6731
law 6756
subst 6753 6731 6751 6755 6757
= 6749 45
refl 6748
law 6760
subst 6759 59 64 562 6761
subst 6750 6751 6731 6758 6762
mulS 8 0
law 6764
subst 6747 6748 6731 6763 6765
intro 6766
gen 6767
mp 6734 6745 6768
gen 6769
mp 67 6729 6770
intro 6771
* 9 173
+ 6730 173
= 6773 6774
imp 61 6775
all 6776
+ 2980 1
= 4237 6778
ind 61
= 4241 0
+ 4006 1
= 0 6782
add0 2980
law 6784
refl 6778
law 6786
subst 6783 6778 2980 6785 6787
= 0 4006
refl 2980
law 6790
subst 6789 2980 1 6743 6791
subst 1620 2980 6778 6788 6792
subst 6781 1 6778 6793 4245
mp 6779 6780 6794
* 148 9
= 6796 0
+ 4940 148
= 6798 0
+ 60 9
+ 69 8
+ 6801 148
= 6802 0
+ 60 8
s 6804
+ 6801 20
s 6806
= 6807 0
+ 6748 0
s 6809
+ 6749 8
s 6811
= 6812 0
+ 6748 173
+ 6749 9
= 6815 5778
= 0 6746
refl 6730
law 6818
subst 6817 6730 6748 6765 6819
refl 6814
law 6821
subst 6816 6748 6730 6820 6822
= 0 6815
addS 6748 0
law 6825
subst 6824 6814 6810 6826 6822
subst 6813 6814 6774 6823 6827
= 6807 173
+ 6801 0
+ 394 8
= 6830 6831
+ 3663 0
+ 415 8
= 6833 6834
all 6835
spec 32 59 562
spec 6836 0 6837
spec 6832 8 6838
refl 6805
law 6840
subst 6829 6804 6809 6839 6841
subst 6808 6810 6774 6828 6842
addS 60 8
law 6844
subst 6803 6805 6774 6843 6845
= 6798 5782
subst 6847 58 60 562 4381
subst 6799 6800 6774 6846 6848
mulS 9 0
law 6850
subst 6797 4379 6774 6849 6851
intro 6852
gen 6853
mp 6777 6795 6854
gen 6855
mp 63 6772 6856
intro 6857
* 54 173
= 6859 173
imp 56 6860
all 6861
* 54 1
= 6863 1
ind 56
mul0 54
law 6866
mp 6864 6865 6867
* 54 9
= 6869 0
= 2331 0
s 1017
s 2335
= 6873 0
s 55
s 635
= 6876 173
refl 6875
law 6878
subst 6877 55 0 562 6879
= 6873 173
add0 55
law 6882
refl 6872
law 6884
subst 6881 1017 55 6883 6885
subst 6874 6875 173 6880 6886
addS 55 1
law 6888
subst 6871 6872 173 6887 6889
mulS 54 0
law 6891
subst 6870 823 173 6890 6892
intro 6893
gen 6894
mp 6862 6868 6895
mp 57 6858 6896
intro 6897
* 1 173
= 6899 1
imp 52 6900
all 6901
* 1 1
= 6903 1
ind 52
mul0 1
law 6906
mp 6904 6905 6907
* 1 9
= 6909 0
= 2430 0
add0 51
law 6912
subst 6911 51 1 562 6913
mulS 1 0
law 6915
subst 6910 1174 1 6914 6916
intro 6917
gen 6918
mp 6902 6908 6919
mp 53 6898 6920
intro 6921
= 102 28
imp 6923 4711
= 117 11
imp 6925 2091
all 6926
spec 43 20 562
spec 6927 8 6928
spec 6924 0 6929
= 124 0
= 5877 0
subst 6932 16 11 3408 562
subst 6931 45 11 6933 5920
mp 39 6930 6934
intro 6935
gen 6936
gen 6937
gen 6938
mp 50 6922 6939
intro 6940
+ 20 173
= 6942 5776
imp 6943 40
imp 41 6944
all 6945
= 1269 2
imp 6947 93
ind 41
subst 6569 2 0 1450 562
subst 269 1269 0 6950 5795
intro 6951
mp 6948 6949 6952
= 5872 12
inj 28 11
law 6955
+ 101 9
= 6957 0
subst 6958 5776 12 6718 562
= 0 6957
addS 20 0
law 6961
refl 6942
law 6963
subst 6960 6942 5872 6962 6964
subst 5875 6942 12 6959 6965
mp 6954 6956 6966
mp 39 562 6967
intro 6968
intro 6969
gen 6970
mp 6946 6953 6971
gen 6972
gen 6973
mp 44 6941 6974
intro 6975
+ 101 21
= 6977 0
+ 333 8
= 6979 0
+ 3393 0
+ 4674 0
+ 20 102
= 6982 6983
spec 6368 20 6369
spec 6984 0 6985
= 6979 16
spec 5888 8 5889
refl 22
law 6989
subst 6987 21 3393 6988 6990
subst 6980 6981 34 6986 6991
= 0 6979
+ 333 0
+ 101 28
= 6994 6995
= 6497 6410
all 6997
spec 26 20 562
spec 6998 8 6999
spec 6996 0 7000
subst 6993 22 23 7001 6990
subst 6978 22 34 6992 7002
gen 7003
gen 7004
gen 7005
mp 38 6976 7006
intro 7007
+ 20 16
+ 124 20
= 0 7010
spec 6998 0 6999
spec 6367 8 7012
refl 29
law 7014
subst 7011 29 7009 7013 7015
= 6977 102
refl 23
law 7018
subst 7017 11 16 5803 7019
subst 6978 7009 29 7016 7020
subst 6980 23 29 7021 7001
gen 7022
gen 7023
gen 7024
mp 33 7008 7025
intro 7026
+ 21 173
+ 20 5776
= 7028 7029
imp 24 7030
all 7031
+ 11 1
+ 8 2
= 7033 7034
ind 24
+ 21 1
= 7037 0
= 21 28
= 0 1269
refl 2
law 7041
subst 7040 2 0 1450 7042
refl 11
law 7044
subst 7039 0 2 7043 7045
add0 11
law 7047
subst 7038 11 7034 7046 7048
mp 7035 7036 7049
+ 333 9
= 7051 0
s 22
s 6979
= 7054 0
s 23
s 6977
= 7057 0
+ 20 12
+ 101 6671
= 7060 102
= 0 5790
subst 7062 5776 12 6718 5845
refl 7059
law 7064
subst 7061 12 5776 7063 7065
= 0 7060
addS 20 11
law 7068
subst 7067 7059 7056 7069 7065
subst 7058 7059 7029 7066 7070
= 7054 173
refl 7053
law 7073
subst 7072 22 23 562 7074
subst 7055 7056 7029 7071 7075
addS 21 0
law 7077
subst 7052 7053 7029 7076 7078
intro 7079
gen 7080
mp 7032 7050 7081
gen 7082
gen 7083
mp 27 7027 7084
intro 7085
+ 173 8
= 5776 7087
imp 17 7088
all 7089
= 2 5
ind 17
= 0 1263
refl 5
law 7094
subst 7093 5 0 3672 7095
subst 6567 0 5 7096 1450
mp 7091 7092 7097
= 6671 0
s 16
= 0 624
spec 14 0 562
spec 13 8 7102
refl 7087
law 7104
subst 7101 7087 7100 7103 7105
= 6671 173
refl 12
law 7108
subst 7107 11 16 562 7109
subst 7099 7100 7087 7106 7110
subst 5791 12 7087 7111 6718
intro 7112
gen 7113
mp 7090 7098 7114
gen 7115
mp 19 7086 7116
intro 7117
+ 9 173
s 5776
= 7119 7120
imp 13 7121
all 7122
+ 173 1
= 7124 4657
ind 13
= 2326 0
subst 5730 0 2 7043 5752
add0 173
law 7129
subst 7127 173 4657 7128 7130
mp 7125 7126 7131
+ 148 9
= 7133 0
s 10
s 3125
= 7136 0
s 12
s 6671
= 7139 173
refl 7138
law 7141
subst 7140 12 5776 7063 7142
= 7136 173
refl 7135
law 7145
subst 7144 10 12 562 7146
subst 7137 7138 7120 7143 7147
addS 9 0
law 7149
subst 7134 7135 7120 7148 7150
intro 7151
gen 7152
mp 7123 7132 7153
gen 7154
mp 15 7118 7155
intro 7156
+ 1 173
= 7158 173
imp 6 7159
all 7160
ind 6
mp 904 7162 1277
+ 1 9
= 7164 0
s 5
s 1263
= 7167 173
refl 7166
law 7169
subst 7168 5 0 562 7170
addS 1 0
law 7172
subst 7165 7166 173 7171 7173
intro 7174
gen 7175
mp 7161 7163 7176
mp 7 7157 7177
intro 7178
gen 1450
mp 4 7179 7180"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 3
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 3 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n2 = n0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n4 : Nat, (((((n0 + (Nat.succ 0)) * n4) + n2) = n0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((n0 + (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n0 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n2 = n0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (n0 + (Nat.succ 0)))) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = (n0 + (Nat.succ 0)))) ∧ (∃ n4 : Nat, ((((n0 + (Nat.succ 0)) * n4) + n2) = n0))))) → ((((∃ n4 : Nat, (((n0 + (Nat.succ 0)) + n4) = n0)) → (((n0 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (n0 + (Nat.succ 0)))) → (n3 = 0))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ 0)))) → (∃ n4 : Nat, ((n1 + n4) = n2))))))))) :=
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
