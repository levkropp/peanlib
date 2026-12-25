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
v n4
= 9 37
imp 38 13
all 39
imp 40 13
v n1
+ 2 42
= 43 17
imp 41 44
+ 37 8
= 46 2
imp 47 13
all 48
imp 49 13
= 42 1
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
s 37
+ 80 8
= 81 11
imp 82 13
all 83
imp 84 13
= 37 0
imp 86 13
= 17 5
imp 88 13
+ 0 8
= 90 5
imp 91 13
all 92
imp 93 13
= 75 37
imp 95 13
all 96
imp 97 13
imp 94 98
imp 98 94
imp 100 13
imp 99 101
imp 102 13
imp 89 103
imp 87 104
imp 85 105
imp 79 106
imp 73 107
imp 55 108
imp 36 109
all 110
all 111
all 112
all 113
all 114
all 115"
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
= 209 116
imp 508 83
all 509
imp 510 83
+ 54 8
= 512 101
imp 511 513
= 117 54
imp 515 83
all 516
imp 517 83
imp 518 408
+ 498 0
= 520 1
imp 521 83
all 522
imp 523 83
+ 225 54
+ 525 0
= 526 1
imp 524 527
= 5 498
imp 529 83
all 530
imp 531 83
imp 532 171
+ 498 498
= 209 534
imp 535 83
all 536
imp 537 83
imp 538 269
imp 524 539
= 102 1
imp 541 83
all 542
imp 543 83
= 28 116
imp 545 83
all 546
imp 547 83
= 11 1
imp 549 83
all 550
imp 551 83
imp 502 281
+ 226 0
= 554 116
imp 555 83
all 556
imp 557 83
+ 225 0
= 559 20
imp 560 83
all 561
imp 562 83
imp 558 563
imp 563 558
hyp
imp 511 83
= 224 54
imp 568 83
all 569
imp 570 83
= 101 20
= 554 54
imp 573 83
all 574
imp 575 83
= 116 0
imp 576 577
imp 552 578
= 149 54
imp 580 83
all 581
imp 582 83
imp 583 93
imp 552 584
all 585
imp 475 269
imp 110 587
spec 194 8 566
spec 588 0 589
imp 219 83
spec 331 0 566
spec 330 8 592
+ 54 20
s 594
+ 595 0
= 596 594
imp 597 83
all 598
imp 599 83
spec 161 512 566
+ 148 9
+ 602 0
= 603 594
imp 604 83
all 605
imp 606 83
= 596 602
imp 608 83
all 609
imp 610 83
+ 54 101
s 612
+ 613 0
+ 246 148
= 614 615
imp 616 83
all 617
imp 618 83
+ 615 0
= 620 8
imp 621 83
all 622
imp 623 83
= 614 8
imp 625 83
all 626
imp 627 83
imp 624 628
imp 619 629
+ 54 116
s 631
+ 632 0
= 633 20
imp 634 83
all 635
imp 636 83
= 633 8
imp 638 83
all 639
imp 640 83
imp 97 641
imp 637 642
all 643
+ 9 173
s 512
spec 114 646 566
spec 644 645 647
spec 630 512 648
+ 646 0
= 650 645
spec 609 0 566
+ 595 8
= 653 0
* 54 8
s 54
+ 655 656
+ 55 657
= 0 602
= 602 0
+ 655 54
+ 51 661
* 1 8
+ 663 54
+ 55 664
+ 662 665
+ 661 664
= 667 657
+ 1 54
= 669 54
* 54 20
+ 671 54
+ 343 54
+ 672 673
+ 671 656
= 674 675
+ 51 672
+ 55 673
+ 677 678
+ 55 675
= 679 680
imp 676 681
imp 670 682
* 54 101
+ 684 54
* 1 101
+ 686 54
+ 685 687
= 688 8
+ 51 685
+ 55 687
+ 690 691
+ 55 8
= 692 693
imp 689 694
imp 670 695
all 696
= 669 20
* 54 116
+ 699 54
* 1 116
+ 701 54
+ 700 702
= 703 8
+ 51 700
+ 55 702
+ 705 706
= 707 360
imp 704 708
imp 698 709
all 710
all 711
* 54 225
+ 713 54
+ 714 101
= 715 8
+ 51 714
+ 55 101
+ 717 718
= 719 360
imp 716 720
imp 698 721
all 722
all 723
all 724
+ 51 116
+ 726 718
= 727 360
imp 354 728
imp 698 729
all 730
all 731
all 732
all 733
+ 1 225
= 735 20
+ 726 358
= 737 360
imp 354 738
imp 736 739
all 740
all 741
all 742
all 743
all 744
spec 369 1 566
spec 745 54 746
spec 734 661 747
spec 725 664 748
spec 712 54 749
spec 697 657 750
spec 683 0 751
spec 6 54 566
mp 670 752 753
+ 54 54
= 755 656
+ 54 1
= 757 54
+ 55 54
+ 51 54
+ 759 760
+ 55 656
= 761 762
imp 756 763
imp 758 764
= 755 8
= 761 693
imp 766 767
imp 758 768
all 769
= 757 20
= 761 360
imp 766 772
imp 771 773
all 774
all 775
= 612 8
+ 51 101
+ 759 778
= 779 360
imp 777 780
imp 771 781
all 782
all 783
all 784
+ 55 116
+ 786 778
= 787 360
imp 354 788
imp 771 789
all 790
all 791
all 792
all 793
+ 54 225
= 795 20
+ 786 358
= 797 360
imp 354 798
imp 796 799
all 800
all 801
all 802
all 803
all 804
spec 369 54 566
spec 805 1 806
spec 794 54 807
spec 785 54 808
spec 776 54 809
spec 770 656 810
spec 765 8 811
spec 3 54 566
mp 758 812 813
= 755 0
s 757
= 816 173
refl 816
law 818
subst 817 757 54 813 819
addS 54 1
law 821
subst 815 816 656 820 822
mp 756 814 823
mp 668 754 824
= 173 665
= 9 662
+ 663 672
= 148 828
= 9 0
+ 828 0
= 602 831
imp 830 832
imp 829 833
= 246 8
= 148 0
= 615 11
imp 836 837
imp 835 838
all 839
= 223 8
+ 223 20
= 842 11
imp 269 843
imp 841 844
all 845
all 846
spec 339 9 566
spec 847 173 848
spec 840 662 849
spec 834 665 850
= 594 0
+ 51 664
+ 655 1
+ 51 854
+ 853 855
+ 664 854
= 857 661
+ 1 1
= 859 1
+ 671 1
+ 673 861
= 862 672
+ 51 673
+ 51 861
+ 864 865
= 866 677
imp 863 867
imp 860 868
+ 684 1
+ 687 870
= 871 8
+ 51 687
+ 51 870
+ 873 874
+ 51 8
= 875 876
imp 872 877
imp 860 878
all 879
= 859 20
+ 699 1
+ 702 882
= 883 8
+ 51 702
+ 51 882
+ 885 886
= 887 360
imp 884 888
imp 881 889
all 890
all 891
* 1 225
+ 893 54
+ 894 101
= 895 8
+ 51 894
+ 897 778
= 898 360
imp 896 899
imp 881 900
all 901
all 902
all 903
+ 726 778
= 905 360
imp 354 906
imp 881 907
all 908
all 909
all 910
all 911
spec 745 1 746
spec 912 664 913
spec 904 854 914
spec 892 1 915
spec 880 661 916
spec 869 0 917
spec 3 1 566
mp 860 918 919
+ 55 1
+ 760 921
= 922 759
imp 758 923
imp 670 924
= 757 8
= 922 693
imp 926 927
imp 670 928
all 929
= 922 360
imp 926 931
imp 698 932
all 933
all 934
+ 760 718
= 936 360
imp 777 937
imp 698 938
all 939
all 940
all 941
spec 734 54 747
spec 942 1 943
spec 935 54 944
spec 930 54 945
spec 925 8 946
mp 670 947 753
mp 758 948 813
mp 858 920 949
= 8 855
= 54 853
+ 663 673
= 54 953
+ 953 0
= 594 955
imp 269 956
imp 954 957
= 54 8
= 101 0
= 612 11
imp 960 961
imp 959 962
all 963
= 594 11
imp 269 965
imp 959 966
all 967
all 968
spec 339 54 566
spec 969 8 970
spec 964 853 971
spec 958 855 972
= 54 664
= 54 0
+ 663 0
= 54 976
imp 975 977
spec 348 0 566
spec 347 54 979
spec 978 664 980
= 54 54
= 54 344
imp 975 983
+ 686 0
= 8 985
imp 93 986
all 987
spec 348 8 566
spec 988 54 989
spec 984 54 990
refl 54
law 992
mp 982 991 993
mp 974 981 994
mp 952 973 995
+ 663 861
= 0 997
= 997 0
+ 1 8
spec 6 8 566
+ 1 854
+ 1 861
= 1003 5
= 861 0
+ 8 1
add0 8
law 1007
= 861 2
spec 56 8 566
refl 854
law 1011
subst 1009 655 8 1010 1012
subst 1005 1006 8 1008 1013
refl 1002
law 1015
subst 1004 854 8 1014 1016
+ 0 861
= 997 1018
spec 52 0 566
refl 855
law 1021
subst 1019 51 1 1020 1022
subst 999 1002 1000 1017 1023
subst 999 1000 8 1001 1024
subst 998 855 8 1025 1022
mp 951 996 1026
subst 852 856 662 950 1027
spec 341 8 566
subst 836 512 662 1028 1029
mp 827 851 1030
= 512 0
+ 663 1
+ 55 1033
+ 853 1034
+ 664 1033
= 1036 664
+ 343 1
+ 673 1038
= 1039 673
+ 55 1038
+ 864 1041
= 1042 678
imp 1040 1043
imp 670 1044
+ 686 1
+ 687 1046
= 1047 8
+ 55 1046
+ 873 1049
= 1050 693
imp 1048 1051
imp 670 1052
all 1053
+ 701 1
+ 702 1055
= 1056 8
+ 55 1055
+ 885 1058
= 1059 360
imp 1057 1060
imp 698 1061
all 1062
all 1063
+ 897 718
= 1065 360
imp 896 1066
imp 698 1067
all 1068
all 1069
all 1070
spec 734 664 747
spec 1071 1033 1072
spec 1064 54 1073
spec 1054 664 1074
spec 1045 0 1075
mp 670 1076 753
+ 51 1
+ 760 1078
= 1079 760
imp 758 1080
imp 860 1081
= 1079 876
imp 926 1083
imp 860 1084
all 1085
= 1079 360
imp 926 1087
imp 881 1088
all 1089
all 1090
+ 760 778
= 1092 360
imp 777 1093
imp 881 1094
all 1095
all 1096
all 1097
spec 912 54 913
spec 1098 1 1099
spec 1091 1 1100
spec 1086 54 1101
spec 1082 8 1102
mp 860 1103 919
mp 758 1104 813
mp 1037 1077 1105
= 0 1034
= 512 955
imp 93 1108
imp 954 1109
spec 969 0 970
spec 968 853 1111
spec 1110 1034 1112
mp 952 1113 995
+ 655 1038
= 0 1115
= 1115 0
add0 0
law 1118
+ 0 1033
+ 8 1038
= 1121 11
= 1038 0
add0 1
law 1124
= 1038 2
spec 52 8 566
refl 1033
law 1128
subst 1126 663 1 1127 1129
subst 1123 859 1 1125 1130
refl 1120
law 1132
subst 1122 1033 1 1131 1133
+ 0 1038
= 1115 1135
spec 56 0 566
refl 1034
law 1138
subst 1136 55 0 1137 1139
subst 1117 1120 2 1134 1140
subst 1117 2 0 1119 1141
subst 1116 1034 0 1142 1139
mp 1107 1114 1143
subst 1032 1035 665 1106 1144
spec 341 0 566
subst 830 209 665 1145 1146
mp 826 1031 1147
subst 660 666 658 825 1148
refl 645
law 1150
subst 659 645 658 1149 1151
+ 51 657
+ 1153 1034
+ 657 1033
= 1155 657
+ 675 1038
= 1157 675
+ 51 675
+ 1159 1041
= 1160 680
imp 1158 1161
imp 670 1162
+ 684 656
+ 1164 1046
= 1165 8
+ 51 1164
+ 1167 1049
= 1168 693
imp 1166 1169
imp 670 1170
all 1171
+ 699 656
+ 1173 1055
= 1174 8
+ 51 1173
+ 1176 1058
= 1177 360
imp 1175 1178
imp 698 1179
all 1180
all 1181
+ 713 656
+ 1183 101
= 1184 8
+ 51 1183
+ 1186 718
= 1187 360
imp 1185 1188
imp 698 1189
all 1190
all 1191
all 1192
spec 734 657 747
spec 1193 1033 1194
spec 1182 54 1195
spec 1172 657 1196
spec 1163 0 1197
mp 670 1198 753
+ 656 1
= 1200 656
+ 762 1078
= 1202 762
imp 1201 1203
imp 758 1204
= 1200 8
= 1202 693
imp 1206 1207
imp 758 1208
all 1209
= 1202 360
imp 1206 1211
imp 771 1212
all 1213
all 1214
+ 656 101
= 1216 8
+ 762 778
= 1218 360
imp 1217 1219
imp 771 1220
all 1221
all 1222
all 1223
spec 794 656 807
spec 1224 1 1225
spec 1215 54 1226
spec 1210 656 1227
spec 1205 8 1228
mp 758 1229 813
spec 3 656 566
mp 1201 1230 1231
mp 1156 1199 1232
= 646 1153
+ 663 675
= 595 1235
+ 1235 0
= 653 1237
imp 93 1238
imp 1236 1239
= 613 8
+ 613 20
= 1242 11
imp 269 1243
imp 1241 1244
all 1245
= 632 8
+ 632 20
= 1248 11
imp 269 1249
imp 1247 1250
all 1251
all 1252
spec 339 646 566
spec 1253 0 1254
spec 1246 1153 1255
spec 1240 1034 1256
= 595 0
+ 54 512
+ 54 594
= 1260 0
+ 853 662
+ 664 661
= 1263 657
+ 673 672
= 1265 675
+ 864 677
= 1267 1159
imp 1266 1268
imp 860 1269
+ 687 685
= 1271 8
+ 873 690
= 1273 876
imp 1272 1274
imp 860 1275
all 1276
+ 702 700
= 1278 8
+ 885 705
= 1280 360
imp 1279 1281
imp 881 1282
all 1283
all 1284
spec 904 661 914
spec 1285 1 1286
spec 1277 657 1287
spec 1270 0 1288
mp 860 1289 919
+ 760 759
= 1291 762
imp 756 1292
imp 670 1293
= 1291 693
imp 766 1295
imp 670 1296
all 1297
= 1291 360
imp 766 1299
imp 698 1300
all 1301
all 1302
spec 942 54 943
spec 1303 54 1304
spec 1298 656 1305
spec 1294 8 1306
mp 670 1307 753
mp 756 1308 823
mp 1264 1290 1309
= 512 662
= 1260 955
imp 852 1312
imp 954 1313
= 612 0
+ 54 612
= 1316 11
imp 1315 1317
imp 959 1318
all 1319
spec 969 512 970
spec 1320 853 1321
spec 1314 662 1322
mp 952 1323 995
mp 1311 1324 1028
subst 1261 1262 1153 1310 1325
spec 341 512 566
subst 1258 1259 1153 1326 1327
mp 1234 1257 1328
mp 1107 1329 1143
subst 654 1154 658 1233 1330
subst 654 658 645 1152 1331
mp 651 652 1332
intro 1333
mp 611 649 1334
= 247 54
imp 1336 83
all 1337
imp 1338 83
= 620 512
imp 1340 83
all 1341
imp 1342 83
imp 166 1343
imp 1339 1344
+ 842 0
= 1346 512
imp 1347 83
all 1348
imp 1349 83
imp 97 1350
imp 571 1351
all 1352
= 554 101
imp 1354 83
all 1355
imp 1356 83
+ 226 20
+ 1358 0
= 1359 124
imp 1360 83
all 1361
imp 1362 83
imp 97 1363
imp 1357 1364
all 1365
all 1366
spec 133 9 566
spec 1367 54 1368
spec 1353 173 1369
spec 1345 8 1370
mp 583 1371 566
mp 219 1372 566
mp 607 1335 1373
mp 600 601 1374
intro 1375
mp 591 593 1376
mp 97 590 1377
= 247 8
imp 1379 83
all 1380
imp 1381 83
imp 1382 83
imp 1383 475
spec 331 8 566
spec 1384 0 1385
s 1000
+ 1387 0
= 1388 1000
imp 1389 83
all 1390
imp 1391 83
spec 161 5 566
+ 8 148
+ 1394 0
= 1395 1000
imp 1396 83
all 1397
imp 1398 83
= 1388 1394
imp 1400 83
all 1401
imp 1402 83
+ 1 20
s 1404
+ 1405 0
+ 20 246
= 1406 1407
imp 1408 83
all 1409
imp 1410 83
+ 1407 0
= 1412 8
imp 1413 83
all 1414
imp 1415 83
= 1406 8
imp 1417 83
all 1418
imp 1419 83
imp 1416 1420
imp 1411 1421
+ 1 101
s 1423
+ 1424 0
= 1425 20
imp 1426 83
all 1427
imp 1428 83
= 1425 8
imp 1430 83
all 1431
imp 1432 83
imp 97 1433
imp 1429 1434
all 1435
+ 0 9
s 5
spec 114 1438 566
spec 1436 1437 1439
spec 1422 5 1440
+ 1438 8
= 1442 1437
spec 1401 8 566
+ 1387 20
= 1445 0
+ 55 661
= 0 1394
= 1394 0
+ 1034 662
+ 1033 661
= 1451 661
+ 1038 672
= 1453 672
+ 1041 677
+ 55 672
= 1455 1456
imp 1454 1457
imp 758 1458
+ 1046 685
= 1460 8
+ 1049 690
= 1462 693
imp 1461 1463
imp 758 1464
all 1465
+ 1055 700
= 1467 8
+ 1058 705
= 1469 360
imp 1468 1470
imp 771 1471
all 1472
all 1473
+ 893 1
+ 1475 101
= 1476 8
+ 55 1475
+ 1478 778
= 1479 360
imp 1477 1480
imp 771 1481
all 1482
all 1483
all 1484
spec 794 1033 807
spec 1485 661 1486
spec 1474 54 1487
spec 1466 661 1488
spec 1459 0 1489
mp 758 1490 813
+ 1078 759
= 1492 759
imp 670 1493
imp 670 1494
= 669 8
= 1492 693
imp 1496 1497
imp 670 1498
all 1499
= 1492 360
imp 1496 1501
imp 698 1502
all 1503
all 1504
= 1423 8
+ 1078 718
= 1507 360
imp 1506 1508
imp 698 1509
all 1510
all 1511
all 1512
spec 734 1 747
spec 1513 54 1514
spec 1505 54 1515
spec 1500 54 1516
spec 1495 8 1517
mp 670 1518 753
mp 670 1519 753
mp 1452 1491 1520
= 8 1115
+ 1115 0
= 1394 1523
imp 836 1524
imp 1522 1525
= 246 0
= 1407 11
imp 1527 1528
imp 40 1529
all 1530
spec 339 0 566
spec 338 9 1532
spec 1531 1034 1533
spec 1526 662 1534
mp 1107 1535 1143
mp 827 1536 1030
subst 1449 1450 1447 1521 1537
refl 1437
law 1539
subst 1448 1437 1447 1538 1540
+ 665 855
+ 678 865
= 1543 1456
imp 863 1544
imp 758 1545
+ 691 874
= 1547 693
imp 872 1548
imp 758 1549
all 1550
+ 706 886
= 1552 360
imp 884 1553
imp 771 1554
all 1555
all 1556
+ 55 894
+ 1558 778
= 1559 360
imp 896 1560
imp 771 1561
all 1562
all 1563
all 1564
spec 794 664 807
spec 1565 854 1566
spec 1557 54 1567
spec 1551 661 1568
spec 1546 0 1569
mp 758 1570 813
mp 858 1571 949
= 1438 665
+ 655 673
= 1387 1574
+ 1574 0
= 1445 1576
imp 269 1577
imp 1575 1578
= 1405 8
+ 1405 101
= 1581 11
imp 960 1582
imp 1580 1583
all 1584
= 1424 8
+ 1424 20
= 1587 11
imp 269 1588
imp 1586 1589
all 1590
all 1591
spec 339 1438 566
spec 1592 8 1593
spec 1585 665 1594
spec 1579 855 1595
= 1387 0
+ 54 5
+ 54 1000
= 1599 0
= 5 1034
= 1000 0
= 1599 955
imp 1602 1603
imp 954 1604
= 1404 0
+ 54 1404
= 1607 11
imp 1606 1608
imp 959 1609
all 1610
spec 969 5 970
spec 1611 853 1612
spec 1605 1034 1613
mp 952 1614 995
+ 51 1033
+ 1616 1034
+ 1033 1033
= 1618 1033
+ 1038 1038
= 1620 1038
+ 51 1038
+ 1622 1041
= 1623 1041
imp 1621 1624
imp 670 1625
+ 1046 1046
= 1627 8
+ 51 1046
+ 1629 1049
= 1630 693
imp 1628 1631
imp 670 1632
all 1633
+ 1055 1055
= 1635 8
+ 51 1055
+ 1637 1058
= 1638 360
imp 1636 1639
imp 698 1640
all 1641
all 1642
+ 51 1475
+ 1644 718
= 1645 360
imp 1477 1646
imp 698 1647
all 1648
all 1649
all 1650
spec 734 1033 747
spec 1651 1033 1652
spec 1643 54 1653
spec 1634 1033 1654
spec 1626 0 1655
mp 670 1656 753
+ 1078 1078
= 1658 1078
imp 860 1659
imp 860 1660
= 859 8
= 1658 876
imp 1662 1663
imp 860 1664
all 1665
= 1658 360
imp 1662 1667
imp 881 1668
all 1669
all 1670
+ 1078 778
= 1672 360
imp 1506 1673
imp 881 1674
all 1675
all 1676
all 1677
spec 912 1 913
spec 1678 1 1679
spec 1671 1 1680
spec 1666 1 1681
spec 1661 8 1682
mp 860 1683 919
mp 860 1684 919
mp 1619 1657 1685
= 1 1616
+ 663 1038
= 1 1688
+ 1688 0
= 1000 1690
imp 93 1691
imp 1689 1692
= 1 8
= 1404 11
imp 269 1695
imp 1694 1696
all 1697
all 1698
spec 339 1 566
spec 1699 0 1700
spec 1698 1616 1701
spec 1693 1034 1702
= 1 1033
= 1 0
= 1 976
imp 1705 1706
spec 347 1 979
spec 1707 1033 1708
= 1 1
= 1 344
imp 1705 1711
spec 988 1 989
spec 1712 1 1713
refl 1
law 1715
mp 1710 1714 1716
mp 1704 1709 1717
mp 1687 1703 1718
mp 1107 1719 1143
subst 1602 1617 1034 1686 1720
mp 1601 1615 1721
subst 1600 1035 665 1106 1722
spec 341 5 566
subst 1597 1598 665 1723 1724
mp 1573 1596 1725
mp 951 1726 1026
subst 1446 1542 1447 1572 1727
subst 1446 1447 1437 1541 1728
mp 1443 1444 1729
intro 1730
mp 1403 1441 1731
= 28 1
imp 1733 83
all 1734
imp 1735 83
= 1412 1000
imp 1737 83
all 1738
imp 1739 83
imp 1382 1740
imp 1736 1741
+ 333 0
= 1743 1000
imp 1744 83
all 1745
imp 1746 83
imp 97 1747
imp 544 1748
all 1749
spec 133 0 566
spec 132 1 1751
spec 1750 9 1752
spec 1742 0 1753
mp 552 1754 566
mp 166 1755 566
mp 1399 1732 1756
mp 1392 1393 1757
intro 1758
mp 329 1386 1759
mp 184 1378 1760
intro 1761
intro 1762
gen 1763
gen 1764
spec 586 101 1765
spec 579 20 1766
mp 544 1767 566
mp 571 1768 566
mp 572 566 1769
intro 1770
dne 1771
intro 1772
imp 213 83
= 10 54
imp 1775 83
all 1776
imp 1777 83
imp 1774 1778
spec 221 54 566
spec 1779 101 1780
mp 567 1781 566
mp 571 1773 1782
mp 558 566 1783
intro 1784
+ 350 0
= 1786 8
imp 1787 83
all 1788
imp 1789 83
s 350
+ 1791 0
= 1792 225
imp 1793 83
all 1794
imp 1795 83
imp 508 1796
imp 1790 1797
v n7
+ 1799 0
= 1800 8
imp 1801 83
all 1802
imp 1803 83
s 1799
+ 1805 0
= 1806 20
imp 1807 83
all 1808
imp 1809 83
imp 210 1810
imp 1804 1811
all 1812
= 247 20
imp 1814 83
all 1815
imp 1816 83
imp 210 1817
imp 110 1818
all 1819
all 1820
imp 199 83
imp 110 83
imp 1823 310
spec 221 8 566
spec 1824 20 1825
+ 8 20
+ 1827 101
s 1828
+ 1829 0
= 1830 1828
imp 1831 83
all 1832
imp 1833 83
+ 16 20
spec 161 1835 566
+ 101 512
+ 1837 20
+ 1838 0
= 1839 1828
imp 1840 83
all 1841
imp 1842 83
= 1830 1838
imp 1844 83
all 1845
imp 1846 83
+ 20 101
+ 1848 116
s 1849
+ 1850 0
+ 116 594
+ 1852 101
= 1851 1853
imp 1854 83
all 1855
imp 1856 83
+ 1853 0
= 1858 8
imp 1859 83
all 1860
imp 1861 83
= 1851 8
imp 1863 83
all 1864
imp 1865 83
imp 1862 1866
imp 1857 1867
+ 101 116
+ 1869 225
s 1870
+ 1871 0
= 1872 20
imp 1873 83
all 1874
imp 1875 83
= 1872 8
imp 1877 83
all 1878
imp 1879 83
imp 97 1880
imp 1876 1881
all 1882
+ 20 209
+ 1884 8
s 1835
spec 114 1886 566
spec 1883 1885 1887
spec 1868 1835 1888
+ 1886 1
= 1890 1885
spec 1845 1 566
+ 1829 1
= 1893 0
+ 655 672
+ 55 1895
= 0 1838
= 1838 0
+ 55 828
+ 51 1115
+ 1899 1900
+ 828 1115
= 1902 1895
+ 343 685
+ 671 1046
+ 1904 1905
+ 671 685
= 1906 1907
+ 55 1904
+ 51 1905
+ 1909 1910
+ 55 1907
= 1911 1912
imp 1908 1913
imp 758 1914
+ 686 700
+ 684 1055
+ 1916 1917
= 1918 8
+ 55 1916
+ 51 1917
+ 1920 1921
= 1922 693
imp 1919 1923
imp 758 1924
all 1925
+ 701 714
+ 699 1475
+ 1927 1928
= 1929 8
+ 55 1927
+ 51 1928
+ 1931 1932
= 1933 360
imp 1930 1934
imp 771 1935
all 1936
all 1937
* 54 350
+ 1939 54
+ 893 1940
+ 1941 101
= 1942 8
+ 55 1941
+ 1944 778
= 1945 360
imp 1943 1946
imp 771 1947
all 1948
all 1949
all 1950
spec 794 828 807
spec 1951 1115 1952
spec 1938 54 1953
spec 1926 1895 1954
spec 1915 0 1955
mp 758 1956 813
+ 672 1038
= 1958 672
+ 685 1046
= 1960 685
+ 690 1049
+ 55 685
= 1962 1963
imp 1961 1964
imp 670 1965
+ 700 1055
= 1967 8
+ 705 1058
= 1969 693
imp 1968 1970
imp 670 1971
all 1972
+ 714 1475
= 1974 8
+ 717 1478
= 1976 360
imp 1975 1977
imp 698 1978
all 1979
all 1980
+ 1940 101
= 1982 8
+ 51 1940
+ 1984 718
= 1985 360
imp 1983 1986
imp 698 1987
all 1988
all 1989
all 1990
spec 734 672 747
spec 1991 1038 1992
spec 1981 54 1993
spec 1973 672 1994
spec 1966 8 1995
mp 670 1996 753
+ 759 1078
= 1998 759
imp 758 1999
imp 758 2000
= 1998 693
imp 926 2002
imp 758 2003
all 2004
= 1998 360
imp 926 2006
imp 771 2007
all 2008
all 2009
spec 785 1 808
spec 2010 54 2011
spec 2005 54 2012
spec 2001 20 2013
mp 758 2014 813
mp 758 2015 813
mp 1959 1997 2016
mp 1903 1957 2017
= 8 1900
= 1884 1899
+ 655 1904
= 1837 2021
+ 2021 0
= 1838 2023
imp 269 2024
imp 2022 2025
= 1852 8
= 1853 11
imp 960 2028
imp 2027 2029
all 2030
+ 225 612
= 2032 8
+ 2032 20
= 2034 11
imp 269 2035
imp 2033 2036
all 2037
all 2038
spec 339 1884 566
spec 2039 8 2040
spec 2031 1899 2041
spec 2026 1900 2042
= 1837 0
+ 51 997
+ 55 953
+ 2045 2046
+ 997 953
= 2048 828
+ 343 870
+ 343 687
+ 2050 2051
= 2052 1904
+ 51 2050
+ 55 2051
+ 2054 2055
= 2056 1909
imp 2053 2057
imp 670 2058
+ 686 882
+ 686 702
+ 2060 2061
= 2062 8
+ 51 2060
+ 55 2061
+ 2064 2065
= 2066 693
imp 2063 2067
imp 670 2068
all 2069
+ 713 1
+ 701 2071
+ 701 894
+ 2072 2073
= 2074 8
+ 51 2072
+ 55 2073
+ 2076 2077
= 2078 360
imp 2075 2079
imp 698 2080
all 2081
all 2082
+ 1939 1
+ 893 2084
+ 2085 101
= 2086 8
+ 51 2085
+ 2088 718
= 2089 360
imp 2087 2090
imp 698 2091
all 2092
all 2093
all 2094
spec 734 997 747
spec 2095 953 2096
spec 2083 54 2097
spec 2070 828 2098
spec 2059 0 2099
mp 670 2100 753
+ 861 673
= 2102 672
+ 870 687
= 2104 685
+ 874 873
= 2106 690
imp 2105 2107
imp 860 2108
+ 882 702
= 2110 8
+ 886 885
= 2112 876
imp 2111 2113
imp 860 2114
all 2115
+ 2071 894
= 2117 8
+ 51 2071
+ 2119 897
= 2120 360
imp 2118 2121
imp 881 2122
all 2123
all 2124
+ 2084 101
= 2126 8
+ 51 2084
+ 2128 778
= 2129 360
imp 2127 2130
imp 881 2131
all 2132
all 2133
all 2134
spec 912 861 913
spec 2135 673 2136
spec 2125 1 2137
spec 2116 672 2138
spec 2109 8 2139
mp 860 2140 919
+ 921 760
= 2142 759
imp 670 2143
imp 758 2144
= 2142 693
imp 1496 2146
imp 758 2147
all 2148
= 2142 360
imp 1496 2150
imp 771 2151
all 2152
all 2153
+ 921 778
= 2155 360
imp 1506 2156
imp 771 2157
all 2158
all 2159
all 2160
spec 794 1 807
spec 2161 54 2162
spec 2154 54 2163
spec 2149 54 2164
spec 2145 20 2165
mp 758 2166 813
mp 670 2167 753
mp 2103 2141 2168
mp 2049 2101 2169
= 209 2046
= 20 2045
+ 663 2050
= 101 2173
+ 2173 0
= 1837 2175
imp 1032 2176
imp 2174 2177
= 116 8
= 1852 11
imp 852 2180
imp 2179 2181
all 2182
= 225 8
+ 225 20
= 2185 11
imp 269 2186
imp 2184 2187
all 2188
all 2189
spec 339 20 566
spec 2190 209 2191
spec 2183 2045 2192
spec 2178 2046 2193
= 0 2173
= 2173 0
spec 6 20 566
+ 1 997
+ 1 2050
= 2199 5
= 2050 0
+ 1 870
= 2202 5
= 870 0
+ 20 1
add0 20
law 2206
= 870 2
spec 56 20 566
refl 861
law 2210
subst 2208 671 20 2209 2211
subst 2204 2205 20 2207 2212
refl 1003
law 2214
subst 2203 861 20 2213 2215
+ 0 870
= 2050 2217
refl 997
law 2219
subst 2218 663 1 1127 2220
subst 2201 1003 1404 2216 2221
subst 2201 1404 20 2197 2222
refl 2198
law 2224
subst 2200 997 20 2223 2225
+ 0 2050
= 2173 2227
refl 2045
law 2229
subst 2228 51 1 1020 2230
subst 2196 2198 1404 2226 2231
subst 2196 1404 20 2197 2232
subst 2195 2045 20 2233 2230
mp 2172 2194 2234
+ 51 953
+ 55 1688
+ 2236 2237
+ 953 1688
= 2239 953
+ 343 1046
+ 2051 2241
= 2242 2051
+ 51 2051
+ 55 2241
+ 2244 2245
= 2246 2055
imp 2243 2247
imp 670 2248
+ 686 1055
+ 2061 2250
= 2251 8
+ 51 2061
+ 55 2250
+ 2253 2254
= 2255 693
imp 2252 2256
imp 670 2257
all 2258
+ 701 1475
+ 2073 2260
= 2261 8
+ 51 2073
+ 55 2260
+ 2263 2264
= 2265 360
imp 2262 2266
imp 698 2267
all 2268
all 2269
* 1 350
+ 2271 54
+ 893 2272
+ 2273 101
= 2274 8
+ 51 2273
+ 2276 718
= 2277 360
imp 2275 2278
imp 698 2279
all 2280
all 2281
all 2282
spec 734 953 747
spec 2283 1688 2284
spec 2270 54 2285
spec 2259 953 2286
spec 2249 0 2287
mp 670 2288 753
= 1047 687
+ 873 1629
= 2291 873
imp 2290 2292
imp 860 2293
+ 885 1637
= 2295 876
imp 1057 2296
imp 860 2297
all 2298
+ 894 1475
= 2300 8
+ 897 1644
= 2302 360
imp 2301 2303
imp 881 2304
all 2305
all 2306
+ 2272 101
= 2308 8
+ 51 2272
+ 2310 778
= 2311 360
imp 2309 2312
imp 881 2313
all 2314
all 2315
all 2316
spec 912 673 913
spec 2317 1038 2318
spec 2307 1 2319
spec 2299 673 2320
spec 2294 8 2321
mp 860 2322 919
spec 1082 20 1102
mp 860 2324 919
mp 758 2325 813
mp 1040 2323 2326
mp 2240 2289 2327
= 0 2237
= 54 2236
+ 663 2051
= 54 2331
+ 2331 0
= 512 2333
imp 93 2334
imp 2332 2335
spec 968 2236 1111
spec 2336 2237 2337
spec 978 953 980
= 54 673
spec 984 673 990
= 54 985
imp 975 2342
+ 701 0
= 8 2344
imp 93 2345
all 2346
spec 348 20 566
spec 2347 54 2348
spec 2343 54 2349
mp 982 2350 993
mp 2340 2341 2351
mp 954 2339 2352
mp 2330 2338 2353
+ 655 2241
= 0 2355
= 2355 0
+ 0 1688
+ 8 2241
= 2359 11
= 2241 0
+ 1 1038
+ 1 1046
= 2363 5
= 1046 0
= 1046 2
spec 52 20 566
refl 1038
law 2368
subst 2366 343 1 2367 2369
subst 2365 859 1 1125 2370
refl 2362
law 2372
subst 2364 1038 1 2371 2373
+ 0 1046
= 2241 2375
refl 1688
law 2377
subst 2376 663 1 1127 2378
subst 2361 2362 859 2374 2379
subst 2361 859 1 1125 2380
refl 2358
law 2382
subst 2360 1688 1 2381 2383
+ 0 2241
= 2355 2385
refl 2237
law 2387
subst 2386 55 0 1137 2388
subst 2357 2358 2 2384 2389
subst 2357 2 0 1119 2390
subst 2356 2237 0 2391 2388
mp 2329 2354 2392
subst 1032 2238 2046 2328 2393
mp 2171 2235 2394
subst 2044 2047 1899 2170 2395
mp 2020 2043 2396
+ 663 1905
= 0 2398
= 2398 0
+ 1 1115
+ 1 1905
= 2402 5
= 1905 0
+ 20 1046
= 2405 28
refl 1121
law 2407
subst 2406 1038 1 2371 2408
= 1905 2375
refl 1115
law 2411
subst 2410 655 8 1010 2412
subst 2404 1121 1006 2409 2413
subst 2404 1006 8 1008 2414
refl 2401
law 2416
subst 2403 1115 8 2415 2417
+ 0 1905
= 2398 2419
refl 1900
law 2421
subst 2420 51 1 1020 2422
subst 2400 2401 1000 2418 2423
subst 2400 1000 8 1001 2424
subst 2399 1900 8 2425 2422
mp 2019 2397 2426
subst 1898 1901 1896 2018 2427
refl 1885
law 2429
subst 1897 1885 1896 2428 2430
+ 51 1688
+ 1896 2432
+ 1895 1688
= 2434 1895
+ 1907 2241
= 2436 1907
+ 51 2241
+ 1912 2438
= 2439 1912
imp 2437 2440
imp 758 2441
+ 684 700
+ 2443 2250
= 2444 8
+ 55 2443
+ 51 2250
+ 2446 2447
= 2448 693
imp 2445 2449
imp 758 2450
all 2451
+ 699 714
+ 2453 2260
= 2454 8
+ 55 2453
+ 51 2260
+ 2456 2457
= 2458 360
imp 2455 2459
imp 771 2460
all 2461
all 2462
+ 713 1940
+ 2464 101
= 2465 8
+ 55 2464
+ 2467 778
= 2468 360
imp 2466 2469
imp 771 2470
all 2471
all 2472
all 2473
spec 794 1895 807
spec 2474 1688 2475
spec 2463 54 2476
spec 2452 1895 2477
spec 2442 0 2478
mp 758 2479 813
+ 1963 1629
= 2481 1963
imp 1961 2482
imp 758 2483
+ 55 700
+ 2485 1637
= 2486 693
imp 1968 2487
imp 758 2488
all 2489
+ 55 714
+ 2491 1644
= 2492 360
imp 1975 2493
imp 771 2494
all 2495
all 2496
+ 55 1940
+ 2498 778
= 2499 360
imp 1983 2500
imp 771 2501
all 2502
all 2503
all 2504
spec 794 672 807
spec 2505 1038 2506
spec 2497 54 2507
spec 2490 672 2508
spec 2484 8 2509
mp 758 2510 813
mp 1959 2511 2016
mp 2435 2480 2512
= 1 2432
= 1886 1896
+ 655 1907
= 1829 2516
+ 2516 0
= 1893 2518
imp 1705 2519
imp 2517 2520
= 1850 8
+ 1850 1
= 2523 11
imp 1705 2524
imp 2522 2525
all 2526
= 1871 8
+ 1871 20
= 2529 11
imp 269 2530
imp 2528 2531
all 2532
all 2533
spec 339 1886 566
spec 2534 1 2535
spec 2527 1896 2536
spec 2521 2432 2537
= 1829 0
+ 54 1835
+ 54 1828
= 2541 0
+ 655 861
+ 55 2543
+ 2236 2544
+ 953 2543
= 2546 1895
+ 671 870
+ 2051 2548
= 2549 1907
+ 55 2548
+ 2244 2551
= 2552 1912
imp 2550 2553
imp 670 2554
+ 684 882
+ 2061 2556
= 2557 8
+ 55 2556
+ 2253 2559
= 2560 693
imp 2558 2561
imp 670 2562
all 2563
+ 699 2071
+ 2073 2565
= 2566 8
+ 55 2565
+ 2263 2568
= 2569 360
imp 2567 2570
imp 698 2571
all 2572
all 2573
spec 2283 2543 2284
spec 2574 54 2575
spec 2564 1895 2576
spec 2555 0 2577
mp 670 2578 753
= 871 685
+ 55 870
+ 873 2581
= 2582 1963
imp 2580 2583
imp 670 2584
+ 55 882
+ 885 2586
= 2587 693
imp 884 2588
imp 670 2589
all 2590
+ 894 2071
= 2592 8
+ 55 2071
+ 897 2594
= 2595 360
imp 2593 2596
imp 698 2597
all 2598
all 2599
+ 2310 718
= 2601 360
imp 2309 2602
imp 698 2603
all 2604
all 2605
all 2606
spec 734 673 747
spec 2607 861 2608
spec 2600 54 2609
spec 2591 672 2610
spec 2585 8 2611
mp 670 2612 753
spec 925 20 946
mp 670 2614 753
mp 758 2615 813
mp 863 2613 2616
mp 2547 2579 2617
= 1835 2544
= 1828 0
= 2541 2333
imp 2620 2621
imp 2332 2622
= 1849 0
+ 54 1849
= 2625 11
imp 2624 2626
imp 959 2627
all 2628
spec 969 1835 970
spec 2629 2236 2630
spec 2623 2544 2631
mp 2330 2632 2353
+ 55 1115
+ 2634 2045
+ 1115 997
= 2636 2543
+ 1905 2050
= 2638 2548
+ 55 1905
+ 2640 2054
= 2641 2551
imp 2639 2642
imp 758 2643
+ 1917 2060
= 2645 8
+ 55 1917
+ 2647 2064
= 2648 693
imp 2646 2649
imp 758 2650
all 2651
+ 1928 2072
= 2653 8
+ 55 1928
+ 2655 2076
= 2656 360
imp 2654 2657
imp 771 2658
all 2659
all 2660
+ 2271 1
+ 713 2662
+ 2663 101
= 2664 8
+ 55 2663
+ 2666 778
= 2667 360
imp 2665 2668
imp 771 2669
all 2670
all 2671
all 2672
spec 794 1115 807
spec 2673 997 2674
spec 2661 54 2675
spec 2652 2543 2676
spec 2644 0 2677
mp 758 2678 813
+ 1038 861
= 2680 861
+ 1046 870
= 2682 870
+ 1049 874
= 2684 2581
imp 2683 2685
imp 758 2686
+ 1055 882
= 2688 8
+ 1058 886
= 2690 693
imp 2689 2691
imp 758 2692
all 2693
+ 1475 2071
= 2695 8
+ 1478 2119
= 2697 360
imp 2696 2698
imp 771 2699
all 2700
all 2701
+ 2662 101
= 2703 8
+ 55 2662
+ 2705 778
= 2706 360
imp 2704 2707
imp 771 2708
all 2709
all 2710
all 2711
spec 794 1038 807
spec 2712 861 2713
spec 2702 54 2714
spec 2694 861 2715
spec 2687 8 2716
mp 758 2717 813
+ 1078 921
= 2719 921
imp 860 2720
imp 670 2721
= 2719 693
imp 1662 2723
imp 670 2724
all 2725
= 2719 360
imp 1662 2727
imp 698 2728
all 2729
all 2730
spec 1513 1 1514
spec 2731 54 2732
spec 2726 1 2733
spec 2722 20 2734
mp 670 2735 753
mp 860 2736 919
mp 2681 2718 2737
mp 2637 2679 2738
= 16 2634
+ 655 1905
= 1827 2741
+ 2741 0
= 1828 2743
imp 960 2744
imp 2742 2745
= 1848 8
= 1849 11
imp 577 2748
imp 2747 2749
all 2750
= 1869 8
+ 1869 20
= 2753 11
imp 269 2754
imp 2752 2755
all 2756
all 2757
spec 339 16 566
spec 2758 20 2759
spec 2751 2634 2760
spec 2746 2045 2761
= 1827 0
+ 2237 1900
+ 1688 1115
= 2765 1115
+ 2241 1905
= 2767 1905
+ 2245 1910
= 2769 2640
imp 2768 2770
imp 758 2771
+ 2250 1917
= 2773 8
+ 2254 1921
= 2775 693
imp 2774 2776
imp 758 2777
all 2778
+ 2260 1928
= 2780 8
+ 2264 1932
= 2782 360
imp 2781 2783
imp 771 2784
all 2785
all 2786
+ 893 2662
+ 2788 101
= 2789 8
+ 55 2788
+ 2791 778
= 2792 360
imp 2790 2793
imp 771 2794
all 2795
all 2796
all 2797
spec 794 1688 807
spec 2798 1115 2799
spec 2787 54 2800
spec 2779 1115 2801
spec 2772 0 2802
mp 758 2803 813
= 1627 1046
= 1630 1049
imp 2805 2806
imp 670 2807
= 1638 693
imp 1636 2809
imp 670 2810
all 2811
+ 1475 1475
= 2813 8
+ 1644 1478
= 2815 360
imp 2814 2816
imp 698 2817
all 2818
all 2819
+ 51 2662
+ 2821 718
= 2822 360
imp 2704 2823
imp 698 2824
all 2825
all 2826
all 2827
spec 734 1038 747
spec 2828 1038 2829
spec 2820 54 2830
spec 2812 1038 2831
spec 2808 8 2832
mp 670 2833 753
spec 1661 20 1682
mp 860 2835 919
mp 860 2836 919
mp 1621 2834 2837
mp 2766 2804 2838
= 8 2355
+ 2355 0
= 1827 2841
imp 269 2842
imp 2840 2843
= 1848 11
imp 960 2845
imp 40 2846
all 2847
spec 338 8 1532
spec 2848 2237 2849
spec 2844 1900 2850
mp 2329 2851 2392
mp 2019 2852 2426
subst 2763 2764 2634 2839 2853
mp 2740 2762 2854
mp 2172 2855 2234
subst 2620 2635 2544 2739 2856
mp 2619 2633 2857
subst 2542 2545 1896 2618 2858
spec 341 1835 566
subst 2539 2540 1896 2859 2860
mp 2515 2538 2861
spec 1707 1688 1708
= 1 1038
spec 1712 1038 1713
= 1 985
imp 1705 2866
spec 2347 1 2348
spec 2867 1 2868
mp 1710 2869 1716
mp 2864 2865 2870
mp 1689 2863 2871
mp 2514 2862 2872
subst 1894 2433 1896 2513 2873
subst 1894 1896 1885 2431 2874
mp 1891 1892 2875
intro 2876
mp 1847 1889 2877
+ 1837 0
= 2879 1827
imp 2880 83
all 2881
imp 2882 83
+ 1852 0
= 2884 1848
imp 2885 83
all 2886
imp 2887 83
+ 1848 8
= 1858 2889
imp 2890 83
all 2891
imp 2892 83
imp 110 2893
imp 2888 2894
+ 2032 0
= 2896 1869
imp 2897 83
all 2898
imp 2899 83
+ 2034 0
+ 1869 8
= 2901 2902
imp 2903 83
all 2904
imp 2905 83
imp 97 2906
imp 2900 2907
all 2908
+ 350 631
+ 2910 0
= 2911 101
imp 2912 83
all 2913
imp 2914 83
+ 2910 20
+ 2916 0
= 2917 124
imp 2918 83
all 2919
imp 2920 83
imp 97 2921
imp 2915 2922
all 2923
all 2924
spec 133 1884 566
spec 2925 16 2926
spec 2909 8 2927
spec 2895 20 2928
+ 512 0
= 2930 20
imp 2931 83
all 2932
imp 2933 83
= 117 20
imp 2935 83
all 2936
imp 2937 83
+ 594 0
= 2939 8
imp 2940 83
all 2941
imp 2942 83
= 2884 21
imp 2944 83
all 2945
imp 2946 83
imp 2943 2947
imp 2938 2948
= 559 101
imp 2950 83
all 2951
imp 2952 83
+ 2185 0
= 2954 124
imp 2955 83
all 2956
imp 2957 83
imp 97 2958
imp 2953 2959
all 2960
= 1786 101
imp 2962 83
all 2963
imp 2964 83
+ 350 20
+ 2966 0
= 2967 124
imp 2968 83
all 2969
imp 2970 83
imp 97 2971
imp 2965 2972
all 2973
all 2974
spec 133 20 566
spec 2975 0 2976
spec 2961 209 2977
spec 2949 8 2978
mp 110 2979 566
imp 1032 2943
spec 99 209 566
spec 2981 8 2982
mp 210 2983 566
mp 2934 2980 2984
mp 2883 2929 2985
mp 199 2986 566
mp 1843 2878 2987
mp 1834 1836 2988
intro 2989
mp 1822 1826 2990
intro 2991
intro 2992
gen 2993
gen 2994
gen 2995
spec 1821 116 2996
spec 1813 101 2997
spec 1798 8 2998
mp 563 2999 566
mp 513 3000 566
intro 3001
mp 511 566 566
mp 513 3002 3003
mp 558 566 3004
intro 3005
mp 567 1785 3006
intro 3007
dne 3008
intro 3009
= 554 498
imp 3011 83
all 3012
imp 3013 83
+ 1799 54
= 10 3015
imp 3016 83
all 3017
imp 3018 83
= 5 3015
imp 3020 83
all 3021
imp 3022 83
imp 3019 3023
+ 20 54
= 10 3025
imp 3026 83
all 3027
imp 3028 83
= 5 3025
imp 3030 83
all 3031
imp 3032 83
imp 3029 3033
all 3034
s 3025
+ 3036 0
= 3037 1
imp 3038 83
all 3039
imp 3040 83
imp 3041 83
+ 101 54
s 3043
+ 3044 0
= 3045 8
imp 3046 83
all 3047
imp 3048 83
imp 3049 83
= 11 3043
imp 3051 83
all 3052
imp 3053 83
imp 3050 3054
+ 8 54
spec 331 3056 566
spec 3055 1 3057
= 209 1
imp 3059 83
all 3060
imp 3061 83
spec 161 1 566
= 209 3036
imp 3064 83
all 3065
imp 3066 83
= 209 3044
imp 3068 83
all 3069
imp 3070 83
imp 3049 213
imp 3071 3072
imp 97 213
imp 436 3074
all 3075
s 3056
spec 114 54 566
spec 3076 3077 3078
spec 3073 1 3079
= 1259 3077
spec 3065 512 566
= 0 3036
= 3036 0
+ 54 3056
+ 54 3025
= 3086 0
= 3056 662
= 3025 0
= 3086 955
imp 3089 3090
imp 954 3091
= 3043 0
+ 54 3043
= 3094 11
imp 3093 3095
imp 959 3096
all 3097
spec 969 3056 970
spec 3098 853 3099
spec 3092 662 3100
mp 952 3101 995
+ 855 853
+ 854 664
= 3104 661
+ 865 864
= 3106 677
imp 2103 3107
imp 860 3108
= 2104 8
= 2106 876
imp 3110 3111
imp 860 3112
all 3113
= 2112 360
imp 2111 3115
imp 881 3116
all 3117
all 3118
+ 2071 101
= 3120 8
+ 2119 778
= 3122 360
imp 3121 3123
imp 881 3124
all 3125
all 3126
all 3127
spec 912 854 913
spec 3128 664 3129
spec 3119 1 3130
spec 3114 661 3131
spec 3109 0 3132
mp 860 3133 919
spec 2145 8 2165
mp 758 3135 813
mp 670 3136 753
mp 3105 3134 3137
= 20 997
+ 997 0
= 3025 3140
imp 975 3141
imp 3139 3142
= 3043 11
imp 975 3144
imp 268 3145
all 3146
= 122 11
imp 269 3148
imp 2179 3149
all 3150
all 3151
spec 339 8 566
spec 3152 54 3153
spec 3147 855 3154
spec 3143 853 3155
mp 951 3156 1026
mp 952 3157 995
subst 3089 3103 662 3138 3158
mp 3088 3102 3159
subst 3087 1262 1153 1310 3160
spec 341 3056 566
subst 3084 3085 1153 3161 3162
refl 3077
law 3164
subst 3083 3077 1153 3163 3165
= 757 0
+ 853 1616
+ 864 1622
= 3169 864
imp 1040 3170
imp 860 3171
= 2291 876
imp 1048 3173
imp 860 3174
all 3175
= 2295 360
imp 1057 3177
imp 881 3178
all 3179
all 3180
spec 904 1033 914
spec 3181 1 3182
spec 3176 664 3183
spec 3172 0 3184
mp 860 3185 919
mp 1037 3186 1105
= 757 955
imp 1705 3188
imp 954 3189
= 757 11
imp 1705 3191
imp 959 3192
all 3193
spec 969 1 970
spec 3194 853 3195
spec 3190 1616 3196
mp 952 3197 995
mp 1687 3198 1718
subst 3167 3168 853 3187 3199
spec 341 1 566
subst 975 757 853 3200 3201
mp 952 1323 3202
mp 1311 3203 1028
subst 1261 1262 1153 1310 3204
subst 1261 1153 3077 3166 3205
mp 3081 3082 3206
intro 3207
mp 3067 3080 3208
mp 3041 3209 566
mp 3062 3063 3210
intro 3211
mp 3042 3058 3212
intro 3213
gen 3214
gen 3215
spec 3035 225 3216
spec 3024 116 3217
mp 3014 3218 566
mp 532 566 3219
mp 171 3010 3220
intro 3221
= 209 3015
imp 3223 83
all 3224
imp 3225 83
imp 3019 3226
= 209 3025
imp 3228 83
all 3229
imp 3230 83
imp 3029 3231
all 3232
+ 3025 0
= 3234 1
imp 3235 83
all 3236
imp 3237 83
imp 3238 83
+ 3043 0
= 3240 8
imp 3241 83
all 3242
imp 3243 83
imp 3244 83
= 10 3043
imp 3246 83
all 3247
imp 3248 83
imp 3245 3249
spec 221 3056 566
spec 3250 1 3251
= 209 3043
imp 3253 83
all 3254
imp 3255 83
imp 3244 213
imp 3256 3257
spec 3076 3056 3078
spec 3258 1 3259
= 512 3056
spec 3229 8 566
= 0 3025
refl 3056
law 3264
subst 3263 3056 662 3159 3265
mp 952 973 3202
mp 951 3267 1026
subst 852 856 662 950 3268
subst 852 662 3056 3266 3269
mp 3261 3262 3270
intro 3271
mp 3231 3260 3272
mp 3238 3273 566
mp 3062 3063 3274
intro 3275
mp 3239 3252 3276
intro 3277
gen 3278
gen 3279
spec 3233 225 3280
spec 3227 116 3281
mp 3014 3282 566
mp 502 566 3283
mp 506 3222 3284
intro 3285
mp 565 566 3286
imp 508 1790
imp 1796 3288
imp 210 1804
imp 1810 3290
all 3291
imp 210 110
imp 1817 3293
all 3294
all 3295
imp 310 83
spec 330 20 592
+ 20 512
+ 3299 101
s 3300
+ 3301 0
= 3302 3300
imp 3303 83
all 3304
imp 3305 83
+ 8 209
+ 3307 20
spec 161 3308 566
+ 246 20
+ 3310 9
+ 3311 0
= 3312 3300
imp 3313 83
all 3314
imp 3315 83
= 3302 3311
imp 3317 83
all 3318
imp 3319 83
+ 101 594
+ 3321 116
s 3322
+ 3323 0
+ 223 101
+ 3325 148
= 3324 3326
imp 3327 83
all 3328
imp 3329 83
+ 3326 0
= 3331 8
imp 3332 83
all 3333
imp 3334 83
= 3324 8
imp 3336 83
all 3337
imp 3338 83
imp 3335 3339
imp 3330 3340
+ 116 612
+ 3342 225
s 3343
+ 3344 0
= 3345 20
imp 3346 83
all 3347
imp 3348 83
= 3345 8
imp 3350 83
all 3351
imp 3352 83
imp 97 3353
imp 3349 3354
all 3355
+ 148 8
+ 3357 173
s 3308
spec 114 3359 566
spec 3356 3358 3360
spec 3341 3308 3361
+ 3359 1
= 3363 3358
spec 3318 1 566
+ 3301 1
= 3366 0
+ 655 675
+ 55 3368
= 0 3311
= 3311 0
+ 51 1895
+ 3372 2046
+ 1895 953
= 3374 3368
+ 1907 2051
+ 671 1164
= 3376 3377
+ 51 1907
+ 3379 2055
+ 55 3377
= 3380 3381
imp 3378 3382
imp 670 3383
+ 2443 2061
= 3385 8
+ 51 2443
+ 3387 2065
= 3388 693
imp 3386 3389
imp 670 3390
all 3391
+ 2453 2073
= 3393 8
+ 51 2453
+ 3395 2077
= 3396 360
imp 3394 3397
imp 698 3398
all 3399
all 3400
+ 51 2464
+ 3402 718
= 3403 360
imp 2466 3404
imp 698 3405
all 3406
all 3407
all 3408
spec 734 1895 747
spec 3409 953 3410
spec 3401 54 3411
spec 3392 3368 3412
spec 3384 0 3413
mp 670 3414 753
= 688 1164
+ 1963 873
+ 55 1164
= 3417 3418
imp 3416 3419
imp 758 3420
+ 2485 885
= 3422 693
imp 704 3423
imp 758 3424
all 3425
+ 714 894
= 3427 8
+ 2491 897
= 3429 360
imp 3428 3430
imp 771 3431
all 3432
all 3433
spec 2505 673 2506
spec 3434 54 3435
spec 3426 675 3436
spec 3421 8 3437
mp 758 3438 813
spec 765 20 811
mp 758 3440 813
mp 756 3441 823
mp 676 3439 3442
mp 3375 3415 3443
= 173 2046
= 3357 3372
+ 663 1907
= 3310 3447
+ 3447 0
= 3311 3449
imp 830 3450
imp 3448 3451
= 3325 8
= 3326 11
imp 836 3454
imp 3453 3455
all 3456
+ 226 116
= 3458 8
+ 3458 20
= 3460 11
imp 269 3461
imp 3459 3462
all 3463
all 3464
spec 339 3357 566
spec 3465 173 3466
spec 3457 3372 3467
spec 3452 2046 3468
= 3310 0
+ 51 828
+ 3471 1900
+ 51 1904
+ 3473 1910
= 3474 3379
imp 1908 3475
imp 860 3476
+ 51 1916
+ 3478 1921
= 3479 876
imp 1919 3480
imp 860 3481
all 3482
+ 51 1927
+ 3484 1932
= 3485 360
imp 1930 3486
imp 881 3487
all 3488
all 3489
+ 51 1941
+ 3491 778
= 3492 360
imp 1943 3493
imp 881 3494
all 3495
all 3496
all 3497
spec 912 828 913
spec 3498 1115 3499
spec 3490 1 3500
spec 3483 1895 3501
spec 3477 0 3502
mp 860 3503 919
mp 1903 3504 2017
= 148 3471
+ 663 1904
= 246 3507
+ 3507 0
= 3310 3509
imp 269 3510
imp 3508 3511
= 3325 11
imp 960 3513
imp 841 3514
all 3515
= 226 8
= 1358 11
imp 269 3518
imp 3517 3519
all 3520
all 3521
spec 339 148 566
spec 3522 8 3523
spec 3516 3471 3524
spec 3512 1900 3525
+ 2236 2045
+ 953 997
= 3528 828
+ 2051 2050
= 3530 1904
+ 2244 2054
= 3532 3473
imp 3531 3533
imp 860 3534
+ 2061 2060
= 3536 8
+ 2253 2064
= 3538 876
imp 3537 3539
imp 860 3540
all 3541
+ 2073 2072
= 3543 8
+ 2263 2076
= 3545 360
imp 3544 3546
imp 881 3547
all 3548
all 3549
+ 2276 778
= 3551 360
imp 2275 3552
imp 881 3553
all 3554
all 3555
all 3556
spec 912 953 913
spec 3557 997 3558
spec 3550 1 3559
spec 3542 828 3560
spec 3535 0 3561
mp 860 3562 919
= 875 690
imp 2580 3564
imp 860 3565
= 887 876
imp 884 3567
imp 860 3568
all 3569
+ 897 2119
= 3571 360
imp 2593 3572
imp 881 3573
all 3574
all 3575
spec 2317 861 2318
spec 3576 1 3577
spec 3570 672 3578
spec 3566 8 3579
mp 860 3580 919
mp 863 3581 2616
mp 3529 3563 3582
= 612 2333
imp 960 3584
imp 2332 3585
= 631 11
imp 577 3587
imp 959 3588
all 3589
spec 969 20 970
spec 3590 2236 3591
spec 3586 2045 3592
mp 2330 3593 2353
mp 2172 3594 2234
subst 1315 3527 3471 3583 3595
spec 341 20 566
subst 1527 594 3471 3596 3597
mp 3506 3526 3598
mp 2019 3599 2426
subst 3470 3472 3372 3505 3600
mp 3446 3469 3601
subst 830 209 2046 2394 1146
mp 3445 3602 3603
subst 3371 3373 3369 3444 3604
refl 3358
law 3606
subst 3370 3358 3369 3605 3607
+ 3369 2432
+ 3368 1688
= 3610 3368
+ 3377 2241
= 3612 3377
+ 3381 2438
= 3614 3381
imp 3613 3615
imp 758 3616
+ 684 1173
+ 3618 2250
= 3619 8
+ 55 3618
+ 3621 2447
= 3622 693
imp 3620 3623
imp 758 3624
all 3625
+ 699 1183
+ 3627 2260
= 3628 8
+ 55 3627
+ 3630 2457
= 3631 360
imp 3629 3632
imp 771 3633
all 3634
all 3635
+ 1939 656
+ 713 3637
+ 3638 101
= 3639 8
+ 55 3638
+ 3641 778
= 3642 360
imp 3640 3643
imp 771 3644
all 3645
all 3646
all 3647
spec 794 3368 807
spec 3648 1688 3649
spec 3636 54 3650
spec 3626 3368 3651
spec 3617 0 3652
mp 758 3653 813
= 1165 1164
+ 3418 1629
= 3656 3418
imp 3655 3657
imp 758 3658
+ 55 1173
+ 3660 1637
= 3661 693
imp 1175 3662
imp 758 3663
all 3664
+ 1183 1475
= 3666 8
+ 55 1183
+ 3668 1644
= 3669 360
imp 3667 3670
imp 771 3671
all 3672
all 3673
+ 3637 101
= 3675 8
+ 55 3637
+ 3677 778
= 3678 360
imp 3676 3679
imp 771 3680
all 3681
all 3682
all 3683
spec 794 675 807
spec 3684 1038 3685
spec 3674 54 3686
spec 3665 675 3687
spec 3659 8 3688
mp 758 3689 813
spec 1205 20 1228
mp 758 3691 813
mp 1201 3692 1231
mp 1158 3690 3693
mp 3611 3654 3694
= 3359 3369
+ 655 3377
= 3301 3697
+ 3697 0
= 3366 3699
imp 1705 3700
imp 3698 3701
= 3323 8
+ 3323 1
= 3704 11
imp 1705 3705
imp 3703 3706
all 3707
= 3344 8
+ 3344 20
= 3710 11
imp 269 3711
imp 3709 3712
all 3713
all 3714
spec 339 3359 566
spec 3715 1 3716
spec 3708 3369 3717
spec 3702 2432 3718
= 3301 0
+ 54 3308
+ 54 3300
= 3722 0
+ 2236 1896
+ 953 1895
= 3725 3368
+ 2051 1907
= 3727 3377
+ 2244 1912
= 3729 3381
imp 3728 3730
imp 670 3731
+ 2061 2443
= 3733 8
+ 2253 2446
= 3735 693
imp 3734 3736
imp 670 3737
all 3738
+ 2073 2453
= 3740 8
+ 2263 2456
= 3742 360
imp 3741 3743
imp 698 3744
all 3745
all 3746
spec 2283 1895 2284
spec 3747 54 3748
spec 3739 3368 3749
spec 3732 0 3750
mp 670 3751 753
= 1271 1164
+ 873 1963
= 3754 3418
imp 3753 3755
imp 670 3756
+ 885 2485
= 3758 693
imp 1279 3759
imp 670 3760
all 3761
+ 894 714
= 3763 8
+ 897 2491
= 3765 360
imp 3764 3766
imp 698 3767
all 3768
all 3769
spec 2607 672 2608
spec 3770 54 3771
spec 3762 675 3772
spec 3757 8 3773
mp 670 3774 753
spec 1294 20 1306
mp 670 3776 753
mp 756 3777 823
mp 1266 3775 3778
mp 3726 3752 3779
= 3308 1896
= 3300 0
= 3722 2333
imp 3782 3783
imp 2332 3784
= 3322 0
+ 54 3322
= 3787 11
imp 3786 3788
imp 959 3789
all 3790
spec 969 3308 970
spec 3791 2236 3792
spec 3785 1896 3793
mp 2330 3794 2353
+ 55 1574
+ 3796 2045
+ 1574 997
= 3798 1895
+ 671 687
+ 3800 2050
= 3801 1907
+ 55 3800
+ 3803 2054
= 3804 1912
imp 3802 3805
imp 758 3806
+ 684 702
+ 3808 2060
= 3809 8
+ 55 3808
+ 3811 2064
= 3812 693
imp 3810 3813
imp 758 3814
all 3815
+ 699 894
+ 3817 2072
= 3818 8
+ 55 3817
+ 3820 2076
= 3821 360
imp 3819 3822
imp 771 3823
all 3824
all 3825
+ 713 2272
+ 3827 101
= 3828 8
+ 55 3827
+ 3830 778
= 3831 360
imp 3829 3832
imp 771 3833
all 3834
all 3835
all 3836
spec 794 1574 807
spec 3837 997 3838
spec 3826 54 3839
spec 3816 1895 3840
spec 3807 0 3841
mp 758 3842 813
= 1547 1963
imp 2580 3844
imp 758 3845
= 1552 693
imp 884 3847
imp 758 3848
all 3849
+ 1558 2119
= 3851 360
imp 2593 3852
imp 771 3853
all 3854
all 3855
+ 55 2272
+ 3857 778
= 3858 360
imp 2309 3859
imp 771 3860
all 3861
all 3862
all 3863
spec 794 673 807
spec 3864 861 3865
spec 3856 54 3866
spec 3850 672 3867
spec 3846 8 3868
mp 758 3869 813
mp 863 3870 2616
mp 3799 3843 3871
= 3307 3796
+ 655 3800
= 3299 3874
+ 3874 0
= 3300 3876
imp 960 3877
imp 3875 3878
= 3321 8
= 3322 11
imp 577 3881
imp 3880 3882
all 3883
= 3342 8
+ 3342 20
= 3886 11
imp 269 3887
imp 3885 3888
all 3889
all 3890
spec 339 3307 566
spec 3891 20 3892
spec 3884 3796 3893
spec 3879 2045 3894
= 3299 0
+ 1900 2046
+ 1115 953
= 3898 1574
+ 1905 2051
= 3900 3800
+ 1910 2055
= 3902 3803
imp 3901 3903
imp 670 3904
+ 1917 2061
= 3906 8
+ 1921 2065
= 3908 693
imp 3907 3909
imp 670 3910
all 3911
+ 1928 2073
= 3913 8
+ 1932 2077
= 3915 360
imp 3914 3916
imp 698 3917
all 3918
all 3919
+ 51 2663
+ 3921 718
= 3922 360
imp 2665 3923
imp 698 3924
all 3925
all 3926
all 3927
spec 734 1115 747
spec 3928 953 3929
spec 3920 54 3930
spec 3912 1574 3931
spec 3905 0 3932
mp 670 3933 753
+ 1038 673
= 3935 673
+ 1046 687
= 3937 687
+ 1049 873
= 3939 691
imp 3938 3940
imp 758 3941
+ 1055 702
= 3943 8
+ 1058 885
= 3945 693
imp 3944 3946
imp 758 3947
all 3948
+ 1475 894
= 3950 8
+ 1478 897
= 3952 360
imp 3951 3953
imp 771 3954
all 3955
all 3956
spec 2712 673 2713
spec 3957 54 3958
spec 3949 673 3959
spec 3942 8 3960
mp 758 3961 813
+ 1078 760
= 3963 760
imp 670 3964
imp 860 3965
= 3963 876
imp 1496 3967
imp 860 3968
all 3969
= 3963 360
imp 1496 3971
imp 881 3972
all 3973
all 3974
spec 1678 54 1679
spec 3975 1 3976
spec 3970 54 3977
spec 3966 20 3978
mp 860 3979 919
mp 670 3980 753
mp 3936 3962 3981
mp 3899 3934 3982
= 20 2398
+ 2398 0
= 3299 3985
imp 1032 3986
imp 3984 3987
= 3321 11
imp 852 3989
imp 268 3990
all 3991
spec 3152 209 3153
spec 3992 1900 3993
spec 3988 2046 3994
mp 2019 3995 2426
mp 2171 3996 2394
subst 3896 3897 3796 3983 3997
mp 3873 3895 3998
mp 2172 3999 2234
subst 3782 3797 1896 3872 4000
mp 3781 3795 4001
subst 3723 3724 3369 3780 4002
spec 341 3308 566
subst 3720 3721 3369 4003 4004
mp 3696 3719 4005
mp 2514 4006 2872
subst 3367 3609 3369 3695 4007
subst 3367 3369 3358 3608 4008
mp 3364 3365 4009
intro 4010
mp 3320 3362 4011
+ 3310 0
= 4013 3299
imp 4014 83
all 4015
imp 4016 83
+ 3325 0
= 4018 3321
imp 4019 83
all 4020
imp 4021 83
+ 3321 8
= 3331 4023
imp 4024 83
all 4025
imp 4026 83
imp 166 4027
imp 4022 4028
+ 3458 0
= 4030 3342
imp 4031 83
all 4032
imp 4033 83
+ 3460 0
+ 3342 8
= 4035 4036
imp 4037 83
all 4038
imp 4039 83
imp 97 4040
imp 4034 4041
all 4042
+ 1791 225
+ 4044 0
= 4045 101
imp 4046 83
all 4047
imp 4048 83
+ 4044 20
+ 4050 0
= 4051 124
imp 4052 83
all 4053
imp 4054 83
imp 97 4055
imp 4049 4056
all 4057
all 4058
spec 133 3357 566
spec 4059 3307 4060
spec 4043 173 4061
spec 4029 20 4062
= 28 512
imp 4064 83
all 4065
imp 4066 83
= 224 101
imp 4068 83
all 4069
imp 4070 83
= 4018 124
imp 4072 83
all 4073
imp 4074 83
imp 110 4075
imp 4071 4076
+ 116 8
= 1359 4078
imp 4079 83
all 4080
imp 4081 83
imp 97 4082
imp 558 4083
all 4084
= 1792 101
imp 4086 83
all 4087
imp 4088 83
+ 1791 20
+ 4090 0
= 4091 124
imp 4092 83
all 4093
imp 4094 83
imp 97 4095
imp 4089 4096
all 4097
all 4098
spec 133 148 566
spec 4099 8 4100
spec 4085 8 4101
spec 4077 209 4102
mp 1817 4103 566
= 8 209
imp 269 110
spec 99 8 566
spec 4106 209 4107
= 0 512
refl 209
law 4110
subst 4109 209 8 566 4111
mp 4105 4108 4112
mp 4067 4104 4113
mp 4017 4063 4114
mp 310 4115 566
mp 3316 4012 4116
mp 3306 3309 4117
intro 4118
mp 3297 3298 4119
intro 4120
intro 4121
gen 4122
gen 4123
gen 4124
spec 3296 116 4125
spec 3292 101 4126
spec 3289 8 4127
mp 558 4128 566
mp 513 4129 566
intro 4130
= 1792 8
imp 4132 83
all 4133
imp 4134 83
imp 4135 213
imp 166 213
all 4137
imp 1778 83
spec 330 54 592
+ 3077 0
= 4141 3056
imp 4142 83
all 4143
imp 4144 83
+ 0 54
spec 161 4146 566
= 603 3056
imp 4148 83
all 4149
imp 4150 83
= 4141 602
imp 4152 83
all 4153
imp 4154 83
= 3037 615
imp 4156 83
all 4157
imp 4158 83
= 3037 8
imp 4160 83
all 4161
imp 4162 83
imp 624 4163
imp 4159 4164
= 3045 20
imp 4166 83
all 4167
imp 4168 83
imp 97 3049
imp 4169 4170
all 4171
s 4146
spec 114 4173 566
spec 4172 645 4174
spec 4165 4146 4175
+ 4173 8
= 4177 645
spec 4153 8 566
+ 3077 20
= 4180 0
+ 663 656
+ 55 4182
+ 4183 855
+ 4182 854
= 4185 657
+ 343 656
+ 4187 861
= 4188 675
+ 55 4187
+ 4190 865
= 4191 680
imp 4189 4192
imp 758 4193
+ 686 656
+ 4195 870
= 4196 8
+ 55 4195
+ 4198 874
= 4199 693
imp 4197 4200
imp 758 4201
all 4202
+ 701 656
+ 4204 882
= 4205 8
+ 55 4204
+ 4207 886
= 4208 360
imp 4206 4209
imp 771 4210
all 4211
all 4212
+ 893 656
+ 4214 101
= 4215 8
+ 55 4214
+ 4217 778
= 4218 360
imp 4216 4219
imp 771 4220
all 4221
all 4222
all 4223
spec 794 4182 807
spec 4224 854 4225
spec 4213 54 4226
spec 4203 657 4227
spec 4194 0 4228
mp 758 4229 813
+ 51 656
+ 4231 921
= 4232 762
imp 1201 4233
imp 670 4234
= 4232 693
imp 1206 4236
imp 670 4237
all 4238
= 4232 360
imp 1206 4240
imp 698 4241
all 4242
all 4243
+ 4231 718
= 4245 360
imp 1217 4246
imp 698 4247
all 4248
all 4249
all 4250
spec 734 656 747
spec 4251 1 4252
spec 4244 54 4253
spec 4239 656 4254
spec 4235 8 4255
mp 670 4256 753
mp 1201 4257 1231
mp 4186 4230 4258
= 4173 4183
+ 655 4187
= 3077 4261
+ 4261 0
= 4180 4263
imp 269 4264
imp 4262 4265
= 3036 8
+ 3036 101
= 4268 11
imp 960 4269
imp 4267 4270
all 4271
= 3044 8
+ 3044 20
= 4274 11
imp 269 4275
imp 4273 4276
all 4277
all 4278
spec 339 4173 566
spec 4279 8 4280
spec 4272 4183 4281
spec 4266 855 4282
= 3077 0
+ 54 4146
= 3085 0
+ 853 665
+ 664 664
= 4288 4182
+ 673 673
= 4290 4187
+ 864 678
= 4292 4190
imp 4291 4293
imp 670 4294
+ 687 687
= 4296 8
+ 873 691
= 4298 693
imp 4297 4299
imp 670 4300
all 4301
+ 702 702
= 4303 8
+ 885 706
= 4305 360
imp 4304 4306
imp 698 4307
all 4308
all 4309
spec 1071 664 1072
spec 4310 54 4311
spec 4302 4182 4312
spec 4295 0 4313
mp 670 4314 753
+ 760 760
= 4316 4231
imp 756 4317
imp 860 4318
= 4316 876
imp 766 4320
imp 860 4321
all 4322
= 4316 360
imp 766 4324
imp 881 4325
all 4326
all 4327
spec 1098 54 1099
spec 4328 1 4329
spec 4323 656 4330
spec 4319 8 4331
mp 860 4332 919
mp 756 4333 823
mp 4289 4315 4334
= 4146 665
= 3056 0
= 3085 955
imp 4337 4338
imp 954 4339
= 3086 11
imp 3089 4341
imp 959 4342
all 4343
spec 969 4146 970
spec 4344 853 4345
spec 4340 665 4346
mp 952 4347 995
+ 1034 853
+ 1033 664
= 4350 664
+ 1041 864
= 4352 678
imp 3936 4353
imp 758 4354
= 3937 8
= 3939 693
imp 4356 4357
imp 758 4358
all 4359
= 3945 360
imp 3944 4361
imp 771 4362
all 4363
all 4364
spec 1485 664 1486
spec 4365 54 4366
spec 4360 664 4367
spec 4355 0 4368
mp 758 4369 813
spec 3966 8 3978
mp 860 4371 919
mp 670 4372 753
mp 4351 4370 4373
= 3056 1523
imp 975 4375
imp 1522 4376
= 3025 11
imp 975 4378
imp 40 4379
all 4380
spec 338 54 1532
spec 4381 1034 4382
spec 4377 853 4383
mp 1107 4384 1143
mp 952 4385 995
subst 4337 4349 665 4374 4386
mp 4336 4348 4387
subst 4286 4287 4183 4335 4388
spec 341 4146 566
subst 4284 4285 4183 4389 4390
mp 4260 4283 4391
mp 951 4392 1026
subst 4181 4184 658 4259 4393
subst 4181 658 645 1152 4394
mp 4178 4179 4395
intro 4396
mp 4155 4176 4397
= 620 21
imp 4399 83
all 4400
imp 4401 83
imp 166 4402
imp 1817 4403
= 1346 124
imp 4405 83
all 4406
imp 4407 83
imp 97 4408
imp 4071 4409
all 4410
spec 1367 0 1368
spec 4411 173 4412
spec 4404 54 4413
mp 166 4414 566
mp 1778 4415 566
mp 4151 4398 4416
mp 4145 4147 4417
intro 4418
mp 4139 4140 4419
intro 4420
gen 4421
gen 4422
spec 4138 116 4423
spec 4136 101 4424
mp 558 4425 566
mp 511 566 4426
mp 513 4131 4427
intro 4428
mp 506 4429 3284
intro 4430
mp 564 3287 4431
intro 4432
intro 4433
= 525 1
imp 4435 1710
* 498 0
+ 4437 1
= 4438 1
imp 4439 83
all 4440
imp 4441 83
imp 4442 83
imp 502 4443
imp 4444 83
imp 502 4445
imp 4446 83
imp 4436 4447
imp 4448 83
imp 4435 281
+ 4437 101
= 4451 1
imp 4452 83
all 4453
imp 4454 83
imp 4455 83
imp 506 4456
imp 4457 83
imp 502 4458
imp 4459 83
imp 4450 4460
imp 4461 83
= 498 1
= 101 1
imp 4463 4464
= 224 3015
imp 4466 83
all 4467
imp 4468 83
* 3015 0
+ 4470 116
= 4471 1
imp 4472 83
all 4473
imp 4474 83
imp 4475 83
imp 4469 4476
imp 4477 83
imp 3226 4478
imp 4479 83
imp 4465 4480
imp 4481 83
imp 4463 171
+ 4470 8
= 4484 1
imp 4485 83
all 4486
imp 4487 83
imp 4488 83
imp 3019 4489
imp 4490 83
imp 3226 4491
imp 4492 83
imp 4483 4493
imp 4494 83
imp 4495 960
imp 4482 4496
= 3015 1
imp 4498 408
v n8
+ 4500 54
= 209 4501
imp 4502 83
all 4503
imp 4504 83
= 149 4501
imp 4506 83
all 4507
imp 4508 83
* 4501 0
+ 4510 20
= 4511 1
imp 4512 83
all 4513
imp 4514 83
imp 4515 83
imp 4509 4516
imp 4517 83
imp 4505 4518
imp 4519 83
imp 4499 4520
imp 4521 83
imp 4498 171
= 10 4501
imp 4524 83
all 4525
imp 4526 83
+ 4510 8
= 4528 1
imp 4529 83
all 4530
imp 4531 83
imp 4532 83
imp 4527 4533
imp 4534 83
imp 4505 4535
imp 4536 83
imp 4523 4537
imp 4538 83
imp 4539 93
imp 4522 4540
all 4541
= 293 1
imp 4543 83
all 4544
imp 4545 83
imp 4546 83
imp 291 4547
imp 4548 83
imp 287 4549
imp 4550 83
imp 409 4551
imp 4552 83
imp 281 171
= 311 1
imp 4555 83
all 4556
imp 4557 83
imp 4558 83
imp 310 4559
imp 4560 83
imp 287 4561
imp 4562 83
imp 4554 4563
imp 4564 83
imp 4565 93
imp 4553 4566
all 4567
all 4568
spec 327 1 566
spec 4569 525 4570
spec 4542 20 4571
spec 4497 1 4572
mp 4462 4573 566
intro 1716
mp 4436 566 4575
mp 502 566 566
* 525 1
+ 4578 1
= 4579 1
spec 4440 1 566
* 498 1
+ 4582 1
= 4583 0
= 4583 2
= 4582 0
* 795 1
mul0 795
law 4588
* 0 1
= 4582 4590
+ 0 350
= 1786 4592
spec 18 225 566
spec 4593 54 4594
refl 4578
law 4596
subst 4591 525 795 4595 4597
subst 4586 4587 1 4589 4598
refl 4579
law 4600
subst 4585 4578 1 4599 4601
subst 4584 859 1 1125 4602
mp 4580 4581 4603
intro 4604
mp 4442 4577 4605
intro 4606
intro 4607
mp 4446 4576 4608
intro 4609
mp 4449 4574 4610
intro 4611
mp 553 4434 4612
intro 4613
imp 4495 171
spec 496 525 566
spec 4615 20 4616
mp 4462 4617 566
mp 281 4614 4618
intro 4619
imp 533 83
imp 528 4621
imp 4622 83
+ 3015 0
= 4624 1
imp 4625 83
all 4626
imp 4627 83
imp 4628 521
imp 3023 171
imp 4630 83
imp 4629 4631
imp 4632 83
imp 4633 552
imp 1736 549
= 5 20
imp 4636 83
all 4637
imp 4638 83
imp 4639 171
imp 4640 83
imp 4635 4641
imp 4642 83
imp 4643 552
all 4644
spec 482 1 566
spec 4645 525 4646
spec 4634 0 4647
mp 4623 4648 566
mp 552 4620 4649
intro 4650
imp 519 83
imp 514 4652
imp 4653 83
= 209 225
imp 4655 83
all 4656
imp 4657 83
imp 4658 508
= 559 54
imp 4660 83
all 4661
imp 4662 83
imp 4663 171
imp 4664 83
imp 4659 4665
imp 4666 83
= 11 225
imp 4668 83
all 4669
imp 4670 83
imp 4667 4671
= 28 350
imp 4673 83
all 4674
imp 4675 83
imp 4676 4668
= 1786 20
imp 4678 83
all 4679
imp 4680 83
imp 4681 171
imp 4682 83
imp 4677 4683
imp 4684 83
= 11 350
imp 4686 83
all 4687
imp 4688 83
imp 4685 4689
all 4690
spec 482 101 566
spec 4691 54 4692
spec 4672 8 4693
mp 4654 4694 566
mp 548 4651 4695
intro 4696
imp 4495 552
imp 494 552
all 4699
spec 478 1 566
spec 4700 525 4701
spec 4698 20 4702
mp 4462 4703 566
mp 544 4697 4704
intro 4705
imp 4435 171
= 10 498
imp 4708 83
all 4709
imp 4710 83
+ 4437 8
= 4712 1
imp 4713 83
all 4714
imp 4715 83
imp 4716 83
imp 4711 4717
imp 4718 83
imp 502 4719
imp 4720 83
imp 4707 4721
imp 4722 83
spec 4497 0 4572
mp 4462 4724 566
imp 521 171
+ 3056 0
= 4727 1
imp 4728 171
all 4729
spec 194 0 566
spec 193 1 4731
imp 1774 552
spec 331 1 566
spec 4733 0 4734
+ 3025 8
+ 4736 0
= 4737 1
imp 4738 83
all 4739
imp 4740 83
= 209 4736
imp 4742 83
all 4743
imp 4744 83
+ 3043 20
= 209 4746
imp 4747 83
all 4748
imp 4749 83
+ 4746 0
= 4751 8
imp 4752 83
all 4753
imp 4754 83
imp 4755 213
imp 4750 4756
spec 3076 4727 3078
spec 4757 1 4758
+ 54 16
= 4760 4727
spec 4743 16 566
+ 54 1827
= 4763 0
= 0 4736
= 4736 0
+ 662 1034
+ 661 1033
= 4768 661
+ 677 1041
= 4770 1456
imp 1959 4771
imp 670 4772
= 1960 8
= 1962 693
imp 4774 4775
imp 670 4776
all 4777
= 1969 360
imp 1968 4779
imp 698 4780
all 4781
all 4782
spec 725 1033 748
spec 4783 54 4784
spec 4778 661 4785
spec 4773 0 4786
mp 670 4787 753
spec 2001 8 2013
mp 758 4789 813
mp 758 4790 813
mp 4769 4788 4791
= 3025 828
= 4736 831
imp 93 4794
imp 4793 4795
= 3043 8
= 4746 11
imp 269 4798
imp 4797 4799
all 4800
+ 116 54
= 4802 8
+ 4802 20
= 4804 11
imp 269 4805
imp 4803 4806
all 4807
all 4808
spec 339 3056 566
spec 4809 0 4810
spec 4801 662 4811
spec 4796 1034 4812
mp 3088 4813 3159
mp 1107 4814 1143
subst 4766 4767 1447 4792 4815
refl 4727
law 4817
subst 4765 4727 1447 4816 4818
+ 55 854
+ 853 4820
+ 55 861
+ 864 4822
= 4823 1456
imp 863 4824
imp 670 4825
= 2582 693
imp 872 4827
imp 670 4828
all 4829
= 2587 360
imp 884 4831
imp 698 4832
all 4833
all 4834
spec 1071 854 1072
spec 4835 54 4836
spec 4830 661 4837
spec 4826 0 4838
mp 670 4839 753
mp 858 4840 949
= 16 4820
= 4763 955
imp 2763 4843
imp 954 4844
= 1848 0
+ 54 1848
= 4847 11
imp 4846 4848
imp 959 4849
all 4850
spec 969 16 970
spec 4851 853 4852
spec 4845 4820 4853
mp 952 4854 3202
+ 1034 855
+ 1033 854
= 4857 854
+ 1041 865
= 4859 4822
imp 2681 4860
imp 758 4861
= 2682 8
= 2684 693
imp 4863 4864
imp 758 4865
all 4866
= 2690 360
imp 2689 4868
imp 771 4869
all 4870
all 4871
spec 1485 854 1486
spec 4872 54 4873
spec 4867 854 4874
spec 4862 0 4875
mp 758 4876 813
spec 2722 8 2734
mp 670 4878 753
mp 860 4879 919
mp 4858 4877 4880
= 1827 1523
imp 269 4882
imp 1522 4883
spec 2848 1034 2849
spec 4884 855 4885
mp 1107 4886 1143
mp 951 4887 1026
subst 2763 4856 4820 4881 4888
mp 4842 4855 4889
subst 4764 4821 1447 4841 4890
subst 4764 1447 4727 4819 4891
mp 4761 4762 4892
intro 4893
mp 4745 4759 4894
imp 4766 4755
spec 99 4727 566
spec 4896 1 4897
mp 4728 4898 566
mp 4741 4895 4899
mp 3062 3063 4900
intro 4901
mp 1774 4735 4902
mp 552 4732 4903
= 10 1
imp 4905 83
all 4906
imp 4907 83
imp 4908 83
spec 330 1 592
mp 4909 4910 4902
mp 91 4904 4911
intro 4912
gen 4913
gen 4914
spec 4730 225 4915
spec 4726 0 4916
mp 527 4917 566
intro 4918
mp 4707 566 4919
imp 521 3019
imp 4728 3029
all 4922
= 3234 8
imp 4924 83
all 4925
imp 4926 83
imp 4927 83
spec 3250 0 3251
mp 4928 4929 4902
intro 4930
gen 4931
gen 4932
spec 4923 225 4933
spec 4921 0 4934
mp 527 4935 566
mp 4711 566 4936
* 525 54
+ 4938 0
= 4939 1
spec 4714 54 566
* 498 54
+ 4942 0
= 4943 1
imp 521 4944
* 3056 54
+ 4946 0
= 4947 1
imp 4728 4948
all 4949
* 3025 54
+ 4951 8
= 5 4952
imp 4953 83
all 4954
imp 4955 83
+ 4952 0
= 4957 1
imp 4958 83
all 4959
imp 4960 83
* 3043 54
+ 4962 20
+ 4963 0
= 4964 8
imp 4965 83
all 4966
imp 4967 83
= 11 4963
imp 4969 83
all 4970
imp 4971 83
= 4952 0
imp 4972 4973
imp 4968 4974
spec 194 4947 566
spec 4975 1 4976
= 209 4952
imp 4978 83
all 4979
imp 4980 83
imp 4981 83
spec 4733 4947 4734
mp 4982 4983 4902
mp 4961 4977 4984
s 4952
+ 4986 0
= 4987 1
imp 4988 83
all 4989
imp 4990 83
imp 4991 83
s 4963
+ 4993 0
= 4994 8
imp 4995 83
all 4996
imp 4997 83
imp 4998 83
imp 4999 4972
spec 331 4947 566
spec 5000 1 5001
mp 4992 5002 4902
mp 4956 4985 5003
intro 5004
gen 5005
gen 5006
spec 4950 225 5007
spec 4945 0 5008
mp 527 5009 566
mp 4940 4941 5010
intro 5011
mp 4716 4937 5012
intro 5013
intro 5014
mp 4720 4920 5015
intro 5016
mp 4723 4725 5017
intro 5018
imp 4633 4629
imp 4643 4635
all 5021
spec 207 1 566
spec 5022 525 5023
spec 5020 0 5024
mp 4623 5025 566
mp 524 5026 566
mp 527 5019 5027
intro 5028
intro 5029
mp 540 4706 5030
intro 5031
mp 533 566 566
intro 5033
intro 5034
mp 4622 566 5035
intro 5036
dne 5037
mp 533 5032 5038
intro 5039
mp 528 566 566
intro 5041
intro 5042
mp 4622 566 5043
intro 5044
dne 5045
mp 528 5040 5046
intro 5047
mp 519 566 566
intro 5049
intro 5050
mp 4653 566 5051
intro 5052
dne 5053
mp 519 5048 5054
intro 5055
mp 514 566 566
intro 5057
intro 5058
mp 4653 566 5059
intro 5060
dne 5061
mp 514 5056 5062
intro 5063
mp 4459 566 566
intro 5065
intro 5066
mp 4461 566 5067
intro 5068
dne 5069
mp 502 5070 566
mp 506 566 566
intro 5072
intro 5073
mp 4457 5071 5074
intro 5075
dne 5076
intro 5077
mp 507 5064 5078
intro 5079
intro 5080
intro 5081
intro 5082
intro 5083
intro 5084
intro 5085
gen 5086
gen 5087
gen 5088
gen 5089
gen 5090
gen 5091
intro 5092
imp 408 1710
+ 70 1
= 5095 1
imp 5096 83
all 5097
imp 5098 83
imp 5099 83
imp 436 5100
imp 5101 83
imp 436 5102
imp 5103 83
imp 5094 5104
imp 5105 83
imp 4464 408
= 149 116
imp 5108 83
all 5109
imp 5110 83
* 116 0
+ 5112 20
= 5113 1
imp 5114 83
all 5115
imp 5116 83
imp 5117 83
imp 5111 5118
imp 5119 83
imp 511 5120
imp 5121 83
imp 5107 5122
imp 5123 83
imp 4464 171
+ 5112 8
= 5126 1
imp 5127 83
all 5128
imp 5129 83
imp 5130 83
imp 413 5131
imp 5132 83
imp 511 5133
imp 5134 83
imp 5125 5135
imp 5136 83
imp 5137 93
imp 5124 5138
all 5139
spec 4569 8 4570
spec 5140 0 5141
spec 4567 1 5142
mp 494 5143 566
mp 5094 566 4575
mp 436 566 566
* 8 1
+ 5147 1
= 5148 1
spec 5097 1 566
* 20 1
+ 5151 1
= 5152 0
= 5152 2
mul0 8
law 5155
refl 5148
law 5157
subst 5154 5147 1 5156 5158
subst 5153 859 1 1125 5159
mp 5149 5150 5160
intro 5161
mp 5099 5146 5162
intro 5163
intro 5164
mp 5103 5145 5165
intro 5166
mp 5106 5144 5167
intro 5168
gen 5169
gen 5170
mp 497 5093 5171
intro 5172
imp 106 83
= 16 20
spec 473 8 566
mp 200 566 566
intro 5177
intro 5178
mp 203 566 5179
intro 5180
dne 5181
= 117 8
imp 5183 83
all 5184
imp 5185 83
imp 5186 83
= 11 116
imp 5188 83
all 5189
imp 5190 83
imp 5187 5191
spec 186 20 566
spec 5192 8 5193
mp 5174 5194 566
mp 199 5182 5195
spec 18 0 566
spec 17 8 5197
subst 2763 11 20 5196 5198
mp 5175 5176 5199
intro 5200
mp 475 566 5201
intro 5202
= 0 8
mp 201 566 566
intro 5205
intro 5206
mp 203 566 5207
intro 5208
dne 5209
mp 106 5210 566
refl 0
law 5212
subst 5204 0 1 5211 5213
spec 91 20 566
subst 5191 1 0 5214 5215
mp 475 566 5216
intro 5217
mp 5174 5203 5218
intro 5219
dne 5220
intro 5221
gen 5222
gen 5223
gen 5224
mp 483 5173 5225
intro 5226
+ 137 0
= 5228 116
imp 5229 83
imp 413 5230
imp 5231 83
imp 5232 83
all 5233
imp 5234 83
imp 287 5235
imp 5236 83
imp 4554 5237
imp 5238 83
imp 5239 83
all 5240
= 394 225
imp 5242 83
imp 310 5243
imp 5244 83
imp 5245 83
all 5246
imp 5247 83
imp 436 5248
imp 5249 83
imp 432 5250
imp 5251 83
imp 5252 83
all 5253
imp 5254 83
spec 444 20 566
spec 5255 8 5256
+ 8 70
= 5258 101
spec 546 70 566
+ 20 137
= 5261 0
= 136 225
imp 5263 83
imp 261 5264
imp 5265 83
imp 5266 83
all 5267
imp 5268 83
imp 511 5269
imp 5270 83
imp 5107 5271
imp 5272 83
= 0 116
imp 4464 5274
= 5126 225
imp 5276 83
all 5277
imp 5278 83
imp 5279 83
imp 413 5280
imp 5281 83
imp 511 5282
imp 5283 83
imp 5275 5284
imp 5285 83
imp 5286 5229
imp 5273 5287
= 116 1
imp 5289 408
= 10 350
imp 5291 83
all 5292
imp 5293 83
* 225 20
+ 5295 0
= 5296 350
imp 5297 83
imp 5294 5298
imp 5299 83
imp 5300 83
all 5301
imp 5302 83
imp 4658 5303
imp 5304 83
imp 5290 5305
imp 5306 83
= 0 225
imp 5289 5308
+ 357 8
= 5310 350
imp 5311 83
all 5312
imp 5313 83
imp 5314 83
imp 261 5315
imp 5316 83
imp 4658 5317
imp 5318 83
imp 5309 5319
imp 5320 83
imp 5321 264
imp 5307 5322
all 5323
= 415 1799
imp 5325 83
imp 413 5326
imp 5327 83
imp 5328 83
all 5329
imp 5330 83
imp 287 5331
imp 5332 83
imp 409 5333
imp 5334 83
= 0 350
imp 281 5336
= 311 1799
imp 5338 83
all 5339
imp 5340 83
imp 5341 83
imp 310 5342
imp 5343 83
imp 287 5344
imp 5345 83
imp 5337 5346
imp 5347 83
= 394 350
imp 5348 5349
imp 5335 5350
all 5351
all 5352
spec 457 101 566
spec 5353 20 5354
spec 5324 0 5355
spec 5288 8 5356
mp 5239 5357 566
mp 304 5358 566
* 0 20
+ 5360 8
+ 137 20
= 0 5362
= 5362 45
* 0 101
= 292 5365
spec 66 20 566
spec 5366 0 5367
refl 360
law 5369
subst 5364 70 5360 5368 5370
subst 5363 360 5361 5371 5370
+ 8 5360
= 28 45
spec 18 8 566
spec 5374 5360 5375
= 5261 28
refl 5258
law 5378
subst 5377 70 5360 5368 5379
subst 5262 5373 5361 5376 5380
subst 5262 5361 360 5372 5381
subst 5262 360 101 5359 5382
mp 5259 5260 5383
intro 5384
mp 548 566 5385
intro 5386
gen 5387
mp 5241 5257 5388
intro 5389
dne 5390
intro 5391
gen 5392
gen 5393
gen 5394
mp 479 5227 5395
intro 5396
imp 281 83
imp 4464 281
+ 252 0
= 5400 225
imp 5401 83
imp 261 5402
imp 5403 83
imp 5404 83
all 5405
imp 5406 83
imp 511 5407
imp 5408 83
imp 5399 5409
imp 5410 83
imp 5286 419
imp 5411 5412
imp 511 5413
imp 5321 267
imp 5307 5415
imp 4658 5416
all 5417
imp 5349 83
imp 310 5419
imp 5420 83
imp 5348 5421
imp 5335 5422
imp 287 5423
all 5424
all 5425
spec 451 101 566
spec 5426 20 5427
spec 5418 8 5428
spec 5414 0 5429
= 1 20
imp 5431 83
= 5 101
imp 5433 83
all 5434
imp 5435 83
imp 1705 83
imp 5437 213
imp 91 5438
spec 190 1 566
spec 5439 20 5440
mp 5436 5441 5215
subst 171 1 20 566 1716
mp 281 566 5443
intro 5444
mp 5432 5442 5445
mp 287 5430 5446
mp 426 5447 566
mp 322 5448 566
mp 395 566 566
intro 5450
intro 5451
mp 397 5449 5452
intro 5453
dne 5454
mp 395 566 5455
intro 5456
+ 414 8
= 5458 0
mp 306 566 566
intro 5460
intro 5461
mp 321 566 5462
intro 5463
dne 5464
mp 281 5465 566
spec 6 0 566
= 5458 16
= 414 0
= 414 5360
refl 69
law 5471
subst 5470 20 1 566 5472
subst 5469 663 1 1127 5473
refl 394
law 5475
subst 5468 69 1 5474 5476
subst 5459 5 0 5467 5477
subst 5459 0 101 5466 5478
mp 395 566 5479
intro 5480
mp 5398 5457 5481
intro 5482
dne 5483
intro 5484
intro 5485
gen 5486
gen 5487
gen 5488
gen 5489
mp 458 5397 5490
intro 5491
mp 423 566 566
intro 5493
intro 5494
mp 425 566 5495
intro 5496
dne 5497
mp 287 5498 566
= 5458 116
imp 5500 83
imp 5111 5501
imp 5502 83
= 5113 225
imp 5504 83
all 5505
imp 5506 83
imp 5507 83
imp 5111 5508
imp 5509 83
imp 251 5505
imp 5511 83
* 225 116
+ 5513 0
= 5514 350
imp 5515 83
imp 5294 5516
imp 5517 83
= 8 20
imp 5519 83
imp 960 5520
= 149 225
imp 5522 83
all 5523
imp 5524 83
+ 252 8
= 5526 225
imp 5527 83
imp 5525 5528
imp 5529 83
= 247 350
imp 5531 83
all 5532
imp 5533 83
+ 5513 20
= 5535 350
imp 5536 83
imp 5534 5537
imp 5538 83
* 225 8
+ 5540 0
= 5541 350
imp 5542 83
imp 5294 5543
imp 5544 83
imp 2179 270
imp 5546 83
imp 5545 5547
imp 5539 5548
= 224 1799
imp 5550 83
all 5551
imp 5552 83
* 350 225
+ 5554 101
= 5555 1799
imp 5556 83
imp 5553 5557
imp 5558 83
= 10 1799
imp 5560 83
all 5561
imp 5562 83
* 350 8
+ 5564 0
= 5565 1799
imp 5566 83
imp 5563 5567
imp 5568 83
imp 960 83
imp 2184 5570
imp 5571 83
imp 5569 5572
imp 5559 5573
all 5574
= 247 4500
imp 5576 83
all 5577
imp 5578 83
* 1799 350
+ 5580 20
= 5581 4500
imp 5582 83
imp 5579 5583
imp 5584 83
= 10 4500
imp 5586 83
all 5587
imp 5588 83
* 1799 8
+ 5590 0
= 5591 4500
imp 5592 83
imp 5589 5593
imp 5594 83
= 350 8
imp 5596 270
imp 5597 83
imp 5595 5598
imp 5585 5599
all 5600
all 5601
v n9
= 247 5603
imp 5604 83
all 5605
imp 5606 83
* 4500 101
+ 5608 20
= 5609 5603
imp 5610 83
imp 5607 5611
imp 5612 83
= 10 5603
imp 5614 83
all 5615
imp 5616 83
* 4500 8
+ 5618 0
= 5619 5603
imp 5620 83
imp 5617 5621
imp 5622 83
imp 5623 272
imp 5613 5624
all 5625
all 5626
all 5627
v n10
= 253 5629
imp 5630 83
imp 251 5631
imp 5632 83
= 263 5629
imp 5634 83
imp 261 5635
imp 5636 83
imp 5637 272
imp 5633 5638
all 5639
all 5640
all 5641
all 5642
spec 279 225 566
spec 5643 116 5644
spec 5628 101 5645
spec 5602 8 5646
spec 5575 0 5647
spec 5549 20 5648
mp 5530 5649 566
mp 5512 5650 566
mp 5519 566 566
intro 5652
intro 5653
mp 5521 5651 5654
intro 5655
dne 5656
subst 5518 8 20 5657 566
intro 5658
mp 251 566 566
mp 5504 5660 566
intro 5661
mp 5512 5659 5662
mp 257 566 5663
intro 5664
gen 5665
mp 5506 566 5666
intro 5667
dne 5668
intro 5669
mp 5507 566 566
intro 5671
intro 5672
mp 5509 566 5673
intro 5674
dne 5675
mp 5507 5670 5676
intro 5677
mp 5111 566 566
intro 5679
intro 5680
mp 5509 566 5681
intro 5682
dne 5683
mp 5111 5678 5684
intro 5685
= 8 116
imp 4464 5687
imp 511 5510
imp 5689 83
imp 5688 5690
mp 5689 566 566
intro 5692
intro 5693
mp 5691 566 5694
intro 5695
dne 5696
mp 511 5697 566
mp 5510 5686 5698
intro 5699
mp 416 566 566
intro 5701
intro 5702
mp 418 566 5703
intro 5704
dne 5705
mp 416 5700 5706
intro 5707
mp 413 566 566
intro 5709
intro 5710
mp 418 566 5711
intro 5712
dne 5713
mp 413 5708 5714
intro 5715
mp 419 5716 566
mp 5503 566 5717
intro 5718
gen 5719
mp 421 5499 5720
intro 5721
dne 5722
intro 5723
intro 5724
intro 5725
gen 5726
gen 5727
gen 5728
gen 5729
mp 452 5492 5730
intro 5731
= 394 116
imp 5733 83
imp 310 5734
imp 5735 83
imp 5736 83
all 5737
imp 5738 83
imp 5739 83
all 5740
imp 5741 83
imp 213 5742
spec 406 8 566
spec 5743 0 5744
spec 5439 0 5440
spec 91 0 566
mp 91 5746 5747
subst 171 1 0 566 1716
mp 171 566 5749
intro 5750
mp 5437 5748 5751
mp 213 5745 5752
imp 5241 83
imp 267 83
all 5755
imp 5756 83
imp 511 5757
imp 5758 83
imp 5125 5759
imp 5760 83
imp 5761 83
all 5762
imp 5763 83
spec 5762 8 566
imp 419 5411
imp 267 5307
all 5767
imp 5421 5335
all 5769
all 5770
spec 430 101 566
spec 5771 20 5772
spec 5768 8 5773
spec 5766 0 5774
mp 398 5775 566
mp 426 5765 5776
intro 5777
mp 5764 566 5778
intro 5779
gen 5780
mp 400 566 5781
intro 5782
dne 5783
mp 5754 566 5784
intro 5785
gen 5786
mp 403 5753 5787
intro 5788
dne 5789
mp 443 566 5790
intro 5791
imp 171 1710
+ 5147 0
= 5794 20
imp 5795 83
imp 219 5796
imp 5797 83
imp 5798 83
all 5799
imp 5800 83
imp 213 5801
imp 5802 83
imp 5793 5803
imp 5804 83
spec 441 1 566
mp 5793 566 4575
imp 213 5437
spec 169 1 566
spec 5808 0 5809
mp 213 5810 566
subst 5204 0 1 566 5213
mp 1705 5811 5812
intro 5813
dne 5814
intro 5815
mp 5802 5807 5816
intro 5817
mp 5805 5806 5818
intro 5819
mp 443 566 5820
intro 5821
mp 172 5792 5822
intro 5823
dne 5824
gen 5825
gen 5826
mp 445 5732 5827
intro 5828
spec 5808 20 5809
= 209 148
imp 5831 83
all 5832
imp 5833 83
imp 5834 4137
spec 3076 173 3078
spec 5835 20 5836
imp 91 374
spec 155 1 566
spec 5838 0 5839
mp 91 5840 5747
mp 374 5837 5841
mp 310 566 566
intro 5843
intro 5844
mp 397 566 5845
intro 5846
dne 5847
mp 310 5842 5848
mp 287 5830 5849
refl 20
law 5851
subst 305 20 1 566 5852
mp 5431 5850 5853
intro 5854
dne 5855
intro 5856
mp 409 566 5857
spec 420 0 566
mp 398 5859 566
intro 5860
intro 5861
mp 423 5858 5862
intro 5863
intro 5864
gen 5865
gen 5866
gen 5867
gen 5868
mp 431 5829 5869
intro 5870
spec 214 0 566
mp 213 5872 566
imp 5235 83
all 5874
imp 5875 83
imp 5248 83
all 5877
imp 5878 83
refl 8
law 5880
subst 459 8 173 566 5881
= 10 148
imp 5883 83
all 5884
imp 5885 83
* 148 0
+ 5887 8
= 5888 116
imp 5889 83
all 5890
imp 5891 83
imp 5892 83
imp 5886 5893
imp 5894 83
imp 5895 83
all 5896
spec 392 0 566
spec 391 20 5898
= 10 223
imp 5900 83
all 5901
imp 5902 83
* 246 8
+ 5904 0
= 5905 225
imp 5906 83
imp 5903 5907
imp 5908 83
imp 5909 83
all 5910
imp 5911 83
imp 5912 83
all 5913
imp 5914 83
= 10 226
imp 5916 83
all 5917
imp 5918 83
+ 231 0
= 5920 350
imp 5921 83
imp 5919 5922
imp 5923 83
imp 5924 83
all 5925
imp 5926 83
imp 5927 83
all 5928
imp 5929 83
spec 5928 0 566
= 149 246
imp 5932 83
all 5933
imp 5934 83
imp 5935 5890
imp 5936 83
spec 5910 8 566
mp 5935 566 566
mp 5889 5939 566
intro 5940
mp 5937 5938 5941
intro 5942
mp 5912 5931 5943
intro 5944
mp 5930 566 5945
intro 5946
gen 5947
mp 5891 566 5948
intro 5949
dne 5950
intro 5951
mp 5892 566 566
intro 5953
intro 5954
mp 5894 566 5955
intro 5956
dne 5957
mp 5892 5952 5958
intro 5959
mp 5886 566 566
intro 5961
intro 5962
mp 5894 566 5963
intro 5964
dne 5965
mp 5886 5960 5966
intro 5967
mp 5895 5968 566
mp 5915 566 5969
intro 5970
gen 5971
mp 5897 5899 5972
intro 5973
dne 5974
subst 5879 173 8 5882 5975
mp 5876 566 5976
intro 5977
gen 5978
mp 176 5873 5979
intro 5980
dne 5981
intro 5982
gen 5983
gen 5984
mp 407 5871 5985
intro 5986
= 381 148
imp 5988 83
all 5989
imp 5990 83
imp 5991 83
imp 379 5992
imp 5993 83
imp 5994 83
all 5995
imp 5996 83
imp 391 5997
all 5998
= 5888 1
imp 6000 83
all 6001
imp 6002 83
imp 6003 83
imp 5886 6004
imp 6005 83
imp 6006 83
all 6007
imp 6008 83
ind 391
+ 58 1
= 6011 1
imp 6012 83
all 6013
imp 6014 83
imp 6015 83
imp 374 6016
imp 6017 83
spec 6007 1 566
spec 374 0 566
mp 374 566 6020
* 173 1
+ 6022 1
= 6023 1
spec 6013 1 566
* 9 1
+ 6026 1
= 6027 0
mul0 173
law 6029
add0 6022
law 6031
subst 6028 6022 1 6030 6032
mp 6024 6025 6033
intro 6034
mp 6015 6021 6035
intro 6036
mp 6018 6019 6037
intro 6038
mp 6009 6010 6039
+ 234 8
= 6041 246
imp 6042 83
all 6043
imp 6044 83
imp 6045 83
imp 5903 6046
imp 6047 83
imp 6048 83
all 6049
imp 6050 83
mp 385 566 566
intro 6052
intro 6053
mp 387 566 6054
intro 6055
dne 6056
* 226 0
+ 6058 8
= 6059 223
imp 6060 83
all 6061
imp 6062 83
imp 6063 83
imp 5919 6064
imp 6065 83
imp 6066 83
all 6067
imp 6068 83
= 9 246
imp 6070 83
s 148
+ 6072 0
= 6073 223
imp 6074 83
all 6075
imp 6076 83
+ 234 148
= 6078 246
imp 6079 83
all 6080
imp 6081 83
imp 6082 83
imp 6077 6083
imp 6084 83
spec 6067 9 566
= 149 223
imp 6087 83
all 6088
imp 6089 83
imp 836 83
s 246
+ 6092 0
= 6093 8
imp 6094 83
all 6095
imp 6096 83
imp 6091 6097
imp 1382 6098
spec 190 9 566
spec 6099 246 6100
mp 6090 6101 566
mp 6071 6102 566
mp 6077 566 6103
+ 380 9
= 6105 148
spec 6080 0 566
+ 231 148
= 6108 0
s 381
+ 231 20
s 6111
= 6112 173
refl 6110
law 6114
subst 6113 381 20 566 6115
addS 380 8
law 6117
subst 6109 6110 148 6116 6118
mp 6106 6107 6119
intro 6120
mp 6082 6104 6121
intro 6122
mp 6085 6086 6123
intro 6124
mp 6069 566 6125
intro 6126
= 209 223
imp 6128 83
all 6129
imp 6130 83
+ 234 1
= 6132 246
imp 6133 83
all 6134
imp 6135 83
imp 6136 83
imp 6131 6137
imp 6138 83
spec 6067 1 566
spec 374 101 566
mp 6131 566 6141
* 246 173
+ 6143 1
= 6144 148
spec 6134 173 566
* 223 9
+ 6147 1
= 6148 0
+ 380 246
+ 231 223
= 6151 0
+ 64 0
+ 64 148
= 6153 6154
= 0 223
= 0 148
refl 9
law 6158
subst 6157 9 246 566 6159
refl 246
law 6161
subst 6156 246 9 6160 6162
+ 58 9
refl 6164
law 6165
subst 6155 9 246 6163 6166
subst 6152 6105 148 6119 6167
mulS 246 0
law 6169
add0 6143
law 6171
subst 6149 6143 6150 6170 6172
subst 6149 6150 148 6168 6173
mp 6145 6146 6174
intro 6175
mp 6136 6142 6176
intro 6177
mp 6139 6140 6178
intro 6179
mp 6069 566 6180
intro 6181
mp 6071 6127 6182
intro 6183
dne 6184
mp 6069 566 6185
intro 6186
gen 6187
mp 384 6057 6188
intro 6189
dne 6190
intro 6191
mp 379 566 566
intro 6193
intro 6194
mp 387 566 6195
intro 6196
dne 6197
mp 379 6192 6198
mp 6051 566 6199
intro 6200
gen 6201
mp 390 566 6202
intro 6203
dne 6204
intro 6205
gen 6206
mp 5999 6040 6207
gen 6208
mp 393 5987 6209
intro 6210
gen 5841
mp 375 6211 6212
intro 6213
+ 5590 225
+ 5564 116
+ 6215 6216
= 6217 0
* 351 0
+ 6219 353
+ 1799 350
* 6221 8
+ 225 116
+ 6222 6223
= 6224 0
+ 70 353
+ 137 6223
= 6227 5228
refl 6226
law 6229
subst 6228 353 8 566 6230
+ 64 6223
= 6224 6232
refl 6220
law 6234
subst 6233 351 20 566 6235
subst 6225 6226 360 6231 6236
* 0 225
* 0 350
+ 6239 1869
+ 6238 6240
= 0 6224
+ 6238 6239
+ 6243 1869
* 8 350
* 8 1799
+ 6245 6246
+ 6247 0
+ 6246 0
+ 6245 6249
= 6248 6250
* 20 1799
+ 6252 8
+ 6253 0
+ 6252 11
= 6254 6255
all 6256
spec 26 6238 566
spec 6257 6239 6258
spec 6251 1869 6259
+ 6243 353
+ 6247 6223
= 6262 6248
+ 0 225
= 559 6264
spec 18 116 566
spec 6265 101 6266
refl 6261
law 6268
subst 6263 353 1869 6267 6269
+ 0 6223
= 6224 6271
= 6222 0
+ 225 350
* 6274 0
+ 350 1799
* 6276 8
= 6277 0
+ 357 355
+ 5564 5590
= 6280 0
+ 6238 355
+ 6245 5590
+ 6245 0
= 6283 6284
* 1799 0
* 0 1799
= 6286 6287
spec 66 350 566
spec 6288 0 6289
refl 6282
law 6291
subst 6285 355 6239 6290 6292
+ 0 5590
= 6280 6294
= 355 6239
spec 66 225 566
spec 6296 0 6297
refl 6279
law 6299
subst 6295 357 6238 6298 6300
subst 6281 6282 6243 6293 6301
* 6276 0
+ 355 6286
= 6303 6304
+ 1799 8
* 6306 0
+ 6286 59
= 6307 6308
all 6309
spec 80 225 566
spec 6310 350 6311
spec 6305 0 6312
subst 6278 6279 6243 6302 6313
= 6222 64
+ 0 1799
= 1800 6316
spec 18 350 566
spec 6317 225 6318
refl 6219
law 6320
subst 6315 351 6274 6319 6321
subst 6273 6275 6243 6314 6322
subst 6272 6219 6243 6323 6235
subst 6225 6261 6244 6270 6324
subst 6225 6244 6241 6260 6325
subst 6242 6220 6241 6326 6235
+ 6239 116
+ 6238 101
+ 6328 6329
+ 6246 225
+ 6245 116
+ 6331 6332
= 6333 0
+ 6238 1869
+ 6239 6335
+ 6246 6284
= 6337 6250
* 20 4500
+ 6339 11
+ 6339 0
+ 8 6341
= 6340 6342
all 6343
spec 37 6239 566
spec 6344 6238 6345
spec 6338 1869 6346
+ 116 6329
+ 6239 6348
+ 225 6332
+ 6246 6350
= 6351 6249
= 6350 0
+ 6238 353
+ 6245 6223
= 6355 6284
refl 6354
law 6357
subst 6356 353 1869 6267 6358
+ 225 6284
+ 6245 559
= 6360 6361
+ 350 11
+ 8 1786
= 6363 6364
all 6365
spec 37 116 566
spec 6366 6238 6367
spec 6362 101 6368
subst 6353 6354 6335 6359 6369
refl 6349
law 6371
subst 6352 6348 6335 6370 6372
+ 6331 0
+ 6246 559
= 6374 6375
+ 6339 8
+ 6377 0
= 6378 6340
all 6379
spec 26 6239 566
spec 6380 116 6381
spec 6376 6329 6382
subst 6334 6349 6336 6373 6383
subst 6334 6336 6241 6347 6384
+ 6328 358
+ 6331 6216
= 6387 6374
+ 0 116
= 6216 6389
refl 358
law 6391
subst 6390 357 6238 6298 6392
refl 6386
law 6394
subst 6388 358 6329 6393 6395
+ 0 6216
= 6217 6397
= 6215 6264
refl 356
law 6400
subst 6399 355 6239 6290 6401
refl 359
law 6403
subst 6398 356 6328 6402 6404
subst 6218 6386 6330 6396 6405
subst 6218 6330 6241 6385 6406
subst 6218 6241 6220 6327 6407
subst 6218 6220 360 6237 6408
intro 6409
intro 6410
gen 6411
gen 6412
gen 6413
gen 6414
gen 6415
gen 6416
gen 6417
mp 370 6214 6418
intro 6419
+ 686 8
= 0 6421
= 6421 0
= 6421 16
refl 344
law 6425
subst 6424 343 1 2367 6426
subst 6423 5 0 5467 6427
subst 6422 344 0 6428 6426
subst 269 0 344 6429 566
intro 6430
gen 6431
gen 6432
gen 6433
mp 349 6420 6434
intro 6435
spec 17 54 5197
= 0 3056
s 2
s 1006
= 6440 173
refl 6439
law 6442
subst 6441 2 0 1119 6443
addS 0 1
law 6445
subst 4337 6439 173 6444 6446
refl 4146
law 6448
subst 6438 4146 173 6447 6449
subst 830 4146 209 6437 6450
gen 6451
mp 342 6436 6452
intro 6453
= 353 0
= 1848 28
refl 1827
law 6457
subst 6456 20 0 566 6458
+ 0 101
= 353 6460
refl 333
law 6462
subst 6461 101 8 566 6463
subst 6455 1827 11 6459 6464
intro 6465
intro 6466
gen 6467
gen 6468
gen 6469
gen 6470
mp 340 6454 6471
intro 6472
imp 184 83
spec 221 0 566
spec 220 8 6475
mp 6474 6476 566
mp 166 566 6477
intro 6478
dne 6479
intro 6480
gen 6481
gen 6482
mp 332 6473 6483
intro 6484
= 247 116
imp 6486 83
all 6487
imp 6488 83
imp 6489 295
imp 6490 83
imp 572 83
imp 93 6492
= 224 225
imp 6494 83
all 6495
imp 6496 83
+ 262 101
= 6498 225
imp 6499 83
imp 6497 6500
imp 6501 83
= 554 350
imp 6503 83
all 6504
imp 6505 83
+ 5295 116
= 6507 350
imp 6508 83
imp 6506 6509
imp 6510 83
imp 577 83
imp 40 6512
imp 6513 83
imp 5545 6514
imp 6511 6515
= 1792 1799
imp 6517 83
all 6518
imp 6519 83
* 350 101
+ 6521 225
= 6522 1799
imp 6523 83
imp 6520 6524
imp 6525 83
= 225 0
imp 6527 83
imp 268 6528
imp 6529 83
imp 5569 6530
imp 6526 6531
all 6532
* 1799 116
+ 6534 20
= 6535 4500
imp 6536 83
imp 5579 6537
imp 6538 83
imp 5595 5547
imp 6539 6540
all 6541
all 6542
spec 5628 8 5645
spec 6543 101 6544
spec 6533 0 6545
spec 6516 20 6546
mp 6502 6547 566
mp 5512 6548 566
mp 572 566 566
intro 6550
intro 6551
mp 6493 6549 6552
intro 6553
dne 6554
intro 6555
mp 5512 6556 5662
mp 572 566 6557
intro 6558
gen 6559
mp 5506 566 6560
intro 6561
dne 6562
intro 6563
mp 5507 6564 5676
intro 6565
mp 5111 6566 5684
intro 6567
= 1 101
imp 6569 83
= 5 116
imp 6571 83
all 6572
imp 6573 83
spec 5439 101 5440
spec 91 101 566
mp 6574 6575 6576
subst 171 1 101 566 1716
mp 4464 566 6578
intro 6579
mp 6570 6577 6580
mp 511 5697 6581
mp 5510 6568 6582
intro 6583
mp 6489 566 566
mp 294 6585 566
intro 6586
mp 6491 6584 6587
mp 40 566 6588
intro 6589
gen 6590
mp 296 566 6591
intro 6592
dne 6593
intro 6594
mp 297 566 566
intro 6596
intro 6597
mp 299 566 6598
intro 6599
dne 6600
mp 297 6595 6601
intro 6602
mp 291 566 566
intro 6604
intro 6605
mp 299 566 6606
intro 6607
dne 6608
mp 291 6603 6609
intro 6610
mp 301 566 566
intro 6612
intro 6613
mp 303 566 6614
intro 6615
dne 6616
mp 287 6617 5446
mp 300 6611 6618
mp 93 566 6619
intro 6620
subst 5204 0 101 5466 5213
mp 283 566 566
intro 6623
intro 6624
mp 303 566 6625
intro 6626
dne 6627
mp 281 6628 566
subst 269 101 0 6622 6629
mp 93 566 6630
intro 6631
mp 5398 6621 6632
intro 6633
dne 6634
intro 6635
intro 6636
gen 6637
gen 6638
gen 6639
gen 6640
mp 328 6485 6641
intro 6642
= 225 173
imp 6644 83
all 6645
spec 214 116 566
= 209 246
imp 6648 83
all 6649
imp 6650 83
= 224 8
imp 6652 83
all 6653
imp 6654 83
imp 6655 213
imp 6131 6656
spec 3076 148 3078
spec 6657 116 6658
spec 5838 20 5839
mp 5436 6660 5215
mp 6651 6659 6661
intro 5660
intro 6663
mp 256 566 6664
intro 6665
dne 6666
mp 251 6662 6667
mp 4658 6647 6668
= 116 20
imp 268 83
imp 6670 6671
imp 6672 83
= 224 9
imp 6674 83
all 6675
imp 6676 83
* 173 116
+ 6678 101
= 6679 350
imp 6680 83
imp 6677 6681
imp 6682 83
* 173 20
+ 6684 8
= 6685 350
imp 6686 83
imp 153 6687
imp 6688 83
= 102 225
imp 6690 83
all 6691
imp 6692 83
imp 4689 6527
imp 1790 6694
spec 194 116 566
spec 6695 20 6696
= 247 148
imp 6698 83
all 6699
imp 6700 83
* 9 101
+ 6702 20
= 6703 1799
+ 58 116
= 6705 1799
imp 6706 5191
imp 6704 6707
imp 6701 6708
= 224 246
imp 6710 83
all 6711
imp 6712 83
* 148 8
+ 6714 101
= 6715 4500
+ 5887 225
= 6717 4500
imp 6718 184
imp 6716 6719
imp 6713 6720
all 6721
= 554 223
imp 6723 83
all 6724
imp 6725 83
+ 5904 116
= 6727 5603
+ 380 20
= 6729 5603
imp 6730 184
imp 6728 6731
imp 6726 6732
all 6733
all 6734
= 232 5629
= 235 5629
imp 6737 184
imp 6736 6738
imp 230 6739
all 6740
all 6741
all 6742
v n11
= 232 6744
= 235 6744
imp 6746 184
imp 6745 6747
imp 230 6748
all 6749
all 6750
all 6751
all 6752
spec 244 350 566
spec 6753 0 6754
spec 6743 8 6755
spec 6735 101 6756
spec 6722 20 6757
spec 6709 116 6758
mp 153 6759 566
mp 6686 6760 566
mp 6680 6761 566
mp 2953 6697 6762
= 554 148
imp 6764 83
all 6765
imp 6766 83
* 9 225
+ 6768 116
= 6769 1799
+ 58 20
= 6771 1799
imp 6772 4689
imp 6770 6773
imp 6767 6774
= 1792 246
imp 6776 83
all 6777
imp 6778 83
+ 6714 225
= 6780 4500
+ 5887 101
= 6782 4500
imp 6783 184
imp 6781 6784
imp 6779 6785
all 6786
= 1806 223
imp 6788 83
all 6789
imp 6790 83
+ 5904 350
= 6792 5603
imp 6793 6731
imp 6791 6794
all 6795
all 6796
spec 6743 101 6755
spec 6797 8 6798
spec 6787 116 6799
spec 6775 20 6800
mp 6677 6801 566
mp 6680 6802 566
mp 6686 6803 566
mp 6693 6763 6804
mp 6670 566 6805
+ 6678 8
= 6679 6807
= 6389 45
imp 6809 6670
= 6264 16
imp 6811 2184
all 6812
spec 49 101 566
spec 6813 8 6814
spec 6810 6678 6815
= 6769 0
= 1799 0
= 6703 6771
refl 116
law 6820
subst 5308 116 20 6805 6821
refl 6685
law 6823
subst 6819 20 116 6822 6824
= 0 6703
subst 6826 6685 350 566 6824
subst 6818 6685 6807 6825 6827
subst 6817 350 6807 6828 566
mp 6808 6816 6829
mp 268 6806 6830
intro 6831
intro 6832
mp 6686 566 566
intro 6834
intro 6835
mp 6688 566 6836
intro 6837
dne 6838
mp 6686 6833 6839
intro 6840
mp 153 566 566
intro 6842
intro 6843
mp 6688 566 6844
intro 6845
dne 6846
mp 153 6841 6847
intro 6848
+ 5365 20
= 6850 1799
imp 6851 83
imp 1382 6852
imp 6853 83
subst 6854 225 173 566 566
mp 6689 6849 6855
intro 6856
mp 6680 566 566
intro 6858
intro 6859
mp 6682 566 6860
intro 6861
dne 6862
mp 6680 6857 6863
intro 6864
mp 6677 566 566
intro 6866
intro 6867
mp 6682 566 6868
intro 6869
dne 6870
mp 6677 6865 6871
intro 6872
= 554 8
imp 6874 83
all 6875
imp 6876 83
+ 6238 116
= 6878 1799
imp 6879 83
imp 6877 6880
imp 6881 83
subst 6882 225 173 566 566
mp 6683 6873 6883
mp 6673 566 6884
intro 6885
gen 6886
mp 6646 6669 6887
intro 6888
dne 6889
intro 6890
intro 6891
gen 6892
gen 6893
gen 6894
gen 6895
gen 6896
gen 6897
mp 280 6643 6898
intro 6899
* 226 20
+ 6901 116
s 6902
+ 6903 0
= 6904 6902
imp 6905 83
all 6906
imp 6907 83
spec 161 232 566
* 226 8
+ 6910 101
+ 6911 0
= 6912 6902
imp 6913 83
all 6914
imp 6915 83
= 6904 6911
imp 6917 83
all 6918
imp 6919 83
* 1791 101
+ 6921 225
s 6922
+ 6923 0
* 1791 20
+ 6925 116
= 6924 6926
imp 6927 83
all 6928
imp 6929 83
+ 6926 0
= 6931 8
imp 6932 83
all 6933
imp 6934 83
= 6924 8
imp 6936 83
all 6937
imp 6938 83
imp 6935 6939
imp 6930 6940
* 1805 116
+ 6942 350
s 6943
+ 6944 0
= 6945 20
imp 6946 83
all 6947
imp 6948 83
= 6945 8
imp 6950 83
all 6951
imp 6952 83
imp 97 6953
imp 6949 6954
all 6955
s 232
spec 114 6957 566
spec 6956 235 6958
spec 6941 232 6959
+ 6901 226
+ 6961 0
= 6962 6911
imp 6963 83
all 6964
imp 6965 83
= 6904 6961
imp 6967 83
all 6968
imp 6969 83
+ 6921 1791
= 6924 6971
imp 6972 83
all 6973
imp 6974 83
+ 6971 0
= 6976 8
imp 6977 83
all 6978
imp 6979 83
imp 6980 6939
imp 6975 6981
spec 6956 6151 6958
spec 6982 235 6983
+ 6901 223
+ 6985 0
= 6986 6961
imp 6987 83
all 6988
imp 6989 83
= 6904 6985
imp 6991 83
all 6992
imp 6993 83
+ 6921 226
= 6924 6995
imp 6996 83
all 6997
imp 6998 83
+ 6995 0
= 7000 8
imp 7001 83
all 7002
imp 7003 83
imp 7004 6939
imp 6999 7005
+ 231 246
spec 6956 7007 6958
spec 7006 6151 7008
= 6957 7007
= 6903 0
imp 7011 6939
spec 99 6957 566
spec 7012 7007 7013
= 0 6985
addS 231 101
law 7016
refl 7007
law 7018
subst 7015 7007 6957 7017 7019
mp 7010 7014 7020
mp 6994 7009 7021
+ 6901 0
= 7023 6901
imp 7024 83
all 7025
imp 7026 83
+ 6921 0
= 7028 6921
imp 7029 83
all 7030
imp 7031 83
+ 6921 8
= 7000 7033
imp 7034 83
all 7035
imp 7036 83
imp 6877 7037
imp 7032 7038
+ 6942 0
= 7040 6942
imp 7041 83
all 7042
imp 7043 83
+ 6942 20
+ 7045 0
+ 6942 8
= 7046 7047
imp 7048 83
all 7049
imp 7050 83
imp 97 7051
imp 7044 7052
all 7053
s 4500
* 7055 225
+ 7056 0
= 7057 101
imp 7058 83
all 7059
imp 7060 83
+ 7056 20
+ 7062 0
= 7063 124
imp 7064 83
all 7065
imp 7066 83
imp 97 7067
imp 7061 7068
all 7069
all 7070
spec 133 231 566
spec 7071 231 7072
spec 7054 246 7073
spec 7039 223 7074
spec 86 231 566
mp 7027 7075 7076
mp 230 7077 566
mp 6990 7022 7078
mp 6970 6984 7079
+ 6910 0
= 7081 6911
imp 7082 83
all 7083
imp 7084 83
= 6962 6910
imp 7086 83
all 7087
imp 7088 83
= 6976 6925
imp 7090 83
all 7091
imp 7092 83
+ 6925 0
= 7094 8
imp 7095 83
all 7096
imp 7097 83
imp 7098 6980
imp 7093 7099
+ 6942 1805
+ 7101 0
= 7102 20
imp 7103 83
all 7104
imp 7105 83
= 7102 8
imp 7107 83
all 7108
imp 7109 83
imp 97 7110
imp 7106 7111
all 7112
spec 114 6151 566
spec 7113 234 7114
spec 7100 235 7115
* 226 148
+ 7117 0
= 7118 6910
imp 7119 83
all 7120
imp 7121 83
= 6962 7117
imp 7123 83
all 7124
imp 7125 83
* 1791 246
= 6976 7127
imp 7128 83
all 7129
imp 7130 83
+ 7127 0
= 7132 8
imp 7133 83
all 7134
imp 7135 83
imp 7136 6980
imp 7131 7137
spec 7113 6147 7114
spec 7138 234 7139
= 6151 6147
= 6961 0
imp 7142 6980
spec 99 6151 566
spec 7143 6147 7144
= 0 7117
mulS 223 8
law 7147
refl 6147
law 7149
subst 7146 6147 6151 7148 7150
mp 7141 7145 7151
mp 7126 7140 7152
= 554 226
imp 7154 83
all 7155
imp 7156 83
= 1792 1791
imp 7158 83
all 7159
imp 7160 83
* 1791 8
= 7132 7162
imp 7163 83
all 7164
imp 7165 83
imp 1382 7166
imp 7161 7167
= 1806 1805
imp 7169 83
all 7170
imp 7171 83
* 1805 20
+ 7173 0
* 1805 8
= 7174 7175
imp 7176 83
all 7177
imp 7178 83
imp 97 7179
imp 7172 7180
all 7181
+ 7055 0
= 7183 101
imp 7184 83
all 7185
imp 7186 83
* 7055 20
+ 7188 0
= 7189 137
imp 7190 83
all 7191
imp 7192 83
imp 97 7193
imp 7187 7194
all 7195
all 7196
spec 146 223 566
spec 7197 223 7198
spec 7182 9 7199
spec 7168 0 7200
spec 86 223 566
mp 7157 7201 7202
mp 166 7203 566
mp 7122 7153 7204
mp 7089 7116 7205
= 235 235
spec 7083 20 566
refl 235
law 7209
mp 7207 7208 7210
intro 7211
mp 7085 7206 7212
mp 6966 7080 7213
mp 6920 6960 7214
= 235 232
= 6911 0
imp 7217 6935
spec 99 235 566
spec 7218 232 7219
= 0 6902
refl 232
law 7222
subst 7221 232 225 566 7223
subst 7217 225 232 7224 566
mp 7216 7220 7225
mp 6916 7215 7226
mp 6908 6909 7227
intro 7228
mp 166 7229 6477
intro 7230
dne 7231
intro 7232
intro 7233
intro 7234
gen 7235
gen 7236
gen 7237
gen 7238
gen 7239
gen 7240
mp 245 6900 7241
intro 7242
imp 5204 83
spec 190 0 566
spec 189 8 7245
imp 1823 475
spec 186 8 566
spec 7247 0 7248
mp 180 7249 566
mp 184 7246 7250
spec 4106 0 4107
subst 5204 0 8 566 5213
mp 93 7252 7253
mp 97 566 7254
intro 7255
mp 7244 7251 7256
intro 7257
gen 7258
gen 7259
mp 222 7243 7260
intro 7261
spec 178 0 566
mp 172 7263 5814
intro 7264
gen 7265
mp 215 7262 7266
intro 7267
mp 199 5182 566
intro 7269
intro 7270
gen 7271
gen 7272
gen 7273
mp 208 7268 7274
intro 7275
= 149 20
imp 7277 83
all 7278
imp 7279 83
spec 161 8 566
imp 97 1382
imp 1817 7282
= 224 20
imp 7284 83
all 7285
imp 7286 83
imp 97 6655
imp 7287 7288
all 7289
spec 114 9 566
spec 7290 0 7291
spec 7283 8 7292
imp 270 1382
imp 110 7294
spec 190 8 566
spec 7295 0 7296
mp 97 7297 566
mp 167 7298 566
mp 166 7293 7299
mp 184 7300 566
mp 7280 7281 7301
intro 7302
dne 7303
intro 7304
intro 7305
gen 7306
gen 7307
mp 195 7276 7308
intro 7309
mp 172 7263 566
spec 4069 0 566
+ 223 8
= 7313 0
= 0 122
refl 124
law 7316
subst 7315 124 20 566 7317
subst 305 20 124 7318 5852
= 7313 117
+ 54 6460
+ 101 173
+ 116 9
= 0 7323
= 7323 0
+ 101 209
+ 116 512
= 7327 0
+ 54 102
+ 54 4078
= 7330 209
= 117 6389
spec 18 101 566
spec 7332 0 7333
refl 7329
law 7335
subst 7331 102 6460 7334 7336
+ 116 209
+ 54 117
= 7338 7339
+ 225 11
+ 8 559
= 7341 7342
all 7343
spec 37 101 566
spec 7344 54 7345
spec 7340 0 7346
subst 7328 7329 7321 7337 7347
= 7323 117
refl 7322
law 7350
subst 7349 173 209 6451 7351
subst 7325 7326 7321 7348 7352
subst 7324 7322 7321 7353 7351
+ 612 0
+ 631 8
= 7356 0
+ 631 0
= 7358 7339
+ 54 11
= 2930 7360
all 7361
spec 26 54 566
spec 7362 101 7363
spec 7359 0 7364
subst 7357 7329 7321 7337 7365
= 7313 16
= 223 0
spec 7332 54 7333
= 0 4802
= 4802 0
+ 101 1
s 7372
+ 116 1
s 7374
= 7375 173
add0 101
law 7377
refl 7373
law 7379
subst 7376 7372 101 7378 7380
addS 101 1
law 7382
subst 7371 7373 246 7381 7383
refl 3043
law 7385
subst 7370 3043 246 7384 7386
subst 7368 3043 612 7369 7387
refl 247
law 7389
subst 7367 246 612 7388 7390
subst 7314 7355 7321 7366 7391
subst 7314 7321 7322 7354 7392
subst 7320 173 8 5882 7393
subst 7314 124 20 7319 7394
mp 1814 7312 7395
intro 7396
mp 4071 566 7397
intro 7398
gen 7399
mp 176 7311 7400
intro 7401
dne 7402
mp 1817 566 7403
intro 7404
= 101 102
= 0 7372
refl 2205
law 7408
subst 7407 2205 20 2207 7409
subst 7406 1 0 5812 7410
subst 960 28 8 566 7411
mp 40 566 7412
intro 7413
dne 7414
mp 1817 566 7415
intro 7416
mp 172 7405 7417
intro 7418
dne 7419
mp 1817 566 7420
intro 7421
gen 7422
mp 96 566 7423
intro 7424
dne 7425
intro 7426
intro 7427
gen 7428
gen 7429
mp 191 7310 7430
intro 7431
= 11 148
imp 7433 83
all 7434
imp 7435 83
imp 329 7436
all 7437
imp 186 7438
all 7439
imp 91 83
imp 7441 552
all 7442
ind 186
mp 91 566 5747
intro 7445
dne 7446
intro 7447
gen 7448
mp 7443 7444 7449
= 28 246
imp 7451 83
all 7452
imp 7453 83
= 11 223
imp 7455 83
all 7456
imp 7457 83
spec 155 0 566
spec 154 20 7459
spec 5192 0 566
imp 5186 6677
spec 155 20 566
spec 7462 0 7463
mp 110 7464 566
subst 6655 173 8 5882 7465
mp 1817 566 7466
intro 7467
mp 1823 7461 7468
mp 475 7460 7469
subst 7458 173 8 5882 7470
mp 7454 566 7471
intro 7472
gen 7473
mp 176 7311 7474
intro 7475
dne 7476
mp 7436 566 7477
intro 7478
= 11 246
imp 7480 83
all 7481
imp 7482 83
spec 91 9 566
subst 7483 1 0 5812 7484
mp 7436 566 7485
intro 7486
mp 172 7479 7487
intro 7488
dne 7489
intro 7490
gen 7491
intro 7492
gen 7493
mp 7440 7450 7494
mp 187 7432 7495
intro 7496
= 173 1
imp 7498 83
= 9 173
imp 7500 83
all 7501
imp 7502 83
imp 7499 7503
imp 178 7504
all 7505
imp 1710 83
= 1 173
imp 7508 83
all 7509
imp 7510 83
imp 7507 7511
ind 178
mp 1710 566 1716
intro 7514
dne 7515
intro 7516
mp 7512 7513 7517
= 173 173
spec 7501 0 566
refl 173
law 7521
mp 7519 7520 7522
intro 7523
intro 7524
intro 7525
gen 7526
mp 7506 7518 7527
mp 179 7497 7528
intro 7529
mp 166 7293 566
spec 99 0 566
spec 98 8 7532
subst 459 8 0 566 5881
mp 5204 7533 7534
mp 184 7531 7535
mp 7280 7281 7536
intro 7537
intro 7538
gen 7539
gen 7540
mp 170 7530 7541
intro 7542
nz 0
law 7544
+ 8 173
= 7546 1006
= 1437 2
= 9 1
imp 7548 7549
+ 0 148
= 7551 16
= 148 8
imp 7552 7553
all 7554
spec 49 173 566
spec 7555 1 7556
spec 7550 8 7557
+ 20 9
= 7559 0
= 3357 0
= 0 2205
refl 1006
law 7563
subst 7562 1006 8 1008 7564
subst 7561 8 1006 7565 566
= 0 3357
+ 594 8
= 7568 0
+ 54 21
= 7570 209
spec 5374 0 5375
refl 7360
law 7573
subst 7571 11 16 7572 7574
+ 54 28
= 2939 7576
spec 7362 8 7363
spec 7577 0 7578
subst 7569 7360 4760 7575 7579
= 3357 16
spec 5374 54 5375
s 2205
= 7583 173
refl 6440
law 7585
subst 7584 1006 8 1008 7586
addS 8 1
law 7588
subst 3089 6440 9 7587 7589
subst 3263 3056 9 7590 3265
subst 836 3056 512 7582 7591
refl 10
law 7593
subst 7581 9 512 7592 7594
subst 7561 2930 4760 7580 7595
subst 7567 10 4760 7596 7594
= 1884 7576
+ 101 11
+ 8 102
= 7599 7600
all 7601
spec 37 8 566
spec 7602 54 7603
spec 7598 0 7604
subst 3896 7360 4760 7575 7605
= 7559 28
refl 7546
law 7608
subst 7607 173 209 6451 7609
subst 7560 3307 4760 7606 7610
subst 7560 4760 10 7597 7611
subst 7560 10 1006 7566 7612
mp 7547 7558 7613
mp 7498 7545 7614
mp 83 566 7615
intro 7616
gen 7617
mp 159 566 7618
intro 7619
dne 7620
intro 7621
gen 7622
mp 162 7543 7623
intro 7624
spec 6699 0 566
+ 246 8
= 7627 173
= 0 124
refl 28
law 7630
subst 7629 28 8 566 7631
subst 459 8 28 7632 5881
= 7627 0
+ 54 45
s 28
s 124
= 0 7637
= 7637 0
+ 45 54
+ 8 101
+ 7641 54
= 7642 0
+ 0 594
= 3307 7360
spec 37 0 566
spec 36 54 7646
spec 7645 20 7647
+ 0 3025
+ 8 3043
= 7650 11
= 102 6460
spec 18 20 566
spec 7652 54 7653
refl 7649
law 7655
subst 7651 3025 594 7654 7656
+ 7641 0
= 7658 7600
spec 26 0 566
spec 25 20 7660
spec 7659 54 7661
subst 7643 7649 7644 7657 7662
subst 7643 7644 7635 7648 7663
s 45
= 0 7642
+ 45 1
s 7667
+ 7641 1
s 7669
= 7670 173
add0 45
law 7672
refl 7668
law 7674
subst 7671 7667 45 7673 7675
addS 45 1
law 7677
subst 7643 7668 7665 7676 7678
refl 7640
law 7680
subst 7666 7640 7665 7679 7681
= 7637 173
spec 7652 0 7653
refl 7636
law 7685
subst 7683 28 45 7684 7686
subst 7639 7665 7640 7682 7687
subst 7639 7640 7635 7664 7688
subst 7638 7636 7635 7689 7686
+ 612 8
= 7691 0
+ 54 124
= 7693 209
refl 7576
law 7695
subst 7694 28 45 7684 7696
= 7355 7329
spec 7362 20 7363
spec 7698 0 7699
subst 7692 7576 7635 7697 7700
= 7627 16
= 0 3043
= 7373 173
refl 7583
law 7705
subst 7704 2205 20 2207 7706
addS 20 1
law 7708
subst 3093 7583 148 7707 7709
refl 3025
law 7711
subst 7703 3025 148 7710 7712
subst 1527 3025 594 7654 7713
refl 149
law 7715
subst 7702 148 594 7714 7716
subst 7634 2939 7635 7701 7717
subst 7634 7635 7636 7690 7718
subst 7628 28 8 7633 7719
mp 150 7626 7720
intro 7721
mp 6701 566 7722
intro 7723
gen 7724
mp 96 566 7725
intro 7726
dne 7727
intro 7728
gen 7729
gen 7730
mp 156 7625 7731
intro 7732
* 225 101
+ 7734 0
= 7735 135
imp 7736 83
all 7737
imp 7738 83
* 350 116
+ 7740 0
= 7741 7734
imp 7742 83
all 7743
imp 7744 83
* 8 101
+ 7746 5112
+ 7734 7747
= 7748 135
spec 7743 7747 566
* 20 116
+ 7751 64
+ 7740 7752
= 7753 5365
+ 225 8
= 0 2966
refl 7755
law 7757
subst 7756 7755 116 566 7758
subst 5308 116 7755 7759 6821
* 2966 8
+ 7751 7761
+ 7740 7762
* 2966 0
= 7763 7764
= 0 4078
refl 102
law 7767
subst 7766 102 20 566 7768
subst 305 20 102 7769 5852
= 7763 0
* 101 225
+ 7746 7772
+ 6238 7773
+ 64 7774
* 7755 102
* 2966 4078
= 0 7777
= 7777 0
+ 8 225
* 7780 6460
+ 20 350
+ 8 116
* 7782 7783
= 7784 0
+ 64 7746
+ 6238 7772
+ 7786 7787
* 8 20
+ 7789 7751
* 116 350
+ 6245 7791
+ 7790 7792
= 7793 0
+ 7746 7787
+ 64 7795
+ 7751 7792
+ 7789 7797
+ 7789 0
= 7798 7799
+ 7751 6284
+ 7751 0
+ 6245 7802
= 7801 7803
+ 7772 11
+ 7772 0
+ 8 7806
= 7805 7807
all 7808
spec 37 7746 566
spec 7809 6238 7810
spec 7804 7772 7811
refl 7796
law 7813
subst 7800 7795 7774 7812 7814
+ 7790 0
+ 7789 7802
= 7816 7817
* 20 101
+ 7819 8
+ 7820 0
+ 7819 11
= 7821 7822
all 7823
spec 26 64 566
spec 7824 7746 7825
spec 7818 7787 7826
subst 7794 7796 7775 7815 7827
* 8 6460
* 225 6460
+ 7829 7830
* 20 7783
* 350 7783
+ 7832 7833
= 7834 0
+ 7786 7830
+ 7790 7833
= 7837 7816
= 7833 0
+ 357 7734
+ 5564 7740
= 7841 0
+ 6238 7734
+ 6245 7740
= 7844 6284
spec 6296 101 6297
refl 7843
law 7847
subst 7845 7734 7772 7846 7848
+ 0 7740
= 7841 7850
refl 7840
law 7852
subst 7851 357 6238 6298 7853
subst 7842 7843 7787 7849 7854
* 350 11
+ 5564 355
= 7856 7857
* 1799 11
+ 5590 6286
= 7859 7860
all 7861
spec 74 225 566
spec 7862 0 7863
spec 7858 101 7864
subst 7839 7840 7787 7855 7865
refl 7836
law 7867
subst 7838 7830 7787 7866 7868
+ 0 7833
= 7834 7870
= 7832 0
+ 59 7746
+ 69 7751
+ 0 7751
= 7874 7875
= 70 5360
spec 66 8 566
spec 7877 0 7878
refl 7873
law 7880
subst 7876 59 64 7879 7881
* 101 11
+ 137 292
= 7883 7884
all 7885
spec 74 8 566
spec 7886 0 7887
spec 72 101 7888
subst 7872 7873 7786 7882 7889
refl 7831
law 7891
subst 7871 7829 7786 7890 7892
subst 7835 7836 7788 7869 7893
* 7782 0
+ 70 355
= 7895 7896
* 124 0
+ 292 59
= 7898 7899
all 7900
spec 80 8 566
spec 7901 225 7902
spec 7897 6460 7903
subst 7785 7831 7788 7894 7904
subst 7785 7788 7775 7828 7905
* 7780 102
* 7782 4078
= 7908 7895
refl 7907
law 7910
subst 7909 102 6460 7334 7911
* 0 4078
= 7777 7913
spec 4593 8 4594
refl 7776
law 7916
subst 7914 7755 7780 7915 7917
subst 7779 7907 7781 7912 7918
subst 7779 7781 7775 7906 7919
subst 7778 7776 7775 7920 7917
+ 6238 7746
+ 64 7922
+ 7772 7923
+ 6245 7751
+ 7789 7925
+ 7791 7926
= 7927 0
+ 7772 7922
+ 64 7929
+ 7791 7925
+ 7789 7931
= 7932 7799
= 7931 0
+ 7772 7746
+ 6238 7935
+ 7791 7751
+ 6245 7937
= 7938 6284
+ 7791 0
+ 0 7791
= 7940 7941
spec 18 7772 566
spec 7942 7746 7943
refl 7936
law 7945
subst 7939 7935 7773 7944 7946
+ 7791 6284
+ 6245 7940
= 7948 7949
* 225 1799
+ 7951 11
+ 7951 0
+ 8 7953
= 7952 7954
all 7955
spec 37 7772 566
spec 7956 6238 7957
spec 7950 7746 7958
subst 7934 7936 7774 7947 7959
refl 7930
law 7961
subst 7933 7929 7774 7960 7962
+ 7791 7799
+ 7789 7940
= 7964 7965
spec 7956 64 7957
spec 7966 7922 7967
subst 7928 7930 7775 7963 7968
* 7755 0
+ 7746 7970
+ 7772 7971
+ 7791 7762
= 7973 7940
= 7762 0
+ 64 6238
+ 7746 7976
+ 7789 6245
+ 7751 7978
= 7979 0
+ 7746 6238
+ 64 7981
+ 7751 6245
+ 7789 7983
= 7984 7799
= 7802 7875
spec 18 7746 566
spec 7986 6238 7987
refl 7982
law 7989
subst 7985 7981 7922 7988 7990
+ 7751 7799
= 7992 7817
spec 7809 64 7810
spec 7993 6238 7994
subst 7980 7982 7923 7991 7995
= 7762 7802
= 7761 0
* 7780 0
* 7782 8
= 8000 0
+ 59 357
+ 69 5564
= 8003 0
+ 64 357
+ 7789 5564
= 8006 7799
refl 8005
law 8008
subst 8007 357 6238 6298 8009
+ 0 5564
= 8003 8011
refl 8002
law 8013
subst 8012 59 64 7879 8014
subst 8004 8005 7976 8010 8015
spec 7897 0 7903
subst 8001 8002 7976 8016 8017
= 7761 64
refl 7970
law 8020
subst 8019 7755 7780 7915 8021
subst 7998 7999 7976 8018 8022
refl 7971
law 8024
subst 7997 7970 7976 8023 8025
subst 7975 7977 7923 7996 8026
refl 7972
law 8028
subst 7974 7971 7923 8027 8029
+ 0 7762
= 7763 8031
+ 7734 7971
refl 8033
law 8034
subst 8032 7734 7772 7846 8035
subst 7771 7972 7924 8030 8036
subst 7771 7924 7775 7969 8037
subst 7771 7775 7776 7921 8038
subst 7765 102 20 7770 8039
subst 7754 7755 116 7760 8040
mp 7749 7750 8041
intro 8042
mp 7745 566 8043
intro 8044
gen 8045
mp 105 566 8046
intro 8047
dne 8048
mp 7739 566 8049
intro 8050
gen 8051
mp 120 566 8052
intro 8053
dne 8054
intro 8055
intro 8056
gen 8057
gen 8058
gen 8059
gen 8060
mp 147 7733 8061
intro 8062
+ 225 101
+ 8064 0
= 8065 122
imp 8066 83
all 8067
imp 8068 83
+ 350 116
+ 8070 0
= 8071 8064
imp 8072 83
all 8073
imp 8074 83
+ 8064 11
= 8076 122
spec 8073 11 566
+ 8070 21
= 8079 6460
= 8079 2967
= 8079 0
+ 101 225
+ 8 8083
+ 0 8084
+ 7755 102
+ 2966 4078
= 0 8087
= 8087 0
+ 7780 6460
+ 7782 7783
= 8091 0
+ 0 8083
+ 8 8093
spec 7602 0 7603
spec 35 8083 8095
+ 225 6460
+ 8 8097
+ 350 7783
+ 20 8099
= 8100 28
= 8099 0
+ 0 8064
+ 8 8070
= 8104 11
spec 4593 101 4594
refl 8103
law 8107
subst 8105 8064 8083 8106 8108
+ 1799 11
+ 8 1800
= 8110 8111
all 8112
spec 37 225 566
spec 8113 0 8114
spec 6365 101 8115
subst 8102 8103 8093 8109 8116
refl 8098
law 8118
subst 8101 8097 8093 8117 8119
+ 7782 0
+ 20 1786
= 8121 8122
+ 124 0
= 8124 7599
all 8125
spec 26 8 566
spec 8126 225 8127
spec 8123 6460 8128
subst 8092 8098 8094 8120 8129
subst 8092 8094 8085 8096 8130
+ 7780 102
+ 7782 4078
= 8133 8121
refl 8132
law 8135
subst 8134 102 6460 7334 8136
+ 0 4078
= 8087 8138
refl 8086
law 8140
subst 8139 7755 7780 7915 8141
subst 8089 8132 8090 8137 8142
subst 8089 8090 8085 8131 8143
subst 8088 8086 8085 8144 8141
+ 8083 16
+ 116 350
+ 8147 1827
= 8148 0
+ 0 7780
+ 101 8150
+ 8 7782
+ 116 8152
= 8153 0
+ 101 7780
+ 0 8155
+ 116 7782
+ 8 8157
= 8158 11
+ 116 28
+ 20 117
= 8160 8161
spec 7344 8 7345
spec 8162 225 8163
refl 8156
law 8165
subst 8159 8155 8084 8164 8166
+ 116 11
+ 8 117
= 8168 8169
spec 7344 0 7345
spec 8170 7780 8171
subst 8154 8156 8085 8167 8172
+ 225 16
+ 101 8174
+ 350 1827
+ 116 8176
= 8177 117
= 8176 0
+ 0 7755
+ 8 2966
= 8181 11
refl 8180
law 8183
subst 8182 7755 7780 7915 8184
spec 6365 8 8115
subst 8179 8180 8150 8185 8186
refl 8175
law 8188
subst 8178 8174 8150 8187 8189
+ 8147 0
+ 116 1786
= 8191 8192
+ 7755 0
= 8194 7341
all 8195
spec 26 101 566
spec 8196 225 8197
spec 8193 16 8198
subst 8149 8175 8151 8190 8199
subst 8149 8151 8085 8173 8200
+ 8083 11
+ 8147 21
= 8203 8191
refl 8202
law 8205
subst 8204 11 16 7572 8206
+ 0 21
= 8079 8208
refl 8076
law 8210
subst 8209 8064 8083 8106 8211
subst 8082 8202 8146 8207 8212
subst 8082 8146 8085 8201 8213
subst 8082 8085 8086 8145 8214
subst 8081 102 20 7770 8215
subst 8080 7755 116 7760 8216
mp 8077 8078 8217
intro 8218
mp 8075 566 8219
intro 8220
gen 8221
mp 105 566 8222
intro 8223
dne 8224
mp 8069 566 8225
intro 8226
gen 8227
mp 120 566 8228
intro 8229
dne 8230
intro 8231
intro 8232
gen 8233
gen 8234
gen 8235
gen 8236
mp 134 8063 8237
intro 8238
= 8168 20
spec 2951 11 566
+ 225 21
= 8242 0
= 8242 16
= 0 2185
refl 4078
law 8246
subst 8245 4078 101 566 8247
refl 101
law 8249
subst 5274 101 4078 8248 8250
+ 0 7783
+ 4078 0
+ 2185 8
= 0 8254
= 8254 0
+ 7783 0
+ 20 225
+ 8258 8
= 8259 0
+ 8 6389
spec 35 116 8095
+ 20 7755
= 8263 28
spec 6265 0 6266
refl 8169
law 8266
subst 8264 117 6389 8265 8267
+ 8258 0
+ 20 559
= 8269 8270
spec 8126 116 8127
spec 8271 0 8272
subst 8260 8169 8261 8268 8273
subst 8260 8261 8252 8262 8274
= 8254 16
spec 6265 8 6266
refl 8253
law 8278
subst 8276 4078 7783 8277 8279
subst 8256 8257 8252 8275 8280
subst 8255 8253 8252 8281 8279
+ 116 16
+ 225 1827
= 8284 0
+ 8 2185
= 8286 11
refl 8138
law 8288
subst 8287 4078 7783 8277 8289
spec 6366 0 6367
spec 7343 8 8291
subst 8285 8138 8252 8290 8292
= 8242 559
refl 8168
law 8295
subst 8294 11 16 7572 8296
subst 8243 8283 8252 8293 8297
subst 8243 8252 8253 8282 8298
subst 8244 4078 101 8251 8299
subst 8243 102 20 7770 8300
mp 8240 8241 8301
intro 8302
mp 2953 566 8303
intro 8304
gen 8305
mp 105 566 8306
intro 8307
dne 8308
mp 2938 566 8309
intro 8310
gen 8311
mp 105 566 8312
intro 8313
dne 8314
intro 8315
intro 8316
gen 8317
gen 8318
gen 8319
mp 115 8239 8320
intro 8321
= 1006 0
spec 95 1 566
= 2205 0
subst 8325 8 0 566 1008
mp 8323 8324 8326
intro 8327
intro 8328
gen 8329
gen 8330
mp 100 8322 8331
intro 8332
spec 89 0 566
mp 6 8334 5467
intro 8335
gen 8336
mp 92 8333 8337
intro 8338
spec 84 1 566
mp 3 8340 1119
intro 8341
gen 8342
mp 87 8339 8343
intro 8344
* 333 8
= 8346 0
* 0 21
* 8 333
= 8349 0
+ 5360 64
+ 7746 7789
= 8352 0
+ 70 64
+ 137 7789
= 8355 5228
spec 66 0 566
spec 65 8 8357
refl 8354
law 8359
subst 8356 64 59 8358 8360
+ 0 7789
= 8352 8362
spec 65 20 8357
refl 8351
law 8365
subst 8363 5360 70 8364 8366
subst 8353 8354 77 8361 8367
* 8 102
+ 7746 59
= 8369 8370
spec 74 0 566
spec 73 20 8372
spec 8371 8 8373
subst 8350 8351 77 8368 8374
* 333 0
* 0 333
= 8376 8377
spec 66 21 566
spec 8378 0 8379
subst 8347 8348 77 8375 8380
gen 8381
gen 8382
gen 8383
mp 81 8345 8384
intro 8385
* 20 7546
* 20 173
+ 69 8388
= 8387 8389
imp 72 8390
all 8391
* 8 2
+ 59 5147
= 8393 8394
ind 72
* 20 1006
= 8397 0
= 69 0
+ 59 1
+ 69 1
= 8401 394
= 0 5151
refl 5147
law 8404
subst 8403 5147 1 5156 8405
refl 8400
law 8407
subst 8402 1 5147 8406 8408
= 0 8401
add0 59
law 8411
subst 8410 8400 59 8412 8408
subst 8399 8400 8394 8409 8413
= 8397 70
refl 8393
law 8416
subst 8415 2 0 1119 8417
subst 8398 59 8394 8414 8418
mp 8395 8396 8419
* 101 7559
= 8421 0
* 20 12
s 21
* 101 8424
= 8425 0
+ 68 20
* 101 21
+ 8428 101
= 8429 0
+ 71 20
+ 414 137
+ 8432 101
= 8433 0
+ 70 20
+ 69 8435
+ 137 101
+ 414 8437
= 8438 415
* 101 9
= 0 8440
mulS 20 0
law 8442
refl 8388
law 8444
subst 8441 8388 8435 8443 8445
refl 8436
law 8447
subst 8439 8435 8388 8446 8448
+ 8432 0
+ 414 5228
= 8450 8451
+ 5526 0
+ 252 11
= 8453 8454
all 8455
spec 26 69 566
spec 8456 70 8457
spec 8452 20 8458
subst 8434 8436 8389 8449 8459
= 8429 6460
refl 8427
law 8462
subst 8461 68 71 566 8463
subst 8430 8431 8389 8460 8464
mulS 20 11
law 8466
subst 8426 8427 8389 8465 8467
= 8421 292
addS 8 0
law 8470
refl 8387
law 8472
subst 8469 7546 12 8471 8473
subst 8422 8423 8389 8468 8474
intro 8475
gen 8476
mp 8392 8420 8477
gen 8478
gen 8479
mp 75 8386 8480
intro 8481
* 8 173
* 173 8
= 8483 8484
imp 65 8485
all 8486
= 4590 51
ind 65
= 5147 0
= 0 663
refl 51
law 8492
subst 8491 51 1 1020 8493
mul0 0
law 8495
subst 8490 1 51 8494 8496
mp 8488 8489 8497
* 20 9
= 8499 0
+ 59 8
+ 69 20
= 8502 0
+ 64 8
* 9 20
= 0 8505
spec 62 0 566
spec 61 8 8507
refl 8484
law 8509
subst 8506 8484 8504 8508 8510
= 8502 45
refl 8501
law 8513
subst 8512 59 64 566 8514
subst 8503 8504 8484 8511 8515
mulS 8 0
law 8517
subst 8500 8501 8484 8516 8518
intro 8519
gen 8520
mp 8487 8498 8521
gen 8522
mp 67 8482 8523
intro 8524
* 9 173
+ 8483 173
= 8526 8527
imp 61 8528
all 8529
+ 4590 1
= 6022 8531
ind 61
= 6026 0
= 0 5148
add0 4590
law 8536
refl 8531
law 8538
subst 8535 8531 4590 8537 8539
= 0 5147
refl 4590
law 8542
subst 8541 4590 1 8496 8543
subst 1705 4590 8531 8540 8544
subst 8534 1 8531 8545 6030
mp 8532 8533 8546
* 148 9
= 8548 0
+ 6714 148
= 8550 0
+ 60 9
+ 69 8
+ 8553 148
= 8554 0
+ 60 8
s 8556
+ 8553 20
s 8558
= 8559 0
+ 8501 0
s 8561
+ 8502 8
s 8563
= 8564 0
+ 8501 173
+ 8502 9
= 8567 1437
= 0 8499
refl 8483
law 8570
subst 8569 8483 8501 8518 8571
refl 8566
law 8573
subst 8568 8501 8483 8572 8574
= 0 8567
addS 8501 0
law 8577
subst 8576 8566 8562 8578 8574
subst 8565 8566 8527 8575 8579
= 8559 173
+ 8553 0
+ 394 8
= 8582 8583
+ 5458 0
+ 415 8
= 8585 8586
all 8587
spec 32 59 566
spec 8588 0 8589
spec 8584 8 8590
refl 8557
law 8592
subst 8581 8556 8561 8591 8593
subst 8560 8562 8527 8580 8594
addS 60 8
law 8596
subst 8555 8557 8527 8595 8597
= 8550 7551
subst 8599 58 60 566 6166
subst 8551 8552 8527 8598 8600
mulS 9 0
law 8602
subst 8549 6164 8527 8601 8603
intro 8604
gen 8605
mp 8530 8547 8606
gen 8607
mp 63 8525 8608
intro 8609
* 54 173
= 8611 173
imp 56 8612
all 8613
* 54 1
= 8615 1
ind 56
mul0 54
law 8618
mp 8616 8617 8619
* 54 9
= 8621 0
= 661 0
s 921
s 854
= 8625 0
s 55
s 655
= 8628 173
refl 8627
law 8630
subst 8629 55 0 566 8631
= 8625 173
add0 55
law 8634
refl 8624
law 8636
subst 8633 921 55 8635 8637
subst 8626 8627 173 8632 8638
addS 55 1
law 8640
subst 8623 8624 173 8639 8641
mulS 54 0
law 8643
subst 8622 759 173 8642 8644
intro 8645
gen 8646
mp 8614 8620 8647
mp 57 8610 8648
intro 8649
* 1 173
= 8651 1
imp 52 8652
all 8653
* 1 1
= 8655 1
ind 52
mul0 1
law 8658
mp 8656 8657 8659
* 1 9
= 8661 0
= 1033 0
add0 51
law 8664
subst 8663 51 1 566 8665
mulS 1 0
law 8667
subst 8662 1078 1 8666 8668
intro 8669
gen 8670
mp 8654 8660 8671
mp 53 8650 8672
intro 8673
= 102 28
imp 8675 572
= 117 11
imp 8677 2179
all 8678
spec 43 20 566
spec 8679 8 8680
spec 8676 0 8681
= 124 0
= 7641 0
subst 8684 16 11 5198 566
subst 8683 45 11 8685 7684
mp 39 8682 8686
intro 8687
gen 8688
gen 8689
gen 8690
mp 50 8674 8691
intro 8692
+ 20 173
= 8694 7546
imp 8695 40
imp 41 8696
all 8697
= 1006 2
imp 8699 93
ind 41
subst 8325 2 0 1119 566
subst 269 1006 0 8702 7565
intro 8703
mp 8700 8701 8704
= 7636 12
inj 28 11
law 8707
+ 101 9
= 8709 0
subst 8710 7546 12 8471 566
= 0 8709
addS 20 0
law 8713
refl 8694
law 8715
subst 8712 8694 7636 8714 8716
subst 7639 8694 12 8711 8717
mp 8706 8708 8718
mp 39 566 8719
intro 8720
intro 8721
gen 8722
mp 8698 8705 8723
gen 8724
gen 8725
mp 44 8693 8726
intro 8727
+ 101 21
= 8729 0
+ 333 8
= 8731 0
+ 1827 0
+ 1848 0
+ 20 102
= 8734 8735
spec 8126 20 8127
spec 8736 0 8737
= 8731 16
spec 7652 8 7653
refl 22
law 8741
subst 8739 21 1827 8740 8742
subst 8732 8733 34 8738 8743
= 0 8731
+ 101 28
= 1743 8746
= 8253 8168
all 8748
spec 26 20 566
spec 8749 8 8750
spec 8747 0 8751
subst 8745 22 23 8752 8742
subst 8730 22 34 8744 8753
gen 8754
gen 8755
gen 8756
mp 38 8728 8757
intro 8758
+ 20 16
+ 124 20
= 0 8761
spec 8749 0 8750
spec 8125 8 8763
refl 29
law 8765
subst 8762 29 8760 8764 8766
= 8729 102
refl 23
law 8769
subst 8768 11 16 7572 8770
subst 8730 8760 29 8767 8771
subst 8732 23 29 8772 8752
gen 8773
gen 8774
gen 8775
mp 33 8759 8776
intro 8777
+ 21 173
+ 20 7546
= 8779 8780
imp 24 8781
all 8782
+ 11 1
+ 8 2
= 8784 8785
ind 24
+ 21 1
= 8788 0
= 21 28
= 0 1006
refl 2
law 8792
subst 8791 2 0 1119 8793
refl 11
law 8795
subst 8790 0 2 8794 8796
add0 11
law 8798
subst 8789 11 8785 8797 8799
mp 8786 8787 8800
+ 333 9
= 8802 0
s 22
s 8731
= 8805 0
s 23
s 8729
= 8808 0
+ 20 12
+ 101 8424
= 8811 102
= 0 7559
subst 8813 7546 12 8471 7609
refl 8810
law 8815
subst 8812 12 7546 8814 8816
= 0 8811
addS 20 11
law 8819
subst 8818 8810 8807 8820 8816
subst 8809 8810 8780 8817 8821
= 8805 173
refl 8804
law 8824
subst 8823 22 23 566 8825
subst 8806 8807 8780 8822 8826
addS 21 0
law 8828
subst 8803 8804 8780 8827 8829
intro 8830
gen 8831
mp 8783 8801 8832
gen 8833
gen 8834
mp 27 8778 8835
intro 8836
+ 173 8
= 7546 8838
imp 17 8839
all 8840
= 2 5
ind 17
= 0 1000
refl 5
law 8845
subst 8844 5 0 5467 8846
subst 8323 0 5 8847 1119
mp 8842 8843 8848
= 8424 0
s 16
+ 9 20
= 0 8852
spec 14 0 566
spec 13 8 8854
refl 8838
law 8856
subst 8853 8838 8851 8855 8857
= 8424 173
refl 12
law 8860
subst 8859 11 16 566 8861
subst 8850 8851 8838 8858 8862
subst 7560 12 8838 8863 8471
intro 8864
gen 8865
mp 8841 8849 8866
gen 8867
mp 19 8837 8868
intro 8869
s 7546
= 645 8871
imp 13 8872
all 8873
+ 173 1
= 8875 6439
ind 13
+ 9 1
= 8878 0
subst 7500 0 2 8794 7522
add0 173
law 8881
subst 8879 173 6439 8880 8882
mp 8876 8877 8883
s 10
s 3357
= 8886 0
s 12
s 8424
= 8889 173
refl 8888
law 8891
subst 8890 12 7546 8814 8892
= 8886 173
refl 8885
law 8895
subst 8894 10 12 566 8896
subst 8887 8888 8871 8893 8897
addS 9 0
law 8899
subst 660 8885 8871 8898 8900
intro 8901
gen 8902
mp 8874 8884 8903
gen 8904
mp 15 8870 8905
intro 8906
+ 1 173
= 8908 173
imp 6 8909
all 8910
ind 6
mp 860 8912 1125
+ 1 9
= 8914 0
= 1387 173
refl 1438
law 8917
subst 8916 5 0 566 8918
addS 1 0
law 8920
subst 8915 1438 173 8919 8921
intro 8922
gen 8923
mp 8911 8913 8924
mp 7 8907 8925
intro 8926
gen 1119
mp 4 8927 8928"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) * n6) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((Nat.succ 0) + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = 0) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = 0)) → ((((∀ n6 : Nat, (((0 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n0) → False) → (((n2 = n3) → False) → (((((∀ n6 : Nat, (((n1 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n1 + n6) = n4) → False)) → False)) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (n0 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) * n6) + n3) = 0))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = 0)) → (((n0 + (Nat.succ 0)) + n5) = 0)) ∧ ((∃ n6 : Nat, ((0 + n6) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (n0 + (Nat.succ 0)))) → (((n1 = n0) → False) → (((n2 = n3) → False) → (((∃ n6 : Nat, ((n1 + n6) = n4)) → (∃ n6 : Nat, (((Nat.succ n1) + n6) = n2))) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n2)) → (∃ n6 : Nat, ((n1 + n6) = n4))))))))))))))))) :=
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
