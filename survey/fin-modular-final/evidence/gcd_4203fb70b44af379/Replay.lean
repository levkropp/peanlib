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
  peanis_table% "v n8
z
s 1
+ 0 2
= 3 1
v n6
= 5 2
imp 4 6
v n0
+ 2 8
v n9
+ 10 2
= 9 11
bot
imp 12 13
all 14
imp 15 13
v n7
s 17
+ 18 8
= 19 11
imp 20 13
all 21
imp 22 13
* 11 8
+ 24 17
= 25 2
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
+ 17 8
= 37 11
imp 38 13
all 39
imp 40 13
v n5
+ 5 42
= 43 3
imp 41 44
+ 11 8
= 46 17
imp 47 13
all 48
imp 49 13
= 42 1
imp 50 51
imp 52 13
imp 45 53
imp 54 13
v n4
+ 42 17
= 56 57
imp 4 58
s 42
+ 60 8
= 61 11
imp 62 13
all 63
imp 64 13
+ 24 42
+ 5 0
= 66 67
imp 68 13
all 69
imp 70 13
imp 71 13
imp 65 72
imp 73 13
imp 16 74
imp 75 13
imp 59 76
imp 77 13
v n3
= 79 1
imp 4 80
s 56
+ 82 8
= 83 11
imp 84 13
all 85
imp 86 13
+ 24 56
= 88 1
imp 89 13
all 90
imp 91 13
imp 92 13
imp 87 93
imp 94 13
imp 16 95
imp 96 13
imp 81 97
imp 98 13
= 46 2
imp 100 13
all 101
imp 102 13
v n2
+ 3 104
= 105 2
imp 103 106
= 104 1
imp 16 108
imp 109 13
imp 107 110
imp 111 13
= 46 67
imp 113 13
all 114
imp 115 13
v n1
+ 3 117
= 118 57
imp 116 119
+ 67 8
= 121 11
imp 122 13
all 123
imp 124 13
= 117 1
imp 125 126
imp 127 13
imp 120 128
imp 129 13
= 46 1
imp 131 13
all 132
imp 133 13
+ 3 8
= 135 1
imp 134 136
+ 1 8
= 138 11
imp 139 13
all 140
imp 141 13
= 8 1
imp 142 143
imp 144 13
imp 137 145
imp 146 13
s 0
+ 148 8
= 149 11
imp 150 13
all 151
imp 152 13
+ 0 8
= 154 42
imp 155 13
all 156
imp 157 13
= 17 79
imp 158 159
imp 159 158
imp 161 13
imp 160 162
imp 163 13
imp 153 164
imp 147 165
imp 130 166
imp 112 167
imp 99 168
imp 78 169
imp 55 170
imp 36 171
all 172
all 173
all 174
all 175
all 176
all 177
all 178
all 179
all 180"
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
= 221 9
imp 407 95
all 408
imp 409 95
all 410
= 10 258
imp 412 95
all 413
imp 414 95
* 258 0
+ 416 8
= 417 20
imp 418 95
all 419
imp 420 95
imp 421 95
imp 415 422
imp 423 95
imp 424 95
all 425
imp 426 95
all 427
all 428
+ 75 0
= 430 113
imp 431 95
imp 322 432
imp 433 95
imp 434 95
all 435
imp 436 95
imp 437 95
all 438
imp 439 95
imp 225 440
all 441
all 442
= 8 1
imp 293 444
= 10 128
imp 446 95
all 447
imp 448 95
+ 383 0
= 450 128
imp 451 95
imp 449 452
imp 453 95
imp 454 95
all 455
imp 456 95
imp 299 457
imp 458 95
imp 445 459
imp 460 95
imp 434 461
all 462
all 463
all 464
all 465
imp 444 183
= 221 20
imp 468 95
all 469
imp 470 95
imp 471 437
imp 472 95
imp 467 473
imp 474 95
imp 475 95
all 476
imp 477 95
all 478
all 479
imp 334 434
imp 461 481
imp 299 482
all 483
all 484
all 485
all 486
imp 334 431
imp 461 488
all 489
all 490
all 491
all 492
= 0 20
imp 444 494
= 372 113
imp 496 95
all 497
imp 498 95
imp 499 95
imp 231 500
imp 501 95
imp 471 502
imp 503 95
imp 495 504
imp 505 95
= 11 113
imp 507 95
all 508
imp 509 95
imp 506 510
all 511
all 512
all 513
imp 216 510
all 515
all 516
all 517
= 372 1
imp 519 95
all 520
imp 521 95
imp 522 95
imp 231 523
imp 524 95
imp 471 525
imp 526 95
imp 467 527
imp 528 95
imp 529 183
all 530
all 531
v n9
+ 533 57
= 221 534
imp 535 95
all 536
imp 537 95
v n7
s 539
+ 540 0
= 541 534
imp 542 95
all 543
imp 544 95
imp 538 545
+ 238 0
= 547 534
imp 548 95
all 549
imp 550 95
imp 538 551
= 236 534
imp 553 95
all 554
imp 555 95
imp 538 556
+ 539 0
= 558 534
imp 559 95
all 560
imp 561 95
v n8
+ 563 57
= 363 564
imp 562 565
+ 534 0
= 567 539
imp 568 95
all 569
imp 570 95
= 237 1
imp 571 572
= 567 57
imp 574 95
all 575
imp 576 95
+ 564 20
= 578 57
imp 577 579
imp 538 293
+ 362 563
= 567 582
imp 583 95
all 584
imp 585 95
+ 564 8
+ 237 539
= 587 588
imp 586 589
+ 582 0
= 591 534
imp 592 95
all 593
imp 594 95
imp 595 444
= 567 1
imp 597 95
all 598
imp 599 95
+ 564 0
= 601 1
imp 600 602
= 5 534
imp 604 95
all 605
imp 606 95
imp 607 183
s 57
+ 609 0
+ 534 534
= 610 611
imp 612 95
all 613
imp 614 95
= 362 20
imp 615 616
imp 577 617
s 582
+ 619 0
= 620 611
imp 621 95
all 622
imp 623 95
= 128 8
imp 624 625
imp 586 626
= 221 611
imp 628 95
all 629
imp 630 95
= 113 0
imp 631 632
imp 600 633
= 558 57
imp 635 95
all 636
imp 637 95
+ 362 0
= 639 534
imp 640 95
all 641
imp 642 95
+ 237 0
= 644 582
imp 645 95
all 646
imp 647 95
= 129 1
imp 649 95
all 650
imp 651 95
= 114 57
imp 653 95
all 654
imp 655 95
= 28 582
imp 657 95
all 658
imp 659 95
= 11 1
imp 661 95
all 662
imp 663 95
= 610 534
imp 665 95
all 666
imp 667 95
= 362 57
imp 668 669
= 620 534
imp 671 95
all 672
imp 673 95
= 128 588
imp 674 675
= 113 1
imp 538 677
= 539 113
+ 563 0
= 680 237
imp 681 95
all 682
imp 683 95
imp 679 684
imp 684 679
hyp
imp 577 95
imp 586 95
= 680 57
imp 690 95
all 691
imp 692 95
+ 539 362
= 694 534
+ 539 533
s 696
+ 697 0
v n10
+ 699 57
= 698 700
imp 701 95
all 702
imp 703 95
= 563 0
imp 704 705
imp 695 706
imp 664 707
imp 693 708
+ 533 0
= 710 57
imp 711 95
all 712
imp 713 95
+ 563 8
= 715 700
+ 20 699
s 717
+ 718 0
v n11
+ 720 57
= 719 721
imp 722 95
all 723
imp 724 95
= 533 0
imp 725 726
imp 716 727
imp 664 728
imp 714 729
all 730
= 21 721
+ 20 720
s 733
+ 734 0
v n12
+ 736 57
= 735 737
imp 738 95
all 739
imp 740 95
= 699 0
imp 741 742
imp 732 743
imp 664 744
imp 656 745
all 746
all 747
= 21 737
+ 20 128
s 750
+ 751 0
v n13
+ 753 57
= 752 754
imp 755 95
all 756
imp 757 95
imp 758 632
imp 749 759
imp 664 760
imp 656 761
all 762
all 763
all 764
+ 128 57
= 21 766
+ 237 57
= 752 768
imp 769 95
all 770
imp 771 95
imp 772 632
imp 767 773
imp 664 774
imp 656 775
all 776
all 777
all 778
all 779
= 11 128
imp 781 95
all 782
imp 783 95
= 129 8
imp 785 95
all 786
imp 787 95
= 644 8
imp 789 95
all 790
imp 791 95
= 11 237
imp 793 95
all 794
imp 795 95
= 128 0
imp 796 797
imp 792 798
spec 206 113 687
spec 799 0 800
imp 449 95
spec 343 0 687
spec 342 113 803
+ 57 345
+ 805 768
+ 806 128
s 807
+ 808 0
= 809 807
imp 810 95
all 811
imp 812 95
+ 57 21
+ 814 766
+ 815 113
spec 173 816 687
+ 113 768
+ 818 751
+ 819 9
+ 820 0
= 821 807
imp 822 95
all 823
imp 824 95
= 809 820
imp 826 95
all 827
imp 828 95
+ 57 365
+ 362 57
+ 830 831
+ 832 237
s 833
+ 834 0
+ 128 831
+ 113 237
s 837
+ 836 838
+ 839 160
= 835 840
imp 841 95
all 842
imp 843 95
+ 840 0
= 845 8
imp 846 95
all 847
imp 848 95
= 835 8
imp 850 95
all 851
imp 852 95
imp 849 853
imp 844 854
+ 237 128
+ 57 856
+ 539 57
+ 857 858
+ 859 362
s 860
+ 861 0
= 862 20
imp 863 95
all 864
imp 865 95
= 862 8
imp 867 95
all 868
imp 869 95
imp 109 870
imp 866 871
all 872
+ 20 766
+ 8 113
s 875
+ 874 876
+ 877 185
s 816
spec 126 879 687
spec 873 878 880
spec 855 816 881
+ 879 0
= 883 878
spec 827 0 687
+ 808 8
= 886 0
* 57 8
* 57 20
* 57 113
* 57 128
s 609
+ 891 892
+ 890 893
+ 889 894
+ 888 895
+ 61 896
= 0 820
= 820 0
+ 891 609
+ 890 900
+ 889 901
+ 888 902
+ 54 903
* 1 8
* 1 113
* 1 128
+ 907 57
+ 906 908
+ 355 909
+ 905 910
+ 61 911
+ 904 912
+ 903 911
= 914 896
+ 1 57
= 916 57
* 57 237
+ 918 609
+ 891 919
+ 890 920
+ 889 921
* 1 237
+ 923 57
+ 907 924
+ 906 925
+ 355 926
+ 922 927
+ 918 892
+ 891 929
+ 890 930
+ 889 931
= 928 932
+ 54 922
+ 61 927
+ 934 935
+ 61 932
= 936 937
imp 933 938
imp 917 939
* 57 362
+ 941 609
+ 918 942
+ 891 943
+ 890 944
* 1 362
+ 946 57
+ 923 947
+ 907 948
+ 906 949
+ 945 950
= 951 8
+ 54 945
+ 61 950
+ 953 954
+ 61 8
= 955 956
imp 952 957
imp 917 958
all 959
= 916 20
* 57 539
+ 962 609
+ 941 963
+ 918 964
+ 891 965
* 1 539
+ 967 57
+ 946 968
+ 923 969
+ 907 970
+ 966 971
= 972 8
+ 54 966
+ 61 971
+ 974 975
= 976 372
imp 973 977
imp 961 978
all 979
all 980
* 57 563
+ 982 609
+ 962 983
+ 941 984
+ 918 985
+ 986 113
= 987 8
+ 54 986
+ 61 113
+ 989 990
= 991 372
imp 988 992
imp 961 993
all 994
all 995
all 996
+ 54 128
+ 998 990
= 999 372
imp 366 1000
imp 961 1001
all 1002
all 1003
all 1004
all 1005
+ 1 237
= 1007 20
+ 998 370
= 1009 372
imp 366 1010
imp 1008 1011
all 1012
all 1013
all 1014
all 1015
all 1016
spec 381 1 687
spec 1017 57 1018
spec 1006 903 1019
spec 997 911 1020
spec 981 57 1021
spec 960 896 1022
spec 940 0 1023
spec 6 57 687
mp 917 1024 1025
+ 902 910
= 1027 895
+ 57 1
= 1029 57
+ 921 926
= 1031 931
+ 61 921
+ 54 926
+ 1033 1034
+ 61 931
= 1035 1036
imp 1032 1037
imp 1030 1038
+ 944 949
= 1040 8
+ 61 944
+ 54 949
+ 1042 1043
= 1044 956
imp 1041 1045
imp 1030 1046
all 1047
= 1029 20
+ 965 970
= 1050 8
+ 61 965
+ 54 970
+ 1052 1053
= 1054 372
imp 1051 1055
imp 1049 1056
all 1057
all 1058
+ 985 113
= 1060 8
+ 61 985
+ 54 113
+ 1062 1063
= 1064 372
imp 1061 1065
imp 1049 1066
all 1067
all 1068
all 1069
+ 61 128
+ 1071 1063
= 1072 372
imp 366 1073
imp 1049 1074
all 1075
all 1076
all 1077
all 1078
+ 57 237
= 1080 20
+ 1071 370
= 1082 372
imp 366 1083
imp 1081 1084
all 1085
all 1086
all 1087
all 1088
all 1089
spec 381 57 687
spec 1090 1 1091
spec 1079 902 1092
spec 1070 910 1093
spec 1059 57 1094
spec 1048 895 1095
spec 1039 8 1096
spec 3 57 687
mp 1030 1097 1098
+ 901 909
= 1100 894
+ 920 925
= 1102 930
+ 61 920
+ 54 925
+ 1104 1105
+ 61 930
= 1106 1107
imp 1103 1108
imp 1030 1109
+ 943 948
= 1111 8
+ 61 943
+ 54 948
+ 1113 1114
= 1115 956
imp 1112 1116
imp 1030 1117
all 1118
+ 964 969
= 1120 8
+ 61 964
+ 54 969
+ 1122 1123
= 1124 372
imp 1121 1125
imp 1049 1126
all 1127
all 1128
+ 984 113
= 1130 8
+ 61 984
+ 1132 1063
= 1133 372
imp 1131 1134
imp 1049 1135
all 1136
all 1137
all 1138
spec 1079 901 1092
spec 1139 909 1140
spec 1129 57 1141
spec 1119 894 1142
spec 1110 20 1143
mp 1030 1144 1098
+ 900 908
= 1146 893
+ 919 924
= 1148 929
+ 61 919
+ 54 924
+ 1150 1151
+ 61 929
= 1152 1153
imp 1149 1154
imp 1030 1155
+ 942 947
= 1157 8
+ 61 942
+ 54 947
+ 1159 1160
= 1161 956
imp 1158 1162
imp 1030 1163
all 1164
+ 963 968
= 1166 8
+ 61 963
+ 54 968
+ 1168 1169
= 1170 372
imp 1167 1171
imp 1049 1172
all 1173
all 1174
+ 983 113
= 1176 8
+ 61 983
+ 1178 1063
= 1179 372
imp 1177 1180
imp 1049 1181
all 1182
all 1183
all 1184
spec 1079 900 1092
spec 1185 908 1186
spec 1175 57 1187
spec 1165 893 1188
spec 1156 113 1189
mp 1030 1190 1098
+ 609 57
= 1192 892
+ 61 609
+ 54 57
+ 1194 1195
+ 61 892
= 1196 1197
imp 1193 1198
imp 1030 1199
= 1192 8
= 1196 956
imp 1201 1202
imp 1030 1203
all 1204
= 1196 372
imp 1201 1206
imp 1049 1207
all 1208
all 1209
+ 609 113
= 1211 8
+ 1194 1063
= 1213 372
imp 1212 1214
imp 1049 1215
all 1216
all 1217
all 1218
spec 1079 609 1092
spec 1219 57 1220
spec 1210 57 1221
spec 1205 892 1222
spec 1200 128 1223
mp 1030 1224 1098
= 1192 0
+ 609 1
s 1227
= 1228 185
spec 3 609 687
refl 1228
law 1231
subst 1229 1227 609 1230 1232
addS 609 1
law 1234
subst 1226 1228 892 1233 1235
mp 1193 1225 1236
mp 1147 1191 1237
mp 1101 1145 1238
mp 1028 1099 1239
mp 915 1026 1240
= 185 912
= 877 904
+ 905 922
= 819 1244
= 9 0
+ 1244 0
= 820 1247
imp 1246 1248
imp 1245 1249
= 839 8
= 160 0
= 840 11
imp 1252 1253
imp 1251 1254
all 1255
+ 237 858
+ 128 362
s 1258
+ 1257 1259
= 1260 8
+ 1260 20
= 1262 11
imp 281 1263
imp 1261 1264
all 1265
all 1266
spec 351 877 687
spec 1267 185 1268
spec 1256 904 1269
spec 1250 912 1270
= 819 0
+ 891 57
+ 906 1273
+ 889 1274
+ 905 1275
+ 54 1276
+ 890 908
+ 355 1278
+ 888 1279
+ 54 1280
+ 1277 1281
+ 1276 1280
= 1283 903
+ 1 1
= 1285 1
+ 918 57
+ 907 1287
+ 890 1288
+ 355 1289
+ 891 924
+ 906 1291
+ 889 1292
+ 1290 1293
= 1294 922
+ 54 1290
+ 54 1293
+ 1296 1297
= 1298 934
imp 1295 1299
imp 1286 1300
+ 941 57
+ 923 1302
+ 891 1303
+ 906 1304
+ 918 947
+ 907 1306
+ 890 1307
+ 1305 1308
= 1309 8
+ 54 1305
+ 54 1308
+ 1311 1312
+ 54 8
= 1313 1314
imp 1310 1315
imp 1286 1316
all 1317
= 1285 20
+ 962 57
+ 946 1320
+ 918 1321
+ 907 1322
+ 941 968
+ 923 1324
+ 891 1325
+ 1323 1326
= 1327 8
+ 54 1323
+ 54 1326
+ 1329 1330
= 1331 372
imp 1328 1332
imp 1319 1333
all 1334
all 1335
+ 982 57
+ 967 1337
+ 941 1338
+ 923 1339
+ 1340 113
= 1341 8
+ 54 1340
+ 1343 1063
= 1344 372
imp 1342 1345
imp 1319 1346
all 1347
all 1348
all 1349
+ 998 1063
= 1351 372
imp 366 1352
imp 1319 1353
all 1354
all 1355
all 1356
all 1357
spec 1017 1 1018
spec 1358 1276 1359
spec 1350 1280 1360
spec 1336 1 1361
spec 1318 903 1362
spec 1301 0 1363
spec 3 1 687
mp 1286 1364 1365
+ 1275 1279
= 1367 902
+ 1289 1292
= 1369 921
+ 54 1289
+ 61 1292
+ 1371 1372
= 1373 1033
imp 1370 1374
imp 917 1375
+ 1304 1307
= 1377 8
+ 54 1304
+ 61 1307
+ 1379 1380
= 1381 956
imp 1378 1382
imp 917 1383
all 1384
+ 1322 1325
= 1386 8
+ 54 1322
+ 61 1325
+ 1388 1389
= 1390 372
imp 1387 1391
imp 961 1392
all 1393
all 1394
+ 1339 113
= 1396 8
+ 54 1339
+ 1398 990
= 1399 372
imp 1397 1400
imp 961 1401
all 1402
all 1403
all 1404
spec 1006 1275 1019
spec 1405 1279 1406
spec 1395 57 1407
spec 1385 902 1408
spec 1376 8 1409
mp 917 1410 1025
+ 1274 1278
= 1412 901
+ 1288 1291
= 1414 920
+ 61 1288
+ 54 1291
+ 1416 1417
= 1418 1104
imp 1415 1419
imp 1030 1420
+ 1303 1306
= 1422 8
+ 61 1303
+ 54 1306
+ 1424 1425
= 1426 956
imp 1423 1427
imp 1030 1428
all 1429
+ 1321 1324
= 1431 8
+ 61 1321
+ 54 1324
+ 1433 1434
= 1435 372
imp 1432 1436
imp 1049 1437
all 1438
all 1439
+ 1338 113
= 1441 8
+ 61 1338
+ 1443 1063
= 1444 372
imp 1442 1445
imp 1049 1446
all 1447
all 1448
all 1449
spec 1079 1274 1092
spec 1450 1278 1451
spec 1440 57 1452
spec 1430 901 1453
spec 1421 20 1454
mp 1030 1455 1098
+ 1273 908
= 1457 900
+ 1287 924
= 1459 919
+ 54 1287
+ 61 924
+ 1461 1462
= 1463 1150
imp 1460 1464
imp 917 1465
+ 1302 947
= 1467 8
+ 54 1302
+ 61 947
+ 1469 1470
= 1471 956
imp 1468 1472
imp 917 1473
all 1474
+ 1320 968
= 1476 8
+ 54 1320
+ 61 968
+ 1478 1479
= 1480 372
imp 1477 1481
imp 961 1482
all 1483
all 1484
+ 1337 113
= 1486 8
+ 54 1337
+ 1488 990
= 1489 372
imp 1487 1490
imp 961 1491
all 1492
all 1493
all 1494
spec 1006 1273 1019
spec 1495 908 1496
spec 1485 57 1497
spec 1475 900 1498
spec 1466 113 1499
mp 917 1500 1025
+ 57 57
= 1502 609
+ 61 57
+ 1504 1195
= 1505 1194
imp 1503 1506
imp 1030 1507
= 1502 8
= 1505 956
imp 1509 1510
imp 1030 1511
all 1512
= 1505 372
imp 1509 1514
imp 1049 1515
all 1516
all 1517
+ 57 113
= 1519 8
+ 1504 1063
= 1521 372
imp 1520 1522
imp 1049 1523
all 1524
all 1525
all 1526
spec 1079 57 1092
spec 1527 57 1528
spec 1518 57 1529
spec 1513 609 1530
spec 1508 128 1531
mp 1030 1532 1098
= 1502 0
s 1029
= 1535 185
refl 1535
law 1537
subst 1536 1029 57 1098 1538
addS 57 1
law 1540
subst 1534 1535 609 1539 1541
mp 1503 1533 1542
mp 1458 1501 1543
mp 1413 1456 1544
mp 1368 1411 1545
mp 1284 1366 1546
= 876 1281
= 874 1277
+ 905 1290
= 818 1550
= 751 0
+ 1550 0
= 819 1553
imp 1552 1554
imp 1551 1555
= 836 8
= 838 0
= 839 11
imp 1558 1559
imp 1557 1560
all 1561
= 1257 8
+ 1257 20
= 1564 11
imp 281 1565
imp 1563 1566
all 1567
all 1568
spec 351 874 687
spec 1569 876 1570
spec 1562 1277 1571
spec 1556 1281 1572
= 818 0
+ 907 1
+ 906 1575
+ 889 1576
+ 905 1577
+ 54 1578
+ 355 1274
+ 905 1580
+ 54 1581
+ 1579 1582
+ 1578 1581
= 1584 1276
+ 923 1
+ 907 1586
+ 890 1587
+ 355 1588
+ 906 1288
+ 355 1590
+ 1589 1591
= 1592 1290
+ 54 1589
+ 54 1591
+ 1594 1595
= 1596 1296
imp 1593 1597
imp 1286 1598
+ 946 1
+ 923 1600
+ 891 1601
+ 906 1602
+ 907 1303
+ 906 1604
+ 1603 1605
= 1606 8
+ 54 1603
+ 54 1605
+ 1608 1609
= 1610 1314
imp 1607 1611
imp 1286 1612
all 1613
+ 967 1
+ 946 1615
+ 918 1616
+ 907 1617
+ 923 1321
+ 907 1619
+ 1618 1620
= 1621 8
+ 54 1618
+ 54 1620
+ 1623 1624
= 1625 372
imp 1622 1626
imp 1319 1627
all 1628
all 1629
* 1 563
+ 1631 1
+ 967 1632
+ 941 1633
+ 923 1634
+ 1635 113
= 1636 8
+ 54 1635
+ 1638 1063
= 1639 372
imp 1637 1640
imp 1319 1641
all 1642
all 1643
all 1644
spec 1358 1578 1359
spec 1645 1581 1646
spec 1630 1 1647
spec 1614 1276 1648
spec 1599 0 1649
mp 1286 1650 1365
+ 1577 1580
= 1652 1275
+ 1588 1590
= 1654 1289
+ 54 1588
+ 54 1590
+ 1656 1657
= 1658 1371
imp 1655 1659
imp 1286 1660
+ 1602 1604
= 1662 8
+ 54 1602
+ 54 1604
+ 1664 1665
= 1666 1314
imp 1663 1667
imp 1286 1668
all 1669
+ 1617 1619
= 1671 8
+ 54 1617
+ 54 1619
+ 1673 1674
= 1675 372
imp 1672 1676
imp 1319 1677
all 1678
all 1679
+ 1634 113
= 1681 8
+ 54 1634
+ 1683 1063
= 1684 372
imp 1682 1685
imp 1319 1686
all 1687
all 1688
all 1689
spec 1358 1577 1359
spec 1690 1580 1691
spec 1680 1 1692
spec 1670 1275 1693
spec 1661 8 1694
mp 1286 1695 1365
+ 1576 1274
= 1697 1274
+ 1587 1288
= 1699 1288
+ 61 1587
+ 54 1288
+ 1701 1702
= 1703 1416
imp 1700 1704
imp 1030 1705
+ 1601 1303
= 1707 8
+ 61 1601
+ 54 1303
+ 1709 1710
= 1711 956
imp 1708 1712
imp 1030 1713
all 1714
+ 1616 1321
= 1716 8
+ 61 1616
+ 54 1321
+ 1718 1719
= 1720 372
imp 1717 1721
imp 1049 1722
all 1723
all 1724
+ 1633 113
= 1726 8
+ 61 1633
+ 1728 1063
= 1729 372
imp 1727 1730
imp 1049 1731
all 1732
all 1733
all 1734
spec 1079 1576 1092
spec 1735 1274 1736
spec 1725 57 1737
spec 1715 1274 1738
spec 1706 20 1739
mp 1030 1740 1098
+ 1575 1273
= 1742 1273
+ 1586 1287
= 1744 1287
+ 54 1586
+ 1746 1461
= 1747 1461
imp 1745 1748
imp 1286 1749
+ 1600 1302
= 1751 8
+ 54 1600
+ 1753 1469
= 1754 1314
imp 1752 1755
imp 1286 1756
all 1757
+ 1615 1320
= 1759 8
+ 54 1615
+ 1761 1478
= 1762 372
imp 1760 1763
imp 1319 1764
all 1765
all 1766
+ 1632 113
= 1768 8
+ 54 1632
+ 1770 1063
= 1771 372
imp 1769 1772
imp 1319 1773
all 1774
all 1775
all 1776
spec 1358 1575 1359
spec 1777 1273 1778
spec 1767 1 1779
spec 1758 1273 1780
spec 1750 113 1781
mp 1286 1782 1365
+ 54 1
+ 1784 1504
= 1785 1504
imp 917 1786
imp 917 1787
= 916 8
= 1785 956
imp 1789 1790
imp 917 1791
all 1792
= 1785 372
imp 1789 1794
imp 961 1795
all 1796
all 1797
+ 1 113
= 1799 8
+ 1784 990
= 1801 372
imp 1800 1802
imp 961 1803
all 1804
all 1805
all 1806
spec 1006 1 1019
spec 1807 57 1808
spec 1798 57 1809
spec 1793 57 1810
spec 1788 128 1811
mp 917 1812 1025
mp 917 1813 1025
mp 1743 1783 1814
mp 1698 1741 1815
mp 1653 1696 1816
mp 1585 1651 1817
= 766 1582
= 20 1579
+ 905 1589
= 113 1821
= 768 0
+ 1821 0
= 818 1824
imp 1823 1825
imp 1822 1826
= 831 0
= 836 11
imp 1828 1829
imp 625 1830
all 1831
= 237 8
+ 237 20
= 1834 11
imp 281 1835
imp 1833 1836
all 1837
all 1838
spec 351 20 687
spec 1839 766 1840
spec 1832 1579 1841
spec 1827 1582 1842
= 0 1821
= 1821 0
+ 1 20
spec 6 20 687
+ 1 1578
+ 1 1589
= 1849 5
= 1589 0
+ 1 1577
+ 1 1588
= 1853 5
= 1588 0
+ 20 1
add0 20
law 1857
+ 20 1576
+ 113 1587
= 1860 114
= 1587 0
add0 1
law 1863
+ 1 1575
+ 1 1586
= 1866 5
= 1586 0
= 1586 2
spec 55 128 687
refl 1575
law 1871
subst 1869 907 1 1870 1872
subst 1868 1285 1 1864 1873
refl 1865
law 1875
subst 1867 1575 1 1874 1876
+ 0 1586
= 1587 1878
spec 55 113 687
refl 1576
law 1881
subst 1879 906 1 1880 1882
subst 1862 1865 1285 1877 1883
subst 1862 1285 1 1864 1884
refl 1859
law 1886
subst 1861 1576 1 1885 1887
+ 0 1587
= 1588 1889
spec 62 20 687
refl 1577
law 1892
subst 1890 889 20 1891 1893
subst 1855 1859 1856 1888 1894
subst 1855 1856 20 1858 1895
refl 1852
law 1897
subst 1854 1577 20 1896 1898
+ 0 1588
= 1589 1900
spec 55 8 687
refl 1578
law 1903
subst 1901 905 1 1902 1904
subst 1851 1852 1846 1899 1905
subst 1851 1846 20 1847 1906
refl 1848
law 1908
subst 1850 1578 20 1907 1909
+ 0 1589
= 1821 1911
spec 55 0 687
refl 1579
law 1914
subst 1912 54 1 1913 1915
subst 1845 1848 1846 1910 1916
subst 1845 1846 20 1847 1917
subst 1844 1579 20 1918 1915
mp 1820 1843 1919
+ 891 1
+ 906 1921
+ 355 1922
+ 905 1923
+ 54 1924
+ 54 911
+ 1925 1926
+ 1924 911
= 1928 1581
+ 918 1
+ 907 1930
+ 906 1931
+ 355 1932
+ 1933 927
= 1934 1591
+ 54 1933
+ 54 927
+ 1936 1937
= 1938 1595
imp 1935 1939
imp 1286 1940
+ 941 1
+ 923 1942
+ 907 1943
+ 906 1944
+ 1945 950
= 1946 8
+ 54 1945
+ 54 950
+ 1948 1949
= 1950 1314
imp 1947 1951
imp 1286 1952
all 1953
+ 962 1
+ 946 1955
+ 923 1956
+ 907 1957
+ 1958 971
= 1959 8
+ 54 1958
+ 54 971
+ 1961 1962
= 1963 372
imp 1960 1964
imp 1319 1965
all 1966
all 1967
+ 982 1
+ 967 1969
+ 946 1970
+ 923 1971
+ 1972 113
= 1973 8
+ 54 1972
+ 1975 1063
= 1976 372
imp 1974 1977
imp 1319 1978
all 1979
all 1980
all 1981
spec 1358 1924 1359
spec 1982 911 1983
spec 1968 1 1984
spec 1954 1581 1985
spec 1941 0 1986
mp 1286 1987 1365
+ 1923 910
= 1989 1580
+ 1932 926
= 1991 1590
+ 54 1932
+ 1993 1034
= 1994 1657
imp 1992 1995
imp 1286 1996
+ 1944 949
= 1998 8
+ 54 1944
+ 2000 1043
= 2001 1314
imp 1999 2002
imp 1286 2003
all 2004
+ 1957 970
= 2006 8
+ 54 1957
+ 2008 1053
= 2009 372
imp 2007 2010
imp 1319 2011
all 2012
all 2013
+ 1971 113
= 2015 8
+ 54 1971
+ 2017 1063
= 2018 372
imp 2016 2019
imp 1319 2020
all 2021
all 2022
all 2023
spec 1358 1923 1359
spec 2024 910 2025
spec 2014 1 2026
spec 2005 1580 2027
spec 1997 8 2028
mp 1286 2029 1365
+ 1922 909
= 2031 1274
+ 1931 925
= 2033 1288
+ 54 1931
+ 2035 1105
= 2036 1702
imp 2034 2037
imp 1286 2038
+ 1943 948
= 2040 8
+ 54 1943
+ 2042 1114
= 2043 1314
imp 2041 2044
imp 1286 2045
all 2046
+ 1956 969
= 2048 8
+ 54 1956
+ 2050 1123
= 2051 372
imp 2049 2052
imp 1319 2053
all 2054
all 2055
+ 1970 113
= 2057 8
+ 54 1970
+ 2059 1063
= 2060 372
imp 2058 2061
imp 1319 2062
all 2063
all 2064
all 2065
spec 1358 1922 1359
spec 2066 909 2067
spec 2056 1 2068
spec 2047 1274 2069
spec 2039 20 2070
mp 1286 2071 1365
+ 1921 908
= 2073 1273
+ 1930 924
= 2075 1287
+ 54 1930
+ 2077 1151
= 2078 1461
imp 2076 2079
imp 1286 2080
+ 1942 947
= 2082 8
+ 54 1942
+ 2084 1160
= 2085 1314
imp 2083 2086
imp 1286 2087
all 2088
+ 1955 968
= 2090 8
+ 54 1955
+ 2092 1169
= 2093 372
imp 2091 2094
imp 1319 2095
all 2096
all 2097
+ 1969 113
= 2099 8
+ 54 1969
+ 2101 1063
= 2102 372
imp 2100 2103
imp 1319 2104
all 2105
all 2106
all 2107
spec 1358 1921 1359
spec 2108 908 2109
spec 2098 1 2110
spec 2089 1273 2111
spec 2081 113 2112
mp 1286 2113 1365
+ 61 1
+ 2115 1195
= 2116 1504
imp 917 2117
imp 1030 2118
= 2116 956
imp 1789 2120
imp 1030 2121
all 2122
= 2116 372
imp 1789 2124
imp 1049 2125
all 2126
all 2127
+ 2115 1063
= 2129 372
imp 1800 2130
imp 1049 2131
all 2132
all 2133
all 2134
spec 1079 1 1092
spec 2135 57 2136
spec 2128 57 2137
spec 2123 57 2138
spec 2119 128 2139
mp 1030 2140 1098
mp 917 2141 1025
mp 2074 2114 2142
mp 2032 2072 2143
mp 1990 2030 2144
mp 1929 1988 2145
= 57 1926
= 128 1925
+ 905 1933
= 237 2149
= 57 0
+ 2149 0
= 768 2152
imp 2151 2153
imp 2150 2154
= 362 8
= 831 11
imp 2151 2157
imp 2156 2158
all 2159
= 539 8
+ 539 20
= 2162 11
imp 281 2163
imp 2161 2164
all 2165
all 2166
spec 351 128 687
spec 2167 57 2168
spec 2160 1925 2169
spec 2155 1926 2170
= 0 2149
= 2149 0
+ 1 128
spec 6 128 687
+ 1 1924
+ 1 1933
= 2177 5
= 1933 0
+ 1 1923
+ 1 1932
= 2181 5
= 1932 0
+ 1 1922
+ 1 1931
= 2185 5
= 1931 0
+ 1 1921
+ 1 1930
= 2189 5
= 1930 0
+ 128 1
add0 128
law 2193
= 1930 2
spec 62 128 687
refl 1921
law 2197
subst 2195 891 128 2196 2198
subst 2191 2192 128 2194 2199
refl 2188
law 2201
subst 2190 1921 128 2200 2202
+ 0 1930
= 1931 2204
refl 1922
law 2206
subst 2205 906 1 1880 2207
subst 2187 2188 2174 2203 2208
subst 2187 2174 128 2175 2209
refl 2184
law 2211
subst 2186 1922 128 2210 2212
+ 0 1931
= 1932 2214
spec 55 20 687
refl 1923
law 2217
subst 2215 355 1 2216 2218
subst 2183 2184 2174 2213 2219
subst 2183 2174 128 2175 2220
refl 2180
law 2222
subst 2182 1923 128 2221 2223
+ 0 1932
= 1933 2225
refl 1924
law 2227
subst 2226 905 1 1902 2228
subst 2179 2180 2174 2224 2229
subst 2179 2174 128 2175 2230
refl 2176
law 2232
subst 2178 1924 128 2231 2233
+ 0 1933
= 2149 2235
refl 1925
law 2237
subst 2236 54 1 1913 2238
subst 2173 2176 2174 2234 2239
subst 2173 2174 128 2175 2240
subst 2172 1925 128 2241 2238
mp 2148 2171 2242
= 57 911
+ 905 0
= 57 2245
imp 2151 2246
spec 360 0 687
spec 359 57 2248
spec 2247 911 2249
= 57 910
= 57 356
imp 2151 2252
+ 906 0
= 8 2254
imp 105 2255
all 2256
spec 360 8 687
spec 2257 57 2258
spec 2253 910 2259
= 57 909
= 57 2254
imp 2151 2262
+ 907 0
= 8 2264
imp 105 2265
all 2266
spec 360 20 687
spec 2267 57 2268
spec 2263 909 2269
= 57 908
= 57 2264
imp 2151 2272
+ 923 0
= 8 2274
imp 105 2275
all 2276
spec 360 113 687
spec 2277 57 2278
spec 2273 908 2279
= 57 57
= 57 2274
imp 2151 2282
+ 946 0
= 8 2284
imp 105 2285
all 2286
spec 360 128 687
spec 2287 57 2288
spec 2283 57 2289
refl 57
law 2291
mp 2281 2290 2292
mp 2271 2280 2293
mp 2261 2270 2294
mp 2251 2260 2295
mp 2244 2250 2296
mp 2147 2243 2297
subst 1823 1927 1582 2146 2298
mp 1819 1920 2299
subst 1574 1583 1277 1818 2300
mp 1549 1573 2301
+ 57 875
+ 57 750
= 2304 0
+ 890 1575
+ 355 2306
+ 888 2307
+ 54 2308
+ 1926 2309
+ 911 2308
= 2311 1280
+ 891 1586
+ 906 2313
+ 889 2314
+ 927 2315
= 2316 1293
+ 54 2315
+ 1937 2318
= 2319 1297
imp 2317 2320
imp 1286 2321
+ 918 1600
+ 907 2323
+ 890 2324
+ 950 2325
= 2326 8
+ 54 2325
+ 1949 2328
= 2329 1314
imp 2327 2330
imp 1286 2331
all 2332
+ 941 1615
+ 923 2334
+ 891 2335
+ 971 2336
= 2337 8
+ 54 2336
+ 1962 2339
= 2340 372
imp 2338 2341
imp 1319 2342
all 2343
all 2344
+ 1631 57
+ 967 2346
+ 946 2347
+ 923 2348
+ 2349 113
= 2350 8
+ 54 2349
+ 2352 1063
= 2353 372
imp 2351 2354
imp 1319 2355
all 2356
all 2357
all 2358
spec 1358 911 1359
spec 2359 2308 2360
spec 2345 1 2361
spec 2333 1280 2362
spec 2322 0 2363
mp 1286 2364 1365
+ 910 2307
= 2366 1279
+ 926 2314
= 2368 1292
+ 61 2314
+ 1034 2370
= 2371 1372
imp 2369 2372
imp 917 2373
+ 949 2324
= 2375 8
+ 61 2324
+ 1043 2377
= 2378 956
imp 2376 2379
imp 917 2380
all 2381
+ 970 2335
= 2383 8
+ 61 2335
+ 1053 2385
= 2386 372
imp 2384 2387
imp 961 2388
all 2389
all 2390
+ 2348 113
= 2392 8
+ 54 2348
+ 2394 990
= 2395 372
imp 2393 2396
imp 961 2397
all 2398
all 2399
all 2400
spec 1006 910 1019
spec 2401 2307 2402
spec 2391 57 2403
spec 2382 1279 2404
spec 2374 8 2405
mp 917 2406 1025
+ 909 2306
= 2408 1278
+ 925 2313
= 2410 1291
+ 54 2313
+ 1105 2412
= 2413 1417
imp 2411 2414
imp 1286 2415
+ 948 2323
= 2417 8
+ 54 2323
+ 1114 2419
= 2420 1314
imp 2418 2421
imp 1286 2422
all 2423
+ 969 2334
= 2425 8
+ 54 2334
+ 1123 2427
= 2428 372
imp 2426 2429
imp 1319 2430
all 2431
all 2432
+ 2347 113
= 2434 8
+ 54 2347
+ 2436 1063
= 2437 372
imp 2435 2438
imp 1319 2439
all 2440
all 2441
all 2442
spec 1358 909 1359
spec 2443 2306 2444
spec 2433 1 2445
spec 2424 1278 2446
spec 2416 20 2447
mp 1286 2448 1365
+ 908 1575
= 2450 908
+ 924 1586
= 2452 924
+ 61 1586
+ 1151 2454
= 2455 1462
imp 2453 2456
imp 917 2457
+ 947 1600
= 2459 8
+ 61 1600
+ 1160 2461
= 2462 956
imp 2460 2463
imp 917 2464
all 2465
+ 968 1615
= 2467 8
+ 61 1615
+ 1169 2469
= 2470 372
imp 2468 2471
imp 961 2472
all 2473
all 2474
+ 2346 113
= 2476 8
+ 54 2346
+ 2478 990
= 2479 372
imp 2477 2480
imp 961 2481
all 2482
all 2483
all 2484
spec 1006 908 1019
spec 2485 1575 2486
spec 2475 57 2487
spec 2466 908 2488
spec 2458 113 2489
mp 917 2490 1025
+ 1195 1784
= 2492 1195
imp 1030 2493
imp 1286 2494
= 1029 8
= 2492 1314
imp 2496 2497
imp 1286 2498
all 2499
= 2492 372
imp 2496 2501
imp 1319 2502
all 2503
all 2504
+ 1195 1063
= 2506 372
imp 1520 2507
imp 1319 2508
all 2509
all 2510
all 2511
spec 1358 57 1359
spec 2512 1 2513
spec 2505 1 2514
spec 2500 57 2515
spec 2495 128 2516
mp 1286 2517 1365
mp 1030 2518 1098
mp 2451 2491 2519
mp 2409 2449 2520
mp 2367 2407 2521
mp 2312 2365 2522
= 875 2309
+ 905 927
= 57 2525
= 750 0
+ 2525 0
= 2304 2528
imp 2527 2529
imp 2526 2530
= 57 8
= 837 0
+ 57 837
= 2534 11
imp 2533 2535
imp 2532 2536
all 2537
+ 57 20
= 2539 11
imp 281 2540
imp 2532 2541
all 2542
all 2543
spec 351 57 687
spec 2544 875 2545
spec 2538 1926 2546
spec 2531 2309 2547
mp 2147 2548 2297
+ 355 1576
+ 888 2550
+ 54 2551
+ 905 2307
+ 54 2553
+ 2552 2554
+ 2551 2553
= 2556 2308
+ 906 1587
+ 889 2558
+ 355 2314
+ 2559 2560
= 2561 2315
+ 54 2559
+ 54 2560
+ 2563 2564
= 2565 2318
imp 2562 2566
imp 1286 2567
+ 907 1601
+ 890 2569
+ 906 2324
+ 2570 2571
= 2572 8
+ 54 2570
+ 54 2571
+ 2574 2575
= 2576 1314
imp 2573 2577
imp 1286 2578
all 2579
+ 923 1616
+ 891 2581
+ 907 2335
+ 2582 2583
= 2584 8
+ 54 2582
+ 54 2583
+ 2586 2587
= 2588 372
imp 2585 2589
imp 1319 2590
all 2591
all 2592
+ 946 1633
+ 918 2594
+ 2595 113
= 2596 8
+ 54 2595
+ 2598 1063
= 2599 372
imp 2597 2600
imp 1319 2601
all 2602
all 2603
all 2604
spec 1358 2551 1359
spec 2605 2553 2606
spec 2593 1 2607
spec 2580 2308 2608
spec 2568 0 2609
mp 1286 2610 1365
+ 2550 2307
= 2612 2307
+ 2558 2314
= 2614 2314
+ 61 2558
+ 54 2314
+ 2616 2617
= 2618 2370
imp 2615 2619
imp 1030 2620
+ 2569 2324
= 2622 8
+ 61 2569
+ 54 2324
+ 2624 2625
= 2626 956
imp 2623 2627
imp 1030 2628
all 2629
+ 2581 2335
= 2631 8
+ 61 2581
+ 54 2335
+ 2633 2634
= 2635 372
imp 2632 2636
imp 1049 2637
all 2638
all 2639
+ 2594 113
= 2641 8
+ 61 2594
+ 2643 1063
= 2644 372
imp 2642 2645
imp 1049 2646
all 2647
all 2648
all 2649
spec 1079 2550 1092
spec 2650 2307 2651
spec 2640 57 2652
spec 2630 2307 2653
spec 2621 8 2654
mp 1030 2655 1098
+ 1576 2306
= 2657 2306
+ 1587 2313
= 2659 2313
+ 54 1587
+ 2661 2412
= 2662 2412
imp 2660 2663
imp 1286 2664
+ 1601 2323
= 2666 8
+ 54 1601
+ 2668 2419
= 2669 1314
imp 2667 2670
imp 1286 2671
all 2672
+ 1616 2334
= 2674 8
+ 54 1616
+ 2676 2427
= 2677 372
imp 2675 2678
imp 1319 2679
all 2680
all 2681
+ 54 1633
+ 2683 1063
= 2684 372
imp 1727 2685
imp 1319 2686
all 2687
all 2688
all 2689
spec 1358 1576 1359
spec 2690 2306 2691
spec 2682 1 2692
spec 2673 2306 2693
spec 2665 20 2694
mp 1286 2695 1365
+ 1575 1575
= 2697 1575
+ 1586 1586
= 2699 1586
+ 1746 2454
= 2701 2454
imp 2700 2702
imp 917 2703
+ 1600 1600
= 2705 8
+ 1753 2461
= 2707 956
imp 2706 2708
imp 917 2709
all 2710
+ 1615 1615
= 2712 8
+ 1761 2469
= 2714 372
imp 2713 2715
imp 961 2716
all 2717
all 2718
+ 1770 990
= 2720 372
imp 1769 2721
imp 961 2722
all 2723
all 2724
all 2725
spec 1006 1575 1019
spec 2726 1575 2727
spec 2719 57 2728
spec 2711 1575 2729
spec 2704 113 2730
mp 917 2731 1025
+ 1784 1784
= 2733 1784
imp 1286 2734
imp 1286 2735
= 1285 8
= 2733 1314
imp 2737 2738
imp 1286 2739
all 2740
= 2733 372
imp 2737 2742
imp 1319 2743
all 2744
all 2745
+ 1784 1063
= 2747 372
imp 1800 2748
imp 1319 2749
all 2750
all 2751
all 2752
spec 1358 1 1359
spec 2753 1 2754
spec 2746 1 2755
spec 2741 1 2756
spec 2736 128 2757
mp 1286 2758 1365
mp 1286 2759 1365
mp 2698 2732 2760
mp 2658 2696 2761
mp 2613 2656 2762
mp 2557 2611 2763
= 113 2554
= 8 2552
+ 905 2559
= 20 2767
+ 2767 0
= 750 2769
imp 797 2770
imp 2768 2771
= 237 0
= 837 11
imp 2773 2774
imp 280 2775
all 2776
= 134 11
imp 281 2778
imp 625 2779
all 2780
all 2781
spec 351 8 687
spec 2782 113 2783
spec 2777 2552 2784
spec 2772 2554 2785
= 0 2767
= 2767 0
+ 1 8
spec 6 8 687
+ 1 2551
+ 1 2559
= 2792 5
= 2559 0
+ 8 1
add0 8
law 2796
+ 8 2550
+ 20 2558
= 2799 28
= 2558 0
+ 1 1576
+ 1 1587
= 2803 5
refl 2802
law 2805
subst 2804 1576 1 1885 2806
= 2558 1889
refl 2550
law 2809
subst 2808 355 1 2216 2810
subst 2801 2802 1285 2807 2811
subst 2801 1285 1 1864 2812
refl 2798
law 2814
subst 2800 2550 1 2813 2815
+ 0 2558
= 2559 2817
spec 62 8 687
refl 2551
law 2820
subst 2818 888 8 2819 2821
subst 2794 2798 2795 2816 2822
subst 2794 2795 8 2797 2823
refl 2791
law 2825
subst 2793 2551 8 2824 2826
+ 0 2559
= 2767 2828
refl 2552
law 2830
subst 2829 54 1 1913 2831
subst 2788 2791 2789 2827 2832
subst 2788 2789 8 2790 2833
subst 2787 2552 8 2834 2831
mp 2766 2786 2835
+ 905 2560
= 0 2837
= 2837 0
spec 6 113 687
+ 1 2553
+ 1 2560
= 2842 5
= 2560 0
+ 1 2307
+ 1 2314
= 2846 5
= 2314 0
+ 1 2306
+ 1 2313
= 2850 5
= 2313 0
+ 113 1
add0 113
law 2854
+ 113 1575
+ 128 1586
= 2857 129
refl 2856
law 2859
subst 2858 1575 1 1874 2860
= 2313 1878
spec 62 113 687
refl 2306
law 2864
subst 2862 890 113 2863 2865
subst 2852 2856 2853 2861 2866
subst 2852 2853 113 2855 2867
refl 2849
law 2869
subst 2851 2306 113 2868 2870
+ 0 2313
= 2314 2872
refl 2307
law 2874
subst 2873 355 1 2216 2875
subst 2848 2849 1799 2871 2876
subst 2848 1799 113 2840 2877
refl 2845
law 2879
subst 2847 2307 113 2878 2880
+ 0 2314
= 2560 2882
refl 2553
law 2884
subst 2883 905 1 1902 2885
subst 2844 2845 1799 2881 2886
subst 2844 1799 113 2840 2887
refl 2841
law 2889
subst 2843 2553 113 2888 2890
+ 0 2560
= 2837 2892
refl 2554
law 2894
subst 2893 54 1 1913 2895
subst 2839 2841 1799 2891 2896
subst 2839 1799 113 2840 2897
subst 2838 2554 113 2898 2895
mp 2765 2836 2899
subst 2527 2555 2309 2764 2900
mp 2524 2549 2901
subst 2305 2310 1281 2523 2902
spec 353 875 687
subst 1552 2303 1281 2903 2904
mp 1548 2302 2905
subst 1272 1282 904 1547 2906
mp 1243 1271 2907
+ 57 8
= 2909 0
+ 905 2550
+ 61 2911
+ 1926 2912
+ 911 2911
= 2914 911
+ 355 2558
+ 927 2916
= 2917 927
+ 61 2916
+ 1937 2919
= 2920 935
imp 2918 2921
imp 917 2922
+ 906 2569
+ 950 2924
= 2925 8
+ 61 2924
+ 1949 2927
= 2928 956
imp 2926 2929
imp 917 2930
all 2931
+ 907 2581
+ 971 2933
= 2934 8
+ 61 2933
+ 1962 2936
= 2937 372
imp 2935 2938
imp 961 2939
all 2940
all 2941
+ 2352 990
= 2943 372
imp 2351 2944
imp 961 2945
all 2946
all 2947
all 2948
spec 1006 911 1019
spec 2949 2911 2950
spec 2942 57 2951
spec 2932 911 2952
spec 2923 0 2953
mp 917 2954 1025
+ 910 2550
= 2956 910
+ 926 2558
= 2958 926
+ 54 2558
+ 1034 2960
= 2961 1034
imp 2959 2962
imp 1286 2963
+ 949 2569
= 2965 8
+ 54 2569
+ 1043 2967
= 2968 1314
imp 2966 2969
imp 1286 2970
all 2971
+ 970 2581
= 2973 8
+ 54 2581
+ 1053 2975
= 2976 372
imp 2974 2977
imp 1319 2978
all 2979
all 2980
+ 2394 1063
= 2982 372
imp 2393 2983
imp 1319 2984
all 2985
all 2986
all 2987
spec 1358 910 1359
spec 2988 2550 2989
spec 2981 1 2990
spec 2972 910 2991
spec 2964 8 2992
mp 1286 2993 1365
+ 909 1576
= 2995 909
+ 925 1587
= 2997 925
+ 1105 2661
= 2999 1105
imp 2998 3000
imp 1286 3001
+ 948 1601
= 3003 8
+ 1114 2668
= 3005 1314
imp 3004 3006
imp 1286 3007
all 3008
+ 969 1616
= 3010 8
+ 1123 2676
= 3012 372
imp 3011 3013
imp 1319 3014
all 3015
all 3016
spec 2443 1576 2444
spec 3017 1 3018
spec 3009 909 3019
spec 3002 20 3020
mp 1286 3021 1365
+ 1151 1746
= 3023 1151
imp 2453 3024
imp 1286 3025
+ 1160 1753
= 3027 1314
imp 2460 3028
imp 1286 3029
all 3030
+ 1169 1761
= 3032 372
imp 2468 3033
imp 1319 3034
all 3035
all 3036
+ 2478 1063
= 3038 372
imp 2477 3039
imp 1319 3040
all 3041
all 3042
all 3043
spec 1358 908 1359
spec 3044 1575 3045
spec 3037 1 3046
spec 3031 908 3047
spec 3026 113 3048
mp 1286 3049 1365
mp 2451 3050 2519
mp 2996 3022 3051
mp 2957 2994 3052
mp 2915 2955 3053
= 0 2912
= 2909 2528
imp 105 3056
imp 2526 3057
spec 2544 0 2545
spec 2543 1926 3059
spec 3058 2912 3060
mp 2147 3061 2297
+ 888 2916
= 0 3063
= 3063 0
add0 0
law 3066
+ 0 2911
+ 8 2916
= 3069 11
= 2916 0
+ 1 2550
+ 1 2558
= 3073 5
refl 3072
law 3075
subst 3074 2550 1 2813 3076
= 2916 2817
refl 2911
law 3079
subst 3078 905 1 1902 3080
subst 3071 3072 1285 3077 3081
subst 3071 1285 1 1864 3082
refl 3068
law 3084
subst 3070 2911 1 3083 3085
+ 0 2916
= 3063 3087
spec 62 0 687
refl 2912
law 3090
subst 3088 61 0 3089 3091
subst 3065 3068 2 3086 3092
subst 3065 2 0 3067 3093
subst 3064 2912 0 3094 3091
mp 3055 3062 3095
subst 2910 2913 912 3054 3096
spec 353 0 687
subst 1246 221 912 3097 3098
mp 1242 2908 3099
subst 899 913 897 1241 3100
refl 878
law 3102
subst 898 878 897 3101 3103
+ 54 896
+ 3105 2912
+ 896 2911
= 3107 896
+ 932 2916
= 3109 932
+ 54 932
+ 3111 2919
= 3112 937
imp 3110 3113
imp 917 3114
+ 941 892
+ 918 3116
+ 891 3117
+ 890 3118
+ 3119 2924
= 3120 8
+ 54 3119
+ 3122 2927
= 3123 956
imp 3121 3124
imp 917 3125
all 3126
+ 962 892
+ 941 3128
+ 918 3129
+ 891 3130
+ 3131 2933
= 3132 8
+ 54 3131
+ 3134 2936
= 3135 372
imp 3133 3136
imp 961 3137
all 3138
all 3139
+ 982 892
+ 962 3141
+ 941 3142
+ 918 3143
+ 3144 113
= 3145 8
+ 54 3144
+ 3147 990
= 3148 372
imp 3146 3149
imp 961 3150
all 3151
all 3152
all 3153
spec 1006 896 1019
spec 3154 2911 3155
spec 3140 57 3156
spec 3127 896 3157
spec 3115 0 3158
mp 917 3159 1025
+ 895 2550
= 3161 895
+ 931 2558
= 3163 931
+ 1036 2960
= 3165 1036
imp 3164 3166
imp 1030 3167
+ 3118 2569
= 3169 8
+ 61 3118
+ 3171 2967
= 3172 956
imp 3170 3173
imp 1030 3174
all 3175
+ 3130 2581
= 3177 8
+ 61 3130
+ 3179 2975
= 3180 372
imp 3178 3181
imp 1049 3182
all 3183
all 3184
+ 3143 113
= 3186 8
+ 61 3143
+ 3188 1063
= 3189 372
imp 3187 3190
imp 1049 3191
all 3192
all 3193
all 3194
spec 1079 895 1092
spec 3195 2550 3196
spec 3185 57 3197
spec 3176 895 3198
spec 3168 8 3199
mp 1030 3200 1098
+ 894 1576
= 3202 894
+ 930 1587
= 3204 930
+ 1107 2661
= 3206 1107
imp 3205 3207
imp 1030 3208
+ 3117 1601
= 3210 8
+ 61 3117
+ 3212 2668
= 3213 956
imp 3211 3214
imp 1030 3215
all 3216
+ 3129 1616
= 3218 8
+ 61 3129
+ 3220 2676
= 3221 372
imp 3219 3222
imp 1049 3223
all 3224
all 3225
+ 3142 113
= 3227 8
+ 61 3142
+ 3229 1063
= 3230 372
imp 3228 3231
imp 1049 3232
all 3233
all 3234
all 3235
spec 1079 894 1092
spec 3236 1576 3237
spec 3226 57 3238
spec 3217 894 3239
spec 3209 20 3240
mp 1030 3241 1098
+ 893 1575
= 3243 893
+ 929 1586
= 3245 929
+ 1153 1746
= 3247 1153
imp 3246 3248
imp 1030 3249
+ 3116 1600
= 3251 8
+ 61 3116
+ 3253 1753
= 3254 956
imp 3252 3255
imp 1030 3256
all 3257
+ 3128 1615
= 3259 8
+ 61 3128
+ 3261 1761
= 3262 372
imp 3260 3263
imp 1049 3264
all 3265
all 3266
+ 3141 113
= 3268 8
+ 61 3141
+ 3270 1063
= 3271 372
imp 3269 3272
imp 1049 3273
all 3274
all 3275
all 3276
spec 1079 893 1092
spec 3277 1575 3278
spec 3267 57 3279
spec 3258 893 3280
spec 3250 113 3281
mp 1030 3282 1098
+ 892 1
= 3284 892
+ 1197 1784
= 3286 1197
imp 3285 3287
imp 1030 3288
= 3284 8
= 3286 956
imp 3290 3291
imp 1030 3292
all 3293
= 3286 372
imp 3290 3295
imp 1049 3296
all 3297
all 3298
+ 892 113
= 3300 8
+ 1197 1063
= 3302 372
imp 3301 3303
imp 1049 3304
all 3305
all 3306
all 3307
spec 1079 892 1092
spec 3308 1 3309
spec 3299 57 3310
spec 3294 892 3311
spec 3289 128 3312
mp 1030 3313 1098
spec 3 892 687
mp 3285 3314 3315
mp 3244 3283 3316
mp 3203 3242 3317
mp 3162 3201 3318
mp 3108 3160 3319
= 879 3105
+ 905 932
= 808 3322
+ 3322 0
= 886 3324
imp 105 3325
imp 3323 3326
= 834 8
+ 834 20
= 3329 11
imp 281 3330
imp 3328 3331
all 3332
= 861 8
+ 861 20
= 3335 11
imp 281 3336
imp 3334 3337
all 3338
all 3339
spec 351 879 687
spec 3340 0 3341
spec 3333 3105 3342
spec 3327 2912 3343
= 808 0
+ 57 816
+ 57 807
= 3347 0
+ 1926 904
+ 911 903
= 3350 896
+ 927 922
= 3352 932
+ 1937 934
= 3354 3111
imp 3353 3355
imp 1286 3356
+ 950 945
= 3358 8
+ 1949 953
= 3360 1314
imp 3359 3361
imp 1286 3362
all 3363
+ 971 966
= 3365 8
+ 1962 974
= 3367 372
imp 3366 3368
imp 1319 3369
all 3370
all 3371
spec 2359 903 2360
spec 3372 1 3373
spec 3364 896 3374
spec 3357 0 3375
mp 1286 3376 1365
+ 910 902
= 3378 895
+ 926 921
= 3380 931
+ 1034 1033
= 3382 1036
imp 3381 3383
imp 917 3384
+ 949 944
= 3386 8
+ 1043 1042
= 3388 956
imp 3387 3389
imp 917 3390
all 3391
+ 970 965
= 3393 8
+ 1053 1052
= 3395 372
imp 3394 3396
imp 961 3397
all 3398
all 3399
spec 2401 902 2402
spec 3400 57 3401
spec 3392 895 3402
spec 3385 8 3403
mp 917 3404 1025
+ 909 901
= 3406 894
+ 925 920
= 3408 930
+ 1105 1104
= 3410 1107
imp 3409 3411
imp 917 3412
+ 948 943
= 3414 8
+ 1114 1113
= 3416 956
imp 3415 3417
imp 917 3418
all 3419
+ 969 964
= 3421 8
+ 1123 1122
= 3423 372
imp 3422 3424
imp 961 3425
all 3426
all 3427
+ 2436 990
= 3429 372
imp 2435 3430
imp 961 3431
all 3432
all 3433
all 3434
spec 1006 909 1019
spec 3435 901 3436
spec 3428 57 3437
spec 3420 894 3438
spec 3413 20 3439
mp 917 3440 1025
+ 908 900
= 3442 893
+ 924 919
= 3444 929
+ 1151 1150
= 3446 1153
imp 3445 3447
imp 917 3448
+ 947 942
= 3450 8
+ 1160 1159
= 3452 956
imp 3451 3453
imp 917 3454
all 3455
+ 968 963
= 3457 8
+ 1169 1168
= 3459 372
imp 3458 3460
imp 961 3461
all 3462
all 3463
spec 2485 900 2486
spec 3464 57 3465
spec 3456 893 3466
spec 3449 113 3467
mp 917 3468 1025
+ 57 609
= 3470 892
+ 1195 1194
= 3472 1197
imp 3471 3473
imp 917 3474
= 3470 8
= 3472 956
imp 3476 3477
imp 917 3478
all 3479
= 3472 372
imp 3476 3481
imp 961 3482
all 3483
all 3484
+ 1195 990
= 3486 372
imp 1520 3487
imp 961 3488
all 3489
all 3490
all 3491
spec 1006 57 1019
spec 3492 609 3493
spec 3485 57 3494
spec 3480 892 3495
spec 3475 128 3496
mp 917 3497 1025
= 3470 0
+ 0 57
= 221 3500
spec 18 57 687
spec 3501 609 3502
subst 3499 1192 892 1236 3503
mp 3471 3498 3504
mp 3443 3469 3505
mp 3407 3441 3506
mp 3379 3405 3507
mp 3351 3377 3508
= 816 904
= 807 0
= 3347 2528
imp 3511 3512
imp 2526 3513
= 833 0
+ 57 833
= 3516 11
imp 3515 3517
imp 2532 3518
all 3519
spec 2544 816 2545
spec 3520 1926 3521
spec 3514 904 3522
mp 2147 3523 2297
+ 906 900
+ 889 3525
+ 888 3526
+ 54 3527
+ 3528 2554
+ 3527 2553
= 3530 903
+ 907 919
+ 890 3532
+ 889 3533
+ 3534 2560
= 3535 922
+ 54 3534
+ 3537 2564
= 3538 934
imp 3536 3539
imp 1286 3540
+ 923 942
+ 891 3542
+ 890 3543
+ 3544 2571
= 3545 8
+ 54 3544
+ 3547 2575
= 3548 1314
imp 3546 3549
imp 1286 3550
all 3551
+ 946 963
+ 918 3553
+ 891 3554
+ 3555 2583
= 3556 8
+ 54 3555
+ 3558 2587
= 3559 372
imp 3557 3560
imp 1319 3561
all 3562
all 3563
+ 967 983
+ 941 3565
+ 918 3566
+ 3567 113
= 3568 8
+ 54 3567
+ 3570 1063
= 3571 372
imp 3569 3572
imp 1319 3573
all 3574
all 3575
all 3576
spec 1358 3527 1359
spec 3577 2553 3578
spec 3564 1 3579
spec 3552 903 3580
spec 3541 0 3581
mp 1286 3582 1365
+ 3526 2307
= 3584 902
+ 3533 2314
= 3586 921
+ 61 3533
+ 3588 2617
= 3589 1033
imp 3587 3590
imp 1030 3591
+ 3543 2324
= 3593 8
+ 61 3543
+ 3595 2625
= 3596 956
imp 3594 3597
imp 1030 3598
all 3599
+ 3554 2335
= 3601 8
+ 61 3554
+ 3603 2634
= 3604 372
imp 3602 3605
imp 1049 3606
all 3607
all 3608
+ 3566 113
= 3610 8
+ 61 3566
+ 3612 1063
= 3613 372
imp 3611 3614
imp 1049 3615
all 3616
all 3617
all 3618
spec 1079 3526 1092
spec 3619 2307 3620
spec 3609 57 3621
spec 3600 902 3622
spec 3592 8 3623
mp 1030 3624 1098
+ 3525 2306
= 3626 901
+ 3532 2313
= 3628 920
+ 61 3532
+ 3630 2412
= 3631 1104
imp 3629 3632
imp 1030 3633
+ 3542 2323
= 3635 8
+ 61 3542
+ 3637 2419
= 3638 956
imp 3636 3639
imp 1030 3640
all 3641
+ 3553 2334
= 3643 8
+ 61 3553
+ 3645 2427
= 3646 372
imp 3644 3647
imp 1049 3648
all 3649
all 3650
+ 3565 113
= 3652 8
+ 61 3565
+ 3654 1063
= 3655 372
imp 3653 3656
imp 1049 3657
all 3658
all 3659
all 3660
spec 1079 3525 1092
spec 3661 2306 3662
spec 3651 57 3663
spec 3642 901 3664
spec 3634 20 3665
mp 1030 3666 1098
+ 900 1575
= 3668 900
+ 919 1586
= 3670 919
+ 54 919
+ 3672 2454
= 3673 1150
imp 3671 3674
imp 917 3675
+ 942 1600
= 3677 8
+ 54 942
+ 3679 2461
= 3680 956
imp 3678 3681
imp 917 3682
all 3683
+ 963 1615
= 3685 8
+ 54 963
+ 3687 2469
= 3688 372
imp 3686 3689
imp 961 3690
all 3691
all 3692
+ 54 983
+ 3694 990
= 3695 372
imp 1177 3696
imp 961 3697
all 3698
all 3699
all 3700
spec 1006 900 1019
spec 3701 1575 3702
spec 3693 57 3703
spec 3684 900 3704
spec 3676 113 3705
mp 917 3706 1025
= 1227 609
+ 1194 1784
= 3709 1194
imp 3708 3710
imp 1030 3711
= 1227 8
= 3709 956
imp 3713 3714
imp 1030 3715
all 3716
= 3709 372
imp 3713 3718
imp 1049 3719
all 3720
all 3721
spec 1219 1 1220
spec 3722 57 3723
spec 3717 609 3724
spec 3712 128 3725
mp 1030 3726 1098
mp 3708 3727 1230
mp 3669 3707 3728
mp 3627 3667 3729
mp 3585 3625 3730
mp 3531 3583 3731
= 815 3528
+ 905 3534
= 806 3734
+ 3734 0
= 807 3736
imp 797 3737
imp 3735 3738
= 832 8
= 833 11
imp 2773 3741
imp 3740 3742
all 3743
= 859 8
+ 859 20
= 3746 11
imp 281 3747
imp 3745 3748
all 3749
all 3750
spec 351 815 687
spec 3751 113 3752
spec 3744 3528 3753
spec 3739 2554 3754
= 806 0
+ 889 909
+ 888 3757
+ 54 3758
+ 3759 1582
+ 3758 1581
= 3761 3527
+ 890 925
+ 889 3763
+ 3764 1591
= 3765 3534
+ 54 3764
+ 3767 1595
= 3768 3537
imp 3766 3769
imp 1286 3770
+ 891 948
+ 890 3772
+ 3773 1605
= 3774 8
+ 54 3773
+ 3776 1609
= 3777 1314
imp 3775 3778
imp 1286 3779
all 3780
+ 918 969
+ 891 3782
+ 3783 1620
= 3784 8
+ 54 3783
+ 3786 1624
= 3787 372
imp 3785 3788
imp 1319 3789
all 3790
all 3791
+ 941 2347
+ 918 3793
+ 3794 113
= 3795 8
+ 54 3794
+ 3797 1063
= 3798 372
imp 3796 3799
imp 1319 3800
all 3801
all 3802
all 3803
spec 1358 3758 1359
spec 3804 1581 3805
spec 3792 1 3806
spec 3781 3527 3807
spec 3771 0 3808
mp 1286 3809 1365
+ 3757 1580
= 3811 3526
+ 3763 1590
= 3813 3533
+ 61 3763
+ 3815 1657
= 3816 3588
imp 3814 3817
imp 1030 3818
+ 3772 1604
= 3820 8
+ 61 3772
+ 3822 1665
= 3823 956
imp 3821 3824
imp 1030 3825
all 3826
+ 3782 1619
= 3828 8
+ 61 3782
+ 3830 1674
= 3831 372
imp 3829 3832
imp 1049 3833
all 3834
all 3835
+ 3793 113
= 3837 8
+ 61 3793
+ 3839 1063
= 3840 372
imp 3838 3841
imp 1049 3842
all 3843
all 3844
all 3845
spec 1079 3757 1092
spec 3846 1580 3847
spec 3836 57 3848
spec 3827 3526 3849
spec 3819 8 3850
mp 1030 3851 1098
+ 909 1274
= 3853 3525
+ 925 1288
= 3855 3532
+ 61 925
+ 3857 1702
= 3858 3630
imp 3856 3859
imp 1030 3860
+ 948 1303
= 3862 8
+ 61 948
+ 3864 1710
= 3865 956
imp 3863 3866
imp 1030 3867
all 3868
+ 969 1321
= 3870 8
+ 61 969
+ 3872 1719
= 3873 372
imp 3871 3874
imp 1049 3875
all 3876
all 3877
+ 61 2347
+ 3879 1063
= 3880 372
imp 2435 3881
imp 1049 3882
all 3883
all 3884
all 3885
spec 1079 909 1092
spec 3886 1274 3887
spec 3878 57 3888
spec 3869 3525 3889
spec 3861 20 3890
mp 1030 3891 1098
+ 908 1273
= 3893 900
+ 924 1287
= 3895 919
+ 1151 1461
= 3897 3672
imp 3896 3898
imp 1286 3899
+ 947 1302
= 3901 8
+ 1160 1469
= 3903 1314
imp 3902 3904
imp 1286 3905
all 3906
+ 968 1320
= 3908 8
+ 1169 1478
= 3910 372
imp 3909 3911
imp 1319 3912
all 3913
all 3914
spec 3044 1273 3045
spec 3915 1 3916
spec 3907 900 3917
spec 3900 113 3918
mp 1286 3919 1365
+ 1195 1504
= 3921 1194
imp 1503 3922
imp 917 3923
= 3921 956
imp 1509 3925
imp 917 3926
all 3927
= 3921 372
imp 1509 3929
imp 961 3930
all 3931
all 3932
spec 3492 57 3493
spec 3933 57 3934
spec 3928 609 3935
spec 3924 128 3936
mp 917 3937 1025
mp 1503 3938 1542
mp 3894 3920 3939
mp 3854 3892 3940
mp 3812 3852 3941
mp 3762 3810 3942
= 814 3759
+ 905 3764
= 805 3945
+ 3945 0
= 806 3947
imp 1823 3948
imp 3946 3949
= 830 8
= 832 11
imp 1828 3952
imp 3951 3953
all 3954
= 857 8
+ 857 20
= 3957 11
imp 281 3958
imp 3956 3959
all 3960
all 3961
spec 351 814 687
spec 3962 766 3963
spec 3955 3759 3964
spec 3950 1582 3965
= 805 0
+ 888 1577
+ 54 3968
+ 1926 3969
+ 911 3968
= 3971 3758
+ 889 1588
+ 927 3973
= 3974 3764
+ 54 3973
+ 1937 3976
= 3977 3767
imp 3975 3978
imp 1286 3979
+ 890 1602
+ 950 3981
= 3982 8
+ 54 3981
+ 1949 3984
= 3985 1314
imp 3983 3986
imp 1286 3987
all 3988
+ 891 1617
+ 971 3990
= 3991 8
+ 54 3990
+ 1962 3993
= 3994 372
imp 3992 3995
imp 1319 3996
all 3997
all 3998
spec 2359 3968 2360
spec 3999 1 4000
spec 3989 3758 4001
spec 3980 0 4002
mp 1286 4003 1365
+ 910 1577
= 4005 3757
+ 926 1588
= 4007 3763
+ 61 1588
+ 1034 4009
= 4010 3815
imp 4008 4011
imp 917 4012
+ 949 1602
= 4014 8
+ 61 1602
+ 1043 4016
= 4017 956
imp 4015 4018
imp 917 4019
all 4020
+ 970 1617
= 4022 8
+ 61 1617
+ 1053 4024
= 4025 372
imp 4023 4026
imp 961 4027
all 4028
all 4029
spec 2401 1577 2402
spec 4030 57 4031
spec 4021 3757 4032
spec 4013 8 4033
mp 917 4034 1025
+ 1105 1701
= 4036 3857
imp 2998 4037
imp 917 4038
+ 1114 1709
= 4040 956
imp 3004 4041
imp 917 4042
all 4043
+ 1123 1718
= 4045 372
imp 3011 4046
imp 961 4047
all 4048
all 4049
spec 3435 1576 3436
spec 4050 57 4051
spec 4044 909 4052
spec 4039 20 4053
mp 917 4054 1025
mp 2996 4055 3051
mp 4006 4035 4056
mp 3972 4004 4057
= 21 3969
= 345 0
= 805 2528
imp 4060 4061
imp 2526 4062
= 365 0
= 830 11
imp 4064 4065
imp 2532 4066
all 4067
spec 2544 21 2545
spec 4068 1926 4069
spec 4063 3969 4070
mp 2147 4071 2297
+ 1579 2552
+ 1578 2551
= 4074 3968
+ 1589 2559
= 4076 3973
+ 1594 2563
= 4078 3976
imp 4077 4079
imp 1286 4080
+ 1603 2570
= 4082 8
+ 1608 2574
= 4084 1314
imp 4083 4085
imp 1286 4086
all 4087
+ 1618 2582
= 4089 8
+ 1623 2586
= 4091 372
imp 4090 4092
imp 1319 4093
all 4094
all 4095
spec 1645 2551 1646
spec 4096 1 4097
spec 4088 3968 4098
spec 4081 0 4099
mp 1286 4100 1365
+ 1577 2550
= 4102 1577
+ 1588 2558
= 4104 1588
+ 1656 2616
= 4106 4009
imp 4105 4107
imp 917 4108
+ 1602 2569
= 4110 8
+ 1664 2624
= 4112 956
imp 4111 4113
imp 917 4114
all 4115
+ 1617 2581
= 4117 8
+ 1673 2633
= 4119 372
imp 4118 4120
imp 961 4121
all 4122
all 4123
+ 1683 990
= 4125 372
imp 1682 4126
imp 961 4127
all 4128
all 4129
all 4130
spec 1006 1577 1019
spec 4131 2550 4132
spec 4124 57 4133
spec 4116 1577 4134
spec 4109 8 4135
mp 917 4136 1025
+ 1576 1576
= 4138 1576
+ 1587 1587
= 4140 1587
+ 1701 2661
= 4142 1701
imp 4141 4143
imp 1030 4144
+ 1601 1601
= 4146 8
+ 1709 2668
= 4148 956
imp 4147 4149
imp 1030 4150
all 4151
+ 1616 1616
= 4153 8
+ 1718 2676
= 4155 372
imp 4154 4156
imp 1049 4157
all 4158
all 4159
spec 1735 1576 1736
spec 4160 57 4161
spec 4152 1576 4162
spec 4145 20 4163
mp 1030 4164 1098
+ 1746 1746
= 4166 1746
imp 2700 4167
imp 1286 4168
+ 1753 1753
= 4170 1314
imp 2706 4171
imp 1286 4172
all 4173
+ 1761 1761
= 4175 372
imp 2713 4176
imp 1319 4177
all 4178
all 4179
spec 1777 1575 1778
spec 4180 1 4181
spec 4174 1575 4182
spec 4169 113 4183
mp 1286 4184 1365
mp 2698 4185 2760
mp 4139 4165 4186
mp 4103 4137 4187
mp 4075 4101 4188
= 345 1824
imp 281 4190
imp 1822 4191
= 365 11
imp 632 4193
imp 625 4194
all 4195
spec 1839 8 1840
spec 4196 1579 4197
spec 4192 2552 4198
mp 1820 4199 1919
mp 2766 4200 2835
subst 4060 4073 3969 4189 4201
mp 4059 4072 4202
subst 3967 3970 3759 4058 4203
mp 3944 3966 4204
mp 1819 4205 2299
subst 3756 3760 3528 3943 4206
mp 3733 3755 4207
mp 2765 4208 2899
subst 3511 3529 904 3732 4209
mp 3510 3524 4210
subst 3348 3349 3105 3509 4211
spec 353 816 687
subst 3345 3346 3105 4212 4213
mp 3321 3344 4214
mp 3055 4215 3095
subst 887 3106 897 3320 4216
subst 887 897 878 3104 4217
mp 884 885 4218
intro 4219
mp 829 882 4220
+ 819 0
= 4222 806
imp 4223 95
all 4224
imp 4225 95
+ 839 0
= 4227 832
imp 4228 95
all 4229
imp 4230 95
+ 832 8
= 845 4232
imp 4233 95
all 4234
imp 4235 95
imp 178 4236
imp 4231 4237
+ 1260 0
= 4239 859
imp 4240 95
all 4241
imp 4242 95
+ 1262 0
+ 859 8
= 4244 4245
imp 4246 95
all 4247
imp 4248 95
imp 109 4249
imp 4243 4250
all 4251
+ 362 564
s 588
+ 4253 4254
+ 4255 0
= 4256 113
imp 4257 95
all 4258
imp 4259 95
+ 4255 20
+ 4261 0
= 4262 136
imp 4263 95
all 4264
imp 4265 95
imp 109 4266
imp 4260 4267
all 4268
all 4269
spec 145 877 687
spec 4270 815 4271
spec 4252 185 4272
spec 4238 113 4273
+ 818 0
= 4275 805
imp 4276 95
all 4277
imp 4278 95
+ 836 0
= 4280 830
imp 4281 95
all 4282
imp 4283 95
+ 838 0
= 4285 8
imp 4286 95
all 4287
imp 4288 95
+ 830 8
= 4227 4290
imp 4291 95
all 4292
imp 4293 95
imp 4289 4294
imp 4284 4295
+ 1257 0
= 4297 857
imp 4298 95
all 4299
imp 4300 95
+ 1564 0
+ 857 8
= 4302 4303
imp 4304 95
all 4305
imp 4306 95
imp 109 4307
imp 4301 4308
all 4309
+ 4253 0
= 4311 113
imp 4312 95
all 4313
imp 4314 95
+ 4253 20
+ 4316 0
= 4317 136
imp 4318 95
all 4319
imp 4320 95
imp 109 4321
imp 4315 4322
all 4323
all 4324
spec 145 874 687
spec 4325 814 4326
spec 4310 876 4327
spec 4296 766 4328
+ 768 0
= 4330 345
imp 4331 95
all 4332
imp 4333 95
= 129 57
imp 4335 95
all 4336
imp 4337 95
+ 831 0
= 4339 8
imp 4340 95
all 4341
imp 4342 95
= 4280 2909
imp 4344 95
all 4345
imp 4346 95
imp 4343 4347
imp 4338 4348
= 644 57
imp 4350 95
all 4351
imp 4352 95
+ 1834 0
= 4354 2909
imp 4355 95
all 4356
imp 4357 95
imp 109 4358
imp 4353 4359
all 4360
= 639 113
imp 4362 95
all 4363
imp 4364 95
+ 362 20
+ 4366 0
= 4367 136
imp 4368 95
all 4369
imp 4370 95
imp 109 4371
imp 4365 4372
all 4373
all 4374
spec 145 20 687
spec 4375 57 4376
spec 4361 766 4377
spec 4349 21 4378
mp 656 4379 687
= 766 21
imp 1823 4343
spec 111 766 687
spec 4382 21 4383
= 0 345
refl 21
law 4386
subst 4385 21 766 687 4387
mp 4381 4384 4388
mp 4334 4380 4389
mp 4279 4329 4390
mp 772 4391 687
mp 4226 4274 4392
mp 449 4393 687
mp 825 4221 4394
mp 813 817 4395
intro 4396
mp 802 804 4397
mp 788 801 4398
= 236 8
imp 4400 95
all 4401
imp 4402 95
imp 4403 95
= 547 8
imp 4405 95
all 4406
imp 4407 95
imp 4408 95
imp 4409 796
spec 343 113 687
spec 4410 0 4411
s 2789
+ 4413 0
= 4414 2789
imp 4415 95
all 4416
imp 4417 95
spec 173 5 687
+ 8 235
+ 4420 0
= 4421 2789
imp 4422 95
all 4423
imp 4424 95
= 4414 4420
imp 4426 95
all 4427
imp 4428 95
s 1846
+ 4430 0
+ 20 238
= 4431 4432
imp 4433 95
all 4434
imp 4435 95
+ 4432 0
= 4437 8
imp 4438 95
all 4439
imp 4440 95
= 4431 8
imp 4442 95
all 4443
imp 4444 95
imp 4441 4445
imp 4436 4446
s 1799
+ 4448 0
= 4449 20
imp 4450 95
all 4451
imp 4452 95
= 4449 8
imp 4454 95
all 4455
imp 4456 95
imp 109 4457
imp 4453 4458
all 4459
+ 0 258
s 5
spec 126 4462 687
spec 4460 4461 4463
spec 4447 5 4464
+ 4462 113
= 4466 4461
spec 4427 113 687
+ 4413 128
= 4469 0
+ 905 1279
+ 61 4471
= 0 4420
= 4420 0
+ 54 4471
+ 2912 4475
+ 2911 4471
= 4477 4471
+ 355 1292
+ 2916 4479
= 4480 4479
+ 54 4479
+ 2919 4482
+ 61 4479
= 4483 4484
imp 4481 4485
imp 1030 4486
+ 906 1307
+ 2924 4488
= 4489 8
+ 54 4488
+ 2927 4491
= 4492 956
imp 4490 4493
imp 1030 4494
all 4495
+ 907 1325
+ 2933 4497
= 4498 8
+ 54 4497
+ 2936 4500
= 4501 372
imp 4499 4502
imp 1049 4503
all 4504
all 4505
+ 923 2594
+ 4507 113
= 4508 8
+ 61 4507
+ 4510 1063
= 4511 372
imp 4509 4512
imp 1049 4513
all 4514
all 4515
all 4516
spec 1079 2911 1092
spec 4517 4471 4518
spec 4506 57 4519
spec 4496 4471 4520
spec 4487 0 4521
mp 1030 4522 1098
+ 2550 1279
= 4524 1279
+ 2558 1292
= 4526 1292
+ 54 1292
+ 2960 4528
= 4529 4528
imp 4527 4530
imp 1286 4531
+ 2569 1307
= 4533 8
+ 54 1307
+ 2967 4535
= 4536 1314
imp 4534 4537
imp 1286 4538
all 4539
+ 2581 1325
= 4541 8
+ 54 1325
+ 2975 4543
= 4544 372
imp 4542 4545
imp 1319 4546
all 4547
all 4548
+ 54 2594
+ 4550 1063
= 4551 372
imp 2642 4552
imp 1319 4553
all 4554
all 4555
all 4556
spec 1358 2550 1359
spec 4557 1279 4558
spec 4549 1 4559
spec 4540 1279 4560
spec 4532 8 4561
mp 1286 4562 1365
+ 1576 1278
= 4564 1278
+ 1587 1291
= 4566 1291
+ 2661 1417
= 4568 1417
imp 4567 4569
imp 1286 4570
+ 1601 1306
= 4572 8
+ 2668 1425
= 4574 1314
imp 4573 4575
imp 1286 4576
all 4577
+ 1616 1324
= 4579 8
+ 2676 1434
= 4581 372
imp 4580 4582
imp 1319 4583
all 4584
all 4585
spec 2690 1278 2691
spec 4586 1 4587
spec 4578 1278 4588
spec 4571 20 4589
mp 1286 4590 1365
+ 1575 908
= 4592 908
+ 1586 924
= 4594 924
+ 1746 1462
= 4596 1462
imp 4595 4597
imp 917 4598
+ 1600 947
= 4600 8
+ 1753 1470
= 4602 956
imp 4601 4603
imp 917 4604
all 4605
+ 1615 968
= 4607 8
+ 1761 1479
= 4609 372
imp 4608 4610
imp 961 4611
all 4612
all 4613
spec 2726 908 2727
spec 4614 57 4615
spec 4606 908 4616
spec 4599 113 4617
mp 917 4618 1025
+ 1784 1195
= 4620 1195
imp 917 4621
imp 1286 4622
= 4620 1314
imp 1789 4624
imp 1286 4625
all 4626
= 4620 372
imp 1789 4628
imp 1319 4629
all 4630
all 4631
spec 2753 57 2754
spec 4632 1 4633
spec 4627 57 4634
spec 4623 128 4635
mp 1286 4636 1365
mp 917 4637 1025
mp 4593 4619 4638
mp 4565 4591 4639
mp 4525 4563 4640
mp 4478 4523 4641
= 258 4475
= 8 3063
= 235 0
+ 3063 0
= 4420 4646
imp 4645 4647
imp 4644 4648
= 238 0
= 4432 11
imp 4650 4651
imp 40 4652
all 4653
spec 351 0 687
spec 350 258 4655
spec 4654 2912 4656
spec 4649 4475 4657
mp 3055 4658 3095
+ 57 128
= 4660 0
+ 1926 2554
+ 911 2553
= 4663 4471
+ 927 2560
= 4665 4479
+ 1937 2564
= 4667 4482
imp 4666 4668
imp 1286 4669
+ 950 2571
= 4671 8
+ 1949 2575
= 4673 1314
imp 4672 4674
imp 1286 4675
all 4676
+ 971 2583
= 4678 8
+ 1962 2587
= 4680 372
imp 4679 4681
imp 1319 4682
all 4683
all 4684
spec 2359 2553 2360
spec 4685 1 4686
spec 4677 4471 4687
spec 4670 0 4688
mp 1286 4689 1365
+ 1034 2617
= 4691 4528
imp 2369 4692
imp 1286 4693
+ 1043 2625
= 4695 1314
imp 2376 4696
imp 1286 4697
all 4698
+ 1053 2634
= 4700 372
imp 2384 4701
imp 1319 4702
all 4703
all 4704
spec 2988 2307 2989
spec 4705 1 4706
spec 4699 1279 4707
spec 4694 8 4708
mp 1286 4709 1365
mp 2367 4710 2521
mp 4664 4690 4711
= 4660 2528
imp 797 4713
imp 2526 4714
= 1080 11
imp 2773 4716
imp 2532 4717
all 4718
spec 2544 113 2545
spec 4719 1926 4720
spec 4715 2554 4721
mp 2147 4722 2297
mp 2765 4723 2899
subst 4661 4662 4475 4712 4724
spec 353 113 687
subst 4645 1519 4475 4725 4726
mp 4643 4659 4727
subst 4474 4476 4472 4642 4728
refl 4461
law 4730
subst 4473 4461 4472 4729 4731
+ 912 2554
+ 935 2564
= 4734 4484
imp 4666 4735
imp 1030 4736
+ 954 2575
= 4738 956
imp 4672 4739
imp 1030 4740
all 4741
+ 975 2587
= 4743 372
imp 4679 4744
imp 1049 4745
all 4746
all 4747
+ 61 2349
+ 4749 1063
= 4750 372
imp 2351 4751
imp 1049 4752
all 4753
all 4754
all 4755
spec 1079 911 1092
spec 4756 2553 4757
spec 4748 57 4758
spec 4742 4471 4759
spec 4737 0 4760
mp 1030 4761 1098
mp 4664 4762 4711
= 4462 912
+ 888 927
= 4413 4765
+ 4765 0
= 4469 4767
imp 797 4768
imp 4766 4769
= 4430 8
+ 4430 237
= 4772 11
imp 2773 4773
imp 4771 4774
all 4775
= 4448 8
+ 4448 20
= 4778 11
imp 281 4779
imp 4777 4780
all 4781
all 4782
spec 351 4462 687
spec 4783 113 4784
spec 4776 912 4785
spec 4770 2554 4786
= 4413 0
+ 57 5
+ 57 2789
= 4790 0
= 5 2912
= 2789 0
= 4790 2528
imp 4793 4794
imp 2526 4795
= 1846 0
+ 57 1846
= 4798 11
imp 4797 4799
imp 2532 4800
all 4801
spec 2544 5 2545
spec 4802 1926 4803
spec 4796 2912 4804
mp 2147 4805 2297
+ 54 2911
+ 4807 2912
+ 2911 2911
= 4809 2911
+ 2916 2916
= 4811 2916
+ 54 2916
+ 4813 2919
= 4814 2919
imp 4812 4815
imp 917 4816
+ 2924 2924
= 4818 8
+ 54 2924
+ 4820 2927
= 4821 956
imp 4819 4822
imp 917 4823
all 4824
+ 2933 2933
= 4826 8
+ 54 2933
+ 4828 2936
= 4829 372
imp 4827 4830
imp 961 4831
all 4832
all 4833
+ 54 4507
+ 4835 990
= 4836 372
imp 4509 4837
imp 961 4838
all 4839
all 4840
all 4841
spec 1006 2911 1019
spec 4842 2911 4843
spec 4834 57 4844
spec 4825 2911 4845
spec 4817 0 4846
mp 917 4847 1025
+ 2550 2550
= 4849 2550
+ 2558 2558
= 4851 2558
+ 2960 2960
= 4853 2960
imp 4852 4854
imp 1286 4855
+ 2569 2569
= 4857 8
+ 2967 2967
= 4859 1314
imp 4858 4860
imp 1286 4861
all 4862
+ 2581 2581
= 4864 8
+ 2975 2975
= 4866 372
imp 4865 4867
imp 1319 4868
all 4869
all 4870
spec 4557 2550 4558
spec 4871 1 4872
spec 4863 2550 4873
spec 4856 8 4874
mp 1286 4875 1365
+ 2661 2661
= 4877 2661
imp 4141 4878
imp 1286 4879
+ 2668 2668
= 4881 1314
imp 4147 4882
imp 1286 4883
all 4884
+ 2676 2676
= 4886 372
imp 4154 4887
imp 1319 4888
all 4889
all 4890
spec 2690 1576 2691
spec 4891 1 4892
spec 4885 1576 4893
spec 4880 20 4894
mp 1286 4895 1365
mp 4139 4896 4186
mp 4850 4876 4897
mp 4810 4848 4898
= 1 4807
+ 905 2916
= 1 4901
+ 4901 0
= 2789 4903
imp 105 4904
imp 4902 4905
= 1 8
= 1846 11
imp 281 4908
imp 4907 4909
all 4910
all 4911
spec 351 1 687
spec 4912 0 4913
spec 4911 4807 4914
spec 4906 2912 4915
= 1 2911
= 1 0
= 1 2245
imp 4918 4919
spec 359 1 2248
spec 4920 2911 4921
= 1 2550
= 1 356
imp 4918 4924
spec 2257 1 2258
spec 4925 2550 4926
= 1 1576
= 1 2254
imp 4918 4929
spec 2267 1 2268
spec 4930 1576 4931
= 1 1575
= 1 2264
imp 4918 4934
spec 2277 1 2278
spec 4935 1575 4936
= 1 1
= 1 2274
imp 4918 4939
spec 2287 1 2288
spec 4940 1 4941
refl 1
law 4943
mp 4938 4942 4944
mp 4933 4937 4945
mp 4928 4932 4946
mp 4923 4927 4947
mp 4917 4922 4948
mp 4900 4916 4949
mp 3055 4950 3095
subst 4793 4808 2912 4899 4951
mp 4792 4806 4952
subst 4791 2913 912 3054 4953
spec 353 5 687
subst 4788 4789 912 4954 4955
mp 4764 4787 4956
mp 2765 4957 2899
subst 4470 4733 4472 4763 4958
subst 4470 4472 4461 4732 4959
mp 4467 4468 4960
intro 4961
mp 4429 4465 4962
= 28 1
imp 4964 95
all 4965
imp 4966 95
= 4437 2789
imp 4968 95
all 4969
imp 4970 95
imp 4408 4971
imp 4967 4972
= 114 1
imp 4974 95
all 4975
imp 4976 95
+ 345 0
= 4978 2789
imp 4979 95
all 4980
imp 4981 95
imp 109 4982
imp 4977 4983
all 4984
spec 145 0 687
spec 144 1 4986
spec 4985 258 4987
spec 4973 0 4988
mp 664 4989 687
mp 4403 4990 687
mp 4425 4963 4991
mp 4418 4419 4992
intro 4993
mp 4404 4412 4994
mp 784 4399 4995
intro 4996
intro 4997
intro 4998
intro 4999
gen 5000
gen 5001
gen 5002
gen 5003
gen 5004
spec 780 563 5005
spec 765 539 5006
spec 748 362 5007
spec 731 237 5008
spec 709 113 5009
mp 638 5010 687
mp 652 5011 687
mp 565 5012 687
mp 674 5013 687
intro 5014
+ 700 0
= 5016 8
imp 5017 95
all 5018
imp 5019 95
imp 5020 95
= 10 700
imp 5022 95
all 5023
imp 5024 95
imp 5021 5025
spec 233 564 687
spec 5026 588 5027
mp 689 5028 687
mp 674 5015 5029
mp 679 687 5030
intro 5031
= 710 362
imp 5033 95
all 5034
imp 5035 95
= 539 57
= 563 128
imp 2773 5038
imp 583 5039
imp 5037 5040
imp 695 5041
imp 5036 5042
+ 699 0
= 5044 539
imp 5045 95
all 5046
imp 5047 95
+ 563 539
= 5049 700
= 563 57
= 5016 696
= 362 0
= 533 8
imp 5053 5054
imp 5052 5055
imp 5051 5056
imp 5050 5057
imp 5048 5058
all 5059
+ 720 0
= 5061 113
imp 5062 95
all 5063
imp 5064 95
+ 533 563
= 5066 721
= 533 57
+ 721 0
+ 563 699
= 5069 5070
= 699 8
imp 281 5072
imp 5071 5073
imp 5068 5074
imp 5067 5075
imp 5065 5076
all 5077
all 5078
+ 736 0
= 5080 113
imp 5081 95
all 5082
imp 5083 95
+ 699 113
= 5085 737
= 699 57
+ 737 0
+ 113 720
= 5088 5089
= 720 8
imp 281 5091
imp 5090 5092
imp 5087 5093
imp 5086 5094
imp 5084 5095
all 5096
all 5097
all 5098
+ 753 0
= 5100 113
imp 5101 95
all 5102
imp 5103 95
= 365 754
= 128 57
+ 754 0
+ 113 736
= 5107 5108
= 736 8
imp 281 5110
imp 5109 5111
imp 5106 5112
imp 5105 5113
imp 5104 5114
all 5115
all 5116
all 5117
all 5118
v n14
+ 5120 57
= 365 5121
+ 5121 0
= 5123 837
imp 281 1833
imp 5124 5125
imp 5106 5126
imp 5122 5127
imp 4365 5128
all 5129
all 5130
all 5131
all 5132
all 5133
= 365 831
= 4339 837
imp 5136 5125
imp 5106 5137
imp 5135 5138
imp 4365 5139
all 5140
all 5141
all 5142
all 5143
all 5144
all 5145
= 28 362
imp 5147 95
all 5148
imp 5149 95
= 639 20
imp 5151 95
all 5152
imp 5153 95
= 558 8
imp 5155 95
all 5156
imp 5157 95
= 11 539
imp 5159 95
all 5160
imp 5161 95
imp 5162 5053
imp 5158 5163
spec 206 237 687
spec 5164 8 5165
= 161 362
imp 5167 95
all 5168
imp 5169 95
imp 5170 95
= 259 8
imp 5172 95
all 5173
imp 5174 95
imp 5175 95
imp 5176 510
spec 343 8 687
spec 5177 237 5178
+ 113 858
+ 5180 237
+ 5181 1258
+ 5182 8
s 5183
+ 5184 0
= 5185 5183
imp 5186 95
all 5187
imp 5188 95
+ 20 831
+ 5190 128
+ 5191 837
+ 5192 0
spec 173 5193 687
+ 362 856
+ 5195 57
+ 858 8
+ 5196 5197
+ 5198 113
+ 5199 0
= 5200 5183
imp 5201 95
all 5202
imp 5203 95
= 5185 5199
imp 5205 95
all 5206
imp 5207 95
+ 128 564
+ 5209 362
+ 5210 588
+ 5211 20
s 5212
+ 5213 0
+ 539 363
+ 5215 57
+ 5216 578
+ 5217 128
= 5214 5218
imp 5219 95
all 5220
imp 5221 95
+ 5218 0
= 5223 8
imp 5224 95
all 5225
imp 5226 95
= 5214 8
imp 5228 95
all 5229
imp 5230 95
imp 5227 5231
imp 5222 5232
+ 237 534
+ 5234 539
+ 5235 582
+ 5236 113
s 5237
+ 5238 0
= 5239 20
imp 5240 95
all 5241
imp 5242 95
= 5239 8
imp 5244 95
all 5245
imp 5246 95
imp 109 5247
imp 5243 5248
all 5249
+ 237 365
+ 5251 57
+ 5252 4339
+ 5253 20
s 5193
spec 126 5255 687
spec 5250 5254 5256
spec 5233 5193 5257
+ 5255 1
= 5259 5254
spec 5206 1 687
+ 5184 1
= 5262 0
+ 889 945
+ 905 5264
+ 61 5265
= 0 5199
= 5199 0
+ 355 945
+ 905 5269
+ 61 5270
+ 889 2924
+ 905 5272
+ 54 5273
+ 5271 5274
+ 5270 5273
= 5276 5265
+ 906 966
+ 355 5278
+ 890 2933
+ 355 5280
+ 5279 5281
+ 890 966
+ 355 5283
= 5282 5284
+ 61 5279
+ 54 5281
+ 5286 5287
+ 61 5284
= 5288 5289
imp 5285 5290
imp 1030 5291
+ 907 986
+ 906 5293
+ 891 4507
+ 906 5295
+ 5294 5296
= 5297 8
+ 61 5294
+ 54 5296
+ 5299 5300
= 5301 956
imp 5298 5302
imp 1030 5303
all 5304
* 57 533
+ 5306 609
+ 982 5307
+ 962 5308
+ 941 5309
+ 923 5310
+ 907 5311
* 1 533
+ 5313 1
+ 1631 5314
+ 967 5315
+ 946 5316
+ 918 5317
+ 907 5318
+ 5312 5319
= 5320 8
+ 61 5312
+ 54 5319
+ 5322 5323
= 5324 372
imp 5321 5325
imp 1049 5326
all 5327
all 5328
* 57 699
+ 5330 609
+ 5306 5331
+ 982 5332
+ 962 5333
+ 946 5334
+ 923 5335
+ 5336 113
= 5337 8
+ 61 5336
+ 5339 1063
= 5340 372
imp 5338 5341
imp 1049 5342
all 5343
all 5344
all 5345
spec 1079 5270 1092
spec 5346 5273 5347
spec 5329 57 5348
spec 5305 5265 5349
spec 5292 0 5350
mp 1030 5351 1098
+ 5269 5272
= 5353 5264
+ 5278 5280
= 5355 5283
+ 54 5278
+ 54 5280
+ 5357 5358
+ 54 5283
= 5359 5360
imp 5356 5361
imp 1286 5362
+ 5293 5295
= 5364 8
+ 54 5293
+ 54 5295
+ 5366 5367
= 5368 1314
imp 5365 5369
imp 1286 5370
all 5371
+ 5311 5318
= 5373 8
+ 54 5311
+ 54 5318
+ 5375 5376
= 5377 372
imp 5374 5378
imp 1319 5379
all 5380
all 5381
+ 5335 113
= 5383 8
+ 54 5335
+ 5385 1063
= 5386 372
imp 5384 5387
imp 1319 5388
all 5389
all 5390
all 5391
spec 1358 5269 1359
spec 5392 5272 5393
spec 5382 1 5394
spec 5372 5264 5395
spec 5363 8 5396
mp 1286 5397 1365
+ 945 2924
= 5399 945
+ 966 2933
= 5401 966
+ 974 2936
+ 61 966
= 5403 5404
imp 5402 5405
imp 917 5406
+ 986 4507
= 5408 8
+ 989 4510
= 5410 956
imp 5409 5411
imp 917 5412
all 5413
+ 5310 5317
= 5415 8
+ 54 5310
+ 61 5317
+ 5417 5418
= 5419 372
imp 5416 5420
imp 961 5421
all 5422
all 5423
+ 5334 113
= 5425 8
+ 54 5334
+ 5427 990
= 5428 372
imp 5426 5429
imp 961 5430
all 5431
all 5432
all 5433
spec 1006 945 1019
spec 5434 2924 5435
spec 5424 57 5436
spec 5414 945 5437
spec 5407 20 5438
mp 917 5439 1025
+ 944 2569
= 5441 944
+ 965 2581
= 5443 965
+ 1052 2975
= 5445 1052
imp 5444 5446
imp 1030 5447
+ 985 2594
= 5449 8
+ 1062 4550
= 5451 956
imp 5450 5452
imp 1030 5453
all 5454
+ 5309 5316
= 5456 8
+ 61 5309
+ 54 5316
+ 5458 5459
= 5460 372
imp 5457 5461
imp 1049 5462
all 5463
all 5464
+ 5333 113
= 5466 8
+ 61 5333
+ 5468 1063
= 5469 372
imp 5467 5470
imp 1049 5471
all 5472
all 5473
all 5474
spec 1079 944 1092
spec 5475 2569 5476
spec 5465 57 5477
spec 5455 944 5478
spec 5448 113 5479
mp 1030 5480 1098
+ 943 1601
= 5482 943
+ 964 1616
= 5484 964
+ 1122 2676
= 5486 1122
imp 5485 5487
imp 1030 5488
+ 984 1633
= 5490 8
+ 1132 2683
= 5492 956
imp 5491 5493
imp 1030 5494
all 5495
+ 5308 5315
= 5497 8
+ 61 5308
+ 54 5315
+ 5499 5500
= 5501 372
imp 5498 5502
imp 1049 5503
all 5504
all 5505
+ 5332 113
= 5507 8
+ 61 5332
+ 5509 1063
= 5510 372
imp 5508 5511
imp 1049 5512
all 5513
all 5514
all 5515
spec 1079 943 1092
spec 5516 1601 5517
spec 5506 57 5518
spec 5496 943 5519
spec 5489 128 5520
mp 1030 5521 1098
= 3677 942
= 3685 963
+ 1168 1761
= 5525 1168
imp 5524 5526
imp 1030 5527
+ 983 1632
= 5529 8
+ 1178 1770
= 5531 956
imp 5530 5532
imp 1030 5533
all 5534
+ 5307 5314
= 5536 8
+ 61 5307
+ 54 5314
+ 5538 5539
= 5540 372
imp 5537 5541
imp 1049 5542
all 5543
all 5544
+ 5331 113
= 5546 8
+ 61 5331
+ 5548 1063
= 5549 372
imp 5547 5550
imp 1049 5551
all 5552
all 5553
all 5554
spec 1079 942 1092
spec 5555 1600 5556
spec 5545 57 5557
spec 5535 942 5558
spec 5528 237 5559
mp 1030 5560 1098
spec 3712 362 3725
mp 1030 5562 1098
mp 3708 5563 1230
mp 5523 5561 5564
mp 5483 5522 5565
mp 5442 5481 5566
mp 5400 5440 5567
mp 5354 5398 5568
mp 5277 5352 5569
= 20 5274
= 5253 5271
+ 888 5279
= 5198 5573
+ 5573 0
= 5199 5575
imp 632 5576
imp 5574 5577
= 5217 8
= 5218 11
imp 797 5580
imp 5579 5581
all 5582
+ 563 694
+ 5584 57
+ 534 113
+ 5585 5586
= 5587 8
+ 5587 20
= 5589 11
imp 281 5590
imp 5588 5591
all 5592
all 5593
spec 351 5253 687
spec 5594 20 5595
spec 5583 5271 5596
spec 5578 5274 5597
= 5198 0
+ 891 1306
+ 890 5600
+ 355 5601
+ 905 5602
+ 54 5603
+ 355 1605
+ 905 5605
+ 61 5606
+ 5604 5607
+ 5603 5606
= 5609 5270
+ 918 1324
+ 891 5611
+ 906 5612
+ 355 5613
+ 906 1620
+ 355 5615
+ 5614 5616
= 5617 5279
+ 54 5614
+ 61 5616
+ 5619 5620
= 5621 5286
imp 5618 5622
imp 917 5623
+ 962 2346
+ 941 5625
+ 918 5626
+ 907 5627
+ 906 5628
+ 946 1338
+ 923 5630
+ 907 5631
+ 906 5632
+ 5629 5633
= 5634 8
+ 54 5629
+ 61 5633
+ 5636 5637
= 5638 956
imp 5635 5639
imp 917 5640
all 5641
+ 5313 57
+ 982 5643
+ 962 5644
+ 941 5645
+ 923 5646
+ 907 5647
+ 5306 57
+ 1631 5649
+ 967 5650
+ 946 5651
+ 923 5652
+ 907 5653
+ 5648 5654
= 5655 8
+ 54 5648
+ 61 5654
+ 5657 5658
= 5659 372
imp 5656 5660
imp 961 5661
all 5662
all 5663
* 1 699
+ 5665 57
+ 5306 5666
+ 982 5667
+ 962 5668
+ 946 5669
+ 923 5670
+ 5671 113
= 5672 8
+ 54 5671
+ 5674 990
= 5675 372
imp 5673 5676
imp 961 5677
all 5678
all 5679
all 5680
spec 1006 5603 1019
spec 5681 5606 5682
spec 5664 57 5683
spec 5642 5270 5684
spec 5624 0 5685
mp 917 5686 1025
+ 5602 5605
= 5688 5269
+ 5613 5615
= 5690 5278
+ 54 5613
+ 54 5615
+ 5692 5693
= 5694 5357
imp 5691 5695
imp 1286 5696
+ 5628 5632
= 5698 8
+ 54 5628
+ 54 5632
+ 5700 5701
= 5702 1314
imp 5699 5703
imp 1286 5704
all 5705
+ 5647 5653
= 5707 8
+ 54 5647
+ 54 5653
+ 5709 5710
= 5711 372
imp 5708 5712
imp 1319 5713
all 5714
all 5715
+ 5670 113
= 5717 8
+ 54 5670
+ 5719 1063
= 5720 372
imp 5718 5721
imp 1319 5722
all 5723
all 5724
all 5725
spec 1358 5602 1359
spec 5726 5605 5727
spec 5716 1 5728
spec 5706 5269 5729
spec 5697 8 5730
mp 1286 5731 1365
+ 5601 1605
= 5733 945
+ 5612 1620
= 5735 966
+ 54 5612
+ 5737 1624
= 5738 974
imp 5736 5739
imp 1286 5740
+ 5627 5631
= 5742 8
+ 54 5627
+ 54 5631
+ 5744 5745
= 5746 1314
imp 5743 5747
imp 1286 5748
all 5749
+ 5646 5652
= 5751 8
+ 54 5646
+ 54 5652
+ 5753 5754
= 5755 372
imp 5752 5756
imp 1319 5757
all 5758
all 5759
+ 5669 113
= 5761 8
+ 54 5669
+ 5763 1063
= 5764 372
imp 5762 5765
imp 1319 5766
all 5767
all 5768
all 5769
spec 1358 5601 1359
spec 5770 1605 5771
spec 5760 1 5772
spec 5750 945 5773
spec 5741 20 5774
mp 1286 5775 1365
+ 5600 1604
= 5777 944
+ 5611 1619
= 5779 965
+ 61 5611
+ 5781 1674
= 5782 1052
imp 5780 5783
imp 1030 5784
+ 5626 5630
= 5786 8
+ 61 5626
+ 54 5630
+ 5788 5789
= 5790 956
imp 5787 5791
imp 1030 5792
all 5793
+ 5645 5651
= 5795 8
+ 61 5645
+ 54 5651
+ 5797 5798
= 5799 372
imp 5796 5800
imp 1049 5801
all 5802
all 5803
+ 5668 113
= 5805 8
+ 61 5668
+ 5807 1063
= 5808 372
imp 5806 5809
imp 1049 5810
all 5811
all 5812
all 5813
spec 1079 5600 1092
spec 5814 1604 5815
spec 5804 57 5816
spec 5794 944 5817
spec 5785 113 5818
mp 1030 5819 1098
+ 1306 1303
= 5821 943
+ 1324 1321
= 5823 964
+ 61 1324
+ 5825 1719
= 5826 1122
imp 5824 5827
imp 1030 5828
+ 5625 1338
= 5830 8
+ 61 5625
+ 54 1338
+ 5832 5833
= 5834 956
imp 5831 5835
imp 1030 5836
all 5837
+ 5644 5650
= 5839 8
+ 61 5644
+ 54 5650
+ 5841 5842
= 5843 372
imp 5840 5844
imp 1049 5845
all 5846
all 5847
+ 5667 113
= 5849 8
+ 61 5667
+ 5851 1063
= 5852 372
imp 5850 5853
imp 1049 5854
all 5855
all 5856
all 5857
spec 1079 1306 1092
spec 5858 1303 5859
spec 5848 57 5860
spec 5838 943 5861
spec 5829 128 5862
mp 1030 5863 1098
= 3901 942
= 3908 963
+ 1479 1478
= 5867 1168
imp 5866 5868
imp 1030 5869
+ 2346 1337
= 5871 8
+ 61 2346
+ 5873 1488
= 5874 956
imp 5872 5875
imp 1030 5876
all 5877
+ 5643 5649
= 5879 8
+ 61 5643
+ 54 5649
+ 5881 5882
= 5883 372
imp 5880 5884
imp 1049 5885
all 5886
all 5887
+ 5666 113
= 5889 8
+ 61 5666
+ 5891 1063
= 5892 372
imp 5890 5893
imp 1049 5894
all 5895
all 5896
all 5897
spec 1079 947 1092
spec 5898 1302 5899
spec 5888 57 5900
spec 5878 942 5901
spec 5870 237 5902
mp 1030 5903 1098
spec 3924 362 3936
mp 917 5905 1025
mp 1503 5906 1542
mp 5865 5904 5907
mp 5822 5864 5908
mp 5778 5820 5909
mp 5734 5776 5910
mp 5689 5732 5911
mp 5610 5687 5912
= 4339 5607
= 5252 5604
+ 905 5614
= 5196 5916
= 5197 0
+ 5916 0
= 5198 5919
imp 5918 5920
imp 5917 5921
= 5216 8
= 578 0
= 5217 11
imp 5924 5925
imp 5923 5926
all 5927
= 5585 8
+ 5585 20
= 5930 11
imp 281 5931
imp 5929 5932
all 5933
all 5934
spec 351 5252 687
spec 5935 4339 5936
spec 5928 5604 5937
spec 5922 5607 5938
= 5196 0
+ 891 2323
+ 890 5941
+ 355 5942
+ 905 5943
+ 54 5944
+ 355 950
+ 905 5946
+ 54 5947
+ 5945 5948
+ 5944 5947
= 5950 5603
+ 918 2334
+ 891 5952
+ 906 5953
+ 355 5954
+ 906 971
+ 355 5956
+ 5955 5957
= 5958 5614
+ 54 5955
+ 54 5957
+ 5960 5961
= 5962 5619
imp 5959 5963
imp 1286 5964
+ 962 1632
+ 941 5966
+ 918 5967
+ 907 5968
+ 906 5969
+ 907 2349
+ 906 5971
+ 5970 5972
= 5973 8
+ 54 5970
+ 54 5972
+ 5975 5976
= 5977 1314
imp 5974 5978
imp 1286 5979
all 5980
+ 982 5314
+ 962 5982
+ 941 5983
+ 923 5984
+ 907 5985
+ 1631 5643
+ 967 5987
+ 946 5988
+ 923 5989
+ 907 5990
+ 5986 5991
= 5992 8
+ 54 5986
+ 54 5991
+ 5994 5995
= 5996 372
imp 5993 5997
imp 1319 5998
all 5999
all 6000
+ 5665 1
+ 5306 6002
+ 982 6003
+ 962 6004
+ 946 6005
+ 923 6006
+ 6007 113
= 6008 8
+ 54 6007
+ 6010 1063
= 6011 372
imp 6009 6012
imp 1319 6013
all 6014
all 6015
all 6016
spec 1358 5944 1359
spec 6017 5947 6018
spec 6001 1 6019
spec 5981 5603 6020
spec 5965 0 6021
mp 1286 6022 1365
+ 5943 5946
= 6024 5602
+ 5954 5956
= 6026 5613
+ 54 5954
+ 54 5956
+ 6028 6029
= 6030 5692
imp 6027 6031
imp 1286 6032
+ 5969 5971
= 6034 8
+ 54 5969
+ 54 5971
+ 6036 6037
= 6038 1314
imp 6035 6039
imp 1286 6040
all 6041
+ 5985 5990
= 6043 8
+ 54 5985
+ 54 5990
+ 6045 6046
= 6047 372
imp 6044 6048
imp 1319 6049
all 6050
all 6051
+ 6006 113
= 6053 8
+ 54 6006
+ 6055 1063
= 6056 372
imp 6054 6057
imp 1319 6058
all 6059
all 6060
all 6061
spec 1358 5943 1359
spec 6062 5946 6063
spec 6052 1 6064
spec 6042 5602 6065
spec 6033 8 6066
mp 1286 6067 1365
+ 5942 950
= 6069 5601
+ 5953 971
= 6071 5612
+ 54 5953
+ 6073 1962
= 6074 5737
imp 6072 6075
imp 1286 6076
+ 5968 2349
= 6078 8
+ 54 5968
+ 6080 2352
= 6081 1314
imp 6079 6082
imp 1286 6083
all 6084
+ 5984 5989
= 6086 8
+ 54 5984
+ 54 5989
+ 6088 6089
= 6090 372
imp 6087 6091
imp 1319 6092
all 6093
all 6094
+ 6005 113
= 6096 8
+ 54 6005
+ 6098 1063
= 6099 372
imp 6097 6100
imp 1319 6101
all 6102
all 6103
all 6104
spec 1358 5942 1359
spec 6105 950 6106
spec 6095 1 6107
spec 6085 5601 6108
spec 6077 20 6109
mp 1286 6110 1365
+ 5941 949
= 6112 5600
+ 5952 970
= 6114 5611
+ 61 5952
+ 6116 1053
= 6117 5781
imp 6115 6118
imp 1030 6119
+ 5967 2348
= 6121 8
+ 61 5967
+ 6123 2394
= 6124 956
imp 6122 6125
imp 1030 6126
all 6127
+ 5983 5988
= 6129 8
+ 61 5983
+ 54 5988
+ 6131 6132
= 6133 372
imp 6130 6134
imp 1049 6135
all 6136
all 6137
+ 6004 113
= 6139 8
+ 61 6004
+ 6141 1063
= 6142 372
imp 6140 6143
imp 1049 6144
all 6145
all 6146
all 6147
spec 1079 5941 1092
spec 6148 949 6149
spec 6138 57 6150
spec 6128 5600 6151
spec 6120 113 6152
mp 1030 6153 1098
+ 2323 948
= 6155 1306
+ 2334 969
= 6157 1324
+ 61 2334
+ 6159 1123
= 6160 5825
imp 6158 6161
imp 1030 6162
+ 5966 2347
= 6164 8
+ 61 5966
+ 6166 2436
= 6167 956
imp 6165 6168
imp 1030 6169
all 6170
+ 5982 5987
= 6172 8
+ 61 5982
+ 54 5987
+ 6174 6175
= 6176 372
imp 6173 6177
imp 1049 6178
all 6179
all 6180
+ 6003 113
= 6182 8
+ 61 6003
+ 6184 1063
= 6185 372
imp 6183 6186
imp 1049 6187
all 6188
all 6189
all 6190
spec 1079 2323 1092
spec 6191 948 6192
spec 6181 57 6193
spec 6171 1306 6194
spec 6163 128 6195
mp 1030 6196 1098
= 4600 947
= 4607 968
+ 2469 1169
= 6200 1479
imp 6199 6201
imp 1030 6202
+ 1632 2346
= 6204 8
+ 61 1632
+ 6206 2478
= 6207 956
imp 6205 6208
imp 1030 6209
all 6210
+ 5314 5643
= 6212 8
+ 61 5314
+ 54 5643
+ 6214 6215
= 6216 372
imp 6213 6217
imp 1049 6218
all 6219
all 6220
+ 6002 113
= 6222 8
+ 61 6002
+ 6224 1063
= 6225 372
imp 6223 6226
imp 1049 6227
all 6228
all 6229
all 6230
spec 1079 1600 1092
spec 6231 947 6232
spec 6221 57 6233
spec 6211 947 6234
spec 6203 237 6235
mp 1030 6236 1098
spec 4623 362 4635
mp 1286 6238 1365
mp 917 6239 1025
mp 6198 6237 6240
mp 6156 6197 6241
mp 6113 6154 6242
mp 6070 6111 6243
mp 6025 6068 6244
mp 5951 6023 6245
= 57 5948
= 5251 5945
+ 905 5955
= 5195 6249
+ 6249 0
= 5196 6251
imp 2151 6252
imp 6250 6253
= 5215 8
= 5216 11
imp 2151 6256
imp 6255 6257
all 6258
= 5584 8
+ 5584 20
= 6261 11
imp 281 6262
imp 6260 6263
all 6264
all 6265
spec 351 5251 687
spec 6266 57 6267
spec 6259 5945 6268
spec 6254 5948 6269
= 5195 0
+ 355 2571
+ 905 6272
+ 54 6273
+ 355 3981
+ 905 6275
+ 54 6276
+ 6274 6277
+ 6273 6276
= 6279 5944
+ 906 2583
+ 355 6281
+ 906 3990
+ 355 6283
+ 6282 6284
= 6285 5955
+ 54 6282
+ 54 6284
+ 6287 6288
= 6289 5960
imp 6286 6290
imp 1286 6291
+ 946 5966
+ 923 6293
+ 907 6294
+ 906 6295
+ 918 1634
+ 907 6297
+ 906 6298
+ 6296 6299
= 6300 8
+ 54 6296
+ 54 6299
+ 6302 6303
= 6304 1314
imp 6301 6305
imp 1286 6306
all 6307
+ 967 5982
+ 946 6309
+ 923 6310
+ 907 6311
+ 962 5315
+ 941 6313
+ 923 6314
+ 907 6315
+ 6312 6316
= 6317 8
+ 54 6312
+ 54 6316
+ 6319 6320
= 6321 372
imp 6318 6322
imp 1319 6323
all 6324
all 6325
+ 1631 6003
+ 967 6327
+ 946 6328
+ 923 6329
+ 6330 113
= 6331 8
+ 54 6330
+ 6333 1063
= 6334 372
imp 6332 6335
imp 1319 6336
all 6337
all 6338
all 6339
spec 1358 6273 1359
spec 6340 6276 6341
spec 6326 1 6342
spec 6308 5944 6343
spec 6292 0 6344
mp 1286 6345 1365
+ 6272 6275
= 6347 5943
+ 6281 6283
= 6349 5954
+ 54 6281
+ 54 6283
+ 6351 6352
= 6353 6028
imp 6350 6354
imp 1286 6355
+ 6295 6298
= 6357 8
+ 54 6295
+ 54 6298
+ 6359 6360
= 6361 1314
imp 6358 6362
imp 1286 6363
all 6364
+ 6311 6315
= 6366 8
+ 54 6311
+ 54 6315
+ 6368 6369
= 6370 372
imp 6367 6371
imp 1319 6372
all 6373
all 6374
+ 6329 113
= 6376 8
+ 54 6329
+ 6378 1063
= 6379 372
imp 6377 6380
imp 1319 6381
all 6382
all 6383
all 6384
spec 1358 6272 1359
spec 6385 6275 6386
spec 6375 1 6387
spec 6365 5943 6388
spec 6356 8 6389
mp 1286 6390 1365
+ 2571 3981
= 6392 5942
+ 2583 3990
= 6394 5953
+ 2587 3993
= 6396 6073
imp 6395 6397
imp 1286 6398
+ 6294 6297
= 6400 8
+ 54 6294
+ 54 6297
+ 6402 6403
= 6404 1314
imp 6401 6405
imp 1286 6406
all 6407
+ 6310 6314
= 6409 8
+ 54 6310
+ 54 6314
+ 6411 6412
= 6413 372
imp 6410 6414
imp 1319 6415
all 6416
all 6417
+ 6328 113
= 6419 8
+ 54 6328
+ 6421 1063
= 6422 372
imp 6420 6423
imp 1319 6424
all 6425
all 6426
all 6427
spec 1358 2571 1359
spec 6428 3981 6429
spec 6418 1 6430
spec 6408 5942 6431
spec 6399 20 6432
mp 1286 6433 1365
+ 2324 1602
= 6435 5941
+ 2335 1617
= 6437 5952
+ 2634 4024
= 6439 6116
imp 6438 6440
imp 917 6441
+ 6293 1634
= 6443 8
+ 54 6293
+ 61 1634
+ 6445 6446
= 6447 956
imp 6444 6448
imp 917 6449
all 6450
+ 6309 6313
= 6452 8
+ 54 6309
+ 61 6313
+ 6454 6455
= 6456 372
imp 6453 6457
imp 961 6458
all 6459
all 6460
+ 6327 113
= 6462 8
+ 54 6327
+ 6464 990
= 6465 372
imp 6463 6466
imp 961 6467
all 6468
all 6469
all 6470
spec 1006 2324 1019
spec 6471 1602 6472
spec 6461 57 6473
spec 6451 5941 6474
spec 6442 113 6475
mp 917 6476 1025
+ 2323 1601
= 6478 2323
+ 2334 1616
= 6480 2334
+ 2427 1718
= 6482 6159
imp 6481 6483
imp 917 6484
+ 5966 1633
= 6486 8
+ 54 5966
+ 6488 1728
= 6489 956
imp 6487 6490
imp 917 6491
all 6492
+ 5982 5315
= 6494 8
+ 54 5982
+ 61 5315
+ 6496 6497
= 6498 372
imp 6495 6499
imp 961 6500
all 6501
all 6502
+ 54 6003
+ 6504 990
= 6505 372
imp 6183 6506
imp 961 6507
all 6508
all 6509
all 6510
spec 1006 2323 1019
spec 6511 1601 6512
spec 6503 57 6513
spec 6493 2323 6514
spec 6485 128 6515
mp 917 6516 1025
= 2705 1600
= 2712 1615
+ 2469 1761
= 6520 2469
imp 6519 6521
imp 1030 6522
+ 1632 1632
= 6524 8
+ 6206 1770
= 6526 956
imp 6525 6527
imp 1030 6528
all 6529
+ 5314 5314
= 6531 8
+ 6214 5539
= 6533 372
imp 6532 6534
imp 1049 6535
all 6536
all 6537
spec 6231 1600 6232
spec 6538 57 6539
spec 6530 1600 6540
spec 6523 237 6541
mp 1030 6542 1098
spec 2736 362 2757
mp 1286 6544 1365
mp 1286 6545 1365
mp 6518 6543 6546
mp 6479 6517 6547
mp 6436 6477 6548
mp 6393 6434 6549
mp 6348 6391 6550
mp 6280 6346 6551
= 365 6277
= 237 6274
+ 905 6282
= 362 6555
= 856 0
+ 6555 0
= 5195 6558
imp 6557 6559
imp 6556 6560
= 363 0
= 5215 11
imp 6562 6563
imp 2161 6564
all 6565
= 563 8
+ 563 20
= 6568 11
imp 281 6569
imp 6567 6570
all 6571
all 6572
spec 351 237 687
spec 6573 365 6574
spec 6566 6274 6575
spec 6561 6277 6576
= 0 6555
= 6555 0
spec 6 237 687
+ 1 6273
+ 1 6282
= 6582 5
= 6282 0
+ 1 6272
+ 1 6281
= 6586 5
= 6281 0
+ 1 2571
+ 1 2583
= 6590 5
= 2583 0
+ 1 2324
+ 1 2335
= 6594 5
= 2335 0
+ 1 2323
+ 1 2334
= 6598 5
= 2334 0
+ 237 1
add0 237
law 6602
+ 237 1600
+ 362 1615
= 6605 639
= 1615 0
= 1615 2
spec 55 362 687
refl 1600
law 6610
subst 6608 946 1 6609 6611
subst 6607 1285 1 1864 6612
refl 6604
law 6614
subst 6606 1600 1 6613 6615
+ 0 1615
= 2334 6617
spec 62 237 687
refl 2323
law 6620
subst 6618 918 237 6619 6621
subst 6600 6604 6601 6616 6622
subst 6600 6601 237 6603 6623
refl 6597
law 6625
subst 6599 2323 237 6624 6626
+ 0 2334
= 2335 6628
refl 2324
law 6630
subst 6629 907 1 1870 6631
subst 6596 6597 1007 6627 6632
subst 6596 1007 237 6580 6633
refl 6593
law 6635
subst 6595 2324 237 6634 6636
+ 0 2335
= 2583 6638
refl 2571
law 6640
subst 6639 906 1 1880 6641
subst 6592 6593 1007 6637 6642
subst 6592 1007 237 6580 6643
refl 6589
law 6645
subst 6591 2571 237 6644 6646
+ 0 2583
= 6281 6648
refl 6272
law 6650
subst 6649 355 1 2216 6651
subst 6588 6589 1007 6647 6652
subst 6588 1007 237 6580 6653
refl 6585
law 6655
subst 6587 6272 237 6654 6656
+ 0 6281
= 6282 6658
refl 6273
law 6660
subst 6659 905 1 1902 6661
subst 6584 6585 1007 6657 6662
subst 6584 1007 237 6580 6663
refl 6581
law 6665
subst 6583 6273 237 6664 6666
+ 0 6282
= 6555 6668
refl 6274
law 6670
subst 6669 54 1 1913 6671
subst 6579 6581 1007 6667 6672
subst 6579 1007 237 6580 6673
subst 6578 6274 237 6674 6671
mp 6554 6577 6675
+ 355 1603
+ 905 6677
+ 54 6678
+ 355 2570
+ 905 6680
+ 54 6681
+ 6679 6682
+ 6678 6681
= 6684 6276
+ 906 1618
+ 355 6686
+ 906 2582
+ 355 6688
+ 6687 6689
= 6690 6284
+ 54 6687
+ 54 6689
+ 6692 6693
= 6694 6288
imp 6691 6695
imp 1286 6696
+ 907 1635
+ 906 6698
+ 907 2595
+ 906 6700
+ 6699 6701
= 6702 8
+ 54 6699
+ 54 6701
+ 6704 6705
= 6706 1314
imp 6703 6707
imp 1286 6708
all 6709
+ 946 6313
+ 923 6711
+ 907 6712
+ 941 5316
+ 923 6714
+ 907 6715
+ 6713 6716
= 6717 8
+ 54 6713
+ 54 6716
+ 6719 6720
= 6721 372
imp 6718 6722
imp 1319 6723
all 6724
all 6725
+ 5313 6002
+ 982 6727
+ 967 6728
+ 946 6729
+ 923 6730
+ 6731 113
= 6732 8
+ 54 6731
+ 6734 1063
= 6735 372
imp 6733 6736
imp 1319 6737
all 6738
all 6739
all 6740
spec 1358 6678 1359
spec 6741 6681 6742
spec 6726 1 6743
spec 6710 6276 6744
spec 6697 0 6745
mp 1286 6746 1365
+ 6677 6680
= 6748 6275
+ 6686 6688
= 6750 6283
+ 54 6686
+ 54 6688
+ 6752 6753
= 6754 6352
imp 6751 6755
imp 1286 6756
+ 6698 6700
= 6758 8
+ 54 6698
+ 54 6700
+ 6760 6761
= 6762 1314
imp 6759 6763
imp 1286 6764
all 6765
+ 6712 6715
= 6767 8
+ 54 6712
+ 54 6715
+ 6769 6770
= 6771 372
imp 6768 6772
imp 1319 6773
all 6774
all 6775
+ 6730 113
= 6777 8
+ 54 6730
+ 6779 1063
= 6780 372
imp 6778 6781
imp 1319 6782
all 6783
all 6784
all 6785
spec 1358 6677 1359
spec 6786 6680 6787
spec 6776 1 6788
spec 6766 6275 6789
spec 6757 8 6790
mp 1286 6791 1365
= 4082 3981
= 4089 3990
= 4091 3993
imp 6794 6795
imp 1286 6796
+ 1635 2595
= 6798 8
+ 1638 2598
= 6800 1314
imp 6799 6801
imp 1286 6802
all 6803
+ 6711 6714
= 6805 8
+ 54 6711
+ 54 6714
+ 6807 6808
= 6809 372
imp 6806 6810
imp 1319 6811
all 6812
all 6813
+ 6729 113
= 6815 8
+ 54 6729
+ 6817 1063
= 6818 372
imp 6816 6819
imp 1319 6820
all 6821
all 6822
all 6823
spec 1358 1603 1359
spec 6824 2570 6825
spec 6814 1 6826
spec 6804 3981 6827
spec 6797 20 6828
mp 1286 6829 1365
= 4110 1602
= 4117 1617
= 4119 4024
imp 6832 6833
imp 917 6834
+ 1634 2594
= 6836 8
+ 1683 2643
= 6838 956
imp 6837 6839
imp 917 6840
all 6841
+ 6313 5316
= 6843 8
+ 54 6313
+ 61 5316
+ 6845 6846
= 6847 372
imp 6844 6848
imp 961 6849
all 6850
all 6851
+ 6728 113
= 6853 8
+ 54 6728
+ 6855 990
= 6856 372
imp 6854 6857
imp 961 6858
all 6859
all 6860
all 6861
spec 1006 1602 1019
spec 6862 2569 6863
spec 6852 57 6864
spec 6842 1602 6865
spec 6835 113 6866
mp 917 6867 1025
= 4146 1601
= 4153 1616
= 4155 1718
imp 6870 6871
imp 1030 6872
+ 1633 1633
= 6874 8
+ 1728 2683
= 6876 956
imp 6875 6877
imp 1030 6878
all 6879
+ 5315 5315
= 6881 8
+ 6497 5500
= 6883 372
imp 6882 6884
imp 1049 6885
all 6886
all 6887
+ 6727 113
= 6889 8
+ 61 6727
+ 6891 1063
= 6892 372
imp 6890 6893
imp 1049 6894
all 6895
all 6896
all 6897
spec 1079 1601 1092
spec 6898 1601 6899
spec 6888 57 6900
spec 6880 1601 6901
spec 6873 128 6902
mp 1030 6903 1098
= 4175 1761
imp 6519 6905
imp 1286 6906
+ 1770 1770
= 6908 1314
imp 6525 6909
imp 1286 6910
all 6911
+ 5539 5539
= 6913 372
imp 6532 6914
imp 1319 6915
all 6916
all 6917
+ 54 6002
+ 6919 1063
= 6920 372
imp 6223 6921
imp 1319 6922
all 6923
all 6924
all 6925
spec 1358 1600 1359
spec 6926 1600 6927
spec 6918 1 6928
spec 6912 1600 6929
spec 6907 237 6930
mp 1286 6931 1365
mp 6518 6932 6546
mp 6869 6904 6933
mp 6831 6868 6934
mp 6793 6830 6935
mp 6749 6792 6936
mp 6685 6747 6937
= 113 6682
= 128 6679
+ 905 6687
= 237 6941
+ 6941 0
= 856 6943
imp 797 6944
imp 6942 6945
= 363 11
imp 2773 6947
imp 2156 6948
all 6949
spec 2167 113 2168
spec 6950 6679 6951
spec 6946 6682 6952
= 0 6941
= 6941 0
+ 1 6678
+ 1 6687
= 6957 5
= 6687 0
+ 1 6677
+ 1 6686
= 6961 5
= 6686 0
+ 1 1603
+ 1 1618
= 6965 5
= 1618 0
+ 1 1602
+ 1 1617
= 6969 5
= 1617 0
+ 128 1601
+ 237 1616
= 6973 644
= 1616 0
+ 1 1600
+ 1 1615
= 6977 5
refl 6976
law 6979
subst 6978 1600 1 6613 6980
= 1616 6617
spec 55 237 687
refl 1601
law 6984
subst 6982 923 1 6983 6985
subst 6975 6976 1285 6981 6986
subst 6975 1285 1 1864 6987
refl 6972
law 6989
subst 6974 1601 1 6988 6990
+ 0 1616
= 1617 6992
refl 1602
law 6994
subst 6993 891 128 2196 6995
subst 6971 6972 2192 6991 6996
subst 6971 2192 128 2194 6997
refl 6968
law 6999
subst 6970 1602 128 6998 7000
+ 0 1617
= 1618 7002
refl 1603
law 7004
subst 7003 906 1 1880 7005
subst 6967 6968 2174 7001 7006
subst 6967 2174 128 2175 7007
refl 6964
law 7009
subst 6966 1603 128 7008 7010
+ 0 1618
= 6686 7012
refl 6677
law 7014
subst 7013 355 1 2216 7015
subst 6963 6964 2174 7011 7016
subst 6963 2174 128 2175 7017
refl 6960
law 7019
subst 6962 6677 128 7018 7020
+ 0 6686
= 6687 7022
refl 6678
law 7024
subst 7023 905 1 1902 7025
subst 6959 6960 2174 7021 7026
subst 6959 2174 128 2175 7027
refl 6956
law 7029
subst 6958 6678 128 7028 7030
+ 0 6687
= 6941 7032
refl 6679
law 7034
subst 7033 54 1 1913 7035
subst 6955 6956 2174 7031 7036
subst 6955 2174 128 2175 7037
subst 6954 6679 128 7038 7035
mp 6940 6953 7039
+ 905 6689
= 0 7041
= 7041 0
+ 1 6681
+ 1 6689
= 7045 5
= 6689 0
+ 1 6680
+ 1 6688
= 7049 5
= 6688 0
+ 1 2570
+ 1 2582
= 7053 5
= 2582 0
+ 113 2569
+ 128 2581
= 7057 129
= 2581 0
+ 1 1601
+ 1 1616
= 7061 5
refl 7060
law 7063
subst 7062 1601 1 6988 7064
= 2581 6992
refl 2569
law 7067
subst 7066 907 1 1870 7068
subst 7059 7060 1285 7065 7069
subst 7059 1285 1 1864 7070
refl 7056
law 7072
subst 7058 2569 1 7071 7073
+ 0 2581
= 2582 7075
refl 2570
law 7077
subst 7076 890 113 2863 7078
subst 7055 7056 2853 7074 7079
subst 7055 2853 113 2855 7080
refl 7052
law 7082
subst 7054 2570 113 7081 7083
+ 0 2582
= 6688 7085
refl 6680
law 7087
subst 7086 355 1 2216 7088
subst 7051 7052 1799 7084 7089
subst 7051 1799 113 2840 7090
refl 7048
law 7092
subst 7050 6680 113 7091 7093
+ 0 6688
= 6689 7095
refl 6681
law 7097
subst 7096 905 1 1902 7098
subst 7047 7048 1799 7094 7099
subst 7047 1799 113 2840 7100
refl 7044
law 7102
subst 7046 6681 113 7101 7103
+ 0 6689
= 7041 7105
refl 6682
law 7107
subst 7106 54 1 1913 7108
subst 7043 7044 1799 7104 7109
subst 7043 1799 113 2840 7110
subst 7042 6682 113 7111 7108
mp 6939 7040 7112
subst 6557 6683 6277 6938 7113
mp 6553 6676 7114
subst 6271 6278 5945 6552 7115
mp 6248 6270 7116
= 57 5947
spec 2247 5947 2249
= 57 5946
spec 2253 5946 2259
= 57 950
spec 2263 950 2269
= 57 949
spec 2273 949 2279
= 57 948
spec 2283 948 2289
= 57 947
= 57 2284
imp 2151 7129
+ 967 0
= 8 7131
imp 105 7132
all 7133
spec 360 237 687
spec 7134 57 7135
spec 7130 947 7136
= 57 7131
imp 2151 7138
+ 1631 0
= 8 7140
imp 105 7141
all 7142
spec 360 362 687
spec 7143 57 7144
spec 7139 57 7145
mp 2281 7146 2292
mp 7128 7137 7147
mp 7126 7127 7148
mp 7124 7125 7149
mp 7122 7123 7150
mp 7120 7121 7151
mp 7118 7119 7152
mp 6247 7117 7153
subst 5940 5949 5604 6246 7154
mp 5915 5939 7155
+ 54 5606
+ 355 2924
+ 905 7158
+ 61 7159
+ 7157 7160
+ 5606 7159
= 7162 5606
+ 906 2933
+ 355 7164
+ 5616 7165
= 7166 5616
+ 54 5616
+ 61 7165
+ 7168 7169
= 7170 5620
imp 7167 7171
imp 917 7172
+ 907 4507
+ 906 7174
+ 5633 7175
= 7176 8
+ 54 5633
+ 61 7175
+ 7178 7179
= 7180 956
imp 7177 7181
imp 917 7182
all 7183
+ 923 5317
+ 907 7185
+ 5654 7186
= 7187 8
+ 54 5654
+ 61 7186
+ 7189 7190
= 7191 372
imp 7188 7192
imp 961 7193
all 7194
all 7195
+ 5330 57
+ 5313 7197
+ 1631 7198
+ 967 7199
+ 946 7200
+ 923 7201
+ 7202 113
= 7203 8
+ 54 7202
+ 7205 990
= 7206 372
imp 7204 7207
imp 961 7208
all 7209
all 7210
all 7211
spec 1006 5606 1019
spec 7212 7159 7213
spec 7196 57 7214
spec 7184 5606 7215
spec 7173 0 7216
mp 917 7217 1025
+ 5605 7158
= 7219 5605
+ 5615 7164
= 7221 5615
+ 54 7164
+ 5693 7223
= 7224 5693
imp 7222 7225
imp 1286 7226
+ 5632 7174
= 7228 8
+ 54 7174
+ 5701 7230
= 7231 1314
imp 7229 7232
imp 1286 7233
all 7234
+ 5653 7185
= 7236 8
+ 54 7185
+ 5710 7238
= 7239 372
imp 7237 7240
imp 1319 7241
all 7242
all 7243
+ 7201 113
= 7245 8
+ 54 7201
+ 7247 1063
= 7248 372
imp 7246 7249
imp 1319 7250
all 7251
all 7252
all 7253
spec 1358 5605 1359
spec 7254 7158 7255
spec 7244 1 7256
spec 7235 5605 7257
spec 7227 8 7258
mp 1286 7259 1365
+ 1605 2924
= 7261 1605
+ 1620 2933
= 7263 1620
+ 1624 4828
= 7265 1624
imp 7264 7266
imp 1286 7267
+ 5631 4507
= 7269 8
+ 5745 4835
= 7271 1314
imp 7270 7272
imp 1286 7273
all 7274
+ 5652 5317
= 7276 8
+ 54 5317
+ 5754 7278
= 7279 372
imp 7277 7280
imp 1319 7281
all 7282
all 7283
+ 7200 113
= 7285 8
+ 54 7200
+ 7287 1063
= 7288 372
imp 7286 7289
imp 1319 7290
all 7291
all 7292
all 7293
spec 1358 1605 1359
spec 7294 2924 7295
spec 7284 1 7296
spec 7275 1605 7297
spec 7268 20 7298
mp 1286 7299 1365
+ 1604 2569
= 7301 1604
+ 1619 2581
= 7303 1619
+ 1674 2975
= 7305 1674
imp 7304 7306
imp 1286 7307
+ 5630 2594
= 7309 8
+ 5789 4550
= 7311 1314
imp 7310 7312
imp 1286 7313
all 7314
+ 5651 5316
= 7316 8
+ 5798 5459
= 7318 372
imp 7317 7319
imp 1319 7320
all 7321
all 7322
+ 7199 113
= 7324 8
+ 54 7199
+ 7326 1063
= 7327 372
imp 7325 7328
imp 1319 7329
all 7330
all 7331
all 7332
spec 1358 1604 1359
spec 7333 2569 7334
spec 7323 1 7335
spec 7315 1604 7336
spec 7308 113 7337
mp 1286 7338 1365
+ 1303 1601
= 7340 1303
+ 1321 1616
= 7342 1321
+ 1719 2676
= 7344 1719
imp 7343 7345
imp 1286 7346
+ 1338 1633
= 7348 8
+ 5833 2683
= 7350 1314
imp 7349 7351
imp 1286 7352
all 7353
+ 5650 5315
= 7355 8
+ 5842 5500
= 7357 372
imp 7356 7358
imp 1319 7359
all 7360
all 7361
+ 7198 113
= 7363 8
+ 54 7198
+ 7365 1063
= 7366 372
imp 7364 7367
imp 1319 7368
all 7369
all 7370
all 7371
spec 1358 1303 1359
spec 7372 1601 7373
spec 7362 1 7374
spec 7354 1303 7375
spec 7347 128 7376
mp 1286 7377 1365
+ 1302 1600
= 7379 1302
+ 1320 1615
= 7381 1320
+ 1478 1761
= 7383 1478
imp 7382 7384
imp 1286 7385
+ 1337 1632
= 7387 8
+ 1488 1770
= 7389 1314
imp 7388 7390
imp 1286 7391
all 7392
+ 5649 5314
= 7394 8
+ 5882 5539
= 7396 372
imp 7395 7397
imp 1319 7398
all 7399
all 7400
+ 7197 113
= 7402 8
+ 54 7197
+ 7404 1063
= 7405 372
imp 7403 7406
imp 1319 7407
all 7408
all 7409
all 7410
spec 1358 1302 1359
spec 7411 1600 7412
spec 7401 1 7413
spec 7393 1302 7414
spec 7386 237 7415
mp 1286 7416 1365
+ 1504 1784
= 7418 1504
imp 1030 7419
imp 1030 7420
= 7418 956
imp 2496 7422
imp 1030 7423
all 7424
= 7418 372
imp 2496 7426
imp 1049 7427
all 7428
all 7429
spec 1527 1 1528
spec 7430 57 7431
spec 7425 57 7432
spec 7421 362 7433
mp 1030 7434 1098
mp 1030 7435 1098
mp 7380 7417 7436
mp 7341 7378 7437
mp 7302 7339 7438
mp 7262 7300 7439
mp 7220 7260 7440
mp 7163 7218 7441
= 0 7160
= 831 7157
+ 905 5616
= 858 7445
+ 7445 0
= 5197 7447
imp 105 7448
imp 7446 7449
= 564 8
= 578 11
imp 281 7452
imp 7451 7453
all 7454
= 534 8
+ 534 20
= 7457 11
imp 281 7458
imp 7456 7459
all 7460
all 7461
spec 351 831 687
spec 7462 0 7463
spec 7455 7157 7464
spec 7450 7160 7465
= 858 0
+ 355 1945
+ 905 7468
+ 54 7469
+ 7470 5948
+ 7469 5947
= 7472 5606
+ 906 1958
+ 355 7474
+ 7475 5957
= 7476 5616
+ 54 7475
+ 7478 5961
= 7479 7168
imp 7477 7480
imp 1286 7481
+ 907 1972
+ 906 7483
+ 7484 5972
= 7485 8
+ 54 7484
+ 7487 5976
= 7488 1314
imp 7486 7489
imp 1286 7490
all 7491
+ 5306 1
+ 1631 7493
+ 967 7494
+ 946 7495
+ 923 7496
+ 907 7497
+ 7498 5991
= 7499 8
+ 54 7498
+ 7501 5995
= 7502 372
imp 7500 7503
imp 1319 7504
all 7505
all 7506
+ 5330 1
+ 5313 7508
+ 1631 7509
+ 967 7510
+ 946 7511
+ 923 7512
+ 7513 113
= 7514 8
+ 54 7513
+ 7516 1063
= 7517 372
imp 7515 7518
imp 1319 7519
all 7520
all 7521
all 7522
spec 1358 7469 1359
spec 7523 5947 7524
spec 7507 1 7525
spec 7492 5606 7526
spec 7482 0 7527
mp 1286 7528 1365
+ 7468 5946
= 7530 5605
+ 7474 5956
= 7532 5615
+ 54 7474
+ 7534 6029
= 7535 5693
imp 7533 7536
imp 1286 7537
+ 7483 5971
= 7539 8
+ 54 7483
+ 7541 6037
= 7542 1314
imp 7540 7543
imp 1286 7544
all 7545
+ 7497 5990
= 7547 8
+ 54 7497
+ 7549 6046
= 7550 372
imp 7548 7551
imp 1319 7552
all 7553
all 7554
+ 7512 113
= 7556 8
+ 54 7512
+ 7558 1063
= 7559 372
imp 7557 7560
imp 1319 7561
all 7562
all 7563
all 7564
spec 1358 7468 1359
spec 7565 5946 7566
spec 7555 1 7567
spec 7546 5605 7568
spec 7538 8 7569
mp 1286 7570 1365
= 1946 1605
= 1959 1620
= 1963 1624
imp 7573 7574
imp 1286 7575
+ 1972 2349
= 7577 8
+ 1975 2352
= 7579 1314
imp 7578 7580
imp 1286 7581
all 7582
+ 7496 5989
= 7584 8
+ 54 7496
+ 7586 6089
= 7587 372
imp 7585 7588
imp 1319 7589
all 7590
all 7591
+ 7511 113
= 7593 8
+ 54 7511
+ 7595 1063
= 7596 372
imp 7594 7597
imp 1319 7598
all 7599
all 7600
all 7601
spec 1358 1945 1359
spec 7602 950 7603
spec 7592 1 7604
spec 7583 1605 7605
spec 7576 20 7606
mp 1286 7607 1365
= 1998 1604
= 2006 1619
= 2009 1674
imp 7610 7611
imp 1286 7612
+ 1971 2348
= 7614 8
+ 2017 2394
= 7616 1314
imp 7615 7617
imp 1286 7618
all 7619
+ 7495 5988
= 7621 8
+ 54 7495
+ 7623 6132
= 7624 372
imp 7622 7625
imp 1319 7626
all 7627
all 7628
+ 7510 113
= 7630 8
+ 54 7510
+ 7632 1063
= 7633 372
imp 7631 7634
imp 1319 7635
all 7636
all 7637
all 7638
spec 1358 1944 1359
spec 7639 949 7640
spec 7629 1 7641
spec 7620 1604 7642
spec 7613 113 7643
mp 1286 7644 1365
= 2040 1303
= 2048 1321
= 2051 1719
imp 7647 7648
imp 1286 7649
+ 1970 2347
= 7651 8
+ 2059 2436
= 7653 1314
imp 7652 7654
imp 1286 7655
all 7656
+ 7494 5987
= 7658 8
+ 54 7494
+ 7660 6175
= 7661 372
imp 7659 7662
imp 1319 7663
all 7664
all 7665
+ 7509 113
= 7667 8
+ 54 7509
+ 7669 1063
= 7670 372
imp 7668 7671
imp 1319 7672
all 7673
all 7674
all 7675
spec 1358 1943 1359
spec 7676 948 7677
spec 7666 1 7678
spec 7657 1303 7679
spec 7650 128 7680
mp 1286 7681 1365
= 2082 1302
= 2090 1320
= 2093 1478
imp 7684 7685
imp 1286 7686
+ 1969 2346
= 7688 8
+ 2101 2478
= 7690 1314
imp 7689 7691
imp 1286 7692
all 7693
+ 7493 5643
= 7695 8
+ 54 7493
+ 7697 6215
= 7698 372
imp 7696 7699
imp 1319 7700
all 7701
all 7702
+ 7508 113
= 7704 8
+ 54 7508
+ 7706 1063
= 7707 372
imp 7705 7708
imp 1319 7709
all 7710
all 7711
all 7712
spec 1358 1942 1359
spec 7713 947 7714
spec 7703 1 7715
spec 7694 1302 7716
spec 7687 237 7717
mp 1286 7718 1365
spec 2119 362 2139
mp 1030 7720 1098
mp 917 7721 1025
mp 7683 7719 7722
mp 7646 7682 7723
mp 7609 7645 7724
mp 7572 7608 7725
mp 7531 7571 7726
mp 7473 7529 7727
= 362 7470
+ 905 7475
= 539 7730
+ 7730 0
= 858 7732
imp 2151 7733
imp 7731 7734
= 564 11
imp 2151 7736
imp 6567 7737
all 7738
+ 533 20
= 7740 11
imp 281 7741
imp 5054 7742
all 7743
all 7744
spec 351 362 687
spec 7745 57 7746
spec 7739 7470 7747
spec 7735 5948 7748
= 0 7730
= 7730 0
+ 1 362
spec 6 362 687
+ 1 7469
+ 1 7475
= 7755 5
= 7475 0
+ 1 7468
+ 1 7474
= 7759 5
= 7474 0
+ 1 1945
+ 1 1958
= 7763 5
= 1958 0
+ 1 1944
+ 1 1957
= 7767 5
= 1957 0
+ 1 1943
+ 1 1956
= 7771 5
= 1956 0
+ 1 1942
+ 1 1955
= 7775 5
= 1955 0
+ 362 1
add0 362
law 7779
= 1955 2
spec 62 362 687
refl 1942
law 7783
subst 7781 941 362 7782 7784
subst 7777 7778 362 7780 7785
refl 7774
law 7787
subst 7776 1942 362 7786 7788
+ 0 1955
= 1956 7790
refl 1943
law 7792
subst 7791 923 1 6983 7793
subst 7773 7774 7752 7789 7794
subst 7773 7752 362 7753 7795
refl 7770
law 7797
subst 7772 1943 362 7796 7798
+ 0 1956
= 1957 7800
refl 1944
law 7802
subst 7801 907 1 1870 7803
subst 7769 7770 7752 7799 7804
subst 7769 7752 362 7753 7805
refl 7766
law 7807
subst 7768 1944 362 7806 7808
+ 0 1957
= 1958 7810
refl 1945
law 7812
subst 7811 906 1 1880 7813
subst 7765 7766 7752 7809 7814
subst 7765 7752 362 7753 7815
refl 7762
law 7817
subst 7764 1945 362 7816 7818
+ 0 1958
= 7474 7820
refl 7468
law 7822
subst 7821 355 1 2216 7823
subst 7761 7762 7752 7819 7824
subst 7761 7752 362 7753 7825
refl 7758
law 7827
subst 7760 7468 362 7826 7828
+ 0 7474
= 7475 7830
refl 7469
law 7832
subst 7831 905 1 1902 7833
subst 7757 7758 7752 7829 7834
subst 7757 7752 362 7753 7835
refl 7754
law 7837
subst 7756 7469 362 7836 7838
+ 0 7475
= 7730 7840
refl 7470
law 7842
subst 7841 54 1 1913 7843
subst 7751 7754 7752 7839 7844
subst 7751 7752 362 7753 7845
subst 7750 7470 362 7846 7843
mp 7729 7749 7847
mp 6247 7848 7153
subst 7467 7471 7157 7728 7849
mp 7444 7466 7850
+ 888 7165
= 0 7852
= 7852 0
+ 0 7159
+ 8 7165
= 7856 11
= 7165 0
+ 1 7158
+ 1 7164
= 7860 5
= 7164 0
+ 1 2924
+ 1 2933
= 7864 5
= 2933 0
+ 1 2569
+ 1 2581
= 7868 5
refl 7867
law 7870
subst 7869 2569 1 7071 7871
= 2933 7075
refl 2924
law 7874
subst 7873 906 1 1880 7875
subst 7866 7867 1285 7872 7876
subst 7866 1285 1 1864 7877
refl 7863
law 7879
subst 7865 2924 1 7878 7880
+ 0 2933
= 7164 7882
refl 7158
law 7884
subst 7883 355 1 2216 7885
subst 7862 7863 1285 7881 7886
subst 7862 1285 1 1864 7887
refl 7859
law 7889
subst 7861 7158 1 7888 7890
+ 0 7164
= 7165 7892
refl 7159
law 7894
subst 7893 905 1 1902 7895
subst 7858 7859 1285 7891 7896
subst 7858 1285 1 1864 7897
refl 7855
law 7899
subst 7857 7159 1 7898 7900
+ 0 7165
= 7852 7902
refl 7160
law 7904
subst 7903 61 0 3089 7905
subst 7854 7855 2 7901 7906
subst 7854 2 0 3067 7907
subst 7853 7160 0 7908 7905
mp 7443 7851 7909
subst 5918 7161 5607 7442 7910
mp 5914 7156 7911
subst 5599 5608 5271 5913 7912
mp 5572 5598 7913
+ 905 5281
= 0 7915
= 7915 0
+ 1 5273
+ 1 5281
= 7919 5
= 5281 0
+ 1 5272
+ 1 5280
= 7923 5
= 5280 0
+ 20 2924
+ 113 2933
= 7927 114
refl 7926
law 7929
subst 7928 2924 1 7878 7930
= 5280 7882
refl 5272
law 7933
subst 7932 889 20 1891 7934
subst 7925 7926 1856 7931 7935
subst 7925 1856 20 1858 7936
refl 7922
law 7938
subst 7924 5272 20 7937 7939
+ 0 5280
= 5281 7941
refl 5273
law 7943
subst 7942 905 1 1902 7944
subst 7921 7922 1846 7940 7945
subst 7921 1846 20 1847 7946
refl 7918
law 7948
subst 7920 5273 20 7947 7949
+ 0 5281
= 7915 7951
refl 5274
law 7953
subst 7952 54 1 1913 7954
subst 7917 7918 1846 7950 7955
subst 7917 1846 20 1847 7956
subst 7916 5274 20 7957 7954
mp 5571 7914 7958
subst 5268 5275 5266 5570 7959
refl 5254
law 7961
subst 5267 5254 5266 7960 7962
+ 54 7159
+ 5266 7964
+ 5265 7159
= 7966 5265
+ 5284 7165
= 7968 5284
+ 54 7165
+ 5289 7970
= 7971 5289
imp 7969 7972
imp 1030 7973
+ 891 986
+ 906 7975
+ 7976 7175
= 7977 8
+ 61 7976
+ 54 7175
+ 7979 7980
= 7981 956
imp 7978 7982
imp 1030 7983
all 7984
+ 918 5310
+ 907 7986
+ 7987 7186
= 7988 8
+ 61 7987
+ 54 7186
+ 7990 7991
= 7992 372
imp 7989 7993
imp 1049 7994
all 7995
all 7996
+ 941 5334
+ 923 7998
+ 7999 113
= 8000 8
+ 61 7999
+ 8002 1063
= 8003 372
imp 8001 8004
imp 1049 8005
all 8006
all 8007
all 8008
spec 1079 5265 1092
spec 8009 7159 8010
spec 7997 57 8011
spec 7985 5265 8012
spec 7974 0 8013
mp 1030 8014 1098
+ 5264 7158
= 8016 5264
+ 5283 7164
= 8018 5283
+ 5360 7223
= 8020 5360
imp 8019 8021
imp 1286 8022
+ 7975 7174
= 8024 8
+ 54 7975
+ 8026 7230
= 8027 1314
imp 8025 8028
imp 1286 8029
all 8030
+ 7986 7185
= 8032 8
+ 54 7986
+ 8034 7238
= 8035 372
imp 8033 8036
imp 1319 8037
all 8038
all 8039
+ 7998 113
= 8041 8
+ 54 7998
+ 8043 1063
= 8044 372
imp 8042 8045
imp 1319 8046
all 8047
all 8048
all 8049
spec 1358 5264 1359
spec 8050 7158 8051
spec 8040 1 8052
spec 8031 5264 8053
spec 8023 8 8054
mp 1286 8055 1365
+ 5404 4828
= 8057 5404
imp 5402 8058
imp 1030 8059
+ 61 986
+ 8061 4835
= 8062 956
imp 5409 8063
imp 1030 8064
all 8065
+ 61 5310
+ 8067 7278
= 8068 372
imp 5416 8069
imp 1049 8070
all 8071
all 8072
+ 61 5334
+ 8074 1063
= 8075 372
imp 5426 8076
imp 1049 8077
all 8078
all 8079
all 8080
spec 1079 945 1092
spec 8081 2924 8082
spec 8073 57 8083
spec 8066 945 8084
spec 8060 20 8085
mp 1030 8086 1098
mp 5400 8087 5567
mp 8017 8056 8088
mp 7967 8015 8089
= 1 7964
= 5255 5266
+ 888 5284
= 5184 8093
+ 8093 0
= 5262 8095
imp 4918 8096
imp 8094 8097
= 5213 8
+ 5213 1
= 8100 11
imp 4918 8101
imp 8099 8102
all 8103
= 5238 8
+ 5238 20
= 8106 11
imp 281 8107
imp 8105 8108
all 8109
all 8110
spec 351 5255 687
spec 8111 1 8112
spec 8104 5266 8113
spec 8098 7964 8114
= 5184 0
+ 57 5193
+ 57 5183
= 8118 0
+ 918 1302
+ 891 8120
+ 890 8121
+ 889 8122
+ 905 8123
+ 61 8124
+ 5948 8125
+ 5947 8124
= 8127 5265
+ 941 1320
+ 918 8129
+ 891 8130
+ 890 8131
+ 355 8132
+ 5957 8133
= 8134 5284
+ 61 8133
+ 5961 8136
= 8137 5289
imp 8135 8138
imp 917 8139
+ 962 1337
+ 941 8141
+ 918 8142
+ 891 8143
+ 906 8144
+ 5972 8145
= 8146 8
+ 61 8145
+ 5976 8148
= 8149 956
imp 8147 8150
imp 917 8151
all 8152
+ 982 5649
+ 962 8154
+ 941 8155
+ 918 8156
+ 907 8157
+ 5991 8158
= 8159 8
+ 61 8158
+ 5995 8161
= 8162 372
imp 8160 8163
imp 961 8164
all 8165
all 8166
+ 5313 5666
+ 1631 8168
+ 967 8169
+ 946 8170
+ 923 8171
+ 8172 113
= 8173 8
+ 54 8172
+ 8175 990
= 8176 372
imp 8174 8177
imp 961 8178
all 8179
all 8180
all 8181
spec 1006 5947 1019
spec 8182 8124 8183
spec 8167 57 8184
spec 8153 5265 8185
spec 8140 0 8186
mp 917 8187 1025
+ 5946 8123
= 8189 5264
+ 5956 8132
= 8191 5283
+ 54 8132
+ 6029 8193
= 8194 5360
imp 8192 8195
imp 1286 8196
+ 5971 8144
= 8198 8
+ 54 8144
+ 6037 8200
= 8201 1314
imp 8199 8202
imp 1286 8203
all 8204
+ 5990 8157
= 8206 8
+ 54 8157
+ 6046 8208
= 8209 372
imp 8207 8210
imp 1319 8211
all 8212
all 8213
+ 8171 113
= 8215 8
+ 54 8171
+ 8217 1063
= 8218 372
imp 8216 8219
imp 1319 8220
all 8221
all 8222
all 8223
spec 1358 5946 1359
spec 8224 8123 8225
spec 8214 1 8226
spec 8205 5264 8227
spec 8197 8 8228
mp 1286 8229 1365
+ 950 8122
= 8231 945
+ 971 8131
= 8233 966
+ 61 8131
+ 1962 8235
= 8236 5404
imp 8234 8237
imp 917 8238
+ 2349 8143
= 8240 8
+ 61 8143
+ 2352 8242
= 8243 956
imp 8241 8244
imp 917 8245
all 8246
+ 5989 8156
= 8248 8
+ 61 8156
+ 6089 8250
= 8251 372
imp 8249 8252
imp 961 8253
all 8254
all 8255
+ 8170 113
= 8257 8
+ 54 8170
+ 8259 990
= 8260 372
imp 8258 8261
imp 961 8262
all 8263
all 8264
all 8265
spec 1006 950 1019
spec 8266 8122 8267
spec 8256 57 8268
spec 8247 945 8269
spec 8239 20 8270
mp 917 8271 1025
+ 949 8121
= 8273 944
+ 970 8130
= 8275 965
+ 61 8130
+ 1053 8277
= 8278 1052
imp 8276 8279
imp 917 8280
+ 2348 8142
= 8282 8
+ 61 8142
+ 2394 8284
= 8285 956
imp 8283 8286
imp 917 8287
all 8288
+ 5988 8155
= 8290 8
+ 61 8155
+ 6132 8292
= 8293 372
imp 8291 8294
imp 961 8295
all 8296
all 8297
+ 8169 113
= 8299 8
+ 54 8169
+ 8301 990
= 8302 372
imp 8300 8303
imp 961 8304
all 8305
all 8306
all 8307
spec 1006 949 1019
spec 8308 8121 8309
spec 8298 57 8310
spec 8289 944 8311
spec 8281 113 8312
mp 917 8313 1025
+ 948 8120
= 8315 943
+ 969 8129
= 8317 964
+ 61 8129
+ 1123 8319
= 8320 1122
imp 8318 8321
imp 917 8322
+ 2347 8141
= 8324 8
+ 61 8141
+ 2436 8326
= 8327 956
imp 8325 8328
imp 917 8329
all 8330
+ 5987 8154
= 8332 8
+ 61 8154
+ 6175 8334
= 8335 372
imp 8333 8336
imp 961 8337
all 8338
all 8339
+ 8168 113
= 8341 8
+ 54 8168
+ 8343 990
= 8344 372
imp 8342 8345
imp 961 8346
all 8347
all 8348
all 8349
spec 1006 948 1019
spec 8350 8120 8351
spec 8340 57 8352
spec 8331 943 8353
spec 8323 128 8354
mp 917 8355 1025
+ 61 1320
+ 1169 8357
= 8358 1168
imp 5866 8359
imp 917 8360
+ 61 1337
+ 2478 8362
= 8363 956
imp 5872 8364
imp 917 8365
all 8366
+ 61 5649
+ 6215 8368
= 8369 372
imp 5880 8370
imp 961 8371
all 8372
all 8373
+ 54 5666
+ 8375 990
= 8376 372
imp 5890 8377
imp 961 8378
all 8379
all 8380
all 8381
spec 1006 947 1019
spec 8382 1302 8383
spec 8374 57 8384
spec 8367 942 8385
spec 8361 237 8386
mp 917 8387 1025
mp 5865 8388 5907
mp 8316 8356 8389
mp 8274 8314 8390
mp 8232 8272 8391
mp 8190 8230 8392
mp 8128 8188 8393
= 5193 8125
+ 905 5957
= 57 8396
= 5183 0
+ 8396 0
= 8118 8399
imp 8398 8400
imp 8397 8401
= 5212 0
+ 57 5212
= 8404 11
imp 8403 8405
imp 2532 8406
all 8407
spec 2544 5193 2545
spec 8408 5948 8409
spec 8402 8125 8410
mp 6247 8411 7153
+ 54 8124
+ 8413 7160
+ 8124 7159
= 8415 8124
+ 8133 7165
= 8417 8133
+ 54 8133
+ 8419 7169
= 8420 8136
imp 8418 8421
imp 917 8422
+ 8145 7175
= 8424 8
+ 54 8145
+ 8426 7179
= 8427 956
imp 8425 8428
imp 917 8429
all 8430
+ 8158 7186
= 8432 8
+ 54 8158
+ 8434 7190
= 8435 372
imp 8433 8436
imp 961 8437
all 8438
all 8439
+ 5306 7197
+ 982 8441
+ 962 8442
+ 941 8443
+ 923 8444
+ 8445 113
= 8446 8
+ 54 8445
+ 8448 990
= 8449 372
imp 8447 8450
imp 961 8451
all 8452
all 8453
all 8454
spec 1006 8124 1019
spec 8455 7159 8456
spec 8440 57 8457
spec 8431 8124 8458
spec 8423 0 8459
mp 917 8460 1025
+ 8123 7158
= 8462 8123
+ 8132 7164
= 8464 8132
+ 8193 7223
= 8466 8193
imp 8465 8467
imp 1286 8468
+ 8144 7174
= 8470 8
+ 8200 7230
= 8472 1314
imp 8471 8473
imp 1286 8474
all 8475
+ 8157 7185
= 8477 8
+ 8208 7238
= 8479 372
imp 8478 8480
imp 1319 8481
all 8482
all 8483
+ 8444 113
= 8485 8
+ 54 8444
+ 8487 1063
= 8488 372
imp 8486 8489
imp 1319 8490
all 8491
all 8492
all 8493
spec 1358 8123 1359
spec 8494 7158 8495
spec 8484 1 8496
spec 8476 8123 8497
spec 8469 8 8498
mp 1286 8499 1365
+ 8122 2924
= 8501 8122
+ 8131 2933
= 8503 8131
+ 8235 4828
= 8505 8235
imp 8504 8506
imp 1030 8507
+ 8143 4507
= 8509 8
+ 8242 4835
= 8511 956
imp 8510 8512
imp 1030 8513
all 8514
+ 8156 5317
= 8516 8
+ 8250 7278
= 8518 372
imp 8517 8519
imp 1049 8520
all 8521
all 8522
+ 8443 113
= 8524 8
+ 61 8443
+ 8526 1063
= 8527 372
imp 8525 8528
imp 1049 8529
all 8530
all 8531
all 8532
spec 1079 8122 1092
spec 8533 2924 8534
spec 8523 57 8535
spec 8515 8122 8536
spec 8508 20 8537
mp 1030 8538 1098
+ 8121 2569
= 8540 8121
+ 8130 2581
= 8542 8130
+ 8277 2975
= 8544 8277
imp 8543 8545
imp 1030 8546
+ 8142 2594
= 8548 8
+ 8284 4550
= 8550 956
imp 8549 8551
imp 1030 8552
all 8553
+ 8155 5316
= 8555 8
+ 8292 5459
= 8557 372
imp 8556 8558
imp 1049 8559
all 8560
all 8561
+ 8442 113
= 8563 8
+ 61 8442
+ 8565 1063
= 8566 372
imp 8564 8567
imp 1049 8568
all 8569
all 8570
all 8571
spec 1079 8121 1092
spec 8572 2569 8573
spec 8562 57 8574
spec 8554 8121 8575
spec 8547 113 8576
mp 1030 8577 1098
+ 8120 1601
= 8579 8120
+ 8129 1616
= 8581 8129
+ 8319 2676
= 8583 8319
imp 8582 8584
imp 1030 8585
+ 8141 1633
= 8587 8
+ 8326 2683
= 8589 956
imp 8588 8590
imp 1030 8591
all 8592
+ 8154 5315
= 8594 8
+ 8334 5500
= 8596 372
imp 8595 8597
imp 1049 8598
all 8599
all 8600
+ 8441 113
= 8602 8
+ 61 8441
+ 8604 1063
= 8605 372
imp 8603 8606
imp 1049 8607
all 8608
all 8609
all 8610
spec 1079 8120 1092
spec 8611 1601 8612
spec 8601 57 8613
spec 8593 8120 8614
spec 8586 128 8615
mp 1030 8616 1098
+ 8357 1761
= 8618 8357
imp 7382 8619
imp 1030 8620
+ 8362 1770
= 8622 956
imp 7388 8623
imp 1030 8624
all 8625
+ 8368 5539
= 8627 372
imp 7395 8628
imp 1049 8629
all 8630
all 8631
+ 61 7197
+ 8633 1063
= 8634 372
imp 7403 8635
imp 1049 8636
all 8637
all 8638
all 8639
spec 1079 1302 1092
spec 8640 1600 8641
spec 8632 57 8642
spec 8626 1302 8643
spec 8621 237 8644
mp 1030 8645 1098
mp 7380 8646 7436
mp 8580 8617 8647
mp 8541 8578 8648
mp 8502 8539 8649
mp 8463 8500 8650
mp 8416 8461 8651
= 5192 8413
+ 905 8133
= 5182 8654
+ 8654 0
= 5183 8656
imp 105 8657
imp 8655 8658
= 5211 8
= 5212 11
imp 281 8661
imp 8660 8662
all 8663
= 5236 8
+ 5236 20
= 8666 11
imp 281 8667
imp 8665 8668
all 8669
all 8670
spec 351 5192 687
spec 8671 0 8672
spec 8664 8413 8673
spec 8659 7160 8674
= 5182 0
+ 889 1305
+ 905 8677
+ 54 8678
+ 355 2325
+ 905 8680
+ 54 8681
+ 8679 8682
+ 8678 8681
= 8684 8124
+ 890 1323
+ 355 8686
+ 906 2336
+ 355 8688
+ 8687 8689
= 8690 8133
+ 54 8687
+ 54 8689
+ 8692 8693
= 8694 8419
imp 8691 8695
imp 1286 8696
+ 891 1340
+ 906 8698
+ 918 6293
+ 907 8700
+ 906 8701
+ 8699 8702
= 8703 8
+ 54 8699
+ 54 8702
+ 8705 8706
= 8707 1314
imp 8704 8708
imp 1286 8709
all 8710
+ 962 5650
+ 946 8712
+ 918 8713
+ 907 8714
+ 941 6309
+ 923 8716
+ 907 8717
+ 8715 8718
= 8719 8
+ 54 8715
+ 54 8718
+ 8721 8722
= 8723 372
imp 8720 8724
imp 1319 8725
all 8726
all 8727
+ 982 7198
+ 967 8729
+ 941 8730
+ 923 8731
+ 8732 113
= 8733 8
+ 54 8732
+ 8735 1063
= 8736 372
imp 8734 8737
imp 1319 8738
all 8739
all 8740
all 8741
spec 1358 8678 1359
spec 8742 8681 8743
spec 8728 1 8744
spec 8711 8124 8745
spec 8697 0 8746
mp 1286 8747 1365
+ 8677 8680
= 8749 8123
+ 8686 8688
= 8751 8132
+ 54 8686
+ 54 8688
+ 8753 8754
= 8755 8193
imp 8752 8756
imp 1286 8757
+ 8698 8701
= 8759 8
+ 54 8698
+ 54 8701
+ 8761 8762
= 8763 1314
imp 8760 8764
imp 1286 8765
all 8766
+ 8714 8717
= 8768 8
+ 54 8714
+ 54 8717
+ 8770 8771
= 8772 372
imp 8769 8773
imp 1319 8774
all 8775
all 8776
+ 8731 113
= 8778 8
+ 54 8731
+ 8780 1063
= 8781 372
imp 8779 8782
imp 1319 8783
all 8784
all 8785
all 8786
spec 1358 8677 1359
spec 8787 8680 8788
spec 8777 1 8789
spec 8767 8123 8790
spec 8758 8 8791
mp 1286 8792 1365
+ 1305 2325
= 8794 8122
+ 1323 2336
= 8796 8131
+ 61 1323
+ 8798 2339
= 8799 8235
imp 8797 8800
imp 1030 8801
+ 1340 8700
= 8803 8
+ 61 1340
+ 54 8700
+ 8805 8806
= 8807 956
imp 8804 8808
imp 1030 8809
all 8810
+ 8713 8716
= 8812 8
+ 61 8713
+ 54 8716
+ 8814 8815
= 8816 372
imp 8813 8817
imp 1049 8818
all 8819
all 8820
+ 8730 113
= 8822 8
+ 61 8730
+ 8824 1063
= 8825 372
imp 8823 8826
imp 1049 8827
all 8828
all 8829
all 8830
spec 1079 1305 1092
spec 8831 2325 8832
spec 8821 57 8833
spec 8811 8122 8834
spec 8802 20 8835
mp 1030 8836 1098
+ 1304 2324
= 8838 8121
+ 1322 2335
= 8840 8130
+ 1388 2385
= 8842 8277
imp 8841 8843
imp 917 8844
+ 1339 6293
= 8846 8
+ 61 6293
+ 1398 8848
= 8849 956
imp 8847 8850
imp 917 8851
all 8852
+ 8712 6309
= 8854 8
+ 54 8712
+ 61 6309
+ 8856 8857
= 8858 372
imp 8855 8859
imp 961 8860
all 8861
all 8862
+ 8729 113
= 8864 8
+ 54 8729
+ 8866 990
= 8867 372
imp 8865 8868
imp 961 8869
all 8870
all 8871
all 8872
spec 1006 1304 1019
spec 8873 2324 8874
spec 8863 57 8875
spec 8853 8121 8876
spec 8845 113 8877
mp 917 8878 1025
+ 1303 2323
= 8880 8120
+ 1321 2334
= 8882 8129
+ 1433 2427
= 8884 8319
imp 8883 8885
imp 1030 8886
+ 1338 5966
= 8888 8
+ 1443 6488
= 8890 956
imp 8889 8891
imp 1030 8892
all 8893
+ 5650 5982
= 8895 8
+ 61 5650
+ 8897 6496
= 8898 372
imp 8896 8899
imp 1049 8900
all 8901
all 8902
+ 61 7198
+ 8904 1063
= 8905 372
imp 7364 8906
imp 1049 8907
all 8908
all 8909
all 8910
spec 1079 1303 1092
spec 8911 2323 8912
spec 8903 57 8913
spec 8894 8120 8914
spec 8887 128 8915
mp 1030 8916 1098
+ 1478 2469
= 8918 8357
imp 7382 8919
imp 917 8920
+ 1488 6206
= 8922 956
imp 7388 8923
imp 917 8924
all 8925
+ 5882 6214
= 8927 372
imp 7395 8928
imp 961 8929
all 8930
all 8931
+ 7404 990
= 8933 372
imp 7403 8934
imp 961 8935
all 8936
all 8937
all 8938
spec 1006 1302 1019
spec 8939 1600 8940
spec 8932 57 8941
spec 8926 1302 8942
spec 8921 237 8943
mp 917 8944 1025
mp 7380 8945 7436
mp 8881 8917 8946
mp 8839 8879 8947
mp 8795 8837 8948
mp 8750 8793 8949
mp 8685 8748 8950
= 837 8682
= 5191 8679
+ 905 8687
= 5181 8954
= 1258 0
+ 8954 0
= 5182 8957
imp 8956 8958
imp 8955 8959
= 5210 8
= 588 0
= 5211 11
imp 8962 8963
imp 8961 8964
all 8965
= 5235 8
+ 5235 20
= 8968 11
imp 281 8969
imp 8967 8970
all 8971
all 8972
spec 351 5191 687
spec 8973 837 8974
spec 8966 8679 8975
spec 8960 8682 8976
= 5181 0
+ 889 1605
+ 905 8979
+ 54 8980
+ 8981 6679
+ 8980 6678
= 8983 8678
+ 890 1620
+ 355 8985
+ 8986 6687
= 8987 8687
+ 54 8986
+ 8989 6692
= 8990 8692
imp 8988 8991
imp 1286 8992
+ 891 5631
+ 906 8994
+ 8995 6699
= 8996 8
+ 54 8995
+ 8998 6704
= 8999 1314
imp 8997 9000
imp 1286 9001
all 9002
+ 918 5652
+ 907 9004
+ 9005 6713
= 9006 8
+ 54 9005
+ 9008 6719
= 9009 372
imp 9007 9010
imp 1319 9011
all 9012
all 9013
+ 941 7200
+ 923 9015
+ 9016 113
= 9017 8
+ 54 9016
+ 9019 1063
= 9020 372
imp 9018 9021
imp 1319 9022
all 9023
all 9024
all 9025
spec 1358 8980 1359
spec 9026 6678 9027
spec 9014 1 9028
spec 9003 8678 9029
spec 8993 0 9030
mp 1286 9031 1365
+ 8979 6677
= 9033 8677
+ 8985 6686
= 9035 8686
+ 54 8985
+ 9037 6752
= 9038 8753
imp 9036 9039
imp 1286 9040
+ 8994 6698
= 9042 8
+ 54 8994
+ 9044 6760
= 9045 1314
imp 9043 9046
imp 1286 9047
all 9048
+ 9004 6712
= 9050 8
+ 54 9004
+ 9052 6769
= 9053 372
imp 9051 9054
imp 1319 9055
all 9056
all 9057
+ 9015 113
= 9059 8
+ 54 9015
+ 9061 1063
= 9062 372
imp 9060 9063
imp 1319 9064
all 9065
all 9066
all 9067
spec 1358 8979 1359
spec 9068 6677 9069
spec 9058 1 9070
spec 9049 8677 9071
spec 9041 8 9072
mp 1286 9073 1365
+ 1605 1603
= 9075 1305
+ 1620 1618
= 9077 1323
+ 61 1620
+ 9079 1623
= 9080 8798
imp 9078 9081
imp 1030 9082
+ 5631 1635
= 9084 8
+ 61 5631
+ 9086 1638
= 9087 956
imp 9085 9088
imp 1030 9089
all 9090
+ 5652 6711
= 9092 8
+ 61 5652
+ 9094 6807
= 9095 372
imp 9093 9096
imp 1049 9097
all 9098
all 9099
+ 61 7200
+ 9101 1063
= 9102 372
imp 7286 9103
imp 1049 9104
all 9105
all 9106
all 9107
spec 1079 1605 1092
spec 9108 1603 9109
spec 9100 57 9110
spec 9091 1305 9111
spec 9083 20 9112
mp 1030 9113 1098
+ 1604 1602
= 9115 1304
+ 1619 1617
= 9117 1322
+ 1674 1673
= 9119 1388
imp 9118 9120
imp 1286 9121
+ 5630 1634
= 9123 8
+ 5789 1683
= 9125 1314
imp 9124 9126
imp 1286 9127
all 9128
+ 5651 6313
= 9130 8
+ 5798 6845
= 9132 372
imp 9131 9133
imp 1319 9134
all 9135
all 9136
spec 7333 1602 7334
spec 9137 1 9138
spec 9129 1304 9139
spec 9122 113 9140
mp 1286 9141 1365
+ 1719 1718
= 9143 1433
imp 7343 9144
imp 917 9145
+ 5833 1728
= 9147 956
imp 7349 9148
imp 917 9149
all 9150
+ 5842 6497
= 9152 372
imp 7356 9153
imp 961 9154
all 9155
all 9156
+ 7365 990
= 9158 372
imp 7364 9159
imp 961 9160
all 9161
all 9162
all 9163
spec 1006 1303 1019
spec 9164 1601 9165
spec 9157 57 9166
spec 9151 1303 9167
spec 9146 128 9168
mp 917 9169 1025
mp 7341 9170 7437
mp 9116 9142 9171
mp 9076 9114 9172
mp 9034 9074 9173
mp 8984 9032 9174
= 5190 8981
+ 905 8986
= 5180 9177
+ 9177 0
= 5181 9179
imp 2773 9180
imp 9178 9181
= 5209 8
= 5210 11
imp 5053 9184
imp 9183 9185
all 9186
= 5234 8
+ 5234 20
= 9189 11
imp 281 9190
imp 9188 9191
all 9192
all 9193
spec 351 5190 687
spec 9194 128 9195
spec 9187 8981 9196
spec 9182 6679 9197
= 5180 0
+ 5274 7157
+ 5273 5606
= 9201 8980
+ 5281 5616
= 9203 8986
+ 5287 7168
= 9205 8989
imp 9204 9206
imp 1286 9207
+ 5296 5633
= 9209 8
+ 5300 7178
= 9211 1314
imp 9210 9212
imp 1286 9213
all 9214
+ 5319 5654
= 9216 8
+ 5323 7189
= 9218 372
imp 9217 9219
imp 1319 9220
all 9221
all 9222
+ 1631 6727
+ 967 9224
+ 941 9225
+ 923 9226
+ 9227 113
= 9228 8
+ 54 9227
+ 9230 1063
= 9231 372
imp 9229 9232
imp 1319 9233
all 9234
all 9235
all 9236
spec 1358 5273 1359
spec 9237 5606 9238
spec 9223 1 9239
spec 9215 8980 9240
spec 9208 0 9241
mp 1286 9242 1365
+ 5272 5605
= 9244 8979
+ 5280 5615
= 9246 8985
+ 5358 5693
= 9248 9037
imp 9247 9249
imp 1286 9250
+ 5295 5632
= 9252 8
+ 5367 5701
= 9254 1314
imp 9253 9255
imp 1286 9256
all 9257
+ 5318 5653
= 9259 8
+ 5376 5710
= 9261 372
imp 9260 9262
imp 1319 9263
all 9264
all 9265
+ 9226 113
= 9267 8
+ 54 9226
+ 9269 1063
= 9270 372
imp 9268 9271
imp 1319 9272
all 9273
all 9274
all 9275
spec 1358 5272 1359
spec 9276 5605 9277
spec 9266 1 9278
spec 9258 8979 9279
spec 9251 8 9280
mp 1286 9281 1365
+ 2924 1605
= 9283 1605
+ 2933 1620
= 9285 1620
+ 2936 1624
= 9287 9079
imp 9286 9288
imp 1030 9289
+ 4507 5631
= 9291 8
+ 4510 5745
= 9293 956
imp 9292 9294
imp 1030 9295
all 9296
+ 5317 5652
= 9298 8
+ 5418 5754
= 9300 372
imp 9299 9301
imp 1049 9302
all 9303
all 9304
+ 9225 113
= 9306 8
+ 61 9225
+ 9308 1063
= 9309 372
imp 9307 9310
imp 1049 9311
all 9312
all 9313
all 9314
spec 1079 2924 1092
spec 9315 1605 9316
spec 9305 57 9317
spec 9297 1605 9318
spec 9290 20 9319
mp 1030 9320 1098
+ 2569 1604
= 9322 1604
+ 2581 1619
= 9324 1619
+ 2975 1674
= 9326 1674
imp 9325 9327
imp 1286 9328
+ 2594 5630
= 9330 8
+ 4550 5789
= 9332 1314
imp 9331 9333
imp 1286 9334
all 9335
+ 5316 5651
= 9337 8
+ 5459 5798
= 9339 372
imp 9338 9340
imp 1319 9341
all 9342
all 9343
+ 9224 113
= 9345 8
+ 54 9224
+ 9347 1063
= 9348 372
imp 9346 9349
imp 1319 9350
all 9351
all 9352
all 9353
spec 1358 2569 1359
spec 9354 1604 9355
spec 9344 1 9356
spec 9336 1604 9357
spec 9329 113 9358
mp 1286 9359 1365
= 1707 1303
= 1716 1321
+ 2676 1719
= 9363 1719
imp 9362 9364
imp 1286 9365
+ 1633 1338
= 9367 8
+ 2683 5833
= 9369 1314
imp 9368 9370
imp 1286 9371
all 9372
+ 5315 5650
= 9374 8
+ 5500 5842
= 9376 372
imp 9375 9377
imp 1319 9378
all 9379
all 9380
+ 54 6727
+ 9382 1063
= 9383 372
imp 6890 9384
imp 1319 9385
all 9386
all 9387
all 9388
spec 1358 1601 1359
spec 9389 1303 9390
spec 9381 1 9391
spec 9373 1303 9392
spec 9366 128 9393
mp 1286 9394 1365
= 1751 1302
= 1759 1320
= 1762 1478
imp 9397 9398
imp 1286 9399
+ 1632 1337
= 9401 8
+ 1770 1488
= 9403 1314
imp 9402 9404
imp 1286 9405
all 9406
+ 5314 5649
= 9408 8
+ 5539 5882
= 9410 372
imp 9409 9411
imp 1319 9412
all 9413
all 9414
spec 6926 1302 6927
spec 9415 1 9416
spec 9407 1302 9417
spec 9400 237 9418
mp 1286 9419 1365
spec 1788 362 1811
mp 917 9421 1025
mp 917 9422 1025
mp 9396 9420 9423
mp 9361 9395 9424
mp 9323 9360 9425
mp 9284 9321 9426
mp 9245 9282 9427
mp 9202 9243 9428
= 113 7915
+ 7915 0
= 5180 9431
imp 7467 9432
imp 9430 9433
= 564 0
= 5209 11
imp 9435 9436
imp 625 9437
all 9438
spec 1839 831 1840
spec 9439 5274 9440
spec 9434 7157 9441
mp 5571 9442 7958
mp 7444 9443 7850
subst 9199 9200 8981 9429 9444
mp 9176 9198 9445
mp 6940 9446 7039
subst 8978 8982 8679 9175 9447
mp 8953 8977 9448
+ 6682 6274
+ 6681 6273
= 9451 8681
+ 6689 6282
= 9453 8689
+ 6693 6287
= 9455 8693
imp 9454 9456
imp 1286 9457
+ 6701 6296
= 9459 8
+ 6705 6302
= 9461 1314
imp 9460 9462
imp 1286 9463
all 9464
+ 6716 6312
= 9466 8
+ 6720 6319
= 9468 372
imp 9467 9469
imp 1319 9470
all 9471
all 9472
+ 962 9224
+ 946 9474
+ 923 9475
+ 9476 113
= 9477 8
+ 54 9476
+ 9479 1063
= 9480 372
imp 9478 9481
imp 1319 9482
all 9483
all 9484
all 9485
spec 1358 6681 1359
spec 9486 6273 9487
spec 9473 1 9488
spec 9465 8681 9489
spec 9458 0 9490
mp 1286 9491 1365
+ 6680 6272
= 9493 8680
+ 6688 6281
= 9495 8688
+ 6753 6351
= 9497 8754
imp 9496 9498
imp 1286 9499
+ 6700 6295
= 9501 8
+ 6761 6359
= 9503 1314
imp 9502 9504
imp 1286 9505
all 9506
+ 6715 6311
= 9508 8
+ 6770 6368
= 9510 372
imp 9509 9511
imp 1319 9512
all 9513
all 9514
+ 9475 113
= 9516 8
+ 54 9475
+ 9518 1063
= 9519 372
imp 9517 9520
imp 1319 9521
all 9522
all 9523
all 9524
spec 1358 6680 1359
spec 9525 6272 9526
spec 9515 1 9527
spec 9507 8680 9528
spec 9500 8 9529
mp 1286 9530 1365
= 2572 2325
= 2584 2336
= 2588 2339
imp 9533 9534
imp 1286 9535
+ 2595 6294
= 9537 8
+ 2598 6402
= 9539 1314
imp 9538 9540
imp 1286 9541
all 9542
+ 6714 6310
= 9544 8
+ 6808 6411
= 9546 372
imp 9545 9547
imp 1319 9548
all 9549
all 9550
+ 9474 113
= 9552 8
+ 54 9474
+ 9554 1063
= 9555 372
imp 9553 9556
imp 1319 9557
all 9558
all 9559
all 9560
spec 1358 2570 1359
spec 9561 2571 9562
spec 9551 1 9563
spec 9543 2325 9564
spec 9536 20 9565
mp 1286 9566 1365
= 2622 2324
= 2631 2335
= 2635 2385
imp 9569 9570
imp 1030 9571
+ 2594 6293
= 9573 8
+ 2643 6445
= 9575 956
imp 9574 9576
imp 1030 9577
all 9578
+ 5316 6309
= 9580 8
+ 6846 6454
= 9582 372
imp 9581 9583
imp 1049 9584
all 9585
all 9586
+ 61 9224
+ 9588 1063
= 9589 372
imp 9346 9590
imp 1049 9591
all 9592
all 9593
all 9594
spec 1079 2569 1092
spec 9595 2324 9596
spec 9587 57 9597
spec 9579 2324 9598
spec 9572 113 9599
mp 1030 9600 1098
= 2666 2323
= 2674 2334
= 2677 2427
imp 9603 9604
imp 1286 9605
+ 1633 5966
= 9607 8
+ 2683 6488
= 9609 1314
imp 9608 9610
imp 1286 9611
all 9612
+ 5315 5982
= 9614 8
+ 5500 6496
= 9616 372
imp 9615 9617
imp 1319 9618
all 9619
all 9620
spec 9389 2323 9390
spec 9621 1 9622
spec 9613 2323 9623
spec 9606 128 9624
mp 1286 9625 1365
= 2714 2469
imp 6519 9627
imp 917 9628
+ 1770 6206
= 9630 956
imp 6525 9631
imp 917 9632
all 9633
+ 5539 6214
= 9635 372
imp 6532 9636
imp 961 9637
all 9638
all 9639
+ 6919 990
= 9641 372
imp 6223 9642
imp 961 9643
all 9644
all 9645
all 9646
spec 1006 1600 1019
spec 9647 1600 9648
spec 9640 57 9649
spec 9634 1600 9650
spec 9629 237 9651
mp 917 9652 1025
mp 6518 9653 6546
mp 9602 9626 9654
mp 9568 9601 9655
mp 9532 9567 9656
mp 9494 9531 9657
mp 9452 9492 9658
= 128 7041
+ 7041 0
= 1258 9661
imp 5053 9662
imp 9660 9663
= 539 0
= 588 11
imp 9665 9666
imp 1833 9667
all 9668
= 4366 11
imp 281 9670
imp 2156 9671
all 9672
all 9673
spec 351 113 687
spec 9674 237 9675
spec 9669 6682 9676
spec 9664 6274 9677
mp 6939 9678 7112
mp 6554 9679 6675
subst 8956 9450 8682 9659 9680
mp 8952 9449 9681
subst 8676 8683 8413 8951 9682
mp 8653 8675 9683
mp 7443 9684 7909
subst 8398 8414 8125 8652 9685
mp 8395 8412 9686
subst 8119 8126 5266 8394 9687
spec 353 5193 687
subst 8116 8117 5266 9688 9689
mp 8092 8115 9690
= 1 7159
spec 4920 7159 4921
= 1 7158
spec 4925 7158 4926
= 1 2924
spec 4930 2924 4931
= 1 2569
spec 4935 2569 4936
= 1 1601
spec 4940 1601 4941
= 1 1600
= 1 2284
imp 4918 9703
spec 7134 1 7135
spec 9704 1600 9705
= 1 7131
imp 4918 9707
spec 7143 1 7144
spec 9708 1 9709
mp 4938 9710 4944
mp 9702 9706 9711
mp 9700 9701 9712
mp 9698 9699 9713
mp 9696 9697 9714
mp 9694 9695 9715
mp 9692 9693 9716
mp 8091 9691 9717
subst 5263 7965 5266 8090 9718
subst 5263 5266 5254 7963 9719
mp 5260 5261 9720
intro 9721
mp 5208 5258 9722
+ 5198 0
= 9724 5182
imp 9725 95
all 9726
imp 9727 95
+ 5217 0
= 9729 5211
imp 9730 95
all 9731
imp 9732 95
+ 5211 8
= 5223 9734
imp 9735 95
all 9736
imp 9737 95
imp 788 9738
imp 9733 9739
+ 5587 0
= 9741 5236
imp 9742 95
all 9743
imp 9744 95
+ 5589 0
+ 5236 8
= 9746 9747
imp 9748 95
all 9749
imp 9750 95
imp 109 9751
imp 9745 9752
all 9753
+ 533 5049
+ 9755 57
+ 700 128
+ 9756 9757
+ 9758 0
= 9759 113
imp 9760 95
all 9761
imp 9762 95
+ 9758 20
+ 9764 0
= 9765 136
imp 9766 95
all 9767
imp 9768 95
imp 109 9769
imp 9763 9770
all 9771
all 9772
spec 145 5253 687
spec 9773 5192 9774
spec 9754 20 9775
spec 9740 0 9776
+ 5197 0
= 9778 1258
imp 9779 95
all 9780
imp 9781 95
+ 5196 0
= 9783 5181
imp 9784 95
all 9785
imp 9786 95
+ 5216 0
= 9788 5210
imp 9789 95
all 9790
imp 9791 95
+ 578 0
= 9793 8
imp 9794 95
all 9795
imp 9796 95
+ 5210 8
= 9729 9798
imp 9799 95
all 9800
imp 9801 95
imp 9797 9802
imp 9792 9803
+ 5585 0
= 9805 5235
imp 9806 95
all 9807
imp 9808 95
+ 5930 0
+ 5235 8
= 9810 9811
imp 9812 95
all 9813
imp 9814 95
imp 109 9815
imp 9809 9816
all 9817
+ 9756 0
= 9819 113
imp 9820 95
all 9821
imp 9822 95
+ 9756 20
+ 9824 0
= 9825 136
imp 9826 95
all 9827
imp 9828 95
imp 109 9829
imp 9823 9830
all 9831
all 9832
spec 145 5252 687
spec 9833 5191 9834
spec 9818 4339 9835
spec 9804 837 9836
= 221 237
imp 9838 95
all 9839
imp 9840 95
+ 5195 0
= 9842 5180
imp 9843 95
all 9844
imp 9845 95
+ 5215 0
= 9847 5209
imp 9848 95
all 9849
imp 9850 95
+ 5209 8
= 9788 9852
imp 9853 95
all 9854
imp 9855 95
imp 225 9856
imp 9851 9857
+ 5584 0
= 9859 5234
imp 9860 95
all 9861
imp 9862 95
+ 6261 0
+ 5234 8
= 9864 9865
imp 9866 95
all 9867
imp 9868 95
imp 109 9869
imp 9863 9870
all 9871
+ 9755 0
= 9873 113
imp 9874 95
all 9875
imp 9876 95
+ 9755 20
+ 9878 0
= 9879 136
imp 9880 95
all 9881
imp 9882 95
imp 109 9883
imp 9877 9884
all 9885
all 9886
spec 145 5251 687
spec 9887 5190 9888
spec 9872 57 9889
spec 9858 128 9890
+ 856 0
= 9892 858
imp 9893 95
all 9894
imp 9895 95
= 558 128
imp 9897 95
all 9898
imp 9899 95
+ 363 0
= 9901 8
imp 9902 95
all 9903
imp 9904 95
+ 128 8
= 9847 9906
imp 9907 95
all 9908
imp 9909 95
imp 9905 9910
imp 9900 9911
+ 6568 0
+ 237 8
= 9913 9914
imp 9915 95
all 9916
imp 9917 95
imp 109 9918
imp 684 9919
all 9920
= 710 113
imp 9922 95
all 9923
imp 9924 95
+ 7740 0
= 9926 136
imp 9927 95
all 9928
imp 9929 95
imp 109 9930
imp 9925 9931
all 9932
all 9933
spec 145 237 687
spec 9934 20 9935
spec 9921 365 9936
spec 9912 831 9937
mp 4365 9938 687
imp 6557 9905
spec 111 365 687
spec 9940 831 9941
mp 5135 9942 687
mp 9896 9939 9943
mp 9846 9891 9944
= 57 128
imp 2151 225
spec 111 57 687
spec 9947 128 9948
= 0 237
refl 128
law 9951
subst 9950 128 57 687 9952
mp 9946 9949 9953
mp 9841 9945 9954
mp 9787 9837 9955
imp 5918 9797
spec 111 4339 687
spec 9957 837 9958
mp 5136 9959 687
mp 9782 9956 9960
mp 9728 9777 9961
imp 632 788
spec 111 20 687
spec 9963 0 9964
mp 281 9965 687
mp 122 9962 9966
mp 5204 9723 9967
mp 5189 5194 9968
intro 9969
mp 5171 5179 9970
mp 5154 5166 9971
s 362
+ 9973 0
= 9974 20
imp 9975 95
all 9976
imp 9977 95
imp 9978 95
= 541 8
imp 9980 95
all 9981
imp 9982 95
imp 9983 95
imp 9984 5162
spec 343 237 687
spec 9985 8 9986
mp 9979 9987 9970
mp 5150 9972 9988
intro 9989
intro 9990
intro 9991
intro 9992
intro 9993
gen 9994
gen 9995
gen 9996
gen 9997
gen 9998
gen 9999
gen 10000
spec 5146 563 10001
spec 5134 539 10002
spec 5119 362 10003
spec 5099 237 10004
spec 5079 128 10005
spec 5060 113 10006
spec 5043 8 10007
mp 684 10008 687
mp 565 10009 687
mp 669 10010 687
mp 589 10011 687
mp 625 10012 687
intro 10013
s 563
+ 10015 0
= 10016 534
imp 10017 95
all 10018
imp 10019 95
s 533
+ 10021 0
= 10022 700
imp 10023 95
all 10024
imp 10025 95
= 11 700
imp 10027 95
all 10028
imp 10029 95
+ 8 533
s 10031
+ 10032 0
+ 700 700
= 10033 10034
imp 10035 95
all 10036
imp 10037 95
imp 10030 10038
imp 10026 10039
= 161 721
imp 10041 95
all 10042
imp 10043 95
= 11 721
imp 10045 95
all 10046
imp 10047 95
+ 8 20
s 10049
+ 10050 0
+ 721 721
= 10051 10052
imp 10053 95
all 10054
imp 10055 95
imp 10048 10056
imp 10044 10057
all 10058
+ 113 57
= 161 10060
imp 10061 95
all 10062
imp 10063 95
= 11 10060
imp 10065 95
all 10066
imp 10067 95
+ 10060 10060
= 10051 10069
imp 10070 95
all 10071
imp 10072 95
imp 10068 10073
imp 10064 10074
all 10075
all 10076
+ 10069 0
= 10078 10049
imp 10079 95
all 10080
imp 10081 95
imp 10082 95
+ 766 766
+ 10084 0
= 10085 8
imp 10086 95
all 10087
imp 10088 95
imp 10089 95
= 10 10084
imp 10091 95
all 10092
imp 10093 95
imp 10090 10094
+ 20 57
+ 10096 10096
spec 233 10097 687
spec 10095 16 10098
+ 10069 10049
s 10100
+ 10101 0
= 10102 10100
imp 10103 95
all 10104
imp 10105 95
+ 10097 16
spec 173 10107 687
+ 160 8
+ 10109 10069
+ 10110 0
= 10111 10100
imp 10112 95
all 10113
imp 10114 95
= 10102 10110
imp 10116 95
all 10117
imp 10118 95
+ 20 113
+ 10084 10120
s 10121
+ 10122 0
+ 258 20
+ 10124 10084
= 10123 10125
imp 10126 95
all 10127
imp 10128 95
+ 10125 0
= 10130 8
imp 10131 95
all 10132
imp 10133 95
= 10123 8
imp 10135 95
all 10136
imp 10137 95
imp 10134 10138
imp 10129 10139
+ 768 768
+ 113 128
+ 10141 10142
s 10143
+ 10144 0
= 10145 20
imp 10146 95
all 10147
imp 10148 95
= 10145 8
imp 10150 95
all 10151
imp 10152 95
imp 109 10153
imp 10149 10154
all 10155
+ 10 10097
s 10107
spec 126 10158 687
spec 10156 10157 10159
spec 10140 10107 10160
+ 10158 1
= 10162 10157
spec 10117 1 687
+ 10101 1
= 10165 0
* 609 20
+ 10167 892
+ 888 10168
+ 61 10169
= 0 10110
= 10110 0
+ 355 57
+ 888 10173
+ 61 10174
+ 10167 609
+ 905 10176
+ 54 10177
+ 10175 10178
+ 10174 10177
= 10180 10169
+ 906 57
+ 889 10182
* 609 113
+ 10184 609
+ 355 10185
+ 10183 10186
+ 10184 892
+ 889 10188
= 10187 10189
+ 61 10183
+ 54 10186
+ 10191 10192
+ 61 10189
= 10193 10194
imp 10190 10195
imp 1030 10196
* 609 128
+ 10198 609
+ 906 10199
+ 1278 10200
= 10201 8
+ 61 1278
+ 54 10200
+ 10203 10204
= 10205 956
imp 10202 10206
imp 1030 10207
all 10208
* 609 237
+ 10210 609
+ 907 10211
+ 1291 10212
= 10213 8
+ 61 1291
+ 54 10212
+ 10215 10216
= 10217 372
imp 10214 10218
imp 1049 10219
all 10220
all 10221
+ 1306 113
= 10223 8
+ 61 1306
+ 10225 1063
= 10226 372
imp 10224 10227
imp 1049 10228
all 10229
all 10230
all 10231
spec 1079 10174 1092
spec 10232 10177 10233
spec 10222 57 10234
spec 10209 10169 10235
spec 10197 0 10236
mp 1030 10237 1098
+ 10173 10176
= 10239 10168
+ 10182 10185
= 10241 10188
+ 61 10182
+ 54 10185
+ 10243 10244
+ 61 10188
= 10245 10246
imp 10242 10247
imp 1030 10248
+ 908 10199
= 10250 8
+ 61 908
+ 54 10199
+ 10252 10253
= 10254 956
imp 10251 10255
imp 1030 10256
all 10257
+ 924 10211
= 10259 8
+ 54 10211
+ 1462 10261
= 10262 372
imp 10260 10263
imp 1049 10264
all 10265
all 10266
+ 947 113
= 10268 8
+ 1470 1063
= 10270 372
imp 10269 10271
imp 1049 10272
all 10273
all 10274
all 10275
spec 1079 10173 1092
spec 10276 10176 10277
spec 10267 57 10278
spec 10258 10168 10279
spec 10249 8 10280
mp 1030 10281 1098
+ 1 609
= 10283 609
* 609 0
+ 10285 609
+ 1195 10286
+ 10285 892
= 10287 10288
imp 3471 10289
imp 10284 10290
+ 10285 8
= 10287 10292
imp 3476 10293
imp 10284 10294
all 10295
= 10283 20
= 10287 372
imp 3476 10298
imp 10297 10299
all 10300
all 10301
+ 10285 113
+ 1195 10303
= 10304 372
imp 1520 10305
imp 10297 10306
all 10307
all 10308
all 10309
+ 998 10303
= 10311 372
imp 366 10312
imp 10297 10313
all 10314
all 10315
all 10316
all 10317
spec 1017 609 1018
spec 10318 57 10319
spec 10310 609 10320
spec 10302 609 10321
spec 10296 892 10322
spec 10291 20 10323
spec 6 609 687
mp 10284 10324 10325
mp 3471 10326 3504
mp 10240 10282 10327
mp 10181 10238 10328
= 10097 10178
= 10 10175
+ 888 10183
= 10109 10332
= 10069 0
+ 10332 0
= 10110 10335
imp 10334 10336
imp 10333 10337
= 10124 8
= 10084 0
= 10125 11
imp 10340 10341
imp 10339 10342
all 10343
+ 235 113
= 10345 8
+ 10345 20
= 10347 11
imp 281 10348
imp 10346 10349
all 10350
all 10351
spec 351 10 687
spec 10352 10097 10353
spec 10344 10175 10354
spec 10338 10178 10355
= 10109 0
+ 54 10174
+ 355 1
+ 905 10359
+ 61 10360
+ 10358 10361
+ 10174 10360
= 10363 10174
+ 906 1
+ 355 10365
+ 10183 10366
= 10367 10183
+ 54 10183
+ 61 10366
+ 10369 10370
= 10371 10191
imp 10368 10372
imp 917 10373
+ 1278 1576
= 10375 8
+ 54 1278
+ 61 1576
+ 10377 10378
= 10379 956
imp 10376 10380
imp 917 10381
all 10382
+ 1291 1587
= 10384 8
+ 1417 1701
= 10386 372
imp 10385 10387
imp 961 10388
all 10389
all 10390
+ 1425 990
= 10392 372
imp 10224 10393
imp 961 10394
all 10395
all 10396
all 10397
spec 1006 10174 1019
spec 10398 10360 10399
spec 10391 57 10400
spec 10383 10174 10401
spec 10374 0 10402
mp 917 10403 1025
+ 10173 10359
= 10405 10173
+ 10182 10365
= 10407 10182
+ 54 10365
+ 10243 10409
= 10410 10243
imp 10408 10411
imp 1030 10412
= 2450 8
+ 54 1575
+ 10252 10415
= 10416 956
imp 10414 10417
imp 1030 10418
all 10419
= 2452 8
+ 1462 1746
= 10422 372
imp 10421 10423
imp 1049 10424
all 10425
all 10426
spec 10276 10359 10277
spec 10427 57 10428
spec 10420 10173 10429
spec 10413 8 10430
mp 1030 10431 1098
spec 2495 20 2516
mp 1286 10433 1365
mp 1030 10434 1098
mp 10406 10432 10435
mp 10364 10404 10436
= 0 10361
= 9 10358
+ 905 10183
= 160 10440
+ 10440 0
= 10109 10442
imp 105 10443
imp 10441 10444
= 258 8
= 10124 11
imp 281 10447
imp 10446 10448
all 10449
= 235 8
+ 235 20
= 10452 11
imp 281 10453
imp 10451 10454
all 10455
all 10456
spec 351 9 687
spec 10457 0 10458
spec 10450 10358 10459
spec 10445 10361 10460
= 2539 0
+ 905 10173
+ 54 10463
+ 888 10359
+ 54 10465
+ 10464 10466
+ 10463 10465
= 10468 10174
+ 355 10182
+ 889 10365
+ 10470 10471
= 10472 10183
+ 54 10470
+ 54 10471
+ 10474 10475
= 10476 10369
imp 10473 10477
imp 1286 10478
= 2408 8
+ 54 909
+ 54 2306
+ 10481 10482
= 10483 1314
imp 10480 10484
imp 1286 10485
all 10486
= 2410 8
= 2413 372
imp 10488 10489
imp 1319 10490
all 10491
all 10492
+ 948 113
= 10494 8
+ 1114 1063
= 10496 372
imp 10495 10497
imp 1319 10498
all 10499
all 10500
all 10501
spec 1358 10463 1359
spec 10502 10465 10503
spec 10493 1 10504
spec 10487 10174 10505
spec 10479 0 10506
mp 1286 10507 1365
+ 54 10182
+ 61 10365
+ 10509 10510
= 10511 10243
imp 10408 10512
imp 917 10513
+ 54 908
+ 61 1575
+ 10515 10516
= 10517 956
imp 10414 10518
imp 917 10519
all 10520
= 2455 372
imp 10421 10522
imp 961 10523
all 10524
all 10525
+ 1160 990
= 10527 372
imp 10269 10528
imp 961 10529
all 10530
all 10531
all 10532
spec 1006 10173 1019
spec 10533 10359 10534
spec 10526 57 10535
spec 10521 10173 10536
spec 10514 8 10537
mp 917 10538 1025
mp 10406 10539 10435
mp 10469 10508 10540
= 8 10466
= 57 10464
+ 905 10470
= 57 10544
+ 10544 0
= 2539 10546
imp 281 10547
imp 10545 10548
= 1519 11
imp 632 10550
imp 2532 10551
all 10552
spec 2544 8 2545
spec 10553 10464 10554
spec 10549 10466 10555
= 57 10463
spec 2247 10463 2249
= 57 10173
spec 2253 10173 2259
spec 2263 57 2269
mp 2281 10561 2292
mp 10559 10560 10562
mp 10557 10558 10563
mp 10543 10556 10564
+ 905 10471
= 0 10566
= 10566 0
+ 1 10465
+ 1 10471
= 10570 5
= 10471 0
+ 8 10359
+ 20 10365
= 10574 28
= 10365 0
= 10365 2
refl 10359
law 10578
subst 10577 355 1 2216 10579
subst 10576 1285 1 1864 10580
refl 10573
law 10582
subst 10575 10359 1 10581 10583
+ 0 10365
= 10471 10585
refl 10465
law 10587
subst 10586 888 8 2819 10588
subst 10572 10573 2795 10584 10589
subst 10572 2795 8 2797 10590
refl 10569
law 10592
subst 10571 10465 8 10591 10593
+ 0 10471
= 10566 10595
refl 10466
law 10597
subst 10596 54 1 1913 10598
subst 10568 10569 2789 10594 10599
subst 10568 2789 8 2790 10600
subst 10567 10466 8 10601 10598
mp 10542 10565 10602
subst 10462 10467 10358 10541 10603
spec 353 8 687
subst 1252 2909 10358 10604 10605
mp 10439 10461 10606
+ 888 10366
= 0 10608
= 10608 0
+ 0 10360
+ 8 10366
= 10612 11
= 10366 0
+ 1 10359
+ 1 10365
= 10616 5
refl 10615
law 10618
subst 10617 10359 1 10581 10619
= 10366 10585
refl 10360
law 10622
subst 10621 905 1 1902 10623
subst 10614 10615 1285 10620 10624
subst 10614 1285 1 1864 10625
refl 10611
law 10627
subst 10613 10360 1 10626 10628
+ 0 10366
= 10608 10630
refl 10361
law 10632
subst 10631 61 0 3089 10633
subst 10610 10611 2 10629 10634
subst 10610 2 0 3067 10635
subst 10609 10361 0 10636 10633
mp 10438 10607 10637
subst 10357 10362 10175 10437 10638
mp 10331 10356 10639
+ 889 57
+ 905 10641
+ 54 10642
+ 10643 10643
+ 10642 10642
= 10645 10177
+ 890 57
+ 355 10647
+ 10648 10648
= 10649 10186
+ 54 10648
+ 10651 10651
= 10652 10192
imp 10650 10653
imp 1286 10654
+ 1274 1274
= 10656 8
+ 54 1274
+ 10658 10658
= 10659 1314
imp 10657 10660
imp 1286 10661
all 10662
+ 1288 1288
= 10664 8
+ 1702 1702
= 10666 372
imp 10665 10667
imp 1319 10668
all 10669
all 10670
+ 1303 113
= 10672 8
+ 1710 1063
= 10674 372
imp 10673 10675
imp 1319 10676
all 10677
all 10678
all 10679
spec 1358 10642 1359
spec 10680 10642 10681
spec 10671 1 10682
spec 10663 10177 10683
spec 10655 0 10684
mp 1286 10685 1365
+ 10641 10641
= 10687 10176
+ 10647 10647
= 10689 10185
+ 54 10647
+ 10691 10691
= 10692 10244
imp 10690 10693
imp 1286 10694
+ 1273 1273
= 10696 8
+ 54 1273
+ 10698 10698
= 10699 1314
imp 10697 10700
imp 1286 10701
all 10702
+ 1287 1287
= 10704 8
+ 1461 1461
= 10706 372
imp 10705 10707
imp 1319 10708
all 10709
all 10710
+ 1302 113
= 10712 8
+ 1469 1063
= 10714 372
imp 10713 10715
imp 1319 10716
all 10717
all 10718
all 10719
spec 1358 10641 1359
spec 10720 10641 10721
spec 10711 1 10722
spec 10703 10176 10723
spec 10695 8 10724
mp 1286 10725 1365
+ 1504 1504
= 10727 10286
imp 1503 10728
imp 1503 10729
= 10727 10292
imp 1509 10731
imp 1503 10732
all 10733
= 1502 20
= 10727 372
imp 1509 10736
imp 10735 10737
all 10738
all 10739
+ 1504 990
= 10741 372
imp 1520 10742
imp 10735 10743
all 10744
all 10745
all 10746
+ 1071 990
= 10748 372
imp 366 10749
imp 10735 10750
all 10751
all 10752
all 10753
all 10754
spec 1090 57 1091
spec 10755 57 10756
spec 10747 57 10757
spec 10740 609 10758
spec 10734 609 10759
spec 10730 20 10760
mp 1503 10761 1542
mp 1503 10762 1542
mp 10688 10726 10763
mp 10646 10686 10764
= 10096 10643
+ 905 10648
= 10060 10767
= 10060 0
+ 10767 0
= 10069 10770
imp 10769 10771
imp 10768 10772
= 766 8
= 766 0
= 10084 11
imp 10775 10776
imp 10774 10777
all 10778
= 768 8
+ 768 20
= 10781 11
imp 281 10782
imp 10780 10783
all 10784
all 10785
spec 351 10096 687
spec 10786 10096 10787
spec 10779 10643 10788
spec 10773 10643 10789
+ 889 1
+ 905 10791
+ 54 10792
+ 10793 10464
+ 10792 10463
= 10795 10642
+ 890 1
+ 355 10797
+ 10798 10470
= 10799 10648
+ 54 10798
+ 10801 10474
= 10802 10651
imp 10800 10803
imp 1286 10804
= 2031 8
+ 54 1922
+ 10807 10481
= 10808 1314
imp 10806 10809
imp 1286 10810
all 10811
= 2033 8
= 2036 372
imp 10813 10814
imp 1319 10815
all 10816
all 10817
+ 1943 113
= 10819 8
+ 2042 1063
= 10821 372
imp 10820 10822
imp 1319 10823
all 10824
all 10825
all 10826
spec 1358 10792 1359
spec 10827 10463 10828
spec 10818 1 10829
spec 10812 10642 10830
spec 10805 0 10831
mp 1286 10832 1365
+ 10791 10173
= 10834 10641
+ 10797 10182
= 10836 10647
+ 54 10797
+ 10838 10509
= 10839 10691
imp 10837 10840
imp 1286 10841
= 2073 8
+ 54 1921
+ 10844 10515
= 10845 1314
imp 10843 10846
imp 1286 10847
all 10848
= 2075 8
= 2078 372
imp 10850 10851
imp 1319 10852
all 10853
all 10854
+ 1942 113
= 10856 8
+ 2084 1063
= 10858 372
imp 10857 10859
imp 1319 10860
all 10861
all 10862
all 10863
spec 1358 10791 1359
spec 10864 10173 10865
spec 10855 1 10866
spec 10849 10641 10867
spec 10842 8 10868
mp 1286 10869 1365
spec 2119 20 2139
mp 1030 10871 1098
mp 917 10872 1025
mp 10835 10870 10873
mp 10796 10833 10874
= 20 10793
+ 905 10798
= 113 10877
+ 10877 0
= 10060 10879
imp 2151 10880
imp 10878 10881
= 766 11
imp 2151 10883
imp 625 10884
all 10885
spec 1839 57 1840
spec 10886 10793 10887
spec 10882 10464 10888
= 0 10877
= 10877 0
+ 1 10792
+ 1 10798
= 10893 5
= 10798 0
+ 1 10791
+ 1 10797
= 10897 5
= 10797 0
= 10797 2
refl 10791
law 10901
subst 10900 889 20 1891 10902
subst 10899 1856 20 1858 10903
refl 10896
law 10905
subst 10898 10791 20 10904 10906
+ 0 10797
= 10798 10908
refl 10792
law 10910
subst 10909 905 1 1902 10911
subst 10895 10896 1846 10907 10912
subst 10895 1846 20 1847 10913
refl 10892
law 10915
subst 10894 10792 20 10914 10916
+ 0 10798
= 10877 10918
refl 10793
law 10920
subst 10919 54 1 1913 10921
subst 10891 10892 1846 10917 10922
subst 10891 1846 20 1847 10923
subst 10890 10793 20 10924 10921
mp 10876 10889 10925
mp 10543 10926 10564
subst 10769 10794 10643 10875 10927
mp 10766 10790 10928
mp 10766 10929 10928
subst 10334 10644 10178 10765 10930
mp 10330 10640 10931
subst 10172 10179 10170 10329 10932
refl 10157
law 10934
subst 10171 10157 10170 10933 10935
+ 54 10360
+ 10170 10937
+ 10169 10360
= 10939 10169
+ 10189 10366
= 10941 10189
+ 54 10366
+ 10194 10943
= 10944 10194
imp 10942 10945
imp 1030 10946
+ 10198 892
+ 890 10948
+ 10949 1576
= 10950 8
+ 61 10949
+ 54 1576
+ 10952 10953
= 10954 956
imp 10951 10955
imp 1030 10956
all 10957
+ 10210 892
+ 891 10959
+ 10960 1587
= 10961 8
+ 61 10960
+ 10963 2661
= 10964 372
imp 10962 10965
imp 1049 10966
all 10967
all 10968
* 609 362
+ 10970 892
+ 918 10971
+ 10972 113
= 10973 8
+ 61 10972
+ 10975 1063
= 10976 372
imp 10974 10977
imp 1049 10978
all 10979
all 10980
all 10981
spec 1079 10169 1092
spec 10982 10360 10983
spec 10969 57 10984
spec 10958 10169 10985
spec 10947 0 10986
mp 1030 10987 1098
+ 10168 10359
= 10989 10168
+ 10188 10365
= 10991 10188
+ 10246 10409
= 10993 10246
imp 10992 10994
imp 1030 10995
+ 10948 1575
= 10997 8
+ 61 10948
+ 10999 10415
= 11000 956
imp 10998 11001
imp 1030 11002
all 11003
+ 10959 1586
= 11005 8
+ 61 10959
+ 11007 1746
= 11008 372
imp 11006 11009
imp 1049 11010
all 11011
all 11012
+ 10971 113
= 11014 8
+ 61 10971
+ 11016 1063
= 11017 372
imp 11015 11018
imp 1049 11019
all 11020
all 11021
all 11022
spec 1079 10168 1092
spec 11023 10359 11024
spec 11013 57 11025
spec 11004 10168 11026
spec 10996 8 11027
mp 1030 11028 1098
+ 10288 1784
= 11030 10288
imp 3285 11031
imp 3708 11032
= 11030 10292
imp 3290 11034
imp 3708 11035
all 11036
= 1227 20
= 11030 372
imp 3290 11039
imp 11038 11040
all 11041
all 11042
+ 10288 1063
= 11044 372
imp 3301 11045
imp 11038 11046
all 11047
all 11048
all 11049
+ 10285 128
+ 11051 1063
= 11052 372
imp 366 11053
imp 11038 11054
all 11055
all 11056
all 11057
all 11058
+ 609 237
= 11060 20
+ 11051 370
= 11062 372
imp 366 11063
imp 11061 11064
all 11065
all 11066
all 11067
all 11068
all 11069
spec 381 609 687
spec 11070 1 11071
spec 11059 892 11072
spec 11050 1 11073
spec 11043 609 11074
spec 11037 892 11075
spec 11033 20 11076
mp 3708 11077 1230
mp 3285 11078 3315
mp 10990 11029 11079
mp 10940 10988 11080
= 1 10937
= 10158 10170
+ 888 10189
= 10101 11084
+ 11084 0
= 10165 11086
imp 4918 11087
imp 11085 11088
= 10122 8
+ 10122 1
= 11091 11
imp 4918 11092
imp 11090 11093
all 11094
= 10144 8
+ 10144 20
= 11097 11
imp 281 11098
imp 11096 11099
all 11100
all 11101
spec 351 10158 687
spec 11102 1 11103
spec 11095 10170 11104
spec 11089 10937 11105
= 10101 0
+ 57 10107
+ 57 10100
= 11109 0
+ 888 10176
+ 61 11111
+ 10464 11112
+ 10463 11111
= 11114 10169
+ 889 10185
+ 10470 11116
= 11117 10189
+ 61 11116
+ 10474 11119
= 11120 10194
imp 11118 11121
imp 917 11122
+ 890 10199
+ 909 11124
= 11125 8
+ 61 11124
+ 10481 11127
= 11128 956
imp 11126 11129
imp 917 11130
all 11131
+ 891 10211
+ 925 11133
= 11134 8
+ 61 11133
+ 1105 11136
= 11137 372
imp 11135 11138
imp 961 11139
all 11140
all 11141
+ 1114 990
= 11143 372
imp 10495 11144
imp 961 11145
all 11146
all 11147
all 11148
spec 1006 10463 1019
spec 11149 11111 11150
spec 11142 57 11151
spec 11132 10169 11152
spec 11123 0 11153
mp 917 11154 1025
+ 61 10185
+ 10509 11156
= 11157 10246
imp 10242 11158
imp 917 11159
+ 61 10199
+ 10515 11161
= 11162 956
imp 10251 11163
imp 917 11164
all 11165
+ 61 10211
+ 1151 11167
= 11168 372
imp 10260 11169
imp 961 11170
all 11171
all 11172
spec 10533 10176 10534
spec 11173 57 11174
spec 11166 10168 11175
spec 11160 8 11176
mp 917 11177 1025
mp 10240 11178 10327
mp 11115 11155 11179
= 10107 11112
= 10100 0
= 11109 10546
imp 11182 11183
imp 10545 11184
= 10121 0
+ 57 10121
= 11187 11
imp 11186 11188
imp 2532 11189
all 11190
spec 2544 10107 2545
spec 11191 10464 11192
spec 11185 11112 11193
mp 10543 11194 10564
+ 61 10465
+ 10178 11196
+ 10177 10465
= 11198 11111
+ 10186 10471
= 11200 11116
+ 61 10471
+ 10192 11202
= 11203 11119
imp 11201 11204
imp 917 11205
+ 10200 2306
= 11207 8
+ 61 2306
+ 10204 11209
= 11210 956
imp 11208 11211
imp 917 11212
all 11213
+ 10212 2313
= 11215 8
+ 61 2313
+ 10216 11217
= 11218 372
imp 11216 11219
imp 961 11220
all 11221
all 11222
+ 10970 609
+ 923 11224
+ 11225 113
= 11226 8
+ 54 11225
+ 11228 990
= 11229 372
imp 11227 11230
imp 961 11231
all 11232
all 11233
all 11234
spec 1006 10177 1019
spec 11235 10465 11236
spec 11223 57 11237
spec 11214 11111 11238
spec 11206 0 11239
mp 917 11240 1025
+ 10176 10359
= 11242 10176
+ 10185 10365
= 11244 10185
+ 10244 10510
= 11246 11156
imp 11245 11247
imp 917 11248
+ 10199 1575
= 11250 8
+ 10253 10516
= 11252 956
imp 11251 11253
imp 917 11254
all 11255
+ 10211 1586
= 11257 8
+ 10261 2454
= 11259 372
imp 11258 11260
imp 961 11261
all 11262
all 11263
+ 11224 113
= 11265 8
+ 54 11224
+ 11267 990
= 11268 372
imp 11266 11269
imp 961 11270
all 11271
all 11272
all 11273
spec 1006 10176 1019
spec 11274 10359 11275
spec 11264 57 11276
spec 11256 10176 11277
spec 11249 8 11278
mp 917 11279 1025
+ 10286 1784
= 11281 10286
imp 3708 11282
imp 3708 11283
= 11281 10292
imp 3713 11285
imp 3708 11286
all 11287
= 11281 372
imp 3713 11289
imp 11038 11290
all 11291
all 11292
+ 10286 1063
= 11294 372
imp 1212 11295
imp 11038 11296
all 11297
all 11298
all 11299
spec 11059 609 11072
spec 11300 1 11301
spec 11293 609 11302
spec 11288 609 11303
spec 11284 20 11304
mp 3708 11305 1230
mp 3708 11306 1230
mp 11243 11280 11307
mp 11199 11241 11308
= 16 11196
+ 905 10186
= 10069 11311
= 10049 0
+ 11311 0
= 10100 11314
imp 11313 11315
imp 11312 11316
= 10084 8
= 10120 0
= 10121 11
imp 11319 11320
imp 11318 11321
all 11322
= 10141 8
+ 10141 20
= 11325 11
imp 281 11326
imp 11324 11327
all 11328
all 11329
spec 351 10097 687
spec 11330 16 11331
spec 11323 10178 11332
spec 11317 11196 11333
mp 10330 11334 10931
+ 10361 10466
+ 10360 10465
= 11337 10465
+ 10366 10471
= 11339 10471
+ 10370 10475
= 11341 11202
imp 11340 11342
imp 1030 11343
= 2657 8
+ 10378 10482
= 11346 956
imp 11345 11347
imp 1030 11348
all 11349
= 2659 8
+ 1701 2412
= 11352 372
imp 11351 11353
imp 1049 11354
all 11355
all 11356
+ 1601 113
= 11358 8
+ 1709 1063
= 11360 372
imp 11359 11361
imp 1049 11362
all 11363
all 11364
all 11365
spec 1079 10360 1092
spec 11366 10465 11367
spec 11357 57 11368
spec 11350 10465 11369
spec 11344 0 11370
mp 1030 11371 1098
+ 10359 10359
= 11373 10359
+ 10365 10365
= 11375 10365
+ 10409 10510
= 11377 10510
imp 11376 11378
imp 917 11379
= 2697 8
+ 10415 10516
= 11382 956
imp 11381 11383
imp 917 11384
all 11385
= 2699 8
= 2701 372
imp 11387 11388
imp 961 11389
all 11390
all 11391
+ 1600 113
= 11393 8
+ 1753 990
= 11395 372
imp 11394 11396
imp 961 11397
all 11398
all 11399
all 11400
spec 1006 10359 1019
spec 11401 10359 11402
spec 11392 57 11403
spec 11386 10359 11404
spec 11380 8 11405
mp 917 11406 1025
spec 2736 20 2757
mp 1286 11408 1365
mp 1286 11409 1365
mp 11374 11407 11410
mp 11338 11372 11411
= 8 10608
+ 10608 0
= 10049 11414
imp 281 11415
imp 11413 11416
= 10120 11
imp 632 11418
imp 40 11419
all 11420
spec 350 8 4655
spec 11421 10361 11422
spec 11417 10466 11423
mp 10438 11424 10637
mp 10542 11425 10602
subst 11313 11336 11196 11412 11426
mp 11310 11335 11427
subst 11182 11197 11112 11309 11428
mp 11181 11195 11429
subst 11110 11113 10170 11180 11430
spec 353 10107 687
subst 11107 11108 10170 11431 11432
mp 11083 11106 11433
= 1 10360
spec 4920 10360 4921
= 1 10359
spec 4925 10359 4926
spec 4930 1 4931
mp 4938 11439 4944
mp 11437 11438 11440
mp 11435 11436 11441
mp 11082 11434 11442
subst 10166 10938 10170 11081 11443
subst 10166 10170 10157 10936 11444
mp 10163 10164 11445
intro 11446
mp 10119 10161 11447
+ 10109 0
= 11449 10069
imp 11450 95
all 11451
imp 11452 95
+ 10124 0
= 11454 10084
imp 11455 95
all 11456
imp 11457 95
+ 10084 8
= 10130 11459
imp 11460 95
all 11461
imp 11462 95
imp 10089 11463
imp 11458 11464
+ 10345 0
= 11466 10141
imp 11467 95
all 11468
imp 11469 95
+ 10347 0
+ 10141 8
= 11471 11472
imp 11473 95
all 11474
imp 11475 95
imp 109 11476
imp 11470 11477
all 11478
+ 238 128
+ 11480 0
= 11481 113
imp 11482 95
all 11483
imp 11484 95
+ 11480 20
+ 11486 0
= 11487 136
imp 11488 95
all 11489
imp 11490 95
imp 109 11491
imp 11485 11492
all 11493
all 11494
spec 145 10 687
spec 11495 10097 11496
spec 11479 10097 11497
spec 11465 16 11498
= 259 766
imp 11500 95
all 11501
imp 11502 95
+ 766 8
= 11454 11504
imp 11505 95
all 11506
imp 11507 95
imp 109 11508
imp 11503 11509
= 236 768
imp 11511 95
all 11512
imp 11513 95
+ 10452 0
+ 768 8
= 11515 11516
imp 11517 95
all 11518
imp 11519 95
imp 109 11520
imp 11514 11521
all 11522
= 547 113
imp 11524 95
all 11525
imp 11526 95
+ 238 20
+ 11528 0
= 11529 136
imp 11530 95
all 11531
imp 11532 95
imp 109 11533
imp 11527 11534
all 11535
all 11536
spec 145 9 687
spec 11537 10096 11538
spec 11523 0 11539
spec 11510 10096 11540
mp 10064 11541 687
mp 10068 11542 687
mp 11453 11499 11543
mp 10082 11544 687
mp 10115 11448 11545
mp 10106 10108 11546
intro 11547
mp 10083 10099 11548
intro 11549
intro 11550
gen 11551
gen 11552
gen 11553
spec 10077 563 11554
spec 10059 539 11555
spec 10040 237 11556
mp 10020 11557 687
mp 643 11558 687
mp 624 687 11559
mp 625 10014 11560
intro 11561
mp 586 687 687
mp 626 11562 11563
intro 11564
mp 589 11565 11563
mp 679 687 11566
intro 11567
mp 689 5032 11568
intro 11569
dne 11570
intro 11571
mp 668 687 687
mp 669 11572 11573
intro 11574
spec 5026 57 5027
mp 688 11576 687
mp 668 11575 11577
mp 679 687 11578
intro 11579
= 5016 57
imp 11581 95
all 11582
imp 11583 95
imp 11584 705
imp 664 11585
imp 10026 11586
= 5069 57
imp 11588 95
all 11589
imp 11590 95
imp 11591 105
imp 664 11592
imp 10044 11593
all 11594
+ 10060 0
= 11596 57
imp 11597 95
all 11598
imp 11599 95
imp 11600 105
imp 664 11601
imp 10064 11602
all 11603
all 11604
imp 510 281
imp 122 11606
spec 206 8 687
spec 11607 0 11608
imp 231 95
spec 342 8 803
+ 10060 57
+ 11612 20
s 11613
+ 11614 0
= 11615 11613
imp 11616 95
all 11617
imp 11618 95
+ 10096 57
+ 11620 8
spec 173 11621 687
+ 160 10060
+ 11623 9
+ 11624 0
= 11625 11613
imp 11626 95
all 11627
imp 11628 95
= 11615 11624
imp 11630 95
all 11631
imp 11632 95
+ 766 57
+ 11634 113
s 11635
+ 11636 0
+ 258 766
+ 11638 160
= 11637 11639
imp 11640 95
all 11641
imp 11642 95
+ 11639 0
= 11644 8
imp 11645 95
all 11646
imp 11647 95
= 11637 8
imp 11649 95
all 11650
imp 11651 95
imp 11648 11652
imp 11643 11653
+ 768 57
+ 11655 128
s 11656
+ 11657 0
= 11658 20
imp 11659 95
all 11660
imp 11661 95
= 11658 8
imp 11663 95
all 11664
imp 11665 95
imp 109 11666
imp 11662 11667
all 11668
+ 9 10096
+ 11670 185
s 11621
spec 126 11672 687
spec 11669 11671 11673
spec 11654 11621 11674
+ 11672 0
= 11676 11671
spec 11631 0 687
+ 11614 8
= 11679 0
+ 889 892
+ 888 11681
+ 61 11682
= 0 11624
= 11624 0
+ 889 609
+ 888 11686
+ 54 11687
+ 61 10463
+ 11688 11689
+ 11687 10463
= 11691 11682
+ 890 609
+ 889 11693
+ 11694 10470
+ 890 892
+ 889 11696
= 11695 11697
+ 54 11694
+ 61 10470
+ 11699 11700
+ 61 11697
= 11701 11702
imp 11698 11703
imp 917 11704
= 1100 8
+ 54 901
+ 61 909
+ 11707 11708
= 11709 956
imp 11706 11710
imp 917 11711
all 11712
= 1102 8
+ 54 920
+ 11715 3857
= 11716 372
imp 11714 11717
imp 961 11718
all 11719
all 11720
+ 943 113
= 11722 8
+ 54 943
+ 11724 990
= 11725 372
imp 11723 11726
imp 961 11727
all 11728
all 11729
all 11730
spec 1006 11687 1019
spec 11731 10463 11732
spec 11721 57 11733
spec 11713 11682 11734
spec 11705 0 11735
mp 917 11736 1025
+ 11686 10173
= 11738 11681
+ 11693 10182
= 11740 11696
+ 61 11693
+ 11742 10509
+ 61 11696
= 11743 11744
imp 11741 11745
imp 1030 11746
= 1146 8
+ 61 900
+ 11749 10515
= 11750 956
imp 11748 11751
imp 1030 11752
all 11753
= 1148 8
= 1152 372
imp 11755 11756
imp 1049 11757
all 11758
all 11759
+ 942 113
= 11761 8
+ 1159 1063
= 11763 372
imp 11762 11764
imp 1049 11765
all 11766
all 11767
all 11768
spec 1079 11686 1092
spec 11769 10173 11770
spec 11760 57 11771
spec 11754 11681 11772
spec 11747 8 11773
mp 1030 11774 1098
spec 1200 20 1223
mp 1030 11776 1098
mp 1193 11777 1236
mp 11739 11775 11778
mp 11692 11737 11779
= 185 11689
= 11670 11688
+ 905 11694
= 11623 11783
+ 11783 0
= 11624 11785
imp 1246 11786
imp 11784 11787
= 11638 8
= 11639 11
imp 1252 11790
imp 11789 11791
all 11792
+ 235 768
= 11794 8
+ 11794 20
= 11796 11
imp 281 11797
imp 11795 11798
all 11799
all 11800
spec 351 11670 687
spec 11801 185 11802
spec 11793 11688 11803
spec 11788 11689 11804
= 11623 0
+ 10358 10643
+ 10174 10642
= 11808 11687
+ 10183 10648
= 11810 11694
+ 10369 10651
= 11812 11699
imp 11811 11813
imp 1286 11814
+ 1278 1274
= 11816 8
+ 10377 10658
= 11818 1314
imp 11817 11819
imp 1286 11820
all 11821
+ 1291 1288
= 11823 8
+ 1417 1702
= 11825 372
imp 11824 11826
imp 1319 11827
all 11828
all 11829
+ 1425 1063
= 11831 372
imp 10224 11832
imp 1319 11833
all 11834
all 11835
all 11836
spec 1358 10174 1359
spec 11837 10642 11838
spec 11830 1 11839
spec 11822 11687 11840
spec 11815 0 11841
mp 1286 11842 1365
+ 10173 10641
= 11844 11686
+ 10182 10647
= 11846 11693
+ 10243 10691
= 11848 11742
imp 11847 11849
imp 1030 11850
= 3893 8
+ 10252 10698
= 11853 956
imp 11852 11854
imp 1030 11855
all 11856
= 3895 8
+ 1462 1461
= 11859 372
imp 11858 11860
imp 1049 11861
all 11862
all 11863
spec 10276 10641 10277
spec 11864 57 11865
spec 11857 11686 11866
spec 11851 8 11867
mp 1030 11868 1098
spec 3924 20 3936
mp 917 11870 1025
mp 1503 11871 1542
mp 11845 11869 11872
mp 11809 11843 11873
= 11623 10442
imp 10769 11875
imp 10441 11876
= 11638 11
imp 10775 11878
imp 10446 11879
all 11880
spec 10457 10096 10458
spec 11881 10358 11882
spec 11877 10643 11883
mp 10439 11884 10606
mp 10766 11885 10928
subst 11806 11807 11688 11874 11886
mp 11782 11805 11887
+ 10464 10361
+ 10463 10360
= 11890 10463
+ 10470 10366
= 11892 10470
+ 10474 10370
= 11894 11700
imp 11893 11895
imp 917 11896
= 2995 8
+ 10481 10378
= 11899 956
imp 11898 11900
imp 917 11901
all 11902
= 2997 8
= 4036 372
imp 11904 11905
imp 961 11906
all 11907
all 11908
spec 11149 10360 11150
spec 11909 57 11910
spec 11903 10463 11911
spec 11897 0 11912
mp 917 11913 1025
+ 10509 10409
= 11915 10509
imp 10408 11916
imp 1286 11917
+ 10515 10415
= 11919 1314
imp 10414 11920
imp 1286 11921
all 11922
= 3023 372
imp 10421 11924
imp 1319 11925
all 11926
all 11927
+ 1160 1063
= 11929 372
imp 10269 11930
imp 1319 11931
all 11932
all 11933
all 11934
spec 1358 10173 1359
spec 11935 10359 11936
spec 11928 1 11937
spec 11923 10173 11938
spec 11918 8 11939
mp 1286 11940 1365
mp 10406 11941 10435
mp 11891 11914 11942
= 2909 10546
imp 105 11944
imp 10545 11945
spec 2543 10464 3059
spec 11946 10361 11947
mp 10543 11948 10564
mp 10438 11949 10637
subst 2910 11889 11689 11943 11950
subst 1246 221 11689 11951 3098
mp 11781 11888 11952
subst 11685 11690 11683 11780 11953
refl 11671
law 11955
subst 11684 11671 11683 11954 11956
+ 54 11682
+ 11958 10361
+ 11682 10360
= 11960 11682
+ 11697 10366
= 11962 11697
+ 54 11697
+ 11964 10370
= 11965 11702
imp 11963 11966
imp 917 11967
= 3202 8
+ 54 894
+ 11970 10378
= 11971 956
imp 11969 11972
imp 917 11973
all 11974
= 3204 8
+ 54 930
+ 11977 1701
= 11978 372
imp 11976 11979
imp 961 11980
all 11981
all 11982
+ 3117 113
= 11984 8
+ 54 3117
+ 11986 990
= 11987 372
imp 11985 11988
imp 961 11989
all 11990
all 11991
all 11992
spec 1006 11682 1019
spec 11993 10360 11994
spec 11983 57 11995
spec 11975 11682 11996
spec 11968 0 11997
mp 917 11998 1025
+ 11681 10359
= 12000 11681
+ 11696 10365
= 12002 11696
+ 11744 10409
= 12004 11744
imp 12003 12005
imp 1030 12006
= 3243 8
+ 61 893
+ 12009 10415
= 12010 956
imp 12008 12011
imp 1030 12012
all 12013
= 3245 8
= 3247 372
imp 12015 12016
imp 1049 12017
all 12018
all 12019
+ 3116 113
= 12021 8
+ 3253 1063
= 12023 372
imp 12022 12024
imp 1049 12025
all 12026
all 12027
all 12028
spec 1079 11681 1092
spec 12029 10359 12030
spec 12020 57 12031
spec 12014 11681 12032
spec 12007 8 12033
mp 1030 12034 1098
spec 3289 20 3312
mp 1030 12036 1098
mp 3285 12037 3315
mp 12001 12035 12038
mp 11961 11999 12039
= 11672 11958
+ 905 11697
= 11614 12042
+ 12042 0
= 11679 12044
imp 105 12045
imp 12043 12046
= 11636 8
+ 11636 20
= 12049 11
imp 281 12050
imp 12048 12051
all 12052
= 11657 8
+ 11657 20
= 12055 11
imp 281 12056
imp 12054 12057
all 12058
all 12059
spec 351 11672 687
spec 12060 0 12061
spec 12053 11958 12062
spec 12047 10361 12063
= 11614 0
+ 57 11621
+ 57 11613
= 12067 0
+ 10464 11688
+ 10463 11687
= 12070 11682
+ 10470 11694
= 12072 11697
+ 10474 11699
= 12074 11964
imp 12073 12075
imp 1286 12076
= 3406 8
+ 10481 11707
= 12079 1314
imp 12078 12080
imp 1286 12081
all 12082
= 3408 8
+ 1105 11715
= 12085 372
imp 12084 12086
imp 1319 12087
all 12088
all 12089
spec 10502 11687 10503
spec 12090 1 12091
spec 12083 11682 12092
spec 12077 0 12093
mp 1286 12094 1365
+ 10173 11686
= 12096 11681
+ 10182 11693
= 12098 11696
+ 10509 11742
= 12100 11744
imp 12099 12101
imp 917 12102
= 3442 8
+ 10515 11749
= 12105 956
imp 12104 12106
imp 917 12107
all 12108
= 3444 8
= 3446 372
imp 12110 12111
imp 961 12112
all 12113
all 12114
spec 10533 11686 10534
spec 12115 57 12116
spec 12109 11681 12117
spec 12103 8 12118
mp 917 12119 1025
spec 3475 20 3496
mp 917 12121 1025
mp 3471 12122 3504
mp 12097 12120 12123
mp 12071 12095 12124
= 11621 11688
= 11613 0
= 12067 10546
imp 12127 12128
imp 10545 12129
= 11635 0
+ 57 11635
= 12132 11
imp 12131 12133
imp 2532 12134
all 12135
spec 2544 11621 2545
spec 12136 10464 12137
spec 12130 11688 12138
mp 10543 12139 10564
+ 905 11686
+ 54 12141
+ 12142 10466
+ 12141 10465
= 12144 11687
+ 355 11693
+ 12146 10471
= 12147 11694
+ 54 12146
+ 12149 10475
= 12150 11699
imp 12148 12151
imp 1286 12152
= 3626 8
+ 54 3525
+ 12155 10482
= 12156 1314
imp 12154 12157
imp 1286 12158
all 12159
= 3628 8
+ 54 3532
+ 12162 2412
= 12163 372
imp 12161 12164
imp 1319 12165
all 12166
all 12167
+ 3542 113
= 12169 8
+ 54 3542
+ 12171 1063
= 12172 372
imp 12170 12173
imp 1319 12174
all 12175
all 12176
all 12177
spec 1358 12141 1359
spec 12178 10465 12179
spec 12168 1 12180
spec 12160 11687 12181
spec 12153 0 12182
mp 1286 12183 1365
+ 11686 10359
= 12185 11686
+ 11693 10365
= 12187 11693
+ 54 11693
+ 12189 10510
= 12190 11742
imp 12188 12191
imp 917 12192
= 3668 8
+ 54 900
+ 12195 10516
= 12196 956
imp 12194 12197
imp 917 12198
all 12199
= 3670 8
= 3673 372
imp 12201 12202
imp 961 12203
all 12204
all 12205
+ 3679 990
= 12207 372
imp 11762 12208
imp 961 12209
all 12210
all 12211
all 12212
spec 1006 11686 1019
spec 12213 10359 12214
spec 12206 57 12215
spec 12200 11686 12216
spec 12193 8 12217
mp 917 12218 1025
spec 3712 20 3725
mp 1030 12220 1098
mp 3708 12221 1230
mp 12186 12219 12222
mp 12145 12184 12223
= 11620 12142
+ 905 12146
= 11612 12226
+ 12226 0
= 11613 12228
imp 281 12229
imp 12227 12230
= 11634 8
= 11635 11
imp 632 12233
imp 12232 12234
all 12235
= 11655 8
+ 11655 20
= 12238 11
imp 281 12239
imp 12237 12240
all 12241
all 12242
spec 351 11620 687
spec 12243 8 12244
spec 12236 12142 12245
spec 12231 10466 12246
= 11612 0
+ 10643 10464
+ 10642 10463
= 12250 12141
+ 10648 10470
= 12252 12146
+ 10651 10474
= 12254 12149
imp 12253 12255
imp 1286 12256
+ 1274 909
= 12258 8
+ 10658 10481
= 12260 1314
imp 12259 12261
imp 1286 12262
all 12263
+ 1288 925
= 12265 8
+ 1702 1105
= 12267 372
imp 12266 12268
imp 1319 12269
all 12270
all 12271
spec 10680 10463 10681
spec 12272 1 12273
spec 12264 12141 12274
spec 12257 0 12275
mp 1286 12276 1365
+ 10641 10173
= 12278 11686
+ 10647 10182
= 12280 11693
+ 10691 10509
= 12282 12189
imp 12281 12283
imp 1286 12284
= 1457 8
+ 10698 10515
= 12287 1314
imp 12286 12288
imp 1286 12289
all 12290
= 1459 8
+ 1461 1151
= 12293 372
imp 12292 12294
imp 1319 12295
all 12296
all 12297
spec 10720 10173 10721
spec 12298 1 12299
spec 12291 11686 12300
spec 12285 8 12301
mp 1286 12302 1365
spec 1508 20 1531
mp 1030 12304 1098
mp 1503 12305 1542
mp 12279 12303 12306
mp 12251 12277 12307
= 11612 10770
imp 2151 12309
imp 10768 12310
= 11634 11
imp 2151 12312
imp 10774 12313
all 12314
spec 10786 57 10787
spec 12315 10643 12316
spec 12311 10464 12317
mp 10766 12318 10928
mp 10543 12319 10564
subst 12248 12249 12142 12308 12320
mp 12225 12247 12321
mp 10542 12322 10602
subst 12127 12143 11688 12224 12323
mp 12126 12140 12324
subst 12068 12069 11958 12125 12325
spec 353 11621 687
subst 12065 12066 11958 12326 12327
mp 12041 12064 12328
mp 10438 12329 10637
subst 11680 11959 11683 12040 12330
subst 11680 11683 11671 11957 12331
mp 11677 11678 12332
intro 12333
mp 11633 11675 12334
+ 11623 0
= 12336 11612
imp 12337 95
all 12338
imp 12339 95
+ 11638 0
= 12341 11634
imp 12342 95
all 12343
imp 12344 95
+ 11634 8
= 11644 12346
imp 12347 95
all 12348
imp 12349 95
imp 178 12350
imp 12345 12351
+ 11794 0
= 12353 11655
imp 12354 95
all 12355
imp 12356 95
+ 11796 0
+ 11655 8
= 12358 12359
imp 12360 95
all 12361
imp 12362 95
imp 109 12363
imp 12357 12364
all 12365
+ 238 831
+ 12367 0
= 12368 113
imp 12369 95
all 12370
imp 12371 95
+ 12367 20
+ 12373 0
= 12374 136
imp 12375 95
all 12376
imp 12377 95
imp 109 12378
imp 12372 12379
all 12380
all 12381
spec 145 11670 687
spec 12382 11620 12383
spec 12366 185 12384
spec 12352 8 12385
+ 766 0
= 12387 8
imp 12388 95
all 12389
imp 12390 95
= 12341 11504
imp 12392 95
all 12393
imp 12394 95
imp 12391 12395
imp 11503 12396
spec 11523 10096 11539
spec 12397 57 12398
mp 10064 12399 687
mp 11600 12400 687
mp 12340 12386 12401
mp 231 12402 687
mp 11629 12335 12403
mp 11619 11622 12404
intro 12405
mp 11610 11611 12406
mp 109 11609 12407
spec 5177 0 5178
+ 8 160
+ 12410 0
= 12411 2789
imp 12412 95
all 12413
imp 12414 95
= 4414 12410
imp 12416 95
all 12417
imp 12418 95
+ 20 258
= 4431 12420
imp 12421 95
all 12422
imp 12423 95
+ 12420 0
= 12425 8
imp 12426 95
all 12427
imp 12428 95
imp 12429 4445
imp 12424 12430
+ 0 9
spec 4460 12432 4463
spec 12431 5 12433
+ 4462 8
= 12435 12432
spec 12417 8 687
+ 4413 20
= 12438 0
= 0 12410
= 12410 0
+ 10361 10358
+ 10360 10174
= 12443 10174
+ 10366 10183
= 12445 10183
+ 10370 10369
= 12447 10191
imp 12446 12448
imp 1030 12449
= 4564 8
+ 10378 10377
= 12452 956
imp 12451 12453
imp 1030 12454
all 12455
= 4566 8
+ 1701 1417
= 12458 372
imp 12457 12459
imp 1049 12460
all 12461
all 12462
spec 11366 10174 11367
spec 12463 57 12464
spec 12456 10174 12465
spec 12450 0 12466
mp 1030 12467 1098
+ 10359 10173
= 12469 10173
+ 10365 10182
= 12471 10182
+ 10409 10243
= 12473 10243
imp 12472 12474
imp 917 12475
= 4592 8
+ 10415 10252
= 12478 956
imp 12477 12479
imp 917 12480
all 12481
= 4594 8
= 4596 372
imp 12483 12484
imp 961 12485
all 12486
all 12487
spec 11401 10173 11402
spec 12488 57 12489
spec 12482 10173 12490
spec 12476 8 12491
mp 917 12492 1025
spec 4623 20 4635
mp 1286 12494 1365
mp 917 12495 1025
mp 12470 12493 12496
mp 12444 12468 12497
= 12410 11414
imp 1252 12499
imp 11413 12500
= 258 0
= 12420 11
imp 12502 12503
imp 40 12504
all 12505
spec 350 9 4655
spec 12506 10361 12507
spec 12501 10358 12508
mp 10438 12509 10637
mp 10439 12510 10606
subst 12441 12442 10175 12498 12511
refl 12432
law 12513
subst 12440 12432 10175 12512 12514
+ 11689 10466
+ 11700 10475
= 12517 10191
imp 10473 12518
imp 1030 12519
+ 11708 10482
= 12521 956
imp 10480 12522
imp 1030 12523
all 12524
+ 3857 2412
= 12526 372
imp 10488 12527
imp 1049 12528
all 12529
all 12530
+ 3864 1063
= 12532 372
imp 10495 12533
imp 1049 12534
all 12535
all 12536
all 12537
spec 1079 10463 1092
spec 12538 10465 12539
spec 12531 57 12540
spec 12525 10174 12541
spec 12520 0 12542
mp 1030 12543 1098
mp 10469 12544 10540
= 4462 11689
+ 888 10470
= 4413 12547
+ 12547 0
= 12438 12549
imp 281 12550
imp 12548 12551
+ 4430 113
= 12553 11
imp 632 12554
imp 4771 12555
all 12556
spec 4783 8 4784
spec 12557 11689 12558
spec 12552 10466 12559
= 5 10361
= 4790 10546
imp 4793 12562
imp 10545 12563
spec 4802 10464 4803
spec 12564 10361 12565
mp 10543 12566 10564
+ 10937 10361
+ 10360 10360
= 12569 10360
+ 10366 10366
= 12571 10366
+ 10943 10370
= 12573 10370
imp 12572 12574
imp 917 12575
= 4138 8
+ 10953 10378
= 12578 956
imp 12577 12579
imp 917 12580
all 12581
= 4140 8
+ 2661 1701
= 12584 372
imp 12583 12585
imp 961 12586
all 12587
all 12588
+ 2668 990
= 12590 372
imp 11359 12591
imp 961 12592
all 12593
all 12594
all 12595
spec 1006 10360 1019
spec 12596 10360 12597
spec 12589 57 12598
spec 12582 10360 12599
spec 12576 0 12600
mp 917 12601 1025
+ 10409 10409
= 12603 10409
imp 11376 12604
imp 1286 12605
+ 10415 10415
= 12607 1314
imp 11381 12608
imp 1286 12609
all 12610
= 4166 372
imp 11387 12612
imp 1319 12613
all 12614
all 12615
+ 1753 1063
= 12617 372
imp 11394 12618
imp 1319 12619
all 12620
all 12621
all 12622
spec 1358 10359 1359
spec 12623 10359 12624
spec 12616 1 12625
spec 12611 10359 12626
spec 12606 8 12627
mp 1286 12628 1365
mp 11374 12629 11410
mp 12570 12602 12630
+ 905 10366
= 1 12632
+ 12632 0
= 2789 12634
imp 105 12635
imp 12633 12636
spec 4911 10937 4914
spec 12637 10361 12638
mp 11082 12639 11442
mp 10438 12640 10637
subst 4793 12568 10361 12631 12641
mp 12561 12567 12642
subst 4791 11889 11689 11943 12643
subst 4788 4789 11689 12644 4955
mp 12546 12560 12645
mp 10542 12646 10602
subst 12439 12516 10175 12545 12647
subst 12439 10175 12432 12515 12648
mp 12436 12437 12649
intro 12650
mp 12419 12434 12651
= 12425 2789
imp 12653 95
all 12654
imp 12655 95
imp 5175 12656
imp 4967 12657
spec 4985 9 4987
spec 12658 0 12659
mp 664 12660 687
mp 178 12661 687
mp 12415 12652 12662
mp 4418 4419 12663
intro 12664
mp 341 12409 12665
mp 196 12408 12666
intro 12667
intro 12668
intro 12669
gen 12670
gen 12671
gen 12672
spec 11605 563 12673
spec 11595 539 12674
spec 11587 113 12675
mp 10020 12676 687
mp 652 12677 687
mp 577 12678 687
mp 679 687 12679
intro 12680
mp 688 11580 12681
intro 12682
dne 12683
intro 12684
= 5 700
imp 12686 95
all 12687
imp 12688 95
imp 5025 12689
= 10 10096
imp 12691 95
all 12692
imp 12693 95
= 5 10096
imp 12695 95
all 12696
imp 12697 95
imp 12694 12698
all 12699
s 10096
+ 12701 0
= 12702 1
imp 12703 95
all 12704
imp 12705 95
imp 12706 95
s 10060
+ 12708 0
= 12709 8
imp 12710 95
all 12711
imp 12712 95
imp 12713 95
imp 12714 10068
+ 8 57
spec 343 12716 687
spec 12715 1 12717
= 221 1
imp 12719 95
all 12720
imp 12721 95
spec 173 1 687
= 221 12701
imp 12724 95
all 12725
imp 12726 95
= 221 12708
imp 12728 95
all 12729
imp 12730 95
imp 12713 225
imp 12731 12732
imp 109 225
imp 471 12734
all 12735
s 12716
spec 126 57 687
spec 12736 12737 12738
spec 12733 1 12739
+ 57 2909
= 12741 12737
spec 12725 2909 687
+ 57 2539
= 12744 0
+ 888 609
+ 54 12746
= 0 12701
= 12701 0
+ 57 12716
+ 57 10096
= 12751 0
+ 905 57
+ 54 12753
+ 888 57
+ 54 12755
+ 12754 12756
+ 12753 12755
= 12758 12746
+ 54 10173
+ 54 10641
+ 12760 12761
+ 54 11686
= 12762 12763
imp 11845 12764
imp 1286 12765
= 11846 8
+ 10509 10691
= 12768 1314
imp 12767 12769
imp 1286 12770
all 12771
+ 10515 10698
= 12773 372
imp 11852 12774
imp 1319 12775
all 12776
all 12777
+ 924 113
= 12779 8
+ 1151 1063
= 12781 372
imp 12780 12782
imp 1319 12783
all 12784
all 12785
all 12786
spec 1358 12753 1359
spec 12787 12755 12788
spec 12778 1 12789
spec 12772 12746 12790
spec 12766 0 12791
mp 1286 12792 1365
spec 3924 8 3936
mp 917 12794 1025
mp 1503 12795 1542
mp 12759 12793 12796
= 12716 12756
= 57 12754
= 10096 0
+ 10463 0
= 12751 12801
imp 12800 12802
imp 10557 12803
+ 57 10060
= 12805 11
imp 10769 12806
imp 2532 12807
all 12808
spec 2544 12716 2545
spec 12809 12754 12810
spec 12804 12756 12811
= 57 12753
spec 2247 12753 2249
spec 2253 57 2259
mp 2281 12815 2292
mp 12813 12814 12816
mp 12799 12812 12817
+ 888 1
+ 54 12819
+ 12820 12754
+ 12819 12753
= 12822 12755
+ 54 10791
+ 12824 12760
= 12825 12761
imp 10835 12826
imp 1286 12827
= 10836 8
= 10839 1314
imp 12829 12830
imp 1286 12831
all 12832
= 10845 372
imp 10843 12834
imp 1319 12835
all 12836
all 12837
+ 1930 113
= 12839 8
+ 2077 1063
= 12841 372
imp 12840 12842
imp 1319 12843
all 12844
all 12845
all 12846
spec 1358 12819 1359
spec 12847 12753 12848
spec 12838 1 12849
spec 12833 12755 12850
spec 12828 0 12851
mp 1286 12852 1365
spec 2119 8 2139
mp 1030 12854 1098
mp 917 12855 1025
mp 12823 12853 12856
= 8 12820
= 20 10792
+ 10792 0
= 10096 12860
imp 2151 12861
imp 12859 12862
= 10060 11
imp 2151 12864
imp 280 12865
all 12866
spec 2782 57 2783
spec 12867 12820 12868
spec 12863 12754 12869
= 0 10792
= 10792 0
+ 1 12819
= 10896 5
= 10791 0
= 10791 2
refl 12819
law 12877
subst 12876 888 8 2819 12878
subst 12875 2795 8 2797 12879
refl 12873
law 12881
subst 12874 12819 8 12880 12882
+ 0 10791
= 10792 12884
refl 12820
law 12886
subst 12885 54 1 1913 12887
subst 12872 12873 2789 12883 12888
subst 12872 2789 8 2790 12889
subst 12871 12820 8 12890 12887
mp 12858 12870 12891
mp 12799 12892 12817
subst 12800 12821 12756 12857 12893
mp 12798 12818 12894
subst 12752 12757 12747 12797 12895
spec 353 12716 687
subst 12749 12750 12747 12896 12897
refl 12737
law 12899
subst 12748 12737 12747 12898 12900
= 2909 12756
= 12744 12801
imp 10462 12903
imp 10557 12904
= 1519 0
+ 57 1519
= 12907 11
imp 12906 12908
imp 2532 12909
all 12910
spec 2544 2909 2545
spec 12911 12754 12912
spec 12905 12756 12913
= 1029 0
+ 905 1
+ 54 12916
+ 12754 12917
+ 12753 12916
= 12919 12753
+ 54 10359
+ 12760 12921
= 12922 12760
imp 10406 12923
imp 1286 12924
= 10407 8
= 11915 1314
imp 12926 12927
imp 1286 12928
all 12929
= 11919 372
imp 10414 12931
imp 1319 12932
all 12933
all 12934
spec 12787 12916 12788
spec 12935 1 12936
spec 12930 12753 12937
spec 12925 0 12938
mp 1286 12939 1365
spec 2495 8 2516
mp 1286 12941 1365
mp 1030 12942 1098
mp 12920 12940 12943
= 1 12917
= 1029 12801
imp 4918 12946
imp 10557 12947
= 1029 11
imp 4918 12949
imp 2532 12950
all 12951
spec 2544 1 2545
spec 12952 12754 12953
spec 12948 12917 12954
mp 12799 12955 12817
= 1 12916
spec 4920 12916 4921
spec 4925 1 4926
mp 4938 12959 4944
mp 12957 12958 12960
mp 12945 12956 12961
subst 12915 12918 12754 12944 12962
spec 353 1 687
subst 2151 1029 12754 12963 12964
mp 12799 12914 12965
+ 12754 12820
+ 12753 12819
= 12968 12755
+ 10173 10791
= 12970 10641
+ 12760 12824
= 12972 12761
imp 12971 12973
imp 1286 12974
+ 10182 10797
= 12976 8
+ 10509 10838
= 12978 1314
imp 12977 12979
imp 1286 12980
all 12981
+ 908 1921
= 12983 8
+ 10515 10844
= 12985 372
imp 12984 12986
imp 1319 12987
all 12988
all 12989
spec 12787 12819 12788
spec 12990 1 12991
spec 12982 12755 12992
spec 12975 0 12993
mp 1286 12994 1365
+ 1195 2115
= 12996 1504
imp 1030 12997
imp 917 12998
= 12996 956
imp 2496 13000
imp 917 13001
all 13002
= 12996 372
imp 2496 13004
imp 961 13005
all 13006
all 13007
spec 3492 1 3493
spec 13008 57 13009
spec 13003 57 13010
spec 12999 8 13011
mp 917 13012 1025
mp 1030 13013 1098
mp 12969 12995 13014
= 2539 12801
imp 281 13016
imp 10557 13017
spec 10553 12754 10554
spec 13018 12820 13019
mp 12799 13020 12817
mp 12858 13021 12891
subst 10462 12967 12756 13015 13022
mp 12902 12966 13023
subst 12745 12757 12747 12797 13024
subst 12745 12747 12737 12901 13025
mp 12742 12743 13026
intro 13027
mp 12727 12740 13028
mp 12706 13029 687
mp 12722 12723 13030
intro 13031
mp 12707 12718 13032
intro 13033
gen 13034
gen 13035
spec 12700 563 13036
spec 12690 539 13037
mp 10020 13038 687
mp 607 687 13039
mp 183 12685 13040
intro 13041
= 221 700
imp 13043 95
all 13044
imp 13045 95
imp 5025 13046
= 221 10096
imp 13048 95
all 13049
imp 13050 95
imp 12694 13051
all 13052
= 12702 57
imp 13054 95
all 13055
imp 13056 95
imp 13057 95
spec 12715 57 12717
= 610 57
imp 13060 95
all 13061
imp 13062 95
spec 173 57 687
= 610 12701
imp 13065 95
all 13066
imp 13067 95
= 610 12708
imp 13069 95
all 13070
imp 13071 95
= 610 8
imp 13073 95
all 13074
imp 13075 95
imp 12713 13076
imp 13072 13077
= 610 20
imp 13079 95
all 13080
imp 13081 95
imp 109 13076
imp 13082 13083
all 13084
spec 126 609 687
spec 13085 12737 13086
spec 13078 57 13087
+ 609 8
= 13089 12737
spec 13066 8 687
+ 609 20
= 13092 0
+ 905 609
+ 54 13094
+ 13095 12820
+ 13094 12819
= 13097 12746
+ 355 609
+ 13099 10791
= 13100 11686
+ 54 13099
+ 13102 12824
= 13103 12763
imp 13101 13104
imp 1286 13105
+ 906 609
+ 13107 10797
= 13108 8
+ 54 13107
+ 13110 10838
= 13111 1314
imp 13109 13112
imp 1286 13113
all 13114
+ 907 609
+ 13116 1921
= 13117 8
+ 54 13116
+ 13119 10844
= 13120 372
imp 13118 13121
imp 1319 13122
all 13123
all 13124
+ 923 609
+ 13126 113
= 13127 8
+ 54 13126
+ 13129 1063
= 13130 372
imp 13128 13131
imp 1319 13132
all 13133
all 13134
all 13135
spec 1358 13094 1359
spec 13136 12819 13137
spec 13125 1 13138
spec 13115 12746 13139
spec 13106 0 13140
mp 1286 13141 1365
+ 54 609
+ 13143 2115
= 13144 1194
imp 3708 13145
imp 917 13146
= 13144 956
imp 3713 13148
imp 917 13149
all 13150
= 13144 372
imp 3713 13152
imp 961 13153
all 13154
all 13155
+ 13143 990
= 13157 372
imp 1212 13158
imp 961 13159
all 13160
all 13161
all 13162
spec 1006 609 1019
spec 13163 1 13164
spec 13156 57 13165
spec 13151 609 13166
spec 13147 8 13167
mp 917 13168 1025
mp 3708 13169 1230
mp 13098 13142 13170
= 609 13095
+ 905 13099
= 609 13173
+ 13173 0
= 13092 13175
imp 281 13176
imp 13174 13177
= 609 8
= 1211 11
imp 632 13180
imp 13179 13181
all 13182
= 13092 11
imp 281 13184
imp 13179 13185
all 13186
all 13187
spec 351 609 687
spec 13188 8 13189
spec 13183 13095 13190
spec 13178 12820 13191
= 609 0
+ 12754 12754
+ 12753 12753
= 13195 13094
+ 10173 10173
= 13197 13099
+ 12760 12760
= 13199 13102
imp 13198 13200
imp 1286 13201
+ 10182 10182
= 13203 8
+ 10509 10509
= 13205 1314
imp 13204 13206
imp 1286 13207
all 13208
+ 908 908
= 13210 8
+ 10515 10515
= 13212 372
imp 13211 13213
imp 1319 13214
all 13215
all 13216
spec 12787 12753 12788
spec 13217 1 13218
spec 13209 13094 13219
spec 13202 0 13220
mp 1286 13221 1365
+ 1195 1195
= 13223 13143
imp 1503 13224
imp 1286 13225
= 13223 1314
imp 1509 13227
imp 1286 13228
all 13229
= 13223 372
imp 1509 13231
imp 1319 13232
all 13233
all 13234
spec 2512 57 2513
spec 13235 1 13236
spec 13230 609 13237
spec 13226 8 13238
mp 1286 13239 1365
mp 1503 13240 1542
mp 13196 13222 13241
= 1502 12801
imp 2151 13243
imp 10557 13244
= 1502 11
imp 2151 13246
imp 2532 13247
all 13248
spec 2544 57 2545
spec 13249 12754 13250
spec 13245 12754 13251
mp 12799 13252 12817
mp 12799 13253 12817
subst 1534 13194 13095 13242 13254
spec 353 57 687
subst 13193 1502 13095 13255 13256
mp 13172 13192 13257
mp 12858 13258 12891
subst 13093 13096 12747 13171 13259
subst 13093 12747 12737 12901 13260
mp 13090 13091 13261
intro 13262
mp 13068 13088 13263
mp 13057 13264 687
mp 13063 13064 13265
intro 13266
mp 13058 13059 13267
intro 13268
gen 13269
gen 13270
spec 13053 563 13271
spec 13047 539 13272
mp 10020 13273 687
mp 538 687 13274
mp 293 13042 13275
intro 13276
= 11 57
imp 13278 95
all 13279
imp 13280 95
imp 13281 10030
= 11 10096
imp 13283 95
all 13284
imp 13285 95
imp 13281 13286
all 13287
= 12702 8
imp 13289 95
all 13290
imp 13291 95
imp 13292 95
spec 12715 0 12717
s 2909
+ 13295 0
= 13296 2909
imp 13297 95
all 13298
imp 13299 95
spec 173 221 687
+ 8 12701
+ 13302 0
= 13303 2909
imp 13304 95
all 13305
imp 13306 95
= 13296 13302
imp 13308 95
all 13309
imp 13310 95
s 2539
+ 13312 0
+ 20 12708
= 13313 13314
imp 13315 95
all 13316
imp 13317 95
+ 13314 0
= 13319 8
imp 13320 95
all 13321
imp 13322 95
= 13313 8
imp 13324 95
all 13325
imp 13326 95
imp 13323 13327
imp 13318 13328
s 1519
+ 13330 0
= 13331 20
imp 13332 95
all 13333
imp 13334 95
= 13331 8
imp 13336 95
all 13337
imp 13338 95
imp 109 13339
imp 13335 13340
all 13341
+ 0 12737
s 221
spec 126 13344 687
spec 13342 13343 13345
spec 13329 221 13346
+ 13344 8
= 13348 13343
spec 13309 8 687
+ 13295 20
= 13351 0
+ 61 12746
= 0 13302
= 13302 0
+ 61 12916
+ 13356 12747
+ 12916 12746
= 13358 12746
+ 10359 11686
= 13360 11686
+ 61 10359
+ 13362 12763
+ 61 11686
= 13363 13364
imp 13361 13365
imp 1030 13366
+ 10365 11693
= 13368 8
+ 10510 12189
= 13370 956
imp 13369 13371
imp 1030 13372
all 13373
+ 1575 900
= 13375 8
+ 10516 12195
= 13377 372
imp 13376 13378
imp 1049 13379
all 13380
all 13381
+ 1586 113
= 13383 8
+ 2454 1063
= 13385 372
imp 13384 13386
imp 1049 13387
all 13388
all 13389
all 13390
spec 1079 12916 1092
spec 13391 12746 13392
spec 13382 57 13393
spec 13374 12746 13394
spec 13367 0 13395
mp 1030 13396 1098
+ 1784 1194
= 13398 1194
imp 10284 13399
imp 917 13400
= 10283 8
= 13398 956
imp 13402 13403
imp 917 13404
all 13405
= 13398 372
imp 13402 13407
imp 961 13408
all 13409
all 13410
spec 1807 609 1808
spec 13411 57 13412
spec 13406 609 13413
spec 13401 8 13414
mp 917 13415 1025
mp 10284 13416 10325
mp 13359 13397 13417
= 12737 12747
= 0 13356
= 8 10465
+ 10465 0
= 13302 13422
imp 12749 13423
imp 13421 13424
= 12708 0
= 13314 11
imp 13426 13427
imp 40 13428
all 13429
spec 350 12737 4655
spec 13430 13356 13431
spec 13425 12747 13432
= 0 10465
= 10465 0
+ 0 12916
= 10573 11
= 10359 0
= 10359 2
refl 12916
law 13440
subst 13439 905 1 1902 13441
subst 13438 1285 1 1864 13442
refl 13436
law 13444
subst 13437 12916 1 13443 13445
+ 0 10359
= 10465 13447
refl 13356
law 13449
subst 13448 61 0 3089 13450
subst 13435 13436 2 13446 13451
subst 13435 2 0 3067 13452
subst 13434 13356 0 13453 13450
mp 13420 13433 13454
mp 13419 13455 12898
subst 13355 13357 13353 13418 13456
refl 13343
law 13458
subst 13354 13343 13353 13457 13459
+ 61 13094
+ 13461 12820
+ 61 13099
+ 13463 12824
= 13464 13364
imp 13101 13465
imp 1030 13466
+ 61 13107
+ 13468 10838
= 13469 956
imp 13109 13470
imp 1030 13471
all 13472
+ 61 13116
+ 13474 10844
= 13475 372
imp 13118 13476
imp 1049 13477
all 13478
all 13479
+ 61 13126
+ 13481 1063
= 13482 372
imp 13128 13483
imp 1049 13484
all 13485
all 13486
all 13487
spec 1079 13094 1092
spec 13488 12819 13489
spec 13480 57 13490
spec 13473 12746 13491
spec 13467 0 13492
mp 1030 13493 1098
mp 13098 13494 13170
= 13344 13461
+ 888 13099
= 13295 13497
+ 13497 0
= 13351 13499
imp 281 13500
imp 13498 13501
= 13312 8
+ 13312 113
= 13504 11
imp 632 13505
imp 13503 13506
all 13507
= 13330 8
+ 13330 20
= 13510 11
imp 281 13511
imp 13509 13512
all 13513
all 13514
spec 351 13344 687
spec 13515 8 13516
spec 13508 13461 13517
spec 13502 12820 13518
= 13295 0
+ 57 221
= 12741 0
+ 61 12753
+ 12754 13523
+ 61 10173
+ 12760 13525
= 13526 13463
imp 13198 13527
imp 917 13528
+ 10509 10243
= 13530 956
imp 13204 13531
imp 917 13532
all 13533
+ 10515 10252
= 13535 372
imp 13211 13536
imp 961 13537
all 13538
all 13539
+ 1151 990
= 13541 372
imp 12780 13542
imp 961 13543
all 13544
all 13545
all 13546
spec 1006 12753 1019
spec 13547 12753 13548
spec 13540 57 13549
spec 13534 13094 13550
spec 13529 0 13551
mp 917 13552 1025
mp 13196 13553 13241
= 221 13523
= 12741 12801
imp 2910 13556
imp 10557 13557
= 12744 11
imp 10462 13559
imp 2532 13560
all 13561
spec 2544 221 2545
spec 13562 12754 13563
spec 13558 13523 13564
mp 12799 13565 12817
+ 12754 13356
+ 12760 13362
= 13568 13525
imp 10406 13569
imp 917 13570
= 10511 956
imp 12926 13572
imp 917 13573
all 13574
= 10517 372
imp 10414 13576
imp 961 13577
all 13578
all 13579
spec 13547 12916 13548
spec 13580 57 13581
spec 13575 12753 13582
spec 13571 0 13583
mp 917 13584 1025
mp 12920 13585 12943
= 2909 12801
imp 105 13587
imp 10557 13588
spec 2543 12754 3059
spec 13589 13356 13590
mp 12799 13591 12817
mp 13420 13592 13454
subst 2910 13567 13523 13586 13593
mp 13555 13566 13594
subst 13522 13524 13461 13554 13595
spec 353 221 687
subst 13520 13521 13461 13596 13597
mp 13496 13519 13598
mp 12858 13599 12891
subst 13352 13462 13353 13495 13600
subst 13352 13353 13343 13460 13601
mp 13349 13350 13602
intro 13603
mp 13311 13347 13604
= 28 57
imp 13606 95
all 13607
imp 13608 95
= 13319 2909
imp 13610 95
all 13611
imp 13612 95
imp 12713 13613
imp 13609 13614
= 4978 2909
imp 13616 95
all 13617
imp 13618 95
imp 109 13619
imp 656 13620
all 13621
spec 144 57 4986
spec 13622 12737 13623
spec 13615 0 13624
mp 13281 13625 687
mp 13292 13626 687
mp 13307 13605 13627
mp 13300 13301 13628
intro 13629
mp 13293 13294 13630
intro 13631
gen 13632
gen 13633
spec 13288 563 13634
spec 13282 362 13635
mp 638 13636 687
mp 562 687 13637
mp 565 13277 13638
intro 13639
+ 10096 0
= 13641 1
imp 13642 95
all 13643
imp 13644 95
imp 13645 95
= 11596 8
imp 13647 95
all 13648
imp 13649 95
imp 13650 95
= 10 10060
imp 13652 95
all 13653
imp 13654 95
imp 13651 13655
spec 233 12716 687
spec 13656 1 13657
= 221 10060
imp 13659 95
all 13660
imp 13661 95
imp 13650 225
imp 13662 13663
spec 12736 12716 12738
spec 13664 1 13665
= 2909 12716
spec 13049 8 687
= 0 10096
refl 12716
law 13670
subst 13669 12716 12756 12894 13671
mp 12799 13020 12965
mp 12858 13673 12891
subst 10462 12967 12756 13015 13674
subst 10462 12756 12716 13672 13675
mp 13667 13668 13676
intro 13677
mp 13051 13666 13678
mp 13645 13679 687
mp 12722 12723 13680
intro 13681
mp 13646 13658 13682
intro 13683
gen 13684
gen 13685
spec 13053 563 13686
spec 13047 539 13687
mp 10020 13688 687
mp 538 687 13689
mp 556 13640 13690
intro 13691
mp 551 13692 13690
intro 13693
mp 545 13694 13690
intro 13695
mp 686 687 13696
imp 705 5036
imp 664 13698
= 5044 20
imp 13700 95
all 13701
imp 13702 95
imp 726 13703
imp 664 13704
all 13705
imp 281 118
imp 664 13707
all 13708
all 13709
imp 303 95
spec 5177 20 5178
+ 2789 113
s 13713
+ 13714 0
= 13715 13713
imp 13716 95
all 13717
imp 13718 95
+ 5 20
spec 173 13720 687
+ 875 160
+ 13722 0
= 13723 13713
imp 13724 95
all 13725
imp 13726 95
= 13715 13722
imp 13728 95
all 13729
imp 13730 95
+ 1846 128
s 13732
+ 13733 0
+ 750 258
= 13734 13735
imp 13736 95
all 13737
imp 13738 95
+ 13735 0
= 13740 8
imp 13741 95
all 13742
imp 13743 95
= 13734 8
imp 13745 95
all 13746
imp 13747 95
imp 13744 13748
imp 13739 13749
+ 1799 237
s 13751
+ 13752 0
= 13753 20
imp 13754 95
all 13755
imp 13756 95
= 13753 8
imp 13758 95
all 13759
imp 13760 95
imp 109 13761
imp 13757 13762
all 13763
+ 45 9
s 13720
spec 126 13766 687
spec 13764 13765 13767
spec 13750 13720 13768
+ 13766 8
= 13770 13765
spec 13729 8 687
+ 13714 20
= 13773 0
+ 888 10641
+ 61 13775
= 0 13722
= 13722 0
+ 61 10792
+ 13779 10358
+ 10792 10174
= 13781 13775
+ 10798 10183
+ 889 10647
= 13783 13784
+ 61 10798
+ 13786 10369
+ 61 13784
= 13787 13788
imp 13785 13789
imp 1030 13790
+ 1922 1278
= 13792 8
+ 61 1922
+ 13794 10377
= 13795 956
imp 13793 13796
imp 1030 13797
all 13798
+ 1931 1291
= 13800 8
+ 61 1931
+ 13802 1417
= 13803 372
imp 13801 13804
imp 1049 13805
all 13806
all 13807
+ 61 1943
+ 13809 1063
= 13810 372
imp 10820 13811
imp 1049 13812
all 13813
all 13814
all 13815
spec 1079 10792 1092
spec 13816 10174 13817
spec 13808 57 13818
spec 13799 13775 13819
spec 13791 0 13820
mp 1030 13821 1098
+ 10838 10243
+ 61 10647
= 13823 13824
imp 10837 13825
imp 917 13826
+ 10844 10252
= 13828 956
imp 10843 13829
imp 917 13830
all 13831
+ 2077 1462
= 13833 372
imp 10850 13834
imp 961 13835
all 13836
all 13837
+ 2084 990
= 13839 372
imp 10857 13840
imp 961 13841
all 13842
all 13843
all 13844
spec 1006 10791 1019
spec 13845 10173 13846
spec 13838 57 13847
spec 13832 10641 13848
spec 13827 8 13849
mp 917 13850 1025
mp 10835 13851 10873
mp 13782 13822 13852
= 45 13779
+ 888 10798
= 875 13855
+ 13855 0
= 13722 13857
imp 1252 13858
imp 13856 13859
= 750 8
= 13735 11
imp 12502 13862
imp 13861 13863
all 13864
= 837 8
+ 837 20
= 13867 11
imp 281 13868
imp 13866 13869
all 13870
all 13871
spec 351 45 687
spec 13872 9 13873
spec 13865 13779 13874
spec 13860 10358 13875
= 875 0
+ 10361 10793
+ 10360 10792
= 13879 10792
+ 10366 10798
= 13881 10798
+ 10370 10801
= 13883 13786
imp 13882 13884
imp 1030 13885
+ 1576 1922
= 13887 8
+ 10378 10807
= 13889 956
imp 13888 13890
imp 1030 13891
all 13892
+ 1587 1931
= 13894 8
+ 1701 2035
= 13896 372
imp 13895 13897
imp 1049 13898
all 13899
all 13900
spec 11366 10792 11367
spec 13901 57 13902
spec 13893 10792 13903
spec 13886 0 13904
mp 1030 13905 1098
+ 10359 10791
= 13907 10791
+ 10365 10797
= 13909 10797
+ 10409 10838
= 13911 10838
imp 13910 13912
imp 1286 13913
+ 1575 1921
= 13915 8
+ 10415 10844
= 13917 1314
imp 13916 13918
imp 1286 13919
all 13920
+ 1586 1930
= 13922 8
+ 1746 2077
= 13924 372
imp 13923 13925
imp 1319 13926
all 13927
all 13928
spec 12623 10791 12624
spec 13929 1 13930
spec 13921 10791 13931
spec 13914 8 13932
mp 1286 13933 1365
+ 1784 2115
= 13935 2115
imp 1286 13936
imp 917 13937
= 13935 956
imp 2737 13939
imp 917 13940
all 13941
= 13935 372
imp 2737 13943
imp 961 13944
all 13945
all 13946
spec 1807 1 1808
spec 13947 57 13948
spec 13942 1 13949
spec 13938 20 13950
mp 917 13951 1025
mp 1286 13952 1365
mp 13908 13934 13953
mp 13880 13906 13954
= 875 11414
imp 632 13956
imp 11413 13957
= 750 11
imp 797 13959
imp 40 13960
all 13961
spec 350 20 4655
spec 13962 10361 13963
spec 13958 10793 13964
mp 10438 13965 10637
mp 10876 13966 10925
subst 13877 13878 13779 13955 13967
mp 13854 13876 13968
mp 10439 13969 10606
subst 13778 13780 13776 13853 13970
refl 13765
law 13972
subst 13777 13765 13776 13971 13973
+ 61 10642
+ 13975 10466
+ 10642 10465
= 13977 13775
+ 10648 10471
= 13979 13784
+ 61 10648
+ 13981 10475
= 13982 13788
imp 13980 13983
imp 1030 13984
+ 1274 2306
= 13986 8
+ 61 1274
+ 13988 10482
= 13989 956
imp 13987 13990
imp 1030 13991
all 13992
+ 1288 2313
= 13994 8
+ 1416 2412
= 13996 372
imp 13995 13997
imp 1049 13998
all 13999
all 14000
+ 1424 1063
= 14002 372
imp 10673 14003
imp 1049 14004
all 14005
all 14006
all 14007
spec 1079 10642 1092
spec 14008 10465 14009
spec 14001 57 14010
spec 13993 13775 14011
spec 13985 0 14012
mp 1030 14013 1098
+ 10641 10359
= 14015 10641
+ 10647 10365
= 14017 10647
+ 10691 10510
= 14019 13824
imp 14018 14020
imp 917 14021
+ 1273 1575
= 14023 8
+ 10698 10516
= 14025 956
imp 14024 14026
imp 917 14027
all 14028
+ 1287 1586
= 14030 8
+ 1461 2454
= 14032 372
imp 14031 14033
imp 961 14034
all 14035
all 14036
+ 1469 990
= 14038 372
imp 10713 14039
imp 961 14040
all 14041
all 14042
all 14043
spec 1006 10641 1019
spec 14044 10359 14045
spec 14037 57 14046
spec 14029 10641 14047
spec 14022 8 14048
mp 917 14049 1025
spec 7421 20 7433
mp 1030 14051 1098
mp 1030 14052 1098
mp 14016 14050 14053
mp 13978 14014 14054
= 13766 13975
+ 888 10648
= 13714 14057
+ 14057 0
= 13773 14059
imp 281 14060
imp 14058 14061
= 13733 8
+ 13733 113
= 14064 11
imp 632 14065
imp 14063 14066
all 14067
= 13752 8
+ 13752 20
= 14070 11
imp 281 14071
imp 14069 14072
all 14073
all 14074
spec 351 13766 687
spec 14075 8 14076
spec 14068 13975 14077
spec 14062 10466 14078
= 13714 0
+ 57 13720
+ 57 13713
= 14082 0
+ 10464 13779
+ 10463 10792
= 14085 10642
+ 10470 10798
= 14087 10648
+ 10474 13786
= 14089 13981
imp 14088 14090
imp 917 14091
+ 909 1922
= 14093 8
+ 10481 13794
= 14095 956
imp 14094 14096
imp 917 14097
all 14098
+ 925 1931
= 14100 8
+ 1105 13802
= 14102 372
imp 14101 14103
imp 961 14104
all 14105
all 14106
spec 11149 10792 11150
spec 14107 57 14108
spec 14099 10642 14109
spec 14092 0 14110
mp 917 14111 1025
= 12976 10647
= 12978 10691
imp 14113 14114
imp 1286 14115
= 12985 1314
imp 12984 14117
imp 1286 14118
all 14119
+ 924 1930
= 14121 8
+ 1151 2077
= 14123 372
imp 14122 14124
imp 1319 14125
all 14126
all 14127
spec 11935 10791 11936
spec 14128 1 14129
spec 14120 10641 14130
spec 14116 8 14131
mp 1286 14132 1365
spec 12999 20 13011
mp 917 14134 1025
mp 1030 14135 1098
mp 12971 14133 14136
mp 14086 14112 14137
= 13720 13779
= 13713 0
= 14082 10546
imp 14140 14141
imp 10545 14142
= 13732 0
+ 57 13732
= 14145 11
imp 14144 14146
imp 2532 14147
all 14148
spec 2544 13720 2545
spec 14149 10464 14150
spec 14143 13779 14151
mp 10543 14152 10564
= 2789 10608
= 13713 11414
imp 632 14155
imp 14154 14156
= 1846 8
= 13732 11
imp 797 14159
imp 14158 14160
all 14161
+ 1799 20
= 14163 11
imp 281 14164
imp 1800 14165
all 14166
all 14167
spec 351 5 687
spec 14168 20 14169
spec 14162 10361 14170
spec 14157 10793 14171
mp 12561 14172 12642
mp 10876 14173 10925
subst 14140 13878 13779 13955 14174
mp 14139 14153 14175
subst 14083 14084 13975 14138 14176
spec 353 13720 687
subst 14080 14081 13975 14177 14178
mp 14056 14079 14179
mp 10542 14180 10602
subst 13774 13976 13776 14055 14181
subst 13774 13776 13765 13974 14182
mp 13771 13772 14183
intro 14184
mp 13731 13769 14185
+ 875 0
= 14187 2789
imp 14188 95
all 14189
imp 14190 95
+ 750 0
= 14192 1846
imp 14193 95
all 14194
imp 14195 95
+ 1846 8
= 13740 14197
imp 14198 95
all 14199
imp 14200 95
imp 5175 14201
imp 14196 14202
+ 837 0
= 14204 1799
imp 14205 95
all 14206
imp 14207 95
+ 13867 0
+ 1799 8
= 14209 14210
imp 14211 95
all 14212
imp 14213 95
imp 109 14214
imp 14208 14215
all 14216
+ 1258 0
= 14218 113
imp 14219 95
all 14220
imp 14221 95
+ 1258 20
+ 14223 0
= 14224 136
imp 14225 95
all 14226
imp 14227 95
imp 109 14228
imp 14222 14229
all 14230
all 14231
spec 145 45 687
spec 14232 5 14233
spec 14217 9 14234
spec 14203 20 14235
= 14192 2789
imp 14237 95
all 14238
imp 14239 95
imp 788 14240
imp 4967 14241
spec 4985 20 4987
spec 14242 0 14243
mp 664 14244 687
mp 122 14245 9966
mp 14191 14236 14246
mp 303 14247 687
mp 13727 14186 14248
mp 13719 13721 14249
intro 14250
mp 13711 13712 14251
intro 14252
intro 14253
gen 14254
gen 14255
gen 14256
spec 13710 539 14257
spec 13706 128 14258
spec 13699 113 14259
mp 652 14260 687
mp 679 14261 687
intro 14262
mp 685 13697 14263
intro 14264
intro 14265
= 564 1
imp 14267 4938
* 534 0
+ 14269 1
= 14270 1
imp 14271 95
all 14272
imp 14273 95
imp 14274 95
imp 538 14275
imp 14276 95
imp 538 14277
imp 14278 95
imp 14268 14279
imp 14280 95
imp 14267 677
+ 14269 128
= 14283 1
imp 14284 95
all 14285
imp 14286 95
imp 14287 95
imp 556 14288
imp 14289 95
imp 538 14290
imp 14291 95
imp 14282 14292
imp 14293 95
= 534 1
= 128 1
imp 14295 14296
= 547 700
imp 14298 95
all 14299
imp 14300 95
* 700 0
+ 14302 237
= 14303 1
imp 14304 95
all 14305
imp 14306 95
imp 14307 95
imp 14301 14308
imp 14309 95
imp 13046 14310
imp 14311 95
imp 14297 14312
imp 14313 95
imp 14295 183
+ 14302 8
= 14316 1
imp 14317 95
all 14318
imp 14319 95
imp 14320 95
imp 5025 14321
imp 14322 95
imp 13046 14323
imp 14324 95
imp 14315 14325
imp 14326 95
imp 14327 797
imp 14314 14328
= 700 1
imp 14330 444
= 221 721
imp 14332 95
all 14333
imp 14334 95
* 721 0
+ 14336 20
= 14337 1
imp 14338 95
all 14339
imp 14340 95
imp 14341 95
imp 10044 14342
imp 14343 95
imp 14335 14344
imp 14345 95
imp 14331 14346
imp 14347 95
imp 14330 183
= 10 721
imp 14350 95
all 14351
imp 14352 95
+ 14336 8
= 14354 1
imp 14355 95
all 14356
imp 14357 95
imp 14358 95
imp 14353 14359
imp 14360 95
imp 14335 14361
imp 14362 95
imp 14349 14363
imp 14364 95
imp 14365 105
imp 14348 14366
all 14367
= 305 1
imp 14369 95
all 14370
imp 14371 95
imp 14372 95
imp 303 14373
imp 14374 95
imp 299 14375
imp 14376 95
imp 445 14377
imp 14378 95
imp 293 183
= 323 1
imp 14381 95
all 14382
imp 14383 95
imp 14384 95
imp 322 14385
imp 14386 95
imp 299 14387
imp 14388 95
imp 14380 14389
imp 14390 95
imp 14391 105
imp 14379 14392
all 14393
all 14394
spec 339 1 687
spec 14395 564 14396
spec 14368 113 14397
spec 14329 1 14398
mp 14294 14399 687
intro 4944
mp 14268 687 14401
mp 538 687 687
* 564 1
+ 14404 1
= 14405 1
spec 14272 1 687
* 534 1
+ 14408 1
= 14409 0
= 14409 2
= 14408 0
+ 57 563
* 14413 1
mul0 14413
law 14415
= 14408 51
+ 0 533
= 710 14418
spec 18 563 687
spec 14419 57 14420
refl 14404
law 14422
subst 14417 564 14413 14421 14423
subst 14412 14414 1 14416 14424
refl 14405
law 14426
subst 14411 14404 1 14425 14427
subst 14410 1285 1 1864 14428
mp 14406 14407 14429
intro 14430
mp 14274 14403 14431
intro 14432
intro 14433
mp 14278 14402 14434
intro 14435
mp 14281 14400 14436
intro 14437
mp 678 14266 14438
intro 14439
imp 14327 183
spec 531 564 687
spec 14441 113 14442
mp 14294 14443 687
mp 677 14440 14444
intro 14445
= 588 588
imp 14267 14447
+ 14269 582
= 14449 582
imp 14450 95
all 14451
imp 14452 95
imp 14453 95
imp 674 14454
imp 14455 95
imp 538 14456
imp 14457 95
imp 14448 14458
imp 14459 95
imp 14267 675
+ 14269 237
= 14462 582
imp 14463 95
all 14464
imp 14465 95
imp 14466 95
imp 551 14467
imp 14468 95
imp 538 14469
imp 14470 95
imp 14461 14471
imp 14472 95
= 237 582
imp 14295 14474
= 9974 700
imp 14476 95
all 14477
imp 14478 95
+ 14302 362
= 14480 696
imp 14481 95
all 14482
imp 14483 95
imp 14484 95
imp 14479 14485
imp 14486 95
imp 13046 14487
imp 14488 95
imp 14475 14489
imp 14490 95
= 0 582
imp 14295 14492
= 14316 696
imp 14494 95
all 14495
imp 14496 95
imp 14497 95
imp 5025 14498
imp 14499 95
imp 13046 14500
imp 14501 95
imp 14493 14502
imp 14503 95
imp 14504 2773
imp 14491 14505
= 8 696
imp 14330 14507
= 14337 5070
imp 14509 95
all 14510
imp 14511 95
imp 14512 95
imp 10044 14513
imp 14514 95
imp 14335 14515
imp 14516 95
imp 14508 14517
imp 14518 95
= 0 696
imp 14330 14520
= 14354 5070
imp 14522 95
all 14523
imp 14524 95
imp 14525 95
imp 14353 14526
imp 14527 95
imp 14335 14528
imp 14529 95
imp 14521 14530
imp 14531 95
imp 14532 105
imp 14519 14533
all 14534
= 8 5070
imp 293 14536
+ 533 720
= 305 14538
imp 14539 95
all 14540
imp 14541 95
imp 14542 95
imp 303 14543
imp 14544 95
imp 299 14545
imp 14546 95
imp 14537 14547
imp 14548 95
= 0 5070
imp 293 14550
= 323 14538
imp 14552 95
all 14553
imp 14554 95
imp 14555 95
imp 322 14556
imp 14557 95
imp 299 14558
imp 14559 95
imp 14551 14560
imp 14561 95
imp 14562 105
imp 14549 14563
all 14564
all 14565
spec 339 588 687
spec 14566 564 14567
spec 14535 128 14568
spec 14506 588 14569
mp 14473 14570 687
refl 588
law 14572
intro 14573
mp 14448 687 14574
mp 674 687 687
+ 14404 588
= 14577 588
spec 14451 1 687
+ 14408 582
= 14580 0
+ 1 588
spec 6 588 687
+ 0 582
= 14580 14584
refl 14577
law 14586
subst 14585 14404 1 14425 14587
subst 14581 14582 588 14583 14588
mp 14578 14579 14589
intro 14590
mp 14453 14576 14591
intro 14592
intro 14593
mp 14457 14575 14594
intro 14595
mp 14460 14571 14596
intro 14597
mp 676 14446 14598
intro 14599
imp 14267 2281
+ 14269 57
= 14602 57
imp 14603 95
all 14604
imp 14605 95
imp 14606 95
imp 668 14607
imp 14608 95
imp 538 14609
imp 14610 95
imp 14601 14611
imp 14612 95
imp 14267 669
+ 14269 539
= 14615 57
imp 14616 95
all 14617
imp 14618 95
imp 14619 95
imp 545 14620
imp 14621 95
imp 538 14622
imp 14623 95
imp 14614 14624
imp 14625 95
imp 14295 5037
= 10016 700
imp 14628 95
all 14629
imp 14630 95
+ 14302 563
= 14632 57
imp 14633 95
all 14634
imp 14635 95
imp 14636 95
imp 14631 14637
imp 14638 95
imp 13046 14639
imp 14640 95
imp 14627 14641
imp 14642 95
= 0 57
imp 14295 14644
= 14316 57
imp 14646 95
all 14647
imp 14648 95
imp 14649 95
imp 5025 14650
imp 14651 95
imp 13046 14652
imp 14653 95
imp 14645 14654
imp 14655 95
imp 14656 9665
imp 14643 14657
= 8 57
imp 14330 14659
= 14337 57
imp 14661 95
all 14662
imp 14663 95
imp 14664 95
imp 10044 14665
imp 14666 95
imp 14335 14667
imp 14668 95
imp 14660 14669
imp 14670 95
imp 14330 14644
= 14354 57
imp 14673 95
all 14674
imp 14675 95
imp 14676 95
imp 14353 14677
imp 14678 95
imp 14335 14679
imp 14680 95
imp 14672 14681
imp 14682 95
imp 14683 105
imp 14671 14684
all 14685
imp 293 14659
= 305 57
imp 14688 95
all 14689
imp 14690 95
imp 14691 95
imp 303 14692
imp 14693 95
imp 299 14694
imp 14695 95
imp 14687 14696
imp 14697 95
imp 293 14644
= 323 57
imp 14700 95
all 14701
imp 14702 95
imp 14703 95
imp 322 14704
imp 14705 95
imp 299 14706
imp 14707 95
imp 14699 14708
imp 14709 95
imp 14710 105
imp 14698 14711
all 14712
all 14713
spec 339 57 687
spec 14714 564 14715
spec 14686 362 14716
spec 14658 57 14717
mp 14626 14718 687
intro 2292
mp 14601 687 14720
+ 14404 57
= 14722 57
spec 14604 1 687
+ 14408 57
= 14725 0
= 14725 3500
refl 14722
law 14728
subst 14727 14404 1 14425 14729
subst 14726 916 57 1025 14730
mp 14723 14724 14731
intro 14732
mp 14606 11573 14733
intro 14734
intro 14735
mp 14610 14721 14736
intro 14737
mp 14613 14719 14738
intro 14739
mp 670 14600 14740
intro 14741
imp 608 95
imp 603 14743
imp 14744 95
= 5016 1
imp 14746 95
all 14747
imp 14748 95
imp 14749 597
imp 12689 183
imp 14751 95
imp 14750 14752
imp 14753 95
imp 14754 664
imp 4967 661
= 5 20
imp 14757 95
all 14758
imp 14759 95
imp 14760 183
imp 14761 95
imp 14756 14762
imp 14763 95
imp 14764 664
all 14765
spec 517 1 687
spec 14766 564 14767
spec 14755 0 14768
mp 14745 14769 687
mp 664 14742 14770
intro 14771
imp 596 95
imp 590 14773
imp 14774 95
imp 5052 95
all 14776
imp 14777 95
imp 14778 583
+ 696 0
= 14780 700
imp 14781 95
all 14782
imp 14783 95
imp 14784 183
imp 14785 95
imp 14779 14786
imp 14787 95
= 11 696
imp 14789 95
all 14790
imp 14791 95
imp 14788 14792
= 28 5070
imp 14794 95
all 14795
imp 14796 95
imp 14797 14789
+ 5070 0
= 14799 20
imp 14800 95
all 14801
imp 14802 95
imp 14803 183
imp 14804 95
imp 14798 14805
imp 14806 95
= 11 5070
imp 14808 95
all 14809
imp 14810 95
imp 14807 14811
all 14812
spec 517 588 687
spec 14813 564 14814
spec 14793 8 14815
mp 14775 14816 687
mp 660 14772 14817
intro 14818
imp 581 95
imp 580 14820
imp 14821 95
imp 11584 574
imp 13046 183
imp 14824 95
imp 14823 14825
imp 14826 95
imp 14827 13281
imp 13609 13278
imp 471 183
imp 14830 95
imp 14829 14831
imp 14832 95
imp 14833 13281
all 14834
spec 517 57 687
spec 14835 564 14836
spec 14828 20 14837
mp 14822 14838 687
mp 656 14819 14839
intro 14840
imp 14327 664
imp 529 664
all 14843
spec 513 1 687
spec 14844 564 14845
spec 14842 113 14846
mp 14294 14847 687
mp 652 14841 14848
intro 14849
imp 14504 14792
imp 444 14520
= 372 5070
imp 14853 95
all 14854
imp 14855 95
imp 14856 95
imp 231 14857
imp 14858 95
imp 471 14859
imp 14860 95
imp 14852 14861
imp 14862 95
imp 14863 14811
all 14864
spec 513 588 687
spec 14865 564 14866
spec 14851 128 14867
mp 14473 14868 687
mp 648 14850 14869
intro 14870
imp 573 95
imp 566 14872
imp 14873 95
= 680 700
imp 14875 95
all 14876
imp 14877 95
imp 14878 559
= 5016 563
imp 14880 95
all 14881
imp 14882 95
imp 14883 183
imp 14884 95
imp 14879 14885
imp 14886 95
imp 14887 10030
= 28 721
imp 14889 95
all 14890
imp 14891 95
imp 14892 10027
= 5069 20
imp 14894 95
all 14895
imp 14896 95
imp 14897 183
imp 14898 95
imp 14893 14899
imp 14900 95
imp 14901 10048
all 14902
spec 517 564 687
spec 14903 362 14904
spec 14888 237 14905
mp 14874 14906 687
mp 643 14871 14907
intro 14908
imp 14656 13281
imp 444 14644
= 372 57
imp 14912 95
all 14913
imp 14914 95
imp 14915 95
imp 231 14916
imp 14917 95
imp 471 14918
imp 14919 95
imp 14911 14920
imp 14921 95
imp 14922 13281
all 14923
spec 513 57 687
spec 14924 564 14925
spec 14910 362 14926
mp 14626 14927 687
mp 638 14909 14928
intro 14929
imp 14267 183
= 10 534
imp 14932 95
all 14933
imp 14934 95
+ 14269 8
= 14936 1
imp 14937 95
all 14938
imp 14939 95
imp 14940 95
imp 14935 14941
imp 14942 95
imp 538 14943
imp 14944 95
imp 14931 14945
imp 14946 95
spec 14329 0 14398
mp 14294 14948 687
imp 597 183
+ 12716 0
= 14951 1
imp 14952 183
all 14953
spec 206 0 687
spec 205 1 14955
imp 225 95
imp 14957 664
spec 343 1 687
spec 14958 0 14959
+ 10096 8
+ 14961 0
= 14962 1
imp 14963 95
all 14964
imp 14965 95
= 221 14961
imp 14967 95
all 14968
imp 14969 95
+ 10060 20
= 221 14971
imp 14972 95
all 14973
imp 14974 95
+ 14971 0
= 14976 8
imp 14977 95
all 14978
imp 14979 95
imp 14980 225
imp 14975 14981
spec 12736 14951 12738
spec 14982 1 14983
+ 57 16
= 14985 14951
spec 14968 16 687
+ 57 10049
= 14988 0
+ 61 12755
= 0 14961
= 14961 0
+ 12756 13356
+ 12755 12916
= 14994 12755
+ 12761 13362
+ 61 10641
= 14996 14997
imp 14016 14998
imp 917 14999
= 14017 8
= 14019 956
imp 15001 15002
imp 917 15003
all 15004
= 14025 372
imp 14024 15006
imp 961 15007
all 15008
all 15009
+ 1287 113
= 15011 8
+ 1461 990
= 15013 372
imp 15012 15014
imp 961 15015
all 15016
all 15017
all 15018
spec 1006 12755 1019
spec 15019 12916 15020
spec 15010 57 15021
spec 15005 12755 15022
spec 15000 0 15023
mp 917 15024 1025
spec 7421 8 7433
mp 1030 15026 1098
mp 1030 15027 1098
mp 14995 15025 15028
= 10096 10642
+ 10642 0
= 14961 15031
imp 105 15032
imp 15030 15033
= 10060 8
= 14971 11
imp 281 15036
imp 15035 15037
all 15038
+ 766 20
= 15040 11
imp 281 15041
imp 10774 15042
all 15043
all 15044
spec 351 12716 687
spec 15045 0 15046
spec 15039 12756 15047
spec 15034 13356 15048
mp 12798 15049 12894
mp 13420 15050 13454
subst 14992 14993 14990 15029 15051
refl 14951
law 15053
subst 14991 14951 14990 15052 15054
+ 61 12819
+ 12754 15056
+ 61 10791
+ 12760 15058
= 15059 14997
imp 12971 15060
imp 917 15061
+ 61 10797
+ 10509 15063
= 15064 956
imp 12977 15065
imp 917 15066
all 15067
+ 61 1921
+ 10515 15069
= 15070 372
imp 12984 15071
imp 961 15072
all 15073
all 15074
spec 13547 12819 13548
spec 15075 57 15076
spec 15068 12755 15077
spec 15062 0 15078
mp 917 15079 1025
mp 12969 15080 13014
= 16 15056
= 14988 12801
imp 11313 15083
imp 10557 15084
+ 57 10120
= 15086 11
imp 11319 15087
imp 2532 15088
all 15089
spec 2544 16 2545
spec 15090 12754 15091
spec 15085 15056 15092
mp 12799 15093 12965
+ 13356 12820
+ 12916 12819
= 15096 12819
+ 13362 12824
= 15098 15058
imp 13908 15099
imp 1030 15100
= 13909 8
+ 10510 10838
= 15103 956
imp 15102 15104
imp 1030 15105
all 15106
+ 10516 10844
= 15108 372
imp 13916 15109
imp 1049 15110
all 15111
all 15112
spec 13391 12819 13392
spec 15113 57 15114
spec 15107 12819 15115
spec 15101 0 15116
mp 1030 15117 1098
spec 13938 8 13950
mp 917 15119 1025
mp 1286 15120 1365
mp 15097 15118 15121
= 10049 13422
imp 281 15123
imp 13421 15124
spec 11421 13356 11422
spec 15125 12820 15126
mp 13420 15127 13454
mp 12858 15128 12891
subst 11313 15095 15056 15122 15129
mp 15082 15094 15130
subst 14989 15057 14990 15081 15131
subst 14989 14990 14951 15055 15132
mp 14986 14987 15133
intro 15134
mp 14970 14984 15135
imp 14992 14980
spec 111 14951 687
spec 15137 1 15138
mp 14952 15139 687
mp 14966 15136 15140
mp 12722 12723 15141
intro 15142
mp 14957 14960 15143
mp 664 14956 15144
= 10 1
imp 15146 95
all 15147
imp 15148 95
imp 15149 95
spec 342 1 803
mp 15150 15151 15143
mp 103 15145 15152
intro 15153
gen 15154
gen 15155
spec 14954 563 15156
spec 14950 0 15157
mp 602 15158 687
intro 15159
mp 14931 687 15160
imp 597 5025
imp 14952 12694
all 15163
= 13641 8
imp 15165 95
all 15166
imp 15167 95
imp 15168 95
spec 13656 0 13657
mp 15169 15170 15143
intro 15171
gen 15172
gen 15173
spec 15164 563 15174
spec 15162 0 15175
mp 602 15176 687
mp 14935 687 15177
* 564 57
+ 15179 0
= 15180 1
spec 14938 57 687
* 534 57
+ 15183 0
= 15184 1
imp 597 15185
* 12716 57
+ 15187 0
= 15188 1
imp 14952 15189
all 15190
* 10096 57
+ 15192 8
= 5 15193
imp 15194 95
all 15195
imp 15196 95
+ 15193 0
= 15198 1
imp 15199 95
all 15200
imp 15201 95
* 10060 57
+ 15203 20
+ 15204 0
= 15205 8
imp 15206 95
all 15207
imp 15208 95
= 11 15204
imp 15210 95
all 15211
imp 15212 95
= 15193 0
imp 15213 15214
imp 15209 15215
spec 206 15188 687
spec 15216 1 15217
= 221 15193
imp 15219 95
all 15220
imp 15221 95
imp 15222 95
spec 14958 15188 14959
mp 15223 15224 15143
mp 15202 15218 15225
s 15193
+ 15227 0
= 15228 1
imp 15229 95
all 15230
imp 15231 95
imp 15232 95
s 15204
+ 15234 0
= 15235 8
imp 15236 95
all 15237
imp 15238 95
imp 15239 95
imp 15240 15213
spec 343 15188 687
spec 15241 1 15242
mp 15233 15243 15143
mp 15197 15226 15244
intro 15245
gen 15246
gen 15247
spec 15191 563 15248
spec 15186 0 15249
mp 602 15250 687
mp 15181 15182 15251
intro 15252
mp 14940 15178 15253
intro 15254
intro 15255
mp 14944 15161 15256
intro 15257
mp 14947 14949 15258
intro 15259
imp 14754 14750
imp 14764 14756
all 15262
spec 219 1 687
spec 15263 564 15264
spec 15261 0 15265
mp 14745 15266 687
mp 600 15267 687
mp 602 15260 15268
intro 15269
intro 15270
mp 634 14930 15271
intro 15272
= 8 588
imp 14267 15274
= 161 534
imp 15276 95
all 15277
imp 15278 95
+ 14269 20
= 15280 582
imp 15281 95
all 15282
imp 15283 95
imp 15284 95
imp 15279 15285
imp 15286 95
imp 538 15287
imp 15288 95
imp 15275 15289
imp 15290 95
spec 14506 8 14569
mp 14473 15292 687
= 0 10031
imp 14330 15294
all 15295
= 721 1
= 0 10049
imp 15297 15298
all 15299
all 15300
= 10060 1
imp 15302 15298
all 15303
all 15304
all 15305
+ 10120 0
= 15307 8
imp 15308 95
all 15309
imp 15310 95
= 11 10120
imp 15312 95
all 15313
imp 15314 95
spec 205 10049 14955
s 10120
+ 15317 0
= 15318 8
imp 15319 95
all 15320
imp 15321 95
imp 15322 95
s 10142
+ 15324 0
= 15325 8
imp 15326 95
all 15327
imp 15328 95
imp 15329 95
= 11 10142
imp 15331 95
all 15332
imp 15333 95
imp 15330 15334
spec 343 10049 687
spec 15335 0 15336
= 12387 1
imp 15338 95
all 15339
imp 15340 95
= 221 766
imp 15342 95
all 15343
imp 15344 95
= 221 768
imp 15346 95
all 15347
imp 15348 95
= 4330 8
imp 15350 95
all 15351
imp 15352 95
imp 15353 225
imp 15349 15354
spec 12736 10060 12738
spec 15355 1 15356
= 1519 10060
spec 15343 113 687
+ 54 10767
= 0 766
+ 54 10877
+ 54 10544
+ 15362 15363
+ 10877 10544
= 15365 10767
+ 54 1923
+ 54 910
+ 15367 15368
+ 54 1580
= 15369 15370
imp 1990 15371
imp 1286 15372
= 1991 8
= 1994 1314
imp 15374 15375
imp 1286 15376
all 15377
= 2001 372
imp 1999 15379
imp 1319 15380
all 15381
all 15382
+ 1957 113
= 15384 8
+ 2008 1063
= 15386 372
imp 15385 15387
imp 1319 15388
all 15389
all 15390
all 15391
spec 1358 10877 1359
spec 15392 10544 15393
spec 15383 1 15394
spec 15378 10767 15395
spec 15373 0 15396
mp 1286 15397 1365
= 10808 10658
imp 2032 15399
imp 1286 15400
= 2036 1314
imp 10813 15402
imp 1286 15403
all 15404
= 2043 372
imp 2041 15406
imp 1319 15407
all 15408
all 15409
+ 1956 113
= 15411 8
+ 2050 1063
= 15413 372
imp 15412 15414
imp 1319 15415
all 15416
all 15417
all 15418
spec 1358 10798 1359
spec 15419 10470 15420
spec 15410 1 15421
spec 15405 10648 15422
spec 15401 8 15423
mp 1286 15424 1365
= 10845 10698
imp 2074 15426
imp 1286 15427
= 2078 1314
imp 10850 15429
imp 1286 15430
all 15431
= 2085 372
imp 2083 15433
imp 1319 15434
all 15435
all 15436
+ 1955 113
= 15438 8
+ 2092 1063
= 15440 372
imp 15439 15441
imp 1319 15442
all 15443
all 15444
all 15445
spec 1358 10797 1359
spec 15446 10182 15447
spec 15437 1 15448
spec 15432 10647 15449
spec 15428 20 15450
mp 1286 15451 1365
spec 2119 113 2139
mp 1030 15453 1098
mp 917 15454 1025
mp 10837 15452 15455
mp 10800 15425 15456
mp 15366 15398 15457
= 57 15363
= 113 15362
= 128 1924
+ 1924 0
= 766 15462
imp 2151 15463
imp 15461 15464
= 768 11
imp 2151 15466
imp 1833 15467
all 15468
spec 9674 57 9675
spec 15469 15362 15470
spec 15465 15363 15471
= 0 1924
= 1924 0
+ 1 10877
= 2180 5
= 1923 0
= 2184 5
= 1922 0
= 2188 5
= 1921 0
= 1921 2
refl 10797
law 15483
subst 15482 890 113 2863 15484
subst 15481 2853 113 2855 15485
refl 10897
law 15487
subst 15480 10797 113 15486 15488
+ 0 1921
= 1922 15490
refl 10798
law 15492
subst 15491 355 1 2216 15493
subst 15479 10897 1799 15489 15494
subst 15479 1799 113 2840 15495
refl 10893
law 15497
subst 15478 10798 113 15496 15498
+ 0 1922
= 1923 15500
refl 10877
law 15502
subst 15501 905 1 1902 15503
subst 15477 10893 1799 15499 15504
subst 15477 1799 113 2840 15505
refl 15475
law 15507
subst 15476 10877 113 15506 15508
+ 0 1923
= 1924 15510
refl 15362
law 15512
subst 15511 54 1 1913 15513
subst 15474 15475 1799 15509 15514
subst 15474 1799 113 2840 15515
subst 15473 15362 113 15516 15513
mp 15460 15472 15517
spec 2247 10544 2249
= 57 10470
spec 2253 10470 2259
= 57 10182
spec 2263 10182 2269
spec 2273 57 2279
mp 2281 15524 2292
mp 15522 15523 15525
mp 15520 15521 15526
mp 10545 15519 15527
mp 15459 15518 15528
subst 10775 15364 15360 15458 15529
refl 10060
law 15531
subst 15361 10060 15360 15530 15532
+ 15363 15362
+ 10544 10877
= 15535 10767
+ 910 1923
= 15537 1580
+ 15368 15367
= 15539 15370
imp 15538 15540
imp 1286 15541
+ 926 1932
= 15543 8
+ 1034 1993
= 15545 1314
imp 15544 15546
imp 1286 15547
all 15548
+ 949 1944
= 15550 8
+ 1043 2000
= 15552 372
imp 15551 15553
imp 1319 15554
all 15555
all 15556
+ 970 113
= 15558 8
+ 1053 1063
= 15560 372
imp 15559 15561
imp 1319 15562
all 15563
all 15564
all 15565
spec 1358 10544 1359
spec 15566 10877 15567
spec 15557 1 15568
spec 15549 10767 15569
spec 15542 0 15570
mp 1286 15571 1365
= 14093 1274
+ 10481 10807
= 15574 10658
imp 15573 15575
imp 1286 15576
+ 1105 2035
= 15578 1314
imp 14101 15579
imp 1286 15580
all 15581
+ 948 1943
= 15583 8
+ 1114 2042
= 15585 372
imp 15584 15586
imp 1319 15587
all 15588
all 15589
+ 969 113
= 15591 8
+ 1123 1063
= 15593 372
imp 15592 15594
imp 1319 15595
all 15596
all 15597
all 15598
spec 1358 10470 1359
spec 15599 10798 15600
spec 15590 1 15601
spec 15582 10648 15602
spec 15577 8 15603
mp 1286 15604 1365
= 12983 1273
= 12985 10698
imp 15606 15607
imp 1286 15608
= 14123 1314
imp 14122 15610
imp 1286 15611
all 15612
+ 947 1942
= 15614 8
+ 1160 2084
= 15616 372
imp 15615 15617
imp 1319 15618
all 15619
all 15620
+ 968 113
= 15622 8
+ 1169 1063
= 15624 372
imp 15623 15625
imp 1319 15626
all 15627
all 15628
all 15629
spec 1358 10182 1359
spec 15630 10797 15631
spec 15621 1 15632
spec 15613 10647 15633
spec 15609 20 15634
mp 1286 15635 1365
spec 12999 113 13011
mp 917 15637 1025
mp 1030 15638 1098
mp 14113 15636 15639
mp 14088 15605 15640
mp 15536 15572 15641
+ 911 0
= 4660 15643
imp 797 15644
imp 2244 15645
spec 4719 15363 4720
spec 15646 15362 15647
+ 54 12632
+ 15363 15649
+ 10544 12632
= 15651 10544
+ 54 2550
+ 15368 15653
= 15654 15368
imp 2957 15655
imp 1286 15656
= 2958 8
= 2961 1314
imp 15658 15659
imp 1286 15660
all 15661
= 2968 372
imp 2966 15663
imp 1319 15664
all 15665
all 15666
spec 15566 12632 15567
spec 15667 1 15668
spec 15662 10544 15669
spec 15657 0 15670
mp 1286 15671 1365
+ 10481 10953
= 15673 10481
imp 2996 15674
imp 1286 15675
= 2999 1314
imp 11904 15677
imp 1286 15678
all 15679
= 3005 372
imp 3004 15681
imp 1319 15682
all 15683
all 15684
spec 15599 10366 15600
spec 15685 1 15686
spec 15680 10470 15687
spec 15676 8 15688
mp 1286 15689 1365
= 11919 10515
imp 2451 15691
imp 1286 15692
= 3023 1314
imp 10421 15694
imp 1286 15695
all 15696
= 3027 372
imp 2460 15698
imp 1319 15699
all 15700
all 15701
spec 15630 10365 15631
spec 15702 1 15703
spec 15697 10182 15704
spec 15693 20 15705
mp 1286 15706 1365
spec 2495 113 2516
mp 1286 15708 1365
mp 1030 15709 1098
mp 10408 15707 15710
mp 11893 15690 15711
mp 15652 15672 15712
= 1 15649
= 1029 15643
imp 4918 15715
imp 2244 15716
spec 12952 15363 12953
spec 15717 15649 15718
mp 15459 15719 15528
spec 4920 12632 4921
= 1 10366
spec 4925 10366 4926
= 1 10365
spec 4930 10365 4931
spec 4935 1 4936
mp 4938 15726 4944
mp 15724 15725 15727
mp 15722 15723 15728
mp 12633 15721 15729
mp 15714 15720 15730
subst 12915 15650 15363 15713 15731
subst 2151 1029 15363 15732 12964
mp 15459 15648 15733
mp 15460 15734 15517
subst 4661 15534 15360 15642 15735
subst 4661 15360 10060 15533 15736
mp 15358 15359 15737
intro 15738
mp 15345 15357 15739
imp 10775 15353
spec 111 10060 687
spec 15741 1 15742
mp 15302 15743 687
mp 15341 15740 15744
mp 12722 12723 15745
intro 15746
mp 15323 15337 15747
mp 15315 15316 15748
= 10 10120
imp 15750 95
all 15751
imp 15752 95
imp 15753 95
spec 342 10049 803
mp 15754 15755 15747
mp 15311 15749 15756
intro 15757
gen 15758
gen 15759
gen 15760
gen 15761
spec 15306 563 15762
spec 15301 539 15763
spec 15296 237 15764
spec 14493 8 15765
mp 14267 15766 687
intro 15767
mp 15275 687 15768
= 698 10034
imp 15770 95
all 15771
imp 15772 95
imp 15773 5025
imp 583 15774
= 5016 10031
= 719 10052
imp 15777 95
all 15778
imp 15779 95
imp 15780 14353
imp 15776 15781
all 15782
= 5069 10049
+ 737 737
= 15318 15785
imp 15786 95
all 15787
imp 15788 95
= 10 737
imp 15790 95
all 15791
imp 15792 95
imp 15789 15793
imp 15784 15794
all 15795
all 15796
= 11596 10049
= 15318 10084
imp 15799 95
all 15800
imp 15801 95
= 10 766
imp 15803 95
all 15804
imp 15805 95
imp 15802 15806
imp 15798 15807
all 15808
all 15809
all 15810
imp 12391 95
imp 15353 95
= 10 768
imp 15814 95
all 15815
imp 15816 95
imp 15813 15817
spec 233 10060 687
spec 15818 0 15819
+ 10120 10084
+ 15821 8
s 15822
+ 15823 0
= 15824 15822
imp 15825 95
all 15826
imp 15827 95
+ 10049 10069
+ 15829 0
spec 173 15830 687
+ 11504 15317
+ 15832 766
+ 15833 0
= 15834 15822
imp 15835 95
all 15836
imp 15837 95
= 15824 15833
imp 15839 95
all 15840
imp 15841 95
+ 10142 10141
+ 15843 20
s 15844
+ 15845 0
+ 10781 15324
+ 15847 768
= 15846 15848
imp 15849 95
all 15850
imp 15851 95
+ 15848 0
= 15853 8
imp 15854 95
all 15855
imp 15856 95
= 15846 8
imp 15858 95
all 15859
imp 15860 95
imp 15857 15861
imp 15852 15862
+ 128 237
+ 831 831
+ 15864 15865
+ 15866 113
s 15867
+ 15868 0
= 15869 20
imp 15870 95
all 15871
imp 15872 95
= 15869 8
imp 15874 95
all 15875
imp 15876 95
imp 109 15877
imp 15873 15878
all 15879
+ 11596 10050
+ 15881 10060
s 15830
spec 126 15883 687
spec 15880 15882 15884
spec 15863 15830 15885
+ 15883 1
= 15887 15882
spec 15840 1 687
+ 15823 1
= 15890 0
+ 61 11084
= 0 15833
= 15833 0
+ 888 11694
+ 61 15895
+ 15896 15360
+ 15895 10767
= 15898 11084
+ 902 1580
+ 889 10949
= 15900 15901
+ 61 902
+ 15903 15370
+ 61 15901
= 15904 15905
imp 15902 15906
imp 1030 15907
+ 921 1590
= 15909 8
+ 1033 1657
= 15911 956
imp 15910 15912
imp 1030 15913
all 15914
+ 944 1604
= 15916 8
+ 1042 1665
= 15918 372
imp 15917 15919
imp 1049 15920
all 15921
all 15922
+ 965 113
= 15924 8
+ 1052 1063
= 15926 372
imp 15925 15927
imp 1049 15928
all 15929
all 15930
all 15931
spec 1079 15895 1092
spec 15932 10767 15933
spec 15923 57 15934
spec 15915 11084 15935
spec 15908 0 15936
mp 1030 15937 1098
+ 11694 10648
= 15939 10189
+ 901 1274
= 15941 10949
+ 61 901
+ 15943 10658
= 15944 10952
imp 15942 15945
imp 1030 15946
+ 920 1288
= 15948 8
+ 1104 1702
= 15950 956
imp 15949 15951
imp 1030 15952
all 15953
+ 943 1303
= 15955 8
+ 1113 1710
= 15957 372
imp 15956 15958
imp 1049 15959
all 15960
all 15961
+ 964 113
= 15963 8
+ 1122 1063
= 15965 372
imp 15964 15966
imp 1049 15967
all 15968
all 15969
all 15970
spec 1079 11694 1092
spec 15971 10648 15972
spec 15962 57 15973
spec 15954 10189 15974
spec 15947 8 15975
mp 1030 15976 1098
+ 11693 10647
= 15978 10188
+ 900 1273
= 15980 10948
+ 11749 10698
= 15982 10999
imp 15981 15983
imp 1030 15984
+ 919 1287
= 15986 8
+ 1150 1461
= 15988 956
imp 15987 15989
imp 1030 15990
all 15991
+ 942 1302
= 15993 8
+ 1159 1469
= 15995 372
imp 15994 15996
imp 1049 15997
all 15998
all 15999
+ 963 113
= 16001 8
+ 1168 1063
= 16003 372
imp 16002 16004
imp 1049 16005
all 16006
all 16007
all 16008
spec 1079 11693 1092
spec 16009 10647 16010
spec 16000 57 16011
spec 15992 10188 16012
spec 15985 20 16013
mp 1030 16014 1098
+ 1194 1504
= 16016 10288
imp 1193 16017
imp 1503 16018
= 16016 10292
imp 1201 16020
imp 1503 16021
all 16022
= 16016 372
imp 1201 16024
imp 10735 16025
all 16026
all 16027
+ 1194 990
= 16029 372
imp 1212 16030
imp 10735 16031
all 16032
all 16033
all 16034
spec 10755 609 10756
spec 16035 57 16036
spec 16028 609 16037
spec 16023 892 16038
spec 16019 113 16039
mp 1503 16040 1542
mp 1193 16041 1236
mp 15979 16015 16042
mp 15940 15977 16043
mp 15899 15938 16044
= 10060 15360
= 15881 15896
= 15832 903
+ 903 0
= 15833 16049
imp 10775 16050
imp 16048 16051
= 15847 8
= 15848 11
imp 1823 16054
imp 16053 16055
all 16056
+ 831 113
s 15864
+ 16058 16059
= 16060 8
+ 16060 20
= 16062 11
imp 281 16063
imp 16061 16064
all 16065
all 16066
spec 351 15881 687
spec 16067 10060 16068
spec 16057 15896 16069
spec 16052 15360 16070
= 15832 0
+ 61 10767
+ 54 10332
+ 16073 16074
+ 10767 10332
= 16076 15895
+ 889 1278
+ 1580 16078
= 16079 902
+ 61 1580
+ 54 16078
+ 16081 16082
= 16083 15903
imp 16080 16084
imp 1030 16085
+ 890 1291
+ 1590 16087
= 16088 8
+ 61 1590
+ 54 16087
+ 16090 16091
= 16092 956
imp 16089 16093
imp 1030 16094
all 16095
+ 1604 5600
= 16097 8
+ 61 1604
+ 54 5600
+ 16099 16100
= 16101 372
imp 16098 16102
imp 1049 16103
all 16104
all 16105
+ 1619 113
= 16107 8
+ 61 1619
+ 16109 1063
= 16110 372
imp 16108 16111
imp 1049 16112
all 16113
all 16114
all 16115
spec 1079 10767 1092
spec 16116 10332 16117
spec 16106 57 16118
spec 16096 15895 16119
spec 16086 0 16120
mp 1030 16121 1098
+ 10648 10183
= 16123 11694
+ 10658 10203
= 16125 15943
imp 1413 16126
imp 917 16127
= 1414 8
+ 1702 10215
= 16130 956
imp 16129 16131
imp 917 16132
all 16133
+ 1710 10225
= 16135 372
imp 1423 16136
imp 961 16137
all 16138
all 16139
+ 1321 113
= 16141 8
+ 1719 990
= 16143 372
imp 16142 16144
imp 961 16145
all 16146
all 16147
all 16148
spec 1006 10648 1019
spec 16149 10183 16150
spec 16140 57 16151
spec 16134 11694 16152
spec 16128 8 16153
mp 917 16154 1025
+ 10698 10252
= 16156 11749
imp 1458 16157
imp 917 16158
= 1463 956
imp 12292 16160
imp 917 16161
all 16162
= 1471 372
imp 1468 16164
imp 961 16165
all 16166
all 16167
+ 1320 113
= 16169 8
+ 1478 990
= 16171 372
imp 16170 16172
imp 961 16173
all 16174
all 16175
all 16176
spec 1006 10647 1019
spec 16177 10182 16178
spec 16168 57 16179
spec 16163 11693 16180
spec 16159 20 16181
mp 917 16182 1025
spec 1508 113 1531
mp 1030 16184 1098
mp 1503 16185 1542
mp 12281 16183 16186
mp 16124 16155 16187
mp 16077 16122 16188
= 10050 16074
= 11596 16073
+ 888 1580
= 11504 16192
= 15317 0
+ 16192 0
= 15832 16195
imp 16194 16196
imp 16193 16197
= 10781 8
= 15324 0
= 15847 11
imp 16200 16201
imp 16199 16202
all 16203
= 16058 8
+ 16058 20
= 16206 11
imp 281 16207
imp 16205 16208
all 16209
all 16210
spec 351 11596 687
spec 16211 10050 16212
spec 16204 16073 16213
spec 16198 16074 16214
= 11504 0
+ 61 12632
+ 15360 16217
+ 10767 12632
= 16219 10767
+ 1580 2550
= 16221 1580
+ 61 2550
+ 15370 16223
= 16224 16081
imp 16222 16225
imp 917 16226
+ 1590 2558
= 16228 8
+ 1657 2616
= 16230 956
imp 16229 16231
imp 917 16232
all 16233
= 7301 8
+ 1665 2624
= 16236 372
imp 16235 16237
imp 961 16238
all 16239
all 16240
+ 1674 990
= 16242 372
imp 16108 16243
imp 961 16244
all 16245
all 16246
all 16247
spec 1006 10767 1019
spec 16248 12632 16249
spec 16241 57 16250
spec 16234 10767 16251
spec 16227 0 16252
mp 917 16253 1025
+ 10648 10366
= 16255 10648
+ 1274 1576
= 16257 1274
+ 10658 10953
= 16259 10658
imp 16258 16260
imp 1286 16261
+ 1288 1587
= 16263 8
+ 1702 2661
= 16265 1314
imp 16264 16266
imp 1286 16267
all 16268
= 7340 8
+ 1710 2668
= 16271 372
imp 16270 16272
imp 1319 16273
all 16274
all 16275
+ 1719 1063
= 16277 372
imp 16142 16278
imp 1319 16279
all 16280
all 16281
all 16282
spec 1358 10648 1359
spec 16283 10366 16284
spec 16276 1 16285
spec 16269 10648 16286
spec 16262 8 16287
mp 1286 16288 1365
= 14023 1273
+ 10698 10415
= 16291 10698
imp 16290 16292
imp 1286 16293
+ 1461 1746
= 16295 1314
imp 14031 16296
imp 1286 16297
all 16298
= 7379 8
+ 1469 1753
= 16301 372
imp 16300 16302
imp 1319 16303
all 16304
all 16305
+ 1478 1063
= 16307 372
imp 16170 16308
imp 1319 16309
all 16310
all 16311
all 16312
spec 1358 10647 1359
spec 16313 10365 16314
spec 16306 1 16315
spec 16299 10647 16316
spec 16294 20 16317
mp 1286 16318 1365
spec 7421 113 7433
mp 1030 16320 1098
mp 1030 16321 1098
mp 14018 16319 16322
mp 16256 16289 16323
mp 16220 16254 16324
= 0 16217
= 766 1581
+ 1581 0
= 11504 16328
imp 105 16329
imp 16327 16330
= 831 8
+ 831 20
= 16333 11
imp 281 16334
imp 16332 16335
all 16336
all 16337
spec 351 10060 687
spec 16338 0 16339
spec 10785 15360 16340
spec 16331 16217 16341
mp 16046 16342 15530
= 0 2551
= 2551 0
+ 0 12632
= 2798 11
= 2550 0
+ 1 10366
= 2802 5
= 1576 0
= 1865 5
= 1575 0
= 1575 2
refl 10365
law 16355
subst 16354 906 1 1880 16356
subst 16353 1285 1 1864 16357
refl 10616
law 16359
subst 16352 10365 1 16358 16360
+ 0 1575
= 1576 16362
refl 10366
law 16364
subst 16363 355 1 2216 16365
subst 16351 10616 1285 16361 16366
subst 16351 1285 1 1864 16367
refl 16349
law 16369
subst 16350 10366 1 16368 16370
+ 0 1576
= 2550 16372
refl 12632
law 16374
subst 16373 905 1 1902 16375
subst 16348 16349 1285 16371 16376
subst 16348 1285 1 1864 16377
refl 16346
law 16379
subst 16347 12632 1 16378 16380
+ 0 2550
= 2551 16382
refl 16217
law 16384
subst 16383 61 0 3089 16385
subst 16345 16346 2 16381 16386
subst 16345 2 0 3067 16387
subst 16344 16217 0 16388 16385
mp 16326 16343 16389
subst 16216 16218 16073 16325 16390
mp 16191 16215 16391
= 15086 0
+ 888 10471
+ 54 16394
+ 15363 16395
+ 10544 16394
= 16397 10332
+ 889 2306
+ 910 16399
= 16400 16078
+ 54 16399
+ 15368 16402
= 16403 16082
imp 16401 16404
imp 1286 16405
+ 890 2313
+ 926 16407
= 16408 8
+ 54 16407
+ 1034 16410
= 16411 1314
imp 16409 16412
imp 1286 16413
all 16414
+ 949 5941
= 16416 8
+ 54 5941
+ 1043 16418
= 16419 372
imp 16417 16420
imp 1319 16421
all 16422
all 16423
spec 15566 16394 15567
spec 16424 1 16425
spec 16415 10332 16426
spec 16406 0 16427
mp 1286 16428 1365
+ 10481 11209
= 16430 10203
imp 2409 16431
imp 917 16432
+ 1105 11217
= 16434 956
imp 10488 16435
imp 917 16436
all 16437
+ 61 2323
+ 1114 16439
= 16440 372
imp 2418 16441
imp 961 16442
all 16443
all 16444
+ 1123 990
= 16446 372
imp 15592 16447
imp 961 16448
all 16449
all 16450
all 16451
spec 1006 10470 1019
spec 16452 10471 16453
spec 16445 57 16454
spec 16438 10183 16455
spec 16433 8 16456
mp 917 16457 1025
= 10517 10252
imp 2451 16459
imp 917 16460
= 2455 956
imp 10421 16462
imp 917 16463
all 16464
= 2462 372
imp 2460 16466
imp 961 16467
all 16468
all 16469
+ 1169 990
= 16471 372
imp 15623 16472
imp 961 16473
all 16474
all 16475
all 16476
spec 1006 10182 1019
spec 16477 10365 16478
spec 16470 57 16479
spec 16465 10182 16480
spec 16461 20 16481
mp 917 16482 1025
mp 10408 16483 15710
mp 10473 16458 16484
mp 16398 16429 16485
= 10049 16395
= 15086 15643
imp 11319 16488
imp 2244 16489
= 10142 0
+ 57 10142
= 16492 11
imp 16491 16493
imp 2532 16494
all 16495
spec 2544 10049 2545
spec 16496 15363 16497
spec 16490 16395 16498
mp 15459 16499 15528
+ 54 10608
+ 54 10566
+ 16501 16502
+ 10608 10566
= 16504 16394
+ 1577 2307
= 16506 16399
+ 54 1577
+ 54 2307
+ 16508 16509
= 16510 16402
imp 16507 16511
imp 1286 16512
+ 1588 2314
= 16514 8
+ 1656 2617
= 16516 1314
imp 16515 16517
imp 1286 16518
all 16519
+ 1602 2324
= 16521 8
+ 1664 2625
= 16523 372
imp 16522 16524
imp 1319 16525
all 16526
all 16527
+ 1617 113
= 16529 8
+ 1673 1063
= 16531 372
imp 16530 16532
imp 1319 16533
all 16534
all 16535
all 16536
spec 1358 10608 1359
spec 16537 10566 16538
spec 16528 1 16539
spec 16520 16394 16540
spec 16513 0 16541
mp 1286 16542 1365
= 11346 11209
imp 2658 16544
imp 1030 16545
= 11352 956
imp 11351 16547
imp 1030 16548
all 16549
+ 1709 2419
= 16551 372
imp 2667 16552
imp 1049 16553
all 16554
all 16555
+ 1616 113
= 16557 8
+ 1718 1063
= 16559 372
imp 16558 16560
imp 1049 16561
all 16562
all 16563
all 16564
spec 1079 10366 1092
spec 16565 10471 16566
spec 16556 57 16567
spec 16550 10471 16568
spec 16546 8 16569
mp 1030 16570 1098
= 11382 10516
imp 2698 16572
imp 917 16573
= 2701 956
imp 11387 16575
imp 917 16576
all 16577
= 2707 372
imp 2706 16579
imp 961 16580
all 16581
all 16582
+ 1615 113
= 16584 8
+ 1761 990
= 16586 372
imp 16585 16587
imp 961 16588
all 16589
all 16590
all 16591
spec 1006 10365 1019
spec 16592 10365 16593
spec 16583 57 16594
spec 16578 10365 16595
spec 16574 20 16596
mp 917 16597 1025
spec 2736 113 2757
mp 1286 16599 1365
mp 1286 16600 1365
mp 11376 16598 16601
mp 11340 16571 16602
mp 16505 16543 16603
= 20 16502
= 8 16501
= 20 1578
+ 1578 0
= 10120 16608
imp 632 16609
imp 16607 16610
= 10142 11
imp 797 16612
imp 280 16613
all 16614
spec 2782 20 2783
spec 16615 16501 16616
spec 16611 16502 16617
= 0 1578
= 1578 0
+ 1 10608
= 1852 5
= 1577 0
= 1859 28
refl 10612
law 16625
subst 16624 10366 1 16368 16626
= 1577 16372
refl 10608
law 16629
subst 16628 888 8 2819 16630
subst 16623 10612 2795 16627 16631
subst 16623 2795 8 2797 16632
refl 16621
law 16634
subst 16622 10608 8 16633 16635
+ 0 1577
= 1578 16637
refl 16501
law 16639
subst 16638 54 1 1913 16640
subst 16620 16621 2789 16636 16641
subst 16620 2789 8 2790 16642
subst 16619 16501 8 16643 16640
mp 16606 16618 16644
= 0 2553
= 2553 0
+ 1 10566
= 2845 5
= 2307 0
= 2849 5
= 2306 0
= 2856 114
refl 10574
law 16654
subst 16653 10365 1 16358 16655
= 2306 16362
refl 10471
law 16658
subst 16657 889 20 1891 16659
subst 16652 10574 1856 16656 16660
subst 16652 1856 20 1858 16661
refl 10570
law 16663
subst 16651 10471 20 16662 16664
+ 0 2306
= 2307 16666
refl 10566
law 16668
subst 16667 905 1 1902 16669
subst 16650 10570 1846 16665 16670
subst 16650 1846 20 1847 16671
refl 16648
law 16673
subst 16649 10566 20 16672 16674
+ 0 2307
= 2553 16676
refl 16502
law 16678
subst 16677 54 1 1913 16679
subst 16647 16648 1846 16675 16680
subst 16647 1846 20 1847 16681
subst 16646 16502 20 16682 16679
mp 16605 16645 16683
subst 11319 16503 16395 16604 16684
mp 16487 16500 16685
subst 16393 16396 16074 16486 16686
spec 353 10049 687
subst 16194 14988 16074 16687 16688
mp 16190 16392 16689
subst 16072 16075 15896 16189 16690
mp 16047 16071 16691
mp 16046 16692 15530
subst 15894 15897 15892 16045 16693
refl 15882
law 16695
subst 15893 15882 15892 16694 16696
+ 15892 15649
+ 11084 12632
= 16699 11084
+ 15901 2550
= 16701 15901
+ 15905 15653
= 16703 15905
imp 16702 16704
imp 1030 16705
+ 890 10960
+ 16707 2558
= 16708 8
+ 61 16707
+ 16710 2960
= 16711 956
imp 16709 16712
imp 1030 16713
all 16714
+ 891 10972
+ 16716 2569
= 16717 8
+ 61 16716
+ 16719 2967
= 16720 372
imp 16718 16721
imp 1049 16722
all 16723
all 16724
* 609 539
+ 16726 892
+ 941 16727
+ 918 16728
+ 16729 113
= 16730 8
+ 61 16729
+ 16732 1063
= 16733 372
imp 16731 16734
imp 1049 16735
all 16736
all 16737
all 16738
spec 1079 11084 1092
spec 16739 12632 16740
spec 16725 57 16741
spec 16715 11084 16742
spec 16706 0 16743
mp 1030 16744 1098
= 10950 10949
= 10954 10952
imp 16746 16747
imp 1030 16748
= 10964 956
imp 10962 16750
imp 1030 16751
all 16752
+ 10972 1601
= 16754 8
+ 10975 2668
= 16756 372
imp 16755 16757
imp 1049 16758
all 16759
all 16760
+ 16728 113
= 16762 8
+ 61 16728
+ 16764 1063
= 16765 372
imp 16763 16766
imp 1049 16767
all 16768
all 16769
all 16770
spec 1079 10189 1092
spec 16771 10366 16772
spec 16761 57 16773
spec 16753 10189 16774
spec 16749 8 16775
mp 1030 16776 1098
= 10997 10948
= 11000 10999
imp 16778 16779
imp 1030 16780
= 11008 956
imp 11006 16782
imp 1030 16783
all 16784
+ 10971 1600
= 16786 8
+ 11016 1753
= 16788 372
imp 16787 16789
imp 1049 16790
all 16791
all 16792
+ 16727 113
= 16794 8
+ 61 16727
+ 16796 1063
= 16797 372
imp 16795 16798
imp 1049 16799
all 16800
all 16801
all 16802
spec 1079 10188 1092
spec 16803 10365 16804
spec 16793 57 16805
spec 16785 10188 16806
spec 16781 20 16807
mp 1030 16808 1098
spec 11033 113 11076
mp 3708 16810 1230
mp 3285 16811 3315
mp 10992 16809 16812
mp 10942 16777 16813
mp 16700 16745 16814
= 15883 15892
+ 888 15901
= 15823 16817
+ 16817 0
= 15890 16819
imp 4918 16820
imp 16818 16821
= 15845 8
+ 15845 1
= 16824 11
imp 4918 16825
imp 16823 16826
all 16827
= 15868 8
+ 15868 20
= 16830 11
imp 281 16831
imp 16829 16832
all 16833
all 16834
spec 351 15883 687
spec 16835 1 16836
spec 16828 15892 16837
spec 16822 15649 16838
= 15823 0
+ 57 15830
+ 57 15822
= 16842 0
+ 888 11116
+ 61 16844
+ 15363 16845
+ 10544 16844
= 16847 11084
+ 889 11124
+ 910 16849
= 16850 15901
+ 61 16849
+ 15368 16852
= 16853 15905
imp 16851 16854
imp 917 16855
+ 890 11133
+ 926 16857
= 16858 8
+ 61 16857
+ 1034 16860
= 16861 956
imp 16859 16862
imp 917 16863
all 16864
+ 918 11224
+ 891 16866
+ 949 16867
= 16868 8
+ 61 16867
+ 1043 16870
= 16871 372
imp 16869 16872
imp 961 16873
all 16874
all 16875
+ 1053 990
= 16877 372
imp 15559 16878
imp 961 16879
all 16880
all 16881
all 16882
spec 1006 10544 1019
spec 16883 16844 16884
spec 16876 57 16885
spec 16865 11084 16886
spec 16856 0 16887
mp 917 16888 1025
= 11125 10949
= 11128 10952
imp 16890 16891
imp 917 16892
= 11137 956
imp 11135 16894
imp 917 16895
all 16896
+ 948 16866
= 16898 8
+ 61 16866
+ 1114 16900
= 16901 372
imp 16899 16902
imp 961 16903
all 16904
all 16905
spec 16452 11116 16453
spec 16906 57 16907
spec 16897 10189 16908
spec 16893 8 16909
mp 917 16910 1025
= 10250 10948
= 11162 10999
imp 16912 16913
imp 917 16914
= 11168 956
imp 10260 16916
imp 917 16917
all 16918
+ 947 11224
= 16920 8
+ 61 11224
+ 1160 16922
= 16923 372
imp 16921 16924
imp 961 16925
all 16926
all 16927
spec 16477 10185 16478
spec 16928 57 16929
spec 16919 10188 16930
spec 16915 20 16931
mp 917 16932 1025
spec 10291 113 10323
mp 10284 16934 10325
mp 3471 16935 3504
mp 10242 16933 16936
mp 11118 16911 16937
mp 16848 16889 16938
= 15830 16845
= 15822 0
= 16842 15643
imp 16941 16942
imp 2244 16943
= 15844 0
+ 57 15844
= 16946 11
imp 16945 16947
imp 2532 16948
all 16949
spec 2544 15830 2545
spec 16950 15363 16951
spec 16944 16845 16952
mp 15459 16953 15528
+ 54 16844
+ 16955 16217
+ 16844 12632
= 16957 16844
+ 16849 2550
= 16959 16849
+ 54 16849
+ 16961 16223
= 16962 16852
imp 16960 16963
imp 917 16964
+ 16857 2558
= 16966 8
+ 54 16857
+ 16968 2616
= 16969 956
imp 16967 16970
imp 917 16971
all 16972
+ 16867 2569
= 16974 8
+ 54 16867
+ 16976 2624
= 16977 372
imp 16975 16978
imp 961 16979
all 16980
all 16981
+ 16726 609
+ 941 16983
+ 918 16984
+ 16985 113
= 16986 8
+ 54 16985
+ 16988 990
= 16989 372
imp 16987 16990
imp 961 16991
all 16992
all 16993
all 16994
spec 1006 16844 1019
spec 16995 12632 16996
spec 16982 57 16997
spec 16973 16844 16998
spec 16965 0 16999
mp 917 17000 1025
+ 11116 10366
= 17002 11116
+ 11124 1576
= 17004 11124
+ 11127 10953
= 17006 11127
imp 17005 17007
imp 1030 17008
+ 11133 1587
= 17010 8
+ 11136 2661
= 17012 956
imp 17011 17013
imp 1030 17014
all 17015
+ 16866 1601
= 17017 8
+ 16900 2668
= 17019 372
imp 17018 17020
imp 1049 17021
all 17022
all 17023
+ 16984 113
= 17025 8
+ 61 16984
+ 17027 1063
= 17028 372
imp 17026 17029
imp 1049 17030
all 17031
all 17032
all 17033
spec 1079 11116 1092
spec 17034 10366 17035
spec 17024 57 17036
spec 17016 11116 17037
spec 17009 8 17038
mp 1030 17039 1098
= 11250 10199
+ 11161 10415
= 17042 11161
imp 17041 17043
imp 1030 17044
+ 11167 1746
= 17046 956
imp 11258 17047
imp 1030 17048
all 17049
+ 11224 1600
= 17051 8
+ 16922 1753
= 17053 372
imp 17052 17054
imp 1049 17055
all 17056
all 17057
+ 16983 113
= 17059 8
+ 61 16983
+ 17061 1063
= 17062 372
imp 17060 17063
imp 1049 17064
all 17065
all 17066
all 17067
spec 1079 10185 1092
spec 17068 10365 17069
spec 17058 57 17070
spec 17050 10185 17071
spec 17045 20 17072
mp 1030 17073 1098
spec 11284 113 11304
mp 3708 17075 1230
mp 3708 17076 1230
mp 11245 17074 17077
mp 17003 17040 17078
mp 16958 17001 17079
= 15829 16955
+ 905 16849
= 15821 17082
+ 17082 0
= 15822 17084
imp 105 17085
imp 17083 17086
= 15843 8
= 15844 11
imp 281 17089
imp 17088 17090
all 17091
= 15866 8
+ 15866 20
= 17094 11
imp 281 17095
imp 17093 17096
all 17097
all 17098
spec 351 15829 687
spec 17099 0 17100
spec 17092 16955 17101
spec 17087 16217 17102
= 15821 0
+ 54 11311
+ 16395 17105
+ 16394 11311
= 17107 16844
+ 355 10200
+ 16399 17109
= 17110 16849
+ 54 17109
+ 16402 17112
= 17113 16961
imp 17111 17114
imp 1286 17115
+ 906 10212
+ 16407 17117
= 17118 8
+ 54 17117
+ 16410 17120
= 17121 1314
imp 17119 17122
imp 1286 17123
all 17124
+ 907 11225
+ 5941 17126
= 17127 8
+ 54 17126
+ 16418 17129
= 17130 372
imp 17128 17131
imp 1319 17132
all 17133
all 17134
+ 5952 113
= 17136 8
+ 54 5952
+ 17138 1063
= 17139 372
imp 17137 17140
imp 1319 17141
all 17142
all 17143
all 17144
spec 1358 16394 1359
spec 17145 11311 17146
spec 17135 1 17147
spec 17125 16844 17148
spec 17116 0 17149
mp 1286 17150 1365
+ 10471 10186
= 17152 11116
+ 2306 10200
= 17154 11124
+ 11209 10204
= 17156 11127
imp 17155 17157
imp 1030 17158
+ 2313 10212
= 17160 8
+ 11217 10216
= 17162 956
imp 17161 17163
imp 1030 17164
all 17165
+ 2323 11225
= 17167 8
+ 16439 11228
= 17169 372
imp 17168 17170
imp 1049 17171
all 17172
all 17173
+ 2334 113
= 17175 8
+ 6159 1063
= 17177 372
imp 17176 17178
imp 1049 17179
all 17180
all 17181
all 17182
spec 1079 10471 1092
spec 17183 10186 17184
spec 17174 57 17185
spec 17166 11116 17186
spec 17159 8 17187
mp 1030 17188 1098
+ 10365 10185
= 17190 10185
+ 1575 10199
= 17192 10199
+ 10516 10253
= 17194 11161
imp 17193 17195
imp 1030 17196
+ 1586 10211
= 17198 8
+ 2454 10261
= 17200 956
imp 17199 17201
imp 1030 17202
all 17203
+ 1600 11224
= 17205 8
+ 2461 11267
= 17207 372
imp 17206 17208
imp 1049 17209
all 17210
all 17211
+ 2469 1063
= 17213 372
imp 16585 17214
imp 1049 17215
all 17216
all 17217
all 17218
spec 1079 10365 1092
spec 17219 10185 17220
spec 17212 57 17221
spec 17204 10185 17222
spec 17197 20 17223
mp 1030 17224 1098
+ 1784 10286
= 17226 10286
imp 10284 17227
imp 10284 17228
= 17226 10292
imp 13402 17230
imp 10284 17231
all 17232
= 17226 372
imp 13402 17234
imp 10297 17235
all 17236
all 17237
+ 1784 10303
= 17239 372
imp 1800 17240
imp 10297 17241
all 17242
all 17243
all 17244
spec 10318 1 10319
spec 17245 609 17246
spec 17238 609 17247
spec 17233 609 17248
spec 17229 113 17249
mp 10284 17250 10325
mp 10284 17251 10325
mp 17191 17225 17252
mp 17153 17189 17253
mp 17108 17151 17254
= 10069 17105
+ 905 16399
= 10120 17257
+ 17257 0
= 15821 17259
imp 10340 17260
imp 17258 17261
= 10142 8
= 10141 0
= 15843 11
imp 17264 17265
imp 17263 17266
all 17267
= 15864 8
+ 15864 20
= 17270 11
imp 281 17271
imp 17269 17272
all 17273
all 17274
spec 351 10049 687
spec 17275 10069 17276
spec 17268 16395 17277
spec 17262 17105 17278
mp 16487 17279 16685
+ 15360 15360
+ 10767 10767
= 17282 11311
+ 1580 1580
= 17284 17109
+ 15370 15370
= 17286 17112
imp 17285 17287
imp 1286 17288
+ 1590 1590
= 17290 8
+ 1657 1657
= 17292 1314
imp 17291 17293
imp 1286 17294
all 17295
+ 1604 1604
= 17297 8
+ 1665 1665
= 17299 372
imp 17298 17300
imp 1319 17301
all 17302
all 17303
+ 1674 1063
= 17305 372
imp 16108 17306
imp 1319 17307
all 17308
all 17309
all 17310
spec 1358 10767 1359
spec 17311 10767 17312
spec 17304 1 17313
spec 17296 11311 17314
spec 17289 0 17315
mp 1286 17316 1365
= 10656 10200
= 10659 10204
imp 17318 17319
imp 1286 17320
= 10666 1314
imp 10665 17322
imp 1286 17323
all 17324
+ 1303 1303
= 17326 8
+ 1710 1710
= 17328 372
imp 17327 17329
imp 1319 17330
all 17331
all 17332
spec 16283 10648 16284
spec 17333 1 17334
spec 17325 10186 17335
spec 17321 8 17336
mp 1286 17337 1365
= 10696 10199
= 10699 10253
imp 17339 17340
imp 1286 17341
= 10706 1314
imp 10705 17343
imp 1286 17344
all 17345
+ 1302 1302
= 17347 8
+ 1469 1469
= 17349 372
imp 17348 17350
imp 1319 17351
all 17352
all 17353
spec 16313 10647 16314
spec 17354 1 17355
spec 17346 10185 17356
spec 17342 20 17357
mp 1286 17358 1365
spec 10730 113 10760
mp 1503 17360 1542
mp 1503 17361 1542
mp 10690 17359 17362
mp 10650 17338 17363
mp 17283 17317 17364
= 10084 16328
imp 10775 17366
imp 16327 17367
= 10141 11
imp 1823 17369
imp 10780 17370
all 17371
spec 16338 10060 16339
spec 17372 15360 17373
spec 17368 15360 17374
mp 16046 17375 15530
mp 16046 17376 15530
subst 10340 17281 17105 17365 17377
mp 17256 17280 17378
subst 17104 17106 16955 17255 17379
mp 17081 17103 17380
mp 16326 17381 16389
subst 16941 16956 16845 17080 17382
mp 16940 16954 17383
subst 16843 16846 15892 16939 17384
spec 353 15830 687
subst 16840 16841 15892 17385 17386
mp 16816 16839 17387
mp 15714 17388 15730
subst 15891 16698 15892 16815 17389
subst 15891 15892 15882 16697 17390
mp 15888 15889 17391
intro 17392
mp 15842 15886 17393
+ 15832 0
= 17395 15821
imp 17396 95
all 17397
imp 17398 95
+ 15847 0
= 17400 15843
imp 17401 95
all 17402
imp 17403 95
+ 15843 8
= 15853 17405
imp 17406 95
all 17407
imp 17408 95
imp 15353 17409
imp 17404 17410
+ 16060 0
= 17412 15866
imp 17413 95
all 17414
imp 17415 95
+ 16062 0
+ 15866 8
= 17417 17418
imp 17419 95
all 17420
imp 17421 95
imp 109 17422
imp 17416 17423
all 17424
+ 858 128
+ 237 362
s 17427
+ 17426 17428
+ 17429 0
= 17430 113
imp 17431 95
all 17432
imp 17433 95
+ 17429 20
+ 17435 0
= 17436 136
imp 17437 95
all 17438
imp 17439 95
imp 109 17440
imp 17434 17441
all 17442
all 17443
spec 145 15881 687
spec 17444 15829 17445
spec 17425 10060 17446
spec 17411 0 17447
+ 11504 0
= 17449 10120
imp 17450 95
all 17451
imp 17452 95
+ 10781 0
= 17454 10142
imp 17455 95
all 17456
imp 17457 95
+ 10142 8
= 17400 17459
imp 17460 95
all 17461
imp 17462 95
imp 15329 17463
imp 17458 17464
+ 16058 0
= 17466 15864
imp 17467 95
all 17468
imp 17469 95
+ 16206 0
+ 15864 8
= 17471 17472
imp 17473 95
all 17474
imp 17475 95
imp 109 17476
imp 17470 17477
all 17478
+ 17426 0
= 17480 113
imp 17481 95
all 17482
imp 17483 95
+ 17426 20
+ 17485 0
= 17486 136
imp 17487 95
all 17488
imp 17489 95
imp 109 17490
imp 17484 17491
all 17492
all 17493
spec 145 11596 687
spec 17494 10049 17495
spec 17479 10050 17496
spec 17465 10069 17497
= 17454 8
imp 17499 95
all 17500
imp 17501 95
imp 16216 17502
spec 111 11596 687
spec 17503 10049 17504
mp 15798 17505 687
mp 17453 17498 17506
mp 15802 17507 687
mp 17399 17448 17508
mp 12391 17509 687
mp 15838 17394 17510
mp 15828 15831 17511
intro 17512
mp 15812 15820 17513
intro 17514
intro 17515
gen 17516
gen 17517
gen 17518
gen 17519
spec 15811 563 17520
spec 15797 539 17521
spec 15783 237 17522
spec 15775 8 17523
mp 589 17524 687
mp 624 17525 687
mp 15279 687 17526
+ 15179 8
= 17528 588
spec 15282 57 687
= 15184 582
imp 583 17531
* 700 57
+ 17533 0
= 17534 10031
imp 15776 17535
all 17536
* 721 57
+ 17538 0
= 17539 10049
imp 15784 17540
all 17541
all 17542
+ 15203 0
= 17544 10049
imp 15798 17545
all 17546
all 17547
all 17548
* 766 57
+ 17550 8
= 15307 17551
imp 17552 95
all 17553
imp 17554 95
+ 17551 0
= 17556 10120
imp 17557 95
all 17558
imp 17559 95
* 768 57
+ 17561 20
+ 17562 0
= 17563 8
imp 17564 95
all 17565
imp 17566 95
= 11 17562
imp 17568 95
all 17569
imp 17570 95
= 17551 0
imp 17571 17572
imp 17567 17573
spec 206 17544 687
spec 17574 10049 17575
= 15318 17551
imp 17577 95
all 17578
imp 17579 95
imp 17580 95
spec 15335 17544 15336
+ 10120 17551
s 17583
+ 17584 0
= 17585 17583
imp 17586 95
all 17587
imp 17588 95
+ 10049 17544
spec 173 17590 687
= 17395 17583
imp 17592 95
all 17593
imp 17594 95
= 17585 15832
imp 17596 95
all 17597
imp 17598 95
+ 10142 17562
s 17600
+ 17601 0
= 17602 15847
imp 17603 95
all 17604
imp 17605 95
= 17400 8
imp 17607 95
all 17608
imp 17609 95
= 17602 8
imp 17611 95
all 17612
imp 17613 95
imp 17610 17614
imp 17606 17615
* 831 57
+ 17617 113
+ 15864 17618
s 17619
+ 17620 0
= 17621 20
imp 17622 95
all 17623
imp 17624 95
= 17621 8
imp 17626 95
all 17627
imp 17628 95
imp 109 17629
imp 17625 17630
all 17631
s 17590
spec 126 17633 687
spec 17632 15881 17634
spec 17616 17590 17635
+ 17633 1
= 17637 15881
spec 17597 1 687
+ 17584 1
= 17640 0
= 0 15832
refl 15881
law 17643
subst 17642 15881 15896 16691 17644
+ 15896 15649
+ 15895 12632
= 17647 15895
+ 902 2550
= 17649 902
+ 15903 15653
= 17651 15903
imp 17650 17652
imp 1030 17653
+ 921 2558
= 17655 8
+ 1033 2960
= 17657 956
imp 17656 17658
imp 1030 17659
all 17660
= 5441 8
+ 1042 2967
= 17663 372
imp 17662 17664
imp 1049 17665
all 17666
all 17667
spec 15932 12632 15933
spec 17668 57 17669
spec 17661 15895 17670
spec 17654 0 17671
mp 1030 17672 1098
+ 11694 10366
= 17674 11694
+ 901 1576
= 17676 901
+ 15943 10953
= 17678 15943
imp 17677 17679
imp 1030 17680
+ 920 1587
= 17682 8
+ 1104 2661
= 17684 956
imp 17683 17685
imp 1030 17686
all 17687
= 5482 8
+ 1113 2668
= 17690 372
imp 17689 17691
imp 1049 17692
all 17693
all 17694
spec 15971 10366 15972
spec 17695 57 17696
spec 17688 11694 17697
spec 17681 8 17698
mp 1030 17699 1098
+ 11749 10415
= 17701 11749
imp 3669 17702
imp 1030 17703
+ 1150 1746
= 17705 956
imp 12201 17706
imp 1030 17707
all 17708
+ 1159 1753
= 17710 372
imp 3678 17711
imp 1049 17712
all 17713
all 17714
spec 16009 10365 16010
spec 17715 57 17716
spec 17709 11693 17717
spec 17704 20 17718
mp 1030 17719 1098
spec 3712 113 3725
mp 1030 17721 1098
mp 3708 17722 1230
mp 12188 17720 17723
mp 17675 17700 17724
mp 17648 17673 17725
= 17633 15896
= 17584 903
= 17640 16049
imp 4918 17729
imp 17728 17730
= 17601 8
+ 17601 1
= 17733 11
imp 4918 17734
imp 17732 17735
all 17736
= 17620 8
+ 17620 20
= 17739 11
imp 281 17740
imp 17738 17741
all 17742
all 17743
spec 351 17633 687
spec 17744 1 17745
spec 17737 15896 17746
spec 17731 15649 17747
= 17584 0
+ 57 17590
+ 57 17583
= 17751 0
+ 888 13784
+ 61 17753
+ 15363 17754
+ 10544 17753
= 17756 15895
+ 890 1273
+ 889 17758
+ 910 17759
= 17760 902
+ 61 17759
+ 15368 17762
= 17763 15903
imp 17761 17764
imp 917 17765
+ 891 1287
+ 890 17767
+ 926 17768
= 17769 8
+ 61 17768
+ 1034 17771
= 17772 956
imp 17770 17773
imp 917 17774
all 17775
= 8273 8
+ 61 8121
+ 1043 17778
= 17779 372
imp 17777 17780
imp 961 17781
all 17782
all 17783
spec 16883 17753 16884
spec 17784 57 17785
spec 17776 15895 17786
spec 17766 0 17787
mp 917 17788 1025
+ 10470 13784
= 17790 11694
+ 909 17758
= 17792 901
+ 61 17758
+ 10481 17794
= 17795 15943
imp 17793 17796
imp 917 17797
+ 925 17767
= 17799 8
+ 61 17767
+ 1105 17801
= 17802 956
imp 17800 17803
imp 917 17804
all 17805
= 8315 8
+ 61 8120
+ 1114 17808
= 17809 372
imp 17807 17810
imp 961 17811
all 17812
all 17813
spec 16452 13784 16453
spec 17814 57 17815
spec 17806 11694 17816
spec 17798 8 17817
mp 917 17818 1025
+ 61 1273
+ 10515 17820
= 17821 11749
imp 3894 17822
imp 917 17823
+ 61 1287
+ 1151 17825
= 17826 956
imp 11858 17827
imp 917 17828
all 17829
+ 61 1302
+ 1160 17831
= 17832 372
imp 3902 17833
imp 961 17834
all 17835
all 17836
spec 16477 10647 16478
spec 17837 57 17838
spec 17830 11693 17839
spec 17824 20 17840
mp 917 17841 1025
spec 3924 113 3936
mp 917 17843 1025
mp 1503 17844 1542
mp 11847 17842 17845
mp 17791 17819 17846
mp 17757 17789 17847
= 17590 17754
= 17583 0
= 17751 15643
imp 17850 17851
imp 2244 17852
= 17600 0
+ 57 17600
= 17855 11
imp 17854 17856
imp 2532 17857
all 17858
spec 2544 17590 2545
spec 17859 15363 17860
spec 17853 17754 17861
mp 15459 17862 15528
+ 16395 16073
+ 16394 10767
= 17865 17753
+ 16399 1580
= 17867 17759
+ 16402 16081
= 17869 17762
imp 17868 17870
imp 917 17871
+ 16407 1590
= 17873 8
+ 16410 16090
= 17875 956
imp 17874 17876
imp 917 17877
all 17878
+ 5941 1604
= 17880 8
+ 16418 16099
= 17882 372
imp 17881 17883
imp 961 17884
all 17885
all 17886
+ 17138 990
= 17888 372
imp 17137 17889
imp 961 17890
all 17891
all 17892
all 17893
spec 1006 16394 1019
spec 17894 10767 17895
spec 17887 57 17896
spec 17879 17753 17897
spec 17872 0 17898
mp 917 17899 1025
+ 10471 10648
= 17901 13784
+ 2306 1274
= 17903 17758
+ 11209 10658
= 17905 17794
imp 17904 17906
imp 1030 17907
+ 2313 1288
= 17909 8
+ 11217 1702
= 17911 956
imp 17910 17912
imp 1030 17913
all 17914
+ 2323 1303
= 17916 8
+ 16439 1710
= 17918 372
imp 17917 17919
imp 1049 17920
all 17921
all 17922
spec 17183 10648 17184
spec 17923 57 17924
spec 17915 13784 17925
spec 17908 8 17926
mp 1030 17927 1098
+ 10365 10647
= 17929 10647
+ 10516 10698
= 17931 17820
imp 1743 17932
imp 1030 17933
= 1744 8
+ 2454 1461
= 17936 956
imp 17935 17937
imp 1030 17938
all 17939
+ 2461 1469
= 17941 372
imp 1752 17942
imp 1049 17943
all 17944
all 17945
spec 17219 10647 17220
spec 17946 57 17947
spec 17940 10647 17948
spec 17934 20 17949
mp 1030 17950 1098
spec 1788 113 1811
mp 917 17952 1025
mp 917 17953 1025
mp 17930 17951 17954
mp 17902 17928 17955
mp 17866 17900 17956
= 17544 16073
= 17583 17259
imp 17572 17959
imp 17258 17960
= 17562 0
= 17600 11
imp 17962 17963
imp 17263 17964
all 17965
spec 17275 17544 17276
spec 17966 16395 17967
spec 17961 16073 17968
mp 16487 17969 16685
= 15203 15360
= 17550 1581
= 17551 16328
imp 105 17973
imp 17972 17974
= 17561 8
= 17562 11
imp 281 17977
imp 17976 17978
all 17979
= 17617 8
+ 17617 20
= 17982 11
imp 281 17983
imp 17981 17984
all 17985
all 17986
spec 351 15203 687
spec 17987 0 17988
spec 17980 15360 17989
spec 17975 16217 17990
= 17550 0
* 57 10060
* 57 766
= 17994 0
* 57 15360
* 57 10767
= 17997 10767
* 57 1
= 17999 1
* 57 1580
= 18001 1580
* 57 15370
= 18003 15370
imp 18002 18004
imp 18000 18005
* 57 1590
= 18007 8
* 57 1657
= 18009 1314
imp 18008 18010
imp 18000 18011
all 18012
= 17999 20
* 57 1604
= 18015 8
* 57 1665
= 18017 372
imp 18016 18018
imp 18014 18019
all 18020
all 18021
= 890 8
* 57 1063
= 18024 372
imp 18023 18025
imp 18014 18026
all 18027
all 18028
all 18029
= 891 20
* 57 396
= 18032 372
imp 18023 18033
imp 18031 18034
all 18035
all 18036
all 18037
all 18038
spec 405 57 687
spec 18039 1 18040
spec 18030 10767 18041
spec 18022 1 18042
spec 18013 10767 18043
spec 18006 0 18044
spec 52 57 687
mp 18000 18045 18046
* 57 10648
= 18048 10648
* 57 1274
= 18050 1274
* 57 10658
= 18052 10658
imp 18051 18053
imp 18000 18054
* 57 1288
= 18056 8
* 57 1702
= 18058 1314
imp 18057 18059
imp 18000 18060
all 18061
* 57 1303
= 18063 8
* 57 1710
= 18065 372
imp 18064 18066
imp 18014 18067
all 18068
all 18069
spec 18030 10648 18041
spec 18070 1 18071
spec 18062 10648 18072
spec 18055 8 18073
mp 18000 18074 18046
* 57 10647
= 18076 10647
* 57 1273
= 18078 1273
* 57 10698
= 18080 10698
imp 18079 18081
imp 18000 18082
* 57 1287
= 18084 8
* 57 1461
= 18086 1314
imp 18085 18087
imp 18000 18088
all 18089
* 57 1302
= 18091 8
* 57 1469
= 18093 372
imp 18092 18094
imp 18014 18095
all 18096
all 18097
spec 18030 10647 18041
spec 18098 1 18099
spec 18090 10647 18100
spec 18083 20 18101
mp 18000 18102 18046
* 57 57
= 18104 57
* 57 1504
= 18106 1504
imp 18105 18107
imp 18105 18108
= 18104 8
= 18106 956
imp 18110 18111
imp 18105 18112
all 18113
= 18104 20
= 18106 372
imp 18110 18116
imp 18115 18117
all 18118
all 18119
* 57 990
= 18121 372
imp 18023 18122
imp 18115 18123
all 18124
all 18125
all 18126
spec 18039 57 18040
spec 18127 57 18128
spec 18120 57 18129
spec 18114 57 18130
spec 18109 113 18131
spec 59 57 687
mp 18105 18132 18133
mp 18105 18134 18133
mp 18077 18103 18135
mp 18049 18075 18136
mp 17998 18047 18137
= 17994 61
imp 10775 18139
imp 2281 18140
* 57 768
= 18142 65
imp 1823 18143
imp 2532 18144
all 18145
= 889 65
imp 281 18147
imp 2532 18148
all 18149
all 18150
spec 389 57 687
spec 18151 10060 18152
spec 18146 57 18153
spec 18141 15360 18154
mp 2281 18155 2292
mp 16046 18156 15530
subst 17995 17996 15360 18138 18157
* 766 0
* 0 766
= 18159 18160
spec 72 10060 687
spec 18161 57 18162
subst 17992 17993 15360 18158 18163
mp 17971 17991 18164
mp 16326 18165 16389
subst 17572 16218 16073 16325 18166
mp 17958 17970 18167
subst 17850 17864 17754 17957 18168
mp 17849 17863 18169
subst 17752 17755 15896 17848 18170
spec 353 17590 687
subst 17749 17750 15896 18171 18172
mp 17727 17748 18173
mp 15714 18174 15730
subst 17641 17646 15896 17726 18175
subst 17641 15896 15881 17645 18176
mp 17638 17639 18177
intro 18178
mp 17599 17636 18179
spec 17465 17544 17497
mp 17453 18181 17506
mp 17580 18182 687
mp 17595 18180 18183
mp 17589 17591 18184
intro 18185
mp 17581 17582 18186
mp 17560 17576 18187
s 17551
+ 18189 0
= 18190 10120
imp 18191 95
all 18192
imp 18193 95
imp 18194 95
s 17562
+ 18196 0
= 18197 8
imp 18198 95
all 18199
imp 18200 95
imp 18201 95
imp 18202 17571
spec 343 17544 687
spec 18203 10049 18204
+ 11504 10120
s 18206
+ 18207 0
= 18208 18206
imp 18209 95
all 18210
imp 18211 95
+ 11596 10049
spec 173 18213 687
+ 10120 18189
+ 18215 0
= 18216 18206
imp 18217 95
all 18218
imp 18219 95
= 18208 18215
imp 18221 95
all 18222
imp 18223 95
+ 10781 10142
s 18225
+ 18226 0
+ 10142 18196
= 18227 18228
imp 18229 95
all 18230
imp 18231 95
+ 18228 0
= 18233 8
imp 18234 95
all 18235
imp 18236 95
= 18227 8
imp 18238 95
all 18239
imp 18240 95
imp 18237 18241
imp 18232 18242
+ 16058 15864
s 18244
+ 18245 0
= 18246 20
imp 18247 95
all 18248
imp 18249 95
= 18246 8
imp 18251 95
all 18252
imp 18253 95
imp 109 18254
imp 18250 18255
all 18256
s 17544
+ 10049 18258
s 18213
spec 126 18260 687
spec 18257 18259 18261
spec 18243 18213 18262
+ 18260 1
= 18264 18259
spec 18222 1 687
+ 18207 1
= 18267 0
= 0 18215
= 18215 0
+ 61 12226
+ 16395 18271
+ 16394 12226
= 18273 15895
+ 355 3525
+ 16399 18275
= 18276 902
+ 61 18275
+ 16402 18278
= 18279 15903
imp 18277 18280
imp 917 18281
+ 906 3532
+ 16407 18283
= 18284 8
+ 61 18283
+ 16410 18286
= 18287 956
imp 18285 18288
imp 917 18289
all 18290
+ 907 3542
+ 5941 18292
= 18293 8
+ 61 18292
+ 16418 18295
= 18296 372
imp 18294 18297
imp 961 18298
all 18299
all 18300
spec 17894 12226 17895
spec 18301 57 18302
spec 18291 15895 18303
spec 18282 0 18304
mp 917 18305 1025
+ 10471 12146
= 18307 11694
+ 2306 3525
= 18309 901
+ 11209 12155
= 18311 15943
imp 18310 18312
imp 1030 18313
+ 2313 3532
= 18315 8
+ 11217 12162
= 18317 956
imp 18316 18318
imp 1030 18319
all 18320
+ 2323 3542
= 18322 8
+ 16439 12171
= 18324 372
imp 18323 18325
imp 1049 18326
all 18327
all 18328
spec 17183 12146 17184
spec 18329 57 18330
spec 18321 11694 18331
spec 18314 8 18332
mp 1030 18333 1098
= 13368 11693
= 13375 900
= 13377 11749
imp 18336 18337
imp 1030 18338
+ 1586 919
= 18340 8
+ 2454 3672
= 18342 956
imp 18341 18343
imp 1030 18344
all 18345
+ 1600 942
= 18347 8
+ 2461 3679
= 18349 372
imp 18348 18350
imp 1049 18351
all 18352
all 18353
spec 17219 11693 17220
spec 18354 57 18355
spec 18346 11693 18356
spec 18339 20 18357
mp 1030 18358 1098
spec 13401 113 13414
mp 917 18360 1025
mp 10284 18361 10325
mp 18335 18359 18362
mp 18308 18334 18363
mp 18274 18306 18364
= 18258 18271
= 18189 0
= 18215 17259
imp 18367 18368
imp 17258 18369
= 18196 0
= 18228 11
imp 18371 18372
imp 17263 18373
all 18374
spec 17275 18258 17276
spec 18375 16395 18376
spec 18370 18271 18377
mp 16487 18378 16685
+ 57 17544
+ 57 17551
= 18381 0
+ 15363 16073
+ 10544 10767
= 18384 12226
+ 910 1580
= 18386 18275
+ 15368 16081
= 18388 18278
imp 18387 18389
imp 917 18390
+ 926 1590
= 18392 8
+ 1034 16090
= 18394 956
imp 18393 18395
imp 917 18396
all 18397
+ 949 1604
= 18399 8
+ 1043 16099
= 18401 372
imp 18400 18402
imp 961 18403
all 18404
all 18405
spec 16883 10767 16884
spec 18406 57 18407
spec 18398 12226 18408
spec 18391 0 18409
mp 917 18410 1025
+ 10470 10648
= 18412 12146
+ 10481 10658
= 18414 12155
imp 3854 18415
imp 1286 18416
= 3855 8
+ 1105 1702
= 18419 1314
imp 18418 18420
imp 1286 18421
all 18422
+ 1114 1710
= 18424 372
imp 3863 18425
imp 1319 18426
all 18427
all 18428
spec 15599 10648 15600
spec 18429 1 18430
spec 18423 12146 18431
spec 18417 8 18432
mp 1286 18433 1365
= 12773 12195
imp 3894 18435
imp 1286 18436
= 3897 1314
imp 11858 18438
imp 1286 18439
all 18440
= 3903 372
imp 3902 18442
imp 1319 18443
all 18444
all 18445
spec 15630 10647 15631
spec 18446 1 18447
spec 18441 11693 18448
spec 18437 20 18449
mp 1286 18450 1365
mp 11847 18451 17845
mp 18413 18434 18452
mp 18385 18411 18453
= 18381 15643
imp 17572 18455
imp 2244 18456
+ 57 17562
= 18458 11
imp 17962 18459
imp 2532 18460
all 18461
spec 2544 17544 2545
spec 18462 15363 18463
spec 18457 16073 18464
mp 15459 18465 15528
mp 17958 18466 18167
subst 18382 18383 18271 18454 18467
spec 353 17544 687
subst 18367 18380 18271 18468 18469
mp 18366 18379 18470
subst 18270 18272 15896 18365 18471
refl 18259
law 18473
subst 18269 18259 15896 18472 18474
= 18260 15896
= 18207 903
= 18267 16049
imp 4918 18478
imp 18477 18479
= 18226 8
+ 18226 1
= 18482 11
imp 4918 18483
imp 18481 18484
all 18485
= 18245 8
+ 18245 20
= 18488 11
imp 281 18489
imp 18487 18490
all 18491
all 18492
spec 351 18260 687
spec 18493 1 18494
spec 18486 15896 18495
spec 18480 15649 18496
= 18207 0
+ 57 18213
+ 57 18206
= 18500 0
= 18213 17754
= 18206 0
= 18500 15643
imp 18503 18504
imp 2244 18505
= 18225 0
+ 57 18225
= 18508 11
imp 18507 18509
imp 2532 18510
all 18511
spec 2544 18213 2545
spec 18512 15363 18513
spec 18506 17754 18514
mp 15459 18515 15528
+ 16073 16395
+ 10767 16394
= 18518 17753
+ 1580 16399
= 18520 17759
+ 16081 16402
= 18522 17762
imp 18521 18523
imp 1030 18524
+ 1590 16407
= 18526 8
+ 16090 16410
= 18528 956
imp 18527 18529
imp 1030 18530
all 18531
+ 1604 5941
= 18533 8
+ 16099 16418
= 18535 372
imp 18534 18536
imp 1049 18537
all 18538
all 18539
spec 16116 16394 16117
spec 18540 57 18541
spec 18532 17753 18542
spec 18525 0 18543
mp 1030 18544 1098
= 13986 17758
+ 10658 11209
= 18547 17794
imp 18546 18548
imp 917 18549
+ 1702 11217
= 18551 956
imp 13995 18552
imp 917 18553
all 18554
= 8880 8
+ 1710 16439
= 18557 372
imp 18556 18558
imp 961 18559
all 18560
all 18561
spec 16149 10471 16150
spec 18562 57 18563
spec 18555 13784 18564
spec 18550 8 18565
mp 917 18566 1025
= 14025 17820
imp 16290 18568
imp 917 18569
= 14032 956
imp 14031 18571
imp 917 18572
all 18573
+ 1469 2461
= 18575 372
imp 16300 18576
imp 961 18577
all 18578
all 18579
spec 16177 10365 16178
spec 18580 57 18581
spec 18574 10647 18582
spec 18570 20 18583
mp 917 18584 1025
mp 14018 18585 16322
mp 13980 18567 18586
mp 18519 18545 18587
= 18206 16195
imp 11319 18589
imp 16193 18590
= 18225 11
imp 16491 18592
imp 16199 18593
all 18594
spec 16211 10049 16212
spec 18595 16073 18596
spec 18591 16395 18597
mp 16191 18598 16391
mp 16487 18599 16685
subst 18503 18517 17754 18588 18600
mp 18502 18516 18601
subst 18501 17755 15896 17848 18602
spec 353 18213 687
subst 18498 18499 15896 18603 18604
mp 18476 18497 18605
mp 15714 18606 15730
subst 18268 17646 15896 17726 18607
subst 18268 15896 18259 18475 18608
mp 18265 18266 18609
intro 18610
mp 18224 18263 18611
= 15307 11504
imp 18613 95
all 18614
imp 18615 95
+ 10142 0
= 18617 10781
imp 18618 95
all 18619
imp 18620 95
+ 10781 8
= 18233 18622
imp 18623 95
all 18624
imp 18625 95
imp 18201 18626
imp 18621 18627
+ 15864 0
= 18629 16058
imp 18630 95
all 18631
imp 18632 95
+ 17270 0
+ 16058 8
= 18634 18635
imp 18636 95
all 18637
imp 18638 95
imp 109 18639
imp 18633 18640
all 18641
+ 17427 0
= 18643 113
imp 18644 95
all 18645
imp 18646 95
+ 17427 20
+ 18648 0
= 18649 136
imp 18650 95
all 18651
imp 18652 95
imp 109 18653
imp 18647 18654
all 18655
all 18656
spec 145 10049 687
spec 18657 11596 18658
spec 18642 18258 18659
spec 18628 10049 18660
= 10049 11596
= 18617 8
imp 18663 95
all 18664
imp 18665 95
imp 11319 18666
spec 111 10049 687
spec 18667 11596 18668
= 0 11504
refl 11596
law 18671
subst 18670 11596 10049 687 18672
mp 18662 18669 18673
mp 18616 18661 18674
mp 18194 18675 687
mp 18220 18612 18676
mp 18212 18214 18677
intro 18678
mp 18195 18205 18679
mp 17555 18188 18680
intro 18681
gen 18682
gen 18683
gen 18684
gen 18685
spec 17549 563 18686
spec 17543 539 18687
spec 17537 237 18688
spec 17532 8 18689
mp 589 18690 687
mp 17529 17530 18691
intro 18692
mp 15284 17527 18693
intro 18694
intro 18695
mp 15288 15769 18696
intro 18697
mp 15291 15293 18698
intro 18699
imp 14788 14779
imp 14807 14798
all 18702
spec 219 588 687
spec 18703 564 18704
spec 18701 8 18705
mp 14775 18706 687
mp 586 18707 687
mp 589 18700 18708
intro 18709
intro 18710
mp 627 15273 18711
intro 18712
= 20 57
imp 14267 18714
= 259 534
imp 18716 95
all 18717
imp 18718 95
+ 14269 113
= 18720 57
imp 18721 95
all 18722
imp 18723 95
imp 18724 95
imp 18719 18725
imp 18726 95
imp 538 18727
imp 18728 95
imp 18715 18729
imp 18730 95
spec 14658 20 14717
mp 14626 18732 687
= 12716 1
imp 18734 14644
all 18735
spec 205 57 14955
imp 13076 95
imp 18738 13281
spec 343 57 687
spec 18739 0 18740
imp 12800 13650
spec 111 12716 687
spec 18742 1 18743
mp 18734 18744 687
mp 13645 13679 18745
mp 12722 12723 18746
intro 18747
mp 18738 18741 18748
mp 13281 18737 18749
= 10 57
imp 18751 95
all 18752
imp 18753 95
imp 18754 95
spec 342 57 803
mp 18755 18756 18748
mp 225 18750 18757
intro 18758
gen 18759
gen 18760
spec 18736 563 18761
spec 14645 20 18762
mp 14267 18763 687
intro 18764
mp 18715 687 18765
imp 574 5025
= 14951 57
imp 18768 12694
all 18769
+ 14961 10096
+ 18771 0
= 18772 2909
imp 18773 95
all 18774
imp 18775 95
= 13296 18771
imp 18777 95
all 18778
imp 18779 95
+ 14971 10060
= 13313 18781
imp 18782 95
all 18783
imp 18784 95
+ 18781 0
= 18786 8
imp 18787 95
all 18788
imp 18789 95
imp 18790 13327
imp 18785 18791
+ 14951 12716
spec 13342 18793 13345
spec 18792 221 18794
* 609 8
+ 13344 18796
= 18797 18793
spec 18778 18796 687
+ 13295 10167
= 18800 0
+ 18796 609
+ 61 18802
= 0 18771
= 18771 0
+ 14990 12756
+ 12755 12755
= 18807 18802
+ 14997 12761
+ 61 10176
= 18809 18810
imp 10688 18811
imp 1030 18812
= 10689 8
+ 13824 10691
= 18815 956
imp 18814 18816
imp 1030 18817
all 18818
+ 17820 10698
= 18820 372
imp 10697 18821
imp 1049 18822
all 18823
all 18824
+ 17825 1063
= 18826 372
imp 15012 18827
imp 1049 18828
all 18829
all 18830
all 18831
spec 1079 12755 1092
spec 18832 12755 18833
spec 18825 57 18834
spec 18819 18802 18835
spec 18813 0 18836
mp 1030 18837 1098
spec 10730 8 10760
mp 1503 18839 1542
mp 1503 18840 1542
mp 18808 18838 18841
= 14951 14990
= 14961 13775
+ 13775 0
= 18771 18845
imp 12800 18846
imp 18844 18847
= 14971 8
= 18781 11
imp 10769 18850
imp 18849 18851
all 18852
+ 766 113
= 18854 8
+ 18854 20
= 18856 11
imp 281 18857
imp 18855 18858
all 18859
all 18860
spec 351 14951 687
spec 18861 12716 18862
spec 18853 14990 18863
spec 18848 12756 18864
mp 18843 18865 15052
mp 12798 18866 12894
subst 18805 18806 18803 18842 18867
refl 18793
law 18869
subst 18804 18793 18803 18868 18870
+ 18796 1
+ 54 18872
+ 13461 18873
+ 13094 18872
= 18875 18802
+ 10167 1
+ 13099 18877
= 18878 10176
+ 54 18877
+ 13463 18880
= 18881 18810
imp 18879 18882
imp 1030 18883
+ 10184 1
+ 13107 18885
= 18886 8
+ 54 18885
+ 13468 18888
= 18889 956
imp 18887 18890
imp 1030 18891
all 18892
+ 10198 1
+ 13116 18894
= 18895 8
+ 54 18894
+ 13474 18897
= 18898 372
imp 18896 18899
imp 1049 18900
all 18901
all 18902
spec 13488 18872 13489
spec 18903 57 18904
spec 18893 18802 18905
spec 18884 0 18906
mp 1030 18907 1098
+ 10285 1
+ 13143 18909
= 18910 10286
imp 3708 18911
imp 10284 18912
= 18910 10292
imp 3713 18914
imp 10284 18915
all 18916
= 18910 372
imp 3713 18918
imp 10297 18919
all 18920
all 18921
+ 13143 10303
= 18923 372
imp 1212 18924
imp 10297 18925
all 18926
all 18927
all 18928
spec 10318 609 10319
spec 18929 1 18930
spec 18922 609 18931
spec 18917 609 18932
spec 18913 8 18933
mp 10284 18934 10325
mp 3708 18935 1230
mp 18876 18908 18936
= 18796 18873
= 10167 0
= 18800 13499
imp 18939 18940
imp 13498 18941
= 10184 0
+ 13312 10184
= 18944 11
imp 18943 18945
imp 13503 18946
all 18947
spec 13515 18796 13516
spec 18948 13461 18949
spec 18942 18873 18950
mp 13496 18951 13598
* 609 12820
* 609 12819
= 18954 18872
* 609 1
= 18956 1
* 609 10791
= 18958 18877
* 609 12824
= 18960 18880
imp 18959 18961
imp 18957 18962
* 609 10797
= 18964 8
* 609 10838
= 18966 1314
imp 18965 18967
imp 18957 18968
all 18969
= 18956 20
* 609 1921
= 18972 8
* 609 10844
= 18974 372
imp 18973 18975
imp 18971 18976
all 18977
all 18978
= 10184 8
* 609 1063
= 18981 372
imp 18980 18982
imp 18971 18983
all 18984
all 18985
all 18986
= 10198 20
* 609 396
= 18989 372
imp 18980 18990
imp 18988 18991
all 18992
all 18993
all 18994
all 18995
spec 405 609 687
spec 18996 1 18997
spec 18987 12819 18998
spec 18979 1 18999
spec 18970 18872 19000
spec 18963 0 19001
spec 52 609 687
mp 18957 19002 19003
* 609 57
= 19005 609
* 609 2115
= 19007 18909
imp 18957 19008
imp 19006 19009
= 18956 8
= 19007 10292
imp 19011 19012
imp 19006 19013
all 19014
= 19005 20
= 19007 372
imp 19011 19017
imp 19016 19018
all 19019
all 19020
* 609 990
= 19022 372
imp 18980 19023
imp 19016 19024
all 19025
all 19026
all 19027
spec 18996 57 18997
spec 19028 1 19029
spec 19021 609 19030
spec 19015 1 19031
spec 19010 8 19032
spec 59 609 687
mp 19006 19033 19034
mp 18957 19035 19003
mp 18955 19004 19036
= 609 609
= 10167 10285
imp 281 19039
imp 19038 19040
= 10184 65
imp 632 19042
imp 13179 19043
all 19044
= 10167 65
imp 281 19046
imp 13179 19047
all 19048
all 19049
spec 389 609 687
spec 19050 8 19051
spec 19045 609 19052
spec 19041 12820 19053
refl 609
law 19055
mp 19038 19054 19056
mp 12858 19057 12891
subst 18939 18953 18873 19037 19058
mp 18938 18952 19059
subst 18801 18874 18803 18937 19060
subst 18801 18803 18793 18871 19061
mp 18798 18799 19062
intro 19063
mp 18780 18795 19064
= 14962 57
imp 19066 95
all 19067
imp 19068 95
= 14976 57
imp 19070 95
all 19071
imp 19072 95
= 18786 2909
imp 19074 95
all 19075
imp 19076 95
imp 13650 19077
imp 19073 19078
+ 18854 0
= 19080 57
imp 19081 95
all 19082
imp 19083 95
+ 18856 0
= 19085 2909
imp 19086 95
all 19087
imp 19088 95
imp 109 19089
imp 19084 19090
all 19091
+ 768 128
+ 19093 0
= 19094 113
imp 19095 95
all 19096
imp 19097 95
+ 19093 20
+ 19099 0
= 19100 136
imp 19101 95
all 19102
imp 19103 95
imp 109 19104
imp 19098 19105
all 19106
all 19107
spec 145 14951 687
spec 19108 57 19109
spec 19092 12716 19110
spec 19079 0 19111
spec 15137 57 15138
mp 18768 19113 687
mp 19069 19112 19114
mp 15168 19115 687
mp 18776 19065 19116
mp 13300 13301 19117
intro 19118
mp 15169 15170 19119
intro 19120
gen 19121
gen 19122
spec 18770 563 19123
spec 18767 20 19124
mp 579 19125 687
mp 18719 687 19126
+ 15179 20
= 19128 57
spec 18722 57 687
= 15184 57
imp 574 19131
= 15188 57
imp 18768 19133
all 19134
= 15198 57
imp 19136 95
all 19137
imp 19138 95
spec 15216 57 15217
= 610 15193
imp 19141 95
all 19142
imp 19143 95
imp 19144 95
spec 18739 15188 18740
+ 57 15193
s 19147
+ 19148 0
= 19149 19147
imp 19150 95
all 19151
imp 19152 95
+ 57 15188
spec 173 19154 687
+ 14961 609
+ 19156 0
= 19157 19147
imp 19158 95
all 19159
imp 19160 95
= 19149 19156
imp 19162 95
all 19163
imp 19164 95
+ 57 15204
s 19166
+ 19167 0
+ 14971 609
= 19168 19169
imp 19170 95
all 19171
imp 19172 95
+ 19169 0
= 19174 8
imp 19175 95
all 19176
imp 19177 95
= 19168 8
imp 19179 95
all 19180
imp 19181 95
imp 19178 19182
imp 19173 19183
+ 17550 113
+ 57 19185
s 19186
+ 19187 0
= 19188 20
imp 19189 95
all 19190
imp 19191 95
= 19188 8
imp 19193 95
all 19194
imp 19195 95
imp 109 19196
imp 19192 19197
all 19198
+ 14951 609
s 19154
spec 126 19201 687
spec 19199 19200 19202
spec 19184 19154 19203
+ 19201 1
= 19205 19200
spec 19163 1 687
+ 19148 1
= 19208 0
+ 888 892
+ 61 19210
= 0 19156
= 19156 0
+ 14990 13095
+ 12755 13094
= 19215 19210
+ 10641 13099
= 19217 11681
+ 14997 13102
+ 61 11681
= 19219 19220
imp 19218 19221
imp 1030 19222
+ 10647 13107
= 19224 8
+ 13824 13110
= 19226 956
imp 19225 19227
imp 1030 19228
all 19229
+ 1273 13116
= 19231 8
+ 17820 13119
= 19233 372
imp 19232 19234
imp 1049 19235
all 19236
all 19237
spec 18832 13094 18833
spec 19238 57 19239
spec 19230 19210 19240
spec 19223 0 19241
mp 1030 19242 1098
+ 1504 13143
= 19244 1197
imp 3471 19245
imp 1030 19246
= 19244 956
imp 3476 19248
imp 1030 19249
all 19250
= 19244 372
imp 3476 19252
imp 1049 19253
all 19254
all 19255
spec 1527 609 1528
spec 19256 57 19257
spec 19251 892 19258
spec 19247 8 19259
mp 1030 19260 1098
mp 3471 19261 3504
mp 19216 19243 19262
= 19156 18845
imp 13193 19264
imp 18844 19265
= 19169 11
imp 13193 19267
imp 18849 19268
all 19269
spec 18861 609 18862
spec 19270 14990 19271
spec 19266 13095 19272
mp 18843 19273 15052
mp 13172 19274 13257
subst 19213 19214 19211 19263 19275
refl 19200
law 19277
subst 19212 19200 19211 19276 19278
+ 19211 12917
+ 19210 12916
= 19281 19210
+ 19220 12921
= 19283 19220
imp 12001 19284
imp 1030 19285
= 12002 8
= 12004 956
imp 19287 19288
imp 1030 19289
all 19290
= 12010 372
imp 12008 19292
imp 1049 19293
all 19294
all 19295
+ 929 113
= 19297 8
+ 1153 1063
= 19299 372
imp 19298 19300
imp 1049 19301
all 19302
all 19303
all 19304
spec 1079 19210 1092
spec 19305 12916 19306
spec 19296 57 19307
spec 19291 19210 19308
spec 19286 0 19309
mp 1030 19310 1098
spec 3289 8 3312
mp 1030 19312 1098
mp 3285 19313 3315
mp 19282 19311 19314
= 19201 19211
= 19148 11682
+ 11682 0
= 19208 19318
imp 4918 19319
imp 19317 19320
= 19167 8
+ 19167 1
= 19323 11
imp 4918 19324
imp 19322 19325
all 19326
= 19187 8
+ 19187 20
= 19329 11
imp 281 19330
imp 19328 19331
all 19332
all 19333
spec 351 19201 687
spec 19334 1 19335
spec 19327 19211 19336
spec 19321 12917 19337
= 19148 0
+ 57 19154
+ 57 19147
= 19341 0
+ 12754 13353
+ 12753 12746
= 19344 19210
+ 12760 13364
= 19346 19220
imp 12097 19347
imp 917 19348
= 12098 8
= 12100 956
imp 19350 19351
imp 917 19352
all 19353
= 12105 372
imp 12104 19355
imp 961 19356
all 19357
all 19358
spec 13547 12746 13548
spec 19359 57 19360
spec 19354 19210 19361
spec 19349 0 19362
mp 917 19363 1025
spec 3475 8 3496
mp 917 19365 1025
mp 3471 19366 3504
mp 19345 19364 19367
= 19154 13353
= 19147 0
= 19341 12801
imp 19370 19371
imp 10557 19372
= 19166 0
+ 57 19166
= 19375 11
imp 19374 19376
imp 2532 19377
all 19378
spec 2544 19154 2545
spec 19379 12754 19380
spec 19373 13353 19381
mp 12799 19382 12817
+ 12754 14990
+ 12760 14997
= 19385 13364
imp 11845 19386
imp 917 19387
+ 10509 13824
= 19389 956
imp 12767 19390
imp 917 19391
all 19392
= 17821 372
imp 11852 19394
imp 961 19395
all 19396
all 19397
spec 13547 12755 13548
spec 19398 57 19399
spec 19393 12746 19400
spec 19388 0 19401
mp 917 19402 1025
mp 12759 19403 12796
= 15188 14990
= 19147 12801
imp 15214 19406
imp 10557 19407
= 15204 0
= 19166 11
imp 19409 19410
imp 2532 19411
all 19412
spec 2544 15188 2545
spec 19413 12754 19414
spec 19408 14990 19415
mp 12799 19416 12817
= 15187 12756
= 15192 10642
= 15193 15031
imp 105 19420
imp 19419 19421
= 15203 8
= 15204 11
imp 281 19424
imp 19423 19425
all 19426
= 17550 8
+ 17550 20
= 19429 11
imp 281 19430
imp 19428 19431
all 19432
all 19433
spec 351 15187 687
spec 19434 0 19435
spec 19427 12756 19436
spec 19422 13356 19437
= 15192 0
* 57 12716
* 57 10096
= 19441 0
* 57 12756
* 57 12755
= 19444 12755
* 57 10641
= 19446 10641
* 57 12761
= 19448 12761
imp 19447 19449
imp 18000 19450
= 18076 8
* 57 10691
= 19453 1314
imp 19452 19454
imp 18000 19455
all 19456
= 18078 8
= 18080 372
imp 19458 19459
imp 18014 19460
all 19461
all 19462
spec 18030 12755 18041
spec 19463 1 19464
spec 19457 12755 19465
spec 19451 0 19466
mp 18000 19467 18046
spec 18109 8 18131
mp 18105 19469 18133
mp 18105 19470 18133
mp 19445 19468 19471
= 19441 61
imp 12800 19473
imp 2281 19474
= 17993 65
imp 10769 19476
imp 2532 19477
all 19478
spec 18151 12716 18152
spec 19479 57 19480
spec 19475 12756 19481
mp 2281 19482 2292
mp 12798 19483 12894
subst 19442 19443 12756 19472 19484
* 10096 0
* 0 10096
= 19486 19487
spec 72 12716 687
spec 19488 57 19489
subst 19439 19440 12756 19485 19490
mp 19418 19438 19491
mp 13420 19492 13454
subst 15214 14993 14990 15029 19493
mp 19405 19417 19494
subst 19370 19384 13353 19404 19495
mp 19369 19383 19496
subst 19342 19343 19211 19368 19497
spec 353 19154 687
subst 19339 19340 19211 19498 19499
mp 19316 19338 19500
mp 12945 19501 12961
subst 19209 19280 19211 19315 19502
subst 19209 19211 19200 19279 19503
mp 19206 19207 19504
intro 19505
mp 19165 19204 19506
= 19174 2909
imp 19508 95
all 19509
imp 19510 95
imp 13076 19511
imp 19073 19512
spec 19092 609 19110
spec 19513 15188 19514
mp 19069 19515 19114
mp 19144 19516 687
mp 19161 19507 19517
mp 19153 19155 19518
intro 19519
mp 19145 19146 19520
mp 19139 19140 19521
= 15228 57
imp 19523 95
all 19524
imp 19525 95
imp 19526 95
spec 15241 57 15242
= 610 15227
imp 19529 95
all 19530
imp 19531 95
= 610 15234
imp 19533 95
all 19534
imp 19535 95
imp 15239 13076
imp 19536 19537
s 15188
spec 13085 19539 13086
spec 19538 57 19540
+ 609 16
= 19542 19539
spec 19530 16 687
+ 609 10049
= 19545 0
= 0 15227
= 15227 0
spec 353 15188 687
subst 19548 19154 13353 19496 19549
refl 19539
law 19551
subst 19547 19539 13353 19550 19552
+ 13095 15056
+ 13102 15058
= 19555 13364
imp 13101 19556
imp 917 19557
+ 13110 15063
= 19559 956
imp 13109 19560
imp 917 19561
all 19562
+ 13119 15069
= 19564 372
imp 13118 19565
imp 961 19566
all 19567
all 19568
+ 13129 990
= 19570 372
imp 13128 19571
imp 961 19572
all 19573
all 19574
all 19575
spec 1006 13094 1019
spec 19576 12819 19577
spec 19569 57 19578
spec 19563 12746 19579
spec 19558 0 19580
mp 917 19581 1025
mp 13098 19582 13170
= 19545 13175
imp 11313 19584
imp 13174 19585
+ 609 10120
= 19587 11
imp 11319 19588
imp 13179 19589
all 19590
spec 13188 16 13189
spec 19591 13095 19592
spec 19586 15056 19593
mp 13172 19594 13257
mp 15082 19595 15130
subst 19546 19554 13353 19583 19596
subst 19546 13353 19539 19553 19597
mp 19543 19544 19598
intro 19599
mp 19532 19541 19600
mp 19526 19601 687
mp 13063 13064 19602
intro 19603
mp 19527 19528 19604
mp 15222 19522 19605
intro 19606
gen 19607
gen 19608
spec 19135 563 19609
spec 19132 20 19610
mp 579 19611 687
mp 19129 19130 19612
intro 19613
mp 18724 19127 19614
intro 19615
intro 19616
mp 18728 18766 19617
intro 19618
mp 18731 18733 19619
intro 19620
imp 14827 14823
imp 14833 14829
all 19623
spec 219 57 687
spec 19624 564 19625
spec 19622 20 19626
mp 14822 19627 687
mp 577 19628 687
mp 579 19621 19629
intro 19630
intro 19631
mp 618 18713 19632
intro 19633
mp 608 687 687
intro 19635
intro 19636
mp 14744 687 19637
intro 19638
dne 19639
mp 608 19634 19640
intro 19641
mp 603 687 687
intro 19643
intro 19644
mp 14744 687 19645
intro 19646
dne 19647
mp 603 19642 19648
intro 19649
mp 596 687 687
intro 19651
intro 19652
mp 14774 687 19653
intro 19654
dne 19655
mp 596 19650 19656
intro 19657
mp 590 687 687
intro 19659
intro 19660
mp 14774 687 19661
intro 19662
dne 19663
mp 590 19658 19664
intro 19665
mp 581 687 687
intro 19667
intro 19668
mp 14821 687 19669
intro 19670
dne 19671
mp 581 19666 19672
intro 19673
mp 580 687 687
intro 19675
intro 19676
mp 14821 687 19677
intro 19678
dne 19679
mp 580 19674 19680
intro 19681
mp 573 687 687
intro 19683
intro 19684
mp 14873 687 19685
intro 19686
dne 19687
mp 573 19682 19688
intro 19689
mp 566 687 687
intro 19691
intro 19692
mp 14873 687 19693
intro 19694
dne 19695
mp 566 19690 19696
intro 19697
mp 14291 687 687
intro 19699
intro 19700
mp 14293 687 19701
intro 19702
dne 19703
mp 538 19704 687
mp 556 687 687
intro 19706
intro 19707
mp 14289 19705 19708
intro 19709
dne 19710
intro 19711
mp 557 19698 19712
intro 19713
mp 14470 687 687
intro 19715
intro 19716
mp 14472 687 19717
intro 19718
dne 19719
mp 538 19720 687
mp 551 687 687
intro 19722
intro 19723
mp 14468 19721 19724
intro 19725
dne 19726
intro 19727
mp 552 19714 19728
intro 19729
mp 14623 687 687
intro 19731
intro 19732
mp 14625 687 19733
intro 19734
dne 19735
mp 538 19736 687
mp 545 687 687
intro 19738
intro 19739
mp 14621 19737 19740
intro 19741
dne 19742
intro 19743
mp 546 19730 19744
intro 19745
intro 19746
intro 19747
intro 19748
intro 19749
intro 19750
intro 19751
intro 19752
gen 19753
gen 19754
gen 19755
gen 19756
gen 19757
gen 19758
gen 19759
gen 19760
gen 19761
intro 19762
imp 444 4938
+ 76 1
= 19765 1
imp 19766 95
all 19767
imp 19768 95
imp 19769 95
imp 471 19770
imp 19771 95
imp 471 19772
imp 19773 95
imp 19764 19774
imp 19775 95
imp 677 444
= 221 128
imp 19778 95
all 19779
imp 19780 95
= 161 128
imp 19782 95
all 19783
imp 19784 95
+ 395 20
= 19786 1
imp 19787 95
all 19788
imp 19789 95
imp 19790 95
imp 19785 19791
imp 19792 95
imp 19781 19793
imp 19794 95
imp 19777 19795
imp 19796 95
imp 677 183
+ 395 8
= 19799 1
imp 19800 95
all 19801
imp 19802 95
imp 19803 95
imp 449 19804
imp 19805 95
imp 19781 19806
imp 19807 95
imp 19798 19808
imp 19809 95
imp 19810 105
imp 19797 19811
all 19812
spec 14395 8 14396
spec 19813 0 19814
spec 14393 1 19815
mp 529 19816 687
mp 19764 687 14401
mp 471 687 687
* 8 1
+ 19820 1
= 19821 1
spec 19767 1 687
* 20 1
+ 19824 1
= 19825 0
= 19825 2
mul0 8
law 19828
refl 19821
law 19830
subst 19827 19820 1 19829 19831
subst 19826 1285 1 1864 19832
mp 19822 19823 19833
intro 19834
mp 19769 19819 19835
intro 19836
intro 19837
mp 19773 19818 19838
intro 19839
mp 19776 19817 19840
intro 19841
gen 19842
gen 19843
mp 532 19763 19844
intro 19845
imp 118 95
= 16 20
spec 508 8 687
mp 212 687 687
intro 19850
intro 19851
mp 215 687 19852
intro 19853
dne 19854
imp 788 95
imp 19856 784
spec 198 20 687
spec 19857 8 19858
mp 19847 19859 687
mp 211 19855 19860
spec 18 0 687
spec 17 8 19862
subst 11313 11 20 19861 19863
mp 19848 19849 19864
intro 19865
mp 510 687 19866
intro 19867
= 0 8
mp 213 687 687
intro 19870
intro 19871
mp 215 687 19872
intro 19873
dne 19874
mp 118 19875 687
refl 0
law 19877
subst 19869 0 1 19876 19878
spec 103 20 687
subst 784 1 0 19879 19880
mp 510 687 19881
intro 19882
mp 19847 19868 19883
intro 19884
dne 19885
intro 19886
gen 19887
gen 19888
gen 19889
mp 518 19846 19890
intro 19891
+ 149 0
= 19893 128
imp 19894 95
imp 449 19895
imp 19896 95
imp 19897 95
all 19898
imp 19899 95
imp 299 19900
imp 19901 95
imp 14380 19902
imp 19903 95
imp 19904 95
all 19905
= 430 237
imp 19907 95
imp 322 19908
imp 19909 95
imp 19910 95
all 19911
imp 19912 95
imp 471 19913
imp 19914 95
imp 467 19915
imp 19916 95
imp 19917 95
all 19918
imp 19919 95
spec 479 20 687
spec 19920 8 19921
= 28 128
imp 19923 95
all 19924
imp 19925 95
+ 8 76
= 19927 113
spec 19924 76 687
+ 20 149
= 19930 0
= 148 237
imp 19932 95
imp 273 19933
imp 19934 95
imp 19935 95
all 19936
imp 19937 95
imp 19781 19938
imp 19939 95
imp 19777 19940
imp 19941 95
= 0 128
imp 677 19943
= 19799 237
imp 19945 95
all 19946
imp 19947 95
imp 19948 95
imp 449 19949
imp 19950 95
imp 19781 19951
imp 19952 95
imp 19944 19953
imp 19954 95
imp 19955 19894
imp 19942 19956
imp 14296 444
= 10 362
imp 19959 95
all 19960
imp 19961 95
* 237 20
+ 19963 0
= 19964 362
imp 19965 95
imp 19962 19966
imp 19967 95
imp 19968 95
all 19969
imp 19970 95
imp 9841 19971
imp 19972 95
imp 19958 19973
imp 19974 95
imp 14296 9950
+ 369 8
= 19977 362
imp 19978 95
all 19979
imp 19980 95
imp 19981 95
imp 273 19982
imp 19983 95
imp 9841 19984
imp 19985 95
imp 19976 19986
imp 19987 95
imp 19988 276
imp 19975 19989
all 19990
= 450 539
imp 19992 95
imp 449 19993
imp 19994 95
imp 19995 95
all 19996
imp 19997 95
imp 299 19998
imp 19999 95
imp 445 20000
imp 20001 95
= 0 362
imp 293 20003
= 323 539
imp 20005 95
all 20006
imp 20007 95
imp 20008 95
imp 322 20009
imp 20010 95
imp 299 20011
imp 20012 95
imp 20004 20013
imp 20014 95
= 430 362
imp 20015 20016
imp 20002 20017
all 20018
all 20019
spec 492 113 687
spec 20020 20 20021
spec 19991 0 20022
spec 19957 8 20023
mp 19904 20024 687
mp 316 20025 687
* 0 20
+ 20027 8
+ 149 20
= 0 20029
= 20029 45
* 0 113
= 304 20032
spec 72 20 687
spec 20033 0 20034
refl 372
law 20036
subst 20031 76 20027 20035 20037
subst 20030 372 20028 20038 20037
+ 8 20027
= 28 45
spec 18 8 687
spec 20041 20027 20042
= 19930 28
refl 19927
law 20045
subst 20044 76 20027 20035 20046
subst 19931 20040 20028 20043 20047
subst 19931 20028 372 20039 20048
subst 19931 372 113 20026 20049
mp 19928 19929 20050
intro 20051
mp 19926 687 20052
intro 20053
gen 20054
mp 19906 19922 20055
intro 20056
dne 20057
intro 20058
gen 20059
gen 20060
gen 20061
mp 514 19892 20062
intro 20063
imp 293 95
imp 677 293
+ 264 0
= 20067 237
imp 20068 95
imp 273 20069
imp 20070 95
imp 20071 95
all 20072
imp 20073 95
imp 19781 20074
imp 20075 95
imp 20066 20076
imp 20077 95
imp 19955 454
imp 20078 20079
imp 19781 20080
imp 19988 279
imp 19975 20082
imp 9841 20083
all 20084
imp 20016 95
imp 322 20086
imp 20087 95
imp 20015 20088
imp 20002 20089
imp 299 20090
all 20091
all 20092
spec 486 113 687
spec 20093 20 20094
spec 20085 8 20095
spec 20081 0 20096
= 1 20
imp 20098 95
= 5 113
imp 20100 95
all 20101
imp 20102 95
imp 4918 95
imp 20104 225
imp 103 20105
spec 202 1 687
spec 20106 20 20107
mp 20103 20108 19880
subst 183 1 20 687 4944
mp 293 687 20110
intro 20111
mp 20099 20109 20112
mp 299 20097 20113
mp 461 20114 687
mp 334 20115 687
mp 431 687 687
intro 20117
intro 20118
mp 433 20116 20119
intro 20120
dne 20121
mp 431 687 20122
intro 20123
+ 383 8
= 20125 0
mp 318 687 687
intro 20127
intro 20128
mp 333 687 20129
intro 20130
dne 20131
mp 293 20132 687
spec 6 0 687
= 20125 16
= 383 0
= 383 20027
refl 75
law 20138
subst 20137 20 1 687 20139
subst 20136 905 1 1902 20140
refl 430
law 20142
subst 20135 75 1 20141 20143
subst 20126 5 0 20134 20144
subst 20126 0 113 20133 20145
mp 431 687 20146
intro 20147
mp 20065 20124 20148
intro 20149
dne 20150
intro 20151
intro 20152
gen 20153
gen 20154
gen 20155
gen 20156
mp 493 20064 20157
intro 20158
mp 458 687 687
intro 20160
intro 20161
mp 460 687 20162
intro 20163
dne 20164
mp 299 20165 687
= 20125 128
imp 20167 95
imp 19785 20168
imp 20169 95
= 19786 237
imp 20171 95
all 20172
imp 20173 95
imp 20174 95
imp 19785 20175
imp 20176 95
imp 263 20172
imp 20178 95
+ 391 0
= 20180 362
imp 20181 95
imp 19962 20182
imp 20183 95
= 8 20
imp 20185 95
imp 632 20186
= 161 237
imp 20188 95
all 20189
imp 20190 95
+ 264 8
= 20192 237
imp 20193 95
imp 20191 20194
imp 20195 95
= 259 362
imp 20197 95
all 20198
imp 20199 95
+ 391 20
= 20201 362
imp 20202 95
imp 20200 20203
imp 20204 95
* 237 8
+ 20206 0
= 20207 362
imp 20208 95
imp 19962 20209
imp 20210 95
imp 625 282
imp 20212 95
imp 20211 20213
imp 20205 20214
= 236 539
imp 20216 95
all 20217
imp 20218 95
* 362 237
+ 20220 113
= 20221 539
imp 20222 95
imp 20219 20223
imp 20224 95
= 10 539
imp 20226 95
all 20227
imp 20228 95
* 362 8
+ 20230 0
= 20231 539
imp 20232 95
imp 20229 20233
imp 20234 95
imp 632 95
imp 1833 20236
imp 20237 95
imp 20235 20238
imp 20225 20239
all 20240
= 259 563
imp 20242 95
all 20243
imp 20244 95
* 539 362
+ 20246 20
= 20247 563
imp 20248 95
imp 20245 20249
imp 20250 95
= 10 563
imp 20252 95
all 20253
imp 20254 95
* 539 8
+ 20256 0
= 20257 563
imp 20258 95
imp 20255 20259
imp 20260 95
imp 2156 282
imp 20262 95
imp 20261 20263
imp 20251 20264
all 20265
all 20266
= 259 533
imp 20268 95
all 20269
imp 20270 95
* 563 113
+ 20272 20
= 20273 533
imp 20274 95
imp 20271 20275
imp 20276 95
= 10 533
imp 20278 95
all 20279
imp 20280 95
* 563 8
+ 20282 0
= 20283 533
imp 20284 95
imp 20281 20285
imp 20286 95
imp 20287 284
imp 20277 20288
all 20289
all 20290
all 20291
= 265 699
imp 20293 95
imp 263 20294
imp 20295 95
= 275 699
imp 20297 95
imp 273 20298
imp 20299 95
imp 20300 284
imp 20296 20301
all 20302
all 20303
all 20304
all 20305
spec 291 237 687
spec 20306 128 20307
spec 20292 113 20308
spec 20267 8 20309
spec 20241 0 20310
spec 20215 20 20311
mp 20196 20312 687
mp 20179 20313 687
mp 20185 687 687
intro 20315
intro 20316
mp 20187 20314 20317
intro 20318
dne 20319
subst 20184 8 20 20320 687
intro 20321
mp 263 687 687
mp 20171 20323 687
intro 20324
mp 20179 20322 20325
mp 269 687 20326
intro 20327
gen 20328
mp 20173 687 20329
intro 20330
dne 20331
intro 20332
mp 20174 687 687
intro 20334
intro 20335
mp 20176 687 20336
intro 20337
dne 20338
mp 20174 20333 20339
intro 20340
mp 19785 687 687
intro 20342
intro 20343
mp 20176 687 20344
intro 20345
dne 20346
mp 19785 20341 20347
intro 20348
= 8 128
imp 677 20350
imp 19781 20177
imp 20352 95
imp 20351 20353
mp 20352 687 687
intro 20355
intro 20356
mp 20354 687 20357
intro 20358
dne 20359
mp 19781 20360 687
mp 20177 20349 20361
intro 20362
mp 451 687 687
intro 20364
intro 20365
mp 453 687 20366
intro 20367
dne 20368
mp 451 20363 20369
intro 20370
mp 449 687 687
intro 20372
intro 20373
mp 453 687 20374
intro 20375
dne 20376
mp 449 20371 20377
intro 20378
mp 454 20379 687
mp 20170 687 20380
intro 20381
gen 20382
mp 456 20166 20383
intro 20384
dne 20385
intro 20386
intro 20387
intro 20388
gen 20389
gen 20390
gen 20391
gen 20392
mp 487 20159 20393
intro 20394
= 430 128
imp 20396 95
imp 322 20397
imp 20398 95
imp 20399 95
all 20400
imp 20401 95
imp 20402 95
all 20403
imp 20404 95
imp 225 20405
spec 442 8 687
spec 20406 0 20407
spec 20106 0 20107
spec 103 0 687
mp 103 20409 20410
subst 183 1 0 687 4944
mp 183 687 20412
intro 20413
mp 20104 20411 20414
mp 225 20408 20415
imp 19906 95
imp 279 95
all 20418
imp 20419 95
imp 19781 20420
imp 20421 95
imp 19798 20422
imp 20423 95
imp 20424 95
all 20425
imp 20426 95
spec 20425 8 687
imp 454 20078
imp 279 19975
all 20430
imp 20088 20002
all 20432
all 20433
spec 465 113 687
spec 20434 20 20435
spec 20431 8 20436
spec 20429 0 20437
mp 434 20438 687
mp 461 20428 20439
intro 20440
mp 20427 687 20441
intro 20442
gen 20443
mp 436 687 20444
intro 20445
dne 20446
mp 20417 687 20447
intro 20448
gen 20449
mp 439 20416 20450
intro 20451
dne 20452
mp 478 687 20453
intro 20454
imp 183 4938
+ 19820 0
= 20457 20
imp 20458 95
imp 231 20459
imp 20460 95
imp 20461 95
all 20462
imp 20463 95
imp 225 20464
imp 20465 95
imp 20456 20466
imp 20467 95
spec 476 1 687
mp 20456 687 14401
imp 225 20104
spec 181 1 687
spec 20471 0 20472
mp 225 20473 687
subst 19869 0 1 687 19878
mp 4918 20474 20475
intro 20476
dne 20477
intro 20478
mp 20465 20470 20479
intro 20480
mp 20468 20469 20481
intro 20482
mp 478 687 20483
intro 20484
mp 184 20455 20485
intro 20486
dne 20487
gen 20488
gen 20489
mp 480 20395 20490
intro 20491
spec 20471 20 20472
= 221 160
imp 20494 95
all 20495
imp 20496 95
imp 178 225
imp 20497 20498
spec 12736 185 12738
spec 20499 20 20500
imp 103 410
spec 167 1 687
spec 20502 0 20503
mp 103 20504 20410
mp 410 20501 20505
mp 322 687 687
intro 20507
intro 20508
mp 433 687 20509
intro 20510
dne 20511
mp 322 20506 20512
mp 299 20493 20513
refl 20
law 20515
subst 317 20 1 687 20516
mp 20098 20514 20517
intro 20518
dne 20519
intro 20520
mp 445 687 20521
spec 455 0 687
mp 434 20523 687
intro 20524
intro 20525
mp 458 20522 20526
intro 20527
intro 20528
gen 20529
gen 20530
gen 20531
gen 20532
mp 466 20492 20533
intro 20534
spec 226 0 687
mp 225 20536 687
imp 19900 95
all 20538
imp 20539 95
imp 19913 95
all 20541
imp 20542 95
refl 8
law 20544
subst 494 8 185 687 20545
= 10 160
imp 20547 95
all 20548
imp 20549 95
* 160 0
+ 20551 8
= 20552 128
imp 20553 95
all 20554
imp 20555 95
imp 20556 95
imp 20550 20557
imp 20558 95
imp 20559 95
all 20560
spec 428 0 687
spec 427 20 20562
= 10 235
imp 20564 95
all 20565
imp 20566 95
* 258 8
+ 20568 0
= 20569 237
imp 20570 95
imp 20567 20571
imp 20572 95
imp 20573 95
all 20574
imp 20575 95
imp 20576 95
all 20577
imp 20578 95
= 10 238
imp 20580 95
all 20581
imp 20582 95
+ 243 0
= 20584 362
imp 20585 95
imp 20583 20586
imp 20587 95
imp 20588 95
all 20589
imp 20590 95
imp 20591 95
all 20592
imp 20593 95
spec 20592 0 687
= 161 258
imp 20596 95
all 20597
imp 20598 95
imp 20599 20554
imp 20600 95
spec 20574 8 687
mp 20599 687 687
mp 20553 20603 687
intro 20604
mp 20601 20602 20605
intro 20606
mp 20576 20595 20607
intro 20608
mp 20594 687 20609
intro 20610
gen 20611
mp 20555 687 20612
intro 20613
dne 20614
intro 20615
mp 20556 687 687
intro 20617
intro 20618
mp 20558 687 20619
intro 20620
dne 20621
mp 20556 20616 20622
intro 20623
mp 20550 687 687
intro 20625
intro 20626
mp 20558 687 20627
intro 20628
dne 20629
mp 20550 20624 20630
intro 20631
mp 20559 20632 687
mp 20579 687 20633
intro 20634
gen 20635
mp 20561 20563 20636
intro 20637
dne 20638
subst 20543 185 8 20546 20639
mp 20540 687 20640
intro 20641
gen 20642
mp 188 20537 20643
intro 20644
dne 20645
intro 20646
gen 20647
gen 20648
mp 443 20535 20649
intro 20650
= 417 160
imp 20652 95
all 20653
imp 20654 95
imp 20655 95
imp 415 20656
imp 20657 95
imp 20658 95
all 20659
imp 20660 95
imp 427 20661
all 20662
= 20552 1
imp 20664 95
all 20665
imp 20666 95
imp 20667 95
imp 20550 20668
imp 20669 95
imp 20670 95
all 20671
imp 20672 95
ind 427
+ 64 1
= 20675 1
imp 20676 95
all 20677
imp 20678 95
imp 20679 95
imp 410 20680
imp 20681 95
spec 20671 1 687
spec 410 0 687
mp 410 687 20684
* 185 1
+ 20686 1
= 20687 1
spec 20677 1 687
* 9 1
+ 20690 1
= 20691 0
mul0 185
law 20693
add0 20686
law 20695
subst 20692 20686 1 20694 20696
mp 20688 20689 20697
intro 20698
mp 20679 20685 20699
intro 20700
mp 20682 20683 20701
intro 20702
mp 20673 20674 20703
+ 246 8
= 20705 258
imp 20706 95
all 20707
imp 20708 95
imp 20709 95
imp 20567 20710
imp 20711 95
imp 20712 95
all 20713
imp 20714 95
mp 421 687 687
intro 20716
intro 20717
mp 423 687 20718
intro 20719
dne 20720
* 238 0
+ 20722 8
= 20723 235
imp 20724 95
all 20725
imp 20726 95
imp 20727 95
imp 20583 20728
imp 20729 95
imp 20730 95
all 20731
imp 20732 95
= 9 258
imp 20734 95
s 160
+ 20736 0
= 20737 235
imp 20738 95
all 20739
imp 20740 95
+ 246 160
= 20742 258
imp 20743 95
all 20744
imp 20745 95
imp 20746 95
imp 20741 20747
imp 20748 95
spec 20731 9 687
= 161 235
imp 20751 95
all 20752
imp 20753 95
imp 1252 95
s 258
+ 20756 0
= 20757 8
imp 20758 95
all 20759
imp 20760 95
imp 20755 20761
imp 5175 20762
spec 202 9 687
spec 20763 258 20764
mp 20754 20765 687
mp 20735 20766 687
mp 20741 687 20767
+ 416 9
= 20769 160
spec 20744 0 687
+ 243 160
= 20772 0
s 417
+ 243 20
s 20775
= 20776 185
refl 20774
law 20778
subst 20777 417 20 687 20779
addS 416 8
law 20781
subst 20773 20774 160 20780 20782
mp 20770 20771 20783
intro 20784
mp 20746 20768 20785
intro 20786
mp 20749 20750 20787
intro 20788
mp 20733 687 20789
intro 20790
= 221 235
imp 20792 95
all 20793
imp 20794 95
+ 246 1
= 20796 258
imp 20797 95
all 20798
imp 20799 95
imp 20800 95
imp 20795 20801
imp 20802 95
spec 20731 1 687
spec 410 113 687
mp 20795 687 20805
* 258 185
+ 20807 1
= 20808 160
spec 20798 185 687
* 235 9
+ 20811 1
= 20812 0
+ 416 258
+ 243 235
= 20815 0
+ 70 0
+ 70 160
= 20817 20818
= 0 235
= 0 160
refl 9
law 20822
subst 20821 9 258 687 20823
refl 258
law 20825
subst 20820 258 9 20824 20826
+ 64 9
refl 20828
law 20829
subst 20819 9 258 20827 20830
subst 20816 20769 160 20783 20831
mulS 258 0
law 20833
add0 20807
law 20835
subst 20813 20807 20814 20834 20836
subst 20813 20814 160 20832 20837
mp 20809 20810 20838
intro 20839
mp 20800 20806 20840
intro 20841
mp 20803 20804 20842
intro 20843
mp 20733 687 20844
intro 20845
mp 20735 20791 20846
intro 20847
dne 20848
mp 20733 687 20849
intro 20850
gen 20851
mp 420 20721 20852
intro 20853
dne 20854
intro 20855
mp 415 687 687
intro 20857
intro 20858
mp 423 687 20859
intro 20860
dne 20861
mp 415 20856 20862
mp 20715 687 20863
intro 20864
gen 20865
mp 426 687 20866
intro 20867
dne 20868
intro 20869
gen 20870
mp 20663 20704 20871
gen 20872
mp 429 20651 20873
intro 20874
gen 20505
mp 411 20875 20876
intro 20877
+ 20206 128
* 362 20879
= 20880 0
* 391 0
+ 20882 393
* 20220 8
* 362 128
+ 20884 20885
= 20886 0
+ 76 393
+ 149 20885
= 20889 19893
refl 20888
law 20891
subst 20890 393 8 687 20892
+ 70 20885
= 20886 20894
refl 20883
law 20896
subst 20895 391 20 687 20897
subst 20887 20888 372 20893 20898
* 128 237
* 0 20900
* 113 237
+ 20901 20902
= 0 20886
+ 20901 393
* 237 362
* 8 20906
+ 20907 20885
+ 20907 0
= 20908 20909
* 0 362
= 367 20911
spec 72 237 687
spec 20912 113 20913
refl 20905
law 20915
subst 20910 393 20902 20914 20916
+ 0 20885
= 20886 20918
= 20884 0
* 20900 0
* 20906 8
= 20922 0
* 0 237
* 128 20924
* 8 362
* 237 20926
= 20927 0
* 0 128
* 20929 237
* 8 237
* 20931 0
* 8 369
= 20932 20933
spec 92 0 687
spec 91 128 20935
spec 20934 237 20936
* 395 237
* 20206 362
= 20939 20911
= 369 20924
spec 72 128 687
spec 20941 0 20942
refl 20938
law 20944
subst 20940 395 20929 20943 20945
= 0 20939
* 20206 0
* 237 65
= 20948 20949
* 20230 0
* 362 65
= 20951 20952
all 20953
spec 92 128 687
spec 20954 0 20955
spec 20950 237 20956
subst 20947 20938 20925 20957 20945
subst 20928 20938 20930 20946 20958
subst 20928 20930 20901 20937 20959
* 128 369
* 237 20230
= 20962 369
spec 20912 0 20913
refl 20961
law 20965
subst 20963 369 20924 20964 20966
* 20906 0
* 237 367
= 20968 20969
spec 20954 237 20955
spec 20970 0 20971
subst 20923 20961 20925 20967 20972
subst 20923 20925 20901 20960 20973
= 20884 70
spec 20912 128 20913
refl 20882
law 20977
subst 20975 391 20900 20976 20978
subst 20920 20921 20901 20974 20979
subst 20919 20882 20901 20980 20897
subst 20887 20905 20903 20917 20981
subst 20904 20883 20903 20982 20897
+ 20929 113
* 237 20984
+ 20931 128
* 362 20986
= 20987 0
* 237 20929
+ 20989 393
* 362 20931
+ 20991 20885
= 20992 0
= 20992 20918
= 20991 0
* 0 391
* 8 20220
= 20997 65
refl 20996
law 20999
subst 20998 391 20900 20976 21000
* 20924 128
* 20926 0
* 8 367
= 21003 21004
spec 91 237 20935
spec 21005 128 21006
* 369 128
* 20230 237
= 21009 20924
refl 21008
law 21011
subst 21010 369 20924 20964 21012
= 0 21009
* 20256 0
* 539 65
= 21015 21016
all 21017
spec 92 237 687
spec 21018 0 21019
spec 20953 128 21020
subst 21014 21008 20989 21021 21012
subst 20995 21008 21002 21013 21022
subst 20995 21002 20996 21007 21023
subst 20995 20996 20901 21001 21024
refl 20990
law 21026
subst 20994 20989 20901 21025 21027
subst 20993 20905 20903 20917 21028
+ 20931 0
* 362 21030
+ 20991 367
= 21031 21032
* 539 11
* 539 0
+ 20256 21035
= 21034 21036
all 21037
spec 80 237 687
spec 21038 20929 21039
spec 21033 113 21040
subst 20988 20990 20903 21029 21041
= 20880 367
+ 0 128
= 20879 21044
refl 396
law 21046
subst 21045 395 20929 20943 21047
refl 397
law 21049
subst 21043 396 20984 21048 21050
subst 20881 20985 20903 21042 21051
subst 20881 20903 20883 20983 21052
subst 20881 20883 372 20899 21053
intro 21054
intro 21055
gen 21056
gen 21057
gen 21058
gen 21059
gen 21060
gen 21061
mp 406 20878 21062
intro 21063
= 264 0
* 8 20
* 20 113
= 21067 76
refl 21066
law 21069
subst 21068 20 0 687 21070
= 264 20032
refl 383
law 21073
subst 21072 113 8 687 21074
subst 21065 21066 65 21071 21075
intro 21076
intro 21077
gen 21078
gen 21079
gen 21080
gen 21081
mp 390 21064 21082
intro 21083
+ 20256 237
+ 20230 128
+ 21085 21086
= 21087 0
* 363 0
+ 21089 365
* 694 8
+ 21091 856
= 21092 0
+ 76 365
+ 149 856
= 21095 19893
refl 21094
law 21097
subst 21096 365 8 687 21098
+ 70 856
= 21092 21100
refl 21090
law 21102
subst 21101 363 20 687 21103
subst 21093 21094 372 21099 21104
+ 20911 10142
+ 20924 21106
= 0 21092
+ 20924 20911
+ 21109 10142
* 8 539
+ 20926 21111
+ 21112 0
+ 21111 0
+ 20926 21114
= 21113 21115
* 20 539
+ 21117 8
+ 21118 0
+ 21117 11
= 21119 21120
all 21121
spec 26 20924 687
spec 21122 20911 21123
spec 21116 10142 21124
+ 21109 365
+ 21112 856
= 21127 21113
+ 0 237
= 644 21129
spec 18 128 687
spec 21130 113 21131
refl 21126
law 21133
subst 21128 365 10142 21132 21134
+ 0 856
= 21092 21136
= 21091 0
* 17427 0
+ 362 539
* 21140 8
= 21141 0
+ 369 367
+ 20230 20256
= 21144 0
+ 20924 367
+ 20926 20256
+ 20926 0
= 21147 21148
* 0 539
= 21035 21150
spec 72 362 687
spec 21151 0 21152
refl 21146
law 21154
subst 21149 367 20911 21153 21155
+ 0 20256
= 21144 21157
refl 21143
law 21159
subst 21158 369 20924 20964 21160
subst 21145 21146 21109 21156 21161
* 21140 0
+ 367 21035
= 21163 21164
+ 539 8
* 21166 0
+ 21035 65
= 21167 21168
all 21169
spec 86 237 687
spec 21170 362 21171
spec 21165 0 21172
subst 21142 21143 21109 21162 21173
= 21091 70
+ 0 539
= 558 21176
spec 18 362 687
spec 21177 237 21178
refl 21089
law 21180
subst 21175 363 17427 21179 21181
subst 21138 21139 21109 21174 21182
subst 21137 21089 21109 21183 21103
subst 21093 21126 21110 21135 21184
subst 21093 21110 21107 21125 21185
subst 21108 21090 21107 21186 21103
+ 20911 128
+ 20924 113
+ 21188 21189
+ 21111 237
+ 20926 128
+ 21191 21192
= 21193 0
+ 20924 10142
+ 20911 21195
+ 21111 21148
= 21197 21115
* 20 563
+ 21199 11
+ 21199 0
+ 8 21201
= 21200 21202
all 21203
spec 37 20911 687
spec 21204 20924 21205
spec 21198 10142 21206
+ 128 21189
+ 20911 21208
+ 237 21192
+ 21111 21210
= 21211 21114
= 21210 0
+ 20924 365
+ 20926 856
= 21215 21148
refl 21214
law 21217
subst 21216 365 10142 21132 21218
+ 237 21148
+ 20926 644
= 21220 21221
+ 362 11
+ 8 639
= 21223 21224
all 21225
spec 37 128 687
spec 21226 20924 21227
spec 21222 113 21228
subst 21213 21214 21195 21219 21229
refl 21209
law 21231
subst 21212 21208 21195 21230 21232
+ 21191 0
+ 21111 644
= 21234 21235
+ 21199 8
+ 21237 0
= 21238 21200
all 21239
spec 26 20911 687
spec 21240 128 21241
spec 21236 21189 21242
subst 21194 21209 21196 21233 21243
subst 21194 21196 21107 21207 21244
+ 21188 370
+ 21191 21086
= 21247 21234
= 21086 21044
refl 370
law 21250
subst 21249 369 20924 20964 21251
refl 21246
law 21253
subst 21248 370 21189 21252 21254
+ 0 21086
= 21087 21256
= 21085 21129
refl 368
law 21259
subst 21258 367 20911 21153 21260
refl 371
law 21262
subst 21257 368 21188 21261 21263
subst 21088 21246 21190 21255 21264
subst 21088 21190 21107 21245 21265
subst 21088 21107 21090 21187 21266
subst 21088 21090 372 21105 21267
intro 21268
intro 21269
gen 21270
gen 21271
gen 21272
gen 21273
gen 21274
gen 21275
gen 21276
mp 382 21084 21277
intro 21278
+ 906 8
= 0 21280
= 21280 0
= 21280 16
refl 356
law 21284
subst 21283 355 1 2216 21285
subst 21282 5 0 20134 21286
subst 21281 356 0 21287 21285
subst 281 0 356 21288 687
intro 21289
gen 21290
gen 21291
gen 21292
mp 361 21279 21293
intro 21294
spec 17 57 19862
= 0 12716
= 12716 0
s 2
s 2795
= 21300 185
refl 21299
law 21302
subst 21301 2 0 3067 21303
addS 0 1
law 21305
subst 21298 21299 185 21304 21306
refl 3500
law 21308
subst 21297 3500 185 21307 21309
subst 1246 3500 221 21296 21310
gen 21311
mp 354 21295 21312
intro 21313
= 10120 28
refl 10049
law 21316
subst 21315 20 0 687 21317
+ 0 113
= 365 21319
refl 345
law 21321
subst 21320 113 8 687 21322
subst 4064 10049 11 21318 21323
intro 21324
intro 21325
gen 21326
gen 21327
gen 21328
gen 21329
mp 352 21314 21330
intro 21331
imp 196 95
spec 233 0 687
spec 232 8 21334
mp 21333 21335 687
mp 178 687 21336
intro 21337
dne 21338
intro 21339
gen 21340
gen 21341
mp 344 21332 21342
intro 21343
= 259 128
imp 21345 95
all 21346
imp 21347 95
imp 21348 307
imp 21349 95
= 113 20
imp 21351 95
imp 105 21352
= 236 237
imp 21354 95
all 21355
imp 21356 95
+ 274 113
= 21358 237
imp 21359 95
imp 21357 21360
imp 21361 95
= 547 362
imp 21363 95
all 21364
imp 21365 95
+ 19963 128
= 21367 362
imp 21368 95
imp 21366 21369
imp 21370 95
imp 797 95
imp 40 21372
imp 21373 95
imp 20211 21374
imp 21371 21375
= 9974 539
imp 21377 95
all 21378
imp 21379 95
* 362 113
+ 21381 237
= 21382 539
imp 21383 95
imp 21380 21384
imp 21385 95
imp 2773 95
imp 280 21387
imp 21388 95
imp 20235 21389
imp 21386 21390
all 21391
* 539 128
+ 21393 20
= 21394 563
imp 21395 95
imp 20245 21396
imp 21397 95
imp 20261 20213
imp 21398 21399
all 21400
all 21401
spec 20292 8 20308
spec 21402 113 21403
spec 21392 0 21404
spec 21376 20 21405
mp 21362 21406 687
mp 20179 21407 687
mp 21351 687 687
intro 21409
intro 21410
mp 21353 21408 21411
intro 21412
dne 21413
intro 21414
mp 20179 21415 20325
mp 21351 687 21416
intro 21417
gen 21418
mp 20173 687 21419
intro 21420
dne 21421
intro 21422
mp 20174 21423 20339
intro 21424
mp 19785 21425 20347
intro 21426
= 1 113
imp 21428 95
= 5 128
imp 21430 95
all 21431
imp 21432 95
spec 20106 113 20107
spec 103 113 687
mp 21433 21434 21435
subst 183 1 113 687 4944
mp 677 687 21437
intro 21438
mp 21429 21436 21439
mp 19781 20360 21440
mp 20177 21427 21441
intro 21442
mp 21348 687 687
mp 306 21444 687
intro 21445
mp 21350 21443 21446
mp 40 687 21447
intro 21448
gen 21449
mp 308 687 21450
intro 21451
dne 21452
intro 21453
mp 309 687 687
intro 21455
intro 21456
mp 311 687 21457
intro 21458
dne 21459
mp 309 21454 21460
intro 21461
mp 303 687 687
intro 21463
intro 21464
mp 311 687 21465
intro 21466
dne 21467
mp 303 21462 21468
intro 21469
mp 313 687 687
intro 21471
intro 21472
mp 315 687 21473
intro 21474
dne 21475
mp 299 21476 20113
mp 312 21470 21477
mp 105 687 21478
intro 21479
subst 19869 0 113 20133 19878
mp 295 687 687
intro 21482
intro 21483
mp 315 687 21484
intro 21485
dne 21486
mp 293 21487 687
subst 281 113 0 21481 21488
mp 105 687 21489
intro 21490
mp 20065 21480 21491
intro 21492
dne 21493
intro 21494
intro 21495
gen 21496
gen 21497
gen 21498
gen 21499
mp 340 21344 21500
intro 21501
= 237 185
imp 21503 95
all 21504
spec 226 128 687
= 221 258
imp 21507 95
all 21508
imp 21509 95
imp 4403 225
imp 20795 21511
spec 12736 160 12738
spec 21512 128 21513
spec 20502 20 20503
mp 20103 21515 19880
mp 21510 21514 21516
intro 20323
intro 21518
mp 268 687 21519
intro 21520
dne 21521
mp 263 21517 21522
mp 9841 21506 21523
= 128 20
imp 280 95
imp 21525 21526
imp 21527 95
= 236 9
imp 21529 95
all 21530
imp 21531 95
* 185 128
+ 21533 113
= 21534 362
imp 21535 95
imp 21532 21536
imp 21537 95
* 185 20
+ 21539 8
= 21540 362
imp 21541 95
imp 165 21542
imp 21543 95
= 114 237
imp 21545 95
all 21546
imp 21547 95
= 644 113
imp 21549 95
all 21550
imp 21551 95
= 639 8
imp 21553 95
all 21554
imp 21555 95
= 11 362
imp 21557 95
all 21558
imp 21559 95
imp 21560 2773
imp 21556 21561
spec 206 128 687
spec 21562 20 21563
= 259 160
imp 21565 95
all 21566
imp 21567 95
* 9 113
+ 21569 20
= 21570 539
+ 64 128
= 21572 539
imp 21573 784
imp 21571 21574
imp 21568 21575
= 236 258
imp 21577 95
all 21578
imp 21579 95
* 160 8
+ 21581 113
= 21582 563
+ 20551 237
= 21584 563
imp 21585 196
imp 21583 21586
imp 21580 21587
all 21588
= 547 235
imp 21590 95
all 21591
imp 21592 95
+ 20568 128
= 21594 533
+ 416 20
= 21596 533
imp 21597 196
imp 21595 21598
imp 21593 21599
all 21600
all 21601
= 244 699
= 247 699
imp 21604 196
imp 21603 21605
imp 242 21606
all 21607
all 21608
all 21609
= 244 720
= 247 720
imp 21612 196
imp 21611 21613
imp 242 21614
all 21615
all 21616
all 21617
all 21618
spec 256 362 687
spec 21619 0 21620
spec 21610 8 21621
spec 21602 113 21622
spec 21589 20 21623
spec 21576 128 21624
mp 165 21625 687
mp 21541 21626 687
mp 21535 21627 687
mp 21552 21564 21628
= 547 160
imp 21630 95
all 21631
imp 21632 95
* 9 237
+ 21634 128
= 21635 539
+ 64 20
= 21637 539
imp 21638 21560
imp 21636 21639
imp 21633 21640
= 9974 258
imp 21642 95
all 21643
imp 21644 95
+ 21581 237
= 21646 563
+ 20551 113
= 21648 563
imp 21649 196
imp 21647 21650
imp 21645 21651
all 21652
= 541 235
imp 21654 95
all 21655
imp 21656 95
+ 20568 362
= 21658 533
imp 21659 21598
imp 21657 21660
all 21661
all 21662
spec 21610 113 21621
spec 21663 8 21664
spec 21653 128 21665
spec 21641 20 21666
mp 21532 21667 687
mp 21535 21668 687
mp 21541 21669 687
mp 21548 21629 21670
mp 21525 687 21671
+ 21533 8
= 21534 21673
= 21044 45
imp 21675 21525
= 21129 16
imp 21677 1833
all 21678
spec 49 113 687
spec 21679 8 21680
spec 21676 21533 21681
= 21635 0
= 21570 21637
subst 9950 128 20 21671 9952
refl 21540
law 21686
subst 21684 20 128 21685 21687
= 0 21570
subst 21689 21540 362 687 21687
subst 9665 21540 21673 21688 21690
subst 21683 362 21673 21691 687
mp 21674 21682 21692
mp 280 21672 21693
intro 21694
intro 21695
mp 21541 687 687
intro 21697
intro 21698
mp 21543 687 21699
intro 21700
dne 21701
mp 21541 21696 21702
intro 21703
mp 165 687 687
intro 21705
intro 21706
mp 21543 687 21707
intro 21708
dne 21709
mp 165 21704 21710
intro 21711
+ 20032 20
= 21713 539
imp 21714 95
imp 5175 21715
imp 21716 95
subst 21717 237 185 687 687
mp 21544 21712 21718
intro 21719
mp 21535 687 687
intro 21721
intro 21722
mp 21537 687 21723
intro 21724
dne 21725
mp 21535 21720 21726
intro 21727
mp 21532 687 687
intro 21729
intro 21730
mp 21537 687 21731
intro 21732
dne 21733
mp 21532 21728 21734
intro 21735
+ 20924 128
= 21737 539
imp 21738 95
imp 4408 21739
imp 21740 95
subst 21741 237 185 687 687
mp 21538 21736 21742
mp 21528 687 21743
intro 21744
gen 21745
mp 21505 21524 21746
intro 21747
dne 21748
intro 21749
intro 21750
gen 21751
gen 21752
gen 21753
gen 21754
gen 21755
gen 21756
mp 292 21502 21757
intro 21758
* 238 20
+ 21760 128
s 21761
+ 21762 0
= 21763 21761
imp 21764 95
all 21765
imp 21766 95
spec 173 244 687
* 238 8
+ 21769 113
+ 21770 0
= 21771 21761
imp 21772 95
all 21773
imp 21774 95
= 21763 21770
imp 21776 95
all 21777
imp 21778 95
* 9973 113
+ 21780 237
s 21781
+ 21782 0
* 9973 20
+ 21784 128
= 21783 21785
imp 21786 95
all 21787
imp 21788 95
+ 21785 0
= 21790 8
imp 21791 95
all 21792
imp 21793 95
= 21783 8
imp 21795 95
all 21796
imp 21797 95
imp 21794 21798
imp 21789 21799
* 540 128
+ 21801 362
s 21802
+ 21803 0
= 21804 20
imp 21805 95
all 21806
imp 21807 95
= 21804 8
imp 21809 95
all 21810
imp 21811 95
imp 109 21812
imp 21808 21813
all 21814
s 244
spec 126 21816 687
spec 21815 247 21817
spec 21800 244 21818
+ 21760 238
+ 21820 0
= 21821 21770
imp 21822 95
all 21823
imp 21824 95
= 21763 21820
imp 21826 95
all 21827
imp 21828 95
+ 21780 9973
= 21783 21830
imp 21831 95
all 21832
imp 21833 95
+ 21830 0
= 21835 8
imp 21836 95
all 21837
imp 21838 95
imp 21839 21798
imp 21834 21840
spec 21815 20815 21817
spec 21841 247 21842
+ 21760 235
+ 21844 0
= 21845 21820
imp 21846 95
all 21847
imp 21848 95
= 21763 21844
imp 21850 95
all 21851
imp 21852 95
+ 21780 238
= 21783 21854
imp 21855 95
all 21856
imp 21857 95
+ 21854 0
= 21859 8
imp 21860 95
all 21861
imp 21862 95
imp 21863 21798
imp 21858 21864
+ 243 258
spec 21815 21866 21817
spec 21865 20815 21867
= 21816 21866
= 21762 0
imp 21870 21798
spec 111 21816 687
spec 21871 21866 21872
= 0 21844
addS 243 113
law 21875
refl 21866
law 21877
subst 21874 21866 21816 21876 21878
mp 21869 21873 21879
mp 21853 21868 21880
+ 21760 0
= 21882 21760
imp 21883 95
all 21884
imp 21885 95
+ 21780 0
= 21887 21780
imp 21888 95
all 21889
imp 21890 95
+ 21780 8
= 21859 21892
imp 21893 95
all 21894
imp 21895 95
imp 4408 21896
imp 21891 21897
+ 21801 0
= 21899 21801
imp 21900 95
all 21901
imp 21902 95
+ 21801 20
+ 21904 0
+ 21801 8
= 21905 21906
imp 21907 95
all 21908
imp 21909 95
imp 109 21910
imp 21903 21911
all 21912
* 10015 237
+ 21914 0
= 21915 113
imp 21916 95
all 21917
imp 21918 95
+ 21914 20
+ 21920 0
= 21921 136
imp 21922 95
all 21923
imp 21924 95
imp 109 21925
imp 21919 21926
all 21927
all 21928
spec 145 243 687
spec 21929 243 21930
spec 21913 258 21931
spec 21898 235 21932
spec 98 243 687
mp 21886 21933 21934
mp 242 21935 687
mp 21849 21881 21936
mp 21829 21843 21937
+ 21769 0
= 21939 21770
imp 21940 95
all 21941
imp 21942 95
= 21821 21769
imp 21944 95
all 21945
imp 21946 95
= 21835 21784
imp 21948 95
all 21949
imp 21950 95
+ 21784 0
= 21952 8
imp 21953 95
all 21954
imp 21955 95
imp 21956 21839
imp 21951 21957
+ 21801 540
+ 21959 0
= 21960 20
imp 21961 95
all 21962
imp 21963 95
= 21960 8
imp 21965 95
all 21966
imp 21967 95
imp 109 21968
imp 21964 21969
all 21970
spec 126 20815 687
spec 21971 246 21972
spec 21958 247 21973
* 238 160
+ 21975 0
= 21976 21769
imp 21977 95
all 21978
imp 21979 95
= 21821 21975
imp 21981 95
all 21982
imp 21983 95
* 9973 258
= 21835 21985
imp 21986 95
all 21987
imp 21988 95
+ 21985 0
= 21990 8
imp 21991 95
all 21992
imp 21993 95
imp 21994 21839
imp 21989 21995
spec 21971 20811 21972
spec 21996 246 21997
= 20815 20811
= 21820 0
imp 22000 21839
spec 111 20815 687
spec 22001 20811 22002
= 0 21975
mulS 235 8
law 22005
refl 20811
law 22007
subst 22004 20811 20815 22006 22008
mp 21999 22003 22009
mp 21984 21998 22010
= 547 238
imp 22012 95
all 22013
imp 22014 95
= 9974 9973
imp 22016 95
all 22017
imp 22018 95
* 9973 8
= 21990 22020
imp 22021 95
all 22022
imp 22023 95
imp 5175 22024
imp 22019 22025
= 541 540
imp 22027 95
all 22028
imp 22029 95
* 540 20
+ 22031 0
* 540 8
= 22032 22033
imp 22034 95
all 22035
imp 22036 95
imp 109 22037
imp 22030 22038
all 22039
= 10016 113
imp 22041 95
all 22042
imp 22043 95
* 10015 20
+ 22045 0
= 22046 149
imp 22047 95
all 22048
imp 22049 95
imp 109 22050
imp 22044 22051
all 22052
all 22053
spec 158 235 687
spec 22054 235 22055
spec 22040 9 22056
spec 22026 0 22057
spec 98 235 687
mp 22015 22058 22059
mp 178 22060 687
mp 21980 22011 22061
mp 21947 21974 22062
= 247 247
spec 21941 20 687
refl 247
law 22066
mp 22064 22065 22067
intro 22068
mp 21943 22063 22069
mp 21825 21938 22070
mp 21779 21819 22071
= 247 244
= 21770 0
imp 22074 21794
spec 111 247 687
spec 22075 244 22076
= 0 21761
refl 244
law 22079
subst 22078 244 237 687 22080
subst 22074 237 244 22081 687
mp 22073 22077 22082
mp 21775 22072 22083
mp 21767 21768 22084
intro 22085
mp 178 22086 21336
intro 22087
dne 22088
intro 22089
intro 22090
intro 22091
gen 22092
gen 22093
gen 22094
gen 22095
gen 22096
gen 22097
mp 257 21759 22098
intro 22099
imp 19869 95
spec 202 0 687
spec 201 8 22102
imp 122 95
imp 22104 510
spec 198 8 687
spec 22105 0 22106
mp 192 22107 687
mp 196 22103 22108
imp 281 122
spec 111 8 687
spec 22110 0 22111
subst 19869 0 8 687 19878
mp 105 22112 22113
mp 109 687 22114
intro 22115
mp 22101 22109 22116
intro 22117
gen 22118
gen 22119
mp 234 22100 22120
intro 22121
spec 190 0 687
mp 184 22123 20477
intro 22124
gen 22125
mp 227 22122 22126
intro 22127
mp 211 19855 687
intro 22129
intro 22130
gen 22131
gen 22132
gen 22133
mp 220 22128 22134
intro 22135
= 161 20
imp 22137 95
all 22138
imp 22139 95
spec 173 8 687
= 259 20
imp 22142 95
all 22143
imp 22144 95
imp 109 5175
imp 22145 22146
= 236 20
imp 22148 95
all 22149
imp 22150 95
imp 109 4403
imp 22151 22152
all 22153
spec 126 9 687
spec 22154 0 22155
spec 22147 8 22156
imp 282 5175
imp 122 22158
spec 202 8 687
spec 22159 0 22160
mp 109 22161 687
mp 179 22162 687
mp 178 22157 22163
mp 196 22164 687
mp 22140 22141 22165
intro 22166
dne 22167
intro 22168
intro 22169
gen 22170
gen 22171
mp 207 22136 22172
intro 22173
mp 184 22123 687
= 236 113
imp 22176 95
all 22177
imp 22178 95
spec 22177 0 687
+ 235 8
= 22181 0
= 0 134
refl 136
law 22184
subst 22183 136 20 687 22185
subst 317 20 136 22186 20516
= 22181 129
+ 57 21319
+ 113 185
+ 128 9
= 0 22191
= 22191 0
+ 113 221
+ 128 2909
= 22195 0
+ 57 114
+ 57 9906
= 22198 221
= 129 21044
spec 18 113 687
spec 22200 0 22201
refl 22197
law 22203
subst 22199 114 21319 22202 22204
+ 128 221
+ 57 129
= 22206 22207
+ 237 11
+ 8 644
= 22209 22210
all 22211
spec 37 113 687
spec 22212 57 22213
spec 22208 0 22214
subst 22196 22197 22189 22205 22215
= 22191 129
refl 22190
law 22218
subst 22217 185 221 21311 22219
subst 22193 22194 22189 22216 22220
subst 22192 22190 22189 22221 22219
+ 1519 0
+ 4660 8
= 22224 0
+ 4660 0
= 22226 22207
+ 2909 0
+ 57 11
= 22228 22229
all 22230
spec 26 57 687
spec 22231 113 22232
spec 22227 0 22233
subst 22225 22197 22189 22205 22234
= 22181 16
spec 22200 57 22201
s 2853
s 2192
= 22239 185
refl 22238
law 22241
subst 22240 2853 113 2855 22242
addS 113 1
law 22244
subst 10775 22238 258 22243 22245
subst 15361 10060 258 22246 15532
subst 4645 10060 1519 22237 22247
refl 259
law 22249
subst 22236 258 1519 22248 22250
subst 22182 22223 22189 22235 22251
subst 22182 22189 22190 22222 22252
subst 22188 185 8 20546 22253
subst 22182 136 20 22187 22254
mp 22142 22180 22255
intro 22256
mp 22179 687 22257
intro 22258
gen 22259
mp 188 22175 22260
intro 22261
dne 22262
mp 22145 687 22263
intro 22264
= 113 114
= 0 2853
refl 1856
law 22268
subst 22267 1856 20 1858 22269
subst 22266 1 0 20475 22270
subst 632 28 8 687 22271
mp 40 687 22272
intro 22273
dne 22274
mp 22145 687 22275
intro 22276
mp 184 22265 22277
intro 22278
dne 22279
mp 22145 687 22280
intro 22281
gen 22282
mp 108 687 22283
intro 22284
dne 22285
intro 22286
intro 22287
gen 22288
gen 22289
mp 203 22174 22290
intro 22291
= 11 160
imp 22293 95
all 22294
imp 22295 95
imp 341 22296
all 22297
imp 198 22298
all 22299
imp 103 95
imp 22301 664
all 22302
ind 198
mp 103 687 20410
intro 22305
dne 22306
intro 22307
gen 22308
mp 22303 22304 22309
= 28 258
imp 22311 95
all 22312
imp 22313 95
= 11 235
imp 22315 95
all 22316
imp 22317 95
spec 167 0 687
spec 166 20 22319
spec 19857 0 687
imp 788 21532
spec 167 20 687
spec 22322 0 22323
mp 122 22324 687
subst 4403 185 8 20546 22325
mp 22145 687 22326
intro 22327
mp 22104 22321 22328
mp 510 22320 22329
subst 22318 185 8 20546 22330
mp 22314 687 22331
intro 22332
gen 22333
mp 188 22175 22334
intro 22335
dne 22336
mp 22296 687 22337
intro 22338
= 11 258
imp 22340 95
all 22341
imp 22342 95
spec 103 9 687
subst 22343 1 0 20475 22344
mp 22296 687 22345
intro 22346
mp 184 22339 22347
intro 22348
dne 22349
intro 22350
gen 22351
intro 22352
gen 22353
mp 22300 22310 22354
mp 199 22292 22355
intro 22356
= 185 1
imp 22358 95
= 9 185
imp 22360 95
all 22361
imp 22362 95
imp 22359 22363
imp 190 22364
all 22365
imp 4938 95
= 1 185
imp 22368 95
all 22369
imp 22370 95
imp 22367 22371
ind 190
mp 4938 687 4944
intro 22374
dne 22375
intro 22376
mp 22372 22373 22377
= 185 185
spec 22361 0 687
refl 185
law 22381
mp 22379 22380 22382
intro 22383
intro 22384
intro 22385
gen 22386
mp 22366 22378 22387
mp 191 22357 22388
intro 22389
mp 178 22157 687
spec 111 0 687
spec 110 8 22392
subst 494 8 0 687 20545
mp 19869 22393 22394
mp 196 22391 22395
mp 22140 22141 22396
intro 22397
intro 22398
gen 22399
gen 22400
mp 182 22390 22401
intro 22402
nz 0
law 22404
+ 8 185
= 22406 2795
= 12432 2
= 9 1
imp 22408 22409
+ 0 160
= 22411 16
= 160 8
imp 22412 22413
all 22414
spec 49 185 687
spec 22415 1 22416
spec 22410 8 22417
+ 20 9
= 22419 0
= 0 1856
refl 2795
law 22422
subst 22421 2795 8 2797 22423
subst 10357 8 2795 22424 687
= 0 10109
+ 2539 8
= 22427 0
= 814 221
spec 20041 0 20042
refl 22229
law 22431
subst 22429 11 16 22430 22432
+ 2539 0
+ 57 28
= 22434 22435
spec 22231 8 22232
spec 22436 0 22437
subst 22428 22229 14985 22433 22438
= 10109 16
spec 20041 57 20042
s 1856
= 22442 185
refl 21300
law 22444
subst 22443 2795 8 2797 22445
addS 8 1
law 22447
subst 12800 21300 9 22446 22448
subst 13669 12716 9 22449 13671
subst 1252 12716 2909 22441 22450
refl 10
law 22452
subst 22440 9 2909 22451 22453
subst 10357 22228 14985 22439 22454
subst 22426 10 14985 22455 22453
+ 8 221
+ 20 2909
= 22458 0
+ 20 221
= 22460 22435
+ 113 11
+ 8 114
= 22462 22463
all 22464
spec 37 8 687
spec 22465 57 22466
spec 22461 0 22467
subst 22459 22229 14985 22433 22468
= 22419 28
refl 22406
law 22471
subst 22470 185 221 21311 22472
subst 22420 22457 14985 22469 22473
subst 22420 14985 10 22456 22474
subst 22420 10 2795 22425 22475
mp 22407 22418 22476
mp 22358 22405 22477
mp 95 687 22478
intro 22479
gen 22480
mp 171 687 22481
intro 22482
dne 22483
intro 22484
gen 22485
mp 174 22403 22486
intro 22487
spec 21566 0 687
+ 258 8
= 22490 185
= 0 136
refl 28
law 22493
subst 22492 28 8 687 22494
subst 494 8 28 22495 20545
= 22490 0
+ 57 45
s 28
s 136
= 0 22500
= 22500 0
+ 45 57
+ 875 57
= 22504 0
+ 0 2539
= 22457 22229
spec 37 0 687
spec 36 57 22508
spec 22507 20 22509
+ 0 10096
+ 8 10060
= 22512 11
= 114 21319
spec 18 20 687
spec 22514 57 22515
refl 22511
law 22517
subst 22513 10096 2539 22516 22518
= 14187 22463
spec 26 0 687
spec 25 20 22521
spec 22520 57 22522
subst 22505 22511 22506 22519 22523
subst 22505 22506 22498 22510 22524
s 45
= 0 22504
+ 45 1
s 22528
+ 875 1
s 22530
= 22531 185
add0 45
law 22533
refl 22529
law 22535
subst 22532 22528 45 22534 22536
addS 45 1
law 22538
subst 22505 22529 22526 22537 22539
refl 22503
law 22541
subst 22527 22503 22526 22540 22542
= 22500 185
spec 22514 0 22515
refl 22499
law 22546
subst 22544 28 45 22545 22547
subst 22502 22526 22503 22543 22548
subst 22502 22503 22498 22525 22549
subst 22501 22499 22498 22550 22547
+ 1519 8
= 22552 0
+ 57 136
= 22554 221
refl 22435
law 22556
subst 22555 28 45 22545 22557
= 22223 22197
spec 22231 20 22232
spec 22559 0 22560
subst 22553 22435 22498 22558 22561
= 22490 16
= 0 10060
= 22238 185
refl 22442
law 22566
subst 22565 1856 20 1858 22567
addS 20 1
law 22569
subst 10769 22442 160 22568 22570
refl 10096
law 22572
subst 22564 10096 160 22571 22573
subst 12502 10096 2539 22516 22574
refl 161
law 22576
subst 22563 160 2539 22575 22577
subst 22497 22434 22498 22562 22578
subst 22497 22498 22499 22551 22579
subst 22491 28 8 22496 22580
mp 162 22489 22581
intro 22582
mp 21568 687 22583
intro 22584
gen 22585
mp 108 687 22586
intro 22587
dne 22588
intro 22589
gen 22590
gen 22591
mp 168 22488 22592
intro 22593
+ 393 0
= 22595 147
imp 22596 95
all 22597
imp 22598 95
+ 20885 0
= 22600 393
imp 22601 95
all 22602
imp 22603 95
* 8 113
+ 22605 395
+ 393 22606
= 22607 147
spec 22602 22606 687
* 20 128
+ 22610 70
+ 20885 22611
= 22612 20032
= 0 4366
refl 9914
law 22615
subst 22614 9914 128 687 22616
subst 9950 128 9914 22617 9952
* 4366 8
+ 22610 22619
+ 20885 22620
* 4366 0
= 22621 22622
= 0 9906
refl 114
law 22625
subst 22624 114 20 687 22626
subst 317 20 114 22627 20516
= 22621 0
+ 22605 20902
+ 20924 22630
+ 70 22631
* 9914 114
* 4366 9906
= 0 22634
= 22634 0
+ 8 237
* 22637 21319
+ 20 362
+ 8 128
* 22639 22640
= 22641 0
+ 70 22605
+ 20924 20902
+ 22643 22644
+ 21066 22610
* 128 362
+ 20926 22647
+ 22646 22648
= 22649 0
+ 22605 22644
+ 70 22651
+ 22610 22648
+ 21066 22653
+ 21066 0
= 22654 22655
+ 22610 21148
+ 22610 0
+ 20926 22658
= 22657 22659
+ 20902 11
+ 20902 0
+ 8 22662
= 22661 22663
all 22664
spec 37 22605 687
spec 22665 20924 22666
spec 22660 20902 22667
refl 22652
law 22669
subst 22656 22651 22631 22668 22670
+ 22646 0
+ 21066 22658
= 22672 22673
+ 21067 8
+ 22675 0
+ 21067 11
= 22676 22677
all 22678
spec 26 70 687
spec 22679 22605 22680
spec 22674 22644 22681
subst 22650 22652 22632 22671 22682
* 8 21319
* 237 21319
+ 22684 22685
* 20 22640
* 362 22640
+ 22687 22688
= 22689 0
+ 22643 22685
+ 22646 22688
= 22692 22672
= 22688 0
+ 369 393
+ 20230 20885
= 22696 0
+ 20924 393
+ 20926 20885
= 22699 21148
refl 22698
law 22701
subst 22700 393 20902 20914 22702
= 22696 20918
refl 22695
law 22705
subst 22704 369 20924 20964 22706
subst 22697 22698 22644 22703 22707
* 362 11
+ 20230 367
= 22709 22710
spec 21038 0 21039
spec 22711 113 22712
subst 22694 22695 22644 22708 22713
refl 22691
law 22715
subst 22693 22685 22644 22714 22716
+ 0 22688
= 22689 22718
= 22687 0
+ 65 22605
+ 75 22610
+ 0 22610
= 22722 22723
= 76 20027
spec 72 8 687
spec 22725 0 22726
refl 22721
law 22728
subst 22724 65 70 22727 22729
* 113 11
+ 149 304
= 22731 22732
all 22733
spec 80 8 687
spec 22734 0 22735
spec 78 113 22736
subst 22720 22721 22643 22730 22737
refl 22686
law 22739
subst 22719 22684 22643 22738 22740
subst 22690 22691 22645 22717 22741
* 22639 0
+ 76 367
= 22743 22744
* 136 0
+ 304 65
= 22746 22747
all 22748
spec 86 8 687
spec 22749 237 22750
spec 22745 21319 22751
subst 22642 22686 22645 22742 22752
subst 22642 22645 22632 22683 22753
* 22637 114
* 22639 9906
= 22756 22743
refl 22755
law 22758
subst 22757 114 21319 22202 22759
* 0 9906
= 22634 22761
+ 0 362
= 639 22763
spec 18 237 687
spec 22764 8 22765
refl 22633
law 22767
subst 22762 9914 22637 22766 22768
subst 22636 22755 22638 22760 22769
subst 22636 22638 22632 22754 22770
subst 22635 22633 22632 22771 22768
+ 20924 22605
+ 70 22773
+ 20902 22774
+ 20926 22610
+ 21066 22776
+ 22647 22777
= 22778 0
+ 20902 22773
+ 70 22780
+ 22647 22776
+ 21066 22782
= 22783 22655
= 22782 0
+ 20902 22605
+ 20924 22786
+ 22647 22610
+ 20926 22788
= 22789 21148
+ 22647 0
+ 0 22647
= 22791 22792
spec 18 20902 687
spec 22793 22605 22794
refl 22787
law 22796
subst 22790 22786 22630 22795 22797
+ 22647 21148
+ 20926 22791
= 22799 22800
* 237 539
+ 22802 11
+ 22802 0
+ 8 22804
= 22803 22805
all 22806
spec 37 20902 687
spec 22807 20924 22808
spec 22801 22605 22809
subst 22785 22787 22631 22798 22810
refl 22781
law 22812
subst 22784 22780 22631 22811 22813
+ 22647 22655
+ 21066 22791
= 22815 22816
spec 22807 70 22808
spec 22817 22773 22818
subst 22779 22781 22632 22814 22819
* 9914 0
+ 22605 22821
+ 20902 22822
+ 22647 22620
= 22824 22791
= 22620 0
+ 70 20924
+ 22605 22827
+ 21066 20926
+ 22610 22829
= 22830 0
+ 22605 20924
+ 70 22832
+ 22610 20926
+ 21066 22834
= 22835 22655
= 22658 22723
spec 18 22605 687
spec 22837 20924 22838
refl 22833
law 22840
subst 22836 22832 22773 22839 22841
+ 22610 22655
= 22843 22673
spec 22665 70 22666
spec 22844 20924 22845
subst 22831 22833 22774 22842 22846
= 22620 22658
= 22619 0
* 22637 0
* 22639 8
= 22851 0
+ 65 369
+ 75 20230
= 22854 0
+ 70 369
+ 21066 20230
= 22857 22655
refl 22856
law 22859
subst 22858 369 20924 20964 22860
+ 0 20230
= 22854 22862
refl 22853
law 22864
subst 22863 65 70 22727 22865
subst 22855 22856 22827 22861 22866
spec 22745 0 22751
subst 22852 22853 22827 22867 22868
= 22619 70
refl 22821
law 22871
subst 22870 9914 22637 22766 22872
subst 22849 22850 22827 22869 22873
refl 22822
law 22875
subst 22848 22821 22827 22874 22876
subst 22826 22828 22774 22847 22877
refl 22823
law 22879
subst 22825 22822 22774 22878 22880
+ 0 22620
= 22621 22882
+ 393 22822
refl 22884
law 22885
subst 22883 393 20902 20914 22886
subst 22629 22823 22775 22881 22887
subst 22629 22775 22632 22820 22888
subst 22629 22632 22633 22772 22889
subst 22623 114 20 22628 22890
subst 22613 9914 128 22618 22891
mp 22608 22609 22892
intro 22893
mp 22604 687 22894
intro 22895
gen 22896
mp 117 687 22897
intro 22898
dne 22899
mp 22599 687 22900
intro 22901
gen 22902
mp 132 687 22903
intro 22904
dne 22905
intro 22906
intro 22907
gen 22908
gen 22909
gen 22910
gen 22911
mp 159 22594 22912
intro 22913
+ 237 113
+ 22915 0
= 22916 134
imp 22917 95
all 22918
imp 22919 95
+ 362 128
+ 22921 0
= 22922 22915
imp 22923 95
all 22924
imp 22925 95
+ 22915 11
= 22927 134
spec 22924 11 687
+ 22921 21
= 22930 21319
= 22930 4367
= 22930 0
+ 8 837
+ 0 22934
+ 9914 114
+ 4366 9906
= 0 22937
= 22937 0
+ 22637 21319
+ 22639 22640
= 22941 0
+ 0 837
+ 8 22943
spec 22465 0 22466
spec 35 837 22945
+ 237 21319
+ 8 22947
+ 362 22640
+ 20 22949
= 22950 28
= 22949 0
+ 0 22915
+ 8 22921
= 22954 11
spec 22764 113 22765
refl 22953
law 22957
subst 22955 22915 837 22956 22958
+ 539 11
+ 8 558
= 22960 22961
all 22962
spec 37 237 687
spec 22963 0 22964
spec 21225 113 22965
subst 22952 22953 22943 22959 22966
refl 22948
law 22968
subst 22951 22947 22943 22967 22969
+ 22639 0
+ 20 639
= 22971 22972
+ 136 0
= 22974 22462
all 22975
spec 26 8 687
spec 22976 237 22977
spec 22973 21319 22978
subst 22942 22948 22944 22970 22979
subst 22942 22944 22935 22946 22980
+ 22637 114
+ 22639 9906
= 22983 22971
refl 22982
law 22985
subst 22984 114 21319 22202 22986
+ 0 9906
= 22937 22988
refl 22936
law 22990
subst 22989 9914 22637 22766 22991
subst 22939 22982 22940 22987 22992
subst 22939 22940 22935 22981 22993
subst 22938 22936 22935 22994 22991
+ 837 16
+ 1258 10049
= 22997 0
+ 0 22637
+ 113 22999
+ 8 22639
+ 128 23001
= 23002 0
+ 113 22637
+ 0 23004
+ 128 22639
+ 8 23006
= 23007 11
+ 128 28
+ 20 129
= 23009 23010
spec 22212 8 22213
spec 23011 237 23012
refl 23005
law 23014
subst 23008 23004 22934 23013 23015
+ 128 11
+ 8 129
= 23017 23018
spec 22212 0 22213
spec 23019 22637 23020
subst 23003 23005 22935 23016 23021
+ 237 16
+ 113 23023
+ 362 10049
+ 128 23025
= 23026 129
= 23025 0
+ 0 9914
+ 8 4366
= 23030 11
refl 23029
law 23032
subst 23031 9914 22637 22766 23033
spec 21225 8 22965
subst 23028 23029 22999 23034 23035
refl 23024
law 23037
subst 23027 23023 22999 23036 23038
+ 128 639
= 14218 23040
+ 9914 0
= 23042 22209
all 23043
spec 26 113 687
spec 23044 237 23045
spec 23041 16 23046
subst 22998 23024 23000 23039 23047
subst 22998 23000 22935 23022 23048
+ 837 11
+ 1258 21
= 23051 14218
refl 23050
law 23053
subst 23052 11 16 22430 23054
+ 0 21
= 22930 23056
refl 22927
law 23058
subst 23057 22915 837 22956 23059
subst 22933 23050 22996 23055 23060
subst 22933 22996 22935 23049 23061
subst 22933 22935 22936 22995 23062
subst 22932 114 20 22628 23063
subst 22931 9914 128 22618 23064
mp 22928 22929 23065
intro 23066
mp 22926 687 23067
intro 23068
gen 23069
mp 117 687 23070
intro 23071
dne 23072
mp 22920 687 23073
intro 23074
gen 23075
mp 132 687 23076
intro 23077
dne 23078
intro 23079
intro 23080
gen 23081
gen 23082
gen 23083
gen 23084
mp 146 22914 23085
intro 23086
= 129 20
imp 23088 95
all 23089
imp 23090 95
= 23017 20
spec 21550 11 687
+ 237 21
= 23094 0
= 23094 16
= 0 1834
refl 9906
law 23098
subst 23097 9906 113 687 23099
refl 113
law 23101
subst 19943 113 9906 23100 23102
+ 0 22640
+ 9906 0
+ 1834 8
= 0 23106
= 23106 0
+ 22640 0
+ 20 237
+ 23110 8
= 23111 0
+ 8 21044
spec 35 128 22945
+ 20 9914
= 23115 28
spec 21130 0 21131
refl 23018
law 23118
subst 23116 129 21044 23117 23119
+ 23110 0
+ 20 644
= 23121 23122
spec 22976 128 22977
spec 23123 0 23124
subst 23112 23018 23113 23120 23125
subst 23112 23113 23104 23114 23126
= 23106 16
spec 21130 8 21131
refl 23105
law 23130
subst 23128 9906 22640 23129 23131
subst 23108 23109 23104 23127 23132
subst 23107 23105 23104 23133 23131
+ 128 16
+ 237 10049
= 23136 0
+ 8 1834
= 23138 11
refl 22988
law 23140
subst 23139 9906 22640 23129 23141
spec 21226 0 21227
spec 22211 8 23143
subst 23137 22988 23104 23142 23144
= 23094 644
refl 23017
law 23147
subst 23146 11 16 22430 23148
subst 23095 23135 23104 23145 23149
subst 23095 23104 23105 23134 23150
subst 23096 9906 113 23103 23151
subst 23095 114 20 22628 23152
mp 23092 23093 23153
intro 23154
mp 21552 687 23155
intro 23156
gen 23157
mp 117 687 23158
intro 23159
dne 23160
mp 23091 687 23161
intro 23162
gen 23163
mp 117 687 23164
intro 23165
dne 23166
intro 23167
intro 23168
gen 23169
gen 23170
gen 23171
mp 127 23087 23172
intro 23173
= 2795 0
spec 107 1 687
= 1856 0
subst 23177 8 0 687 2797
mp 23175 23176 23178
intro 23179
intro 23180
gen 23181
gen 23182
mp 112 23174 23183
intro 23184
spec 101 0 687
mp 6 23186 20134
intro 23187
gen 23188
mp 104 23185 23189
intro 23190
spec 96 1 687
mp 3 23192 3067
intro 23193
gen 23194
mp 99 23191 23195
intro 23196
* 75 185
* 8 185
* 20 23199
= 23198 23200
imp 90 23201
all 23202
* 65 1
* 8 51
= 23204 23205
ind 90
* 75 1
= 23208 0
= 19824 76
= 0 19820
mul0 0
law 23212
refl 51
law 23214
subst 23211 51 1 23213 23215
refl 19820
law 23217
subst 23210 1 51 23216 23218
= 0 19824
subst 23220 19820 1 19829 23218
subst 4918 19820 23205 23219 23221
mul0 65
law 23223
subst 23209 1 23205 23222 23224
mp 23206 23207 23225
* 383 9
= 23227 0
+ 88 75
* 383 8
+ 23230 383
= 23231 0
+ 89 75
* 113 75
+ 23234 383
= 23235 0
+ 65 8
* 20 23237
+ 75 20
* 113 23239
= 23240 304
* 20 9
= 0 23242
mulS 8 0
law 23244
refl 23199
law 23246
subst 23243 23199 23237 23245 23247
refl 23238
law 23249
subst 23241 23237 23199 23248 23250
= 0 23240
* 113 430
+ 23234 304
= 23253 23254
* 128 11
+ 274 395
= 23256 23257
all 23258
spec 80 20 687
spec 23259 65 23260
spec 23255 8 23261
subst 23252 23238 23233 23262 23250
subst 23236 23238 23200 23251 23263
+ 0 383
= 23231 23265
refl 23229
law 23267
subst 23266 88 89 687 23268
subst 23232 23233 23200 23264 23269
mulS 75 0
law 23271
subst 23228 23229 23200 23270 23272
intro 23273
gen 23274
mp 23203 23226 23275
gen 23276
gen 23277
mp 93 23197 23278
intro 23279
* 345 8
= 23281 0
* 0 21
* 8 345
= 23284 0
+ 20027 70
+ 22605 21066
= 23287 0
+ 76 70
+ 149 21066
= 23290 19893
spec 72 0 687
spec 71 8 23292
refl 23289
law 23294
subst 23291 70 65 23293 23295
+ 0 21066
= 23287 23297
spec 71 20 23292
refl 23286
law 23300
subst 23298 20027 76 23299 23301
subst 23288 23289 83 23296 23302
* 8 114
+ 22605 65
= 23304 23305
spec 80 0 687
spec 79 20 23307
spec 23306 8 23308
subst 23285 23286 83 23303 23309
* 345 0
* 0 345
= 23311 23312
spec 72 21 687
spec 23313 0 23314
subst 23282 23283 83 23310 23315
gen 23316
gen 23317
gen 23318
mp 87 23280 23319
intro 23320
* 20 22406
* 20 185
+ 75 23323
= 23322 23324
imp 78 23325
all 23326
* 8 2
+ 65 19820
= 23328 23329
ind 78
* 20 2795
= 23332 0
= 75 0
+ 65 1
+ 75 1
= 23336 430
refl 23335
law 23338
subst 23337 1 19820 23221 23339
= 0 23336
add0 65
law 23342
subst 23341 23335 65 23343 23339
subst 23334 23335 23329 23340 23344
= 23332 76
refl 23328
law 23347
subst 23346 2 0 3067 23348
subst 23333 65 23329 23345 23349
mp 23330 23331 23350
* 113 22419
= 23352 0
* 20 12
s 21
* 113 23355
= 23356 0
+ 74 20
* 113 21
+ 23359 113
= 23360 0
+ 77 20
+ 383 149
+ 23363 113
= 23364 0
+ 76 20
+ 75 23366
+ 149 113
+ 383 23368
= 23369 450
* 113 9
= 0 23371
mulS 20 0
law 23373
refl 23323
law 23375
subst 23372 23323 23366 23374 23376
refl 23367
law 23378
subst 23370 23366 23323 23377 23379
+ 23363 0
+ 383 19893
= 23381 23382
+ 20192 0
+ 264 11
= 23384 23385
all 23386
spec 26 75 687
spec 23387 76 23388
spec 23383 20 23389
subst 23365 23367 23324 23380 23390
= 23360 21319
refl 23358
law 23393
subst 23392 74 77 687 23394
subst 23361 23362 23324 23391 23395
mulS 20 11
law 23397
subst 23357 23358 23324 23396 23398
= 23352 304
addS 8 0
law 23401
refl 23322
law 23403
subst 23400 22406 12 23402 23404
subst 23353 23354 23324 23399 23405
intro 23406
gen 23407
mp 23327 23351 23408
gen 23409
gen 23410
mp 81 23321 23411
intro 23412
* 185 8
= 23199 23414
imp 71 23415
all 23416
= 51 54
ind 71
= 19820 0
= 0 905
refl 54
law 23422
subst 23421 54 1 1913 23423
subst 23420 1 54 23424 23213
mp 23418 23419 23425
= 23242 0
= 23239 0
+ 70 8
* 9 20
= 0 23430
spec 68 0 687
spec 67 8 23432
refl 23414
law 23434
subst 23431 23414 23429 23433 23435
= 23239 45
refl 23237
law 23438
subst 23437 65 70 687 23439
subst 23428 23429 23414 23436 23440
subst 23427 23237 23414 23441 23245
intro 23442
gen 23443
mp 23417 23426 23444
gen 23445
mp 73 23413 23446
intro 23447
* 9 185
+ 23199 185
= 23449 23450
imp 67 23451
all 23452
+ 51 1
= 20686 23454
ind 67
= 20690 0
= 0 19821
add0 51
law 23459
refl 23454
law 23461
subst 23458 23454 51 23460 23462
subst 4918 51 23454 23463 23216
subst 23457 1 23454 23464 20694
mp 23455 23456 23465
* 160 9
= 23467 0
+ 21581 160
= 23469 0
+ 66 9
+ 75 8
+ 23472 160
= 23473 0
+ 66 8
s 23475
+ 23472 20
s 23477
= 23478 0
+ 23237 0
s 23480
+ 23239 8
s 23482
= 23483 0
+ 23237 185
+ 23239 9
= 23486 12432
refl 23485
law 23488
subst 23487 23237 23199 23248 23489
= 0 23486
addS 23237 0
law 23492
subst 23491 23485 23481 23493 23489
subst 23484 23485 23450 23490 23494
= 23478 185
+ 23472 0
+ 430 8
= 23497 23498
+ 20125 0
+ 450 8
= 23500 23501
all 23502
spec 32 65 687
spec 23503 0 23504
spec 23499 8 23505
refl 23476
law 23507
subst 23496 23475 23480 23506 23508
subst 23479 23481 23450 23495 23509
addS 66 8
law 23511
subst 23474 23476 23450 23510 23512
= 23469 22411
subst 23514 64 66 687 20830
subst 23470 23471 23450 23513 23515
mulS 9 0
law 23517
subst 23468 20828 23450 23516 23518
intro 23519
gen 23520
mp 23453 23466 23521
gen 23522
mp 69 23448 23523
intro 23524
* 57 185
= 23526 185
imp 62 23527
all 23528
ind 62
mul0 57
law 23531
mp 18000 23530 23532
* 57 9
= 23534 0
= 12755 0
s 2115
s 12819
= 23538 0
s 61
s 888
= 23541 185
refl 23540
law 23543
subst 23542 61 0 687 23544
= 23538 185
add0 61
law 23547
refl 23537
law 23549
subst 23546 2115 61 23548 23550
subst 23539 23540 185 23545 23551
addS 61 1
law 23553
subst 23536 23537 185 23552 23554
mulS 57 0
law 23556
subst 23535 1504 185 23555 23557
intro 23558
gen 23559
mp 23529 23533 23560
mp 63 23525 23561
intro 23562
* 8 57
= 23564 0
+ 51 0
+ 19820 8
= 23567 0
= 23567 16
refl 23566
law 23570
subst 23569 51 1 23213 23571
subst 23568 5 0 20134 23572
mulS 0 1
law 23574
subst 23565 23566 0 23573 23575
gen 23576
mp 60 23563 23577
intro 23578
* 1 185
= 23580 1
imp 55 23581
all 23582
* 1 1
= 23584 1
ind 55
mul0 1
law 23587
mp 23585 23586 23588
* 1 9
= 23590 0
= 12916 0
add0 54
law 23593
subst 23592 54 1 687 23594
mulS 1 0
law 23596
subst 23591 1784 1 23595 23597
intro 23598
gen 23599
mp 23583 23589 23600
mp 56 23579 23601
intro 23602
gen 23213
mp 53 23603 23604
intro 23605
= 114 28
imp 23607 21351
= 129 11
imp 23609 625
all 23610
spec 43 20 687
spec 23611 8 23612
spec 23608 0 23613
= 136 0
subst 13877 16 11 19863 687
subst 23615 45 11 23616 22545
mp 39 23614 23617
intro 23618
gen 23619
gen 23620
gen 23621
mp 50 23606 23622
intro 23623
+ 20 185
= 23625 22406
imp 23626 40
imp 41 23627
all 23628
= 2795 2
imp 23630 105
ind 41
subst 23177 2 0 3067 687
subst 281 2795 0 23633 22424
intro 23634
mp 23631 23632 23635
= 22499 12
inj 28 11
law 23638
+ 113 9
= 23640 0
subst 23641 22406 12 23402 687
= 0 23640
addS 20 0
law 23644
refl 23625
law 23646
subst 23643 23625 22499 23645 23647
subst 22502 23625 12 23642 23648
mp 23637 23639 23649
mp 39 687 23650
intro 23651
intro 23652
gen 23653
mp 23629 23636 23654
gen 23655
gen 23656
mp 44 23624 23657
intro 23658
+ 113 21
= 23660 0
+ 345 8
= 23662 0
+ 10049 0
+ 20 114
= 15307 23665
spec 22976 20 22977
spec 23666 0 23667
= 23662 16
spec 22514 8 22515
refl 22
law 23671
subst 23669 21 10049 23670 23672
subst 23663 23664 34 23668 23673
= 0 23662
+ 113 28
= 4978 23676
= 23105 23017
all 23678
spec 26 20 687
spec 23679 8 23680
spec 23677 0 23681
subst 23675 22 23 23682 23672
subst 23661 22 34 23674 23683
gen 23684
gen 23685
gen 23686
mp 38 23659 23687
intro 23688
+ 20 16
+ 136 20
= 0 23691
spec 23679 0 23680
spec 22975 8 23693
refl 29
law 23695
subst 23692 29 23690 23694 23696
= 23660 114
refl 23
law 23699
subst 23698 11 16 22430 23700
subst 23661 23690 29 23697 23701
subst 23663 23 29 23702 23682
gen 23703
gen 23704
gen 23705
mp 33 23689 23706
intro 23707
+ 21 185
+ 20 22406
= 23709 23710
imp 24 23711
all 23712
+ 11 1
+ 8 2
= 23714 23715
ind 24
+ 21 1
= 23718 0
= 21 28
= 0 2795
refl 2
law 23722
subst 23721 2 0 3067 23723
refl 11
law 23725
subst 23720 0 2 23724 23726
add0 11
law 23728
subst 23719 11 23715 23727 23729
mp 23716 23717 23730
+ 345 9
= 23732 0
s 22
s 23662
= 23735 0
s 23
s 23660
= 23738 0
+ 20 12
+ 113 23355
= 23741 114
= 0 22419
subst 23743 22406 12 23402 22472
refl 23740
law 23745
subst 23742 12 22406 23744 23746
= 0 23741
addS 20 11
law 23749
subst 23748 23740 23737 23750 23746
subst 23739 23740 23710 23747 23751
= 23735 185
refl 23734
law 23754
subst 23753 22 23 687 23755
subst 23736 23737 23710 23752 23756
addS 21 0
law 23758
subst 23733 23734 23710 23757 23759
intro 23760
gen 23761
mp 23713 23731 23762
gen 23763
gen 23764
mp 27 23708 23765
intro 23766
+ 185 8
= 22406 23768
imp 17 23769
all 23770
= 2 5
ind 17
= 0 2789
refl 5
law 23775
subst 23774 5 0 20134 23776
subst 23175 0 5 23777 3067
mp 23772 23773 23778
= 23355 0
s 16
+ 9 20
= 0 23782
spec 14 0 687
spec 13 8 23784
refl 23768
law 23786
subst 23783 23768 23781 23785 23787
= 23355 185
refl 12
law 23790
subst 23789 11 16 687 23791
subst 23780 23781 23768 23788 23792
subst 22420 12 23768 23793 23402
intro 23794
gen 23795
mp 23771 23779 23796
gen 23797
mp 19 23767 23798
intro 23799
+ 9 185
s 22406
= 23801 23802
imp 13 23803
all 23804
+ 185 1
= 23806 21299
ind 13
+ 9 1
= 23809 0
subst 22360 0 2 23724 22382
add0 185
law 23812
subst 23810 185 21299 23811 23813
mp 23807 23808 23814
+ 160 9
= 23816 0
s 10
s 10109
= 23819 0
s 12
s 23355
= 23822 185
refl 23821
law 23824
subst 23823 12 22406 23744 23825
= 23819 185
refl 23818
law 23828
subst 23827 10 12 687 23829
subst 23820 23821 23802 23826 23830
addS 9 0
law 23832
subst 23817 23818 23802 23831 23833
intro 23834
gen 23835
mp 23805 23815 23836
gen 23837
mp 15 23800 23838
intro 23839
+ 1 185
= 23841 185
imp 6 23842
all 23843
ind 6
mp 1286 23845 1864
+ 1 9
= 23847 0
= 4413 185
refl 4462
law 23850
subst 23849 5 0 687 23851
addS 1 0
law 23853
subst 23848 4462 185 23852 23854
intro 23855
gen 23856
mp 23844 23846 23857
mp 7 23840 23858
intro 23859
gen 3067
mp 4 23860 23861"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 13
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part3.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 12 result1
    (link Peanis.Theory.pa target part1.rest 13 result2
    (link Peanis.Theory.pa target part2.rest 5 result3 bodyOk))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n2 = (Nat.succ 0))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n2 + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((n2 + n3) = (n0 + (Nat.succ 0)))) → ((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = n2) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = (n3 + n1))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n4) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n5 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n5) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = (Nat.succ 0)) → False)) → False) → (((n0 + (Nat.succ 0)) + n6) = (Nat.succ 0))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = (n3 + n1)) → False)) → False) → (((n0 + (Nat.succ 0)) + n7) = (n3 + n1))) → ((((∀ n9 : Nat, ((((n3 + n1) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = 0) → False)) → False) → (((n0 + (Nat.succ 0)) + n8) = 0)) → ((((∀ n9 : Nat, (((0 + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n8 = 0)) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n9 : Nat, (((n1 + n9) = n4) → False)) → False) → (n1 = n5)) → (((n1 = n5) → ((∀ n9 : Nat, (((n1 + n9) = n4) → False)) → False)) → False)) → False)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n2) = (Nat.succ 0)))))) → ((((∃ n9 : Nat, ((n2 + n9) = (n0 + (Nat.succ 0)))) → ((n2 + n3) = (n0 + (Nat.succ 0)))) ∧ ((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = n2)) → (n3 = 0))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = (n3 + n1))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n4) = (n3 + n1)))))) → (((((n0 + (Nat.succ 0)) = 0) → (n5 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n5) = 0))))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = (Nat.succ 0))) → (((n0 + (Nat.succ 0)) + n6) = (Nat.succ 0))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → (n6 = 0))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = (n3 + n1))) → (((n0 + (Nat.succ 0)) + n7) = (n3 + n1))) ∧ ((∃ n9 : Nat, (((n3 + n1) + n9) = (n0 + (Nat.succ 0)))) → (n7 = 0))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = 0)) → (((n0 + (Nat.succ 0)) + n8) = 0)) ∧ ((∃ n9 : Nat, ((0 + n9) = (n0 + (Nat.succ 0)))) → (n8 = 0))) → ((∃ n9 : Nat, (((Nat.succ n1) + n9) = (n0 + (Nat.succ 0)))) → (((∃ n9 : Nat, ((n1 + n9) = n4)) → (n1 = n5)) ∧ ((n1 = n5) → (∃ n9 : Nat, ((n1 + n9) = n4))))))))))))))))))))) :=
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
