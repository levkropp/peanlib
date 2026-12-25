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
  peanis_table% "v n9
z
= 0 1
v n7
= 3 1
imp 2 4
s 1
v n0
+ 6 7
v n10
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n8
s 15
+ 16 7
= 17 9
imp 18 11
all 19
imp 20 11
* 9 7
+ 22 15
= 23 1
imp 24 11
all 25
imp 26 11
imp 27 11
imp 21 28
imp 29 11
imp 14 30
imp 31 11
imp 5 32
imp 33 11
v n6
= 35 6
imp 2 36
s 3
+ 38 7
= 39 9
imp 40 11
all 41
imp 42 11
+ 22 3
= 44 6
imp 45 11
all 46
imp 47 11
imp 48 11
imp 43 49
imp 50 11
imp 14 51
imp 52 11
imp 37 53
imp 54 11
+ 3 7
= 56 9
imp 57 11
all 58
imp 59 11
v n5
+ 35 61
= 62 0
imp 60 63
+ 9 7
= 65 3
imp 66 11
all 67
imp 68 11
= 61 1
imp 69 70
imp 71 11
imp 64 72
imp 73 11
v n4
+ 61 15
= 75 76
imp 2 77
s 61
+ 79 7
= 80 9
imp 81 11
all 82
imp 83 11
+ 22 61
+ 35 0
= 85 86
imp 87 11
all 88
imp 89 11
imp 90 11
imp 84 91
imp 92 11
imp 14 93
imp 94 11
imp 78 95
imp 96 11
= 8 0
imp 98 11
all 99
imp 100 11
v n3
+ 6 102
= 103 15
imp 101 104
+ 0 7
= 106 6
imp 107 11
all 108
imp 109 11
= 102 1
imp 110 111
imp 112 11
imp 105 113
imp 114 11
= 65 1
imp 116 11
all 117
imp 118 11
v n2
+ 0 120
= 121 1
imp 119 122
+ 1 7
= 124 9
imp 125 11
all 126
imp 127 11
= 120 1
imp 128 129
imp 130 11
imp 123 131
imp 132 11
= 65 6
imp 134 11
all 135
imp 136 11
v n1
+ 0 138
= 139 6
imp 137 140
= 138 1
imp 14 142
imp 143 11
imp 141 144
imp 145 11
= 65 86
imp 147 11
all 148
imp 149 11
= 106 76
imp 150 151
+ 86 7
= 153 9
imp 154 11
all 155
imp 156 11
= 7 1
imp 157 158
imp 159 11
imp 152 160
imp 161 11
s 0
+ 163 7
= 164 9
imp 165 11
all 166
imp 167 11
= 15 3
imp 169 11
= 75 102
imp 170 171
imp 168 172
imp 162 173
imp 146 174
imp 133 175
imp 115 176
imp 97 177
imp 74 178
imp 55 179
imp 34 180
all 181
all 182
all 183
all 184
all 185
all 186
all 187
all 188
all 189
all 190"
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
v n10
= 221 533
imp 534 95
all 535
imp 536 95
v n8
s 538
+ 539 0
= 540 533
imp 541 95
all 542
imp 543 95
imp 537 544
v n7
s 546
+ 547 0
= 548 533
imp 549 95
all 550
imp 551 95
imp 537 552
+ 238 0
= 554 533
imp 555 95
all 556
imp 557 95
imp 537 558
+ 546 0
= 560 533
imp 561 95
all 562
imp 563 95
v n9
= 363 565
imp 564 566
+ 533 0
= 568 546
imp 569 95
all 570
imp 571 95
= 237 1
imp 572 573
= 221 565
imp 575 95
all 576
imp 577 95
+ 57 113
= 579 538
imp 578 580
+ 565 0
= 582 57
imp 583 95
all 584
imp 585 95
= 113 1
imp 586 587
= 568 1
imp 589 95
all 590
imp 591 95
+ 565 20
= 593 1
imp 592 594
= 5 533
imp 596 95
all 597
imp 598 95
imp 599 293
= 568 57
imp 601 95
all 602
imp 603 95
+ 565 8
= 605 57
imp 604 606
imp 537 444
+ 362 565
= 568 609
imp 610 95
all 611
imp 612 95
+ 237 538
= 582 614
imp 613 615
+ 609 0
= 617 533
imp 618 95
all 619
imp 620 95
imp 621 183
+ 533 533
= 221 623
imp 624 95
all 625
imp 626 95
= 546 20
imp 627 628
imp 592 629
s 57
+ 631 0
= 632 623
imp 633 95
all 634
imp 635 95
= 362 8
imp 636 637
imp 604 638
s 609
+ 640 0
= 641 623
imp 642 95
all 643
imp 644 95
= 128 0
imp 645 646
imp 613 647
+ 538 0
= 649 1
imp 650 95
all 651
imp 652 95
= 560 57
imp 654 95
all 655
imp 656 95
+ 362 0
= 658 533
imp 659 95
all 660
imp 661 95
+ 237 0
= 663 609
imp 664 95
all 665
imp 666 95
= 129 565
imp 668 95
all 669
imp 670 95
= 114 1
imp 672 95
all 673
imp 674 95
= 28 57
imp 676 95
all 677
imp 678 95
= 11 609
imp 680 95
all 681
imp 682 95
= 546 1
imp 537 684
= 632 533
imp 686 95
all 687
imp 688 95
= 362 57
imp 689 690
= 641 533
imp 692 95
all 693
imp 694 95
= 128 614
imp 695 696
imp 578 95
= 128 113
hyp
s 565
+ 701 0
= 702 57
imp 703 95
all 704
imp 705 95
= 538 546
= 11 1
imp 708 95
all 709
imp 710 95
s 533
+ 712 0
= 713 57
imp 714 95
all 715
imp 716 95
= 565 0
imp 717 718
imp 711 719
= 161 57
imp 721 95
all 722
imp 723 95
imp 724 105
imp 711 725
all 726
imp 510 281
imp 122 728
spec 206 8 700
spec 729 0 730
imp 231 95
spec 343 0 700
spec 342 8 733
+ 57 20
s 735
+ 736 0
= 737 735
imp 738 95
all 739
imp 740 95
+ 57 8
spec 173 742 700
+ 160 9
+ 744 0
= 745 735
imp 746 95
all 747
imp 748 95
= 737 744
imp 750 95
all 751
imp 752 95
s 579
+ 754 0
+ 258 160
= 755 756
imp 757 95
all 758
imp 759 95
+ 756 0
= 761 8
imp 762 95
all 763
imp 764 95
= 755 8
imp 766 95
all 767
imp 768 95
imp 765 769
imp 760 770
+ 57 128
s 772
+ 773 0
= 774 20
imp 775 95
all 776
imp 777 95
= 774 8
imp 779 95
all 780
imp 781 95
imp 109 782
imp 778 783
all 784
+ 9 185
s 742
spec 126 787 700
spec 785 786 788
spec 771 742 789
+ 787 0
= 791 786
spec 751 0 700
+ 736 8
= 794 0
* 57 8
+ 796 631
+ 61 797
= 0 744
= 744 0
+ 796 57
+ 54 801
* 1 8
+ 803 57
+ 61 804
+ 802 805
+ 801 804
= 807 797
+ 1 57
= 809 57
* 57 20
+ 811 57
+ 355 57
+ 812 813
+ 811 631
= 814 815
+ 54 812
+ 61 813
+ 817 818
+ 61 815
= 819 820
imp 816 821
imp 810 822
* 57 113
+ 824 57
* 1 113
+ 826 57
+ 825 827
= 828 8
+ 54 825
+ 61 827
+ 830 831
+ 61 8
= 832 833
imp 829 834
imp 810 835
all 836
= 809 20
* 57 128
+ 839 57
* 1 128
+ 841 57
+ 840 842
= 843 8
+ 54 840
+ 61 842
+ 845 846
= 847 372
imp 844 848
imp 838 849
all 850
all 851
* 57 237
+ 853 57
+ 854 113
= 855 8
+ 54 854
+ 61 113
+ 857 858
= 859 372
imp 856 860
imp 838 861
all 862
all 863
all 864
+ 54 128
+ 866 858
= 867 372
imp 366 868
imp 838 869
all 870
all 871
all 872
all 873
+ 1 237
= 875 20
+ 866 370
= 877 372
imp 366 878
imp 876 879
all 880
all 881
all 882
all 883
all 884
spec 381 1 700
spec 885 57 886
spec 874 801 887
spec 865 804 888
spec 852 57 889
spec 837 797 890
spec 823 0 891
spec 6 57 700
mp 810 892 893
+ 57 57
= 895 631
+ 57 1
= 897 57
+ 61 57
+ 54 57
+ 899 900
+ 61 631
= 901 902
imp 896 903
imp 898 904
= 895 8
= 901 833
imp 906 907
imp 898 908
all 909
= 897 20
= 901 372
imp 906 912
imp 911 913
all 914
all 915
= 579 8
+ 54 113
+ 899 918
= 919 372
imp 917 920
imp 911 921
all 922
all 923
all 924
+ 61 128
+ 926 918
= 927 372
imp 366 928
imp 911 929
all 930
all 931
all 932
all 933
+ 57 237
= 935 20
+ 926 370
= 937 372
imp 366 938
imp 936 939
all 940
all 941
all 942
all 943
all 944
spec 381 57 700
spec 945 1 946
spec 934 57 947
spec 925 57 948
spec 916 57 949
spec 910 631 950
spec 905 8 951
spec 3 57 700
mp 898 952 953
= 895 0
s 897
= 956 185
refl 956
law 958
subst 957 897 57 953 959
addS 57 1
law 961
subst 955 956 631 960 962
mp 896 954 963
mp 808 894 964
= 185 805
= 9 802
+ 803 812
= 160 968
= 9 0
+ 968 0
= 744 971
imp 970 972
imp 969 973
= 258 8
= 160 0
= 756 11
imp 976 977
imp 975 978
all 979
= 235 8
+ 235 20
= 982 11
imp 281 983
imp 981 984
all 985
all 986
spec 351 9 700
spec 987 185 988
spec 980 802 989
spec 974 805 990
= 735 0
+ 54 804
+ 796 1
+ 54 994
+ 993 995
+ 804 994
= 997 801
+ 1 1
= 999 1
+ 811 1
+ 813 1001
= 1002 812
+ 54 813
+ 54 1001
+ 1004 1005
= 1006 817
imp 1003 1007
imp 1000 1008
+ 824 1
+ 827 1010
= 1011 8
+ 54 827
+ 54 1010
+ 1013 1014
+ 54 8
= 1015 1016
imp 1012 1017
imp 1000 1018
all 1019
= 999 20
+ 839 1
+ 842 1022
= 1023 8
+ 54 842
+ 54 1022
+ 1025 1026
= 1027 372
imp 1024 1028
imp 1021 1029
all 1030
all 1031
* 1 237
+ 1033 57
+ 1034 113
= 1035 8
+ 54 1034
+ 1037 918
= 1038 372
imp 1036 1039
imp 1021 1040
all 1041
all 1042
all 1043
+ 866 918
= 1045 372
imp 366 1046
imp 1021 1047
all 1048
all 1049
all 1050
all 1051
spec 885 1 886
spec 1052 804 1053
spec 1044 994 1054
spec 1032 1 1055
spec 1020 801 1056
spec 1009 0 1057
spec 3 1 700
mp 1000 1058 1059
+ 61 1
+ 900 1061
= 1062 899
imp 898 1063
imp 810 1064
= 897 8
= 1062 833
imp 1066 1067
imp 810 1068
all 1069
= 1062 372
imp 1066 1071
imp 838 1072
all 1073
all 1074
+ 900 858
= 1076 372
imp 917 1077
imp 838 1078
all 1079
all 1080
all 1081
spec 874 57 887
spec 1082 1 1083
spec 1075 57 1084
spec 1070 57 1085
spec 1065 8 1086
mp 810 1087 893
mp 898 1088 953
mp 998 1060 1089
= 8 995
= 57 993
+ 803 813
= 57 1093
+ 1093 0
= 735 1095
imp 281 1096
imp 1094 1097
= 57 8
= 113 0
= 579 11
imp 1100 1101
imp 1099 1102
all 1103
= 735 11
imp 281 1105
imp 1099 1106
all 1107
all 1108
spec 351 57 700
spec 1109 8 1110
spec 1104 993 1111
spec 1098 995 1112
= 57 804
= 57 0
+ 803 0
= 57 1116
imp 1115 1117
spec 360 0 700
spec 359 57 1119
spec 1118 804 1120
= 57 57
= 57 356
imp 1115 1123
+ 826 0
= 8 1125
imp 105 1126
all 1127
spec 360 8 700
spec 1128 57 1129
spec 1124 57 1130
refl 57
law 1132
mp 1122 1131 1133
mp 1114 1121 1134
mp 1092 1113 1135
+ 803 1001
= 0 1137
= 1137 0
+ 1 8
spec 6 8 700
+ 1 994
+ 1 1001
= 1143 5
= 1001 0
+ 8 1
add0 8
law 1147
= 1001 2
spec 62 8 700
refl 994
law 1151
subst 1149 796 8 1150 1152
subst 1145 1146 8 1148 1153
refl 1142
law 1155
subst 1144 994 8 1154 1156
+ 0 1001
= 1137 1158
spec 55 0 700
refl 995
law 1161
subst 1159 54 1 1160 1162
subst 1139 1142 1140 1157 1163
subst 1139 1140 8 1141 1164
subst 1138 995 8 1165 1162
mp 1091 1136 1166
subst 992 996 802 1090 1167
spec 353 8 700
subst 976 742 802 1168 1169
mp 967 991 1170
= 742 0
+ 803 1
+ 61 1173
+ 993 1174
+ 804 1173
= 1176 804
+ 355 1
+ 813 1178
= 1179 813
+ 61 1178
+ 1004 1181
= 1182 818
imp 1180 1183
imp 810 1184
+ 826 1
+ 827 1186
= 1187 8
+ 61 1186
+ 1013 1189
= 1190 833
imp 1188 1191
imp 810 1192
all 1193
+ 841 1
+ 842 1195
= 1196 8
+ 61 1195
+ 1025 1198
= 1199 372
imp 1197 1200
imp 838 1201
all 1202
all 1203
+ 1037 858
= 1205 372
imp 1036 1206
imp 838 1207
all 1208
all 1209
all 1210
spec 874 804 887
spec 1211 1173 1212
spec 1204 57 1213
spec 1194 804 1214
spec 1185 0 1215
mp 810 1216 893
+ 54 1
+ 900 1218
= 1219 900
imp 898 1220
imp 1000 1221
= 1219 1016
imp 1066 1223
imp 1000 1224
all 1225
= 1219 372
imp 1066 1227
imp 1021 1228
all 1229
all 1230
+ 900 918
= 1232 372
imp 917 1233
imp 1021 1234
all 1235
all 1236
all 1237
spec 1052 57 1053
spec 1238 1 1239
spec 1231 1 1240
spec 1226 57 1241
spec 1222 8 1242
mp 1000 1243 1059
mp 898 1244 953
mp 1177 1217 1245
= 0 1174
= 742 1095
imp 105 1248
imp 1094 1249
spec 1109 0 1110
spec 1108 993 1251
spec 1250 1174 1252
mp 1092 1253 1135
+ 796 1178
= 0 1255
= 1255 0
add0 0
law 1258
+ 0 1173
+ 8 1178
= 1261 11
= 1178 0
add0 1
law 1264
= 1178 2
spec 55 8 700
refl 1173
law 1268
subst 1266 803 1 1267 1269
subst 1263 999 1 1265 1270
refl 1260
law 1272
subst 1262 1173 1 1271 1273
+ 0 1178
= 1255 1275
spec 62 0 700
refl 1174
law 1278
subst 1276 61 0 1277 1279
subst 1257 1260 2 1274 1280
subst 1257 2 0 1259 1281
subst 1256 1174 0 1282 1279
mp 1247 1254 1283
subst 1172 1175 805 1246 1284
spec 353 0 700
subst 970 221 805 1285 1286
mp 966 1171 1287
subst 800 806 798 965 1288
refl 786
law 1290
subst 799 786 798 1289 1291
+ 54 797
+ 1293 1174
+ 797 1173
= 1295 797
+ 815 1178
= 1297 815
+ 54 815
+ 1299 1181
= 1300 820
imp 1298 1301
imp 810 1302
+ 824 631
+ 1304 1186
= 1305 8
+ 54 1304
+ 1307 1189
= 1308 833
imp 1306 1309
imp 810 1310
all 1311
+ 839 631
+ 1313 1195
= 1314 8
+ 54 1313
+ 1316 1198
= 1317 372
imp 1315 1318
imp 838 1319
all 1320
all 1321
+ 853 631
+ 1323 113
= 1324 8
+ 54 1323
+ 1326 858
= 1327 372
imp 1325 1328
imp 838 1329
all 1330
all 1331
all 1332
spec 874 797 887
spec 1333 1173 1334
spec 1322 57 1335
spec 1312 797 1336
spec 1303 0 1337
mp 810 1338 893
+ 631 1
= 1340 631
+ 902 1218
= 1342 902
imp 1341 1343
imp 898 1344
= 1340 8
= 1342 833
imp 1346 1347
imp 898 1348
all 1349
= 1342 372
imp 1346 1351
imp 911 1352
all 1353
all 1354
+ 631 113
= 1356 8
+ 902 918
= 1358 372
imp 1357 1359
imp 911 1360
all 1361
all 1362
all 1363
spec 934 631 947
spec 1364 1 1365
spec 1355 57 1366
spec 1350 631 1367
spec 1345 8 1368
mp 898 1369 953
spec 3 631 700
mp 1341 1370 1371
mp 1296 1339 1372
= 787 1293
+ 803 815
= 736 1375
+ 1375 0
= 794 1377
imp 105 1378
imp 1376 1379
= 754 8
+ 754 20
= 1382 11
imp 281 1383
imp 1381 1384
all 1385
= 773 8
+ 773 20
= 1388 11
imp 281 1389
imp 1387 1390
all 1391
all 1392
spec 351 787 700
spec 1393 0 1394
spec 1386 1293 1395
spec 1380 1174 1396
= 736 0
+ 57 742
+ 57 735
= 1400 0
+ 993 802
+ 804 801
= 1403 797
+ 813 812
= 1405 815
+ 1004 817
= 1407 1299
imp 1406 1408
imp 1000 1409
+ 827 825
= 1411 8
+ 1013 830
= 1413 1016
imp 1412 1414
imp 1000 1415
all 1416
+ 842 840
= 1418 8
+ 1025 845
= 1420 372
imp 1419 1421
imp 1021 1422
all 1423
all 1424
spec 1044 801 1054
spec 1425 1 1426
spec 1417 797 1427
spec 1410 0 1428
mp 1000 1429 1059
+ 900 899
= 1431 902
imp 896 1432
imp 810 1433
= 1431 833
imp 906 1435
imp 810 1436
all 1437
= 1431 372
imp 906 1439
imp 838 1440
all 1441
all 1442
spec 1082 57 1083
spec 1443 57 1444
spec 1438 631 1445
spec 1434 8 1446
mp 810 1447 893
mp 896 1448 963
mp 1404 1430 1449
= 742 802
= 1400 1095
imp 992 1452
imp 1094 1453
= 579 0
+ 57 579
= 1456 11
imp 1455 1457
imp 1099 1458
all 1459
spec 1109 742 1110
spec 1460 993 1461
spec 1454 802 1462
mp 1092 1463 1135
mp 1451 1464 1168
subst 1401 1402 1293 1450 1465
spec 353 742 700
subst 1398 1399 1293 1466 1467
mp 1374 1397 1468
mp 1247 1469 1283
subst 795 1294 798 1373 1470
subst 795 798 786 1292 1471
mp 792 793 1472
intro 1473
mp 753 790 1474
= 259 57
imp 1476 95
all 1477
imp 1478 95
= 761 742
imp 1480 95
all 1481
imp 1482 95
imp 178 1483
imp 1479 1484
= 236 57
imp 1486 95
all 1487
imp 1488 95
+ 982 0
= 1490 742
imp 1491 95
all 1492
imp 1493 95
imp 109 1494
imp 1489 1495
all 1496
= 554 113
imp 1498 95
all 1499
imp 1500 95
+ 238 20
+ 1502 0
= 1503 136
imp 1504 95
all 1505
imp 1506 95
imp 109 1507
imp 1501 1508
all 1509
all 1510
spec 145 9 700
spec 1511 57 1512
spec 1497 185 1513
spec 1485 8 1514
mp 724 1515 700
mp 231 1516 700
mp 749 1475 1517
mp 741 743 1518
intro 1519
mp 732 734 1520
mp 109 731 1521
= 259 8
imp 1523 95
all 1524
imp 1525 95
imp 1526 95
imp 1527 510
spec 343 8 700
spec 1528 0 1529
s 1140
+ 1531 0
= 1532 1140
imp 1533 95
all 1534
imp 1535 95
spec 173 5 700
+ 8 160
+ 1538 0
= 1539 1140
imp 1540 95
all 1541
imp 1542 95
= 1532 1538
imp 1544 95
all 1545
imp 1546 95
+ 1 20
s 1548
+ 1549 0
+ 20 258
= 1550 1551
imp 1552 95
all 1553
imp 1554 95
+ 1551 0
= 1556 8
imp 1557 95
all 1558
imp 1559 95
= 1550 8
imp 1561 95
all 1562
imp 1563 95
imp 1560 1564
imp 1555 1565
+ 1 113
s 1567
+ 1568 0
= 1569 20
imp 1570 95
all 1571
imp 1572 95
= 1569 8
imp 1574 95
all 1575
imp 1576 95
imp 109 1577
imp 1573 1578
all 1579
+ 0 9
s 5
spec 126 1582 700
spec 1580 1581 1583
spec 1566 5 1584
+ 1582 8
= 1586 1581
spec 1545 8 700
+ 1531 20
= 1589 0
+ 61 801
= 0 1538
= 1538 0
+ 1174 802
+ 1173 801
= 1595 801
+ 1178 812
= 1597 812
+ 1181 817
+ 61 812
= 1599 1600
imp 1598 1601
imp 898 1602
+ 1186 825
= 1604 8
+ 1189 830
= 1606 833
imp 1605 1607
imp 898 1608
all 1609
+ 1195 840
= 1611 8
+ 1198 845
= 1613 372
imp 1612 1614
imp 911 1615
all 1616
all 1617
+ 1033 1
+ 1619 113
= 1620 8
+ 61 1619
+ 1622 918
= 1623 372
imp 1621 1624
imp 911 1625
all 1626
all 1627
all 1628
spec 934 1173 947
spec 1629 801 1630
spec 1618 57 1631
spec 1610 801 1632
spec 1603 0 1633
mp 898 1634 953
+ 1218 899
= 1636 899
imp 810 1637
imp 810 1638
= 809 8
= 1636 833
imp 1640 1641
imp 810 1642
all 1643
= 1636 372
imp 1640 1645
imp 838 1646
all 1647
all 1648
= 1567 8
+ 1218 858
= 1651 372
imp 1650 1652
imp 838 1653
all 1654
all 1655
all 1656
spec 874 1 887
spec 1657 57 1658
spec 1649 57 1659
spec 1644 57 1660
spec 1639 8 1661
mp 810 1662 893
mp 810 1663 893
mp 1596 1635 1664
= 8 1255
+ 1255 0
= 1538 1667
imp 976 1668
imp 1666 1669
= 258 0
= 1551 11
imp 1671 1672
imp 40 1673
all 1674
spec 351 0 700
spec 350 9 1676
spec 1675 1174 1677
spec 1670 802 1678
mp 1247 1679 1283
mp 967 1680 1170
subst 1593 1594 1591 1665 1681
refl 1581
law 1683
subst 1592 1581 1591 1682 1684
+ 805 995
+ 818 1005
= 1687 1600
imp 1003 1688
imp 898 1689
+ 831 1014
= 1691 833
imp 1012 1692
imp 898 1693
all 1694
+ 846 1026
= 1696 372
imp 1024 1697
imp 911 1698
all 1699
all 1700
+ 61 1034
+ 1702 918
= 1703 372
imp 1036 1704
imp 911 1705
all 1706
all 1707
all 1708
spec 934 804 947
spec 1709 994 1710
spec 1701 57 1711
spec 1695 801 1712
spec 1690 0 1713
mp 898 1714 953
mp 998 1715 1089
= 1582 805
+ 796 813
= 1531 1718
+ 1718 0
= 1589 1720
imp 281 1721
imp 1719 1722
= 1549 8
+ 1549 113
= 1725 11
imp 1100 1726
imp 1724 1727
all 1728
= 1568 8
+ 1568 20
= 1731 11
imp 281 1732
imp 1730 1733
all 1734
all 1735
spec 351 1582 700
spec 1736 8 1737
spec 1729 805 1738
spec 1723 995 1739
= 1531 0
+ 57 5
+ 57 1140
= 1743 0
= 5 1174
= 1140 0
= 1743 1095
imp 1746 1747
imp 1094 1748
= 1548 0
+ 57 1548
= 1751 11
imp 1750 1752
imp 1099 1753
all 1754
spec 1109 5 1110
spec 1755 993 1756
spec 1749 1174 1757
mp 1092 1758 1135
+ 54 1173
+ 1760 1174
+ 1173 1173
= 1762 1173
+ 1178 1178
= 1764 1178
+ 54 1178
+ 1766 1181
= 1767 1181
imp 1765 1768
imp 810 1769
+ 1186 1186
= 1771 8
+ 54 1186
+ 1773 1189
= 1774 833
imp 1772 1775
imp 810 1776
all 1777
+ 1195 1195
= 1779 8
+ 54 1195
+ 1781 1198
= 1782 372
imp 1780 1783
imp 838 1784
all 1785
all 1786
+ 54 1619
+ 1788 858
= 1789 372
imp 1621 1790
imp 838 1791
all 1792
all 1793
all 1794
spec 874 1173 887
spec 1795 1173 1796
spec 1787 57 1797
spec 1778 1173 1798
spec 1770 0 1799
mp 810 1800 893
+ 1218 1218
= 1802 1218
imp 1000 1803
imp 1000 1804
= 999 8
= 1802 1016
imp 1806 1807
imp 1000 1808
all 1809
= 1802 372
imp 1806 1811
imp 1021 1812
all 1813
all 1814
+ 1218 918
= 1816 372
imp 1650 1817
imp 1021 1818
all 1819
all 1820
all 1821
spec 1052 1 1053
spec 1822 1 1823
spec 1815 1 1824
spec 1810 1 1825
spec 1805 8 1826
mp 1000 1827 1059
mp 1000 1828 1059
mp 1763 1801 1829
= 1 1760
+ 803 1178
= 1 1832
+ 1832 0
= 1140 1834
imp 105 1835
imp 1833 1836
= 1 8
= 1548 11
imp 281 1839
imp 1838 1840
all 1841
all 1842
spec 351 1 700
spec 1843 0 1844
spec 1842 1760 1845
spec 1837 1174 1846
= 1 1173
= 1 0
= 1 1116
imp 1849 1850
spec 359 1 1119
spec 1851 1173 1852
= 1 1
= 1 356
imp 1849 1855
spec 1128 1 1129
spec 1856 1 1857
refl 1
law 1859
mp 1854 1858 1860
mp 1848 1853 1861
mp 1831 1847 1862
mp 1247 1863 1283
subst 1746 1761 1174 1830 1864
mp 1745 1759 1865
subst 1744 1175 805 1246 1866
spec 353 5 700
subst 1741 1742 805 1867 1868
mp 1717 1740 1869
mp 1091 1870 1166
subst 1590 1686 1591 1716 1871
subst 1590 1591 1581 1685 1872
mp 1587 1588 1873
intro 1874
mp 1547 1585 1875
= 28 1
imp 1877 95
all 1878
imp 1879 95
= 1556 1140
imp 1881 95
all 1882
imp 1883 95
imp 1526 1884
imp 1880 1885
+ 345 0
= 1887 1140
imp 1888 95
all 1889
imp 1890 95
imp 109 1891
imp 675 1892
all 1893
spec 145 0 700
spec 144 1 1895
spec 1894 9 1896
spec 1886 0 1897
mp 711 1898 700
mp 178 1899 700
mp 1543 1876 1900
mp 1536 1537 1901
intro 1902
mp 341 1530 1903
mp 196 1522 1904
intro 1905
intro 1906
gen 1907
gen 1908
spec 727 538 1909
spec 720 546 1910
mp 653 1911 700
mp 706 1912 700
mp 707 700 1913
intro 1914
dne 1915
intro 1916
imp 225 95
= 10 57
imp 1919 95
all 1920
imp 1921 95
imp 1918 1922
spec 233 57 700
spec 1923 538 1924
mp 698 1925 700
mp 706 1917 1926
mp 699 700 1927
intro 1928
+ 546 362
= 1930 533
= 772 565
= 546 57
= 237 0
= 237 128
imp 1934 1935
imp 1933 1936
imp 610 1937
imp 1932 1938
imp 1931 1939
+ 538 546
v n11
= 1941 1942
= 742 533
+ 1942 0
+ 546 533
= 1945 1946
= 538 57
= 362 0
imp 1949 637
imp 1948 1950
imp 1947 1951
imp 1944 1952
imp 1943 1953
all 1954
+ 565 538
v n12
= 1956 1957
= 742 1942
+ 1957 0
+ 538 1942
= 1960 1961
= 565 57
imp 281 40
imp 1963 1964
imp 1962 1965
imp 1959 1966
imp 1958 1967
all 1968
all 1969
+ 533 113
v n13
= 1971 1972
= 742 1957
+ 1972 0
+ 113 1957
= 1975 1976
= 533 57
imp 1978 1964
imp 1977 1979
imp 1974 1980
imp 1973 1981
all 1982
all 1983
all 1984
v n14
= 365 1986
= 742 1972
+ 1986 0
+ 113 1972
= 1989 1990
= 128 57
imp 1992 1964
imp 1991 1993
imp 1988 1994
imp 1987 1995
all 1996
all 1997
all 1998
all 1999
v n15
= 365 2001
= 742 237
+ 2001 0
+ 113 237
= 2004 2005
imp 2006 1993
imp 2003 2007
imp 2002 2008
all 2009
all 2010
all 2011
all 2012
all 2013
= 365 362
= 658 2005
imp 2016 1993
imp 2003 2017
imp 2015 2018
all 2019
all 2020
all 2021
all 2022
all 2023
all 2024
= 129 8
imp 2026 95
all 2027
imp 2028 95
= 11 128
imp 2030 95
all 2031
imp 2032 95
imp 2033 1100
imp 2029 2034
spec 206 20 700
spec 2035 8 2036
imp 303 95
spec 1528 20 1529
+ 546 735
+ 128 362
+ 2040 2041
+ 2042 237
+ 2043 8
+ 2044 113
s 2045
+ 2046 0
= 2047 2045
imp 2048 95
all 2049
imp 2050 95
+ 362 742
+ 2052 2005
+ 2053 128
+ 2054 0
+ 2055 20
spec 173 2056 700
+ 237 128
+ 2058 362
+ 546 8
+ 2059 2060
+ 2061 57
+ 2062 113
+ 2063 160
+ 2064 0
= 2065 2045
imp 2066 95
all 2067
imp 2068 95
= 2047 2064
imp 2070 95
all 2071
imp 2072 95
+ 538 579
+ 237 546
+ 2074 2075
+ 2076 362
+ 2077 20
+ 2078 128
s 2079
+ 2080 0
+ 363 546
+ 538 20
+ 2082 2083
+ 2084 57
+ 2085 128
+ 2086 258
= 2081 2087
imp 2088 95
all 2089
imp 2090 95
+ 2087 0
= 2092 8
imp 2093 95
all 2094
imp 2095 95
= 2081 8
imp 2097 95
all 2098
imp 2099 95
imp 2096 2100
imp 2091 2101
+ 565 772
+ 362 538
+ 2103 2104
+ 2105 546
+ 2106 113
+ 2107 237
s 2108
+ 2109 0
= 2110 20
imp 2111 95
all 2112
imp 2113 95
= 2110 8
imp 2115 95
all 2116
imp 2117 95
imp 109 2118
imp 2114 2119
all 2120
+ 365 237
+ 2122 658
+ 2123 57
+ 2124 20
+ 2125 9
s 2056
spec 126 2127 700
spec 2121 2126 2128
spec 2102 2056 2129
+ 2127 1
= 2131 2126
spec 2071 1 700
+ 2046 1
= 2134 0
* 57 362
+ 2136 631
+ 853 2137
+ 839 2138
+ 824 2139
+ 811 2140
+ 796 2141
+ 61 2142
= 0 2064
= 2064 0
+ 2136 57
+ 853 2146
+ 839 2147
+ 824 2148
+ 811 2149
+ 803 2150
+ 61 2151
* 1 362
+ 2153 57
+ 1033 2154
+ 841 2155
+ 826 2156
+ 355 2157
+ 796 2158
+ 54 2159
+ 2152 2160
+ 2151 2159
= 2162 2142
* 57 546
+ 2164 57
+ 2136 2165
+ 853 2166
+ 839 2167
+ 824 2168
+ 355 2169
* 1 546
+ 2171 57
+ 2153 2172
+ 1033 2173
+ 841 2174
+ 826 2175
+ 811 2176
+ 2170 2177
+ 2164 631
+ 2136 2179
+ 853 2180
+ 839 2181
+ 824 2182
+ 811 2183
= 2178 2184
+ 61 2170
+ 54 2177
+ 2186 2187
+ 61 2184
= 2188 2189
imp 2185 2190
imp 898 2191
* 57 538
+ 2193 57
+ 2164 2194
+ 2136 2195
+ 853 2196
+ 839 2197
+ 826 2198
* 1 538
+ 2200 57
+ 2171 2201
+ 2153 2202
+ 1033 2203
+ 841 2204
+ 824 2205
+ 2199 2206
= 2207 8
+ 61 2199
+ 54 2206
+ 2209 2210
= 2211 833
imp 2208 2212
imp 898 2213
all 2214
* 57 565
+ 2216 57
+ 2193 2217
+ 2164 2218
+ 2136 2219
+ 853 2220
+ 841 2221
* 1 565
+ 2223 57
+ 2200 2224
+ 2171 2225
+ 2153 2226
+ 1033 2227
+ 839 2228
+ 2222 2229
= 2230 8
+ 61 2222
+ 54 2229
+ 2232 2233
= 2234 372
imp 2231 2235
imp 911 2236
all 2237
all 2238
* 57 533
+ 2240 57
+ 2216 2241
+ 2193 2242
+ 2164 2243
+ 2136 2244
+ 1033 2245
+ 2246 113
= 2247 8
+ 61 2246
+ 2249 918
= 2250 372
imp 2248 2251
imp 911 2252
all 2253
all 2254
all 2255
spec 934 2151 947
spec 2256 2159 2257
spec 2239 57 2258
spec 2215 2142 2259
spec 2192 0 2260
mp 898 2261 953
+ 2150 2158
= 2263 2141
+ 2169 2176
= 2265 2183
+ 54 2169
+ 61 2176
+ 2267 2268
+ 61 2183
= 2269 2270
imp 2266 2271
imp 810 2272
+ 2198 2205
= 2274 8
+ 54 2198
+ 61 2205
+ 2276 2277
= 2278 833
imp 2275 2279
imp 810 2280
all 2281
+ 2221 2228
= 2283 8
+ 54 2221
+ 61 2228
+ 2285 2286
= 2287 372
imp 2284 2288
imp 838 2289
all 2290
all 2291
+ 2245 113
= 2293 8
+ 54 2245
+ 2295 858
= 2296 372
imp 2294 2297
imp 838 2298
all 2299
all 2300
all 2301
spec 874 2150 887
spec 2302 2158 2303
spec 2292 57 2304
spec 2282 2141 2305
spec 2273 8 2306
mp 810 2307 893
+ 2149 2157
= 2309 2140
+ 2168 2175
= 2311 2182
+ 61 2168
+ 54 2175
+ 2313 2314
+ 61 2182
= 2315 2316
imp 2312 2317
imp 898 2318
+ 2197 2204
= 2320 8
+ 61 2197
+ 54 2204
+ 2322 2323
= 2324 833
imp 2321 2325
imp 898 2326
all 2327
+ 2220 2227
= 2329 8
+ 61 2220
+ 54 2227
+ 2331 2332
= 2333 372
imp 2330 2334
imp 911 2335
all 2336
all 2337
+ 2244 113
= 2339 8
+ 61 2244
+ 2341 918
= 2342 372
imp 2340 2343
imp 911 2344
all 2345
all 2346
all 2347
spec 934 2149 947
spec 2348 2157 2349
spec 2338 57 2350
spec 2328 2140 2351
spec 2319 20 2352
mp 898 2353 953
+ 2148 2156
= 2355 2139
+ 2167 2174
= 2357 2181
+ 61 2167
+ 54 2174
+ 2359 2360
+ 61 2181
= 2361 2362
imp 2358 2363
imp 898 2364
+ 2196 2203
= 2366 8
+ 61 2196
+ 54 2203
+ 2368 2369
= 2370 833
imp 2367 2371
imp 898 2372
all 2373
+ 2219 2226
= 2375 8
+ 61 2219
+ 54 2226
+ 2377 2378
= 2379 372
imp 2376 2380
imp 911 2381
all 2382
all 2383
+ 2243 113
= 2385 8
+ 61 2243
+ 2387 918
= 2388 372
imp 2386 2389
imp 911 2390
all 2391
all 2392
all 2393
spec 934 2148 947
spec 2394 2156 2395
spec 2384 57 2396
spec 2374 2139 2397
spec 2365 113 2398
mp 898 2399 953
+ 2147 2155
= 2401 2138
+ 2166 2173
= 2403 2180
+ 61 2166
+ 54 2173
+ 2405 2406
+ 61 2180
= 2407 2408
imp 2404 2409
imp 898 2410
+ 2195 2202
= 2412 8
+ 61 2195
+ 54 2202
+ 2414 2415
= 2416 833
imp 2413 2417
imp 898 2418
all 2419
+ 2218 2225
= 2421 8
+ 61 2218
+ 54 2225
+ 2423 2424
= 2425 372
imp 2422 2426
imp 911 2427
all 2428
all 2429
+ 2242 113
= 2431 8
+ 61 2242
+ 2433 918
= 2434 372
imp 2432 2435
imp 911 2436
all 2437
all 2438
all 2439
spec 934 2147 947
spec 2440 2155 2441
spec 2430 57 2442
spec 2420 2138 2443
spec 2411 128 2444
mp 898 2445 953
+ 2146 2154
= 2447 2137
+ 2165 2172
= 2449 2179
+ 61 2165
+ 54 2172
+ 2451 2452
+ 61 2179
= 2453 2454
imp 2450 2455
imp 898 2456
+ 2194 2201
= 2458 8
+ 61 2194
+ 54 2201
+ 2460 2461
= 2462 833
imp 2459 2463
imp 898 2464
all 2465
+ 2217 2224
= 2467 8
+ 61 2217
+ 54 2224
+ 2469 2470
= 2471 372
imp 2468 2472
imp 911 2473
all 2474
all 2475
+ 2241 113
= 2477 8
+ 61 2241
+ 2479 918
= 2480 372
imp 2478 2481
imp 911 2482
all 2483
all 2484
all 2485
spec 934 2146 947
spec 2486 2154 2487
spec 2476 57 2488
spec 2466 2137 2489
spec 2457 237 2490
mp 898 2491 953
spec 905 362 951
mp 898 2493 953
mp 896 2494 963
mp 2448 2492 2495
mp 2402 2446 2496
mp 2356 2400 2497
mp 2310 2354 2498
mp 2264 2308 2499
mp 2163 2262 2500
= 9 2160
= 2125 2152
+ 796 2170
= 2063 2504
+ 2504 0
= 2064 2506
imp 976 2507
imp 2505 2508
= 2086 8
= 2087 11
imp 1671 2511
imp 2510 2512
all 2513
+ 1930 538
+ 565 113
+ 2515 2516
+ 2517 57
+ 2518 237
= 2519 8
+ 2519 20
= 2521 11
imp 281 2522
imp 2520 2523
all 2524
all 2525
spec 351 2125 700
spec 2526 9 2527
spec 2514 2152 2528
spec 2509 2160 2529
= 2063 0
+ 355 2149
+ 803 2532
+ 61 2533
+ 2153 1
+ 1033 2535
+ 841 2536
+ 826 2537
+ 811 2538
+ 803 2539
+ 54 2540
+ 2534 2541
+ 2533 2540
= 2543 2151
+ 826 2168
+ 355 2545
+ 2171 1
+ 2153 2547
+ 1033 2548
+ 841 2549
+ 824 2550
+ 355 2551
+ 2546 2552
= 2553 2170
+ 61 2546
+ 54 2552
+ 2555 2556
= 2557 2186
imp 2554 2558
imp 898 2559
+ 841 2197
+ 826 2561
+ 2200 1
+ 2171 2563
+ 2153 2564
+ 1033 2565
+ 839 2566
+ 826 2567
+ 2562 2568
= 2569 8
+ 61 2562
+ 54 2568
+ 2571 2572
= 2573 833
imp 2570 2574
imp 898 2575
all 2576
+ 1033 2220
+ 841 2578
+ 2223 1
+ 2200 2580
+ 2171 2581
+ 2153 2582
+ 853 2583
+ 841 2584
+ 2579 2585
= 2586 8
+ 61 2579
+ 54 2585
+ 2588 2589
= 2590 372
imp 2587 2591
imp 911 2592
all 2593
all 2594
+ 2153 2244
+ 1033 2596
+ 2597 113
= 2598 8
+ 61 2597
+ 2600 918
= 2601 372
imp 2599 2602
imp 911 2603
all 2604
all 2605
all 2606
spec 934 2533 947
spec 2607 2540 2608
spec 2595 57 2609
spec 2577 2151 2610
spec 2560 0 2611
mp 898 2612 953
+ 2532 2539
= 2614 2150
+ 2545 2551
= 2616 2169
+ 54 2545
+ 54 2551
+ 2618 2619
= 2620 2267
imp 2617 2621
imp 1000 2622
+ 2561 2567
= 2624 8
+ 54 2561
+ 54 2567
+ 2626 2627
= 2628 1016
imp 2625 2629
imp 1000 2630
all 2631
+ 2578 2584
= 2633 8
+ 54 2578
+ 54 2584
+ 2635 2636
= 2637 372
imp 2634 2638
imp 1021 2639
all 2640
all 2641
+ 2596 113
= 2643 8
+ 54 2596
+ 2645 918
= 2646 372
imp 2644 2647
imp 1021 2648
all 2649
all 2650
all 2651
spec 1052 2532 1053
spec 2652 2539 2653
spec 2642 1 2654
spec 2632 2150 2655
spec 2623 8 2656
mp 1000 2657 1059
+ 2149 2538
= 2659 2149
+ 2168 2550
= 2661 2168
+ 54 2168
+ 61 2550
+ 2663 2664
= 2665 2313
imp 2662 2666
imp 810 2667
+ 2197 2566
= 2669 8
+ 54 2197
+ 61 2566
+ 2671 2672
= 2673 833
imp 2670 2674
imp 810 2675
all 2676
+ 2220 2583
= 2678 8
+ 54 2220
+ 61 2583
+ 2680 2681
= 2682 372
imp 2679 2683
imp 838 2684
all 2685
all 2686
+ 54 2244
+ 2688 858
= 2689 372
imp 2340 2690
imp 838 2691
all 2692
all 2693
all 2694
spec 874 2149 887
spec 2695 2538 2696
spec 2687 57 2697
spec 2677 2149 2698
spec 2668 20 2699
mp 810 2700 893
+ 2148 2537
= 2702 2148
+ 2167 2549
= 2704 2167
+ 54 2549
+ 2359 2706
= 2707 2359
imp 2705 2708
imp 898 2709
+ 2196 2565
= 2711 8
+ 54 2565
+ 2368 2713
= 2714 833
imp 2712 2715
imp 898 2716
all 2717
+ 2219 2582
= 2719 8
+ 54 2582
+ 2377 2721
= 2722 372
imp 2720 2723
imp 911 2724
all 2725
all 2726
spec 2394 2537 2395
spec 2727 57 2728
spec 2718 2148 2729
spec 2710 113 2730
mp 898 2731 953
+ 2147 2536
= 2733 2147
+ 2166 2548
= 2735 2166
+ 54 2548
+ 2405 2737
= 2738 2405
imp 2736 2739
imp 898 2740
+ 2195 2564
= 2742 8
+ 54 2564
+ 2414 2744
= 2745 833
imp 2743 2746
imp 898 2747
all 2748
+ 2218 2581
= 2750 8
+ 54 2581
+ 2423 2752
= 2753 372
imp 2751 2754
imp 911 2755
all 2756
all 2757
spec 2440 2536 2441
spec 2758 57 2759
spec 2749 2147 2760
spec 2741 128 2761
mp 898 2762 953
+ 2146 2535
= 2764 2146
+ 2165 2547
= 2766 2165
+ 54 2547
+ 2451 2768
= 2769 2451
imp 2767 2770
imp 898 2771
+ 2194 2563
= 2773 8
+ 54 2563
+ 2460 2775
= 2776 833
imp 2774 2777
imp 898 2778
all 2779
+ 2217 2580
= 2781 8
+ 54 2580
+ 2469 2783
= 2784 372
imp 2782 2785
imp 911 2786
all 2787
all 2788
spec 2486 2535 2487
spec 2789 57 2790
spec 2780 2146 2791
spec 2772 237 2792
mp 898 2793 953
+ 899 1218
= 2795 899
imp 898 2796
imp 898 2797
= 2795 833
imp 1066 2799
imp 898 2800
all 2801
= 2795 372
imp 1066 2803
imp 911 2804
all 2805
all 2806
spec 925 1 948
spec 2807 57 2808
spec 2802 57 2809
spec 2798 362 2810
mp 898 2811 953
mp 898 2812 953
mp 2765 2794 2813
mp 2734 2763 2814
mp 2703 2732 2815
mp 2660 2701 2816
mp 2615 2658 2817
mp 2544 2613 2818
= 20 2541
= 2124 2534
+ 796 2546
= 2062 2822
+ 2822 0
= 2063 2824
imp 1100 2825
imp 2823 2826
= 2085 8
= 2086 11
imp 646 2829
imp 2828 2830
all 2831
= 2518 8
+ 2518 20
= 2834 11
imp 281 2835
imp 2833 2836
all 2837
all 2838
spec 351 2124 700
spec 2839 20 2840
spec 2832 2534 2841
spec 2827 2541 2842
= 2062 0
+ 2136 1
+ 853 2845
+ 839 2846
+ 824 2847
+ 355 2848
+ 803 2849
+ 61 2850
+ 803 2158
+ 54 2852
+ 2851 2853
+ 2850 2852
= 2855 2533
+ 2164 1
+ 2136 2857
+ 853 2858
+ 839 2859
+ 826 2860
+ 355 2861
+ 355 2176
+ 2862 2863
= 2864 2546
+ 61 2862
+ 54 2863
+ 2866 2867
= 2868 2555
imp 2865 2869
imp 898 2870
+ 2193 1
+ 2164 2872
+ 2136 2873
+ 853 2874
+ 841 2875
+ 826 2876
+ 826 2205
+ 2877 2878
= 2879 8
+ 61 2877
+ 54 2878
+ 2881 2882
= 2883 833
imp 2880 2884
imp 898 2885
all 2886
+ 2216 1
+ 2193 2888
+ 2164 2889
+ 2136 2890
+ 1033 2891
+ 841 2892
+ 841 2228
+ 2893 2894
= 2895 8
+ 61 2893
+ 54 2894
+ 2897 2898
= 2899 372
imp 2896 2900
imp 911 2901
all 2902
all 2903
+ 2240 1
+ 2216 2905
+ 2193 2906
+ 2164 2907
+ 2153 2908
+ 1033 2909
+ 2910 113
= 2911 8
+ 61 2910
+ 2913 918
= 2914 372
imp 2912 2915
imp 911 2916
all 2917
all 2918
all 2919
spec 934 2850 947
spec 2920 2852 2921
spec 2904 57 2922
spec 2887 2533 2923
spec 2871 0 2924
mp 898 2925 953
+ 2849 2158
= 2927 2532
+ 2861 2176
= 2929 2545
+ 54 2861
+ 54 2176
+ 2931 2932
= 2933 2618
imp 2930 2934
imp 1000 2935
+ 2876 2205
= 2937 8
+ 54 2876
+ 54 2205
+ 2939 2940
= 2941 1016
imp 2938 2942
imp 1000 2943
all 2944
+ 2892 2228
= 2946 8
+ 54 2892
+ 54 2228
+ 2948 2949
= 2950 372
imp 2947 2951
imp 1021 2952
all 2953
all 2954
+ 2909 113
= 2956 8
+ 54 2909
+ 2958 918
= 2959 372
imp 2957 2960
imp 1021 2961
all 2962
all 2963
all 2964
spec 1052 2849 1053
spec 2965 2158 2966
spec 2955 1 2967
spec 2945 2532 2968
spec 2936 8 2969
mp 1000 2970 1059
+ 2848 2157
= 2972 2149
+ 2860 2175
= 2974 2168
+ 54 2860
+ 2976 2314
= 2977 2663
imp 2975 2978
imp 1000 2979
+ 2875 2204
= 2981 8
+ 54 2875
+ 2983 2323
= 2984 1016
imp 2982 2985
imp 1000 2986
all 2987
+ 2891 2227
= 2989 8
+ 54 2891
+ 2991 2332
= 2992 372
imp 2990 2993
imp 1021 2994
all 2995
all 2996
+ 2908 113
= 2998 8
+ 54 2908
+ 3000 918
= 3001 372
imp 2999 3002
imp 1021 3003
all 3004
all 3005
all 3006
spec 1052 2848 1053
spec 3007 2157 3008
spec 2997 1 3009
spec 2988 2149 3010
spec 2980 20 3011
mp 1000 3012 1059
+ 2847 2156
= 3014 2148
+ 2859 2174
= 3016 2167
+ 61 2859
+ 3018 2360
= 3019 2359
imp 3017 3020
imp 898 3021
+ 2874 2203
= 3023 8
+ 61 2874
+ 3025 2369
= 3026 833
imp 3024 3027
imp 898 3028
all 3029
+ 2890 2226
= 3031 8
+ 61 2890
+ 3033 2378
= 3034 372
imp 3032 3035
imp 911 3036
all 3037
all 3038
+ 2907 113
= 3040 8
+ 61 2907
+ 3042 918
= 3043 372
imp 3041 3044
imp 911 3045
all 3046
all 3047
all 3048
spec 934 2847 947
spec 3049 2156 3050
spec 3039 57 3051
spec 3030 2148 3052
spec 3022 113 3053
mp 898 3054 953
+ 2846 2155
= 3056 2147
+ 2858 2173
= 3058 2166
+ 61 2858
+ 3060 2406
= 3061 2405
imp 3059 3062
imp 898 3063
+ 2873 2202
= 3065 8
+ 61 2873
+ 3067 2415
= 3068 833
imp 3066 3069
imp 898 3070
all 3071
+ 2889 2225
= 3073 8
+ 61 2889
+ 3075 2424
= 3076 372
imp 3074 3077
imp 911 3078
all 3079
all 3080
+ 2906 113
= 3082 8
+ 61 2906
+ 3084 918
= 3085 372
imp 3083 3086
imp 911 3087
all 3088
all 3089
all 3090
spec 934 2846 947
spec 3091 2155 3092
spec 3081 57 3093
spec 3072 2147 3094
spec 3064 128 3095
mp 898 3096 953
+ 2845 2154
= 3098 2146
+ 2857 2172
= 3100 2165
+ 61 2857
+ 3102 2452
= 3103 2451
imp 3101 3104
imp 898 3105
+ 2872 2201
= 3107 8
+ 61 2872
+ 3109 2461
= 3110 833
imp 3108 3111
imp 898 3112
all 3113
+ 2888 2224
= 3115 8
+ 61 2888
+ 3117 2470
= 3118 372
imp 3116 3119
imp 911 3120
all 3121
all 3122
+ 2905 113
= 3124 8
+ 61 2905
+ 3126 918
= 3127 372
imp 3125 3128
imp 911 3129
all 3130
all 3131
all 3132
spec 934 2845 947
spec 3133 2154 3134
spec 3123 57 3135
spec 3114 2146 3136
spec 3106 237 3137
mp 898 3138 953
+ 1061 900
= 3140 899
imp 810 3141
imp 898 3142
= 3140 833
imp 1640 3144
imp 898 3145
all 3146
= 3140 372
imp 1640 3148
imp 911 3149
all 3150
all 3151
+ 1061 918
= 3153 372
imp 1650 3154
imp 911 3155
all 3156
all 3157
all 3158
spec 934 1 947
spec 3159 57 3160
spec 3152 57 3161
spec 3147 57 3162
spec 3143 362 3163
mp 898 3164 953
mp 810 3165 893
mp 3099 3139 3166
mp 3057 3097 3167
mp 3015 3055 3168
mp 2973 3013 3169
mp 2928 2971 3170
mp 2856 2926 3171
= 57 2853
= 2123 2851
+ 796 2862
= 2061 3175
+ 3175 0
= 2062 3177
imp 1115 3178
imp 3176 3179
= 2084 8
= 2085 11
imp 1115 3182
imp 3181 3183
all 3184
= 2517 8
+ 2517 20
= 3187 11
imp 281 3188
imp 3186 3189
all 3190
all 3191
spec 351 2123 700
spec 3192 57 3193
spec 3185 2851 3194
spec 3180 2853 3195
= 2061 0
+ 853 2535
+ 839 3198
+ 824 3199
+ 355 3200
+ 803 3201
+ 54 3202
+ 1033 2845
+ 841 3204
+ 826 3205
+ 355 3206
+ 803 3207
+ 61 3208
+ 3203 3209
+ 3202 3208
= 3211 2850
+ 2136 2547
+ 853 3213
+ 839 3214
+ 826 3215
+ 355 3216
+ 2153 2857
+ 1033 3218
+ 841 3219
+ 826 3220
+ 355 3221
+ 3217 3222
= 3223 2862
+ 54 3217
+ 61 3222
+ 3225 3226
= 3227 2866
imp 3224 3228
imp 810 3229
+ 2164 2563
+ 2136 3231
+ 853 3232
+ 841 3233
+ 826 3234
+ 2171 2872
+ 2153 3236
+ 1033 3237
+ 841 3238
+ 826 3239
+ 3235 3240
= 3241 8
+ 54 3235
+ 61 3240
+ 3243 3244
= 3245 833
imp 3242 3246
imp 810 3247
all 3248
+ 2193 2580
+ 2164 3250
+ 2136 3251
+ 1033 3252
+ 841 3253
+ 2200 2888
+ 2171 3255
+ 2153 3256
+ 1033 3257
+ 841 3258
+ 3254 3259
= 3260 8
+ 54 3254
+ 61 3259
+ 3262 3263
= 3264 372
imp 3261 3265
imp 838 3266
all 3267
all 3268
* 1 533
+ 3270 1
+ 2216 3271
+ 2193 3272
+ 2164 3273
+ 2153 3274
+ 1033 3275
+ 3276 113
= 3277 8
+ 54 3276
+ 3279 858
= 3280 372
imp 3278 3281
imp 838 3282
all 3283
all 3284
all 3285
spec 874 3202 887
spec 3286 3208 3287
spec 3269 57 3288
spec 3249 2850 3289
spec 3230 0 3290
mp 810 3291 893
+ 3201 3207
= 3293 2849
+ 3216 3221
= 3295 2861
+ 54 3216
+ 54 3221
+ 3297 3298
= 3299 2931
imp 3296 3300
imp 1000 3301
+ 3234 3239
= 3303 8
+ 54 3234
+ 54 3239
+ 3305 3306
= 3307 1016
imp 3304 3308
imp 1000 3309
all 3310
+ 3253 3258
= 3312 8
+ 54 3253
+ 54 3258
+ 3314 3315
= 3316 372
imp 3313 3317
imp 1021 3318
all 3319
all 3320
+ 3275 113
= 3322 8
+ 54 3275
+ 3324 918
= 3325 372
imp 3323 3326
imp 1021 3327
all 3328
all 3329
all 3330
spec 1052 3201 1053
spec 3331 3207 3332
spec 3321 1 3333
spec 3311 2849 3334
spec 3302 8 3335
mp 1000 3336 1059
+ 3200 3206
= 3338 2848
+ 3215 3220
= 3340 2860
+ 54 3215
+ 54 3220
+ 3342 3343
= 3344 2976
imp 3341 3345
imp 1000 3346
+ 3233 3238
= 3348 8
+ 54 3233
+ 54 3238
+ 3350 3351
= 3352 1016
imp 3349 3353
imp 1000 3354
all 3355
+ 3252 3257
= 3357 8
+ 54 3252
+ 54 3257
+ 3359 3360
= 3361 372
imp 3358 3362
imp 1021 3363
all 3364
all 3365
+ 3274 113
= 3367 8
+ 54 3274
+ 3369 918
= 3370 372
imp 3368 3371
imp 1021 3372
all 3373
all 3374
all 3375
spec 1052 3200 1053
spec 3376 3206 3377
spec 3366 1 3378
spec 3356 2848 3379
spec 3347 20 3380
mp 1000 3381 1059
+ 3199 3205
= 3383 2847
+ 3214 3219
= 3385 2859
+ 61 3214
+ 54 3219
+ 3387 3388
= 3389 3018
imp 3386 3390
imp 898 3391
+ 3232 3237
= 3393 8
+ 61 3232
+ 54 3237
+ 3395 3396
= 3397 833
imp 3394 3398
imp 898 3399
all 3400
+ 3251 3256
= 3402 8
+ 61 3251
+ 54 3256
+ 3404 3405
= 3406 372
imp 3403 3407
imp 911 3408
all 3409
all 3410
+ 3273 113
= 3412 8
+ 61 3273
+ 3414 918
= 3415 372
imp 3413 3416
imp 911 3417
all 3418
all 3419
all 3420
spec 934 3199 947
spec 3421 3205 3422
spec 3411 57 3423
spec 3401 2847 3424
spec 3392 113 3425
mp 898 3426 953
+ 3198 3204
= 3428 2846
+ 3213 3218
= 3430 2858
+ 61 3213
+ 54 3218
+ 3432 3433
= 3434 3060
imp 3431 3435
imp 898 3436
+ 3231 3236
= 3438 8
+ 61 3231
+ 54 3236
+ 3440 3441
= 3442 833
imp 3439 3443
imp 898 3444
all 3445
+ 3250 3255
= 3447 8
+ 61 3250
+ 54 3255
+ 3449 3450
= 3451 372
imp 3448 3452
imp 911 3453
all 3454
all 3455
+ 3272 113
= 3457 8
+ 61 3272
+ 3459 918
= 3460 372
imp 3458 3461
imp 911 3462
all 3463
all 3464
all 3465
spec 934 3198 947
spec 3466 3204 3467
spec 3456 57 3468
spec 3446 2846 3469
spec 3437 128 3470
mp 898 3471 953
+ 2535 2845
= 3473 2845
+ 2547 2857
= 3475 2857
+ 61 2547
+ 54 2857
+ 3477 3478
= 3479 3102
imp 3476 3480
imp 898 3481
+ 2563 2872
= 3483 8
+ 61 2563
+ 54 2872
+ 3485 3486
= 3487 833
imp 3484 3488
imp 898 3489
all 3490
+ 2580 2888
= 3492 8
+ 61 2580
+ 54 2888
+ 3494 3495
= 3496 372
imp 3493 3497
imp 911 3498
all 3499
all 3500
+ 3271 113
= 3502 8
+ 61 3271
+ 3504 918
= 3505 372
imp 3503 3506
imp 911 3507
all 3508
all 3509
all 3510
spec 934 2535 947
spec 3511 2845 3512
spec 3501 57 3513
spec 3491 2845 3514
spec 3482 237 3515
mp 898 3516 953
+ 1218 1061
= 3518 1061
imp 1000 3519
imp 810 3520
= 3518 833
imp 1806 3522
imp 810 3523
all 3524
= 3518 372
imp 1806 3526
imp 838 3527
all 3528
all 3529
spec 1657 1 1658
spec 3530 57 3531
spec 3525 1 3532
spec 3521 362 3533
mp 810 3534 893
mp 1000 3535 1059
mp 3474 3517 3536
mp 3429 3472 3537
mp 3384 3427 3538
mp 3339 3382 3539
mp 3294 3337 3540
mp 3212 3292 3541
= 658 3209
= 2122 3203
+ 803 3217
= 2059 3545
= 2060 0
+ 3545 0
= 2061 3548
imp 3547 3549
imp 3546 3550
= 2082 8
= 2083 0
= 2084 11
imp 3553 3554
imp 3552 3555
all 3556
= 2515 8
+ 2515 20
= 3559 11
imp 281 3560
imp 3558 3561
all 3562
all 3563
spec 351 2122 700
spec 3564 658 3565
spec 3557 3203 3566
spec 3551 3209 3567
= 2059 0
+ 839 2536
+ 824 3570
+ 355 3571
+ 803 3572
+ 54 3573
+ 841 3198
+ 826 3575
+ 355 3576
+ 803 3577
+ 54 3578
+ 3574 3579
+ 3573 3578
= 3581 3202
+ 853 2548
+ 839 3583
+ 826 3584
+ 355 3585
+ 1033 3213
+ 841 3587
+ 826 3588
+ 355 3589
+ 3586 3590
= 3591 3217
+ 54 3586
+ 54 3590
+ 3593 3594
= 3595 3225
imp 3592 3596
imp 1000 3597
+ 2136 2564
+ 853 3599
+ 841 3600
+ 826 3601
+ 2153 3231
+ 1033 3603
+ 841 3604
+ 826 3605
+ 3602 3606
= 3607 8
+ 54 3602
+ 54 3606
+ 3609 3610
= 3611 1016
imp 3608 3612
imp 1000 3613
all 3614
+ 2164 2581
+ 2136 3616
+ 1033 3617
+ 841 3618
+ 2171 3250
+ 2153 3620
+ 1033 3621
+ 841 3622
+ 3619 3623
= 3624 8
+ 54 3619
+ 54 3623
+ 3626 3627
= 3628 372
imp 3625 3629
imp 1021 3630
all 3631
all 3632
+ 2223 3271
+ 2193 3634
+ 2164 3635
+ 2153 3636
+ 1033 3637
+ 3638 113
= 3639 8
+ 54 3638
+ 3641 918
= 3642 372
imp 3640 3643
imp 1021 3644
all 3645
all 3646
all 3647
spec 1052 3573 1053
spec 3648 3578 3649
spec 3633 1 3650
spec 3615 3202 3651
spec 3598 0 3652
mp 1000 3653 1059
+ 3572 3577
= 3655 3201
+ 3585 3589
= 3657 3216
+ 54 3585
+ 54 3589
+ 3659 3660
= 3661 3297
imp 3658 3662
imp 1000 3663
+ 3601 3605
= 3665 8
+ 54 3601
+ 54 3605
+ 3667 3668
= 3669 1016
imp 3666 3670
imp 1000 3671
all 3672
+ 3618 3622
= 3674 8
+ 54 3618
+ 54 3622
+ 3676 3677
= 3678 372
imp 3675 3679
imp 1021 3680
all 3681
all 3682
+ 3637 113
= 3684 8
+ 54 3637
+ 3686 918
= 3687 372
imp 3685 3688
imp 1021 3689
all 3690
all 3691
all 3692
spec 1052 3572 1053
spec 3693 3577 3694
spec 3683 1 3695
spec 3673 3201 3696
spec 3664 8 3697
mp 1000 3698 1059
+ 3571 3576
= 3700 3200
+ 3584 3588
= 3702 3215
+ 54 3584
+ 54 3588
+ 3704 3705
= 3706 3342
imp 3703 3707
imp 1000 3708
+ 3600 3604
= 3710 8
+ 54 3600
+ 54 3604
+ 3712 3713
= 3714 1016
imp 3711 3715
imp 1000 3716
all 3717
+ 3617 3621
= 3719 8
+ 54 3617
+ 54 3621
+ 3721 3722
= 3723 372
imp 3720 3724
imp 1021 3725
all 3726
all 3727
+ 3636 113
= 3729 8
+ 54 3636
+ 3731 918
= 3732 372
imp 3730 3733
imp 1021 3734
all 3735
all 3736
all 3737
spec 1052 3571 1053
spec 3738 3576 3739
spec 3728 1 3740
spec 3718 3200 3741
spec 3709 20 3742
mp 1000 3743 1059
+ 3570 3575
= 3745 3199
+ 3583 3587
= 3747 3214
+ 61 3583
+ 54 3587
+ 3749 3750
= 3751 3387
imp 3748 3752
imp 898 3753
+ 3599 3603
= 3755 8
+ 61 3599
+ 54 3603
+ 3757 3758
= 3759 833
imp 3756 3760
imp 898 3761
all 3762
+ 3616 3620
= 3764 8
+ 61 3616
+ 54 3620
+ 3766 3767
= 3768 372
imp 3765 3769
imp 911 3770
all 3771
all 3772
+ 3635 113
= 3774 8
+ 61 3635
+ 3776 918
= 3777 372
imp 3775 3778
imp 911 3779
all 3780
all 3781
all 3782
spec 934 3570 947
spec 3783 3575 3784
spec 3773 57 3785
spec 3763 3199 3786
spec 3754 113 3787
mp 898 3788 953
+ 2536 3198
= 3790 3198
+ 2548 3213
= 3792 3213
+ 61 2548
+ 54 3213
+ 3794 3795
= 3796 3432
imp 3793 3797
imp 898 3798
+ 2564 3231
= 3800 8
+ 61 2564
+ 54 3231
+ 3802 3803
= 3804 833
imp 3801 3805
imp 898 3806
all 3807
+ 2581 3250
= 3809 8
+ 61 2581
+ 54 3250
+ 3811 3812
= 3813 372
imp 3810 3814
imp 911 3815
all 3816
all 3817
+ 3634 113
= 3819 8
+ 61 3634
+ 3821 918
= 3822 372
imp 3820 3823
imp 911 3824
all 3825
all 3826
all 3827
spec 934 2536 947
spec 3828 3198 3829
spec 3818 57 3830
spec 3808 3198 3831
spec 3799 128 3832
mp 898 3833 953
+ 2535 2535
= 3835 2535
+ 2547 2547
= 3837 2547
+ 2768 3477
= 3839 3477
imp 3838 3840
imp 810 3841
+ 2563 2563
= 3843 8
+ 2775 3485
= 3845 833
imp 3844 3846
imp 810 3847
all 3848
+ 2580 2580
= 3850 8
+ 2783 3494
= 3852 372
imp 3851 3853
imp 838 3854
all 3855
all 3856
+ 54 3271
+ 3858 858
= 3859 372
imp 3503 3860
imp 838 3861
all 3862
all 3863
all 3864
spec 874 2535 887
spec 3865 2535 3866
spec 3857 57 3867
spec 3849 2535 3868
spec 3842 237 3869
mp 810 3870 893
spec 1805 362 1826
mp 1000 3872 1059
mp 1000 3873 1059
mp 3836 3871 3874
mp 3791 3834 3875
mp 3746 3789 3876
mp 3701 3744 3877
mp 3656 3699 3878
mp 3582 3654 3879
= 237 3579
= 365 3574
+ 803 3586
= 2058 3883
+ 3883 0
= 2059 3885
imp 1949 3886
imp 3884 3887
= 363 8
= 546 0
= 2082 11
imp 3890 3891
imp 3889 3892
all 3893
= 1930 8
+ 1930 20
= 3896 11
imp 281 3897
imp 3895 3898
all 3899
all 3900
spec 351 365 700
spec 3901 237 3902
spec 3894 3574 3903
spec 3888 3579 3904
= 2058 0
+ 826 3570
+ 355 3907
+ 803 3908
+ 54 3909
+ 824 2537
+ 355 3911
+ 803 3912
+ 54 3913
+ 3910 3914
+ 3909 3913
= 3916 3573
+ 841 3583
+ 826 3918
+ 355 3919
+ 839 2549
+ 826 3921
+ 355 3922
+ 3920 3923
= 3924 3586
+ 54 3920
+ 54 3923
+ 3926 3927
= 3928 3593
imp 3925 3929
imp 1000 3930
+ 1033 3599
+ 841 3932
+ 826 3933
+ 853 2565
+ 841 3935
+ 826 3936
+ 3934 3937
= 3938 8
+ 54 3934
+ 54 3937
+ 3940 3941
= 3942 1016
imp 3939 3943
imp 1000 3944
all 3945
+ 2153 3616
+ 1033 3947
+ 841 3948
+ 2136 2582
+ 1033 3950
+ 841 3951
+ 3949 3952
= 3953 8
+ 54 3949
+ 54 3952
+ 3955 3956
= 3957 372
imp 3954 3958
imp 1021 3959
all 3960
all 3961
+ 2171 3635
+ 2153 3963
+ 1033 3964
+ 3965 113
= 3966 8
+ 54 3965
+ 3968 918
= 3969 372
imp 3967 3970
imp 1021 3971
all 3972
all 3973
all 3974
spec 1052 3909 1053
spec 3975 3913 3976
spec 3962 1 3977
spec 3946 3573 3978
spec 3931 0 3979
mp 1000 3980 1059
+ 3908 3912
= 3982 3572
+ 3919 3922
= 3984 3585
+ 54 3919
+ 54 3922
+ 3986 3987
= 3988 3659
imp 3985 3989
imp 1000 3990
+ 3933 3936
= 3992 8
+ 54 3933
+ 54 3936
+ 3994 3995
= 3996 1016
imp 3993 3997
imp 1000 3998
all 3999
+ 3948 3951
= 4001 8
+ 54 3948
+ 54 3951
+ 4003 4004
= 4005 372
imp 4002 4006
imp 1021 4007
all 4008
all 4009
+ 3964 113
= 4011 8
+ 54 3964
+ 4013 918
= 4014 372
imp 4012 4015
imp 1021 4016
all 4017
all 4018
all 4019
spec 1052 3908 1053
spec 4020 3912 4021
spec 4010 1 4022
spec 4000 3572 4023
spec 3991 8 4024
mp 1000 4025 1059
+ 3907 3911
= 4027 3571
+ 3918 3921
= 4029 3584
+ 54 3918
+ 54 3921
+ 4031 4032
= 4033 3704
imp 4030 4034
imp 1000 4035
+ 3932 3935
= 4037 8
+ 54 3932
+ 54 3935
+ 4039 4040
= 4041 1016
imp 4038 4042
imp 1000 4043
all 4044
+ 3947 3950
= 4046 8
+ 54 3947
+ 54 3950
+ 4048 4049
= 4050 372
imp 4047 4051
imp 1021 4052
all 4053
all 4054
+ 3963 113
= 4056 8
+ 54 3963
+ 4058 918
= 4059 372
imp 4057 4060
imp 1021 4061
all 4062
all 4063
all 4064
spec 1052 3907 1053
spec 4065 3911 4066
spec 4055 1 4067
spec 4045 3571 4068
spec 4036 20 4069
mp 1000 4070 1059
+ 3570 2537
= 4072 3570
+ 3583 2549
= 4074 3583
+ 54 3583
+ 61 2549
+ 4076 4077
= 4078 3749
imp 4075 4079
imp 810 4080
+ 3599 2565
= 4082 8
+ 54 3599
+ 61 2565
+ 4084 4085
= 4086 833
imp 4083 4087
imp 810 4088
all 4089
+ 3616 2582
= 4091 8
+ 54 3616
+ 61 2582
+ 4093 4094
= 4095 372
imp 4092 4096
imp 838 4097
all 4098
all 4099
+ 54 3635
+ 4101 858
= 4102 372
imp 3775 4103
imp 838 4104
all 4105
all 4106
all 4107
spec 874 3570 887
spec 4108 2537 4109
spec 4100 57 4110
spec 4090 3570 4111
spec 4081 113 4112
mp 810 4113 893
+ 2536 2536
= 4115 2536
+ 2548 2548
= 4117 2548
+ 3794 2737
= 4119 3794
imp 4118 4120
imp 898 4121
+ 2564 2564
= 4123 8
+ 3802 2744
= 4125 833
imp 4124 4126
imp 898 4127
all 4128
+ 2581 2581
= 4130 8
+ 3811 2752
= 4132 372
imp 4131 4133
imp 911 4134
all 4135
all 4136
spec 3828 2536 3829
spec 4137 57 4138
spec 4129 2536 4139
spec 4122 128 4140
mp 898 4141 953
+ 2768 2768
= 4143 2768
imp 3838 4144
imp 1000 4145
+ 2775 2775
= 4147 1016
imp 3844 4148
imp 1000 4149
all 4150
+ 2783 2783
= 4152 372
imp 3851 4153
imp 1021 4154
all 4155
all 4156
+ 3858 918
= 4158 372
imp 3503 4159
imp 1021 4160
all 4161
all 4162
all 4163
spec 1052 2535 1053
spec 4164 2535 4165
spec 4157 1 4166
spec 4151 2535 4167
spec 4146 237 4168
mp 1000 4169 1059
mp 3836 4170 3874
mp 4116 4142 4171
mp 4073 4114 4172
mp 4028 4071 4173
mp 3983 4026 4174
mp 3917 3981 4175
= 113 3914
= 128 3910
+ 803 3920
= 237 4179
+ 4179 0
= 2058 4181
imp 646 4182
imp 4180 4183
= 363 11
imp 1934 4185
imp 637 4186
all 4187
= 546 8
+ 546 20
= 4190 11
imp 281 4191
imp 4189 4192
all 4193
all 4194
spec 351 128 700
spec 4195 113 4196
spec 4188 3910 4197
spec 4184 3914 4198
= 0 4179
= 4179 0
+ 1 128
spec 6 128 700
+ 1 3909
+ 1 3920
= 4205 5
= 3920 0
+ 1 3908
+ 1 3919
= 4209 5
= 3919 0
+ 1 3907
+ 1 3918
= 4213 5
= 3918 0
+ 1 3570
+ 1 3583
= 4217 5
= 3583 0
+ 128 1
add0 128
law 4221
+ 128 2536
+ 237 2548
= 4224 663
= 2548 0
+ 1 2535
+ 1 2547
= 4228 5
= 2547 0
= 2547 2
spec 55 362 700
refl 2535
law 4233
subst 4231 2153 1 4232 4234
subst 4230 999 1 1265 4235
refl 4227
law 4237
subst 4229 2535 1 4236 4238
+ 0 2547
= 2548 4240
spec 55 237 700
refl 2536
law 4243
subst 4241 1033 1 4242 4244
subst 4226 4227 999 4239 4245
subst 4226 999 1 1265 4246
refl 4223
law 4248
subst 4225 2536 1 4247 4249
+ 0 2548
= 3583 4251
spec 62 128 700
refl 3570
law 4254
subst 4252 839 128 4253 4255
subst 4219 4223 4220 4250 4256
subst 4219 4220 128 4222 4257
refl 4216
law 4259
subst 4218 3570 128 4258 4260
+ 0 3583
= 3918 4262
spec 55 113 700
refl 3907
law 4265
subst 4263 826 1 4264 4266
subst 4215 4216 4202 4261 4267
subst 4215 4202 128 4203 4268
refl 4212
law 4270
subst 4214 3907 128 4269 4271
+ 0 3918
= 3919 4273
spec 55 20 700
refl 3908
law 4276
subst 4274 355 1 4275 4277
subst 4211 4212 4202 4272 4278
subst 4211 4202 128 4203 4279
refl 4208
law 4281
subst 4210 3908 128 4280 4282
+ 0 3919
= 3920 4284
refl 3909
law 4286
subst 4285 803 1 1267 4287
subst 4207 4208 4202 4283 4288
subst 4207 4202 128 4203 4289
refl 4204
law 4291
subst 4206 3909 128 4290 4292
+ 0 3920
= 4179 4294
refl 3910
law 4296
subst 4295 54 1 1160 4297
subst 4201 4204 4202 4293 4298
subst 4201 4202 128 4203 4299
subst 4200 3910 128 4300 4297
mp 4178 4199 4301
+ 803 3923
= 0 4303
= 4303 0
spec 6 113 700
+ 1 3913
+ 1 3923
= 4308 5
= 3923 0
+ 1 3912
+ 1 3922
= 4312 5
= 3922 0
+ 1 3911
+ 1 3921
= 4316 5
= 3921 0
+ 113 1
add0 113
law 4320
+ 113 2537
+ 128 2549
= 4323 129
= 2549 0
+ 1 2536
+ 1 2548
= 4327 5
refl 4326
law 4329
subst 4328 2536 1 4247 4330
= 2549 4251
spec 55 128 700
refl 2537
law 4334
subst 4332 841 1 4333 4335
subst 4325 4326 999 4331 4336
subst 4325 999 1 1265 4337
refl 4322
law 4339
subst 4324 2537 1 4338 4340
+ 0 2549
= 3921 4342
spec 62 113 700
refl 3911
law 4345
subst 4343 824 113 4344 4346
subst 4318 4322 4319 4341 4347
subst 4318 4319 113 4321 4348
refl 4315
law 4350
subst 4317 3911 113 4349 4351
+ 0 3921
= 3922 4353
refl 3912
law 4355
subst 4354 355 1 4275 4356
subst 4314 4315 1567 4352 4357
subst 4314 1567 113 4306 4358
refl 4311
law 4360
subst 4313 3912 113 4359 4361
+ 0 3922
= 3923 4363
refl 3913
law 4365
subst 4364 803 1 1267 4366
subst 4310 4311 1567 4362 4367
subst 4310 1567 113 4306 4368
refl 4307
law 4370
subst 4309 3913 113 4369 4371
+ 0 3923
= 4303 4373
refl 3914
law 4375
subst 4374 54 1 1160 4376
subst 4305 4307 1567 4372 4377
subst 4305 1567 113 4306 4378
subst 4304 3914 113 4379 4376
mp 4177 4302 4380
subst 3906 3915 3574 4176 4381
mp 3882 3905 4382
+ 803 3590
= 0 4384
= 4384 0
spec 6 237 700
+ 1 3578
+ 1 3590
= 4389 5
= 3590 0
+ 1 3577
+ 1 3589
= 4393 5
= 3589 0
+ 1 3576
+ 1 3588
= 4397 5
= 3588 0
+ 1 3575
+ 1 3587
= 4401 5
= 3587 0
+ 1 3198
+ 1 3213
= 4405 5
= 3213 0
+ 237 1
add0 237
law 4409
+ 237 2535
+ 362 2547
= 4412 658
refl 4411
law 4414
subst 4413 2535 1 4236 4415
= 3213 4240
spec 62 237 700
refl 3198
law 4419
subst 4417 853 237 4418 4420
subst 4407 4411 4408 4416 4421
subst 4407 4408 237 4410 4422
refl 4404
law 4424
subst 4406 3198 237 4423 4425
+ 0 3213
= 3587 4427
refl 3575
law 4429
subst 4428 841 1 4333 4430
subst 4403 4404 875 4426 4431
subst 4403 875 237 4387 4432
refl 4400
law 4434
subst 4402 3575 237 4433 4435
+ 0 3587
= 3588 4437
refl 3576
law 4439
subst 4438 826 1 4264 4440
subst 4399 4400 875 4436 4441
subst 4399 875 237 4387 4442
refl 4396
law 4444
subst 4398 3576 237 4443 4445
+ 0 3588
= 3589 4447
refl 3577
law 4449
subst 4448 355 1 4275 4450
subst 4395 4396 875 4446 4451
subst 4395 875 237 4387 4452
refl 4392
law 4454
subst 4394 3577 237 4453 4455
+ 0 3589
= 3590 4457
refl 3578
law 4459
subst 4458 803 1 1267 4460
subst 4391 4392 875 4456 4461
subst 4391 875 237 4387 4462
refl 4388
law 4464
subst 4390 3578 237 4463 4465
+ 0 3590
= 4384 4467
refl 3579
law 4469
subst 4468 54 1 1160 4470
subst 4386 4388 875 4466 4471
subst 4386 875 237 4387 4472
subst 4385 3579 237 4473 4470
mp 3881 4383 4474
subst 3569 3580 3203 3880 4475
mp 3544 3568 4476
+ 54 3208
+ 355 2538
+ 803 4479
+ 61 4480
+ 4478 4481
+ 3208 4480
= 4483 3208
+ 826 2550
+ 355 4485
+ 3222 4486
= 4487 3222
+ 54 3222
+ 61 4486
+ 4489 4490
= 4491 3226
imp 4488 4492
imp 810 4493
+ 841 2566
+ 826 4495
+ 3240 4496
= 4497 8
+ 54 3240
+ 61 4496
+ 4499 4500
= 4501 833
imp 4498 4502
imp 810 4503
all 4504
+ 1033 2583
+ 841 4506
+ 3259 4507
= 4508 8
+ 54 3259
+ 61 4507
+ 4510 4511
= 4512 372
imp 4509 4513
imp 838 4514
all 4515
all 4516
+ 2223 2905
+ 2200 4518
+ 2171 4519
+ 2153 4520
+ 1033 4521
+ 4522 113
= 4523 8
+ 54 4522
+ 4525 858
= 4526 372
imp 4524 4527
imp 838 4528
all 4529
all 4530
all 4531
spec 874 3208 887
spec 4532 4480 4533
spec 4517 57 4534
spec 4505 3208 4535
spec 4494 0 4536
mp 810 4537 893
+ 3207 4479
= 4539 3207
+ 3221 4485
= 4541 3221
+ 54 4485
+ 3298 4543
= 4544 3298
imp 4542 4545
imp 1000 4546
+ 3239 4495
= 4548 8
+ 54 4495
+ 3306 4550
= 4551 1016
imp 4549 4552
imp 1000 4553
all 4554
+ 3258 4506
= 4556 8
+ 54 4506
+ 3315 4558
= 4559 372
imp 4557 4560
imp 1021 4561
all 4562
all 4563
+ 4521 113
= 4565 8
+ 54 4521
+ 4567 918
= 4568 372
imp 4566 4569
imp 1021 4570
all 4571
all 4572
all 4573
spec 1052 3207 1053
spec 4574 4479 4575
spec 4564 1 4576
spec 4555 3207 4577
spec 4547 8 4578
mp 1000 4579 1059
+ 3206 2538
= 4581 3206
+ 3220 2550
= 4583 3220
+ 54 2550
+ 3343 4585
= 4586 3343
imp 4584 4587
imp 1000 4588
+ 3238 2566
= 4590 8
+ 54 2566
+ 3351 4592
= 4593 1016
imp 4591 4594
imp 1000 4595
all 4596
+ 3257 2583
= 4598 8
+ 54 2583
+ 3360 4600
= 4601 372
imp 4599 4602
imp 1021 4603
all 4604
all 4605
+ 4520 113
= 4607 8
+ 54 4520
+ 4609 918
= 4610 372
imp 4608 4611
imp 1021 4612
all 4613
all 4614
all 4615
spec 1052 3206 1053
spec 4616 2538 4617
spec 4606 1 4618
spec 4597 3206 4619
spec 4589 20 4620
mp 1000 4621 1059
+ 3205 2537
= 4623 3205
+ 3219 2549
= 4625 3219
+ 3388 2706
= 4627 3388
imp 4626 4628
imp 1000 4629
+ 3237 2565
= 4631 8
+ 3396 2713
= 4633 1016
imp 4632 4634
imp 1000 4635
all 4636
+ 3256 2582
= 4638 8
+ 3405 2721
= 4640 372
imp 4639 4641
imp 1021 4642
all 4643
all 4644
+ 4519 113
= 4646 8
+ 54 4519
+ 4648 918
= 4649 372
imp 4647 4650
imp 1021 4651
all 4652
all 4653
all 4654
spec 1052 3205 1053
spec 4655 2537 4656
spec 4645 1 4657
spec 4637 3205 4658
spec 4630 113 4659
mp 1000 4660 1059
+ 3204 2536
= 4662 3204
+ 3218 2548
= 4664 3218
+ 3433 2737
= 4666 3433
imp 4665 4667
imp 1000 4668
+ 3236 2564
= 4670 8
+ 3441 2744
= 4672 1016
imp 4671 4673
imp 1000 4674
all 4675
+ 3255 2581
= 4677 8
+ 3450 2752
= 4679 372
imp 4678 4680
imp 1021 4681
all 4682
all 4683
+ 4518 113
= 4685 8
+ 54 4518
+ 4687 918
= 4688 372
imp 4686 4689
imp 1021 4690
all 4691
all 4692
all 4693
spec 1052 3204 1053
spec 4694 2536 4695
spec 4684 1 4696
spec 4676 3204 4697
spec 4669 128 4698
mp 1000 4699 1059
+ 2845 2535
= 4701 2845
+ 2857 2547
= 4703 2857
+ 3478 2768
= 4705 3478
imp 4704 4706
imp 1000 4707
+ 2872 2563
= 4709 8
+ 3486 2775
= 4711 1016
imp 4710 4712
imp 1000 4713
all 4714
+ 2888 2580
= 4716 8
+ 3495 2783
= 4718 372
imp 4717 4719
imp 1021 4720
all 4721
all 4722
+ 54 2905
+ 4724 918
= 4725 372
imp 3125 4726
imp 1021 4727
all 4728
all 4729
all 4730
spec 1052 2845 1053
spec 4731 2535 4732
spec 4723 1 4733
spec 4715 2845 4734
spec 4708 237 4735
mp 1000 4736 1059
+ 1061 1218
= 4738 1061
imp 1000 4739
imp 898 4740
= 4738 833
imp 1806 4742
imp 898 4743
all 4744
= 4738 372
imp 1806 4746
imp 911 4747
all 4748
all 4749
spec 3159 1 3160
spec 4750 57 4751
spec 4745 1 4752
spec 4741 362 4753
mp 898 4754 953
mp 1000 4755 1059
mp 4702 4737 4756
mp 4663 4700 4757
mp 4624 4661 4758
mp 4582 4622 4759
mp 4540 4580 4760
mp 4484 4538 4761
= 0 4481
= 362 4478
+ 803 3222
= 546 4765
+ 4765 0
= 2060 4767
imp 105 4768
imp 4766 4769
= 538 8
= 2083 11
imp 281 4772
imp 4771 4773
all 4774
= 565 8
= 593 11
imp 281 4777
imp 4776 4778
all 4779
all 4780
spec 351 362 700
spec 4781 0 4782
spec 4775 4478 4783
spec 4770 4481 4784
= 0 4765
= 4765 0
+ 1 362
spec 6 362 700
+ 1 3208
+ 1 3222
= 4791 5
= 3222 0
+ 1 3207
+ 1 3221
= 4795 5
= 3221 0
+ 1 3206
+ 1 3220
= 4799 5
= 3220 0
+ 1 3205
+ 1 3219
= 4803 5
= 3219 0
+ 1 3204
+ 1 3218
= 4807 5
= 3218 0
+ 1 2845
+ 1 2857
= 4811 5
= 2857 0
+ 362 1
add0 362
law 4815
= 2857 2
spec 62 362 700
refl 2845
law 4819
subst 4817 2136 362 4818 4820
subst 4813 4814 362 4816 4821
refl 4810
law 4823
subst 4812 2845 362 4822 4824
+ 0 2857
= 3218 4826
refl 3204
law 4828
subst 4827 1033 1 4242 4829
subst 4809 4810 4788 4825 4830
subst 4809 4788 362 4789 4831
refl 4806
law 4833
subst 4808 3204 362 4832 4834
+ 0 3218
= 3219 4836
refl 3205
law 4838
subst 4837 841 1 4333 4839
subst 4805 4806 4788 4835 4840
subst 4805 4788 362 4789 4841
refl 4802
law 4843
subst 4804 3205 362 4842 4844
+ 0 3219
= 3220 4846
refl 3206
law 4848
subst 4847 826 1 4264 4849
subst 4801 4802 4788 4845 4850
subst 4801 4788 362 4789 4851
refl 4798
law 4853
subst 4800 3206 362 4852 4854
+ 0 3220
= 3221 4856
refl 3207
law 4858
subst 4857 355 1 4275 4859
subst 4797 4798 4788 4855 4860
subst 4797 4788 362 4789 4861
refl 4794
law 4863
subst 4796 3207 362 4862 4864
+ 0 3221
= 3222 4866
refl 3208
law 4868
subst 4867 803 1 1267 4869
subst 4793 4794 4788 4865 4870
subst 4793 4788 362 4789 4871
refl 4790
law 4873
subst 4792 3208 362 4872 4874
+ 0 3222
= 4765 4876
refl 4478
law 4878
subst 4877 54 1 1160 4879
subst 4787 4790 4788 4875 4880
subst 4787 4788 362 4789 4881
subst 4786 4478 362 4882 4879
mp 4764 4785 4883
+ 796 4486
= 0 4885
= 4885 0
+ 0 4480
+ 8 4486
= 4889 11
= 4486 0
+ 1 4479
+ 1 4485
= 4893 5
= 4485 0
+ 1 2538
+ 1 2550
= 4897 5
= 2550 0
+ 1 2537
+ 1 2549
= 4901 5
refl 4900
law 4903
subst 4902 2537 1 4338 4904
= 2550 4342
refl 2538
law 4907
subst 4906 826 1 4264 4908
subst 4899 4900 999 4905 4909
subst 4899 999 1 1265 4910
refl 4896
law 4912
subst 4898 2538 1 4911 4913
+ 0 2550
= 4485 4915
refl 4479
law 4917
subst 4916 355 1 4275 4918
subst 4895 4896 999 4914 4919
subst 4895 999 1 1265 4920
refl 4892
law 4922
subst 4894 4479 1 4921 4923
+ 0 4485
= 4486 4925
refl 4480
law 4927
subst 4926 803 1 1267 4928
subst 4891 4892 999 4924 4929
subst 4891 999 1 1265 4930
refl 4888
law 4932
subst 4890 4480 1 4931 4933
+ 0 4486
= 4885 4935
refl 4481
law 4937
subst 4936 61 0 1277 4938
subst 4887 4888 2 4934 4939
subst 4887 2 0 1259 4940
subst 4886 4481 0 4941 4938
mp 4763 4884 4942
subst 3547 4482 3209 4762 4943
mp 3543 4477 4944
subst 3197 3210 2851 3542 4945
mp 3174 3196 4946
= 57 2852
spec 1118 2852 1120
= 57 2158
spec 1124 2158 1130
= 57 2157
= 57 1125
imp 1115 4953
+ 841 0
= 8 4955
imp 105 4956
all 4957
spec 360 20 700
spec 4958 57 4959
spec 4954 2157 4960
= 57 2156
= 57 4955
imp 1115 4963
+ 1033 0
= 8 4965
imp 105 4966
all 4967
spec 360 113 700
spec 4968 57 4969
spec 4964 2156 4970
= 57 2155
= 57 4965
imp 1115 4973
+ 2153 0
= 8 4975
imp 105 4976
all 4977
spec 360 128 700
spec 4978 57 4979
spec 4974 2155 4980
= 57 2154
= 57 4975
imp 1115 4983
+ 2171 0
= 8 4985
imp 105 4986
all 4987
spec 360 237 700
spec 4988 57 4989
spec 4984 2154 4990
= 57 4985
imp 1115 4992
+ 2200 0
= 8 4994
imp 105 4995
all 4996
spec 360 362 700
spec 4997 57 4998
spec 4993 57 4999
mp 1122 5000 1133
mp 4982 4991 5001
mp 4972 4981 5002
mp 4962 4971 5003
mp 4952 4961 5004
mp 4950 4951 5005
mp 4948 4949 5006
mp 3173 4947 5007
subst 2844 2854 2534 3172 5008
mp 2821 2843 5009
+ 803 2552
= 0 5011
= 5011 0
spec 6 20 700
+ 1 2540
+ 1 2552
= 5016 5
= 2552 0
+ 1 2539
+ 1 2551
= 5020 5
= 2551 0
+ 20 1
add0 20
law 5024
+ 20 2538
+ 113 2550
= 5027 114
refl 5026
law 5029
subst 5028 2538 1 4911 5030
= 2551 4915
spec 62 20 700
refl 2539
law 5034
subst 5032 811 20 5033 5035
subst 5022 5026 5023 5031 5036
subst 5022 5023 20 5025 5037
refl 5019
law 5039
subst 5021 2539 20 5038 5040
+ 0 2551
= 2552 5042
refl 2540
law 5044
subst 5043 803 1 1267 5045
subst 5018 5019 1548 5041 5046
subst 5018 1548 20 5014 5047
refl 5015
law 5049
subst 5017 2540 20 5048 5050
+ 0 2552
= 5011 5052
refl 2541
law 5054
subst 5053 54 1 1160 5055
subst 5013 5015 1548 5051 5056
subst 5013 1548 20 5014 5057
subst 5012 2541 20 5058 5055
mp 2820 5010 5059
subst 2531 2542 2152 2819 5060
mp 2503 2530 5061
+ 796 4479
+ 54 5063
+ 2853 5064
+ 2852 5063
= 5066 2159
+ 811 4485
+ 2863 5068
= 5069 2177
+ 54 5068
+ 2867 5071
= 5072 2187
imp 5070 5073
imp 1000 5074
+ 824 4495
+ 2878 5076
= 5077 8
+ 54 5076
+ 2882 5079
= 5080 1016
imp 5078 5081
imp 1000 5082
all 5083
+ 839 4506
+ 2894 5085
= 5086 8
+ 54 5085
+ 2898 5088
= 5089 372
imp 5087 5090
imp 1021 5091
all 5092
all 5093
+ 3270 57
+ 2223 5095
+ 2200 5096
+ 2171 5097
+ 2153 5098
+ 1033 5099
+ 5100 113
= 5101 8
+ 54 5100
+ 5103 918
= 5104 372
imp 5102 5105
imp 1021 5106
all 5107
all 5108
all 5109
spec 1052 2852 1053
spec 5110 5063 5111
spec 5094 1 5112
spec 5084 2159 5113
spec 5075 0 5114
mp 1000 5115 1059
+ 2158 4479
= 5117 2158
+ 2176 4485
= 5119 2176
+ 61 4485
+ 2932 5121
= 5122 2268
imp 5120 5123
imp 810 5124
+ 2205 4495
= 5126 8
+ 61 4495
+ 2940 5128
= 5129 833
imp 5127 5130
imp 810 5131
all 5132
+ 2228 4506
= 5134 8
+ 61 4506
+ 2949 5136
= 5137 372
imp 5135 5138
imp 838 5139
all 5140
all 5141
+ 5099 113
= 5143 8
+ 54 5099
+ 5145 858
= 5146 372
imp 5144 5147
imp 838 5148
all 5149
all 5150
all 5151
spec 874 2158 887
spec 5152 4479 5153
spec 5142 57 5154
spec 5133 2158 5155
spec 5125 8 5156
mp 810 5157 893
+ 2157 2538
= 5159 2157
+ 2175 2550
= 5161 2175
+ 2314 4585
= 5163 2314
imp 5162 5164
imp 1000 5165
+ 2204 2566
= 5167 8
+ 2323 4592
= 5169 1016
imp 5168 5170
imp 1000 5171
all 5172
+ 2227 2583
= 5174 8
+ 2332 4600
= 5176 372
imp 5175 5177
imp 1021 5178
all 5179
all 5180
+ 5098 113
= 5182 8
+ 54 5098
+ 5184 918
= 5185 372
imp 5183 5186
imp 1021 5187
all 5188
all 5189
all 5190
spec 1052 2157 1053
spec 5191 2538 5192
spec 5181 1 5193
spec 5173 2157 5194
spec 5166 20 5195
mp 1000 5196 1059
+ 2156 2537
= 5198 2156
+ 2174 2549
= 5200 2174
+ 2360 2706
= 5202 2360
imp 5201 5203
imp 1000 5204
+ 2203 2565
= 5206 8
+ 2369 2713
= 5208 1016
imp 5207 5209
imp 1000 5210
all 5211
+ 2226 2582
= 5213 8
+ 2378 2721
= 5215 372
imp 5214 5216
imp 1021 5217
all 5218
all 5219
+ 5097 113
= 5221 8
+ 54 5097
+ 5223 918
= 5224 372
imp 5222 5225
imp 1021 5226
all 5227
all 5228
all 5229
spec 1052 2156 1053
spec 5230 2537 5231
spec 5220 1 5232
spec 5212 2156 5233
spec 5205 113 5234
mp 1000 5235 1059
+ 2155 2536
= 5237 2155
+ 2173 2548
= 5239 2173
+ 2406 2737
= 5241 2406
imp 5240 5242
imp 1000 5243
+ 2202 2564
= 5245 8
+ 2415 2744
= 5247 1016
imp 5246 5248
imp 1000 5249
all 5250
+ 2225 2581
= 5252 8
+ 2424 2752
= 5254 372
imp 5253 5255
imp 1021 5256
all 5257
all 5258
+ 5096 113
= 5260 8
+ 54 5096
+ 5262 918
= 5263 372
imp 5261 5264
imp 1021 5265
all 5266
all 5267
all 5268
spec 1052 2155 1053
spec 5269 2536 5270
spec 5259 1 5271
spec 5251 2155 5272
spec 5244 128 5273
mp 1000 5274 1059
+ 2154 2535
= 5276 2154
+ 2172 2547
= 5278 2172
+ 2452 2768
= 5280 2452
imp 5279 5281
imp 1000 5282
+ 2201 2563
= 5284 8
+ 2461 2775
= 5286 1016
imp 5285 5287
imp 1000 5288
all 5289
+ 2224 2580
= 5291 8
+ 2470 2783
= 5293 372
imp 5292 5294
imp 1021 5295
all 5296
all 5297
+ 5095 113
= 5299 8
+ 54 5095
+ 5301 918
= 5302 372
imp 5300 5303
imp 1021 5304
all 5305
all 5306
all 5307
spec 1052 2154 1053
spec 5308 2535 5309
spec 5298 1 5310
spec 5290 2154 5311
spec 5283 237 5312
mp 1000 5313 1059
spec 1222 362 1242
mp 1000 5315 1059
mp 898 5316 953
mp 5277 5314 5317
mp 5238 5275 5318
mp 5199 5236 5319
mp 5160 5197 5320
mp 5118 5158 5321
mp 5067 5116 5322
= 8 5064
+ 803 2863
= 57 5325
+ 5325 0
= 735 5327
imp 281 5328
imp 5326 5329
spec 1104 2853 1111
spec 5330 5064 5331
mp 3173 5332 5007
+ 803 5068
= 0 5334
= 5334 0
+ 1 5063
+ 1 5068
= 5338 5
= 5068 0
+ 8 4479
+ 20 4485
= 5342 28
refl 5341
law 5344
subst 5343 4479 1 4921 5345
= 5068 4925
refl 5063
law 5348
subst 5347 796 8 1150 5349
subst 5340 5341 1146 5346 5350
subst 5340 1146 8 1148 5351
refl 5337
law 5353
subst 5339 5063 8 5352 5354
+ 0 5068
= 5334 5356
refl 5064
law 5358
subst 5357 54 1 1160 5359
subst 5336 5337 1140 5355 5360
subst 5336 1140 8 1141 5361
subst 5335 5064 8 5362 5359
mp 5324 5333 5363
subst 992 5065 2160 5323 5364
subst 976 742 2160 5365 1169
mp 2502 5062 5366
subst 2145 2161 2143 2501 5367
refl 2126
law 5369
subst 2144 2126 2143 5368 5370
+ 54 4480
+ 2143 5372
+ 2142 4480
= 5374 2142
+ 2184 4486
= 5376 2184
+ 54 4486
+ 2189 5378
= 5379 2189
imp 5377 5380
imp 898 5381
+ 2193 631
+ 2164 5383
+ 2136 5384
+ 853 5385
+ 839 5386
+ 824 5387
+ 5388 4496
= 5389 8
+ 61 5388
+ 54 4496
+ 5391 5392
= 5393 833
imp 5390 5394
imp 898 5395
all 5396
+ 2216 631
+ 2193 5398
+ 2164 5399
+ 2136 5400
+ 853 5401
+ 839 5402
+ 5403 4507
= 5404 8
+ 61 5403
+ 54 4507
+ 5406 5407
= 5408 372
imp 5405 5409
imp 911 5410
all 5411
all 5412
+ 2240 631
+ 2216 5414
+ 2193 5415
+ 2164 5416
+ 2136 5417
+ 853 5418
+ 5419 113
= 5420 8
+ 61 5419
+ 5422 918
= 5423 372
imp 5421 5424
imp 911 5425
all 5426
all 5427
all 5428
spec 934 2142 947
spec 5429 4480 5430
spec 5413 57 5431
spec 5397 2142 5432
spec 5382 0 5433
mp 898 5434 953
+ 2141 4479
= 5436 2141
+ 2183 4485
= 5438 2183
+ 2270 4543
= 5440 2270
imp 5439 5441
imp 898 5442
+ 5387 4495
= 5444 8
+ 61 5387
+ 5446 4550
= 5447 833
imp 5445 5448
imp 898 5449
all 5450
+ 5402 4506
= 5452 8
+ 61 5402
+ 5454 4558
= 5455 372
imp 5453 5456
imp 911 5457
all 5458
all 5459
+ 5418 113
= 5461 8
+ 61 5418
+ 5463 918
= 5464 372
imp 5462 5465
imp 911 5466
all 5467
all 5468
all 5469
spec 934 2141 947
spec 5470 4479 5471
spec 5460 57 5472
spec 5451 2141 5473
spec 5443 8 5474
mp 898 5475 953
+ 2140 2538
= 5477 2140
+ 2182 2550
= 5479 2182
+ 2316 4585
= 5481 2316
imp 5480 5482
imp 898 5483
+ 5386 2566
= 5485 8
+ 61 5386
+ 5487 4592
= 5488 833
imp 5486 5489
imp 898 5490
all 5491
+ 5401 2583
= 5493 8
+ 61 5401
+ 5495 4600
= 5496 372
imp 5494 5497
imp 911 5498
all 5499
all 5500
+ 5417 113
= 5502 8
+ 61 5417
+ 5504 918
= 5505 372
imp 5503 5506
imp 911 5507
all 5508
all 5509
all 5510
spec 934 2140 947
spec 5511 2538 5512
spec 5501 57 5513
spec 5492 2140 5514
spec 5484 20 5515
mp 898 5516 953
+ 2139 2537
= 5518 2139
+ 2181 2549
= 5520 2181
+ 2362 2706
= 5522 2362
imp 5521 5523
imp 898 5524
+ 5385 2565
= 5526 8
+ 61 5385
+ 5528 2713
= 5529 833
imp 5527 5530
imp 898 5531
all 5532
+ 5400 2582
= 5534 8
+ 61 5400
+ 5536 2721
= 5537 372
imp 5535 5538
imp 911 5539
all 5540
all 5541
+ 5416 113
= 5543 8
+ 61 5416
+ 5545 918
= 5546 372
imp 5544 5547
imp 911 5548
all 5549
all 5550
all 5551
spec 934 2139 947
spec 5552 2537 5553
spec 5542 57 5554
spec 5533 2139 5555
spec 5525 113 5556
mp 898 5557 953
+ 2138 2536
= 5559 2138
+ 2180 2548
= 5561 2180
+ 2408 2737
= 5563 2408
imp 5562 5564
imp 898 5565
+ 5384 2564
= 5567 8
+ 61 5384
+ 5569 2744
= 5570 833
imp 5568 5571
imp 898 5572
all 5573
+ 5399 2581
= 5575 8
+ 61 5399
+ 5577 2752
= 5578 372
imp 5576 5579
imp 911 5580
all 5581
all 5582
+ 5415 113
= 5584 8
+ 61 5415
+ 5586 918
= 5587 372
imp 5585 5588
imp 911 5589
all 5590
all 5591
all 5592
spec 934 2138 947
spec 5593 2536 5594
spec 5583 57 5595
spec 5574 2138 5596
spec 5566 128 5597
mp 898 5598 953
+ 2137 2535
= 5600 2137
+ 2179 2547
= 5602 2179
+ 2454 2768
= 5604 2454
imp 5603 5605
imp 898 5606
+ 5383 2563
= 5608 8
+ 61 5383
+ 5610 2775
= 5611 833
imp 5609 5612
imp 898 5613
all 5614
+ 5398 2580
= 5616 8
+ 61 5398
+ 5618 2783
= 5619 372
imp 5617 5620
imp 911 5621
all 5622
all 5623
+ 5414 113
= 5625 8
+ 61 5414
+ 5627 918
= 5628 372
imp 5626 5629
imp 911 5630
all 5631
all 5632
all 5633
spec 934 2137 947
spec 5634 2535 5635
spec 5624 57 5636
spec 5615 2137 5637
spec 5607 237 5638
mp 898 5639 953
spec 1345 362 1368
mp 898 5641 953
mp 1341 5642 1371
mp 5601 5640 5643
mp 5560 5599 5644
mp 5519 5558 5645
mp 5478 5517 5646
mp 5437 5476 5647
mp 5375 5435 5648
= 1 5372
= 2127 2143
+ 796 2184
= 2046 5652
+ 5652 0
= 2134 5654
imp 1849 5655
imp 5653 5656
= 2080 8
+ 2080 1
= 5659 11
imp 1849 5660
imp 5658 5661
all 5662
= 2109 8
+ 2109 20
= 5665 11
imp 281 5666
imp 5664 5667
all 5668
all 5669
spec 351 2127 700
spec 5670 1 5671
spec 5663 2143 5672
spec 5657 5372 5673
= 2046 0
+ 57 2056
+ 57 2045
= 5677 0
+ 796 2150
+ 61 5679
+ 2853 5680
+ 2852 5679
= 5682 2142
+ 811 2169
+ 2863 5684
= 5685 2184
+ 61 5684
+ 2867 5687
= 5688 2189
imp 5686 5689
imp 810 5690
+ 824 2198
+ 2878 5692
= 5693 8
+ 61 5692
+ 2882 5695
= 5696 833
imp 5694 5697
imp 810 5698
all 5699
+ 839 2221
+ 2894 5701
= 5702 8
+ 61 5701
+ 2898 5704
= 5705 372
imp 5703 5706
imp 838 5707
all 5708
all 5709
+ 5103 858
= 5711 372
imp 5102 5712
imp 838 5713
all 5714
all 5715
all 5716
spec 874 2852 887
spec 5717 5679 5718
spec 5710 57 5719
spec 5700 2142 5720
spec 5691 0 5721
mp 810 5722 893
+ 2158 2150
= 5724 2141
+ 2176 2169
= 5726 2183
+ 61 2169
+ 2932 5728
= 5729 2270
imp 5727 5730
imp 810 5731
+ 2205 2198
= 5733 8
+ 61 2198
+ 2940 5735
= 5736 833
imp 5734 5737
imp 810 5738
all 5739
+ 2228 2221
= 5741 8
+ 61 2221
+ 2949 5743
= 5744 372
imp 5742 5745
imp 838 5746
all 5747
all 5748
spec 5152 2150 5153
spec 5749 57 5750
spec 5740 2141 5751
spec 5732 8 5752
mp 810 5753 893
+ 2157 2149
= 5755 2140
+ 2175 2168
= 5757 2182
+ 2314 2313
= 5759 2316
imp 5758 5760
imp 810 5761
+ 2204 2197
= 5763 8
+ 2323 2322
= 5765 833
imp 5764 5766
imp 810 5767
all 5768
+ 2227 2220
= 5770 8
+ 2332 2331
= 5772 372
imp 5771 5773
imp 838 5774
all 5775
all 5776
+ 5184 858
= 5778 372
imp 5183 5779
imp 838 5780
all 5781
all 5782
all 5783
spec 874 2157 887
spec 5784 2149 5785
spec 5777 57 5786
spec 5769 2140 5787
spec 5762 20 5788
mp 810 5789 893
+ 2156 2148
= 5791 2139
+ 2174 2167
= 5793 2181
+ 2360 2359
= 5795 2362
imp 5794 5796
imp 810 5797
+ 2203 2196
= 5799 8
+ 2369 2368
= 5801 833
imp 5800 5802
imp 810 5803
all 5804
+ 2226 2219
= 5806 8
+ 2378 2377
= 5808 372
imp 5807 5809
imp 838 5810
all 5811
all 5812
+ 5223 858
= 5814 372
imp 5222 5815
imp 838 5816
all 5817
all 5818
all 5819
spec 874 2156 887
spec 5820 2148 5821
spec 5813 57 5822
spec 5805 2139 5823
spec 5798 113 5824
mp 810 5825 893
+ 2155 2147
= 5827 2138
+ 2173 2166
= 5829 2180
+ 2406 2405
= 5831 2408
imp 5830 5832
imp 810 5833
+ 2202 2195
= 5835 8
+ 2415 2414
= 5837 833
imp 5836 5838
imp 810 5839
all 5840
+ 2225 2218
= 5842 8
+ 2424 2423
= 5844 372
imp 5843 5845
imp 838 5846
all 5847
all 5848
+ 5262 858
= 5850 372
imp 5261 5851
imp 838 5852
all 5853
all 5854
all 5855
spec 874 2155 887
spec 5856 2147 5857
spec 5849 57 5858
spec 5841 2138 5859
spec 5834 128 5860
mp 810 5861 893
+ 2154 2146
= 5863 2137
+ 2172 2165
= 5865 2179
+ 2452 2451
= 5867 2454
imp 5866 5868
imp 810 5869
+ 2201 2194
= 5871 8
+ 2461 2460
= 5873 833
imp 5872 5874
imp 810 5875
all 5876
+ 2224 2217
= 5878 8
+ 2470 2469
= 5880 372
imp 5879 5881
imp 838 5882
all 5883
all 5884
+ 5301 858
= 5886 372
imp 5300 5887
imp 838 5888
all 5889
all 5890
all 5891
spec 874 2154 887
spec 5892 2146 5893
spec 5885 57 5894
spec 5877 2137 5895
spec 5870 237 5896
mp 810 5897 893
spec 1434 362 1446
mp 810 5899 893
mp 896 5900 963
mp 5864 5898 5901
mp 5828 5862 5902
mp 5792 5826 5903
mp 5756 5790 5904
mp 5725 5754 5905
mp 5683 5723 5906
= 2056 5680
= 2045 0
= 5677 5327
imp 5909 5910
imp 5326 5911
= 2079 0
+ 57 2079
= 5914 11
imp 5913 5915
imp 1099 5916
all 5917
spec 1109 2056 1110
spec 5918 2853 5919
spec 5912 5680 5920
mp 3173 5921 5007
+ 796 2532
+ 61 5923
+ 5924 2541
+ 5923 2540
= 5926 5679
+ 811 2545
+ 5928 2552
= 5929 5684
+ 61 5928
+ 5931 2556
= 5932 5687
imp 5930 5933
imp 898 5934
+ 824 2561
+ 5936 2568
= 5937 8
+ 61 5936
+ 5939 2572
= 5940 833
imp 5938 5941
imp 898 5942
all 5943
+ 839 2578
+ 5945 2585
= 5946 8
+ 61 5945
+ 5948 2589
= 5949 372
imp 5947 5950
imp 911 5951
all 5952
all 5953
+ 853 2596
+ 5955 113
= 5956 8
+ 61 5955
+ 5958 918
= 5959 372
imp 5957 5960
imp 911 5961
all 5962
all 5963
all 5964
spec 934 5923 947
spec 5965 2540 5966
spec 5954 57 5967
spec 5944 5679 5968
spec 5935 0 5969
mp 898 5970 953
+ 61 2545
+ 5972 2619
= 5973 5728
imp 2617 5974
imp 898 5975
+ 61 2561
+ 5977 2627
= 5978 833
imp 2625 5979
imp 898 5980
all 5981
+ 61 2578
+ 5983 2636
= 5984 372
imp 2634 5985
imp 911 5986
all 5987
all 5988
+ 61 2596
+ 5990 918
= 5991 372
imp 2644 5992
imp 911 5993
all 5994
all 5995
all 5996
spec 934 2532 947
spec 5997 2539 5998
spec 5989 57 5999
spec 5982 2150 6000
spec 5976 8 6001
mp 898 6002 953
mp 2615 6003 2817
mp 5927 5971 6004
= 2055 5924
+ 796 5928
= 2044 6007
+ 6007 0
= 2045 6009
imp 1100 6010
imp 6008 6011
= 2078 8
= 2079 11
imp 646 6014
imp 6013 6015
all 6016
= 2107 8
+ 2107 20
= 6019 11
imp 281 6020
imp 6018 6021
all 6022
all 6023
spec 351 2055 700
spec 6024 20 6025
spec 6017 5924 6026
spec 6012 2541 6027
= 2044 0
+ 54 5923
+ 6030 4481
+ 5923 4480
= 6032 5923
+ 5928 4486
= 6034 5928
+ 54 5928
+ 6036 4490
= 6037 5931
imp 6035 6038
imp 810 6039
+ 5936 4496
= 6041 8
+ 54 5936
+ 6043 4500
= 6044 833
imp 6042 6045
imp 810 6046
all 6047
+ 5945 4507
= 6049 8
+ 54 5945
+ 6051 4511
= 6052 372
imp 6050 6053
imp 838 6054
all 6055
all 6056
+ 54 5955
+ 6058 858
= 6059 372
imp 5957 6060
imp 838 6061
all 6062
all 6063
all 6064
spec 874 5923 887
spec 6065 4480 6066
spec 6057 57 6067
spec 6048 5923 6068
spec 6040 0 6069
mp 810 6070 893
+ 2532 4479
= 6072 2532
+ 2545 4485
= 6074 2545
+ 5972 4543
= 6076 5972
imp 6075 6077
imp 898 6078
+ 2561 4495
= 6080 8
+ 5977 4550
= 6082 833
imp 6081 6083
imp 898 6084
all 6085
+ 2578 4506
= 6087 8
+ 5983 4558
= 6089 372
imp 6088 6090
imp 911 6091
all 6092
all 6093
spec 5997 4479 5998
spec 6094 57 6095
spec 6086 2532 6096
spec 6079 8 6097
mp 898 6098 953
+ 2663 4585
= 6100 2663
imp 2662 6101
imp 1000 6102
+ 2671 4592
= 6104 1016
imp 2670 6105
imp 1000 6106
all 6107
+ 2680 4600
= 6109 372
imp 2679 6110
imp 1021 6111
all 6112
all 6113
+ 2688 918
= 6115 372
imp 2340 6116
imp 1021 6117
all 6118
all 6119
all 6120
spec 1052 2149 1053
spec 6121 2538 6122
spec 6114 1 6123
spec 6108 2149 6124
spec 6103 20 6125
mp 1000 6126 1059
mp 2660 6127 2816
mp 6073 6099 6128
mp 6033 6071 6129
= 2054 6030
+ 803 5928
= 2043 6132
+ 6132 0
= 2044 6134
imp 105 6135
imp 6133 6136
= 2077 8
= 2078 11
imp 281 6139
imp 6138 6140
all 6141
= 2106 8
+ 2106 20
= 6144 11
imp 281 6145
imp 6143 6146
all 6147
all 6148
spec 351 2054 700
spec 6149 0 6150
spec 6142 6030 6151
spec 6137 4481 6152
= 2043 0
+ 841 2147
+ 824 6155
+ 355 6156
+ 796 6157
+ 54 6158
+ 6159 3910
+ 6158 3909
= 6161 5923
+ 1033 2166
+ 839 6163
+ 826 6164
+ 811 6165
+ 6166 3920
= 6167 5928
+ 54 6166
+ 6169 3926
= 6170 6036
imp 6168 6171
imp 1000 6172
+ 2153 2195
+ 853 6174
+ 841 6175
+ 824 6176
+ 6177 3934
= 6178 8
+ 54 6177
+ 6180 3940
= 6181 1016
imp 6179 6182
imp 1000 6183
all 6184
+ 2171 2218
+ 2136 6186
+ 1033 6187
+ 839 6188
+ 6189 3949
= 6190 8
+ 54 6189
+ 6192 3955
= 6193 372
imp 6191 6194
imp 1021 6195
all 6196
all 6197
+ 2200 2242
+ 2164 6199
+ 2153 6200
+ 853 6201
+ 6202 113
= 6203 8
+ 54 6202
+ 6205 918
= 6206 372
imp 6204 6207
imp 1021 6208
all 6209
all 6210
all 6211
spec 1052 6158 1053
spec 6212 3909 6213
spec 6198 1 6214
spec 6185 5923 6215
spec 6173 0 6216
mp 1000 6217 1059
+ 6157 3908
= 6219 2532
+ 6165 3919
= 6221 2545
+ 61 6165
+ 6223 3986
= 6224 5972
imp 6222 6225
imp 898 6226
+ 6176 3933
= 6228 8
+ 61 6176
+ 6230 3994
= 6231 833
imp 6229 6232
imp 898 6233
all 6234
+ 6188 3948
= 6236 8
+ 61 6188
+ 6238 4003
= 6239 372
imp 6237 6240
imp 911 6241
all 6242
all 6243
+ 6201 113
= 6245 8
+ 61 6201
+ 6247 918
= 6248 372
imp 6246 6249
imp 911 6250
all 6251
all 6252
all 6253
spec 934 6157 947
spec 6254 3908 6255
spec 6244 57 6256
spec 6235 2532 6257
spec 6227 8 6258
mp 898 6259 953
+ 6156 3907
= 6261 2149
+ 6164 3918
= 6263 2168
+ 54 6164
+ 6265 4031
= 6266 2663
imp 6264 6267
imp 1000 6268
+ 6175 3932
= 6270 8
+ 54 6175
+ 6272 4039
= 6273 1016
imp 6271 6274
imp 1000 6275
all 6276
+ 6187 3947
= 6278 8
+ 54 6187
+ 6280 4048
= 6281 372
imp 6279 6282
imp 1021 6283
all 6284
all 6285
+ 6200 113
= 6287 8
+ 54 6200
+ 6289 918
= 6290 372
imp 6288 6291
imp 1021 6292
all 6293
all 6294
all 6295
spec 1052 6156 1053
spec 6296 3907 6297
spec 6286 1 6298
spec 6277 2149 6299
spec 6269 20 6300
mp 1000 6301 1059
+ 6155 3570
= 6303 2148
+ 6163 3583
= 6305 2167
+ 61 6163
+ 6307 4076
= 6308 2359
imp 6306 6309
imp 898 6310
+ 6174 3599
= 6312 8
+ 61 6174
+ 6314 4084
= 6315 833
imp 6313 6316
imp 898 6317
all 6318
+ 6186 3616
= 6320 8
+ 61 6186
+ 6322 4093
= 6323 372
imp 6321 6324
imp 911 6325
all 6326
all 6327
+ 6199 113
= 6329 8
+ 61 6199
+ 6331 918
= 6332 372
imp 6330 6333
imp 911 6334
all 6335
all 6336
all 6337
spec 934 6155 947
spec 6338 3570 6339
spec 6328 57 6340
spec 6319 2148 6341
spec 6311 113 6342
mp 898 6343 953
+ 54 2166
+ 6345 3794
= 6346 2405
imp 2736 6347
imp 810 6348
+ 54 2195
+ 6350 3802
= 6351 833
imp 2743 6352
imp 810 6353
all 6354
+ 54 2218
+ 6356 3811
= 6357 372
imp 2751 6358
imp 838 6359
all 6360
all 6361
+ 54 2242
+ 6363 858
= 6364 372
imp 2432 6365
imp 838 6366
all 6367
all 6368
all 6369
spec 874 2147 887
spec 6370 2536 6371
spec 6362 57 6372
spec 6355 2147 6373
spec 6349 128 6374
mp 810 6375 893
mp 2734 6376 2814
mp 6304 6344 6377
mp 6262 6302 6378
mp 6220 6260 6379
mp 6162 6218 6380
= 2053 6159
+ 803 6166
= 2042 6383
+ 6383 0
= 2043 6385
imp 1934 6386
imp 6384 6387
= 2076 8
= 2077 11
imp 1949 6390
imp 6389 6391
all 6392
= 2105 8
+ 2105 20
= 6395 11
imp 281 6396
imp 6394 6397
all 6398
all 6399
spec 351 2053 700
spec 6400 128 6401
spec 6393 6159 6402
spec 6388 3910 6403
= 2042 0
+ 1033 2146
+ 841 6406
+ 826 6407
+ 355 6408
+ 796 6409
+ 54 6410
+ 824 3575
+ 355 6412
+ 803 6413
+ 54 6414
+ 6411 6415
+ 6410 6414
= 6417 6158
+ 2153 2165
+ 1033 6419
+ 841 6420
+ 826 6421
+ 811 6422
+ 839 3587
+ 826 6424
+ 355 6425
+ 6423 6426
= 6427 6166
+ 54 6423
+ 54 6426
+ 6429 6430
= 6431 6169
imp 6428 6432
imp 1000 6433
+ 2171 2194
+ 2153 6435
+ 1033 6436
+ 841 6437
+ 824 6438
+ 853 3603
+ 841 6440
+ 826 6441
+ 6439 6442
= 6443 8
+ 54 6439
+ 54 6442
+ 6445 6446
= 6447 1016
imp 6444 6448
imp 1000 6449
all 6450
+ 2200 2217
+ 2171 6452
+ 2153 6453
+ 1033 6454
+ 839 6455
+ 2136 3620
+ 1033 6457
+ 841 6458
+ 6456 6459
= 6460 8
+ 54 6456
+ 54 6459
+ 6462 6463
= 6464 372
imp 6461 6465
imp 1021 6466
all 6467
all 6468
+ 2223 2241
+ 2200 6470
+ 2171 6471
+ 2153 6472
+ 853 6473
+ 6474 113
= 6475 8
+ 54 6474
+ 6477 918
= 6478 372
imp 6476 6479
imp 1021 6480
all 6481
all 6482
all 6483
spec 1052 6410 1053
spec 6484 6414 6485
spec 6469 1 6486
spec 6451 6158 6487
spec 6434 0 6488
mp 1000 6489 1059
+ 6409 6413
= 6491 6157
+ 6422 6425
= 6493 6165
+ 61 6422
+ 54 6425
+ 6495 6496
= 6497 6223
imp 6494 6498
imp 898 6499
+ 6438 6441
= 6501 8
+ 61 6438
+ 54 6441
+ 6503 6504
= 6505 833
imp 6502 6506
imp 898 6507
all 6508
+ 6455 6458
= 6510 8
+ 61 6455
+ 54 6458
+ 6512 6513
= 6514 372
imp 6511 6515
imp 911 6516
all 6517
all 6518
+ 6473 113
= 6520 8
+ 61 6473
+ 6522 918
= 6523 372
imp 6521 6524
imp 911 6525
all 6526
all 6527
all 6528
spec 934 6409 947
spec 6529 6413 6530
spec 6519 57 6531
spec 6509 6157 6532
spec 6500 8 6533
mp 898 6534 953
+ 6408 6412
= 6536 6156
+ 6421 6424
= 6538 6164
+ 54 6421
+ 54 6424
+ 6540 6541
= 6542 6265
imp 6539 6543
imp 1000 6544
+ 6437 6440
= 6546 8
+ 54 6437
+ 54 6440
+ 6548 6549
= 6550 1016
imp 6547 6551
imp 1000 6552
all 6553
+ 6454 6457
= 6555 8
+ 54 6454
+ 54 6457
+ 6557 6558
= 6559 372
imp 6556 6560
imp 1021 6561
all 6562
all 6563
+ 6472 113
= 6565 8
+ 54 6472
+ 6567 918
= 6568 372
imp 6566 6569
imp 1021 6570
all 6571
all 6572
all 6573
spec 1052 6408 1053
spec 6574 6412 6575
spec 6564 1 6576
spec 6554 6156 6577
spec 6545 20 6578
mp 1000 6579 1059
+ 6407 3575
= 6581 6155
+ 6420 3587
= 6583 6163
+ 54 6420
+ 61 3587
+ 6585 6586
= 6587 6307
imp 6584 6588
imp 810 6589
+ 6436 3603
= 6591 8
+ 54 6436
+ 61 3603
+ 6593 6594
= 6595 833
imp 6592 6596
imp 810 6597
all 6598
+ 6453 3620
= 6600 8
+ 54 6453
+ 61 3620
+ 6602 6603
= 6604 372
imp 6601 6605
imp 838 6606
all 6607
all 6608
+ 6471 113
= 6610 8
+ 54 6471
+ 6612 858
= 6613 372
imp 6611 6614
imp 838 6615
all 6616
all 6617
all 6618
spec 874 6407 887
spec 6619 3575 6620
spec 6609 57 6621
spec 6599 6155 6622
spec 6590 113 6623
mp 810 6624 893
+ 6406 3198
= 6626 2147
+ 6419 3213
= 6628 2166
+ 54 6419
+ 6630 3795
= 6631 6345
imp 6629 6632
imp 1000 6633
+ 6435 3231
= 6635 8
+ 54 6435
+ 6637 3803
= 6638 1016
imp 6636 6639
imp 1000 6640
all 6641
+ 6452 3250
= 6643 8
+ 54 6452
+ 6645 3812
= 6646 372
imp 6644 6647
imp 1021 6648
all 6649
all 6650
+ 6470 113
= 6652 8
+ 54 6470
+ 6654 918
= 6655 372
imp 6653 6656
imp 1021 6657
all 6658
all 6659
all 6660
spec 1052 6406 1053
spec 6661 3198 6662
spec 6651 1 6663
spec 6642 2147 6664
spec 6634 128 6665
mp 1000 6666 1059
+ 54 2165
+ 6668 3477
= 6669 2451
imp 2767 6670
imp 810 6671
+ 54 2194
+ 6673 3485
= 6674 833
imp 2774 6675
imp 810 6676
all 6677
+ 54 2217
+ 6679 3494
= 6680 372
imp 2782 6681
imp 838 6682
all 6683
all 6684
+ 54 2241
+ 6686 858
= 6687 372
imp 2478 6688
imp 838 6689
all 6690
all 6691
all 6692
spec 874 2146 887
spec 6693 2535 6694
spec 6685 57 6695
spec 6678 2146 6696
spec 6672 237 6697
mp 810 6698 893
mp 2765 6699 2813
mp 6627 6667 6700
mp 6582 6625 6701
mp 6537 6580 6702
mp 6492 6535 6703
mp 6418 6490 6704
= 2005 6415
= 2052 6411
+ 803 6423
= 2040 6708
= 2041 0
+ 6708 0
= 2042 6711
imp 6710 6712
imp 6709 6713
= 2074 8
= 2075 0
= 2076 11
imp 6716 6717
imp 6715 6718
all 6719
= 2103 8
+ 2103 20
= 6722 11
imp 281 6723
imp 6721 6724
all 6725
all 6726
spec 351 2052 700
spec 6727 2005 6728
spec 6720 6411 6729
spec 6714 6415 6730
= 2040 0
+ 4478 2160
+ 3208 2159
= 6734 6410
+ 3222 2177
= 6736 6423
+ 4489 2187
= 6738 6429
imp 6737 6739
imp 1000 6740
+ 3240 2206
= 6742 8
+ 4499 2210
= 6744 1016
imp 6743 6745
imp 1000 6746
all 6747
+ 3259 2229
= 6749 8
+ 4510 2233
= 6751 372
imp 6750 6752
imp 1021 6753
all 6754
all 6755
+ 4525 918
= 6757 372
imp 4524 6758
imp 1021 6759
all 6760
all 6761
all 6762
spec 1052 3208 1053
spec 6763 2159 6764
spec 6756 1 6765
spec 6748 6410 6766
spec 6741 0 6767
mp 1000 6768 1059
+ 3207 2158
= 6770 6409
+ 3221 2176
= 6772 6422
+ 3298 2268
= 6774 6495
imp 6773 6775
imp 810 6776
+ 3239 2205
= 6778 8
+ 3306 2277
= 6780 833
imp 6779 6781
imp 810 6782
all 6783
+ 3258 2228
= 6785 8
+ 3315 2286
= 6787 372
imp 6786 6788
imp 838 6789
all 6790
all 6791
+ 4567 858
= 6793 372
imp 4566 6794
imp 838 6795
all 6796
all 6797
all 6798
spec 874 3207 887
spec 6799 2158 6800
spec 6792 57 6801
spec 6784 6409 6802
spec 6777 8 6803
mp 810 6804 893
+ 3206 2157
= 6806 6408
+ 3220 2175
= 6808 6421
+ 3343 2314
= 6810 6540
imp 6809 6811
imp 1000 6812
+ 3238 2204
= 6814 8
+ 3351 2323
= 6816 1016
imp 6815 6817
imp 1000 6818
all 6819
+ 3257 2227
= 6821 8
+ 3360 2332
= 6823 372
imp 6822 6824
imp 1021 6825
all 6826
all 6827
spec 4616 2157 4617
spec 6828 1 6829
spec 6820 6408 6830
spec 6813 20 6831
mp 1000 6832 1059
+ 3205 2156
= 6834 6407
+ 3219 2174
= 6836 6420
+ 3388 2360
= 6838 6585
imp 6837 6839
imp 1000 6840
+ 3237 2203
= 6842 8
+ 3396 2369
= 6844 1016
imp 6843 6845
imp 1000 6846
all 6847
+ 3256 2226
= 6849 8
+ 3405 2378
= 6851 372
imp 6850 6852
imp 1021 6853
all 6854
all 6855
spec 4655 2156 4656
spec 6856 1 6857
spec 6848 6407 6858
spec 6841 113 6859
mp 1000 6860 1059
+ 3204 2155
= 6862 6406
+ 3218 2173
= 6864 6419
+ 3433 2406
= 6866 6630
imp 6865 6867
imp 1000 6868
+ 3236 2202
= 6870 8
+ 3441 2415
= 6872 1016
imp 6871 6873
imp 1000 6874
all 6875
+ 3255 2225
= 6877 8
+ 3450 2424
= 6879 372
imp 6878 6880
imp 1021 6881
all 6882
all 6883
spec 4694 2155 4695
spec 6884 1 6885
spec 6876 6406 6886
spec 6869 128 6887
mp 1000 6888 1059
+ 3478 2452
= 6890 6668
imp 3101 6891
imp 1000 6892
+ 3486 2461
= 6894 1016
imp 3108 6895
imp 1000 6896
all 6897
+ 3495 2470
= 6899 372
imp 3116 6900
imp 1021 6901
all 6902
all 6903
spec 4731 2154 4732
spec 6904 1 6905
spec 6898 2146 6906
spec 6893 237 6907
mp 1000 6908 1059
mp 3099 6909 3166
mp 6863 6889 6910
mp 6835 6861 6911
mp 6807 6833 6912
mp 6771 6805 6913
mp 6735 6769 6914
= 742 2160
= 2040 4767
imp 992 6917
imp 4766 6918
= 2074 11
imp 1455 6920
imp 4771 6921
all 6922
spec 4781 742 4782
spec 6923 4478 6924
spec 6919 2160 6925
mp 4764 6926 4883
mp 6916 6927 5365
subst 6732 6733 6411 6915 6928
mp 6707 6731 6929
+ 3914 3579
+ 3913 3578
= 6932 6414
+ 3923 3590
= 6934 6426
+ 3927 3594
= 6936 6430
imp 6935 6937
imp 1000 6938
+ 3937 3606
= 6940 8
+ 3941 3610
= 6942 1016
imp 6941 6943
imp 1000 6944
all 6945
+ 3952 3623
= 6947 8
+ 3956 3627
= 6949 372
imp 6948 6950
imp 1021 6951
all 6952
all 6953
+ 2200 3634
+ 2164 6955
+ 2153 6956
+ 1033 6957
+ 6958 113
= 6959 8
+ 54 6958
+ 6961 918
= 6962 372
imp 6960 6963
imp 1021 6964
all 6965
all 6966
all 6967
spec 1052 3913 1053
spec 6968 3578 6969
spec 6954 1 6970
spec 6946 6414 6971
spec 6939 0 6972
mp 1000 6973 1059
+ 3912 3577
= 6975 6413
+ 3922 3589
= 6977 6425
+ 3987 3660
= 6979 6496
imp 6978 6980
imp 1000 6981
+ 3936 3605
= 6983 8
+ 3995 3668
= 6985 1016
imp 6984 6986
imp 1000 6987
all 6988
+ 3951 3622
= 6990 8
+ 4004 3677
= 6992 372
imp 6991 6993
imp 1021 6994
all 6995
all 6996
+ 6957 113
= 6998 8
+ 54 6957
+ 7000 918
= 7001 372
imp 6999 7002
imp 1021 7003
all 7004
all 7005
all 7006
spec 1052 3912 1053
spec 7007 3577 7008
spec 6997 1 7009
spec 6989 6413 7010
spec 6982 8 7011
mp 1000 7012 1059
+ 3911 3576
= 7014 6412
+ 3921 3588
= 7016 6424
+ 4032 3705
= 7018 6541
imp 7017 7019
imp 1000 7020
+ 3935 3604
= 7022 8
+ 4040 3713
= 7024 1016
imp 7023 7025
imp 1000 7026
all 7027
+ 3950 3621
= 7029 8
+ 4049 3722
= 7031 372
imp 7030 7032
imp 1021 7033
all 7034
all 7035
+ 6956 113
= 7037 8
+ 54 6956
+ 7039 918
= 7040 372
imp 7038 7041
imp 1021 7042
all 7043
all 7044
all 7045
spec 1052 3911 1053
spec 7046 3576 7047
spec 7036 1 7048
spec 7028 6412 7049
spec 7021 20 7050
mp 1000 7051 1059
+ 2537 3575
= 7053 3575
+ 2549 3587
= 7055 3587
+ 4077 3750
= 7057 6586
imp 7056 7058
imp 898 7059
+ 2565 3603
= 7061 8
+ 4085 3758
= 7063 833
imp 7062 7064
imp 898 7065
all 7066
+ 2582 3620
= 7068 8
+ 4094 3767
= 7070 372
imp 7069 7071
imp 911 7072
all 7073
all 7074
+ 6955 113
= 7076 8
+ 61 6955
+ 7078 918
= 7079 372
imp 7077 7080
imp 911 7081
all 7082
all 7083
all 7084
spec 934 2537 947
spec 7085 3575 7086
spec 7075 57 7087
spec 7067 3575 7088
spec 7060 113 7089
mp 898 7090 953
+ 2737 3795
= 7092 3795
imp 3793 7093
imp 1000 7094
+ 2744 3803
= 7096 1016
imp 3801 7097
imp 1000 7098
all 7099
+ 2752 3812
= 7101 372
imp 3810 7102
imp 1021 7103
all 7104
all 7105
+ 54 3634
+ 7107 918
= 7108 372
imp 3820 7109
imp 1021 7110
all 7111
all 7112
all 7113
spec 1052 2536 1053
spec 7114 3198 7115
spec 7106 1 7116
spec 7100 3198 7117
spec 7095 128 7118
mp 1000 7119 1059
mp 3791 7120 3875
mp 7054 7091 7121
mp 7015 7052 7122
mp 6976 7013 7123
mp 6933 6974 7124
= 128 4303
+ 4303 0
= 2041 7127
imp 1949 7128
imp 7126 7129
= 237 8
= 2075 11
imp 3890 7132
imp 7131 7133
all 7134
+ 362 20
= 7136 11
imp 281 7137
imp 637 7138
all 7139
all 7140
spec 351 113 700
spec 7141 237 7142
spec 7135 3914 7143
spec 7130 3579 7144
mp 4177 7145 4380
mp 3881 7146 4474
subst 6710 6931 6415 7125 7147
mp 6706 6930 7148
subst 6405 6416 6159 6705 7149
mp 6382 6404 7150
mp 4178 7151 4301
subst 6154 6160 6030 6381 7152
mp 6131 6153 7153
mp 4763 7154 4942
subst 6029 6031 5924 6130 7155
mp 6006 6028 7156
mp 2820 7157 5059
subst 5909 5925 5680 6005 7158
mp 5908 5922 7159
subst 5678 5681 2143 5907 7160
spec 353 2056 700
subst 5675 5676 2143 7161 7162
mp 5651 5674 7163
= 1 4480
spec 1851 4480 1852
= 1 4479
spec 1856 4479 1857
= 1 2538
= 1 1125
imp 1849 7170
spec 4958 1 4959
spec 7171 2538 7172
= 1 2537
= 1 4955
imp 1849 7175
spec 4968 1 4969
spec 7176 2537 7177
= 1 2536
= 1 4965
imp 1849 7180
spec 4978 1 4979
spec 7181 2536 7182
= 1 2535
= 1 4975
imp 1849 7185
spec 4988 1 4989
spec 7186 2535 7187
= 1 4985
imp 1849 7189
spec 4997 1 4998
spec 7190 1 7191
mp 1854 7192 1860
mp 7184 7188 7193
mp 7179 7183 7194
mp 7174 7178 7195
mp 7169 7173 7196
mp 7167 7168 7197
mp 7165 7166 7198
mp 5650 7164 7199
subst 2135 5373 2143 5649 7200
subst 2135 2143 2126 5371 7201
mp 2132 2133 7202
intro 7203
mp 2073 2130 7204
+ 2063 0
= 7206 2044
imp 7207 95
all 7208
imp 7209 95
+ 2086 0
= 7211 2078
imp 7212 95
all 7213
imp 7214 95
+ 2078 8
= 2092 7216
imp 7217 95
all 7218
imp 7219 95
imp 1526 7220
imp 7215 7221
+ 2519 0
= 7223 2107
imp 7224 95
all 7225
imp 7226 95
+ 2521 0
+ 2107 8
= 7228 7229
imp 7230 95
all 7231
imp 7232 95
imp 109 7233
imp 7227 7234
all 7235
+ 1941 565
+ 533 128
+ 7237 7238
+ 7239 57
+ 7240 362
+ 7241 0
= 7242 113
imp 7243 95
all 7244
imp 7245 95
+ 7241 20
+ 7247 0
= 7248 136
imp 7249 95
all 7250
imp 7251 95
imp 109 7252
imp 7246 7253
all 7254
all 7255
spec 145 2125 700
spec 7256 2055 7257
spec 7236 9 7258
spec 7222 20 7259
+ 2062 0
= 7261 2043
imp 7262 95
all 7263
imp 7264 95
+ 2085 0
= 7266 2077
imp 7267 95
all 7268
imp 7269 95
+ 2077 8
= 7211 7271
imp 7272 95
all 7273
imp 7274 95
imp 2029 7275
imp 7270 7276
+ 2518 0
= 7278 2106
imp 7279 95
all 7280
imp 7281 95
+ 2834 0
+ 2106 8
= 7283 7284
imp 7285 95
all 7286
imp 7287 95
imp 109 7288
imp 7282 7289
all 7290
+ 7240 0
= 7292 113
imp 7293 95
all 7294
imp 7295 95
+ 7240 20
+ 7297 0
= 7298 136
imp 7299 95
all 7300
imp 7301 95
imp 109 7302
imp 7296 7303
all 7304
all 7305
spec 145 2124 700
spec 7306 2054 7307
spec 7291 20 7308
spec 7277 0 7309
= 221 237
imp 7311 95
all 7312
imp 7313 95
+ 2061 0
= 7315 2042
imp 7316 95
all 7317
imp 7318 95
+ 2084 0
= 7320 2076
imp 7321 95
all 7322
imp 7323 95
+ 2076 8
= 7266 7325
imp 7326 95
all 7327
imp 7328 95
imp 225 7329
imp 7324 7330
+ 2517 0
= 7332 2105
imp 7333 95
all 7334
imp 7335 95
+ 3187 0
+ 2105 8
= 7337 7338
imp 7339 95
all 7340
imp 7341 95
imp 109 7342
imp 7336 7343
all 7344
+ 7239 0
= 7346 113
imp 7347 95
all 7348
imp 7349 95
+ 7239 20
+ 7351 0
= 7352 136
imp 7353 95
all 7354
imp 7355 95
imp 109 7356
imp 7350 7357
all 7358
all 7359
spec 145 2123 700
spec 7360 2053 7361
spec 7345 57 7362
spec 7331 128 7363
+ 2060 0
= 7365 2041
imp 7366 95
all 7367
imp 7368 95
+ 2059 0
= 7370 2040
imp 7371 95
all 7372
imp 7373 95
+ 2082 0
= 7375 2074
imp 7376 95
all 7377
imp 7378 95
+ 2083 0
= 7380 8
imp 7381 95
all 7382
imp 7383 95
+ 2074 8
= 7320 7385
imp 7386 95
all 7387
imp 7388 95
imp 7384 7389
imp 7379 7390
+ 2515 0
= 7392 2103
imp 7393 95
all 7394
imp 7395 95
+ 3559 0
+ 2103 8
= 7397 7398
imp 7399 95
all 7400
imp 7401 95
imp 109 7402
imp 7396 7403
all 7404
+ 7237 0
= 7406 113
imp 7407 95
all 7408
imp 7409 95
+ 7237 20
+ 7411 0
= 7412 136
imp 7413 95
all 7414
imp 7415 95
imp 109 7416
imp 7410 7417
all 7418
all 7419
spec 145 2122 700
spec 7420 2052 7421
spec 7405 658 7422
spec 7391 2005 7423
= 658 735
imp 7425 95
all 7426
imp 7427 95
+ 2058 0
= 7429 546
imp 7430 95
all 7431
imp 7432 95
+ 363 0
= 7434 538
imp 7435 95
all 7436
imp 7437 95
= 560 8
imp 7439 95
all 7440
imp 7441 95
+ 538 8
= 7375 7443
imp 7444 95
all 7445
imp 7446 95
imp 7442 7447
imp 7438 7448
+ 1930 0
= 7450 565
imp 7451 95
all 7452
imp 7453 95
+ 3896 0
= 7455 605
imp 7456 95
all 7457
imp 7458 95
imp 109 7459
imp 7454 7460
all 7461
+ 1941 0
= 7463 113
imp 7464 95
all 7465
imp 7466 95
+ 1941 20
+ 7468 0
= 7469 136
imp 7470 95
all 7471
imp 7472 95
imp 109 7473
imp 7467 7474
all 7475
all 7476
spec 145 365 700
spec 7477 362 7478
spec 7462 237 7479
spec 7449 742 7480
= 7434 8
imp 7482 95
all 7483
imp 7484 95
imp 3906 7485
spec 111 365 700
spec 7486 362 7487
mp 2015 7488 700
mp 7433 7481 7489
= 237 742
imp 1949 7442
spec 111 237 700
spec 7492 742 7493
= 0 735
refl 742
law 7496
subst 7495 742 237 700 7497
mp 7491 7494 7498
mp 7428 7490 7499
mp 7374 7424 7500
imp 3547 7384
spec 111 658 700
spec 7502 2005 7503
mp 2016 7504 700
mp 7369 7501 7505
mp 7319 7364 7506
= 57 128
imp 1115 225
spec 111 57 700
spec 7509 128 7510
= 0 237
refl 128
law 7513
subst 7512 128 57 700 7514
mp 7508 7511 7515
mp 7314 7507 7516
mp 7265 7310 7517
imp 1100 2029
spec 111 20 700
spec 7519 0 7520
mp 281 7521 700
mp 122 7518 7522
mp 7210 7260 7523
mp 303 7524 700
mp 2069 7205 7525
mp 2051 2057 7526
intro 7527
mp 2038 2039 7528
mp 118 2037 7529
= 259 20
imp 7531 95
all 7532
imp 7533 95
imp 7534 95
= 236 8
imp 7536 95
all 7537
imp 7538 95
imp 7539 95
imp 7540 2033
spec 343 20 700
spec 7541 8 7542
+ 2063 20
s 7544
+ 7545 0
= 7546 7544
imp 7547 95
all 7548
imp 7549 95
+ 2125 8
spec 173 7551 700
+ 2044 258
+ 7553 0
= 7554 7544
imp 7555 95
all 7556
imp 7557 95
= 7546 7553
imp 7559 95
all 7560
imp 7561 95
+ 2086 113
s 7563
+ 7564 0
+ 2078 235
= 7565 7566
imp 7567 95
all 7568
imp 7569 95
+ 7566 0
= 7571 8
imp 7572 95
all 7573
imp 7574 95
= 7565 8
imp 7576 95
all 7577
imp 7578 95
imp 7575 7579
imp 7570 7580
+ 2519 128
s 7582
+ 7583 0
= 7584 20
imp 7585 95
all 7586
imp 7587 95
= 7584 8
imp 7589 95
all 7590
imp 7591 95
imp 109 7592
imp 7588 7593
all 7594
+ 2055 160
s 7551
spec 126 7597 700
spec 7595 7596 7598
spec 7581 7551 7599
+ 7597 1
= 7601 7596
spec 7560 1 700
+ 7545 1
= 7604 0
= 0 7553
= 7553 0
+ 811 2157
+ 803 7608
+ 54 7609
+ 5924 7610
+ 5923 7609
= 7612 2142
+ 824 2175
+ 355 7614
+ 5928 7615
= 7616 2184
+ 54 7615
+ 5931 7618
= 7619 2189
imp 7617 7620
imp 898 7621
+ 839 2204
+ 826 7623
+ 5936 7624
= 7625 8
+ 54 7624
+ 5939 7627
= 7628 833
imp 7626 7629
imp 898 7630
all 7631
+ 853 2227
+ 841 7633
+ 5945 7634
= 7635 8
+ 54 7634
+ 5948 7637
= 7638 372
imp 7636 7639
imp 911 7640
all 7641
all 7642
spec 5965 7609 5966
spec 7643 57 7644
spec 7632 2142 7645
spec 7622 0 7646
mp 898 7647 953
+ 2532 7608
= 7649 2141
+ 2545 7614
= 7651 2183
+ 54 7614
+ 5972 7653
= 7654 2270
imp 7652 7655
imp 898 7656
+ 2561 7623
= 7658 8
+ 54 7623
+ 5977 7660
= 7661 833
imp 7659 7662
imp 898 7663
all 7664
+ 2578 7633
= 7666 8
+ 54 7633
+ 5983 7668
= 7669 372
imp 7667 7670
imp 911 7671
all 7672
all 7673
spec 5997 7608 5998
spec 7674 57 7675
spec 7665 2141 7676
spec 7657 8 7677
mp 898 7678 953
+ 61 2175
+ 2663 7680
= 7681 2316
imp 2312 7682
imp 810 7683
+ 61 2204
+ 2671 7685
= 7686 833
imp 2321 7687
imp 810 7688
all 7689
+ 61 2227
+ 2680 7691
= 7692 372
imp 2330 7693
imp 838 7694
all 7695
all 7696
spec 2695 2157 2696
spec 7697 57 7698
spec 7690 2140 7699
spec 7684 20 7700
mp 810 7701 893
mp 2310 7702 2498
mp 7650 7679 7703
mp 7613 7648 7704
= 160 7610
= 7553 6009
imp 1671 7707
imp 6008 7708
= 235 0
= 7566 11
imp 7710 7711
imp 6013 7712
all 7713
spec 6024 160 6025
spec 7714 5924 7715
spec 7709 7610 7716
mp 6006 7717 7156
+ 2853 2541
+ 2852 2540
= 7720 7609
+ 2863 2552
= 7722 7615
+ 2867 2556
= 7724 7618
imp 7723 7725
imp 1000 7726
+ 2878 2568
= 7728 8
+ 2882 2572
= 7730 1016
imp 7729 7731
imp 1000 7732
all 7733
+ 2894 2585
= 7735 8
+ 2898 2589
= 7737 372
imp 7736 7738
imp 1021 7739
all 7740
all 7741
spec 5110 2540 5111
spec 7742 1 7743
spec 7734 7609 7744
spec 7727 0 7745
mp 1000 7746 1059
+ 2158 2539
= 7748 7608
+ 2176 2551
= 7750 7614
+ 2932 2619
= 7752 7653
imp 7751 7753
imp 1000 7754
+ 2205 2567
= 7756 8
+ 2940 2627
= 7758 1016
imp 7757 7759
imp 1000 7760
all 7761
+ 2228 2584
= 7763 8
+ 2949 2636
= 7765 372
imp 7764 7766
imp 1021 7767
all 7768
all 7769
+ 5145 918
= 7771 372
imp 5144 7772
imp 1021 7773
all 7774
all 7775
all 7776
spec 1052 2158 1053
spec 7777 2539 7778
spec 7770 1 7779
spec 7762 7608 7780
spec 7755 8 7781
mp 1000 7782 1059
+ 2314 2664
= 7784 7680
imp 5162 7785
imp 810 7786
+ 2323 2672
= 7788 833
imp 5168 7789
imp 810 7790
all 7791
+ 2332 2681
= 7793 372
imp 5175 7794
imp 838 7795
all 7796
all 7797
spec 5784 2538 5785
spec 7798 57 7799
spec 7792 2157 7800
spec 7787 20 7801
mp 810 7802 893
mp 5160 7803 5320
mp 7749 7783 7804
mp 7721 7747 7805
= 579 5327
imp 1100 7807
imp 5326 7808
= 772 11
imp 646 7810
imp 1099 7811
all 7812
spec 1109 20 1110
spec 7813 2853 7814
spec 7809 2541 7815
mp 3173 7816 5007
mp 2820 7817 5059
subst 1455 7719 7610 7806 7818
spec 353 20 700
subst 1671 735 7610 7819 7820
mp 7706 7718 7821
subst 7607 7611 2143 7705 7822
refl 7596
law 7824
subst 7606 7596 2143 7823 7825
= 7597 2143
= 7545 5652
= 7604 5654
imp 1849 7829
imp 7828 7830
= 7564 8
+ 7564 1
= 7833 11
imp 1849 7834
imp 7832 7835
all 7836
= 7583 8
+ 7583 20
= 7839 11
imp 281 7840
imp 7838 7841
all 7842
all 7843
spec 351 7597 700
spec 7844 1 7845
spec 7837 2143 7846
spec 7831 5372 7847
= 7545 0
+ 57 7551
+ 57 7544
= 7851 0
= 7551 5680
= 7544 0
= 7851 5327
imp 7854 7855
imp 5326 7856
= 7563 0
+ 57 7563
= 7859 11
imp 7858 7860
imp 1099 7861
all 7862
spec 1109 7551 1110
spec 7863 2853 7864
spec 7857 5680 7865
mp 3173 7866 5007
+ 2152 5064
+ 2151 5063
= 7869 5679
+ 2170 5068
= 7871 5684
+ 2186 5071
= 7873 5687
imp 7872 7874
imp 898 7875
+ 2199 5076
= 7877 8
+ 2209 5079
= 7879 833
imp 7878 7880
imp 898 7881
all 7882
+ 2222 5085
= 7884 8
+ 2232 5088
= 7886 372
imp 7885 7887
imp 911 7888
all 7889
all 7890
spec 2256 5063 2257
spec 7891 57 7892
spec 7883 5679 7893
spec 7876 0 7894
mp 898 7895 953
+ 2150 4479
= 7897 2150
+ 2169 4485
= 7899 2169
+ 2267 5121
= 7901 5728
imp 7900 7902
imp 810 7903
+ 2198 4495
= 7905 8
+ 2276 5128
= 7907 833
imp 7906 7908
imp 810 7909
all 7910
+ 2221 4506
= 7912 8
+ 2285 5136
= 7914 372
imp 7913 7915
imp 838 7916
all 7917
all 7918
spec 2302 4479 2303
spec 7919 57 7920
spec 7911 2150 7921
spec 7904 8 7922
mp 810 7923 893
+ 2313 4585
= 7925 2313
imp 2662 7926
imp 898 7927
+ 2322 4592
= 7929 833
imp 2670 7930
imp 898 7931
all 7932
+ 2331 4600
= 7934 372
imp 2679 7935
imp 911 7936
all 7937
all 7938
spec 2348 2538 2349
spec 7939 57 7940
spec 7933 2149 7941
spec 7928 20 7942
mp 898 7943 953
mp 2660 7944 2816
mp 7898 7924 7945
mp 7870 7896 7946
= 7544 2506
imp 281 7948
imp 2505 7949
= 7563 11
imp 1100 7951
imp 2510 7952
all 7953
spec 2526 8 2527
spec 7954 2152 7955
spec 7950 5064 7956
mp 2503 7957 5061
mp 5324 7958 5363
subst 7854 7868 5680 7947 7959
mp 7853 7867 7960
subst 7852 5681 2143 5907 7961
spec 353 7551 700
subst 7849 7850 2143 7962 7963
mp 7827 7848 7964
mp 5650 7965 7199
subst 7605 5373 2143 5649 7966
subst 7605 2143 7596 7826 7967
mp 7602 7603 7968
intro 7969
mp 7562 7600 7970
+ 2044 0
= 7972 2063
imp 7973 95
all 7974
imp 7975 95
+ 2078 0
= 7977 2086
imp 7978 95
all 7979
imp 7980 95
+ 2086 8
= 7571 7982
imp 7983 95
all 7984
imp 7985 95
imp 7539 7986
imp 7981 7987
+ 2107 0
= 7989 2519
imp 7990 95
all 7991
imp 7992 95
+ 6019 0
+ 2519 8
= 7994 7995
imp 7996 95
all 7997
imp 7998 95
imp 109 7999
imp 7993 8000
all 8001
+ 533 935
+ 546 565
+ 8003 8004
+ 8005 538
+ 8006 128
+ 8007 0
= 8008 113
imp 8009 95
all 8010
imp 8011 95
+ 8007 20
+ 8013 0
= 8014 136
imp 8015 95
all 8016
imp 8017 95
imp 109 8018
imp 8012 8019
all 8020
all 8021
spec 145 2055 700
spec 8022 2125 8023
spec 8002 160 8024
spec 7988 8 8025
+ 2043 0
= 8027 2062
imp 8028 95
all 8029
imp 8030 95
+ 2077 0
= 8032 2085
imp 8033 95
all 8034
imp 8035 95
+ 2085 8
= 7977 8037
imp 8038 95
all 8039
imp 8040 95
imp 109 8041
imp 8036 8042
+ 2106 0
= 8044 2518
imp 8045 95
all 8046
imp 8047 95
+ 6144 0
+ 2518 8
= 8049 8050
imp 8051 95
all 8052
imp 8053 95
imp 109 8054
imp 8048 8055
all 8056
+ 8006 0
= 8058 113
imp 8059 95
all 8060
imp 8061 95
+ 8006 20
+ 8063 0
= 8064 136
imp 8065 95
all 8066
imp 8067 95
imp 109 8068
imp 8062 8069
all 8070
all 8071
spec 145 2054 700
spec 8072 2124 8073
spec 8057 0 8074
spec 8043 20 8075
= 663 57
imp 8077 95
all 8078
imp 8079 95
+ 2042 0
= 8081 2061
imp 8082 95
all 8083
imp 8084 95
+ 2076 0
= 8086 2084
imp 8087 95
all 8088
imp 8089 95
= 658 8
imp 8091 95
all 8092
imp 8093 95
+ 2084 8
= 8032 8095
imp 8096 95
all 8097
imp 8098 95
imp 8094 8099
imp 8090 8100
+ 2105 0
= 8102 2517
imp 8103 95
all 8104
imp 8105 95
+ 6395 0
+ 2517 8
= 8107 8108
imp 8109 95
all 8110
imp 8111 95
imp 109 8112
imp 8106 8113
all 8114
+ 8005 0
= 8116 113
imp 8117 95
all 8118
imp 8119 95
+ 8005 20
+ 8121 0
= 8122 136
imp 8123 95
all 8124
imp 8125 95
imp 109 8126
imp 8120 8127
all 8128
all 8129
spec 145 2053 700
spec 8130 2123 8131
spec 8115 128 8132
spec 8101 57 8133
+ 2041 0
= 8135 2060
imp 8136 95
all 8137
imp 8138 95
+ 2040 0
= 8140 2059
imp 8141 95
all 8142
imp 8143 95
+ 2074 0
= 8145 2082
imp 8146 95
all 8147
imp 8148 95
+ 2075 0
= 8150 8
imp 8151 95
all 8152
imp 8153 95
+ 2082 8
= 8086 8155
imp 8156 95
all 8157
imp 8158 95
imp 8154 8159
imp 8149 8160
+ 2103 0
= 8162 2515
imp 8163 95
all 8164
imp 8165 95
+ 6722 0
+ 2515 8
= 8167 8168
imp 8169 95
all 8170
imp 8171 95
imp 109 8172
imp 8166 8173
all 8174
+ 8003 0
= 8176 113
imp 8177 95
all 8178
imp 8179 95
+ 8003 20
+ 8181 0
= 8182 136
imp 8183 95
all 8184
imp 8185 95
imp 109 8186
imp 8180 8187
all 8188
all 8189
spec 145 2052 700
spec 8190 2122 8191
spec 8175 2005 8192
spec 8161 658 8193
+ 735 0
= 8195 362
imp 8196 95
all 8197
imp 8198 95
= 560 2058
imp 8200 95
all 8201
imp 8202 95
= 649 363
imp 8204 95
all 8205
imp 8206 95
+ 579 0
= 8208 8
imp 8209 95
all 8210
imp 8211 95
+ 363 8
= 8145 8213
imp 8214 95
all 8215
imp 8216 95
imp 8212 8217
imp 8207 8218
= 582 1930
imp 8220 95
all 8221
imp 8222 95
+ 593 0
+ 1930 8
= 8224 8225
imp 8226 95
all 8227
imp 8228 95
imp 109 8229
imp 8223 8230
all 8231
= 568 113
imp 8233 95
all 8234
imp 8235 95
+ 533 20
+ 8237 0
= 8238 136
imp 8239 95
all 8240
imp 8241 95
imp 109 8242
imp 8236 8243
all 8244
all 8245
spec 145 362 700
spec 8246 365 8247
spec 8232 742 8248
spec 8219 237 8249
= 362 365
= 649 8
imp 8252 95
all 8253
imp 8254 95
imp 3890 8255
spec 111 362 700
spec 8256 365 8257
= 0 2058
refl 365
law 8260
subst 8259 365 362 700 8261
mp 8251 8258 8262
mp 8203 8250 8263
imp 992 8212
spec 111 742 700
spec 8265 237 8266
mp 2003 8267 700
mp 8199 8264 8268
mp 8144 8194 8269
= 2005 658
imp 6710 8154
spec 111 2005 700
spec 8272 658 8273
= 0 2060
refl 658
law 8276
subst 8275 658 2005 700 8277
mp 8271 8274 8278
mp 8139 8270 8279
mp 8085 8134 8280
imp 1934 8094
spec 111 128 700
spec 8282 57 8283
mp 1992 8284 700
mp 8080 8281 8285
mp 8031 8076 8286
spec 111 0 700
spec 110 20 8288
refl 20
law 8290
subst 317 20 0 700 8291
mp 494 8289 8292
mp 510 8287 8293
mp 7976 8026 8294
mp 7534 8295 700
mp 7558 7971 8296
mp 7550 7552 8297
intro 8298
mp 7535 7543 8299
mp 211 7530 8300
intro 8301
intro 8302
intro 8303
intro 8304
intro 8305
gen 8306
gen 8307
gen 8308
gen 8309
gen 8310
gen 8311
gen 8312
spec 2025 565 8313
spec 2014 538 8314
spec 2000 362 8315
spec 1985 237 8316
spec 1970 128 8317
spec 1955 113 8318
spec 1940 0 8319
mp 566 8320 700
mp 580 8321 700
mp 615 8322 700
mp 690 8323 700
mp 646 8324 700
intro 8325
= 702 533
imp 8327 95
all 8328
imp 8329 95
= 713 1942
imp 8331 95
all 8332
imp 8333 95
= 11 1942
imp 8335 95
all 8336
imp 8337 95
+ 8 533
s 8339
+ 8340 0
+ 1942 1942
= 8341 8342
imp 8343 95
all 8344
imp 8345 95
imp 8338 8346
imp 8334 8347
= 161 1957
imp 8349 95
all 8350
imp 8351 95
= 11 1957
imp 8353 95
all 8354
imp 8355 95
+ 8 20
s 8357
+ 8358 0
+ 1957 1957
= 8359 8360
imp 8361 95
all 8362
imp 8363 95
imp 8356 8364
imp 8352 8365
all 8366
+ 113 113
= 8359 8368
imp 8369 95
all 8370
imp 8371 95
imp 510 8372
imp 303 8373
all 8374
all 8375
+ 8368 0
= 8377 8357
imp 8378 95
all 8379
imp 8380 95
imp 8381 95
+ 128 128
+ 8383 0
= 8384 8
imp 8385 95
all 8386
imp 8387 95
imp 8388 95
= 10 8383
imp 8390 95
all 8391
imp 8392 95
imp 8389 8393
+ 20 20
spec 233 8395 700
spec 8394 16 8396
+ 8368 8357
s 8398
+ 8399 0
= 8400 8398
imp 8401 95
all 8402
imp 8403 95
+ 8395 16
spec 173 8405 700
+ 160 8
+ 8407 8368
+ 8408 0
= 8409 8398
imp 8410 95
all 8411
imp 8412 95
= 8400 8408
imp 8414 95
all 8415
imp 8416 95
+ 20 113
+ 8383 8418
s 8419
+ 8420 0
+ 258 20
+ 8422 8383
= 8421 8423
imp 8424 95
all 8425
imp 8426 95
+ 8423 0
= 8428 8
imp 8429 95
all 8430
imp 8431 95
= 8421 8
imp 8433 95
all 8434
imp 8435 95
imp 8432 8436
imp 8427 8437
+ 237 237
+ 113 128
+ 8439 8440
s 8441
+ 8442 0
= 8443 20
imp 8444 95
all 8445
imp 8446 95
= 8443 8
imp 8448 95
all 8449
imp 8450 95
imp 109 8451
imp 8447 8452
all 8453
+ 10 8395
s 8405
spec 126 8456 700
spec 8454 8455 8457
spec 8438 8405 8458
+ 8456 1
= 8460 8455
spec 8415 1 700
+ 8399 1
= 8463 0
* 631 20
+ 8465 57
+ 796 8466
+ 61 8467
= 0 8408
= 8408 0
+ 61 1718
+ 8465 1
+ 803 8472
+ 54 8473
+ 8471 8474
+ 1718 8473
= 8476 8467
+ 811 827
* 631 113
+ 8479 1
+ 355 8480
+ 8478 8481
+ 8479 57
+ 811 8483
= 8482 8484
+ 61 8478
+ 54 8481
+ 8486 8487
+ 61 8484
= 8488 8489
imp 8485 8490
imp 898 8491
+ 824 842
* 631 128
+ 8494 1
+ 826 8495
+ 8493 8496
= 8497 8
+ 61 8493
+ 54 8496
+ 8499 8500
= 8501 833
imp 8498 8502
imp 898 8503
all 8504
+ 839 1034
* 631 237
+ 8507 1
+ 841 8508
+ 8506 8509
= 8510 8
+ 61 8506
+ 54 8509
+ 8512 8513
= 8514 372
imp 8511 8515
imp 911 8516
all 8517
all 8518
+ 853 2154
+ 8520 113
= 8521 8
+ 61 8520
+ 8523 918
= 8524 372
imp 8522 8525
imp 911 8526
all 8527
all 8528
all 8529
spec 934 1718 947
spec 8530 8473 8531
spec 8519 57 8532
spec 8505 8467 8533
spec 8492 0 8534
mp 898 8535 953
+ 813 8472
= 8537 8466
+ 827 8480
= 8539 8483
+ 54 8480
+ 831 8541
+ 61 8483
= 8542 8543
imp 8540 8544
imp 898 8545
+ 842 8495
= 8547 8
+ 54 8495
+ 846 8549
= 8550 833
imp 8548 8551
imp 898 8552
all 8553
+ 1034 8508
= 8555 8
+ 54 8508
+ 1702 8557
= 8558 372
imp 8556 8559
imp 911 8560
all 8561
all 8562
+ 2154 113
= 8564 8
+ 61 2154
+ 8566 918
= 8567 372
imp 8565 8568
imp 911 8569
all 8570
all 8571
all 8572
spec 934 813 947
spec 8573 8472 8574
spec 8563 57 8575
spec 8554 8466 8576
spec 8546 8 8577
mp 898 8578 953
+ 1 631
= 8580 631
* 631 0
+ 8582 1
+ 900 8583
+ 8582 57
= 8584 8585
imp 898 8586
imp 8581 8587
+ 8582 8
= 8584 8589
imp 1066 8590
imp 8581 8591
all 8592
= 8580 20
= 8584 372
imp 1066 8595
imp 8594 8596
all 8597
all 8598
+ 8582 113
+ 900 8600
= 8601 372
imp 917 8602
imp 8594 8603
all 8604
all 8605
all 8606
+ 866 8600
= 8608 372
imp 366 8609
imp 8594 8610
all 8611
all 8612
all 8613
all 8614
spec 885 631 886
spec 8615 57 8616
spec 8607 1 8617
spec 8599 631 8618
spec 8593 57 8619
spec 8588 20 8620
spec 6 631 700
mp 8581 8621 8622
mp 898 8623 953
mp 8538 8579 8624
mp 8477 8536 8625
= 8395 8474
= 10 8471
+ 796 8478
= 8407 8629
= 8368 0
+ 8629 0
= 8408 8632
imp 8631 8633
imp 8630 8634
= 8422 8
= 8383 0
= 8423 11
imp 8637 8638
imp 8636 8639
all 8640
+ 235 113
= 8642 8
+ 8642 20
= 8644 11
imp 281 8645
imp 8643 8646
all 8647
all 8648
spec 351 10 700
spec 8649 8395 8650
spec 8641 8471 8651
spec 8635 8474 8652
= 8407 0
+ 54 1718
+ 61 1832
+ 8655 8656
+ 1718 1832
= 8658 1718
+ 355 1186
+ 8478 8660
= 8661 8478
+ 54 8478
+ 61 8660
+ 8663 8664
= 8665 8486
imp 8662 8666
imp 810 8667
+ 826 1195
+ 8493 8669
= 8670 8
+ 54 8493
+ 61 8669
+ 8672 8673
= 8674 833
imp 8671 8675
imp 810 8676
all 8677
+ 841 1619
+ 8506 8679
= 8680 8
+ 54 8506
+ 61 8679
+ 8682 8683
= 8684 372
imp 8681 8685
imp 838 8686
all 8687
all 8688
+ 54 8520
+ 8690 858
= 8691 372
imp 8522 8692
imp 838 8693
all 8694
all 8695
all 8696
spec 874 1718 887
spec 8697 1832 8698
spec 8689 57 8699
spec 8678 1718 8700
spec 8668 0 8701
mp 810 8702 893
= 1187 827
+ 831 1773
= 8705 831
imp 8704 8706
imp 898 8707
+ 846 1781
= 8709 833
imp 1197 8710
imp 898 8711
all 8712
+ 1034 1619
= 8714 8
+ 1702 1788
= 8716 372
imp 8715 8717
imp 911 8718
all 8719
all 8720
spec 8573 1178 8574
spec 8721 57 8722
spec 8713 813 8723
spec 8708 8 8724
mp 898 8725 953
spec 1222 20 1242
mp 1000 8727 1059
mp 898 8728 953
mp 1180 8726 8729
mp 8659 8703 8730
= 0 8656
= 9 8655
+ 803 8478
= 160 8734
+ 8734 0
= 8407 8736
imp 105 8737
imp 8735 8738
= 8422 11
imp 281 8740
imp 975 8741
all 8742
spec 987 0 988
spec 8743 8655 8744
spec 8739 8656 8745
+ 54 1093
+ 54 1255
+ 8747 8748
+ 1093 1255
= 8750 1718
+ 355 827
+ 811 1186
+ 8752 8753
= 8754 8478
+ 54 8752
+ 54 8753
+ 8756 8757
= 8758 8663
imp 8755 8759
imp 1000 8760
+ 826 842
+ 824 1195
+ 8762 8763
= 8764 8
+ 54 8762
+ 54 8763
+ 8766 8767
= 8768 1016
imp 8765 8769
imp 1000 8770
all 8771
+ 841 1034
+ 839 1619
+ 8773 8774
= 8775 8
+ 54 8773
+ 54 8774
+ 8777 8778
= 8779 372
imp 8776 8780
imp 1021 8781
all 8782
all 8783
+ 2155 113
= 8785 8
+ 54 2155
+ 8787 918
= 8788 372
imp 8786 8789
imp 1021 8790
all 8791
all 8792
all 8793
spec 1052 1093 1053
spec 8794 1255 8795
spec 8784 1 8796
spec 8772 1718 8797
spec 8761 0 8798
mp 1000 8799 1059
= 1190 831
imp 8704 8801
imp 810 8802
= 1199 833
imp 1197 8804
imp 810 8805
all 8806
+ 1037 1622
= 8808 372
imp 8715 8809
imp 838 8810
all 8811
all 8812
+ 54 2154
+ 8814 858
= 8815 372
imp 8565 8816
imp 838 8817
all 8818
all 8819
all 8820
spec 874 813 887
spec 8821 1178 8822
spec 8813 57 8823
spec 8807 813 8824
spec 8803 8 8825
mp 810 8826 893
mp 1180 8827 8729
mp 8751 8800 8828
= 8 8748
= 57 8747
+ 803 8752
= 57 8832
+ 8832 0
= 735 8834
imp 281 8835
imp 8833 8836
spec 1104 8747 1111
spec 8837 8748 8838
spec 1118 1093 1120
= 57 813
spec 1124 813 1130
spec 4954 57 4960
mp 1122 8843 1133
mp 8841 8842 8844
mp 1094 8840 8845
mp 8831 8839 8846
+ 803 8753
= 0 8848
= 8848 0
+ 1 1255
+ 1 8753
= 8852 5
= 8753 0
+ 20 1186
= 8855 28
= 1186 0
= 1186 2
refl 1178
law 8859
subst 8858 355 1 4275 8860
subst 8857 999 1 1265 8861
refl 1261
law 8863
subst 8856 1178 1 8862 8864
+ 0 1186
= 8753 8866
refl 1255
law 8868
subst 8867 796 8 1150 8869
subst 8854 1261 1146 8865 8870
subst 8854 1146 8 1148 8871
refl 8851
law 8873
subst 8853 1255 8 8872 8874
+ 0 8753
= 8848 8876
refl 8748
law 8878
subst 8877 54 1 1160 8879
subst 8850 8851 1140 8875 8880
subst 8850 1140 8 1141 8881
subst 8849 8748 8 8882 8879
mp 8830 8847 8883
subst 992 8749 8655 8829 8884
subst 976 742 8655 8885 1169
mp 8733 8746 8886
+ 796 8660
= 0 8888
= 8888 0
+ 0 1832
+ 8 8660
= 8892 11
= 8660 0
+ 1 1178
+ 1 1186
= 8896 5
refl 8895
law 8898
subst 8897 1178 1 8862 8899
= 8660 8866
refl 1832
law 8902
subst 8901 803 1 1267 8903
subst 8894 8895 999 8900 8904
subst 8894 999 1 1265 8905
refl 8891
law 8907
subst 8893 1832 1 8906 8908
+ 0 8660
= 8888 8910
refl 8656
law 8912
subst 8911 61 0 1277 8913
subst 8890 8891 2 8909 8914
subst 8890 2 0 1259 8915
subst 8889 8656 0 8916 8913
mp 8732 8887 8917
subst 8654 8657 8471 8731 8918
mp 8628 8653 8919
+ 54 1137
+ 8921 8921
+ 1137 1137
= 8923 8473
+ 355 1010
+ 8925 8925
= 8926 8481
+ 54 8925
+ 8928 8928
= 8929 8487
imp 8927 8930
imp 1000 8931
+ 826 1022
+ 8933 8933
= 8934 8
+ 54 8933
+ 8936 8936
= 8937 1016
imp 8935 8938
imp 1000 8939
all 8940
+ 853 1
+ 841 8942
+ 8943 8943
= 8944 8
+ 54 8943
+ 8946 8946
= 8947 372
imp 8945 8948
imp 1021 8949
all 8950
all 8951
+ 3204 113
= 8953 8
+ 54 3204
+ 8955 918
= 8956 372
imp 8954 8957
imp 1021 8958
all 8959
all 8960
all 8961
spec 1052 1137 1053
spec 8962 1137 8963
spec 8952 1 8964
spec 8941 8473 8965
spec 8932 0 8966
mp 1000 8967 1059
+ 1001 1001
= 8969 8472
+ 1010 1010
= 8971 8480
+ 1014 1014
= 8973 8541
imp 8972 8974
imp 1000 8975
+ 1022 1022
= 8977 8
+ 1026 1026
= 8979 1016
imp 8978 8980
imp 1000 8981
all 8982
+ 8942 8942
= 8984 8
+ 54 8942
+ 8986 8986
= 8987 372
imp 8985 8988
imp 1021 8989
all 8990
all 8991
+ 2845 113
= 8993 8
+ 54 2845
+ 8995 918
= 8996 372
imp 8994 8997
imp 1021 8998
all 8999
all 9000
all 9001
spec 1052 1001 1053
spec 9002 1001 9003
spec 8992 1 9004
spec 8983 8472 9005
spec 8976 8 9006
mp 1000 9007 1059
+ 1061 1061
= 9009 8583
imp 1000 9010
imp 896 9011
= 9009 8589
imp 1806 9013
imp 896 9014
all 9015
= 895 20
= 9009 372
imp 1806 9018
imp 9017 9019
all 9020
all 9021
+ 1061 858
= 9023 372
imp 1650 9024
imp 9017 9025
all 9026
all 9027
all 9028
+ 926 858
= 9030 372
imp 366 9031
imp 9017 9032
all 9033
all 9034
all 9035
all 9036
spec 945 57 946
spec 9037 1 9038
spec 9029 1 9039
spec 9022 631 9040
spec 9016 1 9041
spec 9012 20 9042
mp 896 9043 963
mp 1000 9044 1059
mp 8970 9008 9045
mp 8924 8968 9046
= 20 8921
+ 803 8925
= 113 9049
+ 9049 0
= 8368 9051
imp 1100 9052
imp 9050 9053
= 128 8
= 8383 11
imp 646 9056
imp 9055 9057
all 9058
+ 237 20
= 9060 11
imp 281 9061
imp 7131 9062
all 9063
all 9064
spec 351 20 700
spec 9065 20 9066
spec 9059 8921 9067
spec 9054 8921 9068
= 0 9049
= 9049 0
+ 1 1137
+ 1 8925
= 9073 5
= 8925 0
+ 1 1010
= 9076 5
= 1010 0
= 1010 2
refl 1001
law 9080
subst 9079 811 20 5033 9081
subst 9078 5023 20 5025 9082
refl 1143
law 9084
subst 9077 1001 20 9083 9085
+ 0 1010
= 8925 9087
refl 1137
law 9089
subst 9088 803 1 1267 9090
subst 9075 1143 1548 9086 9091
subst 9075 1548 20 5014 9092
refl 9072
law 9094
subst 9074 1137 20 9093 9095
+ 0 8925
= 9049 9097
refl 8921
law 9099
subst 9098 54 1 1160 9100
subst 9071 9072 1548 9096 9101
subst 9071 1548 20 5014 9102
subst 9070 8921 20 9103 9100
mp 9048 9069 9104
mp 9048 9105 9104
subst 8631 8922 8474 9047 9106
mp 8627 8920 9107
subst 8470 8475 8468 8626 9108
refl 8455
law 9110
subst 8469 8455 8468 9109 9111
+ 54 1832
+ 8468 9113
+ 8467 1832
= 9115 8467
+ 8484 8660
= 9117 8484
+ 54 8660
+ 8489 9119
= 9120 8489
imp 9118 9121
imp 898 9122
+ 8494 57
+ 824 9124
+ 9125 8669
= 9126 8
+ 61 9125
+ 54 8669
+ 9128 9129
= 9130 833
imp 9127 9131
imp 898 9132
all 9133
+ 8507 57
+ 839 9135
+ 9136 8679
= 9137 8
+ 61 9136
+ 54 8679
+ 9139 9140
= 9141 372
imp 9138 9142
imp 911 9143
all 9144
all 9145
* 631 362
+ 9147 57
+ 853 9148
+ 9149 113
= 9150 8
+ 61 9149
+ 9152 918
= 9153 372
imp 9151 9154
imp 911 9155
all 9156
all 9157
all 9158
spec 934 8467 947
spec 9159 1832 9160
spec 9146 57 9161
spec 9134 8467 9162
spec 9123 0 9163
mp 898 9164 953
+ 8466 1178
= 9166 8466
+ 8483 1186
= 9168 8483
+ 8543 1773
= 9170 8543
imp 9169 9171
imp 898 9172
+ 9124 1195
= 9174 8
+ 61 9124
+ 9176 1781
= 9177 833
imp 9175 9178
imp 898 9179
all 9180
+ 9135 1619
= 9182 8
+ 61 9135
+ 9184 1788
= 9185 372
imp 9183 9186
imp 911 9187
all 9188
all 9189
+ 9148 113
= 9191 8
+ 61 9148
+ 9193 918
= 9194 372
imp 9192 9195
imp 911 9196
all 9197
all 9198
all 9199
spec 934 8466 947
spec 9200 1178 9201
spec 9190 57 9202
spec 9181 8466 9203
spec 9173 8 9204
mp 898 9205 953
+ 8585 1218
= 9207 8585
imp 898 9208
imp 1341 9209
= 9207 8589
imp 1066 9211
imp 1341 9212
all 9213
= 1340 20
= 9207 372
imp 1066 9216
imp 9215 9217
all 9218
all 9219
+ 8585 918
= 9221 372
imp 917 9222
imp 9215 9223
all 9224
all 9225
all 9226
+ 8582 128
+ 9228 918
= 9229 372
imp 366 9230
imp 9215 9231
all 9232
all 9233
all 9234
all 9235
+ 631 237
= 9237 20
+ 9228 370
= 9239 372
imp 366 9240
imp 9238 9241
all 9242
all 9243
all 9244
all 9245
all 9246
spec 381 631 700
spec 9247 1 9248
spec 9236 57 9249
spec 9227 1 9250
spec 9220 631 9251
spec 9214 57 9252
spec 9210 20 9253
mp 1341 9254 1371
mp 898 9255 953
mp 9167 9206 9256
mp 9116 9165 9257
= 1 9113
= 8456 8468
+ 796 8484
= 8399 9261
+ 9261 0
= 8463 9263
imp 1849 9264
imp 9262 9265
= 8420 8
+ 8420 1
= 9268 11
imp 1849 9269
imp 9267 9270
all 9271
= 8442 8
+ 8442 20
= 9274 11
imp 281 9275
imp 9273 9276
all 9277
all 9278
spec 351 8456 700
spec 9279 1 9280
spec 9272 8468 9281
spec 9266 9113 9282
= 8399 0
+ 57 8405
+ 57 8398
= 9286 0
+ 796 8472
+ 61 9288
+ 8747 9289
+ 1093 9288
= 9291 8467
+ 811 8480
+ 8752 9293
= 9294 8484
+ 61 9293
+ 8756 9296
= 9297 8489
imp 9295 9298
imp 810 9299
+ 824 8495
+ 8762 9301
= 9302 8
+ 61 9301
+ 8766 9304
= 9305 833
imp 9303 9306
imp 810 9307
all 9308
+ 839 8508
+ 8773 9310
= 9311 8
+ 61 9310
+ 8777 9313
= 9314 372
imp 9312 9315
imp 838 9316
all 9317
all 9318
+ 8787 858
= 9320 372
imp 8786 9321
imp 838 9322
all 9323
all 9324
all 9325
spec 874 1093 887
spec 9326 9288 9327
spec 9319 57 9328
spec 9309 8467 9329
spec 9300 0 9330
mp 810 9331 893
+ 61 8480
+ 1013 9333
= 9334 8543
imp 8540 9335
imp 810 9336
+ 61 8495
+ 1025 9338
= 9339 833
imp 8548 9340
imp 810 9341
all 9342
+ 61 8508
+ 1037 9344
= 9345 372
imp 8556 9346
imp 838 9347
all 9348
all 9349
spec 8821 8472 8822
spec 9350 57 9351
spec 9343 8466 9352
spec 9337 8 9353
mp 810 9354 893
mp 8538 9355 8624
mp 9292 9332 9356
= 8405 9289
= 8398 0
= 9286 8834
imp 9359 9360
imp 8833 9361
= 8419 0
+ 57 8419
= 9364 11
imp 9363 9365
imp 1099 9366
all 9367
spec 1109 8405 1110
spec 9368 8747 9369
spec 9362 9289 9370
mp 8831 9371 8846
+ 61 1255
+ 8474 9373
+ 8473 1255
= 9375 9288
+ 8481 8753
= 9377 9293
+ 61 8753
+ 8487 9379
= 9380 9296
imp 9378 9381
imp 810 9382
+ 8496 8763
= 9384 8
+ 61 8763
+ 8500 9386
= 9387 833
imp 9385 9388
imp 810 9389
all 9390
+ 8509 8774
= 9392 8
+ 61 8774
+ 8513 9394
= 9395 372
imp 9393 9396
imp 838 9397
all 9398
all 9399
+ 9147 1
+ 1033 9401
+ 9402 113
= 9403 8
+ 54 9402
+ 9405 858
= 9406 372
imp 9404 9407
imp 838 9408
all 9409
all 9410
all 9411
spec 874 8473 887
spec 9412 1255 9413
spec 9400 57 9414
spec 9391 9288 9415
spec 9383 0 9416
mp 810 9417 893
+ 8472 1178
= 9419 8472
+ 8480 1186
= 9421 8480
+ 8541 1189
= 9423 9333
imp 9422 9424
imp 810 9425
+ 8495 1195
= 9427 8
+ 8549 1198
= 9429 833
imp 9428 9430
imp 810 9431
all 9432
+ 8508 1619
= 9434 8
+ 8557 1622
= 9436 372
imp 9435 9437
imp 838 9438
all 9439
all 9440
+ 9401 113
= 9442 8
+ 54 9401
+ 9444 858
= 9445 372
imp 9443 9446
imp 838 9447
all 9448
all 9449
all 9450
spec 874 8472 887
spec 9451 1178 9452
spec 9441 57 9453
spec 9433 8472 9454
spec 9426 8 9455
mp 810 9456 893
+ 8583 1218
= 9458 8583
imp 1000 9459
imp 1341 9460
= 9458 8589
imp 1806 9462
imp 1341 9463
all 9464
= 9458 372
imp 1806 9466
imp 9215 9467
all 9468
all 9469
+ 8583 918
= 9471 372
imp 1650 9472
imp 9215 9473
all 9474
all 9475
all 9476
spec 9236 1 9249
spec 9477 1 9478
spec 9470 631 9479
spec 9465 1 9480
spec 9461 20 9481
mp 1341 9482 1371
mp 1000 9483 1059
mp 9420 9457 9484
mp 9376 9418 9485
= 16 9373
+ 803 8481
= 8368 9488
= 8357 0
+ 9488 0
= 8398 9491
imp 9490 9492
imp 9489 9493
= 8383 8
= 8418 0
= 8419 11
imp 9496 9497
imp 9495 9498
all 9499
= 8439 8
+ 8439 20
= 9502 11
imp 281 9503
imp 9501 9504
all 9505
all 9506
spec 351 8395 700
spec 9507 16 9508
spec 9500 8474 9509
spec 9494 9373 9510
mp 8627 9511 9107
+ 8656 8748
+ 1832 1255
= 9514 1255
+ 8660 8753
= 9516 8753
+ 8664 8757
= 9518 9379
imp 9517 9519
imp 898 9520
+ 8669 8763
= 9522 8
+ 8673 8767
= 9524 833
imp 9523 9525
imp 898 9526
all 9527
+ 8679 8774
= 9529 8
+ 8683 8778
= 9531 372
imp 9530 9532
imp 911 9533
all 9534
all 9535
+ 2536 113
= 9537 8
+ 61 2536
+ 9539 918
= 9540 372
imp 9538 9541
imp 911 9542
all 9543
all 9544
all 9545
spec 934 1832 947
spec 9546 1255 9547
spec 9536 57 9548
spec 9528 1255 9549
spec 9521 0 9550
mp 898 9551 953
= 1771 1186
= 1774 1189
imp 9553 9554
imp 810 9555
= 1782 833
imp 1780 9557
imp 810 9558
all 9559
+ 1619 1619
= 9561 8
+ 1788 1622
= 9563 372
imp 9562 9564
imp 838 9565
all 9566
all 9567
+ 2535 113
= 9569 8
+ 54 2535
+ 9571 858
= 9572 372
imp 9570 9573
imp 838 9574
all 9575
all 9576
all 9577
spec 874 1178 887
spec 9578 1178 9579
spec 9568 57 9580
spec 9560 1178 9581
spec 9556 8 9582
mp 810 9583 893
spec 1805 20 1826
mp 1000 9585 1059
mp 1000 9586 1059
mp 1765 9584 9587
mp 9515 9552 9588
= 8 8888
+ 8888 0
= 8357 9591
imp 281 9592
imp 9590 9593
= 8418 11
imp 1100 9595
imp 40 9596
all 9597
spec 350 8 1676
spec 9598 8656 9599
spec 9594 8748 9600
mp 8732 9601 8917
mp 8830 9602 8883
subst 9490 9513 9373 9589 9603
mp 9487 9512 9604
subst 9359 9374 9289 9486 9605
mp 9358 9372 9606
subst 9287 9290 8468 9357 9607
spec 353 8405 700
subst 9284 9285 8468 9608 9609
mp 9260 9283 9610
spec 1851 1832 1852
= 1 1178
spec 1856 1178 1857
spec 7171 1 7172
mp 1854 9615 1860
mp 9613 9614 9616
mp 1833 9612 9617
mp 9259 9611 9618
subst 8464 9114 8468 9258 9619
subst 8464 8468 8455 9112 9620
mp 8461 8462 9621
intro 9622
mp 8417 8459 9623
+ 8407 0
= 9625 8368
imp 9626 95
all 9627
imp 9628 95
+ 8422 0
= 9630 8383
imp 9631 95
all 9632
imp 9633 95
+ 8383 8
= 8428 9635
imp 9636 95
all 9637
imp 9638 95
imp 8388 9639
imp 9634 9640
+ 8642 0
= 9642 8439
imp 9643 95
all 9644
imp 9645 95
+ 8644 0
+ 8439 8
= 9647 9648
imp 9649 95
all 9650
imp 9651 95
imp 109 9652
imp 9646 9653
all 9654
+ 238 128
+ 9656 0
= 9657 113
imp 9658 95
all 9659
imp 9660 95
+ 9656 20
+ 9662 0
= 9663 136
imp 9664 95
all 9665
imp 9666 95
imp 109 9667
imp 9661 9668
all 9669
all 9670
spec 145 10 700
spec 9671 8395 9672
spec 9655 8395 9673
spec 9641 16 9674
= 259 128
imp 9676 95
all 9677
imp 9678 95
+ 128 8
= 9630 9680
imp 9681 95
all 9682
imp 9683 95
imp 109 9684
imp 9679 9685
= 236 237
imp 9687 95
all 9688
imp 9689 95
+ 237 8
= 1490 9691
imp 9692 95
all 9693
imp 9694 95
imp 109 9695
imp 9690 9696
all 9697
spec 1511 20 1512
spec 9698 0 9699
spec 9686 20 9700
mp 303 9701 700
mp 510 9702 700
mp 9629 9675 9703
mp 8381 9704 700
mp 8413 9624 9705
mp 8404 8406 9706
intro 9707
mp 8382 8397 9708
intro 9709
intro 9710
gen 9711
gen 9712
gen 9713
spec 8376 565 9714
spec 8367 538 9715
spec 8348 237 9716
mp 8330 9717 700
mp 662 9718 700
mp 645 700 9719
mp 646 8326 9720
intro 9721
= 10 1942
imp 9723 95
all 9724
imp 9725 95
= 632 1942
imp 9727 95
all 9728
imp 9729 95
imp 225 9730
imp 9726 9731
= 632 20
imp 9733 95
all 9734
imp 9735 95
imp 225 9736
imp 231 9737
all 9738
imp 679 95
imp 122 95
imp 9741 322
spec 233 8 700
spec 9742 57 9743
+ 21 57
s 9745
+ 9746 0
= 9747 9745
imp 9748 95
all 9749
imp 9750 95
+ 11 57
spec 173 9752 700
+ 9 57
+ 9754 20
+ 9755 0
= 9756 9745
imp 9757 95
all 9758
imp 9759 95
= 9747 9755
imp 9761 95
all 9762
imp 9763 95
+ 345 57
s 9765
+ 9766 0
+ 160 57
+ 9768 113
= 9767 9769
imp 9770 95
all 9771
imp 9772 95
+ 9769 0
= 9774 8
imp 9775 95
all 9776
imp 9777 95
= 9767 8
imp 9779 95
all 9780
imp 9781 95
imp 9778 9782
imp 9773 9783
+ 365 57
s 9785
+ 9786 0
= 9787 20
imp 9788 95
all 9789
imp 9790 95
= 9787 8
imp 9792 95
all 9793
imp 9794 95
imp 109 9795
imp 9791 9796
all 9797
+ 185 57
+ 9799 8
s 9752
spec 126 9801 700
spec 9798 9800 9802
spec 9784 9752 9803
+ 9801 1
= 9805 9800
spec 9762 1 700
+ 9746 1
= 9808 0
= 0 9755
= 9755 0
+ 803 631
+ 61 9812
+ 9813 995
+ 9812 994
= 9815 797
+ 355 631
+ 9817 1001
= 9818 815
+ 61 9817
+ 9820 1005
= 9821 820
imp 9819 9822
imp 898 9823
+ 826 631
+ 9825 1010
= 9826 8
+ 61 9825
+ 9828 1014
= 9829 833
imp 9827 9830
imp 898 9831
all 9832
+ 841 631
+ 9834 1022
= 9835 8
+ 61 9834
+ 9837 1026
= 9838 372
imp 9836 9839
imp 911 9840
all 9841
all 9842
+ 1033 631
+ 9844 113
= 9845 8
+ 61 9844
+ 9847 918
= 9848 372
imp 9846 9849
imp 911 9850
all 9851
all 9852
all 9853
spec 934 9812 947
spec 9854 994 9855
spec 9843 57 9856
spec 9833 797 9857
spec 9824 0 9858
mp 898 9859 953
+ 54 631
+ 9861 1061
= 9862 902
imp 1341 9863
imp 810 9864
= 9862 833
imp 1346 9866
imp 810 9867
all 9868
= 9862 372
imp 1346 9870
imp 838 9871
all 9872
all 9873
+ 9861 858
= 9875 372
imp 1357 9876
imp 838 9877
all 9878
all 9879
all 9880
spec 874 631 887
spec 9881 1 9882
spec 9874 57 9883
spec 9869 631 9884
spec 9865 8 9885
mp 810 9886 893
mp 1341 9887 1371
mp 9816 9860 9888
= 9799 9813
+ 796 9817
= 9754 9891
+ 9891 0
= 9755 9893
imp 281 9894
imp 9892 9895
= 9768 8
= 9769 11
imp 1100 9898
imp 9897 9899
all 9900
+ 258 57
= 9902 8
+ 9902 20
= 9904 11
imp 281 9905
imp 9903 9906
all 9907
all 9908
spec 351 9799 700
spec 9909 8 9910
spec 9901 9813 9911
spec 9896 995 9912
= 9754 0
+ 805 993
+ 804 804
= 9916 9812
+ 813 813
= 9918 9817
+ 818 1004
= 9920 9820
imp 9919 9921
imp 898 9922
+ 827 827
= 9924 8
+ 831 1013
= 9926 833
imp 9925 9927
imp 898 9928
all 9929
+ 842 842
= 9931 8
+ 846 1025
= 9933 372
imp 9932 9934
imp 911 9935
all 9936
all 9937
spec 1709 804 1710
spec 9938 57 9939
spec 9930 9812 9940
spec 9923 0 9941
mp 898 9942 953
+ 900 900
= 9944 9861
imp 896 9945
imp 1000 9946
= 9944 1016
imp 906 9948
imp 1000 9949
all 9950
= 9944 372
imp 906 9952
imp 1021 9953
all 9954
all 9955
spec 1238 57 1239
spec 9956 1 9957
spec 9951 631 9958
spec 9947 8 9959
mp 1000 9960 1059
mp 896 9961 963
mp 9917 9943 9962
= 9 1718
= 9754 1720
imp 1115 9965
imp 9964 9966
= 160 8
= 9768 11
imp 1115 9969
imp 9968 9970
all 9971
all 8743
spec 351 185 700
spec 9973 57 9974
spec 9972 805 9975
spec 9967 993 9976
mp 966 9977 1287
mp 1092 9978 1135
subst 9914 9915 9813 9963 9979
mp 9890 9913 9980
mp 1091 9981 1166
subst 9811 9814 798 9889 9982
refl 9800
law 9984
subst 9810 9800 798 9983 9985
+ 798 1760
+ 820 1766
= 9988 820
imp 1298 9989
imp 898 9990
+ 61 1304
+ 9992 1773
= 9993 833
imp 1306 9994
imp 898 9995
all 9996
+ 61 1313
+ 9998 1781
= 9999 372
imp 1315 10000
imp 911 10001
all 10002
all 10003
+ 61 1323
+ 10005 918
= 10006 372
imp 1325 10007
imp 911 10008
all 10009
all 10010
all 10011
spec 934 797 947
spec 10012 1173 10013
spec 10004 57 10014
spec 9997 797 10015
spec 9991 0 10016
mp 898 10017 953
mp 1296 10018 1372
= 9801 798
+ 796 815
= 9746 10021
+ 10021 0
= 9808 10023
imp 1849 10024
imp 10022 10025
= 9766 8
+ 9766 1
= 10028 11
imp 1849 10029
imp 10027 10030
all 10031
= 9786 8
+ 9786 20
= 10034 11
imp 281 10035
imp 10033 10036
all 10037
all 10038
spec 351 9801 700
spec 10039 1 10040
spec 10032 798 10041
spec 10026 1760 10042
= 9746 0
+ 57 9752
+ 57 9745
= 10046 0
+ 993 1591
+ 1004 1600
= 10049 820
imp 1406 10050
imp 810 10051
+ 61 825
+ 1013 10053
= 10054 833
imp 1412 10055
imp 810 10056
all 10057
+ 61 840
+ 1025 10059
= 10060 372
imp 1419 10061
imp 838 10062
all 10063
all 10064
spec 1211 801 1212
spec 10065 57 10066
spec 10058 797 10067
spec 10052 0 10068
mp 810 10069 893
mp 1404 10070 1449
= 9752 1591
= 9745 0
= 10046 1095
imp 10073 10074
imp 1094 10075
= 9765 0
+ 57 9765
= 10078 11
imp 10077 10079
imp 1099 10080
all 10081
spec 1109 9752 1110
spec 10082 993 10083
spec 10076 1591 10084
mp 1092 10085 1135
+ 61 994
+ 10087 993
+ 994 804
= 10089 801
+ 1001 813
= 10091 812
+ 61 1001
+ 10093 1004
= 10094 1600
imp 10092 10095
imp 898 10096
+ 1010 827
= 10098 8
+ 61 1010
+ 10100 1013
= 10101 833
imp 10099 10102
imp 898 10103
all 10104
+ 1022 842
= 10106 8
+ 61 1022
+ 10108 1025
= 10109 372
imp 10107 10110
imp 911 10111
all 10112
all 10113
+ 8942 113
= 10115 8
+ 61 8942
+ 10117 918
= 10118 372
imp 10116 10119
imp 911 10120
all 10121
all 10122
all 10123
spec 934 994 947
spec 10124 804 10125
spec 10114 57 10126
spec 10105 801 10127
spec 10097 0 10128
mp 898 10129 953
spec 3143 8 3163
mp 898 10131 953
mp 810 10132 893
mp 10090 10130 10133
= 11 10087
+ 796 1001
= 21 10136
+ 10136 0
= 9745 10138
imp 1115 10139
imp 10137 10140
= 345 8
= 9765 11
imp 1115 10143
imp 10142 10144
all 10145
+ 365 20
= 10147 11
imp 281 10148
imp 366 10149
all 10150
all 10151
spec 351 11 700
spec 10152 57 10153
spec 10146 10087 10154
spec 10141 993 10155
= 21 0
+ 995 1174
+ 994 1173
= 10159 994
+ 1001 1178
= 10161 1001
+ 1005 1181
= 10163 10093
imp 10162 10164
imp 810 10165
+ 1010 1186
= 10167 8
+ 1014 1189
= 10169 833
imp 10168 10170
imp 810 10171
all 10172
+ 1022 1195
= 10174 8
+ 1026 1198
= 10176 372
imp 10175 10177
imp 838 10178
all 10179
all 10180
+ 8986 858
= 10182 372
imp 10116 10183
imp 838 10184
all 10185
all 10186
all 10187
spec 874 994 887
spec 10188 1173 10189
spec 10181 57 10190
spec 10173 994 10191
spec 10166 0 10192
mp 810 10193 893
spec 4741 8 4753
mp 898 10195 953
mp 1000 10196 1059
mp 10160 10194 10197
= 20 1137
+ 1137 0
= 21 10200
imp 105 10201
imp 10199 10202
= 134 11
imp 281 10204
imp 9055 10205
all 10206
all 10207
spec 351 8 700
spec 10208 0 10209
spec 349 995 10210
spec 10203 1174 10211
mp 1091 10212 1166
mp 1247 10213 1283
subst 10157 10158 10087 10198 10214
mp 10135 10156 10215
mp 1092 10216 1135
subst 10073 10088 1591 10134 10217
mp 10072 10086 10218
subst 10047 10048 798 10071 10219
spec 353 9752 700
subst 10044 10045 798 10220 10221
mp 10020 10043 10222
mp 1831 10223 1862
subst 9809 9987 798 10019 10224
subst 9809 798 9800 9986 10225
mp 9806 9807 10226
intro 10227
mp 9764 9804 10228
+ 9754 0
= 10230 21
imp 10231 95
all 10232
imp 10233 95
+ 9768 0
= 10235 345
imp 10236 95
all 10237
imp 10238 95
+ 345 8
= 9774 10240
imp 10241 95
all 10242
imp 10243 95
imp 122 10244
imp 10239 10245
+ 9902 0
= 10247 365
imp 10248 95
all 10249
imp 10250 95
+ 9904 0
+ 365 8
= 10252 10253
imp 10254 95
all 10255
imp 10256 95
imp 109 10257
imp 10251 10258
all 10259
+ 235 57
+ 10261 0
= 10262 113
imp 10263 95
all 10264
imp 10265 95
+ 10261 20
+ 10267 0
= 10268 136
imp 10269 95
all 10270
imp 10271 95
imp 109 10272
imp 10266 10273
all 10274
all 10275
spec 145 9799 700
spec 10276 11 10277
spec 10260 8 10278
spec 10246 57 10279
= 10235 136
imp 10281 95
all 10282
imp 10283 95
imp 225 10284
imp 303 10285
all 9686
= 236 113
imp 10288 95
all 10289
imp 10290 95
= 1490 136
imp 10292 95
all 10293
imp 10294 95
imp 109 10295
imp 10291 10296
all 10297
all 10298
spec 145 185 700
spec 10299 8 10300
spec 10287 57 10301
spec 10286 0 10302
mp 231 10303 700
mp 225 10304 700
mp 10234 10280 10305
mp 679 10306 700
mp 9760 10229 10307
mp 9751 9753 10308
intro 10309
mp 9740 9744 10310
intro 10311
intro 10312
gen 10313
gen 10314
spec 9739 565 10315
spec 9732 538 10316
mp 8330 10317 700
mp 578 10318 700
mp 689 700 10319
mp 690 9722 10320
intro 10321
imp 1947 95
all 10323
imp 10324 95
imp 610 10325
= 1945 8339
+ 20 1942
= 1960 10328
imp 10329 95
all 10330
imp 10331 95
imp 10327 10332
all 10333
= 1960 8357
= 1975 8418
imp 10336 95
all 10337
imp 10338 95
imp 10335 10339
all 10340
all 10341
= 114 8357
= 129 8418
imp 10344 95
all 10345
imp 10346 95
imp 10343 10347
all 10348
all 10349
all 10350
s 8418
+ 10352 0
= 10353 128
imp 10354 95
all 10355
imp 10356 95
imp 10357 95
s 8440
+ 10359 0
= 10360 8
imp 10361 95
all 10362
imp 10363 95
imp 10364 95
= 11 8440
imp 10366 95
all 10367
imp 10368 95
imp 10365 10369
spec 343 8357 700
spec 10370 113 10371
+ 8418 128
s 10373
+ 10374 0
= 10375 10373
imp 10376 95
all 10377
imp 10378 95
+ 8357 113
spec 173 10380 700
+ 9680 10352
+ 10382 0
= 10383 10373
imp 10384 95
all 10385
imp 10386 95
= 10375 10382
imp 10388 95
all 10389
imp 10390 95
+ 8440 237
s 10392
+ 10393 0
+ 9060 10359
= 10394 10395
imp 10396 95
all 10397
imp 10398 95
+ 10395 0
= 10400 8
imp 10401 95
all 10402
imp 10403 95
= 10394 8
imp 10405 95
all 10406
imp 10407 95
imp 10404 10408
imp 10399 10409
+ 128 237
+ 10411 362
s 10412
+ 10413 0
= 10414 20
imp 10415 95
all 10416
imp 10417 95
= 10414 8
imp 10419 95
all 10420
imp 10421 95
imp 109 10422
imp 10418 10423
all 10424
+ 114 8358
s 10380
spec 126 10427 700
spec 10425 10426 10428
spec 10410 10380 10429
+ 10427 0
= 10431 10426
spec 10389 0 700
+ 10374 8
= 10434 0
+ 811 825
+ 796 10436
+ 61 10437
= 0 10382
= 10382 0
+ 61 9049
+ 54 8629
+ 10441 10442
+ 9049 8629
= 10444 10437
+ 355 8933
+ 811 8493
+ 10446 10447
+ 824 840
+ 811 10449
= 10448 10450
+ 61 10446
+ 54 10447
+ 10452 10453
+ 61 10450
= 10454 10455
imp 10451 10456
imp 898 10457
+ 826 8943
+ 824 8506
+ 10459 10460
= 10461 8
+ 61 10459
+ 54 10460
+ 10463 10464
= 10465 833
imp 10462 10466
imp 898 10467
all 10468
+ 839 8520
+ 3205 10470
= 10471 8
+ 61 3205
+ 54 10470
+ 10473 10474
= 10475 372
imp 10472 10476
imp 911 10477
all 10478
all 10479
+ 3219 113
= 10481 8
+ 61 3219
+ 10483 918
= 10484 372
imp 10482 10485
imp 911 10486
all 10487
all 10488
all 10489
spec 934 9049 947
spec 10490 8629 10491
spec 10480 57 10492
spec 10469 10437 10493
spec 10458 0 10494
mp 898 10495 953
+ 8925 8478
= 10497 10436
+ 8933 8493
= 10499 10449
+ 8936 8499
+ 61 10449
= 10501 10502
imp 10500 10503
imp 810 10504
+ 8943 8506
= 10506 8
+ 8946 8512
= 10508 833
imp 10507 10509
imp 810 10510
all 10511
+ 3204 8520
= 10513 8
+ 8955 8523
= 10515 372
imp 10514 10516
imp 838 10517
all 10518
all 10519
+ 3218 113
= 10521 8
+ 3433 858
= 10523 372
imp 10522 10524
imp 838 10525
all 10526
all 10527
all 10528
spec 874 8925 887
spec 10529 8478 10530
spec 10520 57 10531
spec 10512 10436 10532
spec 10505 8 10533
mp 810 10534 893
= 10098 825
= 10106 840
+ 1026 846
= 10538 10059
imp 10537 10539
imp 810 10540
+ 8942 1034
= 10542 8
+ 8986 1702
= 10544 833
imp 10543 10545
imp 810 10546
all 10547
= 3098 8
+ 8995 8566
= 10550 372
imp 10549 10551
imp 838 10552
all 10553
all 10554
+ 2857 113
= 10556 8
+ 3478 858
= 10558 372
imp 10557 10559
imp 838 10560
all 10561
all 10562
all 10563
spec 874 1010 887
spec 10564 827 10565
spec 10555 57 10566
spec 10548 825 10567
spec 10541 20 10568
mp 810 10569 893
spec 3143 113 3163
mp 898 10571 953
mp 810 10572 893
mp 10536 10570 10573
mp 10498 10535 10574
mp 10445 10496 10575
= 8358 10442
= 114 10441
+ 796 10446
= 9680 10579
= 10352 0
+ 10579 0
= 10382 10582
imp 10581 10583
imp 10580 10584
= 9060 8
= 10359 0
= 10395 11
imp 10587 10588
imp 10586 10589
all 10590
+ 362 113
= 10592 8
+ 10592 20
= 10594 11
imp 281 10595
imp 10593 10596
all 10597
all 10598
spec 351 114 700
spec 10599 8358 10600
spec 10591 10441 10601
spec 10585 10442 10602
= 9680 0
+ 54 9049
+ 803 8660
+ 61 10606
+ 10605 10607
+ 9049 10606
= 10609 9049
+ 355 8669
+ 10446 10611
= 10612 10446
+ 54 10446
+ 61 10611
+ 10614 10615
= 10616 10452
imp 10613 10617
imp 810 10618
+ 826 8679
+ 10459 10620
= 10621 8
+ 54 10459
+ 61 10620
+ 10623 10624
= 10625 833
imp 10622 10626
imp 810 10627
all 10628
= 4623 8
+ 54 3205
+ 61 2537
+ 10631 10632
= 10633 372
imp 10630 10634
imp 838 10635
all 10636
all 10637
+ 3388 858
= 10639 372
imp 10482 10640
imp 838 10641
all 10642
all 10643
all 10644
spec 874 9049 887
spec 10645 10606 10646
spec 10638 57 10647
spec 10629 9049 10648
spec 10619 0 10649
mp 810 10650 893
+ 8925 8660
= 10652 8925
+ 8933 8669
= 10654 8933
+ 8936 9129
= 10656 8936
imp 10655 10657
imp 1000 10658
+ 8943 8679
= 10660 8
+ 8946 9140
= 10662 1016
imp 10661 10663
imp 1000 10664
all 10665
= 4662 8
+ 54 2536
+ 8955 10668
= 10669 372
imp 10667 10670
imp 1021 10671
all 10672
all 10673
+ 3433 918
= 10675 372
imp 10522 10676
imp 1021 10677
all 10678
all 10679
all 10680
spec 1052 8925 1053
spec 10681 8660 10682
spec 10674 1 10683
spec 10666 8925 10684
spec 10659 8 10685
mp 1000 10686 1059
= 10167 1010
= 10174 1022
+ 1026 1781
= 10690 1026
imp 10689 10691
imp 1000 10692
+ 8942 1619
= 10694 8
+ 8986 1788
= 10696 1016
imp 10695 10697
imp 1000 10698
all 10699
= 4701 8
+ 8995 9571
= 10702 372
imp 10701 10703
imp 1021 10704
all 10705
all 10706
+ 3478 918
= 10708 372
imp 10557 10709
imp 1021 10710
all 10711
all 10712
all 10713
spec 1052 1010 1053
spec 10714 1186 10715
spec 10707 1 10716
spec 10700 1010 10717
spec 10693 20 10718
mp 1000 10719 1059
spec 4741 113 4753
mp 898 10721 953
mp 1000 10722 1059
mp 10688 10720 10723
mp 10653 10687 10724
mp 10610 10651 10725
= 0 10607
= 113 10605
+ 803 10446
= 128 10729
+ 10729 0
= 9680 10731
imp 105 10732
imp 10730 10733
spec 7141 0 7142
spec 9064 10605 10735
spec 10734 10607 10736
= 0 10729
= 10729 0
+ 1 9049
+ 1 10446
= 10741 5
= 10446 0
+ 1 8933
= 10744 5
= 8933 0
+ 1 1022
= 10747 5
= 1022 0
= 1022 2
refl 1010
law 10751
subst 10750 824 113 4344 10752
subst 10749 4319 113 4321 10753
refl 9076
law 10755
subst 10748 1010 113 10754 10756
+ 0 1022
= 8933 10758
refl 8925
law 10760
subst 10759 355 1 4275 10761
subst 10746 9076 1567 10757 10762
subst 10746 1567 113 4306 10763
refl 9073
law 10765
subst 10745 8925 113 10764 10766
+ 0 8933
= 10446 10768
refl 9049
law 10770
subst 10769 803 1 1267 10771
subst 10743 9073 1567 10767 10772
subst 10743 1567 113 4306 10773
refl 10740
law 10775
subst 10742 9049 113 10774 10776
+ 0 10446
= 10729 10778
refl 10605
law 10780
subst 10779 54 1 1160 10781
subst 10739 10740 1567 10777 10782
subst 10739 1567 113 4306 10783
subst 10738 10605 113 10784 10781
mp 10728 10737 10785
+ 796 10611
= 0 10787
= 10787 0
+ 0 10606
+ 8 10611
= 10791 11
= 10611 0
+ 1 8660
+ 1 8669
= 10795 5
= 8669 0
+ 1 1195
= 10798 5
= 1195 0
= 1195 2
refl 1186
law 10802
subst 10801 826 1 4264 10803
subst 10800 999 1 1265 10804
refl 8896
law 10806
subst 10799 1186 1 10805 10807
+ 0 1195
= 8669 10809
refl 8660
law 10811
subst 10810 355 1 4275 10812
subst 10797 8896 999 10808 10813
subst 10797 999 1 1265 10814
refl 10794
law 10816
subst 10796 8660 1 10815 10817
+ 0 8669
= 10611 10819
refl 10606
law 10821
subst 10820 803 1 1267 10822
subst 10793 10794 999 10818 10823
subst 10793 999 1 1265 10824
refl 10790
law 10826
subst 10792 10606 1 10825 10827
+ 0 10611
= 10787 10829
refl 10607
law 10831
subst 10830 61 0 1277 10832
subst 10789 10790 2 10828 10833
subst 10789 2 0 1259 10834
subst 10788 10607 0 10835 10832
mp 10727 10786 10836
subst 10604 10608 10441 10726 10837
mp 10578 10603 10838
+ 57 8357
+ 57 8418
= 10841 0
+ 54 8832
+ 796 8753
+ 54 10844
+ 10843 10845
+ 8832 10844
= 10847 8629
+ 355 8762
+ 811 8763
+ 10849 10850
= 10851 10447
+ 54 10849
+ 54 10850
+ 10853 10854
= 10855 10453
imp 10852 10856
imp 1000 10857
+ 826 8773
+ 824 8774
+ 10859 10860
= 10861 8
+ 54 10859
+ 54 10860
+ 10863 10864
= 10865 1016
imp 10862 10866
imp 1000 10867
all 10868
+ 2156 3199
= 10870 8
+ 54 2156
+ 54 3199
+ 10872 10873
= 10874 372
imp 10871 10875
imp 1021 10876
all 10877
all 10878
+ 2174 113
= 10880 8
+ 2360 918
= 10882 372
imp 10881 10883
imp 1021 10884
all 10885
all 10886
all 10887
spec 1052 8832 1053
spec 10888 10844 10889
spec 10879 1 10890
spec 10869 8629 10891
spec 10858 0 10892
mp 1000 10893 1059
= 8764 8493
+ 8766 9386
= 10896 8499
imp 10895 10897
imp 810 10898
+ 8777 9394
= 10900 833
imp 8776 10901
imp 810 10902
all 10903
+ 2155 3198
= 10905 8
+ 61 3198
+ 8787 10907
= 10908 372
imp 10906 10909
imp 838 10910
all 10911
all 10912
+ 2173 113
= 10914 8
+ 2406 858
= 10916 372
imp 10915 10917
imp 838 10918
all 10919
all 10920
all 10921
spec 874 8752 887
spec 10922 8753 10923
spec 10913 57 10924
spec 10904 8478 10925
spec 10899 8 10926
mp 810 10927 893
= 1196 842
= 1199 846
imp 10929 10930
imp 810 10931
= 8808 833
imp 8715 10933
imp 810 10934
all 10935
= 5276 8
+ 61 2535
+ 8814 10938
= 10939 372
imp 10937 10940
imp 838 10941
all 10942
all 10943
+ 2172 113
= 10945 8
+ 2452 858
= 10947 372
imp 10946 10948
imp 838 10949
all 10950
all 10951
all 10952
spec 874 827 887
spec 10953 1186 10954
spec 10944 57 10955
spec 10936 827 10956
spec 10932 20 10957
mp 810 10958 893
spec 1222 113 1242
mp 1000 10960 1059
mp 898 10961 953
mp 8704 10959 10962
mp 8755 10928 10963
mp 10848 10894 10964
= 8357 10845
= 57 10843
+ 803 10849
= 57 10968
+ 10968 0
= 10841 10970
imp 9496 10971
imp 10969 10972
= 8440 0
+ 57 8440
= 10975 11
imp 10974 10976
imp 1099 10977
all 10978
spec 1109 8357 1110
spec 10979 10843 10980
spec 10973 10845 10981
spec 1118 8832 1120
= 57 8752
spec 1124 8752 1130
= 57 827
spec 4954 827 4960
spec 4964 57 4970
mp 1122 10988 1133
mp 10986 10987 10989
mp 10984 10985 10990
mp 8833 10983 10991
mp 10967 10982 10992
+ 54 8888
+ 54 8848
+ 10994 10995
+ 8888 8848
= 10997 10844
+ 811 8669
+ 355 8763
+ 10999 11000
= 11001 10850
+ 54 10999
+ 54 11000
+ 11003 11004
= 11005 10854
imp 11002 11006
imp 1000 11007
+ 824 8679
+ 826 8774
+ 11009 11010
= 11011 8
+ 54 11009
+ 54 11010
+ 11013 11014
= 11015 1016
imp 11012 11016
imp 1000 11017
all 11018
= 3745 8
+ 54 3570
+ 54 3575
+ 11021 11022
= 11023 372
imp 11020 11024
imp 1021 11025
all 11026
all 11027
+ 3583 113
= 11029 8
+ 4076 918
= 11031 372
imp 11030 11032
imp 1021 11033
all 11034
all 11035
all 11036
spec 1052 8888 1053
spec 11037 8848 11038
spec 11028 1 11039
spec 11019 10844 11040
spec 11008 0 11041
mp 1000 11042 1059
= 9522 8763
= 9524 9386
imp 11044 11045
imp 898 11046
= 9531 833
imp 9530 11048
imp 898 11049
all 11050
= 3790 8
+ 54 3198
+ 9539 11053
= 11054 372
imp 11052 11055
imp 911 11056
all 11057
all 11058
+ 2548 113
= 11060 8
+ 3794 918
= 11062 372
imp 11061 11063
imp 911 11064
all 11065
all 11066
all 11067
spec 934 8660 947
spec 11068 8753 11069
spec 11059 57 11070
spec 11051 8753 11071
spec 11047 8 11072
mp 898 11073 953
= 1779 1195
= 1782 1198
imp 11075 11076
imp 810 11077
= 9563 833
imp 9562 11079
imp 810 11080
all 11081
= 3835 8
+ 9571 10938
= 11084 372
imp 11083 11085
imp 838 11086
all 11087
all 11088
+ 2547 113
= 11090 8
+ 2768 858
= 11092 372
imp 11091 11093
imp 838 11094
all 11095
all 11096
all 11097
spec 874 1186 887
spec 11098 1186 11099
spec 11089 57 11100
spec 11082 1186 11101
spec 11078 20 11102
mp 810 11103 893
spec 1805 113 1826
mp 1000 11105 1059
mp 1000 11106 1059
mp 9553 11104 11107
mp 9517 11074 11108
mp 10998 11043 11109
= 20 10995
= 8 10994
+ 803 10999
= 20 11113
+ 11113 0
= 8418 11115
imp 1100 11116
imp 11114 11117
= 8440 11
imp 646 11119
imp 280 11120
all 11121
spec 10208 20 10209
spec 11122 10994 11123
spec 11118 10995 11124
= 0 11113
= 11113 0
+ 1 8888
+ 1 10999
= 11129 5
= 10999 0
+ 20 8669
= 11132 28
refl 8892
law 11134
subst 11133 8660 1 10815 11135
= 10999 10819
refl 8888
law 11138
subst 11137 796 8 1150 11139
subst 11131 8892 1146 11136 11140
subst 11131 1146 8 1148 11141
refl 11128
law 11143
subst 11130 8888 8 11142 11144
+ 0 10999
= 11113 11146
refl 10994
law 11148
subst 11147 54 1 1160 11149
subst 11127 11128 1140 11145 11150
subst 11127 1140 8 1141 11151
subst 11126 10994 8 11152 11149
mp 11112 11125 11153
+ 803 11000
= 0 11155
= 11155 0
+ 1 8848
+ 1 11000
= 11159 5
= 11000 0
+ 1 8763
= 11162 5
= 8763 0
+ 113 1195
= 11165 114
refl 8855
law 11167
subst 11166 1186 1 10805 11168
= 8763 10809
refl 8753
law 11171
subst 11170 811 20 5033 11172
subst 11164 8855 5023 11169 11173
subst 11164 5023 20 5025 11174
refl 8852
law 11176
subst 11163 8753 20 11175 11177
+ 0 8763
= 11000 11179
refl 8848
law 11181
subst 11180 803 1 1267 11182
subst 11161 8852 1548 11178 11183
subst 11161 1548 20 5014 11184
refl 11158
law 11186
subst 11160 8848 20 11185 11187
+ 0 11000
= 11155 11189
refl 10995
law 11191
subst 11190 54 1 1160 11192
subst 11157 11158 1548 11188 11193
subst 11157 1548 20 5014 11194
subst 11156 10995 20 11195 11192
mp 11111 11154 11196
subst 9496 10996 10845 11110 11197
mp 10966 10993 11198
subst 10842 10846 10442 10965 11199
spec 353 8357 700
subst 10581 10840 10442 11200 11201
mp 10577 10839 11202
subst 10440 10443 10438 10576 11203
refl 10426
law 11205
subst 10439 10426 10438 11204 11206
+ 54 10437
+ 11208 10607
+ 10437 10606
= 11210 10437
+ 10450 10611
= 11212 10450
+ 54 10450
+ 11214 10615
= 11215 10455
imp 11213 11216
imp 810 11217
+ 839 854
+ 824 11219
+ 11220 10620
= 11221 8
+ 54 11220
+ 11223 10624
= 11224 833
imp 11222 11225
imp 810 11226
all 11227
= 2702 8
+ 54 2148
+ 11230 10632
= 11231 372
imp 11229 11232
imp 838 11233
all 11234
all 11235
+ 2167 113
= 11237 8
+ 54 2167
+ 11239 858
= 11240 372
imp 11238 11241
imp 838 11242
all 11243
all 11244
all 11245
spec 874 10437 887
spec 11246 10606 11247
spec 11236 57 11248
spec 11228 10437 11249
spec 11218 0 11250
mp 810 11251 893
+ 10436 8660
= 11253 10436
+ 10449 8669
= 11255 10449
+ 10502 9129
= 11257 10502
imp 11256 11258
imp 898 11259
+ 11219 8679
= 11261 8
+ 61 11219
+ 11263 9140
= 11264 833
imp 11262 11265
imp 898 11266
all 11267
= 2733 8
+ 61 2147
+ 11270 10668
= 11271 372
imp 11269 11272
imp 911 11273
all 11274
all 11275
+ 2166 113
= 11277 8
+ 2405 918
= 11279 372
imp 11278 11280
imp 911 11281
all 11282
all 11283
all 11284
spec 934 10436 947
spec 11285 8660 11286
spec 11276 57 11287
spec 11268 10436 11288
spec 11260 8 11289
mp 898 11290 953
+ 825 1186
= 11292 825
+ 840 1195
= 11294 840
+ 10059 1781
= 11296 10059
imp 11295 11297
imp 898 11298
+ 854 1619
= 11300 8
+ 61 854
+ 11302 1788
= 11303 833
imp 11301 11304
imp 898 11305
all 11306
= 2764 8
+ 61 2146
+ 11309 9571
= 11310 372
imp 11308 11311
imp 911 11312
all 11313
all 11314
+ 2165 113
= 11316 8
+ 2451 918
= 11318 372
imp 11317 11319
imp 911 11320
all 11321
all 11322
all 11323
spec 934 825 947
spec 11324 1186 11325
spec 11315 57 11326
spec 11307 825 11327
spec 11299 20 11328
mp 898 11329 953
spec 2798 113 2810
mp 898 11331 953
mp 898 11332 953
mp 11293 11330 11333
mp 11254 11291 11334
mp 11211 11252 11335
= 10427 11208
+ 803 10450
= 10374 11338
+ 11338 0
= 10434 11340
imp 105 11341
imp 11339 11342
= 10393 8
+ 10393 20
= 11345 11
imp 281 11346
imp 11344 11347
all 11348
= 10413 8
+ 10413 20
= 11351 11
imp 281 11352
imp 11350 11353
all 11354
all 11355
spec 351 10427 700
spec 11356 0 11357
spec 11349 11208 11358
spec 11343 10607 11359
= 10374 0
+ 57 10380
+ 57 10373
= 11363 0
+ 811 1010
+ 796 11365
+ 54 11366
+ 10843 11367
+ 8832 11366
= 11369 10437
+ 824 1022
+ 811 11371
+ 10849 11372
= 11373 10450
+ 54 11372
+ 10853 11375
= 11376 11214
imp 11374 11377
imp 1000 11378
+ 839 8942
+ 824 11380
+ 10859 11381
= 11382 8
+ 54 11381
+ 10863 11384
= 11385 1016
imp 11383 11386
imp 1000 11387
all 11388
+ 2156 2847
= 11390 8
+ 54 2847
+ 10872 11392
= 11393 372
imp 11391 11394
imp 1021 11395
all 11396
all 11397
spec 10888 11366 10889
spec 11398 1 11399
spec 11389 10437 11400
spec 11379 0 11401
mp 1000 11402 1059
+ 8752 11365
= 11404 10436
+ 8762 11371
= 11406 10449
+ 61 11371
+ 8766 11408
= 11409 10502
imp 11407 11410
imp 810 11411
+ 8773 11380
= 11413 8
+ 61 11380
+ 8777 11415
= 11416 833
imp 11414 11417
imp 810 11418
all 11419
+ 2155 2846
= 11421 8
+ 61 2846
+ 8787 11423
= 11424 372
imp 11422 11425
imp 838 11426
all 11427
all 11428
spec 10922 11365 10923
spec 11429 57 11430
spec 11420 10436 11431
spec 11412 8 11432
mp 810 11433 893
= 1011 825
= 1023 840
+ 1025 10108
= 11437 10059
imp 11436 11438
imp 810 11439
+ 1034 8942
= 11441 8
+ 1037 10117
= 11443 833
imp 11442 11444
imp 810 11445
all 11446
+ 2154 2845
= 11448 8
+ 61 2845
+ 8814 11450
= 11451 372
imp 11449 11452
imp 838 11453
all 11454
all 11455
spec 10953 1010 10954
spec 11456 57 11457
spec 11447 825 11458
spec 11440 20 11459
mp 810 11460 893
spec 1065 113 1086
mp 810 11462 893
mp 898 11463 953
mp 11435 11461 11464
mp 11405 11434 11465
mp 11370 11403 11466
= 10380 11367
= 10373 0
= 11363 10970
imp 11469 11470
imp 10969 11471
= 10392 0
+ 57 10392
= 11474 11
imp 11473 11475
imp 1099 11476
all 11477
spec 1109 10380 1110
spec 11478 10843 11479
spec 11472 11367 11480
mp 10967 11481 10992
+ 10845 10605
+ 10844 9049
= 11484 11366
+ 10850 10446
= 11486 11372
+ 10854 10614
= 11488 11375
imp 11487 11489
imp 1000 11490
+ 10860 10459
= 11492 8
+ 10864 10623
= 11494 1016
imp 11493 11495
imp 1000 11496
all 11497
= 3383 8
+ 10873 10631
= 11500 372
imp 11499 11501
imp 1021 11502
all 11503
all 11504
+ 3214 113
= 11506 8
+ 54 3214
+ 11508 918
= 11509 372
imp 11507 11510
imp 1021 11511
all 11512
all 11513
all 11514
spec 1052 10844 1053
spec 11515 9049 11516
spec 11505 1 11517
spec 11498 11366 11518
spec 11491 0 11519
mp 1000 11520 1059
+ 8753 8925
= 11522 11365
+ 8763 8933
= 11524 11371
+ 9386 8936
= 11526 11408
imp 11525 11527
imp 898 11528
+ 8774 8943
= 11530 8
+ 9394 8946
= 11532 833
imp 11531 11533
imp 898 11534
all 11535
= 3428 8
+ 10907 8955
= 11538 372
imp 11537 11539
imp 911 11540
all 11541
all 11542
+ 3213 113
= 11544 8
+ 3432 918
= 11546 372
imp 11545 11547
imp 911 11548
all 11549
all 11550
all 11551
spec 934 8753 947
spec 11552 8925 11553
spec 11543 57 11554
spec 11536 11365 11555
spec 11529 8 11556
mp 898 11557 953
+ 1186 1010
= 11559 1010
+ 1195 1022
= 11561 1022
+ 1198 1026
= 11563 10108
imp 11562 11564
imp 898 11565
+ 1619 8942
= 11567 8
+ 1622 8986
= 11569 833
imp 11568 11570
imp 898 11571
all 11572
= 3473 8
+ 10938 8995
= 11575 372
imp 11574 11576
imp 911 11577
all 11578
all 11579
+ 3477 918
= 11581 372
imp 11091 11582
imp 911 11583
all 11584
all 11585
all 11586
spec 934 1186 947
spec 11587 1010 11588
spec 11580 57 11589
spec 11573 1010 11590
spec 11566 20 11591
mp 898 11592 953
spec 3521 113 3533
mp 810 11594 893
mp 1000 11595 1059
mp 11560 11593 11596
mp 11523 11558 11597
mp 11485 11521 11598
+ 803 10850
= 8418 11600
+ 11600 0
= 10373 11602
imp 646 11603
imp 11601 11604
= 8440 8
= 10392 11
imp 1934 11607
imp 11606 11608
all 11609
= 10411 8
+ 10411 20
= 11612 11
imp 281 11613
imp 11611 11614
all 11615
all 11616
spec 351 8357 700
spec 11617 113 11618
spec 11610 10845 11619
spec 11605 10605 11620
mp 10966 11621 11198
mp 10728 11622 10785
subst 11469 11483 11367 11599 11623
mp 11468 11482 11624
subst 11364 11368 11208 11467 11625
spec 353 10380 700
subst 11361 11362 11208 11626 11627
mp 11337 11360 11628
mp 10727 11629 10836
subst 10435 11209 10438 11336 11630
subst 10435 10438 10426 11207 11631
mp 10432 10433 11632
intro 11633
mp 10391 10430 11634
+ 9680 0
= 11636 8418
imp 11637 95
all 11638
imp 11639 95
+ 9060 0
= 11641 8440
imp 11642 95
all 11643
imp 11644 95
+ 8440 8
= 10400 11646
imp 11647 95
all 11648
imp 11649 95
imp 10364 11650
imp 11645 11651
+ 10592 0
= 11653 10411
imp 11654 95
all 11655
imp 11656 95
+ 10594 0
+ 10411 8
= 11658 11659
imp 11660 95
all 11661
imp 11662 95
imp 109 11663
imp 11657 11664
all 11665
+ 546 128
+ 11667 0
= 11668 113
imp 11669 95
all 11670
imp 11671 95
+ 11667 20
+ 11673 0
= 11674 136
imp 11675 95
all 11676
imp 11677 95
imp 109 11678
imp 11672 11679
all 11680
all 11681
spec 145 114 700
spec 11682 8357 11683
spec 11666 8358 11684
spec 11652 113 11685
= 11641 8
imp 11687 95
all 11688
imp 11689 95
imp 10604 11690
spec 111 114 700
spec 11691 8357 11692
mp 10343 11693 700
mp 11640 11686 11694
mp 10357 11695 700
mp 10387 11635 11696
mp 10379 10381 11697
intro 11698
mp 10358 10372 11699
intro 11700
gen 11701
gen 11702
gen 11703
gen 11704
spec 10351 565 11705
spec 10342 538 11706
spec 10334 237 11707
spec 10326 0 11708
mp 615 11709 700
mp 613 700 11710
mp 647 10322 11711
intro 11712
= 649 57
imp 11714 95
all 11715
imp 11716 95
imp 10327 95
all 11718
imp 11719 95
imp 537 11720
imp 561 11721
imp 11717 11722
= 221 1942
imp 11724 95
all 11725
imp 11726 95
+ 8 1942
= 1960 11728
imp 11729 95
all 11730
imp 11731 95
imp 11727 11732
imp 8335 11733
imp 679 11734
all 11735
+ 8 113
= 1975 11737
imp 11738 95
all 11739
imp 11740 95
imp 299 11741
imp 8353 11742
imp 679 11743
all 11744
all 11745
= 129 11737
imp 11747 95
all 11748
imp 11749 95
imp 299 11750
imp 507 11751
imp 679 11752
all 11753
all 11754
all 11755
s 11737
+ 11757 0
= 11758 128
imp 11759 95
all 11760
imp 11761 95
imp 11762 95
+ 20 128
s 11764
+ 11765 0
= 11766 8
imp 11767 95
all 11768
imp 11769 95
imp 11770 95
= 11 11764
imp 11772 95
all 11773
imp 11774 95
imp 11771 11775
spec 343 45 700
spec 11776 113 11777
+ 57 21
+ 11779 113
+ 11780 128
s 11781
+ 11782 0
= 11783 11781
imp 11784 95
all 11785
imp 11786 95
+ 57 11
+ 11788 20
+ 11789 113
spec 173 11790 700
+ 11764 57
+ 11792 11757
+ 11793 0
= 11794 11781
imp 11795 95
all 11796
imp 11797 95
= 11783 11793
imp 11799 95
all 11800
imp 11801 95
+ 57 345
+ 11803 128
+ 11804 237
s 11805
+ 11806 0
+ 2005 57
+ 11808 11765
= 11807 11809
imp 11810 95
all 11811
imp 11812 95
+ 11809 0
= 11814 8
imp 11815 95
all 11816
imp 11817 95
= 11807 8
imp 11819 95
all 11820
imp 11821 95
imp 11818 11822
imp 11813 11823
+ 57 365
+ 11825 237
+ 11826 362
s 11827
+ 11828 0
= 11829 20
imp 11830 95
all 11831
imp 11832 95
= 11829 8
imp 11834 95
all 11835
imp 11836 95
imp 109 11837
imp 11833 11838
all 11839
+ 11737 57
s 45
+ 11841 11842
s 11790
spec 126 11844 700
spec 11840 11843 11845
spec 11824 11790 11846
+ 11844 1
= 11848 11843
spec 11800 1 700
+ 11782 1
= 11851 0
+ 811 1304
+ 796 11853
+ 61 11854
= 0 11793
= 11793 0
+ 355 825
+ 796 11858
+ 54 11859
+ 61 8734
+ 11860 11861
+ 11859 8734
= 11863 11854
+ 826 840
+ 811 11865
+ 355 8493
+ 11866 11867
+ 824 1313
+ 811 11869
= 11868 11870
+ 54 11866
+ 61 11867
+ 11872 11873
+ 61 11870
= 11874 11875
imp 11871 11876
imp 810 11877
+ 841 854
+ 824 11879
+ 826 8506
+ 11880 11881
= 11882 8
+ 54 11880
+ 61 11881
+ 11884 11885
= 11886 833
imp 11883 11887
imp 810 11888
all 11889
+ 839 6406
+ 841 8520
+ 11891 11892
= 11893 8
+ 54 11891
+ 61 11892
+ 11895 11896
= 11897 372
imp 11894 11898
imp 838 11899
all 11900
all 11901
+ 853 6419
+ 11903 113
= 11904 8
+ 54 11903
+ 11906 858
= 11907 372
imp 11905 11908
imp 838 11909
all 11910
all 11911
all 11912
spec 874 11859 887
spec 11913 8734 11914
spec 11902 57 11915
spec 11890 11854 11916
spec 11878 0 11917
mp 810 11918 893
+ 11858 8478
= 11920 11853
+ 11865 8493
= 11922 11869
+ 61 11865
+ 11924 8672
+ 61 11869
= 11925 11926
imp 11923 11927
imp 898 11928
+ 11879 8506
= 11930 8
+ 61 11879
+ 11932 8682
= 11933 833
imp 11931 11934
imp 898 11935
all 11936
+ 6406 8520
= 11938 8
+ 61 6406
+ 11940 8690
= 11941 372
imp 11939 11942
imp 911 11943
all 11944
all 11945
+ 6419 113
= 11947 8
+ 61 6419
+ 11949 918
= 11950 372
imp 11948 11951
imp 911 11952
all 11953
all 11954
all 11955
spec 934 11858 947
spec 11956 8478 11957
spec 11946 57 11958
spec 11937 11853 11959
spec 11929 8 11960
mp 898 11961 953
= 828 1304
= 843 1313
= 847 9998
imp 11964 11965
imp 810 11966
+ 854 1034
= 11968 8
+ 857 1702
= 11970 833
imp 11969 11971
imp 810 11972
all 11973
= 2447 8
+ 54 2146
+ 11976 8566
= 11977 372
imp 11975 11978
imp 838 11979
all 11980
all 11981
+ 6668 858
= 11983 372
imp 11317 11984
imp 838 11985
all 11986
all 11987
all 11988
spec 874 825 887
spec 11989 827 11990
spec 11982 57 11991
spec 11974 1304 11992
spec 11967 20 11993
mp 810 11994 893
spec 905 113 951
mp 898 11996 953
mp 896 11997 963
mp 11963 11995 11998
mp 11921 11962 11999
mp 11864 11919 12000
= 11842 11861
= 11841 11860
+ 803 11866
= 11792 12004
= 11757 0
+ 12004 0
= 11793 12007
imp 12006 12008
imp 12005 12009
= 11808 8
= 11765 0
= 11809 11
imp 12012 12013
imp 12011 12014
all 12015
+ 2041 57
= 12017 8
+ 12017 20
= 12019 11
imp 281 12020
imp 12018 12021
all 12022
all 12023
spec 351 11841 700
spec 12024 11842 12025
spec 12016 11860 12026
spec 12010 11861 12027
= 11792 0
+ 796 8925
+ 54 12030
+ 12031 10843
+ 12030 8832
= 12033 11859
+ 811 8933
+ 12035 10849
= 12036 11866
+ 54 12035
+ 12038 10853
= 12039 11872
imp 12037 12040
imp 1000 12041
+ 824 8943
+ 12043 10859
= 12044 8
+ 54 12043
+ 12046 10863
= 12047 1016
imp 12045 12048
imp 1000 12049
all 12050
+ 839 3204
+ 12052 2156
= 12053 8
+ 54 12052
+ 12055 10872
= 12056 372
imp 12054 12057
imp 1021 12058
all 12059
all 12060
+ 853 3218
+ 12062 113
= 12063 8
+ 54 12062
+ 12065 918
= 12066 372
imp 12064 12067
imp 1021 12068
all 12069
all 12070
all 12071
spec 1052 12030 1053
spec 12072 8832 12073
spec 12061 1 12074
spec 12051 11859 12075
spec 12042 0 12076
mp 1000 12077 1059
+ 8925 8752
= 12079 11858
+ 8933 8762
= 12081 11865
+ 61 8933
+ 12083 8766
= 12084 11924
imp 12082 12085
imp 898 12086
+ 8943 8773
= 12088 8
+ 61 8943
+ 12090 8777
= 12091 833
imp 12089 12092
imp 898 12093
all 12094
= 6862 8
+ 61 3204
+ 12097 8787
= 12098 372
imp 12096 12099
imp 911 12100
all 12101
all 12102
+ 61 3218
+ 12104 918
= 12105 372
imp 10522 12106
imp 911 12107
all 12108
all 12109
all 12110
spec 934 8925 947
spec 12111 8752 12112
spec 12103 57 12113
spec 12095 11858 12114
spec 12087 8 12115
mp 898 12116 953
+ 1026 1025
= 12118 845
imp 10537 12119
imp 1000 12120
+ 8986 1037
= 12122 1016
imp 10543 12123
imp 1000 12124
all 12125
+ 8995 8814
= 12127 372
imp 10549 12128
imp 1021 12129
all 12130
all 12131
spec 10714 827 10715
spec 12132 1 12133
spec 12126 825 12134
spec 12121 20 12135
mp 1000 12136 1059
mp 10536 12137 10573
mp 12080 12117 12138
mp 12034 12078 12139
= 11737 12031
+ 803 12035
= 11764 12142
+ 12142 0
= 11792 12144
imp 1115 12145
imp 12143 12146
= 2005 8
= 11808 11
imp 1115 12149
imp 12148 12150
all 12151
= 2041 8
+ 2041 20
= 12154 11
imp 281 12155
imp 12153 12156
all 12157
all 12158
spec 351 11737 700
spec 12159 57 12160
spec 12152 12031 12161
spec 12147 10843 12162
= 11764 0
+ 10994 10605
+ 8888 9049
= 12166 12030
+ 10999 10446
= 12168 12035
+ 11003 10614
= 12170 12038
imp 12169 12171
imp 1000 12172
+ 11009 10459
= 12174 8
+ 11013 10623
= 12176 1016
imp 12175 12177
imp 1000 12178
all 12179
+ 3570 3205
= 12181 8
+ 11021 10631
= 12183 372
imp 12182 12184
imp 1021 12185
all 12186
all 12187
spec 11037 9049 11038
spec 12188 1 12189
spec 12180 12030 12190
spec 12173 0 12191
mp 1000 12192 1059
+ 8660 8925
= 12194 8925
+ 8669 8933
= 12196 8933
+ 8673 8936
= 12198 12083
imp 12197 12199
imp 898 12200
+ 8679 8943
= 12202 8
+ 8683 8946
= 12204 833
imp 12203 12205
imp 898 12206
all 12207
+ 2536 3204
= 12209 8
+ 9539 8955
= 12211 372
imp 12210 12212
imp 911 12213
all 12214
all 12215
spec 11068 8925 11069
spec 12216 57 12217
spec 12208 8925 12218
spec 12201 8 12219
mp 898 12220 953
+ 1781 1026
= 12222 1026
imp 11562 12223
imp 1000 12224
+ 1788 8986
= 12226 1016
imp 11568 12227
imp 1000 12228
all 12229
+ 9571 8995
= 12231 372
imp 11574 12232
imp 1021 12233
all 12234
all 12235
+ 2768 918
= 12237 372
imp 11091 12238
imp 1021 12239
all 12240
all 12241
all 12242
spec 1052 1186 1053
spec 12243 1010 12244
spec 12236 1 12245
spec 12230 1010 12246
spec 12225 20 12247
mp 1000 12248 1059
mp 11560 12249 11596
mp 12195 12221 12250
mp 12167 12193 12251
= 11764 11115
imp 646 12253
imp 11114 12254
= 2005 11
imp 1934 12256
imp 280 12257
all 12258
spec 10208 113 10209
spec 12259 10994 12260
spec 12255 10605 12261
mp 11112 12262 11153
mp 10728 12263 10785
subst 12164 12165 12031 12252 12264
mp 12141 12163 12265
mp 10967 12266 10992
subst 12029 12032 11860 12140 12267
mp 12003 12028 12268
+ 57 45
+ 57 11737
= 12271 0
+ 61 8848
+ 10843 12273
+ 8832 8848
= 12275 8734
+ 10849 11000
= 12277 11867
+ 61 11000
+ 10853 12279
= 12280 11873
imp 12278 12281
imp 810 12282
+ 10859 11010
= 12284 8
+ 61 11010
+ 10863 12286
= 12287 833
imp 12285 12288
imp 810 12289
all 12290
+ 2156 3575
= 12292 8
+ 61 3575
+ 10872 12294
= 12295 372
imp 12293 12296
imp 838 12297
all 12298
all 12299
+ 2360 858
= 12301 372
imp 10881 12302
imp 838 12303
all 12304
all 12305
all 12306
spec 874 8832 887
spec 12307 8848 12308
spec 12300 57 12309
spec 12291 8734 12310
spec 12283 0 12311
mp 810 12312 893
= 8768 8672
imp 10895 12314
imp 1000 12315
= 8779 1016
imp 8776 12317
imp 1000 12318
all 12319
+ 8787 11053
= 12321 372
imp 10906 12322
imp 1021 12323
all 12324
all 12325
+ 2406 918
= 12327 372
imp 10915 12328
imp 1021 12329
all 12330
all 12331
all 12332
spec 1052 8752 1053
spec 12333 8753 12334
spec 12326 1 12335
spec 12320 8478 12336
spec 12316 8 12337
mp 1000 12338 1059
mp 8755 12339 10963
mp 12276 12313 12340
= 45 12273
= 11737 0
= 12271 10970
imp 12343 12344
imp 10969 12345
+ 57 11764
= 12347 11
imp 12164 12348
imp 1099 12349
all 12350
spec 1109 45 1110
spec 12351 10843 12352
spec 12346 12273 12353
mp 10967 12354 10992
+ 10607 10995
+ 10606 8848
= 12357 8848
+ 10611 11000
= 12359 11000
+ 10615 11004
= 12361 12279
imp 12360 12362
imp 898 12363
+ 10620 11010
= 12365 8
+ 10624 11014
= 12367 833
imp 12366 12368
imp 898 12369
all 12370
= 7053 8
+ 10632 11022
= 12373 372
imp 12372 12374
imp 911 12375
all 12376
all 12377
+ 2549 113
= 12379 8
+ 4077 918
= 12381 372
imp 12380 12382
imp 911 12383
all 12384
all 12385
all 12386
spec 934 10606 947
spec 12387 8848 12388
spec 12378 57 12389
spec 12371 8848 12390
spec 12364 0 12391
mp 898 12392 953
+ 9129 8767
= 12394 8767
imp 11044 12395
imp 1000 12396
+ 9140 8778
= 12398 1016
imp 9530 12399
imp 1000 12400
all 12401
+ 10668 11053
= 12403 372
imp 11052 12404
imp 1021 12405
all 12406
all 12407
+ 2737 918
= 12409 372
imp 11061 12410
imp 1021 12411
all 12412
all 12413
all 12414
spec 1052 8660 1053
spec 12415 8753 12416
spec 12408 1 12417
spec 12402 8753 12418
spec 12397 8 12419
mp 1000 12420 1059
mp 9517 12421 11108
mp 12358 12393 12422
= 8 10787
+ 10787 0
= 11737 12425
imp 1100 12426
imp 12424 12427
= 11764 11
imp 646 12429
imp 40 12430
all 12431
spec 350 20 1676
spec 12432 10607 12433
spec 12428 10995 12434
mp 10727 12435 10836
mp 11111 12436 11196
subst 12343 12356 12273 12423 12437
mp 12342 12355 12438
subst 12272 12274 11861 12341 12439
spec 353 45 700
subst 12006 12270 11861 12440 12441
mp 12002 12269 12442
subst 11857 11862 11855 12001 12443
refl 11843
law 12445
subst 11856 11843 11855 12444 12446
+ 54 10606
+ 11855 12448
+ 11854 10606
= 12450 11854
+ 11870 10611
= 12452 11870
+ 54 10611
+ 11875 12454
= 12455 11875
imp 12453 12456
imp 898 12457
+ 839 1323
+ 824 12459
+ 12460 10620
= 12461 8
+ 61 12460
+ 54 10620
+ 12463 12464
= 12465 833
imp 12462 12466
imp 898 12467
all 12468
= 5518 8
+ 61 2139
+ 54 2537
+ 12471 12472
= 12473 372
imp 12470 12474
imp 911 12475
all 12476
all 12477
+ 2181 113
= 12479 8
+ 2362 918
= 12481 372
imp 12480 12482
imp 911 12483
all 12484
all 12485
all 12486
spec 934 11854 947
spec 12487 10606 12488
spec 12478 57 12489
spec 12469 11854 12490
spec 12458 0 12491
mp 898 12492 953
+ 11853 8660
= 12494 11853
+ 11869 8669
= 12496 11869
+ 11926 9129
= 12498 11926
imp 12497 12499
imp 898 12500
+ 12459 8679
= 12502 8
+ 61 12459
+ 12504 9140
= 12505 833
imp 12503 12506
imp 898 12507
all 12508
= 5559 8
+ 61 2138
+ 12511 10668
= 12512 372
imp 12510 12513
imp 911 12514
all 12515
all 12516
+ 2180 113
= 12518 8
+ 2408 918
= 12520 372
imp 12519 12521
imp 911 12522
all 12523
all 12524
all 12525
spec 934 11853 947
spec 12526 8660 12527
spec 12517 57 12528
spec 12509 11853 12529
spec 12501 8 12530
mp 898 12531 953
= 1305 1304
= 1314 1313
= 9999 9998
imp 12534 12535
imp 898 12536
+ 1323 1619
= 12538 8
+ 10005 1788
= 12540 833
imp 12539 12541
imp 898 12542
all 12543
= 5600 8
+ 61 2137
+ 12546 9571
= 12547 372
imp 12545 12548
imp 911 12549
all 12550
all 12551
+ 2179 113
= 12553 8
+ 2454 918
= 12555 372
imp 12554 12556
imp 911 12557
all 12558
all 12559
all 12560
spec 934 1304 947
spec 12561 1186 12562
spec 12552 57 12563
spec 12544 1304 12564
spec 12537 20 12565
mp 898 12566 953
spec 1345 113 1368
mp 898 12568 953
mp 1341 12569 1371
mp 12533 12567 12570
mp 12495 12532 12571
mp 12451 12493 12572
= 1 12448
= 11844 11855
+ 796 11870
= 11782 12576
+ 12576 0
= 11851 12578
imp 1849 12579
imp 12577 12580
= 11806 8
+ 11806 1
= 12583 11
imp 1849 12584
imp 12582 12585
all 12586
= 11828 8
+ 11828 20
= 12589 11
imp 281 12590
imp 12588 12591
all 12592
all 12593
spec 351 11844 700
spec 12594 1 12595
spec 12587 11855 12596
spec 12581 12448 12597
= 11782 0
+ 57 11790
+ 57 11781
= 12601 0
+ 10843 10438
+ 8832 10437
= 12604 11854
+ 10849 10450
= 12606 11870
+ 10853 10455
= 12608 11875
imp 12607 12609
imp 810 12610
+ 10859 11220
= 12612 8
+ 61 11220
+ 10863 12614
= 12615 833
imp 12613 12616
imp 810 12617
all 12618
= 5791 8
+ 61 2148
+ 10872 12621
= 12622 372
imp 12620 12623
imp 838 12624
all 12625
all 12626
spec 12307 10437 12308
spec 12627 57 12628
spec 12619 11854 12629
spec 12611 0 12630
mp 810 12631 893
+ 8752 10436
= 12633 11853
+ 8762 10449
= 12635 11869
+ 8766 10502
= 12637 11926
imp 12636 12638
imp 810 12639
+ 8773 11219
= 12641 8
+ 8777 11263
= 12643 833
imp 12642 12644
imp 810 12645
all 12646
= 5827 8
+ 8787 11270
= 12649 372
imp 12648 12650
imp 838 12651
all 12652
all 12653
spec 10922 10436 10923
spec 12654 57 12655
spec 12647 11853 12656
spec 12640 8 12657
mp 810 12658 893
= 1411 1304
= 1418 1313
= 10060 9998
imp 12661 12662
imp 810 12663
+ 1034 854
= 12665 8
+ 1037 11302
= 12667 833
imp 12666 12668
imp 810 12669
all 12670
= 5863 8
+ 8814 11309
= 12673 372
imp 12672 12674
imp 838 12675
all 12676
all 12677
spec 10953 825 10954
spec 12678 57 12679
spec 12671 1304 12680
spec 12664 20 12681
mp 810 12682 893
spec 1434 113 1446
mp 810 12684 893
mp 896 12685 963
mp 12660 12683 12686
mp 12634 12659 12687
mp 12605 12632 12688
= 11790 10438
= 11781 0
= 12601 10970
imp 12691 12692
imp 10969 12693
= 11805 0
+ 57 11805
= 12696 11
imp 12695 12697
imp 1099 12698
all 12699
spec 1109 11790 1110
spec 12700 10843 12701
spec 12694 10438 12702
mp 10967 12703 10992
+ 61 8629
+ 12705 10605
+ 8629 9049
= 12707 10437
+ 10447 10446
= 12709 10450
+ 61 10447
+ 12711 10614
= 12712 10455
imp 12710 12713
imp 898 12714
+ 10460 10459
= 12716 8
+ 61 10460
+ 12718 10623
= 12719 833
imp 12717 12720
imp 898 12721
all 12722
+ 10470 3205
= 12724 8
+ 61 10470
+ 12726 10631
= 12727 372
imp 12725 12728
imp 911 12729
all 12730
all 12731
+ 2136 2172
+ 853 12733
+ 12734 113
= 12735 8
+ 61 12734
+ 12737 918
= 12738 372
imp 12736 12739
imp 911 12740
all 12741
all 12742
all 12743
spec 934 8629 947
spec 12744 9049 12745
spec 12732 57 12746
spec 12723 10437 12747
spec 12715 0 12748
mp 898 12749 953
+ 8478 8925
= 12751 10436
+ 8493 8933
= 12753 10449
+ 8499 8936
= 12755 10502
imp 12754 12756
imp 898 12757
+ 8506 8943
= 12759 8
+ 8512 8946
= 12761 833
imp 12760 12762
imp 898 12763
all 12764
+ 8520 3204
= 12766 8
+ 8523 8955
= 12768 372
imp 12767 12769
imp 911 12770
all 12771
all 12772
+ 12733 113
= 12774 8
+ 61 12733
+ 12776 918
= 12777 372
imp 12775 12778
imp 911 12779
all 12780
all 12781
all 12782
spec 934 8478 947
spec 12783 8925 12784
spec 12773 57 12785
spec 12765 10436 12786
spec 12758 8 12787
mp 898 12788 953
= 1696 10059
imp 11436 12790
imp 898 12791
+ 1702 8986
= 12793 833
imp 11442 12794
imp 898 12795
all 12796
+ 8566 8995
= 12798 372
imp 11449 12799
imp 911 12800
all 12801
all 12802
+ 61 2172
+ 12804 918
= 12805 372
imp 10946 12806
imp 911 12807
all 12808
all 12809
all 12810
spec 934 827 947
spec 12811 1010 12812
spec 12803 57 12813
spec 12797 825 12814
spec 12792 20 12815
mp 898 12816 953
mp 11435 12817 11464
mp 12752 12789 12818
mp 12708 12750 12819
= 11789 12705
+ 796 10447
= 11780 12822
+ 12822 0
= 11781 12824
imp 646 12825
imp 12823 12826
= 11804 8
= 11805 11
imp 1934 12829
imp 12828 12830
all 12831
= 11826 8
+ 11826 20
= 12834 11
imp 281 12835
imp 12833 12836
all 12837
all 12838
spec 351 11789 700
spec 12839 113 12840
spec 12832 12705 12841
spec 12827 10605 12842
= 11780 0
+ 796 8752
+ 61 12845
+ 12846 10995
+ 12845 8848
= 12848 8629
+ 811 8762
+ 12850 11000
= 12851 10447
+ 61 12850
+ 12853 11004
= 12854 12711
imp 12852 12855
imp 898 12856
+ 824 8773
+ 12858 11010
= 12859 8
+ 61 12858
+ 12861 11014
= 12862 833
imp 12860 12863
imp 898 12864
all 12865
+ 839 2155
+ 12867 3575
= 12868 8
+ 61 12867
+ 12870 11022
= 12871 372
imp 12869 12872
imp 911 12873
all 12874
all 12875
+ 853 2173
+ 12877 113
= 12878 8
+ 61 12877
+ 12880 918
= 12881 372
imp 12879 12882
imp 911 12883
all 12884
all 12885
all 12886
spec 934 12845 947
spec 12887 8848 12888
spec 12876 57 12889
spec 12866 8629 12890
spec 12857 0 12891
mp 898 12892 953
+ 61 8762
+ 12894 8767
= 12895 8499
imp 10895 12896
imp 898 12897
+ 61 8773
+ 12899 8778
= 12900 833
imp 8776 12901
imp 898 12902
all 12903
+ 61 2155
+ 12905 11053
= 12906 372
imp 10906 12907
imp 911 12908
all 12909
all 12910
+ 61 2173
+ 12912 918
= 12913 372
imp 10915 12914
imp 911 12915
all 12916
all 12917
all 12918
spec 934 8752 947
spec 12919 8753 12920
spec 12911 57 12921
spec 12904 8478 12922
spec 12898 8 12923
mp 898 12924 953
mp 8755 12925 10963
mp 12849 12893 12926
= 11788 12846
+ 796 12850
= 11779 12929
+ 12929 0
= 11780 12931
imp 1100 12932
imp 12930 12933
= 11803 8
= 11804 11
imp 646 12936
imp 12935 12937
all 12938
= 11825 8
+ 11825 20
= 12941 11
imp 281 12942
imp 12940 12943
all 12944
all 12945
spec 351 11788 700
spec 12946 20 12947
spec 12939 12846 12948
spec 12934 10995 12949
= 11779 0
+ 61 8888
+ 10843 12952
+ 8832 8888
= 12954 12845
+ 10849 10999
= 12956 12850
+ 61 10999
+ 10853 12958
= 12959 12853
imp 12957 12960
imp 810 12961
+ 10859 11009
= 12963 8
+ 61 11009
+ 10863 12965
= 12966 833
imp 12964 12967
imp 810 12968
all 12969
+ 2156 3570
= 12971 8
+ 61 3570
+ 10872 12973
= 12974 372
imp 12972 12975
imp 838 12976
all 12977
all 12978
spec 12307 8888 12308
spec 12979 57 12980
spec 12970 12845 12981
spec 12962 0 12982
mp 810 12983 893
+ 8752 8660
= 12985 8752
+ 8762 8669
= 12987 8762
+ 8766 8673
= 12989 12894
imp 12988 12990
imp 810 12991
+ 8773 8679
= 12993 8
+ 8777 8683
= 12995 833
imp 12994 12996
imp 810 12997
all 12998
= 5237 8
+ 8787 9539
= 13001 372
imp 13000 13002
imp 838 13003
all 13004
all 13005
spec 10922 8660 10923
spec 13006 57 13007
spec 12999 8752 13008
spec 12992 8 13009
mp 810 13010 893
+ 1025 1781
= 13012 1025
imp 10929 13013
imp 1000 13014
+ 1037 1788
= 13016 1016
imp 8715 13017
imp 1000 13018
all 13019
+ 8814 9571
= 13021 372
imp 10937 13022
imp 1021 13023
all 13024
all 13025
+ 2452 918
= 13027 372
imp 10946 13028
imp 1021 13029
all 13030
all 13031
all 13032
spec 1052 827 1053
spec 13033 1186 13034
spec 13026 1 13035
spec 13020 827 13036
spec 13015 20 13037
mp 1000 13038 1059
mp 8704 13039 10962
mp 12986 13011 13040
mp 12955 12984 13041
= 11 12952
= 11779 10970
imp 10157 13044
imp 10969 13045
= 345 0
= 11803 11
imp 13047 13048
imp 1099 13049
all 13050
spec 1109 11 1110
spec 13051 10843 13052
spec 13046 12952 13053
mp 10967 13054 10992
+ 10994 10607
+ 8888 10606
= 13057 8888
+ 10999 10611
= 13059 10999
+ 11003 10615
= 13061 12958
imp 13060 13062
imp 810 13063
+ 11009 10620
= 13065 8
+ 11013 10624
= 13067 833
imp 13066 13068
imp 810 13069
all 13070
= 4072 8
+ 11021 10632
= 13073 372
imp 13072 13074
imp 838 13075
all 13076
all 13077
+ 4076 858
= 13079 372
imp 11030 13080
imp 838 13081
all 13082
all 13083
all 13084
spec 874 8888 887
spec 13085 10606 13086
spec 13078 57 13087
spec 13071 8888 13088
spec 13064 0 13089
mp 810 13090 893
+ 8660 8660
= 13092 8660
+ 8669 8669
= 13094 8669
+ 8673 9129
= 13096 8673
imp 13095 13097
imp 898 13098
+ 8679 8679
= 13100 8
+ 8683 9140
= 13102 833
imp 13101 13103
imp 898 13104
all 13105
= 4115 8
+ 9539 10668
= 13108 372
imp 13107 13109
imp 911 13110
all 13111
all 13112
spec 11068 8660 11069
spec 13113 57 13114
spec 13106 8660 13115
spec 13099 8 13116
mp 898 13117 953
+ 1781 1781
= 13119 1781
imp 11075 13120
imp 1000 13121
+ 1788 1788
= 13123 1016
imp 9562 13124
imp 1000 13125
all 13126
+ 9571 9571
= 13128 372
imp 11083 13129
imp 1021 13130
all 13131
all 13132
spec 12243 1186 12244
spec 13133 1 13134
spec 13127 1186 13135
spec 13122 20 13136
mp 1000 13137 1059
mp 9553 13138 11107
mp 13093 13118 13139
mp 13058 13091 13140
= 21 11115
imp 105 13142
imp 11114 13143
spec 349 10994 10210
spec 13144 10607 13145
mp 11112 13146 11153
mp 10727 13147 10836
subst 10157 13056 12952 13141 13148
mp 13043 13055 13149
subst 12951 12953 12846 13042 13150
mp 12928 12950 13151
mp 11111 13152 11196
subst 12844 12847 12705 12927 13153
mp 12821 12843 13154
mp 10728 13155 10785
subst 12691 12706 10438 12820 13156
mp 12690 12704 13157
subst 12602 12603 11855 12689 13158
spec 353 11790 700
subst 12599 12600 11855 13159 13160
mp 12575 12598 13161
= 1 10606
spec 1851 10606 1852
= 1 8660
spec 1856 8660 1857
= 1 1186
spec 7171 1186 7172
spec 7176 1 7177
mp 1854 13169 1860
mp 13167 13168 13170
mp 13165 13166 13171
mp 13163 13164 13172
mp 12574 13162 13173
subst 11852 12449 11855 12573 13174
subst 11852 11855 11843 12447 13175
mp 11849 11850 13176
intro 13177
mp 11802 11847 13178
+ 11792 0
= 13180 11780
imp 13181 95
all 13182
imp 13183 95
+ 11808 0
= 13185 11804
imp 13186 95
all 13187
imp 13188 95
+ 11804 8
= 11814 13190
imp 13191 95
all 13192
imp 13193 95
imp 11770 13194
imp 13189 13195
+ 12017 0
= 13197 11826
imp 13198 95
all 13199
imp 13200 95
+ 12019 0
+ 11826 8
= 13202 13203
imp 13204 95
all 13205
imp 13206 95
imp 109 13207
imp 13201 13208
all 13209
+ 2075 57
+ 13211 0
= 13212 113
imp 13213 95
all 13214
imp 13215 95
+ 13211 20
+ 13217 0
= 13218 136
imp 13219 95
all 13220
imp 13221 95
imp 109 13222
imp 13216 13223
all 13224
all 13225
spec 145 11841 700
spec 13226 11789 13227
spec 13210 11842 13228
spec 13196 113 13229
+ 11764 0
= 13231 11779
imp 13232 95
all 13233
imp 13234 95
+ 2005 0
= 13236 11803
imp 13237 95
all 13238
imp 13239 95
+ 11803 8
= 13185 13241
imp 13242 95
all 13243
imp 13244 95
imp 225 13245
imp 13240 13246
= 8135 11825
imp 13248 95
all 13249
imp 13250 95
+ 12154 0
+ 11825 8
= 13252 13253
imp 13254 95
all 13255
imp 13256 95
imp 109 13257
imp 13251 13258
all 13259
= 8150 113
imp 13261 95
all 13262
imp 13263 95
+ 2075 20
+ 13265 0
= 13266 136
imp 13267 95
all 13268
imp 13269 95
imp 109 13270
imp 13264 13271
all 13272
all 13273
spec 145 11737 700
spec 13274 11788 13275
spec 13260 57 13276
spec 13247 20 13277
= 129 21
imp 13279 95
all 13280
imp 13281 95
= 114 57
imp 13283 95
all 13284
imp 13285 95
= 663 8
imp 13287 95
all 13288
imp 13289 95
= 13236 742
imp 13291 95
all 13292
imp 13293 95
imp 13290 13294
imp 13286 13295
= 129 57
imp 13297 95
all 13298
imp 13299 95
= 135 742
imp 13301 95
all 13302
imp 13303 95
imp 109 13304
imp 13300 13305
all 13306
= 663 113
imp 13308 95
all 13309
imp 13310 95
= 11641 136
imp 13312 95
all 13313
imp 13314 95
imp 109 13315
imp 13311 13316
all 13317
all 13318
spec 145 8 700
spec 13319 57 13320
spec 13307 113 13321
spec 13296 11 13322
mp 679 13323 700
= 113 11
imp 646 13290
spec 111 113 700
spec 13326 11 13327
= 0 21
refl 11
law 13330
subst 13329 11 113 700 13331
mp 13325 13328 13332
mp 13282 13324 13333
mp 13235 13278 13334
mp 299 13335 700
mp 13184 13230 13336
mp 11762 13337 700
mp 11798 13179 13338
mp 11787 11791 13339
intro 13340
mp 11763 11778 13341
intro 13342
intro 13343
intro 13344
gen 13345
gen 13346
gen 13347
gen 13348
spec 11756 565 13349
spec 11746 538 13350
spec 11736 362 13351
spec 11723 237 13352
mp 657 13353 700
mp 566 13354 700
mp 578 13355 700
mp 613 700 13356
mp 615 11713 13357
intro 13358
mp 578 700 700
mp 580 13359 13360
mp 699 700 13361
intro 13362
mp 698 1929 13363
intro 13364
dne 13365
intro 13366
imp 9726 11727
imp 231 471
all 13369
imp 724 95
spec 1528 57 1529
+ 20 57
s 13373
+ 13374 0
= 13375 13373
imp 13376 95
all 13377
imp 13378 95
+ 8 57
spec 173 13380 700
+ 9 160
+ 13382 0
= 13383 13373
imp 13384 95
all 13385
imp 13386 95
= 13375 13382
imp 13388 95
all 13389
imp 13390 95
+ 113 57
s 13392
+ 13393 0
+ 160 258
= 13394 13395
imp 13396 95
all 13397
imp 13398 95
+ 13395 0
= 13400 8
imp 13401 95
all 13402
imp 13403 95
= 13394 8
imp 13405 95
all 13406
imp 13407 95
imp 13404 13408
imp 13399 13409
+ 128 57
s 13411
+ 13412 0
= 13413 20
imp 13414 95
all 13415
imp 13416 95
= 13413 8
imp 13418 95
all 13419
imp 13420 95
imp 109 13421
imp 13417 13422
all 13423
+ 185 9
s 13380
spec 126 13426 700
spec 13424 13425 13427
spec 13410 13380 13428
+ 13426 0
= 13430 13425
spec 13389 0 700
+ 13374 8
= 13433 0
= 0 13382
= 13382 0
+ 805 802
+ 818 817
= 13438 820
imp 1406 13439
imp 898 13440
+ 831 830
= 13442 833
imp 1412 13443
imp 898 13444
all 13445
+ 846 845
= 13447 372
imp 1419 13448
imp 911 13449
all 13450
all 13451
spec 1709 801 1710
spec 13452 57 13453
spec 13446 797 13454
spec 13441 0 13455
mp 898 13456 953
mp 1404 13457 1449
= 13382 1720
imp 976 13459
imp 9964 13460
= 13395 11
imp 1671 13462
imp 9968 13463
all 13464
spec 9973 9 9974
spec 13465 805 13466
spec 13461 802 13467
mp 966 13468 1287
mp 967 13469 1170
subst 13436 13437 798 13458 13470
refl 13425
law 13472
subst 13435 13425 798 13471 13473
= 13426 1293
= 13374 1375
= 13433 1377
imp 105 13477
imp 13476 13478
= 13393 8
+ 13393 20
= 13481 11
imp 281 13482
imp 13480 13483
all 13484
= 13412 8
+ 13412 20
= 13487 11
imp 281 13488
imp 13486 13489
all 13490
all 13491
spec 351 13426 700
spec 13492 0 13493
spec 13485 1293 13494
spec 13479 1174 13495
= 13374 0
+ 57 13380
+ 57 13373
= 13499 0
= 13380 802
= 13373 0
= 13499 1095
imp 13502 13503
imp 1094 13504
= 13392 0
+ 57 13392
= 13507 11
imp 13506 13508
imp 1099 13509
all 13510
spec 1109 13380 1110
spec 13511 993 13512
spec 13505 802 13513
mp 1092 13514 1135
+ 995 993
+ 1005 1004
= 13517 817
imp 10092 13518
imp 1000 13519
+ 1014 1013
= 13521 1016
imp 10099 13522
imp 1000 13523
all 13524
= 12118 372
imp 10107 13526
imp 1021 13527
all 13528
all 13529
+ 8986 918
= 13531 372
imp 10116 13532
imp 1021 13533
all 13534
all 13535
all 13536
spec 1052 994 1053
spec 13537 804 13538
spec 13530 1 13539
spec 13525 801 13540
spec 13520 0 13541
mp 1000 13542 1059
mp 10090 13543 10133
= 13373 10200
imp 1115 13545
imp 10199 13546
= 13392 11
imp 1115 13548
imp 280 13549
all 13550
spec 10208 57 10209
spec 13551 995 13552
spec 13547 993 13553
mp 1091 13554 1166
mp 1092 13555 1135
subst 13502 13516 802 13544 13556
mp 13501 13515 13557
subst 13500 1402 1293 1450 13558
spec 353 13380 700
subst 13497 13498 1293 13559 13560
mp 13475 13496 13561
mp 1247 13562 1283
subst 13434 1294 798 1373 13563
subst 13434 798 13425 13474 13564
mp 13431 13432 13565
intro 13566
mp 13391 13429 13567
= 13400 136
imp 13569 95
all 13570
imp 13571 95
imp 1526 13572
imp 303 13573
spec 10287 9 10301
spec 13574 57 13575
mp 231 13576 700
mp 724 13577 700
mp 13387 13568 13578
mp 13379 13381 13579
intro 13580
mp 13371 13372 13581
intro 13582
gen 13583
gen 13584
spec 13370 565 13585
spec 13368 538 13586
mp 8330 13587 700
mp 537 700 13588
mp 444 13367 13589
intro 13590
= 5 1942
imp 13592 95
all 13593
imp 13594 95
imp 9726 13595
= 5 20
imp 13597 95
all 13598
imp 13599 95
imp 231 13600
all 13601
= 161 1
imp 13603 95
all 13604
imp 13605 95
imp 13606 95
spec 1528 1 1529
= 221 1
imp 13609 95
all 13610
imp 13611 95
spec 173 1 700
= 221 160
imp 13614 95
all 13615
imp 13616 95
= 221 258
imp 13618 95
all 13619
imp 13620 95
imp 1526 225
imp 13621 13622
imp 109 225
imp 471 13624
all 13625
spec 126 57 700
spec 13626 9 13627
spec 13623 1 13628
= 742 9
spec 13615 8 700
= 0 160
refl 9
law 13633
subst 13632 9 802 1170 13634
= 897 0
+ 993 1760
+ 1004 1766
= 13638 1004
imp 1180 13639
imp 1000 13640
+ 1013 1773
= 13642 1016
imp 1188 13643
imp 1000 13644
all 13645
= 13012 372
imp 1197 13647
imp 1021 13648
all 13649
all 13650
spec 1044 1173 1054
spec 13651 1 13652
spec 13646 804 13653
spec 13641 0 13654
mp 1000 13655 1059
mp 1177 13656 1245
= 897 1095
imp 1849 13658
imp 1094 13659
= 897 11
imp 1849 13661
imp 1099 13662
all 13663
spec 1109 1 1110
spec 13664 993 13665
spec 13660 1760 13666
mp 1092 13667 1135
mp 1831 13668 1862
subst 13636 13637 993 13657 13669
spec 353 1 700
subst 1115 897 993 13670 13671
mp 1092 1113 13672
mp 1091 13673 1166
subst 992 996 802 1090 13674
subst 992 802 9 13635 13675
mp 13630 13631 13676
intro 13677
mp 13617 13629 13678
mp 13606 13679 700
mp 13612 13613 13680
intro 13681
mp 13607 13608 13682
intro 13683
gen 13684
gen 13685
spec 13602 565 13686
spec 13596 538 13687
mp 8330 13688 700
mp 599 700 13689
mp 293 13591 13690
intro 13691
imp 9726 8338
imp 231 196
all 13694
s 21
+ 13696 0
= 13697 21
imp 13698 95
all 13699
imp 13700 95
spec 173 11 700
= 13383 21
imp 13703 95
all 13704
imp 13705 95
= 13697 13382
imp 13707 95
all 13708
imp 13709 95
s 345
+ 13711 0
= 13712 13395
imp 13713 95
all 13714
imp 13715 95
= 13712 8
imp 13717 95
all 13718
imp 13719 95
imp 13404 13720
imp 13716 13721
s 365
+ 13723 0
= 13724 20
imp 13725 95
all 13726
imp 13727 95
= 13724 8
imp 13729 95
all 13730
imp 13731 95
imp 109 13732
imp 13728 13733
all 13734
spec 126 12 700
spec 13735 13425 13736
spec 13722 11 13737
+ 12 57
= 13739 13425
spec 13708 57 700
+ 13696 57
= 13742 0
+ 1591 993
+ 1600 1004
= 13745 820
imp 816 13746
imp 898 13747
+ 10053 1013
= 13749 833
imp 829 13750
imp 898 13751
all 13752
+ 10059 1025
= 13754 372
imp 844 13755
imp 911 13756
all 13757
all 13758
+ 11302 918
= 13760 372
imp 856 13761
imp 911 13762
all 13763
all 13764
all 13765
spec 934 801 947
spec 13766 804 13767
spec 13759 57 13768
spec 13753 797 13769
spec 13748 0 13770
mp 898 13771 953
mp 808 13772 964
= 12 1591
+ 796 812
= 13696 13775
+ 13775 0
= 13742 13777
imp 1115 13778
imp 13776 13779
= 13711 8
+ 13711 57
= 13782 11
imp 1115 13783
imp 13781 13784
all 13785
= 13723 8
+ 13723 20
= 13788 11
imp 281 13789
imp 13787 13790
all 13791
all 13792
spec 351 12 700
spec 13793 57 13794
spec 13786 1591 13795
spec 13780 993 13796
= 13696 0
+ 993 10087
+ 1004 10093
= 13800 1600
imp 1003 13801
imp 810 13802
+ 1013 10100
= 13804 833
imp 1012 13805
imp 810 13806
all 13807
= 11437 372
imp 1024 13809
imp 838 13810
all 13811
all 13812
spec 1211 994 1212
spec 13813 57 13814
spec 13808 801 13815
spec 13803 0 13816
mp 810 13817 893
mp 998 13818 1089
= 11779 1095
imp 10157 13820
imp 1094 13821
spec 13051 993 13052
spec 13822 10087 13823
mp 1092 13824 1135
mp 10135 13825 10215
subst 12951 13799 1591 13819 13826
spec 353 11 700
subst 13798 11788 1591 13827 13828
mp 13774 13797 13829
mp 1092 13830 1135
subst 13743 13744 798 13773 13831
subst 13743 798 13425 13474 13832
mp 13740 13741 13833
intro 13834
mp 13710 13738 13835
spec 13574 0 13575
mp 231 13837 700
mp 178 13838 700
mp 13706 13836 13839
mp 13701 13702 13840
intro 13841
mp 341 1530 13842
intro 13843
gen 13844
gen 13845
spec 13695 565 13846
spec 13693 362 13847
mp 552 13848 700
mp 564 700 13849
mp 566 13692 13850
intro 13851
imp 1880 95
spec 9742 1 9743
s 5023
+ 13855 0
= 13856 5023
imp 13857 95
all 13858
imp 13859 95
spec 173 1146 700
+ 9 20
+ 13862 0
= 13863 5023
imp 13864 95
all 13865
imp 13866 95
= 13856 13862
imp 13868 95
all 13869
imp 13870 95
s 4319
+ 13872 0
+ 160 113
= 13873 13874
imp 13875 95
all 13876
imp 13877 95
+ 13874 0
= 13879 8
imp 13880 95
all 13881
imp 13882 95
= 13873 8
imp 13884 95
all 13885
imp 13886 95
imp 13883 13887
imp 13878 13888
s 4220
+ 13890 0
= 13891 20
imp 13892 95
all 13893
imp 13894 95
= 13891 8
imp 13896 95
all 13897
imp 13898 95
imp 109 13899
imp 13895 13900
all 13901
+ 185 8
s 1146
spec 126 13904 700
spec 13902 13903 13905
spec 13889 1146 13906
+ 13904 0
= 13908 13903
spec 13869 0 700
+ 13855 8
= 13911 0
= 0 13862
= 13862 0
= 13862 1720
imp 281 13915
imp 9964 13916
= 13874 11
imp 1100 13918
imp 9968 13919
all 13920
spec 9973 8 9974
spec 13921 805 13922
spec 13917 995 13923
mp 966 13924 1287
mp 1091 13925 1166
subst 13914 1686 1591 1716 13926
refl 13903
law 13928
subst 13913 13903 1591 13927 13929
+ 802 1174
+ 801 1173
= 13932 801
+ 812 1178
= 13934 812
+ 817 1181
= 13936 1600
imp 13935 13937
imp 810 13938
= 11292 8
+ 830 1189
= 13941 833
imp 13940 13942
imp 810 13943
all 13944
= 11294 8
+ 845 1198
= 13947 372
imp 13946 13948
imp 838 13949
all 13950
all 13951
spec 865 1173 888
spec 13952 57 13953
spec 13945 801 13954
spec 13939 0 13955
mp 810 13956 893
spec 2798 8 2810
mp 898 13958 953
mp 898 13959 953
mp 13933 13957 13960
= 13904 802
= 13855 968
= 13911 971
imp 105 13964
imp 13963 13965
= 13872 8
+ 13872 20
= 13968 11
imp 281 13969
imp 13967 13970
all 13971
= 13890 8
+ 13890 20
= 13974 11
imp 281 13975
imp 13973 13976
all 13977
all 13978
spec 351 13904 700
spec 13979 0 13980
spec 13972 802 13981
spec 13966 1174 13982
= 13855 0
+ 57 1146
+ 57 5023
= 13986 0
= 1146 995
= 5023 0
= 13986 1095
imp 13989 13990
imp 1094 13991
= 4319 0
+ 57 4319
= 13994 11
imp 13993 13995
imp 1099 13996
all 13997
spec 1109 1146 1110
spec 13998 993 13999
spec 13992 995 14000
mp 1092 14001 1135
+ 995 1760
+ 1005 1766
= 14004 1005
imp 10162 14005
imp 1000 14006
+ 1014 1773
= 14008 1016
imp 10168 14009
imp 1000 14010
all 14011
= 10690 372
imp 10175 14013
imp 1021 14014
all 14015
all 14016
spec 13537 1173 13538
spec 14017 1 14018
spec 14012 994 14019
spec 14007 0 14020
mp 1000 14021 1059
mp 10160 14022 10197
= 5023 10200
imp 1849 14024
imp 10199 14025
= 4319 11
imp 1849 14027
imp 280 14028
all 14029
spec 10208 1 10209
spec 14030 995 14031
spec 14026 1760 14032
mp 1091 14033 1166
mp 1831 14034 1862
subst 13989 14003 995 14023 14035
mp 13988 14002 14036
subst 13987 996 802 1090 14037
spec 353 1146 700
subst 13984 13985 802 14038 14039
mp 13962 13983 14040
mp 1247 14041 1283
subst 13912 13931 1591 13961 14042
subst 13912 1591 13903 13930 14043
mp 13909 13910 14044
intro 14045
mp 13871 13907 14046
= 13879 136
imp 14048 95
all 14049
imp 14050 95
imp 122 14051
imp 303 14052
spec 10287 8 10301
spec 14053 1 14054
mp 231 14055 700
mp 1880 14056 700
mp 13867 14047 14057
mp 13860 13861 14058
intro 14059
mp 13853 13854 14060
intro 14061
gen 14062
gen 14063
spec 13370 565 14064
spec 13368 538 14065
mp 8330 14066 700
mp 537 700 14067
mp 558 13852 14068
intro 14069
mp 552 14070 14068
intro 14071
mp 544 14072 14068
intro 14073
= 565 1
= 614 614
imp 14075 14076
* 533 0
+ 14078 609
= 14079 609
imp 14080 95
all 14081
imp 14082 95
imp 14083 95
imp 695 14084
imp 14085 95
imp 537 14086
imp 14087 95
imp 14077 14088
imp 14089 95
imp 14075 696
+ 14078 237
= 14092 609
imp 14093 95
all 14094
imp 14095 95
imp 14096 95
imp 558 14097
imp 14098 95
imp 537 14099
imp 14100 95
imp 14091 14101
imp 14102 95
= 533 1
= 237 609
imp 14104 14105
s 362
+ 14107 0
= 14108 1942
imp 14109 95
all 14110
imp 14111 95
* 1942 0
+ 14113 362
= 14114 1946
imp 14115 95
all 14116
imp 14117 95
imp 14118 95
imp 14112 14119
imp 14120 95
imp 11727 14121
imp 14122 95
imp 14106 14123
imp 14124 95
= 0 609
imp 14104 14126
+ 14113 8
= 14128 1946
imp 14129 95
all 14130
imp 14131 95
imp 14132 95
imp 9726 14133
imp 14134 95
imp 11727 14135
imp 14136 95
imp 14127 14137
imp 14138 95
imp 14139 1934
imp 14125 14140
= 1942 1
= 8 1946
imp 14142 14143
= 221 1957
imp 14145 95
all 14146
imp 14147 95
* 1957 0
+ 14149 20
= 14150 1961
imp 14151 95
all 14152
imp 14153 95
imp 14154 95
imp 8352 14155
imp 14156 95
imp 14148 14157
imp 14158 95
imp 14144 14159
imp 14160 95
= 0 1946
imp 14142 14162
= 10 1957
imp 14164 95
all 14165
imp 14166 95
+ 14149 8
= 14168 1961
imp 14169 95
all 14170
imp 14171 95
imp 14172 95
imp 14167 14173
imp 14174 95
imp 14148 14175
imp 14176 95
imp 14163 14177
imp 14178 95
imp 14179 105
imp 14161 14180
all 14181
= 8 1961
imp 293 14183
+ 565 1957
= 305 14185
imp 14186 95
all 14187
imp 14188 95
imp 14189 95
imp 303 14190
imp 14191 95
imp 299 14192
imp 14193 95
imp 14184 14194
imp 14195 95
= 0 1961
imp 293 14197
= 323 14185
imp 14199 95
all 14200
imp 14201 95
imp 14202 95
imp 322 14203
imp 14204 95
imp 299 14205
imp 14206 95
imp 14198 14207
imp 14208 95
imp 14209 105
imp 14196 14210
all 14211
all 14212
spec 339 614 700
spec 14213 565 14214
spec 14182 128 14215
spec 14141 614 14216
mp 14103 14217 700
refl 614
law 14219
intro 14220
mp 14077 700 14221
mp 695 700 700
* 565 1
+ 14224 614
= 14225 614
spec 14081 1 700
* 533 1
+ 14228 609
= 14229 0
+ 1 614
spec 6 614 700
+ 0 609
= 14229 14233
mul0 565
law 14235
refl 14225
law 14237
subst 14234 14224 1 14236 14238
subst 14230 14231 614 14232 14239
mp 14226 14227 14240
intro 14241
mp 14083 14223 14242
intro 14243
intro 14244
mp 14087 14222 14245
intro 14246
mp 14090 14218 14247
intro 14248
mp 697 14074 14249
intro 14250
imp 14075 1122
+ 14078 57
= 14253 57
imp 14254 95
all 14255
imp 14256 95
imp 14257 95
imp 689 14258
imp 14259 95
imp 537 14260
imp 14261 95
imp 14252 14262
imp 14263 95
imp 14075 690
+ 14078 546
= 14266 57
imp 14267 95
all 14268
imp 14269 95
imp 14270 95
imp 552 14271
imp 14272 95
imp 537 14273
imp 14274 95
imp 14265 14275
imp 14276 95
imp 14104 1933
= 540 1942
imp 14279 95
all 14280
imp 14281 95
+ 14113 538
= 14283 57
imp 14284 95
all 14285
imp 14286 95
imp 14287 95
imp 14282 14288
imp 14289 95
imp 11727 14290
imp 14291 95
imp 14278 14292
imp 14293 95
= 0 57
imp 14104 14295
= 14128 57
imp 14297 95
all 14298
imp 14299 95
imp 14300 95
imp 9726 14301
imp 14302 95
imp 11727 14303
imp 14304 95
imp 14296 14305
imp 14306 95
imp 14307 3890
imp 14294 14308
= 8 57
imp 14142 14310
= 14150 57
imp 14312 95
all 14313
imp 14314 95
imp 14315 95
imp 8352 14316
imp 14317 95
imp 14148 14318
imp 14319 95
imp 14311 14320
imp 14321 95
imp 14142 14295
= 14168 57
imp 14324 95
all 14325
imp 14326 95
imp 14327 95
imp 14167 14328
imp 14329 95
imp 14148 14330
imp 14331 95
imp 14323 14332
imp 14333 95
imp 14334 105
imp 14322 14335
all 14336
imp 293 14310
= 305 57
imp 14339 95
all 14340
imp 14341 95
imp 14342 95
imp 303 14343
imp 14344 95
imp 299 14345
imp 14346 95
imp 14338 14347
imp 14348 95
imp 293 14295
= 323 57
imp 14351 95
all 14352
imp 14353 95
imp 14354 95
imp 322 14355
imp 14356 95
imp 299 14357
imp 14358 95
imp 14350 14359
imp 14360 95
imp 14361 105
imp 14349 14362
all 14363
all 14364
spec 339 57 700
spec 14365 565 14366
spec 14337 362 14367
spec 14309 57 14368
mp 14277 14369 700
intro 1133
mp 14252 700 14371
mp 689 700 700
+ 14224 57
= 14374 57
spec 14255 1 700
+ 14228 57
= 14377 0
+ 0 57
= 14377 14379
refl 14374
law 14381
subst 14380 14224 1 14236 14382
subst 14378 809 57 893 14383
mp 14375 14376 14384
intro 14385
mp 14257 14373 14386
intro 14387
intro 14388
mp 14261 14372 14389
intro 14390
mp 14264 14370 14391
intro 14392
mp 691 14251 14393
intro 14394
imp 14075 1854
+ 14078 1
= 14397 1
imp 14398 95
all 14399
imp 14400 95
imp 14401 95
imp 537 14402
imp 14403 95
imp 537 14404
imp 14405 95
imp 14396 14406
imp 14407 95
imp 14075 684
+ 14078 538
= 14410 1
imp 14411 95
all 14412
imp 14413 95
imp 14414 95
imp 544 14415
imp 14416 95
imp 537 14417
imp 14418 95
imp 14409 14419
imp 14420 95
= 538 1
imp 14104 14422
= 702 1942
imp 14424 95
all 14425
imp 14426 95
+ 14113 565
= 14428 1
imp 14429 95
all 14430
imp 14431 95
imp 14432 95
imp 14427 14433
imp 14434 95
imp 11727 14435
imp 14436 95
imp 14423 14437
imp 14438 95
imp 14104 183
= 14128 1
imp 14441 95
all 14442
imp 14443 95
imp 14444 95
imp 9726 14445
imp 14446 95
imp 11727 14447
imp 14448 95
imp 14440 14449
imp 14450 95
= 538 0
imp 14451 14452
imp 14439 14453
imp 14142 444
= 14150 1
imp 14456 95
all 14457
imp 14458 95
imp 14459 95
imp 8352 14460
imp 14461 95
imp 14148 14462
imp 14463 95
imp 14455 14464
imp 14465 95
imp 14142 183
= 14168 1
imp 14468 95
all 14469
imp 14470 95
imp 14471 95
imp 14167 14472
imp 14473 95
imp 14148 14474
imp 14475 95
imp 14467 14476
imp 14477 95
imp 14478 105
imp 14466 14479
all 14480
= 305 1
imp 14482 95
all 14483
imp 14484 95
imp 14485 95
imp 303 14486
imp 14487 95
imp 299 14488
imp 14489 95
imp 445 14490
imp 14491 95
imp 293 183
= 323 1
imp 14494 95
all 14495
imp 14496 95
imp 14497 95
imp 322 14498
imp 14499 95
imp 299 14500
imp 14501 95
imp 14493 14502
imp 14503 95
imp 14504 105
imp 14492 14505
all 14506
all 14507
spec 339 1 700
spec 14508 565 14509
spec 14481 546 14510
spec 14454 1 14511
mp 14421 14512 700
intro 1860
mp 14396 700 14514
mp 537 700 700
+ 14224 1
= 14517 1
spec 14399 1 700
+ 14228 1
= 14520 0
= 14520 2
refl 14517
law 14523
subst 14522 14224 1 14236 14524
subst 14521 999 1 1265 14525
mp 14518 14519 14526
intro 14527
mp 14401 14516 14528
intro 14529
intro 14530
mp 14405 14515 14531
intro 14532
mp 14408 14513 14533
intro 14534
mp 685 14395 14535
intro 14536
imp 14451 183
spec 531 565 700
spec 14538 546 14539
mp 14421 14540 700
mp 684 14537 14541
intro 14542
imp 622 95
imp 616 14544
imp 14545 95
imp 10325 610
+ 1946 0
= 14548 1942
imp 14549 95
all 14550
imp 14551 95
imp 14552 183
imp 14553 95
imp 14547 14554
imp 14555 95
= 11 1946
imp 14557 95
all 14558
imp 14559 95
imp 14556 14560
= 28 1961
imp 14562 95
all 14563
imp 14564 95
imp 14565 14557
+ 1961 0
= 14567 20
imp 14568 95
all 14569
imp 14570 95
imp 14571 183
imp 14572 95
imp 14566 14573
imp 14574 95
= 11 1961
imp 14576 95
all 14577
imp 14578 95
imp 14575 14579
all 14580
spec 517 614 700
spec 14581 565 14582
spec 14561 0 14583
mp 14546 14584 700
mp 683 14543 14585
intro 14586
imp 608 95
imp 607 14588
imp 14589 95
= 1945 57
imp 14591 95
all 14592
imp 14593 95
imp 14594 601
imp 11727 183
imp 14596 95
imp 14595 14597
imp 14598 95
= 11 57
imp 14600 95
all 14601
imp 14602 95
imp 14599 14603
imp 679 14600
imp 471 183
imp 14606 95
imp 14605 14607
imp 14608 95
imp 14609 14603
all 14610
spec 517 57 700
spec 14611 565 14612
spec 14604 8 14613
mp 14590 14614 700
mp 679 14587 14615
intro 14616
imp 600 95
imp 595 14618
imp 14619 95
= 1945 1
imp 14621 95
all 14622
imp 14623 95
imp 14624 589
imp 13595 183
imp 14626 95
imp 14625 14627
imp 14628 95
imp 14629 711
imp 1880 708
imp 13600 183
imp 14632 95
imp 14631 14633
imp 14634 95
imp 14635 711
all 14636
spec 517 1 700
spec 14637 565 14638
spec 14630 20 14639
mp 14620 14640 700
mp 675 14617 14641
intro 14642
imp 588 95
imp 581 14644
imp 14645 95
imp 537 575
imp 604 183
imp 14648 95
imp 14647 14649
imp 14650 95
= 11 533
imp 14652 95
all 14653
imp 14654 95
imp 14651 14655
= 28 1942
imp 14657 95
all 14658
imp 14659 95
imp 14660 14652
= 1945 20
imp 14662 95
all 14663
imp 14664 95
imp 14665 183
imp 14666 95
imp 14661 14667
imp 14668 95
imp 14669 8338
all 14670
spec 517 538 700
spec 14671 57 14672
spec 14656 113 14673
mp 14646 14674 700
mp 671 14643 14675
intro 14676
imp 14139 14560
imp 444 14162
= 372 1961
imp 14680 95
all 14681
imp 14682 95
imp 14683 95
imp 231 14684
imp 14685 95
imp 471 14686
imp 14687 95
imp 14679 14688
imp 14689 95
imp 14690 14579
all 14691
spec 513 614 700
spec 14692 565 14693
spec 14678 128 14694
mp 14103 14695 700
mp 667 14677 14696
intro 14697
imp 574 95
imp 567 14699
imp 14700 95
= 649 1942
imp 14702 95
all 14703
imp 14704 95
imp 14705 561
= 1945 538
imp 14707 95
all 14708
imp 14709 95
imp 14710 183
imp 14711 95
imp 14706 14712
imp 14713 95
imp 14714 8338
= 28 1957
imp 14716 95
all 14717
imp 14718 95
imp 14719 8335
= 1960 20
imp 14721 95
all 14722
imp 14723 95
imp 14724 183
imp 14725 95
imp 14720 14726
imp 14727 95
imp 14728 8356
all 14729
spec 517 565 700
spec 14730 362 14731
spec 14715 237 14732
mp 14701 14733 700
mp 662 14698 14734
intro 14735
imp 14307 14603
imp 444 14295
= 372 57
imp 14739 95
all 14740
imp 14741 95
imp 14742 95
imp 231 14743
imp 14744 95
imp 471 14745
imp 14746 95
imp 14738 14747
imp 14748 95
imp 14749 14603
all 14750
spec 513 57 700
spec 14751 565 14752
spec 14737 362 14753
mp 14277 14754 700
mp 657 14736 14755
intro 14756
imp 14451 711
imp 529 711
all 14759
spec 513 1 700
spec 14760 565 14761
spec 14758 546 14762
mp 14421 14763 700
mp 653 14757 14764
intro 14765
= 0 614
imp 14075 14767
= 10 533
imp 14769 95
all 14770
imp 14771 95
+ 14078 8
= 14773 609
imp 14774 95
all 14775
imp 14776 95
imp 14777 95
imp 14772 14778
imp 14779 95
imp 537 14780
imp 14781 95
imp 14768 14782
imp 14783 95
spec 14141 0 14216
mp 14103 14785 700
imp 610 14127
= 0 8339
imp 14142 14788
imp 10327 14789
all 14790
= 1957 1
= 0 8357
imp 14792 14793
imp 10335 14794
all 14795
all 14796
imp 587 14793
imp 10343 14798
all 14799
all 14800
all 14801
+ 8418 0
= 14803 8
imp 14804 95
all 14805
imp 14806 95
= 11 8418
imp 14808 95
all 14809
imp 14810 95
spec 206 0 700
spec 205 8357 14812
= 10353 8
imp 14814 95
all 14815
imp 14816 95
imp 14817 95
spec 10370 0 10371
+ 8418 8
s 14820
+ 14821 0
= 14822 14820
imp 14823 95
all 14824
imp 14825 95
+ 8357 0
spec 173 14827 700
= 10383 14820
imp 14829 95
all 14830
imp 14831 95
= 14822 10382
imp 14833 95
all 14834
imp 14835 95
+ 8440 20
s 14837
+ 14838 0
= 14839 10395
imp 14840 95
all 14841
imp 14842 95
= 14839 8
imp 14844 95
all 14845
imp 14846 95
imp 10404 14847
imp 14843 14848
+ 10411 113
s 14850
+ 14851 0
= 14852 20
imp 14853 95
all 14854
imp 14855 95
= 14852 8
imp 14857 95
all 14858
imp 14859 95
imp 109 14860
imp 14856 14861
all 14862
s 14827
spec 126 14864 700
spec 14863 10426 14865
spec 14849 14827 14866
+ 14864 113
= 14868 10426
spec 14834 113 700
+ 14821 128
= 14871 0
= 14864 12705
= 14821 12822
= 14871 12824
imp 646 14875
imp 14874 14876
= 14838 8
+ 14838 237
= 14879 11
imp 1934 14880
imp 14878 14881
all 14882
= 14851 8
+ 14851 20
= 14885 11
imp 281 14886
imp 14884 14887
all 14888
all 14889
spec 351 14864 700
spec 14890 113 14891
spec 14883 12705 14892
spec 14877 10605 14893
= 14821 0
+ 57 14827
+ 57 14820
= 14897 0
+ 61 10844
+ 10843 14899
+ 61 10850
+ 10853 14901
= 14902 12711
imp 10852 14903
imp 810 14904
+ 61 10860
+ 10863 14906
= 14907 833
imp 10862 14908
imp 810 14909
all 14910
+ 61 3199
+ 10872 14912
= 14913 372
imp 10871 14914
imp 838 14915
all 14916
all 14917
spec 12307 10844 12308
spec 14918 57 14919
spec 14911 8629 14920
spec 14905 0 14921
mp 810 14922 893
mp 10848 14923 10964
= 14827 14899
= 14820 0
= 14897 10970
imp 14926 14927
imp 10969 14928
= 14837 0
+ 57 14837
= 14931 11
imp 14930 14932
imp 1099 14933
all 14934
spec 1109 14827 1110
spec 14935 10843 14936
spec 14929 14899 14937
mp 10967 14938 10992
+ 10845 10607
+ 10844 10606
= 14941 10844
+ 10850 10611
= 14943 10850
+ 10854 10615
= 14945 14901
imp 14944 14946
imp 810 14947
+ 10860 10620
= 14949 8
+ 10864 10624
= 14951 833
imp 14950 14952
imp 810 14953
all 14954
+ 3199 2537
= 14956 8
+ 10873 10632
= 14958 372
imp 14957 14959
imp 838 14960
all 14961
all 14962
+ 11508 858
= 14964 372
imp 11507 14965
imp 838 14966
all 14967
all 14968
all 14969
spec 874 10844 887
spec 14970 10606 14971
spec 14963 57 14972
spec 14955 10844 14973
spec 14948 0 14974
mp 810 14975 893
+ 8753 8660
= 14977 8753
+ 8763 8669
= 14979 8763
+ 9386 9129
= 14981 9386
imp 14980 14982
imp 898 14983
+ 8774 8679
= 14985 8
+ 9394 9140
= 14987 833
imp 14986 14988
imp 898 14989
all 14990
+ 3198 2536
= 14992 8
+ 10907 10668
= 14994 372
imp 14993 14995
imp 911 14996
all 14997
all 14998
spec 11552 8660 11553
spec 14999 57 15000
spec 14991 8753 15001
spec 14984 8 15002
mp 898 15003 953
+ 1198 1781
= 15005 1198
imp 11075 15006
imp 898 15007
+ 1622 1788
= 15009 833
imp 9562 15010
imp 898 15011
all 15012
+ 10938 9571
= 15014 372
imp 11083 15015
imp 911 15016
all 15017
all 15018
spec 11587 1186 11588
spec 15019 57 15020
spec 15013 1186 15021
spec 15008 20 15022
mp 898 15023 953
mp 9553 15024 11107
mp 14978 15004 15025
mp 14942 14976 15026
= 14820 11602
imp 105 15028
imp 11601 15029
= 14837 11
imp 281 15031
imp 11606 15032
all 15033
spec 11617 0 11618
spec 15034 10845 15035
spec 15030 10607 15036
mp 10966 15037 11198
mp 10727 15038 10836
subst 14926 14940 14899 15027 15039
mp 14925 14939 15040
subst 14898 14900 12705 14924 15041
spec 353 14827 700
subst 14895 14896 12705 15042 15043
mp 14873 14894 15044
mp 10728 15045 10785
subst 14872 12706 10438 12820 15046
subst 14872 10438 10426 11207 15047
mp 14869 14870 15048
intro 15049
mp 14836 14867 15050
spec 11652 0 11685
mp 11640 15052 11694
mp 14817 15053 700
mp 14832 15051 15054
mp 14826 14828 15055
intro 15056
mp 14818 14819 15057
mp 14811 14813 15058
= 10 8418
imp 15060 95
all 15061
imp 15062 95
imp 15063 95
spec 342 8357 733
+ 9680 1
+ 15066 8418
s 15067
+ 15068 0
= 15069 15067
imp 15070 95
all 15071
imp 15072 95
+ 114 1
+ 15074 8357
spec 173 15075 700
+ 10373 9
+ 15077 0
= 15078 15067
imp 15079 95
all 15080
imp 15081 95
= 15069 15077
imp 15083 95
all 15084
imp 15085 95
+ 9060 1
+ 15087 8440
s 15088
+ 15089 0
+ 10392 160
= 15090 15091
imp 15092 95
all 15093
imp 15094 95
+ 15091 0
= 15096 8
imp 15097 95
all 15098
imp 15099 95
= 15090 8
imp 15101 95
all 15102
imp 15103 95
imp 15100 15104
imp 15095 15105
+ 10592 1
+ 15107 10411
s 15108
+ 15109 0
= 15110 20
imp 15111 95
all 15112
imp 15113 95
= 15110 8
imp 15115 95
all 15116
imp 15117 95
imp 109 15118
imp 15114 15119
all 15120
+ 10380 185
s 15075
spec 126 15123 700
spec 15121 15122 15124
spec 15106 15075 15125
+ 15123 1
= 15127 15122
spec 15084 1 700
+ 15068 1
= 15130 0
= 0 15077
= 15077 0
+ 61 8832
+ 11367 15134
+ 11366 8832
= 15136 10437
+ 11372 10849
= 15138 10450
+ 61 10849
+ 11375 15140
= 15141 10455
imp 15139 15142
imp 810 15143
+ 11381 10859
= 15145 8
+ 61 10859
+ 11384 15147
= 15148 833
imp 15146 15149
imp 810 15150
all 15151
= 3014 8
+ 61 2156
+ 11392 15154
= 15155 372
imp 15153 15156
imp 838 15157
all 15158
all 15159
+ 2859 113
= 15161 8
+ 54 2859
+ 15163 858
= 15164 372
imp 15162 15165
imp 838 15166
all 15167
all 15168
all 15169
spec 874 11366 887
spec 15170 8832 15171
spec 15160 57 15172
spec 15152 10437 15173
spec 15144 0 15174
mp 810 15175 893
+ 11365 8752
= 15177 10436
+ 11371 8762
= 15179 10449
+ 11408 8766
= 15181 10502
imp 15180 15182
imp 898 15183
+ 11380 8773
= 15185 8
+ 11415 8777
= 15187 833
imp 15186 15188
imp 898 15189
all 15190
= 3056 8
+ 11423 8787
= 15193 372
imp 15192 15194
imp 911 15195
all 15196
all 15197
+ 2858 113
= 15199 8
+ 3060 918
= 15201 372
imp 15200 15202
imp 911 15203
all 15204
all 15205
all 15206
spec 934 11365 947
spec 15207 8752 15208
spec 15198 57 15209
spec 15191 10436 15210
spec 15184 8 15211
mp 898 15212 953
= 10109 10059
imp 10537 15214
imp 898 15215
+ 10117 1037
= 15217 833
imp 10543 15218
imp 898 15219
all 15220
+ 11450 8814
= 15222 372
imp 10549 15223
imp 911 15224
all 15225
all 15226
+ 3102 918
= 15228 372
imp 10557 15229
imp 911 15230
all 15231
all 15232
all 15233
spec 934 1010 947
spec 15234 827 15235
spec 15227 57 15236
spec 15221 825 15237
spec 15216 20 15238
mp 898 15239 953
mp 10536 15240 10573
mp 15178 15213 15241
mp 15137 15176 15242
= 185 15134
+ 803 11372
= 10373 15245
+ 15245 0
= 15077 15247
imp 970 15248
imp 15246 15249
= 10392 8
= 15091 11
imp 976 15252
imp 15251 15253
all 15254
= 10412 8
+ 10412 20
= 15257 11
imp 281 15258
imp 15256 15259
all 15260
all 15261
spec 351 10380 700
spec 15262 185 15263
spec 15255 11367 15264
spec 15250 15134 15265
mp 11468 15266 11624
+ 10843 10607
+ 8832 10606
= 15269 8832
+ 10849 10611
= 15271 10849
+ 10853 10615
= 15273 15140
imp 15272 15274
imp 810 15275
+ 10859 10620
= 15277 8
+ 10863 10624
= 15279 833
imp 15278 15280
imp 810 15281
all 15282
= 5198 8
+ 10872 10632
= 15285 372
imp 15284 15286
imp 838 15287
all 15288
all 15289
spec 12307 10606 12308
spec 15290 57 15291
spec 15283 8832 15292
spec 15276 0 15293
mp 810 15294 893
+ 8766 9129
= 15296 8766
imp 12988 15297
imp 1000 15298
+ 8777 9140
= 15300 1016
imp 12994 15301
imp 1000 15302
all 15303
+ 8787 10668
= 15305 372
imp 13000 15306
imp 1021 15307
all 15308
all 15309
spec 12333 8660 12334
spec 15310 1 15311
spec 15304 8752 15312
spec 15299 8 15313
mp 1000 15314 1059
mp 12986 15315 13040
mp 15270 15295 15316
= 742 10970
imp 105 15318
imp 10969 15319
spec 1108 10843 1251
spec 15320 10607 15321
mp 10967 15322 10992
mp 10727 15323 10836
subst 1172 15268 15134 15317 15324
subst 970 221 15134 15325 1286
mp 15244 15267 15326
subst 15133 15135 10438 15243 15327
refl 15122
law 15329
subst 15132 15122 10438 15328 15330
+ 10438 12448
+ 10455 12454
= 15333 10455
imp 11213 15334
imp 898 15335
+ 12614 12464
= 15337 833
imp 11222 15338
imp 898 15339
all 15340
+ 12621 12472
= 15342 372
imp 11229 15343
imp 911 15344
all 15345
all 15346
+ 2359 918
= 15348 372
imp 11238 15349
imp 911 15350
all 15351
all 15352
all 15353
spec 934 10437 947
spec 15354 10606 15355
spec 15347 57 15356
spec 15341 10437 15357
spec 15336 0 15358
mp 898 15359 953
mp 11211 15360 11335
= 15123 10438
+ 796 10450
= 15068 15363
+ 15363 0
= 15130 15365
imp 1849 15366
imp 15364 15367
= 15089 8
+ 15089 1
= 15370 11
imp 1849 15371
imp 15369 15372
all 15373
= 15109 8
+ 15109 20
= 15376 11
imp 281 15377
imp 15375 15378
all 15379
all 15380
spec 351 15123 700
spec 15381 1 15382
spec 15374 10438 15383
spec 15368 12448 15384
= 15068 0
+ 57 15075
+ 57 15067
= 15388 0
+ 61 11366
+ 10843 15390
+ 61 11372
+ 10853 15392
= 15393 10455
imp 11374 15394
imp 810 15395
+ 61 11381
+ 10863 15397
= 15398 833
imp 11383 15399
imp 810 15400
all 15401
+ 61 2847
+ 10872 15403
= 15404 372
imp 11391 15405
imp 838 15406
all 15407
all 15408
spec 12307 11366 12308
spec 15409 57 15410
spec 15402 10437 15411
spec 15396 0 15412
mp 810 15413 893
mp 11370 15414 11466
= 15075 15390
= 15067 0
= 15388 10970
imp 15417 15418
imp 10969 15419
= 15088 0
+ 57 15088
= 15422 11
imp 15421 15423
imp 1099 15424
all 15425
spec 1109 15075 1110
spec 15426 10843 15427
spec 15420 15390 15428
mp 10967 15429 10992
+ 10441 10845
+ 9049 10844
= 15432 11366
+ 10446 10850
= 15434 11372
+ 10452 10854
= 15436 15392
imp 15435 15437
imp 898 15438
+ 10459 10860
= 15440 8
+ 10463 10864
= 15442 833
imp 15441 15443
imp 898 15444
all 15445
+ 3205 3199
= 15447 8
+ 10473 10873
= 15449 372
imp 15448 15450
imp 911 15451
all 15452
all 15453
spec 10490 10844 10491
spec 15454 57 15455
spec 15446 11366 15456
spec 15439 0 15457
mp 898 15458 953
+ 8925 8753
= 15460 11365
+ 8933 8763
= 15462 11371
+ 8936 9386
= 15464 11408
imp 15463 15465
imp 810 15466
+ 8943 8774
= 15468 8
+ 8946 9394
= 15470 833
imp 15469 15471
imp 810 15472
all 15473
+ 3204 3198
= 15475 8
+ 8955 10907
= 15477 372
imp 15476 15478
imp 838 15479
all 15480
all 15481
spec 10529 8753 10530
spec 15482 57 15483
spec 15474 11365 15484
spec 15467 8 15485
mp 810 15486 893
= 10176 10108
imp 10689 15488
imp 810 15489
+ 8986 1622
= 15491 833
imp 10695 15492
imp 810 15493
all 15494
+ 8995 10938
= 15496 372
imp 10701 15497
imp 838 15498
all 15499
all 15500
spec 10564 1186 10565
spec 15501 57 15502
spec 15495 1010 15503
spec 15490 20 15504
mp 810 15505 893
mp 10688 15506 10723
mp 15461 15487 15507
mp 15433 15459 15508
= 15074 10441
= 15066 10579
= 15067 10582
imp 9496 15512
imp 15511 15513
= 15087 8
= 15088 11
imp 10974 15516
imp 15515 15517
all 15518
= 15107 8
+ 15107 20
= 15521 11
imp 281 15522
imp 15520 15523
all 15524
all 15525
spec 351 15074 700
spec 15526 8357 15527
spec 15519 10441 15528
spec 15514 10845 15529
= 15066 0
+ 10441 12448
+ 10452 12454
= 15533 10452
imp 10613 15534
imp 898 15535
+ 10463 12464
= 15537 833
imp 10622 15538
imp 898 15539
all 15540
+ 10473 12472
= 15542 372
imp 10630 15543
imp 911 15544
all 15545
all 15546
spec 10490 10606 10491
spec 15547 57 15548
spec 15541 9049 15549
spec 15536 0 15550
mp 898 15551 953
mp 10610 15552 10725
= 15066 10582
imp 1849 15554
imp 10580 15555
= 15087 11
imp 1849 15557
imp 10586 15558
all 15559
spec 10599 1 10600
spec 15560 10441 15561
spec 15556 12448 15562
mp 10578 15563 10838
mp 12574 15564 13173
subst 15531 15532 10441 15553 15565
mp 15510 15530 15566
mp 10966 15567 11198
subst 15417 15431 15390 15509 15568
mp 15416 15430 15569
subst 15389 15391 10438 15415 15570
spec 353 15075 700
subst 15386 15387 10438 15571 15572
mp 15362 15385 15573
mp 12574 15574 13173
subst 15131 15332 10438 15361 15575
subst 15131 10438 15122 15331 15576
mp 15128 15129 15577
intro 15578
mp 15086 15126 15579
+ 10373 0
= 15581 15066
imp 15582 95
all 15583
imp 15584 95
+ 10392 0
= 15586 15087
imp 15587 95
all 15588
imp 15589 95
+ 15087 8
= 15096 15591
imp 15592 95
all 15593
imp 15594 95
imp 178 15595
imp 15590 15596
+ 10412 0
= 15598 15107
imp 15599 95
all 15600
imp 15601 95
+ 15257 0
+ 15107 8
= 15603 15604
imp 15605 95
all 15606
imp 15607 95
imp 109 15608
imp 15602 15609
all 15610
+ 237 362
+ 15612 546
+ 15613 0
= 15614 113
imp 15615 95
all 15616
imp 15617 95
+ 15613 20
+ 15619 0
= 15620 136
imp 15621 95
all 15622
imp 15623 95
imp 109 15624
imp 15618 15625
all 15626
all 15627
spec 145 10380 700
spec 15628 15074 15629
spec 15611 185 15630
spec 15597 8357 15631
= 129 1
imp 15633 95
all 15634
imp 15635 95
= 14803 9680
imp 15637 95
all 15638
imp 15639 95
+ 8440 0
= 15641 9060
imp 15642 95
all 15643
imp 15644 95
+ 9060 8
= 15586 15646
imp 15647 95
all 15648
imp 15649 95
imp 13290 15650
imp 15645 15651
+ 10411 0
= 15653 10592
imp 15654 95
all 15655
imp 15656 95
+ 11612 0
+ 10592 8
= 15658 15659
imp 15660 95
all 15661
imp 15662 95
imp 109 15663
imp 15657 15664
all 15665
+ 15612 0
= 15667 113
imp 15668 95
all 15669
imp 15670 95
+ 15612 20
+ 15672 0
= 15673 136
imp 15674 95
all 15675
imp 15676 95
imp 109 15677
imp 15671 15678
all 15679
all 15680
spec 145 8357 700
spec 15681 114 15682
spec 15666 113 15683
spec 15652 1 15684
= 8357 114
= 15641 8
imp 15687 95
all 15688
imp 15689 95
imp 9496 15690
spec 111 8357 700
spec 15691 114 15692
= 0 9680
refl 114
law 15695
subst 15694 114 8357 700 15696
mp 15686 15693 15697
mp 15640 15685 15698
spec 13326 1 13327
mp 587 15700 700
mp 15636 15699 15701
mp 15585 15632 15702
mp 15063 15703 700
mp 15082 15580 15704
mp 15073 15076 15705
intro 15706
mp 15064 15065 15707
mp 14807 15059 15708
intro 15709
intro 15710
gen 15711
gen 15712
gen 15713
gen 15714
spec 14802 565 15715
spec 14797 538 15716
spec 14791 237 15717
spec 14787 0 15718
mp 615 15719 700
mp 14075 15720 700
intro 15721
mp 14768 700 15722
s 1946
+ 15724 0
= 15725 8342
imp 15726 95
all 15727
imp 15728 95
imp 15729 9726
imp 610 15730
s 10328
+ 15732 0
= 15733 8360
imp 15734 95
all 15735
imp 15736 95
imp 15737 14167
imp 10327 15738
all 15739
+ 1972 1972
= 10353 15741
imp 15742 95
all 15743
imp 15744 95
= 10 1972
imp 15746 95
all 15747
imp 15748 95
imp 15745 15749
imp 10335 15750
all 15751
all 15752
= 10353 8383
imp 15754 95
all 15755
imp 15756 95
imp 15757 449
imp 10343 15758
all 15759
all 15760
all 15761
imp 2029 95
imp 13290 95
imp 15764 273
spec 233 113 700
spec 15765 0 15766
+ 8418 8383
+ 15768 8
s 15769
+ 15770 0
= 15771 15769
imp 15772 95
all 15773
imp 15774 95
+ 8357 8368
+ 15776 0
spec 173 15777 700
+ 10382 128
+ 15779 0
= 15780 15769
imp 15781 95
all 15782
imp 15783 95
= 15771 15779
imp 15785 95
all 15786
imp 15787 95
+ 8440 8439
+ 15789 20
s 15790
+ 15791 0
+ 10395 237
= 15792 15793
imp 15794 95
all 15795
imp 15796 95
+ 15793 0
= 15798 8
imp 15799 95
all 15800
imp 15801 95
= 15792 8
imp 15803 95
all 15804
imp 15805 95
imp 15802 15806
imp 15797 15807
+ 362 362
+ 10411 15809
+ 15810 113
s 15811
+ 15812 0
= 15813 20
imp 15814 95
all 15815
imp 15816 95
= 15813 8
imp 15818 95
all 15819
imp 15820 95
imp 109 15821
imp 15817 15822
all 15823
+ 10426 113
s 15777
spec 126 15826 700
spec 15824 15825 15827
spec 15808 15777 15828
+ 15826 1
= 15830 15825
spec 15786 1 700
+ 15770 1
= 15833 0
+ 61 9261
= 0 15779
= 15779 0
+ 10438 10605
+ 10437 9049
= 15839 9261
+ 10450 10446
+ 811 9125
= 15841 15842
+ 10455 10614
+ 61 15842
= 15844 15845
imp 15843 15846
imp 898 15847
+ 11220 10459
= 15849 8
+ 12614 10623
= 15851 833
imp 15850 15852
imp 898 15853
all 15854
+ 2148 3205
= 15856 8
+ 12621 10631
= 15858 372
imp 15857 15859
imp 911 15860
all 15861
all 15862
spec 15354 9049 15355
spec 15863 57 15864
spec 15855 9261 15865
spec 15848 0 15866
mp 898 15867 953
+ 10436 8925
= 15869 8484
+ 10449 8933
= 15871 9125
+ 10502 8936
= 15873 9128
imp 15872 15874
imp 898 15875
+ 11219 8943
= 15877 8
+ 11263 8946
= 15879 833
imp 15878 15880
imp 898 15881
all 15882
+ 2147 3204
= 15884 8
+ 11270 8955
= 15886 372
imp 15885 15887
imp 911 15888
all 15889
all 15890
spec 11285 8925 11286
spec 15891 57 15892
spec 15883 8484 15893
spec 15876 8 15894
mp 898 15895 953
+ 825 1010
= 15897 8483
+ 840 1022
= 15899 9124
+ 10059 1026
= 15901 9176
imp 15900 15902
imp 898 15903
+ 854 8942
= 15905 8
+ 11302 8986
= 15907 833
imp 15906 15908
imp 898 15909
all 15910
+ 2146 2845
= 15912 8
+ 11309 8995
= 15914 372
imp 15913 15915
imp 911 15916
all 15917
all 15918
spec 11324 1010 11325
spec 15919 57 15920
spec 15911 8483 15921
spec 15904 20 15922
mp 898 15923 953
+ 899 1061
= 15925 8585
imp 898 15926
imp 896 15927
= 15925 8589
imp 1066 15929
imp 896 15930
all 15931
= 15925 372
imp 1066 15933
imp 9017 15934
all 15935
all 15936
+ 899 858
= 15938 372
imp 917 15939
imp 9017 15940
all 15941
all 15942
all 15943
spec 9037 57 9038
spec 15944 1 15945
spec 15937 631 15946
spec 15932 57 15947
spec 15928 113 15948
mp 896 15949 963
mp 898 15950 953
mp 15898 15924 15951
mp 15870 15896 15952
mp 15840 15868 15953
= 10426 10438
= 10382 15363
= 15779 15365
imp 646 15957
imp 15956 15958
= 10395 8
= 15793 11
imp 1934 15961
imp 15960 15962
all 15963
s 10411
+ 10592 15965
= 15966 8
+ 15966 20
= 15968 11
imp 281 15969
imp 15967 15970
all 15971
all 15972
spec 351 10426 700
spec 15973 113 15974
spec 15964 10438 15975
spec 15959 10605 15976
mp 15955 15977 11204
mp 10728 15978 10785
subst 15837 15838 15835 15954 15979
refl 15825
law 15981
subst 15836 15825 15835 15980 15982
+ 15835 12448
+ 9261 10606
= 15985 9261
+ 15842 10611
= 15987 15842
+ 15845 12454
= 15989 15845
imp 15988 15990
imp 898 15991
+ 824 9136
+ 15993 10620
= 15994 8
+ 61 15993
+ 15996 12464
= 15997 833
imp 15995 15998
imp 898 15999
all 16000
+ 839 9149
+ 16002 2537
= 16003 8
+ 61 16002
+ 16005 12472
= 16006 372
imp 16004 16007
imp 911 16008
all 16009
all 16010
* 631 546
+ 16012 57
+ 2136 16013
+ 853 16014
+ 16015 113
= 16016 8
+ 61 16015
+ 16018 918
= 16019 372
imp 16017 16020
imp 911 16021
all 16022
all 16023
all 16024
spec 934 9261 947
spec 16025 10606 16026
spec 16011 57 16027
spec 16001 9261 16028
spec 15992 0 16029
mp 898 16030 953
= 9126 9125
= 9130 9128
imp 16032 16033
imp 898 16034
= 9141 833
imp 9138 16036
imp 898 16037
all 16038
+ 9149 2536
= 16040 8
+ 9152 10668
= 16042 372
imp 16041 16043
imp 911 16044
all 16045
all 16046
+ 16014 113
= 16048 8
+ 61 16014
+ 16050 918
= 16051 372
imp 16049 16052
imp 911 16053
all 16054
all 16055
all 16056
spec 934 8484 947
spec 16057 8660 16058
spec 16047 57 16059
spec 16039 8484 16060
spec 16035 8 16061
mp 898 16062 953
= 9174 9124
= 9177 9176
imp 16064 16065
imp 898 16066
= 9185 833
imp 9183 16068
imp 898 16069
all 16070
+ 9148 2535
= 16072 8
+ 9193 9571
= 16074 372
imp 16073 16075
imp 911 16076
all 16077
all 16078
+ 16013 113
= 16080 8
+ 61 16013
+ 16082 918
= 16083 372
imp 16081 16084
imp 911 16085
all 16086
all 16087
all 16088
spec 934 8483 947
spec 16089 1186 16090
spec 16079 57 16091
spec 16071 8483 16092
spec 16067 20 16093
mp 898 16094 953
spec 9210 113 9253
mp 1341 16096 1371
mp 898 16097 953
mp 9169 16095 16098
mp 9118 16063 16099
mp 15986 16031 16100
= 15826 15835
+ 796 15842
= 15770 16103
+ 16103 0
= 15833 16105
imp 1849 16106
imp 16104 16107
= 15791 8
+ 15791 1
= 16110 11
imp 1849 16111
imp 16109 16112
all 16113
= 15812 8
+ 15812 20
= 16116 11
imp 281 16117
imp 16115 16118
all 16119
all 16120
spec 351 15826 700
spec 16121 1 16122
spec 16114 15835 16123
spec 16108 12448 16124
= 15770 0
+ 57 15777
+ 57 15769
= 16128 0
+ 796 9293
+ 61 16130
+ 10843 16131
+ 8832 16130
= 16133 9261
+ 811 9301
+ 10849 16135
= 16136 15842
+ 61 16135
+ 10853 16138
= 16139 15845
imp 16137 16140
imp 810 16141
+ 824 9310
+ 10859 16143
= 16144 8
+ 61 16143
+ 10863 16146
= 16147 833
imp 16145 16148
imp 810 16149
all 16150
+ 853 9401
+ 839 16152
+ 2156 16153
= 16154 8
+ 61 16153
+ 10872 16156
= 16157 372
imp 16155 16158
imp 838 16159
all 16160
all 16161
spec 12307 16130 12308
spec 16162 57 16163
spec 16151 9261 16164
spec 16142 0 16165
mp 810 16166 893
= 9302 9125
= 9305 9128
imp 16168 16169
imp 810 16170
= 9314 833
imp 9312 16172
imp 810 16173
all 16174
+ 2155 16152
= 16176 8
+ 61 16152
+ 8787 16178
= 16179 372
imp 16177 16180
imp 838 16181
all 16182
all 16183
spec 10922 9293 10923
spec 16184 57 16185
spec 16175 8484 16186
spec 16171 8 16187
mp 810 16188 893
= 8547 9124
= 9339 9176
imp 16190 16191
imp 810 16192
= 9345 833
imp 8556 16194
imp 810 16195
all 16196
+ 2154 9401
= 16198 8
+ 61 9401
+ 8814 16200
= 16201 372
imp 16199 16202
imp 838 16203
all 16204
all 16205
spec 10953 8480 10954
spec 16206 57 16207
spec 16197 8483 16208
spec 16193 20 16209
mp 810 16210 893
spec 8588 113 8620
mp 8581 16212 8622
mp 898 16213 953
mp 8540 16211 16214
mp 9295 16189 16215
mp 16134 16167 16216
= 15777 16131
= 15769 0
= 16128 10970
imp 16219 16220
imp 10969 16221
= 15790 0
+ 57 15790
= 16224 11
imp 16223 16225
imp 1099 16226
all 16227
spec 1109 15777 1110
spec 16228 10843 16229
spec 16222 16131 16230
mp 10967 16231 10992
+ 54 16130
+ 16233 10607
+ 16130 10606
= 16235 16130
+ 16135 10611
= 16237 16135
+ 54 16135
+ 16239 10615
= 16240 16138
imp 16238 16241
imp 810 16242
+ 16143 10620
= 16244 8
+ 54 16143
+ 16246 10624
= 16247 833
imp 16245 16248
imp 810 16249
all 16250
+ 16153 2537
= 16252 8
+ 54 16153
+ 16254 10632
= 16255 372
imp 16253 16256
imp 838 16257
all 16258
all 16259
+ 16012 1
+ 2136 16261
+ 853 16262
+ 16263 113
= 16264 8
+ 54 16263
+ 16266 858
= 16267 372
imp 16265 16268
imp 838 16269
all 16270
all 16271
all 16272
spec 874 16130 887
spec 16273 10606 16274
spec 16260 57 16275
spec 16251 16130 16276
spec 16243 0 16277
mp 810 16278 893
+ 9293 8660
= 16280 9293
+ 9301 8669
= 16282 9301
+ 9304 9129
= 16284 9304
imp 16283 16285
imp 898 16286
+ 9310 8679
= 16288 8
+ 9313 9140
= 16290 833
imp 16289 16291
imp 898 16292
all 16293
+ 16152 2536
= 16295 8
+ 16178 10668
= 16297 372
imp 16296 16298
imp 911 16299
all 16300
all 16301
+ 16262 113
= 16303 8
+ 61 16262
+ 16305 918
= 16306 372
imp 16304 16307
imp 911 16308
all 16309
all 16310
all 16311
spec 934 9293 947
spec 16312 8660 16313
spec 16302 57 16314
spec 16294 9293 16315
spec 16287 8 16316
mp 898 16317 953
= 9427 8495
+ 9338 1781
= 16320 9338
imp 16319 16321
imp 898 16322
+ 9344 1788
= 16324 833
imp 9435 16325
imp 898 16326
all 16327
+ 9401 2535
= 16329 8
+ 16200 9571
= 16331 372
imp 16330 16332
imp 911 16333
all 16334
all 16335
+ 16261 113
= 16337 8
+ 61 16261
+ 16339 918
= 16340 372
imp 16338 16341
imp 911 16342
all 16343
all 16344
all 16345
spec 934 8480 947
spec 16346 1186 16347
spec 16336 57 16348
spec 16328 8480 16349
spec 16323 20 16350
mp 898 16351 953
spec 9461 113 9481
mp 1341 16353 1371
mp 1000 16354 1059
mp 9422 16352 16355
mp 16281 16318 16356
mp 16236 16279 16357
= 15776 16233
+ 803 16135
= 15768 16360
+ 16360 0
= 15769 16362
imp 105 16363
imp 16361 16364
= 15789 8
= 15790 11
imp 281 16367
imp 16366 16368
all 16369
= 15810 8
+ 15810 20
= 16372 11
imp 281 16373
imp 16371 16374
all 16375
all 16376
spec 351 15776 700
spec 16377 0 16378
spec 16370 16233 16379
spec 16365 10607 16380
= 15768 0
+ 54 9488
+ 10845 16383
+ 10844 9488
= 16385 16130
+ 355 8496
+ 10850 16387
= 16388 16135
+ 54 16387
+ 10854 16390
= 16391 16239
imp 16389 16392
imp 1000 16393
+ 826 8509
+ 10860 16395
= 16396 8
+ 54 16395
+ 10864 16398
= 16399 1016
imp 16397 16400
imp 1000 16401
all 16402
+ 841 9402
+ 3199 16404
= 16405 8
+ 54 16404
+ 10873 16407
= 16408 372
imp 16406 16409
imp 1021 16410
all 16411
all 16412
spec 11515 9488 11516
spec 16413 1 16414
spec 16403 16130 16415
spec 16394 0 16416
mp 1000 16417 1059
+ 8753 8481
= 16419 9293
+ 8763 8496
= 16421 9301
+ 9386 8500
= 16423 9304
imp 16422 16424
imp 898 16425
+ 8774 8509
= 16427 8
+ 9394 8513
= 16429 833
imp 16428 16430
imp 898 16431
all 16432
+ 3198 9402
= 16434 8
+ 10907 9405
= 16436 372
imp 16435 16437
imp 911 16438
all 16439
all 16440
spec 11552 8481 11553
spec 16441 57 16442
spec 16433 9293 16443
spec 16426 8 16444
mp 898 16445 953
+ 1186 8480
= 16447 8480
+ 1195 8495
= 16449 8495
+ 1198 8549
= 16451 9338
imp 16450 16452
imp 898 16453
+ 1619 8508
= 16455 8
+ 1622 8557
= 16457 833
imp 16456 16458
imp 898 16459
all 16460
+ 2535 9401
= 16462 8
+ 10938 9444
= 16464 372
imp 16463 16465
imp 911 16466
all 16467
all 16468
spec 11587 8480 11588
spec 16469 57 16470
spec 16461 8480 16471
spec 16454 20 16472
mp 898 16473 953
+ 1218 8583
= 16475 8583
imp 1000 16476
imp 8581 16477
= 16475 8589
imp 1806 16479
imp 8581 16480
all 16481
= 16475 372
imp 1806 16483
imp 8594 16484
all 16485
all 16486
+ 1218 8600
= 16488 372
imp 1650 16489
imp 8594 16490
all 16491
all 16492
all 16493
spec 8615 1 8616
spec 16494 1 16495
spec 16487 631 16496
spec 16482 1 16497
spec 16478 113 16498
mp 8581 16499 8622
mp 1000 16500 1059
mp 16448 16474 16501
mp 16420 16446 16502
mp 16386 16418 16503
= 8368 16383
= 15768 11602
imp 8637 16506
imp 11601 16507
= 8439 0
= 15789 11
imp 16509 16510
imp 11606 16511
all 16512
spec 11617 8368 11618
spec 16513 10845 16514
spec 16508 16383 16515
mp 10966 16516 11198
+ 10605 10605
+ 9049 9049
= 16519 9488
+ 10446 10446
= 16521 16387
+ 10614 10614
= 16523 16390
imp 16522 16524
imp 1000 16525
+ 10459 10459
= 16527 8
+ 10623 10623
= 16529 1016
imp 16528 16530
imp 1000 16531
all 16532
+ 3205 3205
= 16534 8
+ 10631 10631
= 16536 372
imp 16535 16537
imp 1021 16538
all 16539
all 16540
+ 3388 918
= 16542 372
imp 10482 16543
imp 1021 16544
all 16545
all 16546
all 16547
spec 1052 9049 1053
spec 16548 9049 16549
spec 16541 1 16550
spec 16533 9488 16551
spec 16526 0 16552
mp 1000 16553 1059
= 8934 8496
= 8937 8500
imp 16555 16556
imp 1000 16557
= 8947 1016
imp 8945 16559
imp 1000 16560
all 16561
+ 3204 3204
= 16563 8
+ 8955 8955
= 16565 372
imp 16564 16566
imp 1021 16567
all 16568
all 16569
spec 10681 8925 10682
spec 16570 1 16571
spec 16562 8481 16572
spec 16558 8 16573
mp 1000 16574 1059
= 8977 8495
= 8979 8549
imp 16576 16577
imp 1000 16578
= 8987 1016
imp 8985 16580
imp 1000 16581
all 16582
+ 2845 2845
= 16584 8
+ 8995 8995
= 16586 372
imp 16585 16587
imp 1021 16588
all 16589
all 16590
spec 10714 1010 10715
spec 16591 1 16592
spec 16583 8480 16593
spec 16579 20 16594
mp 1000 16595 1059
spec 9012 113 9042
mp 896 16597 963
mp 1000 16598 1059
mp 8972 16596 16599
mp 8927 16575 16600
mp 16520 16554 16601
= 8383 10731
imp 646 16603
imp 10730 16604
= 8439 11
imp 1934 16606
imp 7131 16607
all 16608
spec 7141 113 7142
spec 16609 10605 16610
spec 16605 10605 16611
mp 10728 16612 10785
mp 10728 16613 10785
subst 8637 16518 16383 16602 16614
mp 16505 16517 16615
subst 16382 16384 16233 16504 16616
mp 16359 16381 16617
mp 10727 16618 10836
subst 16219 16234 16131 16358 16619
mp 16218 16232 16620
subst 16129 16132 15835 16217 16621
spec 353 15777 700
subst 16126 16127 15835 16622 16623
mp 16102 16125 16624
mp 12574 16625 13173
subst 15834 15984 15835 16101 16626
subst 15834 15835 15825 15983 16627
mp 15831 15832 16628
intro 16629
mp 15788 15829 16630
= 10383 15768
imp 16632 95
all 16633
imp 16634 95
= 10400 15789
imp 16636 95
all 16637
imp 16638 95
+ 15789 8
= 15798 16640
imp 16641 95
all 16642
imp 16643 95
imp 13290 16644
imp 16639 16645
+ 15966 0
= 16647 15810
imp 16648 95
all 16649
imp 16650 95
+ 15968 0
+ 15810 8
= 16652 16653
imp 16654 95
all 16655
imp 16656 95
imp 109 16657
imp 16651 16658
all 16659
s 15612
+ 11667 16661
+ 16662 0
= 16663 113
imp 16664 95
all 16665
imp 16666 95
+ 16662 20
+ 16668 0
= 16669 136
imp 16670 95
all 16671
imp 16672 95
imp 109 16673
imp 16667 16674
all 16675
all 16676
spec 145 10426 700
spec 16677 15776 16678
spec 16660 113 16679
spec 16646 0 16680
spec 11652 8368 11685
mp 11640 16682 11694
mp 15757 16683 700
mp 16635 16681 16684
mp 2029 16685 700
mp 15784 16631 16686
mp 15775 15778 16687
intro 16688
mp 15763 15767 16689
intro 16690
intro 16691
gen 16692
gen 16693
gen 16694
gen 16695
spec 15762 565 16696
spec 15753 538 16697
spec 15740 237 16698
spec 15731 0 16699
mp 615 16700 700
mp 645 16701 700
mp 14772 700 16702
* 565 57
+ 16704 0
= 16705 614
spec 14775 57 700
* 533 57
+ 16708 0
= 16709 609
imp 610 16710
* 1942 57
+ 16712 0
= 16713 8339
imp 10327 16714
all 16715
* 1957 57
+ 16717 0
= 16718 8357
imp 10335 16719
all 16720
all 16721
* 113 57
+ 16723 0
= 16724 8357
imp 10343 16725
all 16726
all 16727
all 16728
* 128 57
+ 16730 8
= 14803 16731
imp 16732 95
all 16733
imp 16734 95
+ 16731 0
= 16736 8418
imp 16737 95
all 16738
imp 16739 95
* 237 57
+ 16741 20
+ 16742 0
= 16743 8
imp 16744 95
all 16745
imp 16746 95
= 11 16742
imp 16748 95
all 16749
imp 16750 95
= 16731 0
imp 16751 16752
imp 16747 16753
spec 206 16724 700
spec 16754 8357 16755
= 10353 16731
imp 16757 95
all 16758
imp 16759 95
imp 16760 95
spec 10370 16724 10371
+ 8418 16731
s 16763
+ 16764 0
= 16765 16763
imp 16766 95
all 16767
imp 16768 95
+ 8357 16724
spec 173 16770 700
= 10383 16763
imp 16772 95
all 16773
imp 16774 95
= 16765 10382
imp 16776 95
all 16777
imp 16778 95
+ 8440 16742
s 16780
+ 16781 0
= 16782 10395
imp 16783 95
all 16784
imp 16785 95
= 16782 8
imp 16787 95
all 16788
imp 16789 95
imp 10404 16790
imp 16786 16791
* 362 57
+ 16793 113
+ 10411 16794
s 16795
+ 16796 0
= 16797 20
imp 16798 95
all 16799
imp 16800 95
= 16797 8
imp 16802 95
all 16803
imp 16804 95
imp 109 16805
imp 16801 16806
all 16807
s 16770
spec 126 16809 700
spec 16808 10426 16810
spec 16792 16770 16811
+ 16809 1
= 16813 10426
spec 16777 1 700
+ 16764 1
= 16816 0
= 16809 10438
= 16764 15363
= 16816 15365
imp 1849 16820
imp 16819 16821
= 16781 8
+ 16781 1
= 16824 11
imp 1849 16825
imp 16823 16826
all 16827
= 16796 8
+ 16796 20
= 16830 11
imp 281 16831
imp 16829 16832
all 16833
all 16834
spec 351 16809 700
spec 16835 1 16836
spec 16828 10438 16837
spec 16822 12448 16838
= 16764 0
+ 57 16770
+ 57 16763
= 16842 0
= 16770 15390
= 16763 0
= 16842 10970
imp 16845 16846
imp 10969 16847
= 16780 0
+ 57 16780
= 16850 11
imp 16849 16851
imp 1099 16852
all 16853
spec 1109 16770 1110
spec 16854 10843 16855
spec 16848 15390 16856
mp 10967 16857 10992
+ 10845 10441
+ 10854 10452
= 16860 15392
imp 11487 16861
imp 810 16862
+ 10864 10463
= 16864 833
imp 11493 16865
imp 810 16866
all 16867
+ 10873 10473
= 16869 372
imp 11499 16870
imp 838 16871
all 16872
all 16873
spec 14970 9049 14971
spec 16874 57 16875
spec 16868 11366 16876
spec 16863 0 16877
mp 810 16878 893
mp 11485 16879 11598
= 16724 10441
= 16763 11602
imp 16752 16882
imp 11601 16883
= 16742 0
= 16780 11
imp 16885 16886
imp 11606 16887
all 16888
spec 11617 16724 11618
spec 16889 10845 16890
spec 16884 10441 16891
mp 10966 16892 11198
= 16723 10605
= 16730 10729
= 16731 10731
imp 105 16896
imp 16895 16897
= 16741 8
= 16742 11
imp 281 16900
imp 16899 16901
all 16902
= 16793 8
+ 16793 20
= 16905 11
imp 281 16906
imp 16904 16907
all 16908
all 16909
spec 351 16723 700
spec 16910 0 16911
spec 16903 10605 16912
spec 16898 10607 16913
= 16730 0
= 839 0
* 57 10605
* 57 9049
= 16918 9049
* 57 1
= 16920 1
* 57 10446
= 16922 10446
* 57 10614
= 16924 10614
imp 16923 16925
imp 16921 16926
* 57 10459
= 16928 8
* 57 10623
= 16930 1016
imp 16929 16931
imp 16921 16932
all 16933
= 16920 20
* 57 3205
= 16936 8
* 57 10631
= 16938 372
imp 16937 16939
imp 16935 16940
all 16941
all 16942
= 824 8
* 57 918
= 16945 372
imp 16944 16946
imp 16935 16947
all 16948
all 16949
all 16950
= 839 20
* 57 396
= 16953 372
imp 16944 16954
imp 16952 16955
all 16956
all 16957
all 16958
all 16959
spec 405 57 700
spec 16960 1 16961
spec 16951 9049 16962
spec 16943 1 16963
spec 16934 9049 16964
spec 16927 0 16965
spec 52 57 700
mp 16921 16966 16967
* 57 8925
= 16969 8925
* 57 8933
= 16971 8933
* 57 8936
= 16973 8936
imp 16972 16974
imp 16921 16975
* 57 8943
= 16977 8
* 57 8946
= 16979 1016
imp 16978 16980
imp 16921 16981
all 16982
* 57 3204
= 16984 8
* 57 8955
= 16986 372
imp 16985 16987
imp 16935 16988
all 16989
all 16990
spec 16951 8925 16962
spec 16991 1 16992
spec 16983 8925 16993
spec 16976 8 16994
mp 16921 16995 16967
* 57 1010
= 16997 1010
* 57 1022
= 16999 1022
* 57 1026
= 17001 1026
imp 17000 17002
imp 16921 17003
* 57 8942
= 17005 8
* 57 8986
= 17007 1016
imp 17006 17008
imp 16921 17009
all 17010
* 57 2845
= 17012 8
* 57 8995
= 17014 372
imp 17013 17015
imp 16935 17016
all 17017
all 17018
spec 16951 1010 16962
spec 17019 1 17020
spec 17011 1010 17021
spec 17004 20 17022
mp 16921 17023 16967
* 57 57
= 17025 57
* 57 1061
= 17027 1061
imp 16921 17028
imp 17026 17029
= 16920 8
= 17027 833
imp 17031 17032
imp 17026 17033
all 17034
= 17025 20
= 17027 372
imp 17031 17037
imp 17036 17038
all 17039
all 17040
* 57 858
= 17042 372
imp 16944 17043
imp 17036 17044
all 17045
all 17046
all 17047
spec 16960 57 16961
spec 17048 1 17049
spec 17041 57 17050
spec 17035 1 17051
spec 17030 113 17052
spec 59 57 700
mp 17026 17053 17054
mp 16921 17055 16967
mp 16998 17024 17056
mp 16970 16996 17057
mp 16919 16968 17058
= 839 61
imp 646 17060
imp 1122 17061
= 853 65
imp 1934 17063
imp 1099 17064
all 17065
= 811 65
imp 281 17067
imp 1099 17068
all 17069
all 17070
spec 389 57 700
spec 17071 113 17072
spec 17066 57 17073
spec 17062 10605 17074
mp 1122 17075 1133
mp 10728 17076 10785
subst 16916 16917 10605 17059 17077
* 0 128
= 395 17079
spec 72 113 700
spec 17080 57 17081
subst 16915 824 10605 17078 17082
mp 16894 16914 17083
mp 10727 17084 10836
subst 16752 10608 10441 10726 17085
mp 16881 16893 17086
subst 16845 16859 15390 16880 17087
mp 16844 16858 17088
subst 16843 15391 10438 15415 17089
spec 353 16770 700
subst 16840 16841 10438 17090 17091
mp 16818 16839 17092
mp 12574 17093 13173
subst 16817 15332 10438 15361 17094
subst 16817 10438 10426 11207 17095
mp 16814 16815 17096
intro 17097
mp 16779 16812 17098
spec 11652 16724 11685
mp 11640 17100 11694
mp 16760 17101 700
mp 16775 17099 17102
mp 16769 16771 17103
intro 17104
mp 16761 16762 17105
mp 16740 16756 17106
s 16731
+ 17108 0
= 17109 8418
imp 17110 95
all 17111
imp 17112 95
imp 17113 95
s 16742
+ 17115 0
= 17116 8
imp 17117 95
all 17118
imp 17119 95
imp 17120 95
imp 17121 16751
spec 343 16724 700
spec 17122 8357 17123
+ 9680 8418
s 17125
+ 17126 0
= 17127 17125
imp 17128 95
all 17129
imp 17130 95
+ 114 8357
spec 173 17132 700
+ 8418 17108
+ 17134 0
= 17135 17125
imp 17136 95
all 17137
imp 17138 95
= 17127 17134
imp 17140 95
all 17141
imp 17142 95
+ 9060 8440
s 17144
+ 17145 0
+ 8440 17115
= 17146 17147
imp 17148 95
all 17149
imp 17150 95
+ 17147 0
= 17152 8
imp 17153 95
all 17154
imp 17155 95
= 17146 8
imp 17157 95
all 17158
imp 17159 95
imp 17156 17160
imp 17151 17161
+ 10592 10411
s 17163
+ 17164 0
= 17165 20
imp 17166 95
all 17167
imp 17168 95
= 17165 8
imp 17170 95
all 17171
imp 17172 95
imp 109 17173
imp 17169 17174
all 17175
s 16724
+ 8357 17177
s 17132
spec 126 17179 700
spec 17176 17178 17180
spec 17162 17132 17181
+ 17179 1
= 17183 17178
spec 17141 1 700
+ 17126 1
= 17186 0
= 0 17134
= 17134 0
+ 803 11858
+ 61 17190
+ 10845 17191
+ 10844 17190
= 17193 10437
+ 355 11865
+ 10850 17195
= 17196 10450
+ 61 17195
+ 10854 17198
= 17199 10455
imp 17197 17200
imp 810 17201
+ 826 11879
+ 10860 17203
= 17204 8
+ 61 17203
+ 10864 17206
= 17207 833
imp 17205 17208
imp 810 17209
all 17210
+ 3199 6407
= 17212 8
+ 61 6407
+ 10873 17214
= 17215 372
imp 17213 17216
imp 838 17217
all 17218
all 17219
spec 14970 17190 14971
spec 17220 57 17221
spec 17211 10437 17222
spec 17202 0 17223
mp 810 17224 893
+ 8753 11858
= 17226 10436
+ 8763 11865
= 17228 10449
+ 54 11865
+ 9386 17230
= 17231 10502
imp 17229 17232
imp 898 17233
+ 8774 11879
= 17235 8
+ 54 11879
+ 9394 17237
= 17238 833
imp 17236 17239
imp 898 17240
all 17241
+ 3198 6406
= 17243 8
+ 54 6406
+ 10907 17245
= 17246 372
imp 17244 17247
imp 911 17248
all 17249
all 17250
spec 11552 11858 11553
spec 17251 57 17252
spec 17242 10436 17253
spec 17234 8 17254
mp 898 17255 953
= 1604 825
= 1611 840
= 1613 10059
imp 17258 17259
imp 898 17260
+ 1619 854
= 17262 8
+ 1622 857
= 17264 833
imp 17263 17265
imp 898 17266
all 17267
+ 2535 2146
= 17269 8
+ 10938 11976
= 17271 372
imp 17270 17272
imp 911 17273
all 17274
all 17275
spec 11587 825 11588
spec 17276 57 17277
spec 17268 825 17278
spec 17261 20 17279
mp 898 17280 953
spec 1639 113 1661
mp 810 17282 893
mp 810 17283 893
mp 17257 17281 17284
mp 17227 17256 17285
mp 17194 17225 17286
= 17177 17191
= 17108 0
= 17134 11602
imp 17289 17290
imp 11601 17291
= 17115 0
= 17147 11
imp 17293 17294
imp 11606 17295
all 17296
spec 11617 17177 11618
spec 17297 10845 17298
spec 17292 17191 17299
mp 10966 17300 11198
+ 57 16724
+ 57 16731
= 17303 0
+ 10843 10441
+ 8832 9049
= 17306 17190
+ 10849 10446
= 17308 17195
+ 10853 10452
= 17310 17198
imp 17309 17311
imp 810 17312
+ 10859 10459
= 17314 8
+ 10863 10463
= 17316 833
imp 17315 17317
imp 810 17318
all 17319
+ 2156 3205
= 17321 8
+ 10872 10473
= 17323 372
imp 17322 17324
imp 838 17325
all 17326
all 17327
spec 12307 9049 12308
spec 17328 57 17329
spec 17320 17190 17330
spec 17313 0 17331
mp 810 17332 893
+ 8752 8925
= 17334 11858
+ 8762 8933
= 17336 11865
+ 8766 8936
= 17338 17230
imp 17337 17339
imp 1000 17340
+ 8773 8943
= 17342 8
+ 8777 8946
= 17344 1016
imp 17343 17345
imp 1000 17346
all 17347
+ 2155 3204
= 17349 8
+ 8787 8955
= 17351 372
imp 17350 17352
imp 1021 17353
all 17354
all 17355
spec 12333 8925 12334
spec 17356 1 17357
spec 17348 11858 17358
spec 17341 8 17359
mp 1000 17360 1059
= 1027 845
imp 11436 17362
imp 1000 17363
+ 1037 8986
= 17365 1016
imp 11442 17366
imp 1000 17367
all 17368
+ 8814 8995
= 17370 372
imp 11449 17371
imp 1021 17372
all 17373
all 17374
spec 13033 1010 13034
spec 17375 1 17376
spec 17369 825 17377
spec 17364 20 17378
mp 1000 17379 1059
mp 11435 17380 11464
mp 17335 17361 17381
mp 17307 17333 17382
= 17303 10970
imp 16752 17384
imp 10969 17385
+ 57 16742
= 17387 11
imp 16885 17388
imp 1099 17389
all 17390
spec 1109 16724 1110
spec 17391 10843 17392
spec 17386 10441 17393
mp 10967 17394 10992
mp 16881 17395 17086
subst 17304 17305 17191 17383 17396
spec 353 16724 700
subst 17289 17302 17191 17397 17398
mp 17288 17301 17399
subst 17189 17192 10438 17287 17400
refl 17178
law 17402
subst 17188 17178 10438 17401 17403
= 17179 10438
= 17126 15363
= 17186 15365
imp 1849 17407
imp 17406 17408
= 17145 8
+ 17145 1
= 17411 11
imp 1849 17412
imp 17410 17413
all 17414
= 17164 8
+ 17164 20
= 17417 11
imp 281 17418
imp 17416 17419
all 17420
all 17421
spec 351 17179 700
spec 17422 1 17423
spec 17415 10438 17424
spec 17409 12448 17425
= 17126 0
+ 57 17132
+ 57 17125
= 17429 0
= 17132 15390
= 17125 0
= 17429 10970
imp 17432 17433
imp 10969 17434
= 17144 0
+ 57 17144
= 17437 11
imp 17436 17438
imp 1099 17439
all 17440
spec 1109 17132 1110
spec 17441 10843 17442
spec 17435 15390 17443
mp 10967 17444 10992
= 17125 10582
imp 9496 17446
imp 10580 17447
= 17144 11
imp 10974 17449
imp 10586 17450
all 17451
spec 10599 8357 10600
spec 17452 10441 17453
spec 17448 10845 17454
mp 10578 17455 10838
mp 10966 17456 11198
subst 17432 15431 15390 15509 17457
mp 17431 17445 17458
subst 17430 15391 10438 15415 17459
spec 353 17132 700
subst 17427 17428 10438 17460 17461
mp 17405 17426 17462
mp 12574 17463 13173
subst 17187 15332 10438 15361 17464
subst 17187 10438 17178 17404 17465
mp 17184 17185 17466
intro 17467
mp 17143 17182 17468
= 17152 15646
imp 17470 95
all 17471
imp 17472 95
imp 17120 17473
imp 15645 17474
spec 15666 17177 15683
spec 17475 8357 17476
mp 15640 17477 15698
mp 17113 17478 700
mp 17139 17469 17479
mp 17131 17133 17480
intro 17481
mp 17114 17124 17482
mp 16735 17107 17483
intro 17484
gen 17485
gen 17486
gen 17487
gen 17488
spec 16729 565 17489
spec 16722 538 17490
spec 16716 237 17491
spec 16711 0 17492
mp 615 17493 700
mp 16706 16707 17494
intro 17495
mp 14777 16703 17496
intro 17497
intro 17498
mp 14781 15723 17499
intro 17500
mp 14784 14786 17501
intro 17502
imp 14556 14547
imp 14575 14566
all 17505
spec 219 614 700
spec 17506 565 17507
spec 17504 0 17508
mp 14546 17509 700
mp 613 17510 700
mp 615 17503 17511
intro 17512
intro 17513
mp 648 14766 17514
intro 17515
imp 14075 14310
= 161 533
imp 17518 95
all 17519
imp 17520 95
+ 14078 20
= 17522 57
imp 17523 95
all 17524
imp 17525 95
imp 17526 95
imp 17521 17527
imp 17528 95
imp 537 17529
imp 17530 95
imp 17517 17531
imp 17532 95
spec 14309 8 14368
mp 14277 17534 700
imp 601 14296
imp 14600 14738
all 17537
spec 205 57 14812
= 632 8
imp 17540 95
all 17541
imp 17542 95
imp 17543 95
imp 17544 14603
spec 343 57 700
spec 17545 0 17546
= 791 742
imp 17548 95
all 17549
imp 17550 95
spec 173 221 700
+ 21 631
+ 17553 0
= 17554 742
imp 17555 95
all 17556
imp 17557 95
= 791 17553
imp 17559 95
all 17560
imp 17561 95
+ 345 631
= 737 17563
imp 17564 95
all 17565
imp 17566 95
+ 17563 0
= 17568 8
imp 17569 95
all 17570
imp 17571 95
= 737 8
imp 17573 95
all 17574
imp 17575 95
imp 17572 17576
imp 17567 17577
= 755 20
imp 17579 95
all 17580
imp 17581 95
imp 109 769
imp 17582 17583
all 17584
+ 11 631
s 221
spec 126 17587 700
spec 17585 17586 17588
spec 17578 221 17589
+ 17587 8
= 17591 17586
spec 17560 8 700
+ 787 20
= 17594 0
= 0 17553
= 17553 0
+ 54 9812
+ 10087 17598
+ 994 9812
= 17600 797
+ 1001 9817
= 17602 815
+ 54 9817
+ 10093 17604
= 17605 820
imp 17603 17606
imp 898 17607
+ 1010 9825
= 17609 8
+ 54 9825
+ 10100 17611
= 17612 833
imp 17610 17613
imp 898 17614
all 17615
+ 1022 9834
= 17617 8
+ 54 9834
+ 10108 17619
= 17620 372
imp 17618 17621
imp 911 17622
all 17623
all 17624
spec 10124 9812 10125
spec 17625 57 17626
spec 17616 797 17627
spec 17608 0 17628
mp 898 17629 953
+ 1061 9861
= 17631 902
imp 8581 17632
imp 898 17633
= 8580 8
= 17631 833
imp 17635 17636
imp 898 17637
all 17638
= 17631 372
imp 17635 17640
imp 911 17641
all 17642
all 17643
spec 3159 631 3160
spec 17644 57 17645
spec 17639 631 17646
spec 17634 8 17647
mp 898 17648 953
mp 8581 17649 8622
mp 17601 17630 17650
= 631 17598
= 631 0
= 17553 10138
imp 17653 17654
imp 10137 17655
= 17563 11
imp 17653 17657
imp 10142 17658
all 17659
spec 10152 631 10153
spec 17660 10087 17661
spec 17656 17598 17662
mp 10135 17663 10215
+ 993 993
+ 1004 1004
= 17666 17604
imp 9919 17667
imp 1000 17668
+ 1013 1013
= 17670 1016
imp 9925 17671
imp 1000 17672
all 17673
+ 1025 1025
= 17675 372
imp 9932 17676
imp 1021 17677
all 17678
all 17679
spec 1044 804 1054
spec 17680 1 17681
spec 17674 9812 17682
spec 17669 0 17683
mp 1000 17684 1059
mp 9917 17685 9962
= 895 1095
imp 1115 17687
imp 1094 17688
= 895 11
imp 1115 17690
imp 1099 17691
all 17692
spec 1109 57 1110
spec 17693 993 17694
spec 17689 993 17695
mp 1092 17696 1135
mp 1092 17697 1135
subst 955 17665 17598 17686 17698
spec 353 57 700
subst 17653 895 17598 17699 17700
mp 17652 17664 17701
subst 17597 17599 798 17651 17702
refl 17586
law 17704
subst 17596 17586 798 17703 17705
= 17587 9813
= 787 9891
= 17594 9893
imp 281 17709
imp 17708 17710
= 736 8
+ 736 113
= 17713 11
imp 1100 17714
imp 17712 17715
all 17716
all 1386
spec 351 17587 700
spec 17718 8 17719
spec 17717 9813 17720
spec 17711 995 17721
= 787 0
+ 57 221
= 1399 0
+ 993 805
+ 1004 818
= 17727 9820
imp 9919 17728
imp 810 17729
+ 1013 831
= 17731 833
imp 9925 17732
imp 810 17733
all 17734
+ 1025 846
= 17736 372
imp 9932 17737
imp 838 17738
all 17739
all 17740
spec 1211 804 1212
spec 17741 57 17742
spec 17735 9812 17743
spec 17730 0 17744
mp 810 17745 893
mp 9917 17746 9962
= 221 805
= 1399 1095
imp 1172 17749
imp 1094 17750
= 1400 11
imp 992 17752
imp 1099 17753
all 17754
spec 1109 221 1110
spec 17755 993 17756
spec 17751 805 17757
mp 1092 17758 1135
mp 17748 17759 1285
subst 17725 17726 9813 17747 17760
spec 353 221 700
subst 17723 17724 9813 17761 17762
mp 17707 17722 17763
mp 1091 17764 1166
subst 17595 9814 798 9889 17765
subst 17595 798 17586 17706 17766
mp 17592 17593 17767
intro 17768
mp 17562 17590 17769
= 22 57
imp 17771 95
all 17772
imp 17773 95
= 1887 57
imp 17775 95
all 17776
imp 17777 95
= 17568 742
imp 17779 95
all 17780
imp 17781 95
imp 17543 17782
imp 17778 17783
+ 365 0
= 17785 57
imp 17786 95
all 17787
imp 17788 95
+ 10147 0
= 17790 742
imp 17791 95
all 17792
imp 17793 95
imp 109 17794
imp 17789 17795
all 17796
= 7429 113
imp 17798 95
all 17799
imp 17800 95
+ 2058 20
+ 17802 0
= 17803 136
imp 17804 95
all 17805
imp 17806 95
imp 109 17807
imp 17801 17808
all 17809
all 17810
spec 145 11 700
spec 17811 57 17812
spec 17797 631 17813
spec 17784 0 17814
= 1887 8
imp 17816 95
all 17817
imp 17818 95
imp 10157 17819
spec 111 11 700
spec 17820 57 17821
mp 14600 17822 700
mp 17774 17815 17823
mp 17543 17824 700
mp 17558 17770 17825
mp 17551 17552 17826
intro 17827
mp 17544 17547 17828
mp 14603 17539 17829
imp 1922 95
spec 342 57 733
+ 21 1
+ 17833 57
s 17834
+ 17835 0
= 17836 17834
imp 17837 95
all 17838
imp 17839 95
+ 11 1
+ 17841 57
spec 173 17842 700
+ 735 9
+ 17844 0
= 17845 17834
imp 17846 95
all 17847
imp 17848 95
= 17836 17844
imp 17850 95
all 17851
imp 17852 95
+ 345 1
+ 17854 57
s 17855
+ 17856 0
+ 579 160
= 17857 17858
imp 17859 95
all 17860
imp 17861 95
+ 17858 0
= 17863 8
imp 17864 95
all 17865
imp 17866 95
= 17857 8
imp 17868 95
all 17869
imp 17870 95
imp 17867 17871
imp 17862 17872
+ 365 1
+ 17874 57
s 17875
+ 17876 0
= 17877 20
imp 17878 95
all 17879
imp 17880 95
= 17877 8
imp 17882 95
all 17883
imp 17884 95
imp 109 17885
imp 17881 17886
all 17887
+ 742 185
s 17842
spec 126 17890 700
spec 17888 17889 17891
spec 17873 17842 17892
+ 17890 1
= 17894 17889
spec 17851 1 700
+ 17835 1
= 17897 0
= 0 17844
= 17844 0
= 735 968
= 17844 971
imp 970 17902
imp 17901 17903
= 17858 11
imp 976 17905
imp 917 17906
all 17907
= 772 8
+ 772 20
= 17910 11
imp 281 17911
imp 17909 17912
all 17913
all 17914
spec 351 742 700
spec 17915 185 17916
spec 17908 802 17917
spec 17904 805 17918
mp 1451 17919 1168
mp 966 17920 1287
subst 17900 806 798 965 17921
refl 17889
law 17923
subst 17899 17889 798 17922 17924
= 17890 798
= 17835 10021
= 17897 10023
imp 1849 17928
imp 17927 17929
= 17856 8
+ 17856 1
= 17932 11
imp 1849 17933
imp 17931 17934
all 17935
= 17876 8
+ 17876 20
= 17938 11
imp 281 17939
imp 17937 17940
all 17941
all 17942
spec 351 17890 700
spec 17943 1 17944
spec 17936 798 17945
spec 17930 1760 17946
= 17835 0
+ 57 17842
+ 57 17834
= 17950 0
= 17842 1591
= 17834 0
= 17950 1095
imp 17953 17954
imp 1094 17955
= 17855 0
+ 57 17855
= 17958 11
imp 17957 17959
imp 1099 17960
all 17961
spec 1109 17842 1110
spec 17962 993 17963
spec 17956 1591 17964
mp 1092 17965 1135
= 17841 10087
= 17833 10136
= 17834 10138
imp 1115 17969
imp 17968 17970
= 17854 8
= 17855 11
imp 1115 17973
imp 17972 17974
all 17975
= 17874 8
+ 17874 20
= 17978 11
imp 281 17979
imp 17977 17980
all 17981
all 17982
spec 351 17841 700
spec 17983 57 17984
spec 17976 10087 17985
spec 17971 993 17986
= 17833 0
+ 10087 1760
+ 10093 1766
= 17990 10093
imp 10162 17991
imp 898 17992
+ 10100 1773
= 17994 833
imp 10168 17995
imp 898 17996
all 17997
+ 10108 1781
= 17999 372
imp 10175 18000
imp 911 18001
all 18002
all 18003
spec 10124 1173 10125
spec 18004 57 18005
spec 17998 994 18006
spec 17993 0 18007
mp 898 18008 953
mp 10160 18009 10197
= 17833 10138
imp 1849 18011
imp 10137 18012
= 17854 11
imp 1849 18014
imp 10142 18015
all 18016
spec 10152 1 10153
spec 18017 10087 18018
spec 18013 1760 18019
mp 10135 18020 10215
mp 1831 18021 1862
subst 17988 17989 10087 18010 18022
mp 17967 17987 18023
mp 1092 18024 1135
subst 17953 10088 1591 10134 18025
mp 17952 17966 18026
subst 17951 10048 798 10071 18027
spec 353 17842 700
subst 17948 17949 798 18028 18029
mp 17926 17947 18030
mp 1831 18031 1862
subst 17898 9987 798 10019 18032
subst 17898 798 17889 17925 18033
mp 17895 17896 18034
intro 18035
mp 17853 17893 18036
= 8195 17833
imp 18038 95
all 18039
imp 18040 95
= 8208 17854
imp 18042 95
all 18043
imp 18044 95
+ 17854 8
= 17863 18046
imp 18047 95
all 18048
imp 18049 95
imp 178 18050
imp 18045 18051
+ 772 0
= 18053 17874
imp 18054 95
all 18055
imp 18056 95
+ 17910 0
+ 17874 8
= 18058 18059
imp 18060 95
all 18061
imp 18062 95
imp 109 18063
imp 18057 18064
all 18065
+ 935 0
= 18067 113
imp 18068 95
all 18069
imp 18070 95
+ 935 20
+ 18072 0
= 18073 136
imp 18074 95
all 18075
imp 18076 95
imp 109 18077
imp 18071 18078
all 18079
all 18080
spec 145 742 700
spec 18081 17841 18082
spec 18066 185 18083
spec 18052 57 18084
= 221 21
imp 18086 95
all 18087
imp 18088 95
= 221 345
imp 18090 95
all 18091
imp 18092 95
= 8208 10240
imp 18094 95
all 18095
imp 18096 95
imp 122 18097
imp 18093 18098
= 221 365
imp 18100 95
all 18101
imp 18102 95
= 8195 10253
imp 18104 95
all 18105
imp 18106 95
imp 109 18107
imp 18103 18108
all 18109
= 8195 136
imp 18111 95
all 18112
imp 18113 95
imp 109 18114
imp 299 18115
all 18116
all 18117
spec 145 57 700
spec 18118 11 18119
spec 18110 8 18120
spec 18099 1 18121
= 57 11
spec 7509 11 7510
subst 13329 11 57 700 13331
mp 18123 18124 18125
mp 18089 18122 18126
imp 281 122
spec 111 8 700
spec 18128 1 18129
mp 444 18130 700
mp 1880 18127 18131
mp 18041 18085 18132
mp 1922 18133 700
mp 17849 18037 18134
mp 17840 17843 18135
intro 18136
mp 17831 17832 18137
mp 225 17830 18138
intro 18139
intro 18140
gen 18141
gen 18142
spec 17538 565 18143
spec 17536 8 18144
mp 606 18145 700
mp 14075 18146 700
intro 18147
mp 17517 700 18148
= 632 8342
imp 18150 95
all 18151
imp 18152 95
imp 18153 9726
imp 601 18154
= 632 8395
imp 18156 95
all 18157
imp 18158 95
imp 18159 231
imp 14600 18160
all 18161
spec 9742 0 9743
+ 57 8395
+ 18164 8
s 18165
+ 18166 0
= 18167 18165
imp 18168 95
all 18169
imp 18170 95
+ 8 8
+ 57 18172
+ 18173 0
spec 173 18174 700
+ 17553 20
+ 18176 0
= 18177 18165
imp 18178 95
all 18179
imp 18180 95
= 18167 18176
imp 18182 95
all 18183
imp 18184 95
+ 57 8368
+ 18186 20
s 18187
+ 18188 0
+ 17563 113
= 18189 18190
imp 18191 95
all 18192
imp 18193 95
+ 18190 0
= 18195 8
imp 18196 95
all 18197
imp 18198 95
= 18189 8
imp 18200 95
all 18201
imp 18202 95
imp 18199 18203
imp 18194 18204
+ 57 8383
+ 18206 113
s 18207
+ 18208 0
= 18209 20
imp 18210 95
all 18211
imp 18212 95
= 18209 8
imp 18214 95
all 18215
imp 18216 95
imp 109 18217
imp 18213 18218
all 18219
+ 17586 8
s 18174
spec 126 18222 700
spec 18220 18221 18223
spec 18205 18174 18224
+ 18222 1
= 18226 18221
spec 18183 1 700
+ 18166 1
= 18229 0
* 631 8
+ 18231 631
+ 61 18232
= 0 18176
= 18176 0
+ 798 995
+ 797 994
= 18237 18232
+ 815 1001
+ 8465 631
= 18239 18240
+ 820 1005
+ 61 18240
= 18242 18243
imp 18241 18244
imp 898 18245
+ 1304 1010
= 18247 8
+ 9992 1014
= 18249 833
imp 18248 18250
imp 898 18251
all 18252
+ 1313 1022
= 18254 8
+ 9998 1026
= 18256 372
imp 18255 18257
imp 911 18258
all 18259
all 18260
spec 10012 994 10013
spec 18261 57 18262
spec 18253 18232 18263
spec 18246 0 18264
mp 898 18265 953
+ 902 1061
+ 8582 631
= 18267 18268
imp 1341 18269
imp 896 18270
= 18267 8589
imp 1346 18272
imp 896 18273
all 18274
= 18267 372
imp 1346 18276
imp 9017 18277
all 18278
all 18279
+ 902 858
= 18281 372
imp 1357 18282
imp 9017 18283
all 18284
all 18285
all 18286
spec 9037 631 9038
spec 18287 1 18288
spec 18280 631 18289
spec 18275 631 18290
spec 18271 8 18291
mp 896 18292 963
mp 1341 18293 1371
mp 18238 18266 18294
= 17586 798
= 17553 10021
= 18176 10023
imp 281 18298
imp 18297 18299
= 17563 8
= 18190 11
imp 1100 18302
imp 18301 18303
all 18304
+ 365 631
= 18306 8
+ 18306 20
= 18308 11
imp 281 18309
imp 18307 18310
all 18311
all 18312
spec 351 17586 700
spec 18313 8 18314
spec 18305 798 18315
spec 18300 995 18316
mp 18296 18317 17703
mp 1091 18318 1166
subst 18235 18236 18233 18295 18319
refl 18221
law 18321
subst 18234 18221 18233 18320 18322
+ 18233 1760
+ 18232 1173
= 18325 18232
+ 18240 1178
= 18327 18240
+ 18243 1766
= 18329 18243
imp 18328 18330
imp 898 18331
+ 8479 631
+ 18333 1186
= 18334 8
+ 61 18333
+ 18336 1773
= 18337 833
imp 18335 18338
imp 898 18339
all 18340
+ 8494 631
+ 18342 1195
= 18343 8
+ 61 18342
+ 18345 1781
= 18346 372
imp 18344 18347
imp 911 18348
all 18349
all 18350
+ 8507 631
+ 18352 113
= 18353 8
+ 61 18352
+ 18355 918
= 18356 372
imp 18354 18357
imp 911 18358
all 18359
all 18360
all 18361
spec 934 18232 947
spec 18362 1173 18363
spec 18351 57 18364
spec 18341 18232 18365
spec 18332 0 18366
mp 898 18367 953
+ 18268 1218
= 18369 18268
imp 1341 18370
imp 1341 18371
= 18369 8589
imp 1346 18373
imp 1341 18374
all 18375
= 18369 372
imp 1346 18377
imp 9215 18378
all 18379
all 18380
+ 18268 918
= 18382 372
imp 1357 18383
imp 9215 18384
all 18385
all 18386
all 18387
spec 9236 631 9249
spec 18388 1 18389
spec 18381 631 18390
spec 18376 631 18391
spec 18372 8 18392
mp 1341 18393 1371
mp 1341 18394 1371
mp 18326 18368 18395
= 18222 18233
+ 796 18240
= 18166 18398
+ 18398 0
= 18229 18400
imp 1849 18401
imp 18399 18402
= 18188 8
+ 18188 1
= 18405 11
imp 1849 18406
imp 18404 18407
all 18408
= 18208 8
+ 18208 20
= 18411 11
imp 281 18412
imp 18410 18413
all 18414
all 18415
spec 351 18222 700
spec 18416 1 18417
spec 18409 18233 18418
spec 18403 1760 18419
= 18166 0
+ 57 18174
+ 57 18165
= 18423 0
+ 18231 57
+ 61 18425
+ 993 18426
+ 804 18425
= 18428 18232
+ 813 8466
= 18430 18240
+ 61 8466
+ 1004 18432
= 18433 18243
imp 18431 18434
imp 810 18435
+ 827 8483
= 18437 8
+ 1013 8543
= 18439 833
imp 18438 18440
imp 810 18441
all 18442
+ 842 9124
= 18444 8
+ 1025 9176
= 18446 372
imp 18445 18447
imp 838 18448
all 18449
all 18450
spec 1211 18425 1212
spec 18451 57 18452
spec 18443 18232 18453
spec 18436 0 18454
mp 810 18455 893
+ 900 8585
= 18457 18268
imp 896 18458
imp 8581 18459
= 18457 8589
imp 906 18461
imp 8581 18462
all 18463
= 18457 372
imp 906 18465
imp 8594 18466
all 18467
all 18468
spec 8607 57 8617
spec 18469 631 18470
spec 18464 631 18471
spec 18460 8 18472
mp 8581 18473 8622
mp 896 18474 963
mp 18429 18456 18475
= 18174 18426
= 18165 0
= 18423 1095
imp 18478 18479
imp 1094 18480
= 18187 0
+ 57 18187
= 18483 11
imp 18482 18484
imp 1099 18485
all 18486
spec 1109 18174 1110
spec 18487 993 18488
spec 18481 18426 18489
mp 1092 18490 1135
+ 54 18425
+ 18492 1174
+ 18425 1173
= 18494 18425
+ 54 8466
+ 18496 1181
= 18497 18432
imp 9167 18498
imp 810 18499
= 9168 8
+ 54 8483
+ 18502 1189
= 18503 833
imp 18501 18504
imp 810 18505
all 18506
+ 54 9124
+ 18508 1198
= 18509 372
imp 9175 18510
imp 838 18511
all 18512
all 18513
+ 9135 113
= 18515 8
+ 54 9135
+ 18517 858
= 18518 372
imp 18516 18519
imp 838 18520
all 18521
all 18522
all 18523
spec 874 18425 887
spec 18524 1173 18525
spec 18514 57 18526
spec 18507 18425 18527
spec 18500 0 18528
mp 810 18529 893
spec 9210 8 9253
mp 1341 18531 1371
mp 898 18532 953
mp 18495 18530 18533
= 18173 18492
+ 803 8466
= 18164 18536
+ 18536 0
= 18165 18538
imp 105 18539
imp 18537 18540
= 18186 8
= 18187 11
imp 281 18543
imp 18542 18544
all 18545
= 18206 8
+ 18206 20
= 18548 11
imp 281 18549
imp 18547 18550
all 18551
all 18552
spec 351 18173 700
spec 18553 0 18554
spec 18546 18492 18555
spec 18541 1174 18556
= 18164 0
+ 18231 1
+ 54 18559
+ 993 18560
+ 804 18559
= 18562 18425
+ 54 8472
+ 1004 18564
= 18565 18496
imp 8538 18566
imp 1000 18567
= 8539 8
+ 1013 8541
= 18570 1016
imp 18569 18571
imp 1000 18572
all 18573
+ 1025 8549
= 18575 372
imp 8548 18576
imp 1021 18577
all 18578
all 18579
spec 1044 18559 1054
spec 18580 1 18581
spec 18574 18425 18582
spec 18568 0 18583
mp 1000 18584 1059
spec 8588 8 8620
mp 8581 18586 8622
mp 898 18587 953
mp 18563 18585 18588
= 18172 18560
= 8395 0
= 18164 1095
imp 18591 18592
imp 1094 18593
= 18186 11
imp 8631 18595
imp 1099 18596
all 18597
spec 1109 18172 1110
spec 18598 993 18599
spec 18594 18560 18600
mp 1092 18601 1135
+ 995 995
+ 994 994
= 18604 18559
+ 1005 1005
= 18606 18564
imp 8970 18607
imp 1000 18608
= 8971 8
= 8973 1016
imp 18610 18611
imp 1000 18612
all 18613
= 8979 372
imp 8978 18615
imp 1021 18616
all 18617
all 18618
spec 13537 994 13538
spec 18619 1 18620
spec 18614 18559 18621
spec 18609 0 18622
mp 1000 18623 1059
spec 9012 8 9042
mp 896 18625 963
mp 1000 18626 1059
mp 18605 18624 18627
= 8395 10200
imp 281 18629
imp 10199 18630
= 8368 11
imp 1100 18632
imp 280 18633
all 18634
spec 10208 8 10209
spec 18635 995 18636
spec 18631 995 18637
mp 1091 18638 1166
mp 1091 18639 1166
subst 18591 18603 18560 18628 18640
mp 18590 18602 18641
subst 18558 18561 18492 18589 18642
mp 18535 18557 18643
mp 1247 18644 1283
subst 18478 18493 18426 18534 18645
mp 18477 18491 18646
subst 18424 18427 18233 18476 18647
spec 353 18174 700
subst 18421 18422 18233 18648 18649
mp 18397 18420 18650
mp 1831 18651 1862
subst 18230 18324 18233 18396 18652
subst 18230 18233 18221 18323 18653
mp 18227 18228 18654
intro 18655
mp 18185 18225 18656
= 17554 18164
imp 18658 95
all 18659
imp 18660 95
= 17568 18186
imp 18662 95
all 18663
imp 18664 95
+ 18186 8
= 18195 18666
imp 18667 95
all 18668
imp 18669 95
imp 122 18670
imp 18665 18671
+ 18306 0
= 18673 18206
imp 18674 95
all 18675
imp 18676 95
+ 18308 0
+ 18206 8
= 18678 18679
imp 18680 95
all 18681
imp 18682 95
imp 109 18683
imp 18677 18684
all 18685
+ 2058 631
+ 18687 0
= 18688 113
imp 18689 95
all 18690
imp 18691 95
+ 18687 20
+ 18693 0
= 18694 136
imp 18695 95
all 18696
imp 18697 95
imp 109 18698
imp 18692 18699
all 18700
all 18701
spec 145 17586 700
spec 18702 18173 18703
spec 18686 8 18704
spec 18672 0 18705
spec 17784 18172 17814
mp 17774 18707 17823
mp 18159 18708 700
mp 18661 18706 18709
mp 109 18710 700
mp 18181 18657 18711
mp 18171 18175 18712
intro 18713
mp 192 18163 18714
intro 18715
intro 18716
gen 18717
gen 18718
spec 18162 565 18719
spec 18155 8 18720
mp 606 18721 700
mp 636 18722 700
mp 17521 700 18723
+ 16704 8
= 18725 57
spec 17524 57 700
= 16709 57
imp 601 18728
* 8 57
+ 18730 0
= 18731 57
imp 14600 18732
all 18733
* 20 57
+ 18735 8
= 221 18736
imp 18737 95
all 18738
imp 18739 95
+ 18736 0
= 18741 57
imp 18742 95
all 18743
imp 18744 95
+ 16723 20
+ 18746 0
= 18747 8
imp 18748 95
all 18749
imp 18750 95
= 11 18746
imp 18752 95
all 18753
imp 18754 95
= 18736 0
imp 18755 18756
imp 18751 18757
spec 206 18731 700
spec 18758 57 18759
= 632 18736
imp 18761 95
all 18762
imp 18763 95
imp 18764 95
spec 17545 18731 17546
+ 57 18736
s 18767
+ 18768 0
= 18769 18767
imp 18770 95
all 18771
imp 18772 95
+ 57 18731
spec 173 18774 700
= 17554 18767
imp 18776 95
all 18777
imp 18778 95
= 18769 17553
imp 18780 95
all 18781
imp 18782 95
+ 57 18746
s 18784
+ 18785 0
= 18786 17563
imp 18787 95
all 18788
imp 18789 95
= 18786 8
imp 18791 95
all 18792
imp 18793 95
imp 17572 18794
imp 18790 18795
+ 16730 113
+ 57 18797
s 18798
+ 18799 0
= 18800 20
imp 18801 95
all 18802
imp 18803 95
= 18800 8
imp 18805 95
all 18806
imp 18807 95
imp 109 18808
imp 18804 18809
all 18810
s 18774
spec 126 18812 700
spec 18811 17586 18813
spec 18796 18774 18814
+ 18812 1
= 18816 17586
spec 18781 1 700
+ 18768 1
= 18819 0
= 18812 798
= 18768 10021
= 18819 10023
imp 1849 18823
imp 18822 18824
= 18785 8
+ 18785 1
= 18827 11
imp 1849 18828
imp 18826 18829
all 18830
= 18799 8
+ 18799 20
= 18833 11
imp 281 18834
imp 18832 18835
all 18836
all 18837
spec 351 18812 700
spec 18838 1 18839
spec 18831 798 18840
spec 18825 1760 18841
= 18768 0
+ 57 18774
+ 57 18767
= 18845 0
= 18774 1591
= 18767 0
= 18845 1095
imp 18848 18849
imp 1094 18850
= 18784 0
+ 57 18784
= 18853 11
imp 18852 18854
imp 1099 18855
all 18856
spec 1109 18774 1110
spec 18857 993 18858
spec 18851 1591 18859
mp 1092 18860 1135
= 18731 10087
= 18767 1095
imp 18756 18863
imp 1094 18864
= 18746 0
= 18784 11
imp 18866 18867
imp 1099 18868
all 18869
spec 1109 18731 1110
spec 18870 993 18871
spec 18865 10087 18872
mp 1092 18873 1135
= 18730 995
= 18735 1137
= 18736 10200
imp 105 18877
imp 18876 18878
= 16723 8
= 18746 11
imp 281 18881
imp 18880 18882
all 18883
= 16730 8
+ 16730 20
= 18886 11
imp 281 18887
imp 18885 18888
all 18889
all 18890
spec 351 18730 700
spec 18891 0 18892
spec 18884 995 18893
spec 18879 1174 18894
= 18735 0
= 811 0
* 57 995
* 57 994
= 18899 994
* 57 1001
= 18901 1001
* 57 1005
= 18903 1005
imp 18902 18904
imp 16921 18905
= 16997 8
* 57 1014
= 18908 1016
imp 18907 18909
imp 16921 18910
all 18911
= 16999 8
= 17001 372
imp 18913 18914
imp 16935 18915
all 18916
all 18917
spec 16951 994 16962
spec 18918 1 18919
spec 18912 994 18920
spec 18906 0 18921
mp 16921 18922 16967
spec 17030 8 17052
mp 17026 18924 17054
mp 16921 18925 16967
mp 18900 18923 18926
= 811 61
imp 281 18928
imp 1122 18929
= 824 65
imp 1100 18931
imp 1099 18932
all 18933
spec 17071 8 17072
spec 18934 57 18935
spec 18930 995 18936
mp 1122 18937 1133
mp 1091 18938 1166
subst 18897 18898 995 18927 18939
* 0 20
= 76 18941
spec 72 8 700
spec 18942 57 18943
subst 18896 796 995 18940 18944
mp 18875 18895 18945
mp 1247 18946 1283
subst 18756 10158 10087 10198 18947
mp 18862 18874 18948
subst 18848 13799 1591 13819 18949
mp 18847 18861 18950
subst 18846 10048 798 10071 18951
spec 353 18774 700
subst 18843 18844 798 18952 18953
mp 18821 18842 18954
mp 1831 18955 1862
subst 18820 9987 798 10019 18956
subst 18820 798 17586 17706 18957
mp 18817 18818 18958
intro 18959
mp 18783 18815 18960
spec 17784 18731 17814
mp 17774 18962 17823
mp 18764 18963 700
mp 18779 18961 18964
mp 18773 18775 18965
intro 18966
mp 18765 18766 18967
mp 18745 18760 18968
s 18736
+ 18970 0
= 18971 57
imp 18972 95
all 18973
imp 18974 95
imp 18975 95
s 18746
+ 18977 0
= 18978 8
imp 18979 95
all 18980
imp 18981 95
imp 18982 95
imp 18983 18755
spec 343 18731 700
spec 18984 57 18985
+ 57 18970
+ 18987 0
= 18988 9745
imp 18989 95
all 18990
imp 18991 95
= 9747 18987
imp 18993 95
all 18994
imp 18995 95
+ 57 18977
= 9767 18997
imp 18998 95
all 18999
imp 19000 95
+ 18997 0
= 19002 8
imp 19003 95
all 19004
imp 19005 95
imp 19006 9782
imp 19001 19007
s 18731
+ 57 19009
spec 9798 19010 9802
spec 19008 9752 19011
= 9805 19010
spec 18994 1 700
= 0 18987
= 18987 0
= 19009 1591
= 18970 0
= 18987 1095
imp 19018 19019
imp 1094 19020
= 18977 0
= 18997 11
imp 19022 19023
imp 1099 19024
all 19025
spec 1109 19009 1110
spec 19026 993 19027
spec 19021 1591 19028
mp 1092 19029 1135
spec 353 18731 700
subst 19018 18774 1591 18950 19031
mp 19017 19030 19032
subst 19016 10048 798 10071 19033
refl 19010
law 19035
subst 19015 19010 798 19034 19036
subst 9809 798 19010 19037 10225
mp 19013 19014 19038
intro 19039
mp 18996 19012 19040
= 19002 10240
imp 19042 95
all 19043
imp 19044 95
imp 18982 19045
imp 18093 19046
spec 18110 19009 18120
spec 19047 57 19048
mp 18089 19049 18126
mp 18975 19050 700
mp 18992 19041 19051
mp 9751 9753 19052
intro 19053
mp 18976 18986 19054
mp 18740 18969 19055
intro 19056
gen 19057
gen 19058
spec 18734 565 19059
spec 18729 8 19060
mp 606 19061 700
mp 18726 18727 19062
intro 19063
mp 17526 18724 19064
intro 19065
intro 19066
mp 17530 18149 19067
intro 19068
mp 17533 17535 19069
intro 19070
imp 14599 14595
imp 14609 14605
all 19073
spec 219 57 700
spec 19074 565 19075
spec 19072 8 19076
mp 14590 19077 700
mp 604 19078 700
mp 606 19071 19079
intro 19080
intro 19081
mp 639 17516 19082
intro 19083
imp 14075 293
= 259 533
imp 19086 95
all 19087
imp 19088 95
+ 14078 113
= 19090 1
imp 19091 95
all 19092
imp 19093 95
imp 19094 95
imp 19089 19095
imp 19096 95
imp 537 19097
imp 19098 95
imp 19085 19099
imp 19100 95
spec 14454 20 14511
mp 14421 19102 700
imp 589 183
imp 708 183
all 19105
spec 205 1 14812
imp 1918 711
spec 343 1 700
spec 19108 0 19109
+ 9745 0
= 19111 1140
imp 19112 95
all 19113
imp 19114 95
= 1532 9745
imp 19116 95
all 19117
imp 19118 95
= 1550 9765
imp 19120 95
all 19121
imp 19122 95
+ 9765 0
= 19124 8
imp 19125 95
all 19126
imp 19127 95
imp 19128 1564
imp 19123 19129
spec 1580 9752 1583
spec 19130 5 19131
= 1586 9752
spec 19117 8 700
= 0 9745
mp 1092 10216 13672
subst 10073 10088 1591 10134 19136
refl 9752
law 19138
subst 19135 9752 1591 19137 19139
subst 1590 1591 9752 19140 1872
mp 19133 19134 19141
intro 19142
mp 19119 19132 19143
= 22 1
imp 19145 95
all 19146
imp 19147 95
= 1887 1
imp 19149 95
all 19150
imp 19151 95
= 19124 1140
imp 19153 95
all 19154
imp 19155 95
imp 225 19156
imp 19152 19157
= 17785 1
imp 19159 95
all 19160
imp 19161 95
= 17790 1140
imp 19163 95
all 19164
imp 19165 95
imp 109 19166
imp 19162 19167
all 19168
spec 17811 1 17812
spec 19169 57 19170
spec 19158 0 19171
spec 17820 1 17821
mp 708 19173 700
mp 19148 19172 19174
mp 225 19175 700
mp 19115 19144 19176
mp 1536 1537 19177
intro 19178
mp 1918 19110 19179
mp 711 19107 19180
= 10 1
imp 19182 95
all 19183
imp 19184 95
imp 19185 95
spec 342 1 733
imp 178 225
imp 13617 19188
spec 13626 185 13627
spec 19189 1 19190
= 221 185
spec 408 0 700
= 0 9
refl 185
law 19195
subst 19194 185 805 1287 19196
mp 1092 1253 13672
mp 1247 19198 1283
subst 1172 1175 805 1246 19199
subst 1172 805 185 19197 19200
mp 19192 19193 19201
intro 19202
mp 410 19191 19203
mp 19185 19204 700
mp 13612 13613 19205
intro 19206
mp 19186 19187 19207
mp 103 19181 19208
intro 19209
gen 19210
gen 19211
spec 19106 565 19212
spec 19104 20 19213
mp 594 19214 700
intro 19215
mp 19085 700 19216
= 221 8342
imp 19218 95
all 19219
imp 19220 95
imp 19221 9726
imp 589 19222
= 221 8395
imp 19224 95
all 19225
imp 19226 95
imp 19227 231
imp 708 19228
all 19229
* 1 631
+ 19231 8395
s 19232
+ 19233 0
= 19234 19232
imp 19235 95
all 19236
imp 19237 95
+ 19231 18172
spec 173 19239 700
* 21 631
+ 19241 57
+ 19242 0
= 19243 19232
imp 19244 95
all 19245
imp 19246 95
= 19234 19242
imp 19248 95
all 19249
imp 19250 95
+ 19231 8368
s 19252
+ 19253 0
* 345 631
+ 19255 57
= 19254 19256
imp 19257 95
all 19258
imp 19259 95
+ 19256 0
= 19261 8
imp 19262 95
all 19263
imp 19264 95
= 19254 8
imp 19266 95
all 19267
imp 19268 95
imp 19265 19269
imp 19260 19270
+ 19231 8383
s 19272
+ 19273 0
= 19274 20
imp 19275 95
all 19276
imp 19277 95
= 19274 8
imp 19279 95
all 19280
imp 19281 95
imp 109 19282
imp 19278 19283
all 19284
* 11 631
+ 19286 57
s 19239
spec 126 19288 700
spec 19285 19287 19289
spec 19271 19239 19290
+ 19288 8582
= 19292 19287
spec 19249 8582 700
+ 19233 18231
= 19295 0
+ 8582 18425
= 0 19242
= 19242 0
+ 8582 18559
+ 19300 993
+ 18559 804
= 19302 18425
+ 8472 813
= 19304 8466
+ 8582 8472
+ 19306 1004
+ 8582 8466
= 19307 19308
imp 19305 19309
imp 1341 19310
+ 8480 827
= 19312 8
+ 8582 8480
+ 19314 1013
= 19315 8589
imp 19313 19316
imp 1341 19317
all 19318
+ 8495 842
= 19320 8
+ 8582 8495
+ 19322 1025
= 19323 372
imp 19321 19324
imp 9215 19325
all 19326
all 19327
+ 8508 113
= 19329 8
+ 8582 8508
+ 19331 918
= 19332 372
imp 19330 19333
imp 9215 19334
all 19335
all 19336
all 19337
spec 9236 18559 9249
spec 19338 804 19339
spec 19328 631 19340
spec 19319 18425 19341
spec 19311 0 19342
mp 1341 19343 1371
+ 8583 900
= 19345 8585
imp 810 19346
imp 1341 19347
= 19345 8589
imp 1640 19349
imp 1341 19350
all 19351
= 19345 372
imp 1640 19353
imp 9215 19354
all 19355
all 19356
spec 9477 57 9478
spec 19357 631 19358
spec 19352 57 19359
spec 19348 8 19360
mp 1341 19361 1371
mp 810 19362 893
mp 19303 19344 19363
= 19286 19300
+ 18231 8472
= 19241 19366
+ 19366 0
= 19242 19368
imp 1115 19369
imp 19367 19370
= 19255 8
= 19256 11
imp 1115 19373
imp 19372 19374
all 19375
* 365 631
= 19377 8
+ 19377 20
= 19379 11
imp 281 19380
imp 19378 19381
all 19382
all 19383
spec 351 19286 700
spec 19384 57 19385
spec 19376 19300 19386
spec 19371 993 19387
= 19241 0
* 631 11
* 631 21
= 19391 0
* 631 10087
* 631 994
= 19394 18559
* 631 57
= 19396 631
* 631 1001
= 19398 8472
* 631 10093
= 19400 19306
imp 19399 19401
imp 19397 19402
* 631 1010
= 19404 8
* 631 10100
= 19406 8589
imp 19405 19407
imp 19397 19408
all 19409
= 19396 20
* 631 1022
= 19412 8
* 631 10108
= 19414 372
imp 19413 19415
imp 19411 19416
all 19417
all 19418
= 8479 8
* 631 858
= 19421 372
imp 19420 19422
imp 19411 19423
all 19424
all 19425
all 19426
= 8494 20
* 631 396
= 19429 372
imp 19420 19430
imp 19428 19431
all 19432
all 19433
all 19434
all 19435
spec 405 631 700
spec 19436 57 19437
spec 19427 994 19438
spec 19419 631 19439
spec 19410 18559 19440
spec 19403 0 19441
spec 59 631 700
mp 19397 19442 19443
* 631 1
= 19445 1
* 631 1061
= 19447 8583
imp 19446 19448
imp 19397 19449
= 19445 8
= 19447 8589
imp 19451 19452
imp 19397 19453
all 19454
= 19447 372
imp 19451 19456
imp 19411 19457
all 19458
all 19459
spec 19427 1 19438
spec 19460 631 19461
spec 19455 1 19462
spec 19450 8 19463
mp 19397 19464 19443
spec 52 631 700
mp 19446 19465 19466
mp 19395 19444 19467
= 631 631
= 19391 8582
imp 10157 19470
imp 19469 19471
= 631 8
* 631 345
= 19474 65
imp 13047 19475
imp 19473 19476
all 19477
= 8465 65
imp 281 19479
imp 19473 19480
all 19481
all 19482
spec 389 631 700
spec 19483 11 19484
spec 19478 631 19485
spec 19472 10087 19486
refl 631
law 19488
mp 19469 19487 19489
mp 10135 19490 10215
subst 19392 19393 19300 19468 19491
* 0 21
= 82 19493
spec 72 11 700
spec 19494 631 19495
subst 19389 19390 19300 19492 19496
mp 19365 19388 19497
mp 1092 19498 13672
subst 19299 19301 19297 19364 19499
refl 19287
law 19501
subst 19298 19287 19297 19500 19502
+ 8582 1173
+ 18492 19504
+ 8582 1178
+ 18496 19506
= 19507 19308
imp 9167 19508
imp 8581 19509
+ 8582 1186
+ 18502 19511
= 19512 8589
imp 18501 19513
imp 8581 19514
all 19515
+ 8582 1195
+ 18508 19517
= 19518 372
imp 9175 19519
imp 8594 19520
all 19521
all 19522
+ 18517 8600
= 19524 372
imp 18516 19525
imp 8594 19526
all 19527
all 19528
all 19529
spec 8615 18425 8616
spec 19530 1173 19531
spec 19523 631 19532
spec 19516 18425 19533
spec 19510 0 19534
mp 8581 19535 8622
mp 18495 19536 18533
= 8582 19504
= 19288 18492
= 19233 18536
= 18231 0
= 19295 18538
imp 19541 19542
imp 19540 19543
= 19253 8
= 8465 0
+ 19253 8465
= 19547 11
imp 19546 19548
imp 19545 19549
all 19550
= 19273 8
+ 19273 20
= 19553 11
imp 281 19554
imp 19552 19555
all 19556
all 19557
spec 351 19288 700
spec 19558 8582 19559
spec 19551 18492 19560
spec 19544 19504 19561
= 19233 0
+ 57 19239
+ 57 19232
= 19565 0
= 19239 18560
= 19232 0
= 19565 1095
imp 19568 19569
imp 1094 19570
= 19252 0
+ 57 19252
= 19573 11
imp 19572 19574
imp 1099 19575
all 19576
spec 1109 19239 1110
spec 19577 993 19578
spec 19571 18560 19579
mp 1092 19580 1135
+ 1760 18560
+ 1173 18559
= 19583 18559
+ 1178 8472
= 19585 8472
+ 1766 18564
= 19587 18564
imp 19586 19588
imp 1000 19589
= 16447 8
+ 1773 8541
= 19592 1016
imp 19591 19593
imp 1000 19594
all 19595
= 16449 8
+ 1781 8549
= 19598 372
imp 19597 19599
imp 1021 19600
all 19601
all 19602
+ 1788 918
= 19604 372
imp 1621 19605
imp 1021 19606
all 19607
all 19608
all 19609
spec 1052 1173 1053
spec 19610 18559 19611
spec 19603 1 19612
spec 19596 18559 19613
spec 19590 0 19614
mp 1000 19615 1059
spec 16478 8 16498
mp 8581 19617 8622
mp 1000 19618 1059
mp 19584 19616 19619
= 19231 1760
= 19231 1832
= 19232 1834
imp 18591 19623
imp 19622 19624
= 19231 8
= 19252 11
imp 8631 19627
imp 19626 19628
all 19629
+ 19231 20
= 19631 11
imp 281 19632
imp 19626 19633
all 19634
all 19635
spec 351 19231 700
spec 19636 18172 19637
spec 19630 1760 19638
spec 19625 18560 19639
= 19231 0
* 1 17598
* 1 9812
= 19643 1173
* 1 1
= 19645 1
* 1 9817
= 19647 1178
* 1 17604
= 19649 1766
imp 19648 19650
imp 19646 19651
* 1 9825
= 19653 8
* 1 17611
= 19655 1016
imp 19654 19656
imp 19646 19657
all 19658
= 19645 20
* 1 9834
= 19661 8
* 1 17619
= 19663 372
imp 19662 19664
imp 19660 19665
all 19666
all 19667
= 826 8
* 1 918
= 19670 372
imp 19669 19671
imp 19660 19672
all 19673
all 19674
all 19675
= 841 20
* 1 396
= 19678 372
imp 19669 19679
imp 19677 19680
all 19681
all 19682
all 19683
all 19684
spec 405 1 700
spec 19685 1 19686
spec 19676 9812 19687
spec 19668 1 19688
spec 19659 1173 19689
spec 19652 0 19690
spec 52 1 700
mp 19646 19691 19692
= 19231 1
* 1 9861
= 19695 1218
imp 19694 19696
imp 19646 19697
= 19695 1016
imp 19626 19699
imp 19646 19700
all 19701
= 19695 372
imp 19626 19703
imp 19660 19704
all 19705
all 19706
spec 19676 631 19687
spec 19707 1 19708
spec 19702 1 19709
spec 19698 8 19710
mp 19646 19711 19692
spec 55 631 700
mp 19694 19712 19713
mp 19644 19693 19714
= 19231 54
imp 17653 19716
imp 1854 19717
= 19231 65
imp 17653 19719
imp 1838 19720
all 19721
= 355 65
imp 281 19723
imp 1838 19724
all 19725
all 19726
spec 389 1 700
spec 19727 631 19728
spec 19722 1 19729
spec 19718 17598 19730
mp 1854 19731 1860
= 631 9812
= 631 1116
imp 17653 19734
spec 359 631 1119
spec 19735 9812 19736
= 631 356
imp 17653 19738
spec 1128 631 1129
spec 19739 631 19740
mp 19469 19741 19489
mp 19733 19737 19742
mp 17652 19732 19743
subst 19641 19642 1760 19715 19744
mp 19621 19640 19745
mp 18590 19746 18641
subst 19568 19582 18560 19620 19747
mp 19567 19581 19748
subst 19566 18561 18492 18589 19749
spec 353 19239 700
subst 19563 19564 18492 19750 19751
mp 19539 19562 19752
* 631 1174
* 631 1173
= 19755 1173
* 631 1178
= 19757 1178
* 631 1181
= 19759 19506
imp 19758 19760
imp 19397 19761
* 631 1186
= 19763 8
* 631 1189
= 19765 8589
imp 19764 19766
imp 19397 19767
all 19768
* 631 1195
= 19770 8
* 631 1198
= 19772 372
imp 19771 19773
imp 19411 19774
all 19775
all 19776
spec 19427 1173 19438
spec 19777 631 19778
spec 19769 1173 19779
spec 19762 0 19780
mp 19397 19781 19443
* 631 1218
= 19783 1218
imp 19446 19784
imp 19446 19785
= 19783 1016
imp 19451 19787
imp 19446 19788
all 19789
= 19445 20
= 19783 372
imp 19451 19792
imp 19791 19793
all 19794
all 19795
* 631 918
= 19797 372
imp 19420 19798
imp 19791 19799
all 19800
all 19801
all 19802
spec 19436 1 19437
spec 19803 1 19804
spec 19796 1 19805
spec 19790 1 19806
spec 19786 8 19807
mp 19446 19808 19466
mp 19446 19809 19466
mp 19756 19782 19810
= 18231 8582
imp 105 19812
imp 19469 19813
spec 19483 0 19484
spec 19482 631 19815
spec 19814 1174 19816
mp 19469 19817 19489
mp 1247 19818 1283
subst 19541 19754 19504 19811 19819
mp 19538 19753 19820
subst 19296 19505 19297 19537 19821
subst 19296 19297 19287 19503 19822
mp 19293 19294 19823
intro 19824
mp 19251 19291 19825
+ 19241 0
= 19827 19231
imp 19828 95
all 19829
imp 19830 95
+ 19255 0
= 19832 19231
imp 19833 95
all 19834
imp 19835 95
+ 19231 8
= 19261 19837
imp 19838 95
all 19839
imp 19840 95
imp 225 19841
imp 19836 19842
+ 19377 0
= 19844 19231
imp 19845 95
all 19846
imp 19847 95
+ 19379 0
= 19849 19837
imp 19850 95
all 19851
imp 19852 95
imp 109 19853
imp 19848 19854
all 19855
* 2058 631
+ 19857 0
= 19858 113
imp 19859 95
all 19860
imp 19861 95
+ 19857 20
+ 19863 0
= 19864 136
imp 19865 95
all 19866
imp 19867 95
imp 109 19868
imp 19862 19869
all 19870
all 19871
spec 145 19286 700
spec 19872 19231 19873
spec 19856 57 19874
spec 19843 18172 19875
= 632 631
imp 19877 95
all 19878
imp 19879 95
= 19832 803
imp 19881 95
all 19882
imp 19883 95
imp 17543 19884
imp 19152 19885
* 365 20
+ 19887 0
= 19888 803
imp 19889 95
all 19890
imp 19891 95
imp 109 19892
imp 19162 19893
all 19894
* 2058 20
+ 19896 0
= 19897 149
imp 19898 95
all 19899
imp 19900 95
imp 109 19901
imp 17801 19902
all 19903
all 19904
spec 158 11 700
spec 19905 1 19906
spec 19895 631 19907
spec 19886 631 19908
mp 19148 19909 19174
spec 98 631 700
mp 19880 19910 19911
mp 19831 19876 19912
mp 19227 19913 700
mp 19247 19826 19914
mp 19238 19240 19915
intro 19916
mp 192 18163 19917
intro 19918
intro 19919
gen 19920
gen 19921
spec 19230 565 19922
spec 19223 20 19923
mp 594 19924 700
mp 627 19925 700
mp 19089 700 19926
+ 16704 20
= 19928 1
spec 19092 57 700
= 16709 1
imp 589 19931
= 18731 1
imp 708 19933
all 19934
= 5 18736
imp 19936 95
all 19937
imp 19938 95
= 18741 1
imp 19940 95
all 19941
imp 19942 95
spec 18758 1 18759
imp 18740 95
spec 19108 18731 19109
+ 1 18736
s 19947
+ 19948 0
= 19949 19947
imp 19950 95
all 19951
imp 19952 95
+ 1 18731
spec 173 19954 700
= 19111 19947
imp 19956 95
all 19957
imp 19958 95
= 19949 9745
imp 19960 95
all 19961
imp 19962 95
+ 1 18746
s 19964
+ 19965 0
= 19966 9765
imp 19967 95
all 19968
imp 19969 95
= 19966 8
imp 19971 95
all 19972
imp 19973 95
imp 19128 19974
imp 19970 19975
+ 1 18797
s 19977
+ 19978 0
= 19979 20
imp 19980 95
all 19981
imp 19982 95
= 19979 8
imp 19984 95
all 19985
imp 19986 95
imp 109 19987
imp 19983 19988
all 19989
s 19954
spec 126 19991 700
spec 19990 9752 19992
spec 19976 19954 19993
+ 19991 1
= 19995 9752
spec 19961 1 700
+ 19948 1
= 19998 0
+ 1591 1760
+ 1600 1766
= 20001 1600
imp 13935 20002
imp 898 20003
+ 10053 1773
= 20005 833
imp 13940 20006
imp 898 20007
all 20008
= 11296 372
imp 13946 20010
imp 911 20011
all 20012
all 20013
spec 13766 1173 13767
spec 20014 57 20015
spec 20009 801 20016
spec 20004 0 20017
mp 898 20018 953
mp 13933 20019 13960
= 19991 1591
= 19948 13775
= 19998 13777
imp 1849 20023
imp 20022 20024
= 19965 8
+ 19965 1
= 20027 11
imp 1849 20028
imp 20026 20029
all 20030
= 19978 8
+ 19978 20
= 20033 11
imp 281 20034
imp 20032 20035
all 20036
all 20037
spec 351 19991 700
spec 20038 1 20039
spec 20031 1591 20040
spec 20025 1760 20041
= 19948 0
+ 57 19954
+ 57 19947
= 20045 0
= 19954 10087
= 19947 0
= 20045 1095
imp 20048 20049
imp 1094 20050
= 19964 0
+ 57 19964
= 20053 11
imp 20052 20054
imp 1099 20055
all 20056
spec 1109 19954 1110
spec 20057 993 20058
spec 20051 10087 20059
mp 1092 20060 1135
+ 1760 10087
+ 1173 994
= 20063 994
+ 1178 1001
= 20065 1001
+ 1766 10093
= 20067 10093
imp 20066 20068
imp 810 20069
= 11559 8
+ 1773 10100
= 20072 833
imp 20071 20073
imp 810 20074
all 20075
= 11561 8
+ 1781 10108
= 20078 372
imp 20077 20079
imp 838 20080
all 20081
all 20082
spec 1795 994 1796
spec 20083 57 20084
spec 20076 994 20085
spec 20070 0 20086
mp 810 20087 893
spec 3521 8 3533
mp 810 20089 893
mp 1000 20090 1059
mp 20064 20088 20091
= 19947 1834
imp 18756 20093
imp 1833 20094
= 19964 11
imp 18866 20096
imp 1838 20097
all 20098
spec 1843 18731 1844
spec 20099 1760 20100
spec 20095 10087 20101
mp 1831 20102 1862
mp 18862 20103 18948
subst 20048 20062 10087 20092 20104
mp 20047 20061 20105
subst 20046 13799 1591 13819 20106
spec 353 19954 700
subst 20043 20044 1591 20107 20108
mp 20021 20042 20109
mp 1831 20110 1862
subst 19999 20000 1591 20020 20111
subst 19999 1591 9752 19140 20112
mp 19996 19997 20113
intro 20114
mp 19963 19994 20115
spec 19158 18731 19171
mp 19148 20117 19174
mp 18740 20118 700
mp 19959 20116 20119
mp 19953 19955 20120
intro 20121
mp 19945 19946 20122
mp 19943 19944 20123
= 18971 1
imp 20125 95
all 20126
imp 20127 95
imp 20128 95
spec 18984 1 18985
= 221 18970
imp 20131 95
all 20132
imp 20133 95
= 221 18977
imp 20135 95
all 20136
imp 20137 95
imp 18982 225
imp 20138 20139
spec 13626 19009 13627
spec 20140 1 20141
+ 57 16
= 20143 19009
spec 20132 16 700
= 10840 0
= 0 18970
refl 19009
law 20148
subst 20147 19009 1591 19032 20149
= 16 10087
= 10840 1095
imp 9490 20152
imp 1094 20153
= 10841 11
imp 9496 20155
imp 1099 20156
all 20157
spec 1109 16 1110
spec 20158 993 20159
spec 20154 10087 20160
mp 1092 20161 13672
+ 1174 995
+ 1181 1005
= 20164 10093
imp 20066 20165
imp 898 20166
+ 1189 1014
= 20168 833
imp 20071 20169
imp 898 20170
all 20171
= 11563 372
imp 20077 20173
imp 911 20174
all 20175
all 20176
spec 1629 994 1630
spec 20177 57 20178
spec 20172 994 20179
spec 20167 0 20180
mp 898 20181 953
mp 20064 20182 20091
= 8357 1667
imp 281 20184
imp 1666 20185
spec 9598 1174 9599
spec 20186 995 20187
mp 1247 20188 1283
mp 1091 20189 1166
subst 9490 20163 10087 20183 20190
mp 20151 20162 20191
subst 20146 13799 1591 13819 20192
subst 20146 1591 19009 20150 20193
mp 20144 20145 20194
intro 20195
mp 20134 20142 20196
mp 20128 20197 700
mp 13612 13613 20198
intro 20199
mp 20129 20130 20200
mp 19939 20124 20201
intro 20202
gen 20203
gen 20204
spec 19935 565 20205
spec 19932 20 20206
mp 594 20207 700
mp 19929 19930 20208
intro 20209
mp 19094 19927 20210
intro 20211
intro 20212
mp 19098 19217 20213
intro 20214
mp 19101 19103 20215
intro 20216
imp 14629 14625
imp 14635 14631
all 20219
spec 219 1 700
spec 20220 565 20221
spec 20218 20 20222
mp 14620 20223 700
mp 592 20224 700
mp 594 20217 20225
intro 20226
intro 20227
mp 630 19084 20228
intro 20229
mp 622 700 700
intro 20231
intro 20232
mp 14545 700 20233
intro 20234
dne 20235
mp 622 20230 20236
intro 20237
mp 616 700 700
intro 20239
intro 20240
mp 14545 700 20241
intro 20242
dne 20243
mp 616 20238 20244
intro 20245
mp 608 700 700
intro 20247
intro 20248
mp 14589 700 20249
intro 20250
dne 20251
mp 608 20246 20252
intro 20253
mp 607 700 700
intro 20255
intro 20256
mp 14589 700 20257
intro 20258
dne 20259
mp 607 20254 20260
intro 20261
mp 600 700 700
intro 20263
intro 20264
mp 14619 700 20265
intro 20266
dne 20267
mp 600 20262 20268
intro 20269
mp 595 700 700
intro 20271
intro 20272
mp 14619 700 20273
intro 20274
dne 20275
mp 595 20270 20276
intro 20277
mp 588 700 700
intro 20279
intro 20280
mp 14645 700 20281
intro 20282
dne 20283
mp 588 20278 20284
intro 20285
mp 581 700 700
intro 20287
intro 20288
mp 14645 700 20289
intro 20290
dne 20291
mp 581 20286 20292
intro 20293
mp 574 700 700
intro 20295
intro 20296
mp 14700 700 20297
intro 20298
dne 20299
mp 574 20294 20300
intro 20301
mp 567 700 700
intro 20303
intro 20304
mp 14700 700 20305
intro 20306
dne 20307
mp 567 20302 20308
intro 20309
mp 14100 700 700
intro 20311
intro 20312
mp 14102 700 20313
intro 20314
dne 20315
mp 537 20316 700
mp 558 700 700
intro 20318
intro 20319
mp 14098 20317 20320
intro 20321
dne 20322
intro 20323
mp 559 20310 20324
intro 20325
mp 14274 700 700
intro 20327
intro 20328
mp 14276 700 20329
intro 20330
dne 20331
mp 537 20332 700
mp 552 700 700
intro 20334
intro 20335
mp 14272 20333 20336
intro 20337
dne 20338
intro 20339
mp 553 20326 20340
intro 20341
mp 14418 700 700
intro 20343
intro 20344
mp 14420 700 20345
intro 20346
dne 20347
mp 537 20348 700
mp 544 700 700
intro 20350
intro 20351
mp 14416 20349 20352
intro 20353
dne 20354
intro 20355
mp 545 20342 20356
intro 20357
intro 20358
intro 20359
intro 20360
intro 20361
intro 20362
intro 20363
intro 20364
intro 20365
intro 20366
gen 20367
gen 20368
gen 20369
gen 20370
gen 20371
gen 20372
gen 20373
gen 20374
gen 20375
gen 20376
intro 20377
imp 444 1854
+ 76 1
= 20380 1
imp 20381 95
all 20382
imp 20383 95
imp 20384 95
imp 471 20385
imp 20386 95
imp 471 20387
imp 20388 95
imp 20379 20389
imp 20390 95
imp 587 444
= 221 128
imp 20393 95
all 20394
imp 20395 95
= 161 128
imp 20397 95
all 20398
imp 20399 95
+ 395 20
= 20401 1
imp 20402 95
all 20403
imp 20404 95
imp 20405 95
imp 20400 20406
imp 20407 95
imp 20396 20408
imp 20409 95
imp 20392 20410
imp 20411 95
imp 587 183
+ 395 8
= 20414 1
imp 20415 95
all 20416
imp 20417 95
imp 20418 95
imp 449 20419
imp 20420 95
imp 20396 20421
imp 20422 95
imp 20413 20423
imp 20424 95
imp 20425 105
imp 20412 20426
all 20427
spec 14508 8 14509
spec 20428 0 20429
spec 14506 1 20430
mp 529 20431 700
mp 20379 700 14514
mp 471 700 700
* 8 1
+ 20435 1
= 20436 1
spec 20382 1 700
* 20 1
+ 20439 1
= 20440 0
= 20440 2
mul0 8
law 20443
refl 20436
law 20445
subst 20442 20435 1 20444 20446
subst 20441 999 1 1265 20447
mp 20437 20438 20448
intro 20449
mp 20384 20434 20450
intro 20451
intro 20452
mp 20388 20433 20453
intro 20454
mp 20391 20432 20455
intro 20456
gen 20457
gen 20458
mp 532 20378 20459
intro 20460
imp 118 95
= 16 20
spec 508 8 700
mp 212 700 700
intro 20465
intro 20466
mp 215 700 20467
intro 20468
dne 20469
imp 15763 2033
spec 198 20 700
spec 20471 8 20472
mp 20462 20473 700
mp 211 20470 20474
spec 18 0 700
spec 17 8 20476
subst 9490 11 20 20475 20477
mp 20463 20464 20478
intro 20479
mp 510 700 20480
intro 20481
= 0 8
mp 213 700 700
intro 20484
intro 20485
mp 215 700 20486
intro 20487
dne 20488
mp 118 20489 700
refl 0
law 20491
subst 20483 0 1 20490 20492
spec 103 20 700
subst 2033 1 0 20493 20494
mp 510 700 20495
intro 20496
mp 20462 20482 20497
intro 20498
dne 20499
intro 20500
gen 20501
gen 20502
gen 20503
mp 518 20461 20504
intro 20505
+ 149 0
= 20507 128
imp 20508 95
imp 449 20509
imp 20510 95
imp 20511 95
all 20512
imp 20513 95
imp 299 20514
imp 20515 95
imp 14493 20516
imp 20517 95
imp 20518 95
all 20519
= 430 237
imp 20521 95
imp 322 20522
imp 20523 95
imp 20524 95
all 20525
imp 20526 95
imp 471 20527
imp 20528 95
imp 467 20529
imp 20530 95
imp 20531 95
all 20532
imp 20533 95
spec 479 20 700
spec 20534 8 20535
= 28 128
imp 20537 95
all 20538
imp 20539 95
+ 8 76
= 20541 113
spec 20538 76 700
+ 20 149
= 20544 0
= 148 237
imp 20546 95
imp 273 20547
imp 20548 95
imp 20549 95
all 20550
imp 20551 95
imp 20396 20552
imp 20553 95
imp 20392 20554
imp 20555 95
= 0 128
imp 587 20557
= 20414 237
imp 20559 95
all 20560
imp 20561 95
imp 20562 95
imp 449 20563
imp 20564 95
imp 20396 20565
imp 20566 95
imp 20558 20567
imp 20568 95
imp 20569 20508
imp 20556 20570
= 128 1
imp 20572 444
= 10 362
imp 20574 95
all 20575
imp 20576 95
* 237 20
+ 20578 0
= 20579 362
imp 20580 95
imp 20577 20581
imp 20582 95
imp 20583 95
all 20584
imp 20585 95
imp 7314 20586
imp 20587 95
imp 20573 20588
imp 20589 95
imp 20572 7512
+ 369 8
= 20592 362
imp 20593 95
all 20594
imp 20595 95
imp 20596 95
imp 273 20597
imp 20598 95
imp 7314 20599
imp 20600 95
imp 20591 20601
imp 20602 95
imp 20603 276
imp 20590 20604
all 20605
= 450 546
imp 20607 95
imp 449 20608
imp 20609 95
imp 20610 95
all 20611
imp 20612 95
imp 299 20613
imp 20614 95
imp 445 20615
imp 20616 95
= 0 362
imp 293 20618
= 323 546
imp 20620 95
all 20621
imp 20622 95
imp 20623 95
imp 322 20624
imp 20625 95
imp 299 20626
imp 20627 95
imp 20619 20628
imp 20629 95
= 430 362
imp 20630 20631
imp 20617 20632
all 20633
all 20634
spec 492 113 700
spec 20635 20 20636
spec 20606 0 20637
spec 20571 8 20638
mp 20518 20639 700
mp 316 20640 700
+ 18941 8
+ 149 20
= 0 20643
= 20643 45
* 0 113
= 304 20646
spec 72 20 700
spec 20647 0 20648
refl 372
law 20650
subst 20645 76 18941 20649 20651
subst 20644 372 20642 20652 20651
+ 8 18941
= 28 45
spec 18 8 700
spec 20655 18941 20656
= 20544 28
refl 20541
law 20659
subst 20658 76 18941 20649 20660
subst 20545 20654 20642 20657 20661
subst 20545 20642 372 20653 20662
subst 20545 372 113 20641 20663
mp 20542 20543 20664
intro 20665
mp 20540 700 20666
intro 20667
gen 20668
mp 20520 20536 20669
intro 20670
dne 20671
intro 20672
gen 20673
gen 20674
gen 20675
mp 514 20506 20676
intro 20677
imp 293 95
imp 587 293
+ 264 0
= 20681 237
imp 20682 95
imp 273 20683
imp 20684 95
imp 20685 95
all 20686
imp 20687 95
imp 20396 20688
imp 20689 95
imp 20680 20690
imp 20691 95
imp 20569 454
imp 20692 20693
imp 20396 20694
imp 20603 279
imp 20590 20696
imp 7314 20697
all 20698
imp 20631 95
imp 322 20700
imp 20701 95
imp 20630 20702
imp 20617 20703
imp 299 20704
all 20705
all 20706
spec 486 113 700
spec 20707 20 20708
spec 20699 8 20709
spec 20695 0 20710
= 1 20
imp 20712 95
= 5 113
imp 20714 95
all 20715
imp 20716 95
imp 1849 95
imp 20718 225
imp 103 20719
spec 202 1 700
spec 20720 20 20721
mp 20717 20722 20494
subst 183 1 20 700 1860
mp 293 700 20724
intro 20725
mp 20713 20723 20726
mp 299 20711 20727
mp 461 20728 700
mp 334 20729 700
mp 431 700 700
intro 20731
intro 20732
mp 433 20730 20733
intro 20734
dne 20735
mp 431 700 20736
intro 20737
+ 383 8
= 20739 0
mp 318 700 700
intro 20741
intro 20742
mp 333 700 20743
intro 20744
dne 20745
mp 293 20746 700
spec 6 0 700
= 20739 16
= 383 0
= 383 18941
refl 75
law 20752
subst 20751 20 1 700 20753
subst 20750 803 1 1267 20754
refl 430
law 20756
subst 20749 75 1 20755 20757
subst 20740 5 0 20748 20758
subst 20740 0 113 20747 20759
mp 431 700 20760
intro 20761
mp 20679 20738 20762
intro 20763
dne 20764
intro 20765
intro 20766
gen 20767
gen 20768
gen 20769
gen 20770
mp 493 20678 20771
intro 20772
mp 458 700 700
intro 20774
intro 20775
mp 460 700 20776
intro 20777
dne 20778
mp 299 20779 700
= 20739 128
imp 20781 95
imp 20400 20782
imp 20783 95
= 20401 237
imp 20785 95
all 20786
imp 20787 95
imp 20788 95
imp 20400 20789
imp 20790 95
imp 263 20786
imp 20792 95
+ 391 0
= 20794 362
imp 20795 95
imp 20577 20796
imp 20797 95
= 8 20
imp 20799 95
imp 1100 20800
= 161 237
imp 20802 95
all 20803
imp 20804 95
+ 264 8
= 20806 237
imp 20807 95
imp 20805 20808
imp 20809 95
= 259 362
imp 20811 95
all 20812
imp 20813 95
+ 391 20
= 20815 362
imp 20816 95
imp 20814 20817
imp 20818 95
* 237 8
+ 20820 0
= 20821 362
imp 20822 95
imp 20577 20823
imp 20824 95
imp 9055 282
imp 20826 95
imp 20825 20827
imp 20819 20828
= 236 546
imp 20830 95
all 20831
imp 20832 95
* 362 237
+ 20834 113
= 20835 546
imp 20836 95
imp 20833 20837
imp 20838 95
= 10 546
imp 20840 95
all 20841
imp 20842 95
* 362 8
+ 20844 0
= 20845 546
imp 20846 95
imp 20843 20847
imp 20848 95
imp 1100 95
imp 7131 20850
imp 20851 95
imp 20849 20852
imp 20839 20853
all 20854
= 259 538
imp 20856 95
all 20857
imp 20858 95
* 546 362
+ 20860 20
= 20861 538
imp 20862 95
imp 20859 20863
imp 20864 95
= 10 538
imp 20866 95
all 20867
imp 20868 95
* 546 8
+ 20870 0
= 20871 538
imp 20872 95
imp 20869 20873
imp 20874 95
imp 637 282
imp 20876 95
imp 20875 20877
imp 20865 20878
all 20879
all 20880
= 259 565
imp 20882 95
all 20883
imp 20884 95
* 538 113
+ 20886 20
= 20887 565
imp 20888 95
imp 20885 20889
imp 20890 95
= 10 565
imp 20892 95
all 20893
imp 20894 95
* 538 8
+ 20896 0
= 20897 565
imp 20898 95
imp 20895 20899
imp 20900 95
imp 20901 284
imp 20891 20902
all 20903
all 20904
all 20905
= 265 533
imp 20907 95
imp 263 20908
imp 20909 95
= 275 533
imp 20911 95
imp 273 20912
imp 20913 95
imp 20914 284
imp 20910 20915
all 20916
all 20917
all 20918
all 20919
spec 291 237 700
spec 20920 128 20921
spec 20906 113 20922
spec 20881 8 20923
spec 20855 0 20924
spec 20829 20 20925
mp 20810 20926 700
mp 20793 20927 700
mp 20799 700 700
intro 20929
intro 20930
mp 20801 20928 20931
intro 20932
dne 20933
subst 20798 8 20 20934 700
intro 20935
mp 263 700 700
mp 20785 20937 700
intro 20938
mp 20793 20936 20939
mp 269 700 20940
intro 20941
gen 20942
mp 20787 700 20943
intro 20944
dne 20945
intro 20946
mp 20788 700 700
intro 20948
intro 20949
mp 20790 700 20950
intro 20951
dne 20952
mp 20788 20947 20953
intro 20954
mp 20400 700 700
intro 20956
intro 20957
mp 20790 700 20958
intro 20959
dne 20960
mp 20400 20955 20961
intro 20962
= 8 128
imp 587 20964
imp 20396 20791
imp 20966 95
imp 20965 20967
mp 20966 700 700
intro 20969
intro 20970
mp 20968 700 20971
intro 20972
dne 20973
mp 20396 20974 700
mp 20791 20963 20975
intro 20976
mp 451 700 700
intro 20978
intro 20979
mp 453 700 20980
intro 20981
dne 20982
mp 451 20977 20983
intro 20984
mp 449 700 700
intro 20986
intro 20987
mp 453 700 20988
intro 20989
dne 20990
mp 449 20985 20991
intro 20992
mp 454 20993 700
mp 20784 700 20994
intro 20995
gen 20996
mp 456 20780 20997
intro 20998
dne 20999
intro 21000
intro 21001
intro 21002
gen 21003
gen 21004
gen 21005
gen 21006
mp 487 20773 21007
intro 21008
= 430 128
imp 21010 95
imp 322 21011
imp 21012 95
imp 21013 95
all 21014
imp 21015 95
imp 21016 95
all 21017
imp 21018 95
imp 225 21019
spec 442 8 700
spec 21020 0 21021
spec 20720 0 20721
spec 103 0 700
mp 103 21023 21024
subst 183 1 0 700 1860
mp 183 700 21026
intro 21027
mp 20718 21025 21028
mp 225 21022 21029
imp 20520 95
imp 279 95
all 21032
imp 21033 95
imp 20396 21034
imp 21035 95
imp 20413 21036
imp 21037 95
imp 21038 95
all 21039
imp 21040 95
spec 21039 8 700
imp 454 20692
imp 279 20590
all 21044
imp 20702 20617
all 21046
all 21047
spec 465 113 700
spec 21048 20 21049
spec 21045 8 21050
spec 21043 0 21051
mp 434 21052 700
mp 461 21042 21053
intro 21054
mp 21041 700 21055
intro 21056
gen 21057
mp 436 700 21058
intro 21059
dne 21060
mp 21031 700 21061
intro 21062
gen 21063
mp 439 21030 21064
intro 21065
dne 21066
mp 478 700 21067
intro 21068
imp 183 1854
+ 20435 0
= 21071 20
imp 21072 95
imp 231 21073
imp 21074 95
imp 21075 95
all 21076
imp 21077 95
imp 225 21078
imp 21079 95
imp 21070 21080
imp 21081 95
spec 476 1 700
mp 21070 700 14514
imp 225 20718
spec 181 1 700
spec 21085 0 21086
mp 225 21087 700
subst 20483 0 1 700 20492
mp 1849 21088 21089
intro 21090
dne 21091
intro 21092
mp 21079 21084 21093
intro 21094
mp 21082 21083 21095
intro 21096
mp 478 700 21097
intro 21098
mp 184 21069 21099
intro 21100
dne 21101
gen 21102
gen 21103
mp 480 21009 21104
intro 21105
spec 21085 20 21086
spec 19189 20 19190
imp 103 410
spec 167 1 700
spec 21109 0 21110
mp 103 21111 21024
mp 410 21108 21112
mp 322 700 700
intro 21114
intro 21115
mp 433 700 21116
intro 21117
dne 21118
mp 322 21113 21119
mp 299 21107 21120
subst 317 20 1 700 8291
mp 20712 21121 21122
intro 21123
dne 21124
intro 21125
mp 445 700 21126
spec 455 0 700
mp 434 21128 700
intro 21129
intro 21130
mp 458 21127 21131
intro 21132
intro 21133
gen 21134
gen 21135
gen 21136
gen 21137
mp 466 21106 21138
intro 21139
spec 226 0 700
mp 225 21141 700
imp 20514 95
all 21143
imp 21144 95
imp 20527 95
all 21146
imp 21147 95
refl 8
law 21149
subst 494 8 185 700 21150
= 10 160
imp 21152 95
all 21153
imp 21154 95
* 160 0
+ 21156 8
= 21157 128
imp 21158 95
all 21159
imp 21160 95
imp 21161 95
imp 21155 21162
imp 21163 95
imp 21164 95
all 21165
spec 428 0 700
spec 427 20 21167
= 10 235
imp 21169 95
all 21170
imp 21171 95
* 258 8
+ 21173 0
= 21174 237
imp 21175 95
imp 21172 21176
imp 21177 95
imp 21178 95
all 21179
imp 21180 95
imp 21181 95
all 21182
imp 21183 95
= 10 238
imp 21185 95
all 21186
imp 21187 95
+ 243 0
= 21189 362
imp 21190 95
imp 21188 21191
imp 21192 95
imp 21193 95
all 21194
imp 21195 95
imp 21196 95
all 21197
imp 21198 95
spec 21197 0 700
= 161 258
imp 21201 95
all 21202
imp 21203 95
imp 21204 21159
imp 21205 95
spec 21179 8 700
mp 21204 700 700
mp 21158 21208 700
intro 21209
mp 21206 21207 21210
intro 21211
mp 21181 21200 21212
intro 21213
mp 21199 700 21214
intro 21215
gen 21216
mp 21160 700 21217
intro 21218
dne 21219
intro 21220
mp 21161 700 700
intro 21222
intro 21223
mp 21163 700 21224
intro 21225
dne 21226
mp 21161 21221 21227
intro 21228
mp 21155 700 700
intro 21230
intro 21231
mp 21163 700 21232
intro 21233
dne 21234
mp 21155 21229 21235
intro 21236
mp 21164 21237 700
mp 21184 700 21238
intro 21239
gen 21240
mp 21166 21168 21241
intro 21242
dne 21243
subst 21148 185 8 21151 21244
mp 21145 700 21245
intro 21246
gen 21247
mp 188 21142 21248
intro 21249
dne 21250
intro 21251
gen 21252
gen 21253
mp 443 21140 21254
intro 21255
= 417 160
imp 21257 95
all 21258
imp 21259 95
imp 21260 95
imp 415 21261
imp 21262 95
imp 21263 95
all 21264
imp 21265 95
imp 427 21266
all 21267
= 21157 1
imp 21269 95
all 21270
imp 21271 95
imp 21272 95
imp 21155 21273
imp 21274 95
imp 21275 95
all 21276
imp 21277 95
ind 427
+ 64 1
= 21280 1
imp 21281 95
all 21282
imp 21283 95
imp 21284 95
imp 410 21285
imp 21286 95
spec 21276 1 700
spec 410 0 700
mp 410 700 21289
* 185 1
+ 21291 1
= 21292 1
spec 21282 1 700
* 9 1
+ 21295 1
= 21296 0
mul0 185
law 21298
add0 21291
law 21300
subst 21297 21291 1 21299 21301
mp 21293 21294 21302
intro 21303
mp 21284 21290 21304
intro 21305
mp 21287 21288 21306
intro 21307
mp 21278 21279 21308
+ 246 8
= 21310 258
imp 21311 95
all 21312
imp 21313 95
imp 21314 95
imp 21172 21315
imp 21316 95
imp 21317 95
all 21318
imp 21319 95
mp 421 700 700
intro 21321
intro 21322
mp 423 700 21323
intro 21324
dne 21325
* 238 0
+ 21327 8
= 21328 235
imp 21329 95
all 21330
imp 21331 95
imp 21332 95
imp 21188 21333
imp 21334 95
imp 21335 95
all 21336
imp 21337 95
= 9 258
imp 21339 95
s 160
+ 21341 0
= 21342 235
imp 21343 95
all 21344
imp 21345 95
+ 246 160
= 21347 258
imp 21348 95
all 21349
imp 21350 95
imp 21351 95
imp 21346 21352
imp 21353 95
spec 21336 9 700
= 161 235
imp 21356 95
all 21357
imp 21358 95
imp 976 95
s 258
+ 21361 0
= 21362 8
imp 21363 95
all 21364
imp 21365 95
imp 21360 21366
imp 1526 21367
spec 202 9 700
spec 21368 258 21369
mp 21359 21370 700
mp 21340 21371 700
mp 21346 700 21372
+ 416 9
= 21374 160
spec 21349 0 700
+ 243 160
= 21377 0
s 417
+ 243 20
s 21380
= 21381 185
refl 21379
law 21383
subst 21382 417 20 700 21384
addS 416 8
law 21386
subst 21378 21379 160 21385 21387
mp 21375 21376 21388
intro 21389
mp 21351 21373 21390
intro 21391
mp 21354 21355 21392
intro 21393
mp 21338 700 21394
intro 21395
= 221 235
imp 21397 95
all 21398
imp 21399 95
+ 246 1
= 21401 258
imp 21402 95
all 21403
imp 21404 95
imp 21405 95
imp 21400 21406
imp 21407 95
spec 21336 1 700
spec 410 113 700
mp 21400 700 21410
* 258 185
+ 21412 1
= 21413 160
spec 21403 185 700
* 235 9
+ 21416 1
= 21417 0
+ 416 258
+ 243 235
= 21420 0
+ 70 0
+ 70 160
= 21422 21423
= 0 235
subst 13632 9 258 700 13634
refl 258
law 21427
subst 21425 258 9 21426 21428
+ 64 9
refl 21430
law 21431
subst 21424 9 258 21429 21432
subst 21421 21374 160 21388 21433
mulS 258 0
law 21435
add0 21412
law 21437
subst 21418 21412 21419 21436 21438
subst 21418 21419 160 21434 21439
mp 21414 21415 21440
intro 21441
mp 21405 21411 21442
intro 21443
mp 21408 21409 21444
intro 21445
mp 21338 700 21446
intro 21447
mp 21340 21396 21448
intro 21449
dne 21450
mp 21338 700 21451
intro 21452
gen 21453
mp 420 21326 21454
intro 21455
dne 21456
intro 21457
mp 415 700 700
intro 21459
intro 21460
mp 423 700 21461
intro 21462
dne 21463
mp 415 21458 21464
mp 21320 700 21465
intro 21466
gen 21467
mp 426 700 21468
intro 21469
dne 21470
intro 21471
gen 21472
mp 21268 21309 21473
gen 21474
mp 429 21256 21475
intro 21476
gen 21112
mp 411 21477 21478
intro 21479
+ 20820 128
* 362 21481
= 21482 0
* 391 0
+ 21484 393
* 20834 8
* 362 128
+ 21486 21487
= 21488 0
+ 76 393
+ 149 21487
= 21491 20507
refl 21490
law 21493
subst 21492 393 8 700 21494
+ 70 21487
= 21488 21496
refl 21485
law 21498
subst 21497 391 20 700 21499
subst 21489 21490 372 21495 21500
* 128 237
* 0 21502
* 113 237
+ 21503 21504
= 0 21488
+ 21503 393
* 237 362
* 8 21508
+ 21509 21487
+ 21509 0
= 21510 21511
* 0 362
= 367 21513
spec 72 237 700
spec 21514 113 21515
refl 21507
law 21517
subst 21512 393 21504 21516 21518
+ 0 21487
= 21488 21520
= 21486 0
* 21502 0
* 21508 8
= 21524 0
* 0 237
* 128 21526
* 8 362
* 237 21528
= 21529 0
* 17079 237
* 8 237
* 21532 0
* 8 369
= 21533 21534
spec 92 0 700
spec 91 128 21536
spec 21535 237 21537
* 395 237
* 20820 362
= 21540 21513
= 369 21526
spec 72 128 700
spec 21542 0 21543
refl 21539
law 21545
subst 21541 395 17079 21544 21546
= 0 21540
* 20820 0
* 237 65
= 21549 21550
* 20844 0
* 362 65
= 21552 21553
all 21554
spec 92 128 700
spec 21555 0 21556
spec 21551 237 21557
subst 21548 21539 21527 21558 21546
subst 21530 21539 21531 21547 21559
subst 21530 21531 21503 21538 21560
* 128 369
* 237 20844
= 21563 369
spec 21514 0 21515
refl 21562
law 21566
subst 21564 369 21526 21565 21567
* 21508 0
* 237 367
= 21569 21570
spec 21555 237 21556
spec 21571 0 21572
subst 21525 21562 21527 21568 21573
subst 21525 21527 21503 21561 21574
= 21486 70
spec 21514 128 21515
refl 21484
law 21578
subst 21576 391 21502 21577 21579
subst 21522 21523 21503 21575 21580
subst 21521 21484 21503 21581 21499
subst 21489 21507 21505 21519 21582
subst 21506 21485 21505 21583 21499
+ 17079 113
* 237 21585
+ 21532 128
* 362 21587
= 21588 0
* 237 17079
+ 21590 393
* 362 21532
+ 21592 21487
= 21593 0
= 21593 21520
= 21592 0
* 0 391
* 8 20834
= 21598 65
refl 21597
law 21600
subst 21599 391 21502 21577 21601
* 21526 128
* 21528 0
* 8 367
= 21604 21605
spec 91 237 21536
spec 21606 128 21607
* 369 128
* 20844 237
= 21610 21526
refl 21609
law 21612
subst 21611 369 21526 21565 21613
= 0 21610
* 20870 0
* 546 65
= 21616 21617
all 21618
spec 92 237 700
spec 21619 0 21620
spec 21554 128 21621
subst 21615 21609 21590 21622 21613
subst 21596 21609 21603 21614 21623
subst 21596 21603 21597 21608 21624
subst 21596 21597 21503 21602 21625
refl 21591
law 21627
subst 21595 21590 21503 21626 21628
subst 21594 21507 21505 21519 21629
+ 21532 0
* 362 21631
+ 21592 367
= 21632 21633
* 546 11
* 546 0
+ 20870 21636
= 21635 21637
all 21638
spec 80 237 700
spec 21639 17079 21640
spec 21634 113 21641
subst 21589 21591 21505 21630 21642
= 21482 367
+ 0 128
= 21481 21645
refl 396
law 21647
subst 21646 395 17079 21544 21648
refl 397
law 21650
subst 21644 396 21585 21649 21651
subst 21483 21586 21505 21643 21652
subst 21483 21505 21485 21584 21653
subst 21483 21485 372 21501 21654
intro 21655
intro 21656
gen 21657
gen 21658
gen 21659
gen 21660
gen 21661
gen 21662
mp 406 21480 21663
intro 21664
= 264 0
* 8 20
* 20 113
= 21668 76
refl 21667
law 21670
subst 21669 20 0 700 21671
= 264 20646
refl 383
law 21674
subst 21673 113 8 700 21675
subst 21666 21667 65 21672 21676
intro 21677
intro 21678
gen 21679
gen 21680
gen 21681
gen 21682
mp 390 21665 21683
intro 21684
+ 20870 237
+ 20844 128
+ 21686 21687
= 21688 0
* 363 0
+ 21690 365
* 1930 8
+ 21692 2058
= 21693 0
+ 76 365
+ 149 2058
= 21696 20507
refl 21695
law 21698
subst 21697 365 8 700 21699
+ 70 2058
= 21693 21701
refl 21691
law 21703
subst 21702 363 20 700 21704
subst 21694 21695 372 21700 21705
+ 21513 8440
+ 21526 21707
= 0 21693
+ 21526 21513
+ 21710 8440
* 8 546
+ 21528 21712
+ 21713 0
+ 21712 0
+ 21528 21715
= 21714 21716
* 20 546
+ 21718 8
+ 21719 0
+ 21718 11
= 21720 21721
all 21722
spec 26 21526 700
spec 21723 21513 21724
spec 21717 8440 21725
+ 21710 365
+ 21713 2058
= 21728 21714
+ 0 237
= 663 21730
spec 18 128 700
spec 21731 113 21732
refl 21727
law 21734
subst 21729 365 8440 21733 21735
+ 0 2058
= 21693 21737
= 21692 0
* 15612 0
+ 362 546
* 21741 8
= 21742 0
+ 369 367
+ 20844 20870
= 21745 0
+ 21526 367
+ 21528 20870
+ 21528 0
= 21748 21749
* 0 546
= 21636 21751
spec 72 362 700
spec 21752 0 21753
refl 21747
law 21755
subst 21750 367 21513 21754 21756
+ 0 20870
= 21745 21758
refl 21744
law 21760
subst 21759 369 21526 21565 21761
subst 21746 21747 21710 21757 21762
* 21741 0
+ 367 21636
= 21764 21765
* 2060 0
+ 21636 65
= 21767 21768
all 21769
spec 86 237 700
spec 21770 362 21771
spec 21766 0 21772
subst 21743 21744 21710 21763 21773
= 21692 70
+ 0 546
= 560 21776
spec 18 362 700
spec 21777 237 21778
refl 21690
law 21780
subst 21775 363 15612 21779 21781
subst 21739 21740 21710 21774 21782
subst 21738 21690 21710 21783 21704
subst 21694 21727 21711 21736 21784
subst 21694 21711 21708 21726 21785
subst 21709 21691 21708 21786 21704
+ 21513 128
+ 21526 113
+ 21788 21789
+ 21712 237
+ 21528 128
+ 21791 21792
= 21793 0
+ 21526 8440
+ 21513 21795
+ 21712 21749
= 21797 21716
* 20 538
+ 21799 11
+ 21799 0
+ 8 21801
= 21800 21802
all 21803
spec 37 21513 700
spec 21804 21526 21805
spec 21798 8440 21806
+ 128 21789
+ 21513 21808
+ 237 21792
+ 21712 21810
= 21811 21715
= 21810 0
+ 21526 365
+ 21528 2058
= 21815 21749
refl 21814
law 21817
subst 21816 365 8440 21733 21818
+ 237 21749
+ 21528 663
= 21820 21821
+ 362 11
+ 8 658
= 21823 21824
all 21825
spec 37 128 700
spec 21826 21526 21827
spec 21822 113 21828
subst 21813 21814 21795 21819 21829
refl 21809
law 21831
subst 21812 21808 21795 21830 21832
+ 21791 0
+ 21712 663
= 21834 21835
+ 21799 8
+ 21837 0
= 21838 21800
all 21839
spec 26 21513 700
spec 21840 128 21841
spec 21836 21789 21842
subst 21794 21809 21796 21833 21843
subst 21794 21796 21708 21807 21844
+ 21788 370
+ 21791 21687
= 21847 21834
= 21687 21645
refl 370
law 21850
subst 21849 369 21526 21565 21851
refl 21846
law 21853
subst 21848 370 21789 21852 21854
+ 0 21687
= 21688 21856
= 21686 21730
refl 368
law 21859
subst 21858 367 21513 21754 21860
refl 371
law 21862
subst 21857 368 21788 21861 21863
subst 21689 21846 21790 21855 21864
subst 21689 21790 21708 21845 21865
subst 21689 21708 21691 21787 21866
subst 21689 21691 372 21706 21867
intro 21868
intro 21869
gen 21870
gen 21871
gen 21872
gen 21873
gen 21874
gen 21875
gen 21876
mp 382 21685 21877
intro 21878
+ 826 8
= 0 21880
= 21880 0
= 21880 16
refl 356
law 21884
subst 21883 355 1 4275 21885
subst 21882 5 0 20748 21886
subst 21881 356 0 21887 21885
subst 281 0 356 21888 700
intro 21889
gen 21890
gen 21891
gen 21892
mp 361 21879 21893
intro 21894
spec 17 57 20476
= 0 13380
= 13380 0
s 2
= 13904 185
refl 21899
law 21901
subst 21900 2 0 1259 21902
addS 0 1
law 21904
subst 21898 21899 185 21903 21905
refl 14379
law 21907
subst 21897 14379 185 21906 21908
subst 970 14379 221 21896 21909
gen 21910
mp 354 21895 21911
intro 21912
= 365 0
= 8418 28
refl 8357
law 21916
subst 21915 20 0 700 21917
+ 0 113
= 365 21919
refl 345
law 21921
subst 21920 113 8 700 21922
subst 21914 8357 11 21918 21923
intro 21924
intro 21925
gen 21926
gen 21927
gen 21928
gen 21929
mp 352 21913 21930
intro 21931
imp 196 95
spec 233 0 700
spec 232 8 21934
mp 21933 21935 700
mp 178 700 21936
intro 21937
dne 21938
intro 21939
gen 21940
gen 21941
mp 344 21932 21942
intro 21943
imp 9679 307
imp 21945 95
= 113 20
imp 21947 95
imp 105 21948
+ 274 113
= 21950 237
imp 21951 95
imp 9690 21952
imp 21953 95
= 554 362
imp 21955 95
all 21956
imp 21957 95
+ 20578 128
= 21959 362
imp 21960 95
imp 21958 21961
imp 21962 95
imp 646 95
imp 40 21964
imp 21965 95
imp 20825 21966
imp 21963 21967
= 14108 546
imp 21969 95
all 21970
imp 21971 95
* 362 113
+ 21973 237
= 21974 546
imp 21975 95
imp 21972 21976
imp 21977 95
imp 1934 95
imp 280 21979
imp 21980 95
imp 20849 21981
imp 21978 21982
all 21983
* 546 128
+ 21985 20
= 21986 538
imp 21987 95
imp 20859 21988
imp 21989 95
imp 20875 20827
imp 21990 21991
all 21992
all 21993
spec 20906 8 20922
spec 21994 113 21995
spec 21984 0 21996
spec 21968 20 21997
mp 21954 21998 700
mp 20793 21999 700
mp 21947 700 700
intro 22001
intro 22002
mp 21949 22000 22003
intro 22004
dne 22005
intro 22006
mp 20793 22007 20939
mp 21947 700 22008
intro 22009
gen 22010
mp 20787 700 22011
intro 22012
dne 22013
intro 22014
mp 20788 22015 20953
intro 22016
mp 20400 22017 20961
intro 22018
= 1 113
imp 22020 95
= 5 128
imp 22022 95
all 22023
imp 22024 95
spec 20720 113 20721
spec 103 113 700
mp 22025 22026 22027
subst 183 1 113 700 1860
mp 587 700 22029
intro 22030
mp 22021 22028 22031
mp 20396 20974 22032
mp 20791 22019 22033
intro 22034
mp 9679 700 700
mp 306 22036 700
intro 22037
mp 21946 22035 22038
mp 40 700 22039
intro 22040
gen 22041
mp 308 700 22042
intro 22043
dne 22044
intro 22045
mp 309 700 700
intro 22047
intro 22048
mp 311 700 22049
intro 22050
dne 22051
mp 309 22046 22052
intro 22053
mp 303 700 700
intro 22055
intro 22056
mp 311 700 22057
intro 22058
dne 22059
mp 303 22054 22060
intro 22061
mp 313 700 700
intro 22063
intro 22064
mp 315 700 22065
intro 22066
dne 22067
mp 299 22068 20727
mp 312 22062 22069
mp 105 700 22070
intro 22071
subst 20483 0 113 20747 20492
mp 295 700 700
intro 22074
intro 22075
mp 315 700 22076
intro 22077
dne 22078
mp 293 22079 700
subst 281 113 0 22073 22080
mp 105 700 22081
intro 22082
mp 20679 22072 22083
intro 22084
dne 22085
intro 22086
intro 22087
gen 22088
gen 22089
gen 22090
gen 22091
mp 340 21944 22092
intro 22093
= 237 185
imp 22095 95
all 22096
spec 226 128 700
imp 7539 225
imp 21400 22099
spec 13626 160 13627
spec 22100 128 22101
spec 21109 20 21110
mp 20717 22103 20494
mp 13621 22102 22104
intro 20937
intro 22106
mp 268 700 22107
intro 22108
dne 22109
mp 263 22105 22110
mp 7314 22098 22111
= 128 20
imp 280 95
imp 22113 22114
imp 22115 95
= 236 9
imp 22117 95
all 22118
imp 22119 95
* 185 128
+ 22121 113
= 22122 362
imp 22123 95
imp 22120 22124
imp 22125 95
* 185 20
+ 22127 8
= 22128 362
imp 22129 95
imp 165 22130
imp 22131 95
= 114 237
imp 22133 95
all 22134
imp 22135 95
= 11 362
imp 22137 95
all 22138
imp 22139 95
imp 22140 1934
imp 8094 22141
spec 206 128 700
spec 22142 20 22143
= 259 160
imp 22145 95
all 22146
imp 22147 95
* 9 113
+ 22149 20
= 22150 546
+ 64 128
= 22152 546
imp 22153 2033
imp 22151 22154
imp 22148 22155
= 236 258
imp 22157 95
all 22158
imp 22159 95
* 160 8
+ 22161 113
= 22162 538
+ 21156 237
= 22164 538
imp 22165 196
imp 22163 22166
imp 22160 22167
all 22168
= 554 235
imp 22170 95
all 22171
imp 22172 95
+ 21173 128
= 22174 565
+ 416 20
= 22176 565
imp 22177 196
imp 22175 22178
imp 22173 22179
all 22180
all 22181
= 244 533
= 247 533
imp 22184 196
imp 22183 22185
imp 242 22186
all 22187
all 22188
all 22189
= 244 1942
= 247 1942
imp 22192 196
imp 22191 22193
imp 242 22194
all 22195
all 22196
all 22197
all 22198
spec 256 362 700
spec 22199 0 22200
spec 22190 8 22201
spec 22182 113 22202
spec 22169 20 22203
spec 22156 128 22204
mp 165 22205 700
mp 22129 22206 700
mp 22123 22207 700
mp 13311 22144 22208
= 554 160
imp 22210 95
all 22211
imp 22212 95
* 9 237
+ 22214 128
= 22215 546
+ 64 20
= 22217 546
imp 22218 22140
imp 22216 22219
imp 22213 22220
= 14108 258
imp 22222 95
all 22223
imp 22224 95
+ 22161 237
= 22226 538
+ 21156 113
= 22228 538
imp 22229 196
imp 22227 22230
imp 22225 22231
all 22232
= 548 235
imp 22234 95
all 22235
imp 22236 95
+ 21173 362
= 22238 565
imp 22239 22178
imp 22237 22240
all 22241
all 22242
spec 22190 113 22201
spec 22243 8 22244
spec 22233 128 22245
spec 22221 20 22246
mp 22120 22247 700
mp 22123 22248 700
mp 22129 22249 700
mp 22136 22209 22250
mp 22113 700 22251
+ 22121 8
= 22122 22253
= 21645 45
imp 22255 22113
= 21730 16
imp 22257 7131
all 22258
spec 49 113 700
spec 22259 8 22260
spec 22256 22121 22261
= 22215 0
= 22150 22217
subst 7512 128 20 22251 7514
refl 22128
law 22266
subst 22264 20 128 22265 22267
= 0 22150
subst 22269 22128 362 700 22267
subst 3890 22128 22253 22268 22270
subst 22263 362 22253 22271 700
mp 22254 22262 22272
mp 280 22252 22273
intro 22274
intro 22275
mp 22129 700 700
intro 22277
intro 22278
mp 22131 700 22279
intro 22280
dne 22281
mp 22129 22276 22282
intro 22283
mp 165 700 700
intro 22285
intro 22286
mp 22131 700 22287
intro 22288
dne 22289
mp 165 22284 22290
intro 22291
+ 20646 20
= 22293 546
imp 22294 95
imp 1526 22295
imp 22296 95
subst 22297 237 185 700 700
mp 22132 22292 22298
intro 22299
mp 22123 700 700
intro 22301
intro 22302
mp 22125 700 22303
intro 22304
dne 22305
mp 22123 22300 22306
intro 22307
mp 22120 700 700
intro 22309
intro 22310
mp 22125 700 22311
intro 22312
dne 22313
mp 22120 22308 22314
intro 22315
= 554 8
imp 22317 95
all 22318
imp 22319 95
+ 21526 128
= 22321 546
imp 22322 95
imp 22320 22323
imp 22324 95
subst 22325 237 185 700 700
mp 22126 22316 22326
mp 22116 700 22327
intro 22328
gen 22329
mp 22097 22112 22330
intro 22331
dne 22332
intro 22333
intro 22334
gen 22335
gen 22336
gen 22337
gen 22338
gen 22339
gen 22340
mp 292 22094 22341
intro 22342
* 238 20
+ 22344 128
s 22345
+ 22346 0
= 22347 22345
imp 22348 95
all 22349
imp 22350 95
spec 173 244 700
* 238 8
+ 22353 113
+ 22354 0
= 22355 22345
imp 22356 95
all 22357
imp 22358 95
= 22347 22354
imp 22360 95
all 22361
imp 22362 95
* 14107 113
+ 22364 237
s 22365
+ 22366 0
* 14107 20
+ 22368 128
= 22367 22369
imp 22370 95
all 22371
imp 22372 95
+ 22369 0
= 22374 8
imp 22375 95
all 22376
imp 22377 95
= 22367 8
imp 22379 95
all 22380
imp 22381 95
imp 22378 22382
imp 22373 22383
* 547 128
+ 22385 362
s 22386
+ 22387 0
= 22388 20
imp 22389 95
all 22390
imp 22391 95
= 22388 8
imp 22393 95
all 22394
imp 22395 95
imp 109 22396
imp 22392 22397
all 22398
s 244
spec 126 22400 700
spec 22399 247 22401
spec 22384 244 22402
+ 22344 238
+ 22404 0
= 22405 22354
imp 22406 95
all 22407
imp 22408 95
= 22347 22404
imp 22410 95
all 22411
imp 22412 95
+ 22364 14107
= 22367 22414
imp 22415 95
all 22416
imp 22417 95
+ 22414 0
= 22419 8
imp 22420 95
all 22421
imp 22422 95
imp 22423 22382
imp 22418 22424
spec 22399 21420 22401
spec 22425 247 22426
+ 22344 235
+ 22428 0
= 22429 22404
imp 22430 95
all 22431
imp 22432 95
= 22347 22428
imp 22434 95
all 22435
imp 22436 95
+ 22364 238
= 22367 22438
imp 22439 95
all 22440
imp 22441 95
+ 22438 0
= 22443 8
imp 22444 95
all 22445
imp 22446 95
imp 22447 22382
imp 22442 22448
+ 243 258
spec 22399 22450 22401
spec 22449 21420 22451
= 22400 22450
= 22346 0
imp 22454 22382
spec 111 22400 700
spec 22455 22450 22456
= 0 22428
addS 243 113
law 22459
refl 22450
law 22461
subst 22458 22450 22400 22460 22462
mp 22453 22457 22463
mp 22437 22452 22464
+ 22344 0
= 22466 22344
imp 22467 95
all 22468
imp 22469 95
+ 22364 0
= 22471 22364
imp 22472 95
all 22473
imp 22474 95
+ 22364 8
= 22443 22476
imp 22477 95
all 22478
imp 22479 95
imp 22320 22480
imp 22475 22481
+ 22385 0
= 22483 22385
imp 22484 95
all 22485
imp 22486 95
+ 22385 20
+ 22488 0
+ 22385 8
= 22489 22490
imp 22491 95
all 22492
imp 22493 95
imp 109 22494
imp 22487 22495
all 22496
* 539 237
+ 22498 0
= 22499 113
imp 22500 95
all 22501
imp 22502 95
+ 22498 20
+ 22504 0
= 22505 136
imp 22506 95
all 22507
imp 22508 95
imp 109 22509
imp 22503 22510
all 22511
all 22512
spec 145 243 700
spec 22513 243 22514
spec 22497 258 22515
spec 22482 235 22516
spec 98 243 700
mp 22470 22517 22518
mp 242 22519 700
mp 22433 22465 22520
mp 22413 22427 22521
+ 22353 0
= 22523 22354
imp 22524 95
all 22525
imp 22526 95
= 22405 22353
imp 22528 95
all 22529
imp 22530 95
= 22419 22368
imp 22532 95
all 22533
imp 22534 95
+ 22368 0
= 22536 8
imp 22537 95
all 22538
imp 22539 95
imp 22540 22423
imp 22535 22541
+ 22385 547
+ 22543 0
= 22544 20
imp 22545 95
all 22546
imp 22547 95
= 22544 8
imp 22549 95
all 22550
imp 22551 95
imp 109 22552
imp 22548 22553
all 22554
spec 126 21420 700
spec 22555 246 22556
spec 22542 247 22557
* 238 160
+ 22559 0
= 22560 22353
imp 22561 95
all 22562
imp 22563 95
= 22405 22559
imp 22565 95
all 22566
imp 22567 95
* 14107 258
= 22419 22569
imp 22570 95
all 22571
imp 22572 95
+ 22569 0
= 22574 8
imp 22575 95
all 22576
imp 22577 95
imp 22578 22423
imp 22573 22579
spec 22555 21416 22556
spec 22580 246 22581
= 21420 21416
= 22404 0
imp 22584 22423
spec 111 21420 700
spec 22585 21416 22586
= 0 22559
mulS 235 8
law 22589
refl 21416
law 22591
subst 22588 21416 21420 22590 22592
mp 22583 22587 22593
mp 22568 22582 22594
= 554 238
imp 22596 95
all 22597
imp 22598 95
= 14108 14107
imp 22600 95
all 22601
imp 22602 95
* 14107 8
= 22574 22604
imp 22605 95
all 22606
imp 22607 95
imp 1526 22608
imp 22603 22609
= 548 547
imp 22611 95
all 22612
imp 22613 95
* 547 20
+ 22615 0
* 547 8
= 22616 22617
imp 22618 95
all 22619
imp 22620 95
imp 109 22621
imp 22614 22622
all 22623
= 540 113
imp 22625 95
all 22626
imp 22627 95
* 539 20
+ 22629 0
= 22630 149
imp 22631 95
all 22632
imp 22633 95
imp 109 22634
imp 22628 22635
all 22636
all 22637
spec 158 235 700
spec 22638 235 22639
spec 22624 9 22640
spec 22610 0 22641
spec 98 235 700
mp 22599 22642 22643
mp 178 22644 700
mp 22564 22595 22645
mp 22531 22558 22646
= 247 247
spec 22525 20 700
refl 247
law 22650
mp 22648 22649 22651
intro 22652
mp 22527 22647 22653
mp 22409 22522 22654
mp 22363 22403 22655
= 247 244
= 22354 0
imp 22658 22378
spec 111 247 700
spec 22659 244 22660
= 0 22345
refl 244
law 22663
subst 22662 244 237 700 22664
subst 22658 237 244 22665 700
mp 22657 22661 22666
mp 22359 22656 22667
mp 22351 22352 22668
intro 22669
mp 178 22670 21936
intro 22671
dne 22672
intro 22673
intro 22674
intro 22675
gen 22676
gen 22677
gen 22678
gen 22679
gen 22680
gen 22681
mp 257 22343 22682
intro 22683
imp 20483 95
spec 202 0 700
spec 201 8 22686
imp 9741 510
spec 198 8 700
spec 22688 0 22689
mp 192 22690 700
mp 196 22687 22691
spec 18128 0 18129
subst 20483 0 8 700 20492
mp 105 22693 22694
mp 109 700 22695
intro 22696
mp 22685 22692 22697
intro 22698
gen 22699
gen 22700
mp 234 22684 22701
intro 22702
spec 190 0 700
mp 184 22704 21091
intro 22705
gen 22706
mp 227 22703 22707
intro 22708
mp 211 20470 700
intro 22710
intro 22711
gen 22712
gen 22713
gen 22714
mp 220 22709 22715
intro 22716
= 161 20
imp 22718 95
all 22719
imp 22720 95
spec 173 8 700
imp 109 1526
imp 7534 22723
= 236 20
imp 22725 95
all 22726
imp 22727 95
imp 109 7539
imp 22728 22729
all 22730
spec 126 9 700
spec 22731 0 22732
spec 22724 8 22733
imp 282 1526
imp 122 22735
spec 202 8 700
spec 22736 0 22737
mp 109 22738 700
mp 179 22739 700
mp 178 22734 22740
mp 196 22741 700
mp 22721 22722 22742
intro 22743
dne 22744
intro 22745
intro 22746
gen 22747
gen 22748
mp 207 22717 22749
intro 22750
mp 184 22704 700
spec 10289 0 700
+ 235 8
= 22754 0
= 0 134
refl 136
law 22757
subst 22756 136 20 700 22758
subst 317 20 136 22759 8291
= 22754 129
+ 57 21919
+ 113 185
+ 128 9
= 0 22764
= 22764 0
+ 113 221
+ 128 742
= 22768 0
+ 57 114
+ 57 9680
= 22771 221
= 129 21645
spec 18 113 700
spec 22773 0 22774
refl 22770
law 22776
subst 22772 114 21919 22775 22777
+ 128 221
+ 57 129
= 22779 22780
+ 237 11
+ 8 663
= 22782 22783
all 22784
spec 37 113 700
spec 22785 57 22786
spec 22781 0 22787
subst 22769 22770 22762 22778 22788
= 22764 129
refl 22763
law 22791
subst 22790 185 221 21910 22792
subst 22766 22767 22762 22789 22793
subst 22765 22763 22762 22794 22792
+ 772 8
= 22796 0
= 18053 22780
+ 742 0
= 22799 11788
all 22800
spec 26 57 700
spec 22801 113 22802
spec 22798 0 22803
subst 22797 22770 22762 22778 22804
= 22754 16
spec 22773 57 22774
= 0 13411
= 13411 0
= 13890 185
refl 13872
law 22811
subst 22810 4319 113 4321 22812
addS 113 1
law 22814
subst 22809 13872 258 22813 22815
refl 13392
law 22817
subst 22808 13392 258 22816 22818
subst 7710 13392 579 22807 22819
refl 259
law 22821
subst 22806 258 579 22820 22822
subst 22755 8208 22762 22805 22823
subst 22755 22762 22763 22795 22824
subst 22761 185 8 21151 22825
subst 22755 136 20 22760 22826
mp 7531 22753 22827
intro 22828
mp 10291 700 22829
intro 22830
gen 22831
mp 188 22752 22832
intro 22833
dne 22834
mp 7534 700 22835
intro 22836
= 113 114
= 0 4319
refl 5023
law 22840
subst 22839 5023 20 5025 22841
subst 22838 1 0 21089 22842
subst 1100 28 8 700 22843
mp 40 700 22844
intro 22845
dne 22846
mp 7534 700 22847
intro 22848
mp 184 22837 22849
intro 22850
dne 22851
mp 7534 700 22852
intro 22853
gen 22854
mp 108 700 22855
intro 22856
dne 22857
intro 22858
intro 22859
gen 22860
gen 22861
mp 203 22751 22862
intro 22863
= 11 160
imp 22865 95
all 22866
imp 22867 95
imp 341 22868
all 22869
imp 198 22870
all 22871
imp 103 95
imp 22873 711
all 22874
ind 198
mp 103 700 21024
intro 22877
dne 22878
intro 22879
gen 22880
mp 22875 22876 22881
= 28 258
imp 22883 95
all 22884
imp 22885 95
= 11 235
imp 22887 95
all 22888
imp 22889 95
spec 167 0 700
spec 166 20 22891
spec 20471 0 700
imp 2029 22120
spec 167 20 700
spec 22894 0 22895
mp 122 22896 700
subst 7539 185 8 21151 22897
mp 7534 700 22898
intro 22899
mp 9741 22893 22900
mp 510 22892 22901
subst 22890 185 8 21151 22902
mp 22886 700 22903
intro 22904
gen 22905
mp 188 22752 22906
intro 22907
dne 22908
mp 22868 700 22909
intro 22910
= 11 258
imp 22912 95
all 22913
imp 22914 95
spec 103 9 700
subst 22915 1 0 21089 22916
mp 22868 700 22917
intro 22918
mp 184 22911 22919
intro 22920
dne 22921
intro 22922
gen 22923
intro 22924
gen 22925
mp 22872 22882 22926
mp 199 22864 22927
intro 22928
= 185 1
imp 22930 95
= 9 185
imp 22932 95
all 22933
imp 22934 95
imp 22931 22935
imp 190 22936
all 22937
imp 1854 95
= 1 185
imp 22940 95
all 22941
imp 22942 95
imp 22939 22943
ind 190
mp 1854 700 1860
intro 22946
dne 22947
intro 22948
mp 22944 22945 22949
= 185 185
spec 22933 0 700
mp 22951 22952 19196
intro 22953
intro 22954
intro 22955
gen 22956
mp 22938 22950 22957
mp 191 22929 22958
intro 22959
mp 178 22734 700
spec 110 8 8288
subst 494 8 0 700 21150
mp 20483 22962 22963
mp 196 22961 22964
mp 22721 22722 22965
intro 22966
intro 22967
gen 22968
gen 22969
mp 182 22960 22970
intro 22971
nz 0
law 22973
+ 8 185
= 22975 1146
= 1581 2
= 9 1
imp 22977 22978
+ 0 160
= 22980 16
imp 22981 9968
all 22982
spec 49 185 700
spec 22983 1 22984
spec 22979 8 22985
+ 20 9
= 22987 0
= 0 5023
refl 1146
law 22990
subst 22989 1146 8 1148 22991
subst 8654 8 1146 22992 700
= 0 8407
+ 735 8
= 22995 0
= 11779 221
spec 20655 0 20656
refl 11788
law 22999
subst 22997 11 16 22998 23000
+ 57 28
= 8195 23002
spec 22801 8 22802
spec 23003 0 23004
subst 22996 11788 20143 23001 23005
= 8407 16
spec 20655 57 20656
= 0 13373
= 13855 185
refl 13904
law 23011
subst 23010 1146 8 1148 23012
addS 8 1
law 23014
subst 13502 13904 9 23013 23015
refl 13380
law 23017
subst 23009 13380 9 23016 23018
subst 976 13380 742 23008 23019
refl 10
law 23021
subst 23007 9 742 23020 23022
subst 8654 22799 20143 23006 23023
subst 22994 10 20143 23024 23022
+ 8 221
+ 20 742
= 23027 0
+ 20 221
= 23029 23002
+ 113 11
+ 8 114
= 23031 23032
all 23033
spec 37 8 700
spec 23034 57 23035
spec 23030 0 23036
subst 23028 11788 20143 23001 23037
= 22987 28
refl 22975
law 23040
subst 23039 185 221 21910 23041
subst 22988 23026 20143 23038 23042
subst 22988 20143 10 23025 23043
subst 22988 10 1146 22993 23044
mp 22976 22986 23045
mp 22930 22974 23046
mp 95 700 23047
intro 23048
gen 23049
mp 171 700 23050
intro 23051
dne 23052
intro 23053
gen 23054
mp 174 22972 23055
intro 23056
spec 22146 0 700
+ 258 8
= 23059 185
= 0 136
refl 28
law 23062
subst 23061 28 8 700 23063
subst 494 8 28 23064 21150
= 23059 0
s 28
s 136
= 0 23068
= 23068 0
+ 45 57
= 11841 0
+ 0 735
= 23026 11788
spec 37 0 700
spec 36 57 23075
spec 23074 20 23076
+ 0 13373
+ 8 13392
= 23079 11
= 114 21919
spec 18 20 700
spec 23081 57 23082
refl 23078
law 23084
subst 23080 13373 735 23083 23085
+ 11737 0
= 23087 23032
spec 26 0 700
spec 25 20 23089
spec 23088 57 23090
subst 23072 23078 23073 23086 23091
subst 23072 23073 12270 23077 23092
= 0 11841
+ 45 1
s 23095
+ 11737 1
s 23097
= 23098 185
add0 45
law 23100
refl 23096
law 23102
subst 23099 23095 45 23101 23103
addS 45 1
law 23105
subst 23072 23096 11842 23104 23106
refl 23071
law 23108
subst 23094 23071 11842 23107 23109
= 23068 185
spec 23081 0 23082
refl 23067
law 23113
subst 23111 28 45 23112 23114
subst 23070 11842 23071 23110 23115
subst 23070 23071 12270 23093 23116
subst 23069 23067 12270 23117 23114
+ 579 8
= 23119 0
+ 57 136
= 23121 221
refl 23002
law 23123
subst 23122 28 45 23112 23124
= 8208 22770
spec 22801 20 22802
spec 23126 0 23127
subst 23120 23002 12270 23125 23128
= 23059 16
= 0 13392
= 13872 185
refl 13855
law 23133
subst 23132 5023 20 5025 23134
addS 20 1
law 23136
subst 13506 13855 160 23135 23137
refl 13373
law 23139
subst 23131 13373 160 23138 23140
subst 1671 13373 735 23083 23141
refl 161
law 23143
subst 23130 160 735 23142 23144
subst 23066 8195 12270 23129 23145
subst 23066 12270 23067 23118 23146
subst 23060 28 8 23065 23147
mp 162 23058 23148
intro 23149
mp 22148 700 23150
intro 23151
gen 23152
mp 108 700 23153
intro 23154
dne 23155
intro 23156
gen 23157
gen 23158
mp 168 23057 23159
intro 23160
+ 393 0
= 23162 147
imp 23163 95
all 23164
imp 23165 95
+ 21487 0
= 23167 393
imp 23168 95
all 23169
imp 23170 95
* 8 113
+ 23172 395
+ 393 23173
= 23174 147
spec 23169 23173 700
* 20 128
+ 23177 70
+ 21487 23178
= 23179 20646
= 0 7136
refl 9691
law 23182
subst 23181 9691 128 700 23183
subst 7512 128 9691 23184 7514
* 7136 8
+ 23177 23186
+ 21487 23187
* 7136 0
= 23188 23189
subst 15694 114 20 700 15696
subst 317 20 114 23191 8291
= 23188 0
+ 23172 21504
+ 21526 23194
+ 70 23195
* 9691 114
* 7136 9680
= 0 23198
= 23198 0
+ 8 237
* 23201 21919
+ 20 362
+ 8 128
* 23203 23204
= 23205 0
+ 70 23172
+ 21526 21504
+ 23207 23208
+ 21667 23177
* 128 362
+ 21528 23211
+ 23210 23212
= 23213 0
+ 23172 23208
+ 70 23215
+ 23177 23212
+ 21667 23217
+ 21667 0
= 23218 23219
+ 23177 21749
+ 23177 0
+ 21528 23222
= 23221 23223
+ 21504 11
+ 21504 0
+ 8 23226
= 23225 23227
all 23228
spec 37 23172 700
spec 23229 21526 23230
spec 23224 21504 23231
refl 23216
law 23233
subst 23220 23215 23195 23232 23234
+ 23210 0
+ 21667 23222
= 23236 23237
+ 21668 8
+ 23239 0
+ 21668 11
= 23240 23241
all 23242
spec 26 70 700
spec 23243 23172 23244
spec 23238 23208 23245
subst 23214 23216 23196 23235 23246
* 8 21919
* 237 21919
+ 23248 23249
* 20 23204
* 362 23204
+ 23251 23252
= 23253 0
+ 23207 23249
+ 23210 23252
= 23256 23236
= 23252 0
+ 369 393
+ 20844 21487
= 23260 0
+ 21526 393
+ 21528 21487
= 23263 21749
refl 23262
law 23265
subst 23264 393 21504 21516 23266
= 23260 21520
refl 23259
law 23269
subst 23268 369 21526 21565 23270
subst 23261 23262 23208 23267 23271
* 362 11
+ 20844 367
= 23273 23274
spec 21639 0 21640
spec 23275 113 23276
subst 23258 23259 23208 23272 23277
refl 23255
law 23279
subst 23257 23249 23208 23278 23280
+ 0 23252
= 23253 23282
= 23251 0
+ 65 23172
+ 75 23177
+ 0 23177
= 23286 23287
spec 18942 0 18943
refl 23285
law 23290
subst 23288 65 70 23289 23291
* 113 11
+ 149 304
= 23293 23294
all 23295
spec 80 8 700
spec 23296 0 23297
spec 78 113 23298
subst 23284 23285 23207 23292 23299
refl 23250
law 23301
subst 23283 23248 23207 23300 23302
subst 23254 23255 23209 23281 23303
* 23203 0
+ 76 367
= 23305 23306
* 136 0
+ 304 65
= 23308 23309
all 23310
spec 86 8 700
spec 23311 237 23312
spec 23307 21919 23313
subst 23206 23250 23209 23304 23314
subst 23206 23209 23196 23247 23315
* 23201 114
* 23203 9680
= 23318 23305
refl 23317
law 23320
subst 23319 114 21919 22775 23321
* 0 9680
= 23198 23323
+ 0 362
= 658 23325
spec 18 237 700
spec 23326 8 23327
refl 23197
law 23329
subst 23324 9691 23201 23328 23330
subst 23200 23317 23202 23322 23331
subst 23200 23202 23196 23316 23332
subst 23199 23197 23196 23333 23330
+ 21526 23172
+ 70 23335
+ 21504 23336
+ 21528 23177
+ 21667 23338
+ 23211 23339
= 23340 0
+ 21504 23335
+ 70 23342
+ 23211 23338
+ 21667 23344
= 23345 23219
= 23344 0
+ 21504 23172
+ 21526 23348
+ 23211 23177
+ 21528 23350
= 23351 21749
+ 23211 0
+ 0 23211
= 23353 23354
spec 18 21504 700
spec 23355 23172 23356
refl 23349
law 23358
subst 23352 23348 23194 23357 23359
+ 23211 21749
+ 21528 23353
= 23361 23362
* 237 546
+ 23364 11
+ 23364 0
+ 8 23366
= 23365 23367
all 23368
spec 37 21504 700
spec 23369 21526 23370
spec 23363 23172 23371
subst 23347 23349 23195 23360 23372
refl 23343
law 23374
subst 23346 23342 23195 23373 23375
+ 23211 23219
+ 21667 23353
= 23377 23378
spec 23369 70 23370
spec 23379 23335 23380
subst 23341 23343 23196 23376 23381
* 9691 0
+ 23172 23383
+ 21504 23384
+ 23211 23187
= 23386 23353
= 23187 0
+ 70 21526
+ 23172 23389
+ 21667 21528
+ 23177 23391
= 23392 0
+ 23172 21526
+ 70 23394
+ 23177 21528
+ 21667 23396
= 23397 23219
= 23222 23287
spec 18 23172 700
spec 23399 21526 23400
refl 23395
law 23402
subst 23398 23394 23335 23401 23403
+ 23177 23219
= 23405 23237
spec 23229 70 23230
spec 23406 21526 23407
subst 23393 23395 23336 23404 23408
= 23187 23222
= 23186 0
* 23201 0
* 23203 8
= 23413 0
+ 65 369
+ 75 20844
= 23416 0
+ 70 369
+ 21667 20844
= 23419 23219
refl 23418
law 23421
subst 23420 369 21526 21565 23422
+ 0 20844
= 23416 23424
refl 23415
law 23426
subst 23425 65 70 23289 23427
subst 23417 23418 23389 23423 23428
spec 23307 0 23313
subst 23414 23415 23389 23429 23430
= 23186 70
refl 23383
law 23433
subst 23432 9691 23201 23328 23434
subst 23411 23412 23389 23431 23435
refl 23384
law 23437
subst 23410 23383 23389 23436 23438
subst 23388 23390 23336 23409 23439
refl 23385
law 23441
subst 23387 23384 23336 23440 23442
+ 0 23187
= 23188 23444
+ 393 23384
refl 23446
law 23447
subst 23445 393 21504 21516 23448
subst 23193 23385 23337 23443 23449
subst 23193 23337 23196 23382 23450
subst 23193 23196 23197 23334 23451
subst 23190 114 20 23192 23452
subst 23180 9691 128 23185 23453
mp 23175 23176 23454
intro 23455
mp 23171 700 23456
intro 23457
gen 23458
mp 117 700 23459
intro 23460
dne 23461
mp 23166 700 23462
intro 23463
gen 23464
mp 132 700 23465
intro 23466
dne 23467
intro 23468
intro 23469
gen 23470
gen 23471
gen 23472
gen 23473
mp 159 23161 23474
intro 23475
+ 237 113
+ 23477 0
= 23478 134
imp 23479 95
all 23480
imp 23481 95
+ 362 128
+ 23483 0
= 23484 23477
imp 23485 95
all 23486
imp 23487 95
+ 23477 11
= 23489 134
spec 23486 11 700
+ 23483 21
= 23492 21919
+ 7136 0
= 23492 23494
= 23492 0
+ 8 2005
+ 0 23497
+ 9691 114
+ 7136 9680
= 0 23500
= 23500 0
+ 23201 21919
+ 23203 23204
= 23504 0
+ 0 2005
+ 8 23506
spec 23034 0 23035
spec 35 2005 23508
+ 237 21919
+ 8 23510
+ 362 23204
+ 20 23512
= 23513 28
= 23512 0
+ 0 23477
+ 8 23483
= 23517 11
spec 23326 113 23327
refl 23516
law 23520
subst 23518 23477 2005 23519 23521
+ 546 11
+ 8 560
= 23523 23524
all 23525
spec 37 237 700
spec 23526 0 23527
spec 21825 113 23528
subst 23515 23516 23506 23522 23529
refl 23511
law 23531
subst 23514 23510 23506 23530 23532
+ 23203 0
+ 20 658
= 23534 23535
+ 136 0
= 23537 23031
all 23538
spec 26 8 700
spec 23539 237 23540
spec 23536 21919 23541
subst 23505 23511 23507 23533 23542
subst 23505 23507 23498 23509 23543
+ 23201 114
+ 23203 9680
= 23546 23534
refl 23545
law 23548
subst 23547 114 21919 22775 23549
+ 0 9680
= 23500 23551
refl 23499
law 23553
subst 23552 9691 23201 23328 23554
subst 23502 23545 23503 23550 23555
subst 23502 23503 23498 23544 23556
subst 23501 23499 23498 23557 23554
+ 2005 16
+ 2041 8357
= 23560 0
+ 0 23201
+ 113 23562
+ 8 23203
+ 128 23564
= 23565 0
+ 113 23201
+ 0 23567
+ 128 23203
+ 8 23569
= 23570 11
+ 128 28
+ 20 129
= 23572 23573
spec 22785 8 22786
spec 23574 237 23575
refl 23568
law 23577
subst 23571 23567 23497 23576 23578
+ 128 11
+ 8 129
= 23580 23581
spec 22785 0 22786
spec 23582 23201 23583
subst 23566 23568 23498 23579 23584
+ 237 16
+ 113 23586
+ 362 8357
+ 128 23588
= 23589 129
= 23588 0
+ 0 9691
+ 8 7136
= 23593 11
refl 23592
law 23595
subst 23594 9691 23201 23328 23596
spec 21825 8 23528
subst 23591 23592 23562 23597 23598
refl 23587
law 23600
subst 23590 23586 23562 23599 23601
+ 128 658
= 8135 23603
+ 9691 0
= 23605 22782
all 23606
spec 26 113 700
spec 23607 237 23608
spec 23604 16 23609
subst 23561 23587 23563 23602 23610
subst 23561 23563 23498 23585 23611
+ 2005 11
+ 2041 21
= 23614 8135
refl 23613
law 23616
subst 23615 11 16 22998 23617
+ 0 21
= 23492 23619
refl 23489
law 23621
subst 23620 23477 2005 23519 23622
subst 23496 23613 23559 23618 23623
subst 23496 23559 23498 23612 23624
subst 23496 23498 23499 23558 23625
subst 23495 114 20 23192 23626
subst 23493 9691 128 23185 23627
mp 23490 23491 23628
intro 23629
mp 23488 700 23630
intro 23631
gen 23632
mp 117 700 23633
intro 23634
dne 23635
mp 23482 700 23636
intro 23637
gen 23638
mp 132 700 23639
intro 23640
dne 23641
intro 23642
intro 23643
gen 23644
gen 23645
gen 23646
gen 23647
mp 146 23476 23648
intro 23649
= 129 20
imp 23651 95
all 23652
imp 23653 95
= 23580 20
spec 13309 11 700
+ 237 21
= 23657 0
= 23657 16
= 0 9060
refl 9680
law 23661
subst 23660 9680 113 700 23662
refl 113
law 23664
subst 20557 113 9680 23663 23665
+ 0 23204
= 0 15646
= 15646 0
+ 23204 0
+ 20 237
+ 23671 8
= 23672 0
+ 8 21645
spec 35 128 23508
+ 20 9691
= 23676 28
spec 21731 0 21732
refl 23581
law 23679
subst 23677 129 21645 23678 23680
+ 23671 0
+ 20 663
= 23682 23683
spec 23539 128 23540
spec 23684 0 23685
subst 23673 23581 23674 23681 23686
subst 23673 23674 23667 23675 23687
= 15646 16
spec 21731 8 21732
refl 11636
law 23691
subst 23689 9680 23204 23690 23692
subst 23669 23670 23667 23688 23693
subst 23668 11636 23667 23694 23692
+ 128 16
+ 237 8357
= 23697 0
+ 8 9060
= 23699 11
refl 23551
law 23701
subst 23700 9680 23204 23690 23702
spec 21826 0 21827
spec 22784 8 23704
subst 23698 23551 23667 23703 23705
= 23657 663
refl 23580
law 23708
subst 23707 11 16 22998 23709
subst 23658 23696 23667 23706 23710
subst 23658 23667 11636 23695 23711
subst 23659 9680 113 23666 23712
subst 23658 114 20 23192 23713
mp 23655 23656 23714
intro 23715
mp 13311 700 23716
intro 23717
gen 23718
mp 117 700 23719
intro 23720
dne 23721
mp 23654 700 23722
intro 23723
gen 23724
mp 117 700 23725
intro 23726
dne 23727
intro 23728
intro 23729
gen 23730
gen 23731
gen 23732
mp 127 23650 23733
intro 23734
= 1146 0
spec 107 1 700
subst 13989 8 0 700 1148
mp 23736 23737 23738
intro 23739
intro 23740
gen 23741
gen 23742
mp 112 23735 23743
intro 23744
spec 101 0 700
mp 6 23746 20748
intro 23747
gen 23748
mp 104 23745 23749
intro 23750
spec 96 1 700
mp 3 23752 1259
intro 23753
gen 23754
mp 99 23751 23755
intro 23756
* 75 185
* 8 185
* 20 23759
= 23758 23760
imp 90 23761
all 23762
* 65 1
* 8 51
= 23764 23765
ind 90
* 75 1
= 23768 0
= 20439 76
= 0 20435
mul0 0
law 23772
refl 51
law 23774
subst 23771 51 1 23773 23775
refl 20435
law 23777
subst 23770 1 51 23776 23778
= 0 20439
subst 23780 20435 1 20444 23778
subst 1849 20435 23765 23779 23781
mul0 65
law 23783
subst 23769 1 23765 23782 23784
mp 23766 23767 23785
* 383 9
= 23787 0
+ 88 75
* 383 8
+ 23790 383
= 23791 0
+ 89 75
* 113 75
+ 23794 383
= 23795 0
+ 65 8
* 20 23797
+ 75 20
* 113 23799
= 23800 304
* 20 9
= 0 23802
mulS 8 0
law 23804
refl 23759
law 23806
subst 23803 23759 23797 23805 23807
refl 23798
law 23809
subst 23801 23797 23759 23808 23810
= 0 23800
* 113 430
+ 23794 304
= 23813 23814
* 128 11
+ 274 395
= 23816 23817
all 23818
spec 80 20 700
spec 23819 65 23820
spec 23815 8 23821
subst 23812 23798 23793 23822 23810
subst 23796 23798 23760 23811 23823
+ 0 383
= 23791 23825
refl 23789
law 23827
subst 23826 88 89 700 23828
subst 23792 23793 23760 23824 23829
mulS 75 0
law 23831
subst 23788 23789 23760 23830 23832
intro 23833
gen 23834
mp 23763 23786 23835
gen 23836
gen 23837
mp 93 23757 23838
intro 23839
* 345 8
= 23841 0
* 8 345
= 23843 0
+ 18941 70
+ 23172 21667
= 23846 0
+ 76 70
+ 149 21667
= 23849 20507
spec 72 0 700
spec 71 8 23851
refl 23848
law 23853
subst 23850 70 65 23852 23854
+ 0 21667
= 23846 23856
spec 71 20 23851
refl 23845
law 23859
subst 23857 18941 76 23858 23860
subst 23847 23848 83 23855 23861
* 8 114
+ 23172 65
= 23863 23864
spec 80 0 700
spec 79 20 23866
spec 23865 8 23867
subst 23844 23845 83 23862 23868
* 345 0
* 0 345
= 23870 23871
spec 72 21 700
spec 23872 0 23873
subst 23842 19493 83 23869 23874
gen 23875
gen 23876
gen 23877
mp 87 23840 23878
intro 23879
* 20 22975
* 20 185
+ 75 23882
= 23881 23883
imp 78 23884
all 23885
* 8 2
+ 65 20435
= 23887 23888
ind 78
* 20 1146
= 23891 0
= 75 0
+ 65 1
+ 75 1
= 23895 430
refl 23894
law 23897
subst 23896 1 20435 23781 23898
= 0 23895
add0 65
law 23901
subst 23900 23894 65 23902 23898
subst 23893 23894 23888 23899 23903
= 23891 76
refl 23887
law 23906
subst 23905 2 0 1259 23907
subst 23892 65 23888 23904 23908
mp 23889 23890 23909
* 113 22987
= 23911 0
* 20 12
* 113 13696
= 23914 0
+ 74 20
* 113 21
+ 23917 113
= 23918 0
+ 77 20
+ 383 149
+ 23921 113
= 23922 0
+ 76 20
+ 75 23924
+ 149 113
+ 383 23926
= 23927 450
* 113 9
= 0 23929
mulS 20 0
law 23931
refl 23882
law 23933
subst 23930 23882 23924 23932 23934
refl 23925
law 23936
subst 23928 23924 23882 23935 23937
+ 23921 0
+ 383 20507
= 23939 23940
+ 20806 0
+ 264 11
= 23942 23943
all 23944
spec 26 75 700
spec 23945 76 23946
spec 23941 20 23947
subst 23923 23925 23883 23938 23948
= 23918 21919
refl 23916
law 23951
subst 23950 74 77 700 23952
subst 23919 23920 23883 23949 23953
mulS 20 11
law 23955
subst 23915 23916 23883 23954 23956
= 23911 304
addS 8 0
law 23959
refl 23881
law 23961
subst 23958 22975 12 23960 23962
subst 23912 23913 23883 23957 23963
intro 23964
gen 23965
mp 23886 23910 23966
gen 23967
gen 23968
mp 81 23880 23969
intro 23970
* 185 8
= 23759 23972
imp 71 23973
all 23974
= 51 54
ind 71
= 20435 0
= 0 803
refl 54
law 23980
subst 23979 54 1 1160 23981
subst 23978 1 54 23982 23773
mp 23976 23977 23983
= 23802 0
= 23799 0
+ 70 8
* 9 20
= 0 23988
spec 68 0 700
spec 67 8 23990
refl 23972
law 23992
subst 23989 23972 23987 23991 23993
= 23799 45
refl 23797
law 23996
subst 23995 65 70 700 23997
subst 23986 23987 23972 23994 23998
subst 23985 23797 23972 23999 23805
intro 24000
gen 24001
mp 23975 23984 24002
gen 24003
mp 73 23971 24004
intro 24005
* 9 185
+ 23759 185
= 24007 24008
imp 67 24009
all 24010
+ 51 1
= 21291 24012
ind 67
= 21295 0
= 0 20436
add0 51
law 24017
refl 24012
law 24019
subst 24016 24012 51 24018 24020
subst 1849 51 24012 24021 23776
subst 24015 1 24012 24022 21299
mp 24013 24014 24023
* 160 9
= 24025 0
+ 22161 160
= 24027 0
+ 66 9
+ 75 8
+ 24030 160
= 24031 0
+ 66 8
s 24033
+ 24030 20
s 24035
= 24036 0
+ 23797 0
s 24038
+ 23799 8
s 24040
= 24041 0
+ 23797 185
+ 23799 9
= 24044 1581
refl 24043
law 24046
subst 24045 23797 23759 23808 24047
= 0 24044
addS 23797 0
law 24050
subst 24049 24043 24039 24051 24047
subst 24042 24043 24008 24048 24052
= 24036 185
+ 24030 0
+ 430 8
= 24055 24056
+ 20739 0
+ 450 8
= 24058 24059
all 24060
spec 32 65 700
spec 24061 0 24062
spec 24057 8 24063
refl 24034
law 24065
subst 24054 24033 24038 24064 24066
subst 24037 24039 24008 24053 24067
addS 66 8
law 24069
subst 24032 24034 24008 24068 24070
= 24027 22980
subst 24072 64 66 700 21432
subst 24028 24029 24008 24071 24073
mulS 9 0
law 24075
subst 24026 21430 24008 24074 24076
intro 24077
gen 24078
mp 24011 24024 24079
gen 24080
mp 69 24006 24081
intro 24082
* 57 185
= 24084 185
imp 62 24085
all 24086
ind 62
mul0 57
law 24089
mp 16921 24088 24090
* 57 9
= 24092 0
= 801 0
s 1061
s 994
= 24096 0
s 61
s 796
= 24099 185
refl 24098
law 24101
subst 24100 61 0 700 24102
= 24096 185
add0 61
law 24105
refl 24095
law 24107
subst 24104 1061 61 24106 24108
subst 24097 24098 185 24103 24109
addS 61 1
law 24111
subst 24094 24095 185 24110 24112
mulS 57 0
law 24114
subst 24093 899 185 24113 24115
intro 24116
gen 24117
mp 24087 24091 24118
mp 63 24083 24119
intro 24120
= 18730 0
+ 51 0
+ 20435 8
= 24124 0
= 24124 16
refl 24123
law 24127
subst 24126 51 1 23773 24128
subst 24125 5 0 20748 24129
mulS 0 1
law 24131
subst 24122 24123 0 24130 24132
gen 24133
mp 60 24121 24134
intro 24135
* 1 185
= 24137 1
imp 55 24138
all 24139
ind 55
mul0 1
law 24142
mp 19646 24141 24143
* 1 9
= 24145 0
= 1173 0
add0 54
law 24148
subst 24147 54 1 700 24149
mulS 1 0
law 24151
subst 24146 1218 1 24150 24152
intro 24153
gen 24154
mp 24140 24144 24155
mp 56 24136 24156
intro 24157
gen 23773
mp 53 24158 24159
intro 24160
= 114 28
imp 24162 21947
= 129 11
imp 24164 9055
all 24165
spec 43 20 700
spec 24166 8 24167
spec 24163 0 24168
= 136 0
subst 12343 16 11 20477 700
subst 24170 45 11 24171 23112
mp 39 24169 24172
intro 24173
gen 24174
gen 24175
gen 24176
mp 50 24161 24177
intro 24178
+ 20 185
= 24180 22975
imp 24181 40
imp 41 24182
all 24183
= 1146 2
imp 24185 105
ind 41
subst 13989 2 0 1259 700
subst 281 1146 0 24188 22992
intro 24189
mp 24186 24187 24190
= 23067 12
inj 28 11
law 24193
+ 113 9
= 24195 0
subst 24196 22975 12 23960 700
= 0 24195
addS 20 0
law 24199
refl 24180
law 24201
subst 24198 24180 23067 24200 24202
subst 23070 24180 12 24197 24203
mp 24192 24194 24204
mp 39 700 24205
intro 24206
intro 24207
gen 24208
mp 24184 24191 24209
gen 24210
gen 24211
mp 44 24179 24212
intro 24213
+ 113 21
= 24215 0
= 10240 0
+ 20 114
= 14803 24218
spec 23539 20 23540
spec 24219 0 24220
= 10240 16
spec 23081 8 23082
refl 22
law 24224
subst 24222 21 8357 24223 24225
subst 24217 14827 34 24221 24226
= 0 10240
+ 113 28
= 1887 24229
= 11636 23580
all 24231
spec 26 20 700
spec 24232 8 24233
spec 24230 0 24234
subst 24228 22 23 24235 24225
subst 24216 22 34 24227 24236
gen 24237
gen 24238
gen 24239
mp 38 24214 24240
intro 24241
+ 20 16
+ 136 20
= 0 24244
spec 24232 0 24233
spec 23538 8 24246
refl 29
law 24248
subst 24245 29 24243 24247 24249
= 24215 114
refl 23
law 24252
subst 24251 11 16 22998 24253
subst 24216 24243 29 24250 24254
subst 24217 23 29 24255 24235
gen 24256
gen 24257
gen 24258
mp 33 24242 24259
intro 24260
+ 21 185
+ 20 22975
= 24262 24263
imp 24 24264
all 24265
+ 8 2
= 17841 24267
ind 24
= 21 28
= 0 1146
refl 2
law 24272
subst 24271 2 0 1259 24273
subst 24270 0 2 24274 13331
add0 11
law 24276
subst 17988 11 24267 24275 24277
mp 24268 24269 24278
+ 345 9
= 24280 0
s 22
s 10240
= 24283 0
s 23
s 24215
= 24286 0
+ 20 12
+ 113 13696
= 24289 114
= 0 22987
subst 24291 22975 12 23960 23041
refl 24288
law 24293
subst 24290 12 22975 24292 24294
= 0 24289
addS 20 11
law 24297
subst 24296 24288 24285 24298 24294
subst 24287 24288 24263 24295 24299
= 24283 185
refl 24282
law 24302
subst 24301 22 23 700 24303
subst 24284 24285 24263 24300 24304
addS 21 0
law 24306
subst 24281 24282 24263 24305 24307
intro 24308
gen 24309
mp 24266 24279 24310
gen 24311
gen 24312
mp 27 24261 24313
intro 24314
= 22975 13903
imp 17 24316
all 24317
= 2 5
ind 17
= 0 1140
refl 5
law 24322
subst 24321 5 0 20748 24323
subst 23736 0 5 24324 1259
mp 24319 24320 24325
s 16
spec 14 0 700
spec 13 8 24328
subst 13913 13903 24327 24329 13929
= 13696 185
refl 12
law 24332
subst 24331 11 16 700 24333
subst 13798 24327 13903 24330 24334
subst 22988 12 13903 24335 23960
intro 24336
gen 24337
mp 24318 24326 24338
gen 24339
mp 19 24315 24340
intro 24341
s 22975
= 786 24343
imp 13 24344
all 24345
+ 185 1
= 24347 21899
ind 13
+ 9 1
= 24350 0
subst 22932 0 2 24274 19196
add0 185
law 24353
subst 24351 185 21899 24352 24354
mp 24348 24349 24355
s 10
s 8407
= 24358 0
s 12
s 13696
= 24361 185
refl 24360
law 24363
subst 24362 12 22975 24292 24364
= 24358 185
refl 24357
law 24367
subst 24366 10 12 700 24368
subst 24359 24360 24343 24365 24369
addS 9 0
law 24371
subst 800 24357 24343 24370 24372
intro 24373
gen 24374
mp 24346 24356 24375
gen 24376
mp 15 24342 24377
intro 24378
+ 1 185
= 24380 185
imp 6 24381
all 24382
ind 6
mp 1000 24384 1265
+ 1 9
= 24386 0
= 1531 185
refl 1582
law 24389
subst 24388 5 0 700 24390
addS 1 0
law 24392
subst 24387 1582 185 24391 24393
intro 24394
gen 24395
mp 24383 24385 24396
mp 7 24379 24397
intro 24398
gen 1259
mp 4 24399 24400"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((((n0 = 0) → (n2 = 0)) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n2) = 0) → False)) → False) → False)) → False)) → False)) → False) → (((((n0 = 0) → (n3 = (Nat.succ 0))) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n3) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, (((n3 + n10) = n0) → False)) → False) → ((n3 + n4) = n0)) → ((((∀ n10 : Nat, (((n0 + n10) = n3) → False)) → False) → (n4 = 0)) → False)) → False) → (((((n0 = 0) → (n5 = (n4 + n1))) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = n0) → False)) → False) → (((∀ n10 : Nat, ((((n0 * n10) + n5) = (n4 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n1) → False)) → False) → (((Nat.succ 0) + n6) = n1)) → ((((∀ n10 : Nat, (((n1 + n10) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n10 : Nat, (((n0 + n10) = 0) → False)) → False) → ((n0 + n7) = 0)) → ((((∀ n10 : Nat, (((0 + n10) = n0) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n10 : Nat, (((n0 + n10) = (Nat.succ 0)) → False)) → False) → ((n0 + n8) = (Nat.succ 0))) → ((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = n0) → False)) → False) → (n8 = 0)) → False)) → False) → ((((((∀ n10 : Nat, (((n0 + n10) = (n4 + n1)) → False)) → False) → ((n0 + n9) = (n4 + n1))) → ((((∀ n10 : Nat, ((((n4 + n1) + n10) = n0) → False)) → False) → (n9 = 0)) → False)) → False) → (((∀ n10 : Nat, ((((Nat.succ n1) + n10) = n0) → False)) → False) → (((n1 = n2) → False) → (n5 = n6))))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((((n0 = 0) → (n2 = 0)) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n2) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n2) = 0))))) → ((((n0 = 0) → (n3 = (Nat.succ 0))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n3) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n3) = (Nat.succ 0)))))) → ((((∃ n10 : Nat, ((n3 + n10) = n0)) → ((n3 + n4) = n0)) ∧ ((∃ n10 : Nat, ((n0 + n10) = n3)) → (n4 = 0))) → ((((n0 = 0) → (n5 = (n4 + n1))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → ((∃ n10 : Nat, (((Nat.succ n5) + n10) = n0)) ∧ (∃ n10 : Nat, (((n0 * n10) + n5) = (n4 + n1)))))) → ((((∃ n10 : Nat, (((Nat.succ 0) + n10) = n1)) → (((Nat.succ 0) + n6) = n1)) ∧ ((∃ n10 : Nat, ((n1 + n10) = (Nat.succ 0))) → (n6 = 0))) → ((((∃ n10 : Nat, ((n0 + n10) = 0)) → ((n0 + n7) = 0)) ∧ ((∃ n10 : Nat, ((0 + n10) = n0)) → (n7 = 0))) → ((((∃ n10 : Nat, ((n0 + n10) = (Nat.succ 0))) → ((n0 + n8) = (Nat.succ 0))) ∧ ((∃ n10 : Nat, (((Nat.succ 0) + n10) = n0)) → (n8 = 0))) → ((((∃ n10 : Nat, ((n0 + n10) = (n4 + n1))) → ((n0 + n9) = (n4 + n1))) ∧ ((∃ n10 : Nat, (((n4 + n1) + n10) = n0)) → (n9 = 0))) → ((∃ n10 : Nat, (((Nat.succ n1) + n10) = n0)) → (((n1 = n2) → False) → (n5 = n6))))))))))))))))))))) :=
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
