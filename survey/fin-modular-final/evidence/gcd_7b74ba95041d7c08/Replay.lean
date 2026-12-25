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
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
v n3
= 9 10
imp 8 11
+ 3 1
= 13 0
imp 14 5
all 15
imp 16 5
= 9 0
imp 17 18
imp 19 5
imp 12 20
imp 21 5
+ 10 1
= 23 3
imp 24 5
all 25
imp 26 5
v n2
= 1 28
imp 27 29
= 13 10
imp 31 5
all 32
imp 33 5
= 1 0
imp 34 35
imp 36 5
imp 30 37
imp 38 5
= 2 10
imp 40 5
all 41
imp 42 5
+ 28 1
= 44 9
imp 45 5
all 46
imp 47 5
imp 43 48
imp 39 49
imp 22 50
all 51
all 52
all 53
all 54
all 55"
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
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
imp 166 83
imp 178 158
all 179
all 180
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
= 112 203
imp 224 83
all 225
imp 226 83
= 8 96
imp 227 228
+ 203 0
= 230 111
imp 231 83
all 232
imp 233 83
= 8 111
imp 234 235
= 97 203
imp 237 83
all 238
imp 239 83
= 0 20
imp 240 241
= 230 96
imp 243 83
all 244
imp 245 83
= 0 111
imp 246 247
imp 227 83
hyp
s 203
+ 251 0
= 252 111
imp 253 83
all 254
imp 255 83
= 20 203
= 0 203
imp 258 105
imp 257 259
= 8 202
= 0 202
imp 262 92
imp 261 263
all 264
= 8 20
imp 241 92
imp 266 267
all 268
all 269
imp 174 83
spec 180 0 250
spec 179 8 272
+ 119 20
s 274
+ 275 0
= 276 274
imp 277 83
all 278
imp 279 83
spec 143 29 250
+ 20 96
+ 282 9
+ 283 0
= 284 274
imp 285 83
all 286
imp 287 83
= 276 283
imp 289 83
all 290
imp 291 83
+ 117 96
s 293
+ 294 0
+ 96 111
+ 296 130
= 295 297
imp 298 83
all 299
imp 300 83
+ 297 0
= 302 8
imp 303 83
all 304
imp 305 83
= 295 8
imp 307 83
all 308
imp 309 83
imp 306 310
imp 301 311
+ 203 96
+ 313 111
s 314
+ 315 0
= 316 20
imp 317 83
all 318
imp 319 83
= 316 8
imp 321 83
all 322
imp 323 83
imp 92 324
imp 320 325
all 326
+ 8 20
+ 328 147
s 29
spec 109 330 250
spec 327 329 331
spec 312 29 332
+ 330 1
= 334 329
spec 290 1 250
+ 275 1
= 337 0
* 54 8
* 54 20
+ 340 54
+ 339 341
+ 55 342
= 0 283
= 283 0
+ 340 1
+ 339 346
+ 51 347
* 1 8
+ 195 54
+ 349 350
+ 55 351
+ 348 352
+ 347 351
= 354 342
+ 1 54
= 356 54
* 54 96
+ 358 1
+ 340 359
* 1 96
+ 361 54
+ 195 362
+ 360 363
+ 358 54
+ 340 365
= 364 366
+ 51 360
+ 55 363
+ 368 369
+ 55 366
= 370 371
imp 367 372
imp 357 373
* 54 111
+ 375 1
+ 358 376
* 1 111
+ 378 54
+ 361 379
+ 377 380
= 381 8
+ 51 377
+ 55 380
+ 383 384
+ 55 8
= 385 386
imp 382 387
imp 357 388
all 389
= 356 20
* 54 203
+ 392 1
+ 375 393
* 1 203
+ 395 54
+ 378 396
+ 394 397
= 398 8
+ 51 394
+ 55 397
+ 400 401
= 402 213
imp 399 403
imp 391 404
all 405
all 406
* 54 202
+ 408 1
+ 392 409
+ 410 96
= 411 8
+ 51 410
+ 55 96
+ 413 414
= 415 213
imp 412 416
imp 391 417
all 418
all 419
all 420
+ 51 111
+ 422 414
= 423 213
imp 207 424
imp 391 425
all 426
all 427
all 428
all 429
+ 1 203
= 431 20
+ 422 211
= 433 213
imp 207 434
imp 432 435
all 436
all 437
all 438
all 439
all 440
spec 222 1 250
spec 441 54 442
spec 430 347 443
spec 421 351 444
spec 407 54 445
spec 390 342 446
spec 374 0 447
spec 6 54 250
mp 357 448 449
+ 346 350
= 451 341
+ 54 1
= 453 54
+ 359 362
= 455 365
+ 55 359
+ 51 362
+ 457 458
+ 55 365
= 459 460
imp 456 461
imp 454 462
+ 376 379
= 464 8
+ 55 376
+ 51 379
+ 466 467
= 468 386
imp 465 469
imp 454 470
all 471
= 453 20
+ 393 396
= 474 8
+ 55 393
+ 51 396
+ 476 477
= 478 213
imp 475 479
imp 473 480
all 481
all 482
+ 409 96
= 484 8
+ 55 409
+ 51 96
+ 486 487
= 488 213
imp 485 489
imp 473 490
all 491
all 492
all 493
+ 55 111
+ 495 487
= 496 213
imp 207 497
imp 473 498
all 499
all 500
all 501
all 502
+ 54 203
= 504 20
+ 495 211
= 506 213
imp 207 507
imp 505 508
all 509
all 510
all 511
all 512
all 513
spec 222 54 250
spec 514 1 515
spec 503 346 516
spec 494 350 517
spec 483 54 518
spec 472 341 519
spec 463 8 520
spec 3 54 250
mp 454 521 522
+ 55 1
+ 51 54
+ 524 525
+ 55 54
= 526 527
imp 357 528
imp 454 529
= 356 8
= 526 386
imp 531 532
imp 454 533
all 534
= 526 213
imp 531 536
imp 473 537
all 538
all 539
+ 1 96
= 541 8
+ 524 487
= 543 213
imp 542 544
imp 473 545
all 546
all 547
all 548
spec 503 1 516
spec 549 54 550
spec 540 54 551
spec 535 54 552
spec 530 20 553
mp 454 554 522
mp 357 555 449
mp 452 523 556
mp 355 450 557
= 147 352
= 328 348
+ 349 360
= 282 561
= 9 0
+ 561 0
= 283 564
imp 563 565
imp 562 566
= 296 8
= 130 0
= 297 11
imp 569 570
imp 568 571
all 572
+ 111 203
= 574 8
+ 574 20
= 576 11
imp 183 577
imp 575 578
all 579
all 580
spec 190 328 250
spec 581 147 582
spec 573 348 583
spec 567 352 584
= 282 0
+ 195 1
+ 339 587
+ 51 588
+ 349 346
+ 51 590
+ 589 591
+ 588 590
= 593 347
+ 1 1
= 595 1
+ 361 1
+ 340 597
+ 195 359
+ 598 599
= 600 360
+ 51 598
+ 51 599
+ 602 603
= 604 368
imp 601 605
imp 596 606
+ 378 1
+ 358 608
+ 361 376
+ 609 610
= 611 8
+ 51 609
+ 51 610
+ 613 614
+ 51 8
= 615 616
imp 612 617
imp 596 618
all 619
= 595 20
+ 395 1
+ 375 622
+ 378 393
+ 623 624
= 625 8
+ 51 623
+ 51 624
+ 627 628
= 629 213
imp 626 630
imp 621 631
all 632
all 633
* 1 202
+ 635 1
+ 392 636
+ 637 96
= 638 8
+ 51 637
+ 640 487
= 641 213
imp 639 642
imp 621 643
all 644
all 645
all 646
+ 422 487
= 648 213
imp 207 649
imp 621 650
all 651
all 652
all 653
all 654
spec 441 1 442
spec 655 588 656
spec 647 590 657
spec 634 1 658
spec 620 347 659
spec 607 0 660
spec 3 1 250
mp 596 661 662
+ 587 346
= 664 346
+ 597 359
= 666 359
+ 55 597
+ 51 359
+ 668 669
= 670 457
imp 667 671
imp 454 672
+ 608 376
= 674 8
+ 55 608
+ 51 376
+ 676 677
= 678 386
imp 675 679
imp 454 680
all 681
+ 622 393
= 683 8
+ 55 622
+ 51 393
+ 685 686
= 687 213
imp 684 688
imp 473 689
all 690
all 691
+ 636 96
= 693 8
+ 55 636
+ 695 487
= 696 213
imp 694 697
imp 473 698
all 699
all 700
all 701
spec 503 587 516
spec 702 346 703
spec 692 54 704
spec 682 346 705
spec 673 8 706
mp 454 707 522
+ 51 1
+ 709 524
= 710 524
imp 596 711
imp 357 712
= 595 8
= 710 386
imp 714 715
imp 357 716
all 717
= 710 213
imp 714 719
imp 391 720
all 721
all 722
+ 709 414
= 724 213
imp 542 725
imp 391 726
all 727
all 728
all 729
spec 430 1 443
spec 730 1 731
spec 723 54 732
spec 718 1 733
spec 713 20 734
mp 357 735 449
mp 596 736 662
mp 665 708 737
mp 594 663 738
= 20 591
= 8 589
+ 349 598
= 20 742
= 96 0
+ 742 0
= 282 745
imp 744 746
imp 743 747
= 111 0
= 296 11
imp 749 750
imp 182 751
all 752
= 111 8
= 117 11
imp 183 755
imp 754 756
all 757
all 758
spec 190 8 250
spec 759 20 760
spec 753 589 761
spec 748 591 762
= 0 742
= 742 0
+ 1 8
spec 6 8 250
+ 1 588
+ 1 598
= 769 5
= 598 0
+ 8 1
add0 8
law 773
+ 8 587
+ 20 597
= 776 28
= 597 0
add0 1
law 779
= 597 2
spec 52 20 250
refl 587
law 783
subst 781 195 1 782 784
subst 778 595 1 780 785
refl 775
law 787
subst 777 587 1 786 788
+ 0 597
= 598 790
spec 56 8 250
refl 588
law 793
subst 791 339 8 792 794
subst 771 775 772 789 795
subst 771 772 8 774 796
refl 768
law 798
subst 770 588 8 797 799
+ 0 598
= 742 801
spec 52 0 250
refl 589
law 804
subst 802 51 1 803 805
subst 765 768 766 800 806
subst 765 766 8 767 807
subst 764 589 8 808 805
mp 741 763 809
+ 349 599
= 0 811
= 811 0
+ 1 20
spec 6 20 250
+ 1 590
+ 1 599
= 817 5
= 599 0
+ 1 346
+ 1 359
= 821 5
= 359 0
+ 20 1
add0 20
law 825
= 359 2
spec 56 20 250
refl 346
law 829
subst 827 340 20 828 830
subst 823 824 20 826 831
refl 820
law 833
subst 822 346 20 832 834
+ 0 359
= 599 836
spec 52 8 250
refl 590
law 839
subst 837 349 1 838 840
subst 819 820 814 835 841
subst 819 814 20 815 842
refl 816
law 844
subst 818 590 20 843 845
+ 0 599
= 811 847
refl 591
law 849
subst 848 51 1 803 850
subst 813 816 814 846 851
subst 813 814 20 815 852
subst 812 591 20 853 850
mp 740 810 854
subst 586 592 348 739 855
mp 560 585 856
+ 54 8
= 858 0
+ 51 351
+ 349 587
+ 55 861
+ 860 862
+ 351 861
= 864 351
+ 195 597
+ 363 866
= 867 363
+ 51 363
+ 55 866
+ 869 870
= 871 369
imp 868 872
imp 357 873
+ 361 608
+ 380 875
= 876 8
+ 51 380
+ 55 875
+ 878 879
= 880 386
imp 877 881
imp 357 882
all 883
+ 378 622
+ 397 885
= 886 8
+ 51 397
+ 55 885
+ 888 889
= 890 213
imp 887 891
imp 391 892
all 893
all 894
+ 635 54
+ 395 896
+ 897 96
= 898 8
+ 51 897
+ 900 414
= 901 213
imp 899 902
imp 391 903
all 904
all 905
all 906
spec 430 351 443
spec 907 861 908
spec 895 54 909
spec 884 351 910
spec 874 0 911
mp 357 912 449
+ 350 587
= 914 350
+ 362 597
= 916 362
+ 51 597
+ 458 918
= 919 458
imp 917 920
imp 596 921
+ 379 608
= 923 8
+ 51 608
+ 467 925
= 926 616
imp 924 927
imp 596 928
all 929
+ 396 622
= 931 8
+ 51 622
+ 477 933
= 934 213
imp 932 935
imp 621 936
all 937
all 938
+ 896 96
= 940 8
+ 51 896
+ 942 487
= 943 213
imp 941 944
imp 621 945
all 946
all 947
all 948
spec 655 350 656
spec 949 587 950
spec 939 1 951
spec 930 350 952
spec 922 8 953
mp 596 954 662
+ 525 709
= 956 525
imp 454 957
imp 596 958
= 453 8
= 956 616
imp 960 961
imp 596 962
all 963
= 956 213
imp 960 965
imp 621 966
all 967
all 968
+ 54 96
= 970 8
+ 525 487
= 972 213
imp 971 973
imp 621 974
all 975
all 976
all 977
spec 655 54 656
spec 978 1 979
spec 969 1 980
spec 964 54 981
spec 959 20 982
mp 596 983 662
mp 454 984 522
mp 915 955 985
mp 865 913 986
= 0 862
= 54 860
+ 349 363
= 54 990
+ 990 0
= 858 992
imp 88 993
imp 991 994
= 54 8
+ 54 20
= 997 11
imp 183 998
imp 996 999
all 1000
all 1001
spec 190 54 250
spec 1002 0 1003
spec 1001 860 1004
spec 995 862 1005
= 54 351
= 54 0
+ 349 0
= 54 1009
imp 1008 1010
spec 200 0 250
spec 199 54 1012
spec 1011 351 1013
= 54 350
= 54 196
imp 1008 1016
+ 361 0
= 8 1018
imp 88 1019
all 1020
spec 200 8 250
spec 1021 54 1022
spec 1017 350 1023
= 54 54
= 54 1018
imp 1008 1026
+ 378 0
= 8 1028
imp 88 1029
all 1030
spec 200 20 250
spec 1031 54 1032
spec 1027 54 1033
refl 54
law 1035
mp 1025 1034 1036
mp 1015 1024 1037
mp 1007 1014 1038
mp 989 1006 1039
+ 339 866
= 0 1041
= 1041 0
add0 0
law 1044
+ 0 861
+ 8 866
= 1047 11
= 866 0
+ 1 587
+ 1 597
= 1051 5
refl 1050
law 1053
subst 1052 587 1 786 1054
= 866 790
refl 861
law 1057
subst 1056 349 1 838 1058
subst 1049 1050 595 1055 1059
subst 1049 595 1 780 1060
refl 1046
law 1062
subst 1048 861 1 1061 1063
+ 0 866
= 1041 1065
spec 56 0 250
refl 862
law 1068
subst 1066 55 0 1067 1069
subst 1043 1046 2 1064 1070
subst 1043 2 0 1045 1071
subst 1042 862 0 1072 1069
mp 988 1040 1073
subst 859 863 352 987 1074
spec 193 0 250
subst 563 192 352 1075 1076
mp 559 857 1077
subst 345 353 343 558 1078
refl 329
law 1080
subst 344 329 343 1079 1081
+ 51 861
+ 343 1083
+ 342 861
= 1085 342
+ 366 866
= 1087 366
+ 51 866
+ 371 1089
= 1090 371
imp 1088 1091
imp 454 1092
+ 375 54
+ 358 1094
+ 1095 875
= 1096 8
+ 55 1095
+ 51 875
+ 1098 1099
= 1100 386
imp 1097 1101
imp 454 1102
all 1103
+ 392 54
+ 375 1105
+ 1106 885
= 1107 8
+ 55 1106
+ 51 885
+ 1109 1110
= 1111 213
imp 1108 1112
imp 473 1113
all 1114
all 1115
+ 408 54
+ 392 1117
+ 1118 96
= 1119 8
+ 55 1118
+ 1121 487
= 1122 213
imp 1120 1123
imp 473 1124
all 1125
all 1126
all 1127
spec 503 342 516
spec 1128 861 1129
spec 1116 54 1130
spec 1104 342 1131
spec 1093 0 1132
mp 454 1133 522
+ 341 587
= 1135 341
+ 365 597
= 1137 365
+ 460 918
= 1139 460
imp 1138 1140
imp 454 1141
+ 1094 608
= 1143 8
+ 55 1094
+ 1145 925
= 1146 386
imp 1144 1147
imp 454 1148
all 1149
+ 1105 622
= 1151 8
+ 55 1105
+ 1153 933
= 1154 213
imp 1152 1155
imp 473 1156
all 1157
all 1158
+ 1117 96
= 1160 8
+ 55 1117
+ 1162 487
= 1163 213
imp 1161 1164
imp 473 1165
all 1166
all 1167
all 1168
spec 503 341 516
spec 1169 587 1170
spec 1159 54 1171
spec 1150 341 1172
spec 1142 8 1173
mp 454 1174 522
+ 527 709
= 1176 527
imp 454 1177
imp 454 1178
= 1176 386
imp 960 1180
imp 454 1181
all 1182
= 1176 213
imp 960 1184
imp 473 1185
all 1186
all 1187
+ 527 487
= 1189 213
imp 971 1190
imp 473 1191
all 1192
all 1193
all 1194
spec 503 54 516
spec 1195 1 1196
spec 1188 54 1197
spec 1183 54 1198
spec 1179 20 1199
mp 454 1200 522
mp 454 1201 522
mp 1136 1175 1202
mp 1086 1134 1203
= 1 1083
= 330 343
+ 339 366
= 275 1207
= 1 0
+ 1207 0
= 337 1210
imp 1209 1211
imp 1208 1212
= 294 8
+ 294 1
= 1215 11
imp 1209 1216
imp 1214 1217
all 1218
= 315 8
+ 315 20
= 1221 11
imp 183 1222
imp 1220 1223
all 1224
all 1225
spec 190 330 250
spec 1226 1 1227
spec 1219 343 1228
spec 1213 1083 1229
= 275 0
+ 54 29
+ 54 274
= 1233 0
+ 55 347
+ 860 1235
+ 351 347
= 1237 342
+ 363 360
= 1239 366
+ 55 360
+ 869 1241
= 1242 371
imp 1240 1243
imp 357 1244
+ 380 377
= 1246 8
+ 55 377
+ 878 1248
= 1249 386
imp 1247 1250
imp 357 1251
all 1252
+ 397 394
= 1254 8
+ 55 394
+ 888 1256
= 1257 213
imp 1255 1258
imp 391 1259
all 1260
all 1261
spec 907 347 908
spec 1262 54 1263
spec 1253 342 1264
spec 1245 0 1265
mp 357 1266 449
+ 350 346
= 1268 341
+ 362 359
= 1270 365
+ 458 457
= 1272 460
imp 1271 1273
imp 357 1274
+ 379 376
= 1276 8
+ 467 466
= 1278 386
imp 1277 1279
imp 357 1280
all 1281
+ 396 393
= 1283 8
+ 477 476
= 1285 213
imp 1284 1286
imp 391 1287
all 1288
all 1289
+ 942 414
= 1291 213
imp 941 1292
imp 391 1293
all 1294
all 1295
all 1296
spec 430 350 443
spec 1297 346 1298
spec 1290 54 1299
spec 1282 341 1300
spec 1275 8 1301
mp 357 1302 449
+ 525 524
= 1304 527
imp 454 1305
imp 357 1306
= 1304 386
imp 960 1308
imp 357 1309
all 1310
= 1304 213
imp 960 1312
imp 391 1313
all 1314
all 1315
+ 525 414
= 1317 213
imp 971 1318
imp 391 1319
all 1320
all 1321
all 1322
spec 430 54 443
spec 1323 1 1324
spec 1316 54 1325
spec 1311 54 1326
spec 1307 20 1327
mp 357 1328 449
mp 454 1329 522
mp 1269 1303 1330
mp 1238 1267 1331
= 29 1235
= 274 0
= 1233 992
imp 1334 1335
imp 991 1336
= 293 0
+ 54 293
= 1339 11
imp 1338 1340
imp 996 1341
all 1342
spec 1002 29 1003
spec 1343 860 1344
spec 1337 1235 1345
mp 989 1346 1039
+ 55 590
+ 1348 589
+ 590 588
= 1350 347
+ 599 598
= 1352 360
+ 55 599
+ 1354 602
= 1355 1241
imp 1353 1356
imp 454 1357
+ 610 609
= 1359 8
+ 55 610
+ 1361 613
= 1362 386
imp 1360 1363
imp 454 1364
all 1365
+ 624 623
= 1367 8
+ 55 624
+ 1369 627
= 1370 213
imp 1368 1371
imp 473 1372
all 1373
all 1374
+ 395 409
+ 1376 96
= 1377 8
+ 55 1376
+ 1379 487
= 1380 213
imp 1378 1381
imp 473 1382
all 1383
all 1384
all 1385
spec 503 590 516
spec 1386 588 1387
spec 1375 54 1388
spec 1366 347 1389
spec 1358 0 1390
mp 454 1391 522
+ 346 587
= 1393 346
+ 359 597
= 1395 359
+ 669 668
= 1397 457
imp 1396 1398
imp 357 1399
+ 376 608
= 1401 8
+ 677 676
= 1403 386
imp 1402 1404
imp 357 1405
all 1406
+ 393 622
= 1408 8
+ 686 685
= 1410 213
imp 1409 1411
imp 391 1412
all 1413
all 1414
+ 51 409
+ 1416 414
= 1417 213
imp 485 1418
imp 391 1419
all 1420
all 1421
all 1422
spec 430 346 443
spec 1423 587 1424
spec 1415 54 1425
spec 1407 346 1426
spec 1400 8 1427
mp 357 1428 449
+ 524 709
= 1430 524
imp 596 1431
imp 454 1432
= 1430 386
imp 714 1434
imp 454 1435
all 1436
= 1430 213
imp 714 1438
imp 473 1439
all 1440
all 1441
spec 549 1 550
spec 1442 54 1443
spec 1437 1 1444
spec 1433 20 1445
mp 454 1446 522
mp 596 1447 662
mp 1394 1429 1448
mp 1351 1392 1449
= 28 1348
+ 339 599
= 119 1452
+ 1452 0
= 274 1454
imp 183 1455
imp 1453 1456
= 117 8
= 293 11
imp 744 1459
imp 1458 1460
all 1461
= 313 8
+ 313 20
= 1464 11
imp 183 1465
imp 1463 1466
all 1467
all 1468
spec 190 28 250
spec 1469 8 1470
spec 1462 1348 1471
spec 1457 589 1472
= 119 0
+ 591 862
+ 590 861
= 1476 590
+ 599 866
= 1478 599
+ 603 870
= 1480 1354
imp 1479 1481
imp 357 1482
+ 610 875
= 1484 8
+ 614 879
= 1486 386
imp 1485 1487
imp 357 1488
all 1489
+ 624 885
= 1491 8
+ 628 889
= 1493 213
imp 1492 1494
imp 391 1495
all 1496
all 1497
+ 51 1376
+ 1499 414
= 1500 213
imp 1378 1501
imp 391 1502
all 1503
all 1504
all 1505
spec 430 590 443
spec 1506 861 1507
spec 1498 54 1508
spec 1490 590 1509
spec 1483 0 1510
mp 357 1511 449
+ 669 918
= 1513 669
imp 1396 1514
imp 596 1515
+ 677 925
= 1517 616
imp 1402 1518
imp 596 1519
all 1520
+ 686 933
= 1522 213
imp 1409 1523
imp 621 1524
all 1525
all 1526
+ 1416 487
= 1528 213
imp 485 1529
imp 621 1530
all 1531
all 1532
all 1533
spec 655 346 656
spec 1534 587 1535
spec 1527 1 1536
spec 1521 346 1537
spec 1516 8 1538
mp 596 1539 662
mp 1394 1540 1448
mp 1477 1512 1541
= 96 811
+ 811 0
= 119 1544
imp 88 1545
imp 1543 1546
= 203 8
+ 203 20
= 1549 11
imp 183 1550
imp 1548 1551
all 1552
all 1553
spec 190 20 250
spec 1554 0 1555
spec 758 591 1556
spec 1547 862 1557
mp 740 1558 854
mp 988 1559 1073
subst 1474 1475 1348 1542 1560
mp 1451 1473 1561
mp 741 1562 809
subst 1334 1349 1235 1450 1563
mp 1333 1347 1564
subst 1234 1236 343 1332 1565
spec 193 29 250
subst 1231 1232 343 1566 1567
mp 1206 1230 1568
= 1 861
= 1 1009
imp 1209 1571
spec 199 1 1012
spec 1572 861 1573
= 1 587
= 1 196
imp 1209 1576
spec 1021 1 1022
spec 1577 587 1578
= 1 1
= 1 1018
imp 1209 1581
spec 1031 1 1032
spec 1582 1 1583
refl 1
law 1585
mp 1580 1584 1586
mp 1575 1579 1587
mp 1570 1574 1588
mp 1205 1569 1589
subst 338 1084 343 1204 1590
subst 338 343 329 1082 1591
mp 335 336 1592
intro 1593
mp 292 333 1594
+ 282 0
= 1596 119
imp 1597 83
all 1598
imp 1599 83
+ 296 0
= 1601 117
imp 1602 83
all 1603
imp 1604 83
+ 117 8
= 302 1606
imp 1607 83
all 1608
imp 1609 83
imp 166 1610
imp 1605 1611
+ 574 0
= 1613 313
imp 1614 83
all 1615
imp 1616 83
+ 576 0
+ 313 8
= 1618 1619
imp 1620 83
all 1621
imp 1622 83
imp 92 1623
imp 1617 1624
all 1625
+ 203 202
+ 1627 0
= 1628 96
imp 1629 83
all 1630
imp 1631 83
+ 1627 20
+ 1633 0
= 1634 119
imp 1635 83
all 1636
imp 1637 83
imp 92 1638
imp 1632 1639
all 1640
all 1641
spec 128 328 250
spec 1642 28 1643
spec 1626 147 1644
spec 1612 8 1645
= 28 96
imp 1647 83
all 1648
imp 1649 83
= 97 111
imp 1651 83
all 1652
imp 1653 83
= 112 8
imp 1655 83
all 1656
imp 1657 83
+ 111 8
= 1601 1659
imp 1660 83
all 1661
imp 1662 83
imp 1658 1663
imp 1654 1664
+ 203 8
= 118 1666
imp 1667 83
all 1668
imp 1669 83
imp 92 1670
imp 227 1671
all 1672
+ 1549 0
= 1674 119
imp 1675 83
all 1676
imp 1677 83
imp 92 1678
imp 246 1679
all 1680
all 1681
spec 128 8 250
spec 1682 20 1683
spec 1673 20 1684
spec 1665 0 1685
imp 183 105
spec 94 8 250
spec 1687 20 1688
mp 266 1689 250
mp 1650 1686 1690
imp 744 1658
spec 94 20 250
spec 1692 0 1693
= 0 8
refl 0
law 1696
subst 1695 0 20 250 1697
mp 183 1694 1698
mp 105 1691 1699
mp 1600 1646 1700
mp 174 1701 250
mp 288 1595 1702
mp 280 281 1703
intro 1704
mp 271 273 1705
intro 1706
intro 1707
gen 1708
gen 1709
gen 1710
spec 270 111 1711
spec 265 8 1712
spec 260 0 1713
mp 235 1714 250
mp 247 1715 250
intro 1716
= 230 8
imp 1718 83
all 1719
imp 1720 83
s 202
+ 1722 0
= 1723 203
imp 1724 83
all 1725
imp 1726 83
+ 202 0
= 1728 8
imp 1729 83
all 1730
imp 1731 83
imp 1727 1732
imp 1721 1733
v n7
s 1735
+ 1736 0
= 1737 20
imp 1738 83
all 1739
imp 1740 83
+ 1735 0
= 1742 8
imp 1743 83
all 1744
imp 1745 83
imp 1741 1746
imp 92 1747
all 1748
s 96
+ 1750 0
= 1751 20
imp 1752 83
all 1753
imp 1754 83
imp 1755 105
imp 92 1756
all 1757
all 1758
= 10 96
imp 1760 83
all 1761
imp 1762 83
imp 1763 83
spec 179 20 272
+ 328 96
s 1766
+ 1767 0
= 1768 1766
imp 1769 83
all 1770
imp 1771 83
+ 16 20
spec 143 1773 250
+ 20 1750
+ 1775 9
+ 1776 0
= 1777 1766
imp 1778 83
all 1779
imp 1780 83
= 1768 1776
imp 1782 83
all 1783
imp 1784 83
+ 282 111
s 1786
+ 1787 0
s 111
+ 96 1789
+ 1790 130
= 1788 1791
imp 1792 83
all 1793
imp 1794 83
+ 1791 0
= 1796 8
imp 1797 83
all 1798
imp 1799 83
= 1788 8
imp 1801 83
all 1802
imp 1803 83
imp 1800 1804
imp 1795 1805
+ 296 203
s 1807
+ 1808 0
= 1809 20
imp 1810 83
all 1811
imp 1812 83
= 1809 8
imp 1814 83
all 1815
imp 1816 83
imp 92 1817
imp 1813 1818
all 1819
+ 8 130
+ 1821 147
s 1773
spec 109 1823 250
spec 1820 1822 1824
spec 1806 1773 1825
+ 1823 54
= 1827 1822
spec 1783 54 250
+ 1767 54
= 1830 0
s 54
+ 340 1832
+ 339 1833
+ 55 1834
= 0 1776
= 1776 0
+ 51 342
+ 1838 352
+ 342 351
= 1840 1834
+ 366 363
+ 358 1832
+ 340 1843
= 1842 1844
+ 51 366
+ 1846 369
+ 55 1844
= 1847 1848
imp 1845 1849
imp 357 1850
+ 1095 380
= 1852 8
+ 51 1095
+ 1854 384
= 1855 386
imp 1853 1856
imp 357 1857
all 1858
+ 1106 397
= 1860 8
+ 51 1106
+ 1862 401
= 1863 213
imp 1861 1864
imp 391 1865
all 1866
all 1867
+ 51 1118
+ 1869 414
= 1870 213
imp 1120 1871
imp 391 1872
all 1873
all 1874
all 1875
spec 430 342 443
spec 1876 351 1877
spec 1868 54 1878
spec 1859 1834 1879
spec 1851 0 1880
mp 357 1881 449
+ 341 350
= 1883 1833
+ 365 362
= 1885 1843
+ 460 458
+ 55 1843
= 1887 1888
imp 1886 1889
imp 454 1890
+ 1094 379
= 1892 8
+ 1145 467
= 1894 386
imp 1893 1895
imp 454 1896
all 1897
+ 1105 396
= 1899 8
+ 1153 477
= 1901 213
imp 1900 1902
imp 473 1903
all 1904
all 1905
spec 1169 350 1170
spec 1906 54 1907
spec 1898 1833 1908
spec 1891 8 1909
mp 454 1910 522
+ 54 54
= 1912 1832
+ 527 525
+ 55 1832
= 1914 1915
imp 1913 1916
imp 454 1917
= 1912 8
= 1914 386
imp 1919 1920
imp 454 1921
all 1922
= 1914 213
imp 1919 1924
imp 473 1925
all 1926
all 1927
spec 1195 54 1196
spec 1928 54 1929
spec 1923 1832 1930
spec 1918 20 1931
mp 454 1932 522
= 1912 0
s 453
= 1935 147
refl 1935
law 1937
subst 1936 453 54 522 1938
addS 54 1
law 1940
subst 1934 1935 1832 1939 1941
mp 1913 1933 1942
mp 1884 1911 1943
mp 1841 1882 1944
= 1821 1838
+ 349 366
= 1775 1947
+ 1947 0
= 1776 1949
imp 563 1950
imp 1948 1951
= 1790 8
= 1791 11
imp 569 1954
imp 1953 1955
all 1956
+ 111 251
= 1958 8
+ 1958 20
= 1960 11
imp 183 1961
imp 1959 1962
all 1963
all 1964
spec 190 1821 250
spec 1965 147 1966
spec 1957 1838 1967
spec 1952 352 1968
= 1775 0
+ 349 341
+ 51 1971
+ 589 1972
+ 588 1971
= 1974 342
+ 195 365
+ 598 1976
= 1977 366
+ 51 1976
+ 602 1979
= 1980 1846
imp 1978 1981
imp 596 1982
+ 361 1094
+ 609 1984
= 1985 8
+ 51 1984
+ 613 1987
= 1988 616
imp 1986 1989
imp 596 1990
all 1991
+ 378 1105
+ 623 1993
= 1994 8
+ 51 1993
+ 627 1996
= 1997 213
imp 1995 1998
imp 621 1999
all 2000
all 2001
spec 647 1971 657
spec 2002 1 2003
spec 1992 342 2004
spec 1983 0 2005
mp 596 2006 662
+ 587 341
= 2008 341
+ 597 365
= 2010 365
+ 51 365
+ 668 2012
= 2013 460
imp 2011 2014
imp 454 2015
+ 608 1094
= 2017 8
+ 51 1094
+ 676 2019
= 2020 386
imp 2018 2021
imp 454 2022
all 2023
+ 622 1105
= 2025 8
+ 51 1105
+ 685 2027
= 2028 213
imp 2026 2029
imp 473 2030
all 2031
all 2032
spec 702 341 703
spec 2033 54 2034
spec 2024 341 2035
spec 2016 8 2036
mp 454 2037 522
+ 709 527
= 2039 527
imp 357 2040
imp 357 2041
= 2039 386
imp 531 2043
imp 357 2044
all 2045
= 2039 213
imp 531 2047
imp 391 2048
all 2049
all 2050
spec 730 54 731
spec 2051 54 2052
spec 2046 54 2053
spec 2042 20 2054
mp 357 2055 449
mp 357 2056 449
mp 2009 2038 2057
mp 1975 2007 2058
= 130 1972
= 1750 0
= 1775 745
imp 2061 2062
imp 743 2063
= 1789 0
= 1790 11
imp 2065 2066
imp 182 2067
all 2068
spec 759 130 760
spec 2069 589 2070
spec 2064 1972 2071
mp 741 2072 809
= 970 0
+ 860 591
+ 351 590
= 2076 1971
+ 363 599
= 2078 1976
+ 869 603
= 2080 1979
imp 2079 2081
imp 596 2082
+ 380 610
= 2084 8
+ 878 614
= 2086 616
imp 2085 2087
imp 596 2088
all 2089
+ 397 624
= 2091 8
+ 888 628
= 2093 213
imp 2092 2094
imp 621 2095
all 2096
all 2097
+ 900 487
= 2099 213
imp 899 2100
imp 621 2101
all 2102
all 2103
all 2104
spec 655 351 656
spec 2105 590 2106
spec 2098 1 2107
spec 2090 1971 2108
spec 2083 0 2109
mp 596 2110 662
+ 458 669
= 2112 2012
imp 1271 2113
imp 596 2114
+ 467 677
= 2116 616
imp 1277 2117
imp 596 2118
all 2119
+ 477 686
= 2121 213
imp 1284 2122
imp 621 2123
all 2124
all 2125
spec 949 346 950
spec 2126 1 2127
spec 2120 341 2128
spec 2115 8 2129
mp 596 2130 662
mp 1269 2131 1330
mp 2077 2111 2132
= 970 992
imp 744 2134
imp 991 2135
+ 54 111
= 2137 11
imp 749 2138
imp 996 2139
all 2140
spec 1002 20 1003
spec 2141 860 2142
spec 2136 591 2143
mp 989 2144 1039
mp 740 2145 854
subst 2074 2075 1972 2133 2146
spec 193 20 250
subst 2061 997 1972 2147 2148
mp 2060 2073 2149
subst 1970 1973 1838 2059 2150
mp 1946 1969 2151
mp 559 2152 1077
subst 1837 1839 1835 1945 2153
refl 1822
law 2155
subst 1836 1822 1835 2154 2156
+ 343 860
+ 371 869
= 2159 1848
imp 1845 2160
imp 454 2161
+ 1098 878
= 2163 386
imp 1853 2164
imp 454 2165
all 2166
+ 1109 888
= 2168 213
imp 1861 2169
imp 473 2170
all 2171
all 2172
spec 1128 351 1129
spec 2173 54 2174
spec 2167 1834 2175
spec 2162 0 2176
mp 454 2177 522
mp 1841 2178 1944
= 1823 343
= 1767 1207
= 1830 1210
imp 1008 2182
imp 2181 2183
= 1787 8
+ 1787 54
= 2186 11
imp 1008 2187
imp 2185 2188
all 2189
= 1808 8
+ 1808 20
= 2192 11
imp 183 2193
imp 2191 2194
all 2195
all 2196
spec 190 1823 250
spec 2197 54 2198
spec 2190 343 2199
spec 2184 860 2200
= 1767 0
+ 54 1773
+ 54 1766
= 2204 0
= 1773 1235
= 1766 0
= 2204 992
imp 2207 2208
imp 991 2209
= 1786 0
+ 54 1786
= 2212 11
imp 2211 2213
imp 996 2214
all 2215
spec 1002 1773 1003
spec 2216 860 2217
spec 2210 1235 2218
mp 989 2219 1039
+ 55 588
+ 2221 591
+ 55 598
+ 2223 603
= 2224 1241
imp 601 2225
imp 454 2226
+ 55 609
+ 2228 614
= 2229 386
imp 612 2230
imp 454 2231
all 2232
+ 55 623
+ 2234 628
= 2235 213
imp 626 2236
imp 473 2237
all 2238
all 2239
+ 55 637
+ 2241 487
= 2242 213
imp 639 2243
imp 473 2244
all 2245
all 2246
all 2247
spec 503 588 516
spec 2248 590 2249
spec 2240 54 2250
spec 2233 347 2251
spec 2227 0 2252
mp 454 2253 522
mp 594 2254 738
= 16 2221
+ 339 598
= 328 2257
+ 2257 0
= 1766 2259
imp 744 2260
imp 2258 2261
= 282 8
= 1786 11
imp 749 2264
imp 2263 2265
all 2266
+ 296 20
= 2268 11
imp 183 2269
imp 568 2270
all 2271
all 2272
spec 190 16 250
spec 2273 20 2274
spec 2267 2221 2275
spec 2262 591 2276
= 328 0
+ 862 589
+ 861 588
= 2280 588
+ 866 598
= 2282 598
+ 870 602
= 2284 2223
imp 2283 2285
imp 454 2286
+ 875 609
= 2288 8
+ 879 613
= 2290 386
imp 2289 2291
imp 454 2292
all 2293
+ 885 623
= 2295 8
+ 889 627
= 2297 213
imp 2296 2298
imp 473 2299
all 2300
all 2301
+ 395 636
+ 2303 96
= 2304 8
+ 55 2303
+ 2306 487
= 2307 213
imp 2305 2308
imp 473 2309
all 2310
all 2311
all 2312
spec 503 861 516
spec 2313 588 2314
spec 2302 54 2315
spec 2294 588 2316
spec 2287 0 2317
mp 454 2318 522
+ 587 587
= 2320 587
+ 597 597
= 2322 597
+ 918 668
= 2324 668
imp 2323 2325
imp 357 2326
+ 608 608
= 2328 8
+ 925 676
= 2330 386
imp 2329 2331
imp 357 2332
all 2333
+ 622 622
= 2335 8
+ 933 685
= 2337 213
imp 2336 2338
imp 391 2339
all 2340
all 2341
+ 51 636
+ 2343 414
= 2344 213
imp 694 2345
imp 391 2346
all 2347
all 2348
all 2349
spec 430 587 443
spec 2350 587 2351
spec 2342 54 2352
spec 2334 587 2353
spec 2327 8 2354
mp 357 2355 449
+ 709 709
= 2357 709
imp 596 2358
imp 596 2359
= 2357 616
imp 714 2361
imp 596 2362
all 2363
= 2357 213
imp 714 2365
imp 621 2366
all 2367
all 2368
+ 709 487
= 2370 213
imp 542 2371
imp 621 2372
all 2373
all 2374
all 2375
spec 655 1 656
spec 2376 1 2377
spec 2369 1 2378
spec 2364 1 2379
spec 2360 20 2380
mp 596 2381 662
mp 596 2382 662
mp 2321 2356 2383
mp 2281 2319 2384
= 8 1041
+ 1041 0
= 328 2387
imp 183 2388
imp 2386 2389
= 282 11
imp 744 2391
imp 40 2392
all 2393
spec 190 0 250
spec 189 8 2395
spec 2394 862 2396
spec 2390 589 2397
mp 988 2398 1073
mp 741 2399 809
subst 2278 2279 2221 2385 2400
mp 2256 2277 2401
mp 740 2402 854
subst 2207 2222 1235 2255 2403
mp 2206 2220 2404
subst 2205 1236 343 1332 2405
spec 193 1773 250
subst 2202 2203 343 2406 2407
mp 2180 2201 2408
mp 989 2409 1039
subst 1831 2158 1835 2179 2410
subst 1831 1835 1822 2157 2411
mp 1828 1829 2412
intro 2413
mp 1785 1826 2414
+ 1775 0
= 2416 328
imp 2417 83
all 2418
imp 2419 83
+ 1790 0
= 2421 282
imp 2422 83
all 2423
imp 2424 83
+ 282 8
= 1796 2426
imp 2427 83
all 2428
imp 2429 83
imp 166 2430
imp 2425 2431
+ 1958 0
= 2433 296
imp 2434 83
all 2435
imp 2436 83
+ 1960 0
+ 296 8
= 2438 2439
imp 2440 83
all 2441
imp 2442 83
imp 92 2443
imp 2437 2444
all 2445
+ 203 1722
+ 2447 0
= 2448 96
imp 2449 83
all 2450
imp 2451 83
+ 2447 20
+ 2453 0
= 2454 119
imp 2455 83
all 2456
imp 2457 83
imp 92 2458
imp 2452 2459
all 2460
all 2461
spec 128 1821 250
spec 2462 16 2463
spec 2446 147 2464
spec 2432 20 2465
+ 1789 0
= 2467 8
imp 2468 83
all 2469
imp 2470 83
= 2421 21
imp 2472 83
all 2473
imp 2474 83
imp 2471 2475
imp 101 2476
spec 1682 0 1683
spec 126 130 2478
spec 2477 8 2479
mp 92 2480 250
mp 1755 2481 250
mp 2420 2466 2482
mp 1763 2483 250
mp 1781 2415 2484
mp 1772 1774 2485
intro 2486
mp 1764 1765 2487
intro 2488
intro 2489
gen 2490
gen 2491
gen 2492
spec 1759 111 2493
spec 1749 96 2494
spec 1734 20 2495
mp 116 2496 250
mp 256 2497 250
mp 246 250 2498
mp 247 1717 2499
intro 2500
= 1723 8
imp 2502 83
all 2503
imp 2504 83
imp 2505 1732
imp 166 92
all 2507
s 328
+ 2509 0
= 2510 328
imp 2511 83
all 2512
imp 2513 83
spec 143 16 250
+ 130 9
+ 2516 0
= 2517 328
imp 2518 83
all 2519
imp 2520 83
= 2510 2516
imp 2522 83
all 2523
imp 2524 83
s 282
+ 2526 0
+ 1750 130
= 2527 2528
imp 2529 83
all 2530
imp 2531 83
+ 2528 0
= 2533 8
imp 2534 83
all 2535
imp 2536 83
= 2527 8
imp 2538 83
all 2539
imp 2540 83
imp 2537 2541
imp 2532 2542
s 296
+ 2544 0
= 2545 20
imp 2546 83
all 2547
imp 2548 83
= 2545 8
imp 2550 83
all 2551
imp 2552 83
imp 92 2553
imp 2549 2554
all 2555
+ 9 147
s 16
spec 109 2558 250
spec 2556 2557 2559
spec 2543 16 2560
+ 2558 54
= 2562 2557
spec 2523 54 250
+ 2509 54
= 2565 0
+ 339 1832
+ 55 2567
= 0 2516
= 2516 0
+ 339 54
+ 51 2571
+ 349 54
+ 55 2573
+ 2572 2574
+ 2571 2573
= 2576 2567
+ 51 341
+ 55 350
+ 2578 2579
+ 55 1833
= 2580 2581
imp 1884 2582
imp 357 2583
= 1885 8
+ 55 362
+ 2012 2586
= 2587 386
imp 2585 2588
imp 357 2589
all 2590
+ 55 379
+ 2019 2592
= 2593 213
imp 1893 2594
imp 391 2595
all 2596
all 2597
+ 1105 96
= 2599 8
+ 2027 414
= 2601 213
imp 2600 2602
imp 391 2603
all 2604
all 2605
all 2606
spec 430 2571 443
spec 2607 2573 2608
spec 2598 54 2609
spec 2591 2567 2610
spec 2584 0 2611
mp 357 2612 449
spec 1918 8 1931
mp 454 2614 522
mp 1913 2615 1942
mp 2577 2613 2616
= 147 2574
= 9 2572
= 130 1971
+ 1971 0
= 2516 2621
imp 563 2622
imp 2620 2623
= 1750 8
= 2528 11
imp 569 2626
imp 2625 2627
all 2628
= 1789 8
+ 1789 20
= 2631 11
imp 183 2632
imp 2630 2633
all 2634
all 2635
spec 190 9 250
spec 2636 147 2637
spec 2629 2572 2638
spec 2624 2574 2639
= 997 0
+ 51 2573
+ 339 1
+ 51 2643
+ 2642 2644
+ 2573 2643
= 2646 2571
+ 51 350
+ 51 346
+ 2648 2649
= 2650 2578
imp 1269 2651
imp 596 2652
= 1270 8
= 2112 616
imp 2654 2655
imp 596 2656
all 2657
= 2116 213
imp 1277 2659
imp 621 2660
all 2661
all 2662
+ 396 96
= 2664 8
+ 477 487
= 2666 213
imp 2665 2667
imp 621 2668
all 2669
all 2670
all 2671
spec 655 2573 656
spec 2672 2643 2673
spec 2663 1 2674
spec 2658 2571 2675
spec 2653 0 2676
mp 596 2677 662
spec 1307 8 1327
mp 357 2679 449
mp 454 2680 522
mp 2647 2678 2681
= 8 2644
= 54 2642
+ 351 0
= 997 2685
imp 183 2686
imp 1007 2687
= 970 11
imp 744 2689
imp 996 2690
all 2691
spec 1002 8 1003
spec 2692 2642 2693
spec 2688 2644 2694
= 54 2573
spec 1011 2573 1013
spec 1017 54 1023
mp 1025 2698 1036
mp 2696 2697 2699
mp 2684 2695 2700
= 0 590
= 590 0
+ 1 2643
= 820 5
= 346 0
= 346 2
refl 2643
law 2708
subst 2707 339 8 792 2709
subst 2706 772 8 774 2710
refl 2704
law 2712
subst 2705 2643 8 2711 2713
+ 0 346
= 590 2715
refl 2644
law 2717
subst 2716 51 1 803 2718
subst 2703 2704 766 2714 2719
subst 2703 766 8 767 2720
subst 2702 2644 8 2721 2718
mp 2683 2701 2722
subst 2641 2645 2572 2682 2723
spec 193 8 250
subst 569 858 2572 2724 2725
mp 2619 2640 2726
+ 349 1
+ 55 2728
+ 2642 2729
+ 2573 2728
= 2731 2573
+ 55 587
+ 2648 2733
= 2734 2579
imp 915 2735
imp 357 2736
= 916 8
+ 458 668
= 2739 386
imp 2738 2740
imp 357 2741
all 2742
+ 467 676
= 2744 213
imp 924 2745
imp 391 2746
all 2747
all 2748
+ 477 414
= 2750 213
imp 2665 2751
imp 391 2752
all 2753
all 2754
all 2755
spec 430 2573 443
spec 2756 2728 2757
spec 2749 54 2758
spec 2743 2573 2759
spec 2737 0 2760
mp 357 2761 449
spec 959 8 982
mp 596 2763 662
mp 454 2764 522
mp 2732 2762 2765
= 0 2729
= 858 2685
imp 88 2768
imp 1007 2769
spec 1001 2642 1004
spec 2770 2729 2771
mp 2684 2772 2700
= 0 588
= 588 0
+ 0 2728
= 775 11
= 587 0
= 587 2
refl 2728
law 2780
subst 2779 349 1 838 2781
subst 2778 595 1 780 2782
refl 2776
law 2784
subst 2777 2728 1 2783 2785
+ 0 587
= 588 2787
refl 2729
law 2789
subst 2788 55 0 1067 2790
subst 2775 2776 2 2786 2791
subst 2775 2 0 1045 2792
subst 2774 2729 0 2793 2790
mp 2767 2773 2794
subst 859 2730 2574 2766 2795
subst 563 192 2574 2796 1076
mp 2618 2727 2797
subst 2570 2575 2568 2617 2798
refl 2557
law 2800
subst 2569 2557 2568 2799 2801
+ 55 2571
+ 2803 2642
+ 55 341
+ 2805 2648
= 2806 2581
imp 1884 2807
imp 454 2808
= 1887 386
imp 2585 2810
imp 454 2811
all 2812
= 1894 213
imp 1893 2814
imp 473 2815
all 2816
all 2817
+ 1153 487
= 2819 213
imp 2600 2820
imp 473 2821
all 2822
all 2823
all 2824
spec 503 2571 516
spec 2825 2573 2826
spec 2818 54 2827
spec 2813 2567 2828
spec 2809 0 2829
mp 454 2830 522
mp 2577 2831 2616
= 2558 2803
= 2509 342
+ 342 0
= 2565 2835
imp 1008 2836
imp 2834 2837
= 2526 8
+ 2526 54
= 2840 11
imp 1008 2841
imp 2839 2842
all 2843
= 2544 8
+ 2544 20
= 2846 11
imp 183 2847
imp 2845 2848
all 2849
all 2850
spec 190 2558 250
spec 2851 54 2852
spec 2844 2803 2853
spec 2838 2642 2854
= 2509 0
+ 54 16
+ 54 328
= 2858 0
+ 55 2643
+ 2642 2860
+ 55 346
+ 2648 2862
= 2863 2805
imp 1269 2864
imp 357 2865
= 1272 386
imp 2654 2867
imp 357 2868
all 2869
= 1278 213
imp 1277 2871
imp 391 2872
all 2873
all 2874
spec 2756 2643 2757
spec 2875 54 2876
spec 2870 2571 2877
spec 2866 0 2878
mp 357 2879 449
mp 2647 2880 2681
= 16 2860
= 2858 2685
imp 2278 2883
imp 1007 2884
+ 54 282
= 2886 11
imp 586 2887
imp 996 2888
all 2889
spec 1002 16 1003
spec 2890 2642 2891
spec 2885 2860 2892
mp 2684 2893 2700
+ 2729 2644
+ 2728 2643
= 2896 2643
+ 2733 2649
= 2898 2862
imp 665 2899
imp 454 2900
= 666 8
= 670 386
imp 2902 2903
imp 454 2904
all 2905
= 678 213
imp 675 2907
imp 473 2908
all 2909
all 2910
+ 622 96
= 2912 8
+ 685 487
= 2914 213
imp 2913 2915
imp 473 2916
all 2917
all 2918
all 2919
spec 503 2728 516
spec 2920 2643 2921
spec 2911 54 2922
spec 2906 2643 2923
spec 2901 0 2924
mp 454 2925 522
spec 713 8 734
mp 357 2927 449
mp 596 2928 662
mp 2897 2926 2929
= 8 588
+ 588 0
= 328 2932
imp 183 2933
imp 2931 2934
spec 2394 2729 2396
spec 2935 2644 2936
mp 2767 2937 2794
mp 2683 2938 2722
subst 2278 2895 2860 2930 2939
mp 2882 2894 2940
subst 2859 2861 2803 2881 2941
spec 193 16 250
subst 2856 2857 2803 2942 2943
mp 2833 2855 2944
mp 2684 2945 2700
subst 2566 2804 2568 2832 2946
subst 2566 2568 2557 2802 2947
mp 2563 2564 2948
intro 2949
mp 2525 2561 2950
= 2533 21
imp 2952 83
all 2953
imp 2954 83
imp 166 2955
imp 1755 2956
= 2467 96
imp 2958 83
all 2959
imp 2960 83
+ 2631 0
= 2962 119
imp 2963 83
all 2964
imp 2965 83
imp 92 2966
imp 2961 2967
all 2968
= 252 96
imp 2970 83
all 2971
imp 2972 83
+ 251 20
+ 2974 0
= 2975 119
imp 2976 83
all 2977
imp 2978 83
imp 92 2979
imp 2973 2980
all 2981
all 2982
spec 128 9 250
spec 2983 0 2984
spec 2969 147 2985
spec 2957 8 2986
mp 166 2987 250
mp 174 2988 250
mp 2521 2951 2989
mp 2514 2515 2990
intro 2991
mp 271 273 2992
intro 2993
gen 2994
gen 2995
spec 2508 111 2996
spec 2506 96 2997
mp 256 2998 250
mp 234 250 2999
mp 235 2501 3000
intro 3001
imp 1721 83
= 10 203
imp 3004 83
all 3005
imp 3006 83
imp 3003 3007
spec 176 96 250
spec 3008 111 3009
mp 249 3010 250
mp 256 3002 3011
mp 92 250 3012
intro 3013
imp 234 83
= 2467 203
imp 3016 83
all 3017
imp 3018 83
imp 240 83
= 230 202
imp 3021 83
all 3022
imp 3023 83
= 20 111
imp 3025 259
imp 3024 3026
= 1728 1735
imp 3028 83
all 3029
imp 3030 83
= 8 203
imp 3032 263
imp 3031 3033
all 3034
v n8
= 97 3036
imp 3037 83
all 3038
imp 3039 83
= 0 1735
imp 3041 92
imp 266 3042
imp 3040 3043
all 3044
all 3045
= 0 96
imp 3047 92
imp 266 3048
imp 1654 3049
all 3050
all 3051
all 3052
+ 206 8
+ 3054 20
s 3055
+ 3056 0
= 3057 3055
imp 3058 83
all 3059
imp 3060 83
+ 184 0
+ 3062 8
spec 143 3063 250
+ 184 111
+ 3065 9
+ 3066 0
= 3067 3055
imp 3068 83
all 3069
imp 3070 83
= 3057 3066
imp 3072 83
all 3073
imp 3074 83
+ 203 111
+ 3076 20
+ 3077 96
s 3078
+ 3079 0
+ 206 203
+ 3081 130
= 3080 3082
imp 3083 83
all 3084
imp 3085 83
+ 3082 0
= 3087 8
imp 3088 83
all 3089
imp 3090 83
= 3080 8
imp 3092 83
all 3093
imp 3094 83
imp 3091 3095
imp 3086 3096
+ 204 96
+ 3098 111
s 3099
+ 3100 0
= 3101 20
imp 3102 83
all 3103
imp 3104 83
= 3101 8
imp 3106 83
all 3107
imp 3108 83
imp 92 3109
imp 3105 3110
all 3111
+ 21 96
+ 3113 147
s 3063
spec 109 3115 250
spec 3112 3114 3116
spec 3097 3063 3117
+ 3115 1
= 3119 3114
spec 3073 1 250
+ 3056 1
= 3122 0
+ 55 1207
= 0 3066
= 3066 0
+ 339 360
+ 51 3127
+ 55 990
+ 3128 3129
+ 3127 990
= 3131 1207
+ 340 377
+ 195 380
+ 3133 3134
+ 340 1095
= 3135 3136
+ 51 3133
+ 55 3134
+ 3138 3139
+ 55 3136
= 3140 3141
imp 3137 3142
imp 357 3143
+ 358 394
+ 361 397
+ 3145 3146
= 3147 8
+ 51 3145
+ 55 3146
+ 3149 3150
= 3151 386
imp 3148 3152
imp 357 3153
all 3154
+ 375 410
+ 378 897
+ 3156 3157
= 3158 8
+ 51 3156
+ 55 3157
+ 3160 3161
= 3162 213
imp 3159 3163
imp 391 3164
all 3165
all 3166
* 54 1735
+ 3168 1
+ 408 3169
+ 392 3170
+ 3171 96
= 3172 8
+ 51 3171
+ 3174 414
= 3175 213
imp 3173 3176
imp 391 3177
all 3178
all 3179
all 3180
spec 430 3127 443
spec 3181 990 3182
spec 3167 54 3183
spec 3155 1207 3184
spec 3144 0 3185
mp 357 3186 449
= 381 1095
+ 1248 878
= 3189 1098
imp 3188 3190
imp 454 3191
+ 1256 888
= 3193 386
imp 399 3194
imp 454 3195
all 3196
+ 410 897
= 3198 8
+ 55 410
+ 3200 900
= 3201 213
imp 3199 3202
imp 473 3203
all 3204
all 3205
+ 3170 96
= 3207 8
+ 55 3170
+ 3209 487
= 3210 213
imp 3208 3211
imp 473 3212
all 3213
all 3214
all 3215
spec 503 360 516
spec 3216 363 3217
spec 3206 54 3218
spec 3197 366 3219
spec 3192 8 3220
mp 454 3221 522
= 464 1094
= 468 1145
imp 3223 3224
imp 454 3225
= 478 386
imp 475 3227
imp 454 3228
all 3229
+ 409 896
= 3231 8
+ 486 942
= 3233 213
imp 3232 3234
imp 473 3235
all 3236
all 3237
+ 3169 96
= 3239 8
+ 55 3169
+ 3241 487
= 3242 213
imp 3240 3243
imp 473 3244
all 3245
all 3246
all 3247
spec 503 359 516
spec 3248 362 3249
spec 3238 54 3250
spec 3230 365 3251
spec 3226 20 3252
mp 454 3253 522
spec 530 96 553
mp 454 3255 522
mp 357 3256 449
mp 456 3254 3257
mp 367 3222 3258
mp 3132 3187 3259
= 147 3129
= 3113 3128
+ 349 3133
= 3065 3263
+ 3263 0
= 3066 3265
imp 563 3266
imp 3264 3267
= 3081 8
= 3082 11
imp 569 3270
imp 3269 3271
all 3272
+ 3076 202
= 3274 8
+ 3274 20
= 3276 11
imp 183 3277
imp 3275 3278
all 3279
all 3280
spec 190 3113 250
spec 3281 147 3282
spec 3273 3128 3283
spec 3268 3129 3284
= 3065 0
+ 51 2257
+ 51 811
+ 3287 3288
+ 2257 811
= 3290 3127
+ 340 609
+ 195 610
+ 3292 3293
= 3294 3133
+ 51 3292
+ 51 3293
+ 3296 3297
= 3298 3138
imp 3295 3299
imp 596 3300
+ 358 623
+ 361 624
+ 3302 3303
= 3304 8
+ 51 3302
+ 51 3303
+ 3306 3307
= 3308 616
imp 3305 3309
imp 596 3310
all 3311
+ 375 637
+ 378 1376
+ 3313 3314
= 3315 8
+ 51 3313
+ 51 3314
+ 3317 3318
= 3319 213
imp 3316 3320
imp 621 3321
all 3322
all 3323
* 1 1735
+ 3325 1
+ 408 3326
+ 392 3327
+ 3328 96
= 3329 8
+ 51 3328
+ 3331 487
= 3332 213
imp 3330 3333
imp 621 3334
all 3335
all 3336
all 3337
spec 655 2257 656
spec 3338 811 3339
spec 3324 1 3340
spec 3312 3127 3341
spec 3301 0 3342
mp 596 3343 662
= 611 377
= 2229 1248
imp 3345 3346
imp 454 3347
= 2235 386
imp 626 3349
imp 454 3350
all 3351
+ 637 1376
= 3353 8
+ 2241 1499
= 3355 213
imp 3354 3356
imp 473 3357
all 3358
all 3359
+ 3327 96
= 3361 8
+ 55 3327
+ 3363 487
= 3364 213
imp 3362 3365
imp 473 3366
all 3367
all 3368
all 3369
spec 503 598 516
spec 3370 599 3371
spec 3360 54 3372
spec 3352 360 3373
spec 3348 8 3374
mp 454 3375 522
= 674 376
= 678 466
imp 3377 3378
imp 454 3379
= 687 386
imp 684 3381
imp 454 3382
all 3383
+ 636 409
= 3385 8
+ 695 1416
= 3387 213
imp 3386 3388
imp 473 3389
all 3390
all 3391
+ 3326 96
= 3393 8
+ 55 3326
+ 3395 487
= 3396 213
imp 3394 3397
imp 473 3398
all 3399
all 3400
all 3401
spec 503 597 516
spec 3402 359 3403
spec 3392 54 3404
spec 3384 359 3405
spec 3380 20 3406
mp 454 3407 522
spec 713 96 734
mp 357 3409 449
mp 596 3410 662
mp 667 3408 3411
mp 601 3376 3412
mp 3291 3344 3413
= 96 3288
= 21 3287
+ 349 3292
= 184 3417
+ 3417 0
= 3065 3419
imp 749 3420
imp 3418 3421
= 203 0
= 3081 11
imp 3423 3424
imp 207 3425
all 3426
= 3076 8
= 3077 11
imp 183 3429
imp 3428 3430
all 3431
all 3432
spec 190 21 250
spec 3433 96 3434
spec 3427 3287 3435
spec 3422 3288 3436
= 184 0
+ 51 742
+ 51 1041
+ 3439 3440
+ 742 1041
= 3442 2257
+ 195 609
+ 340 875
+ 3444 3445
= 3446 3292
+ 51 3444
+ 51 3445
+ 3448 3449
= 3450 3296
imp 3447 3451
imp 596 3452
+ 361 623
+ 358 885
+ 3454 3455
= 3456 8
+ 51 3454
+ 51 3455
+ 3458 3459
= 3460 616
imp 3457 3461
imp 596 3462
all 3463
+ 378 637
+ 375 2303
+ 3465 3466
= 3467 8
+ 51 3465
+ 51 3466
+ 3469 3470
= 3471 213
imp 3468 3472
imp 621 3473
all 3474
all 3475
+ 395 3327
+ 3477 96
= 3478 8
+ 51 3477
+ 3480 487
= 3481 213
imp 3479 3482
imp 621 3483
all 3484
all 3485
all 3486
spec 655 742 656
spec 3487 1041 3488
spec 3476 1 3489
spec 3464 2257 3490
spec 3453 0 3491
mp 596 3492 662
+ 598 866
= 3494 598
+ 609 875
= 3496 609
+ 613 879
= 3498 2228
imp 3497 3499
imp 357 3500
+ 623 885
= 3502 8
+ 627 889
= 3504 386
imp 3503 3505
imp 357 3506
all 3507
+ 637 2303
= 3509 8
+ 640 2306
= 3511 213
imp 3510 3512
imp 391 3513
all 3514
all 3515
+ 51 3327
+ 3517 414
= 3518 213
imp 3362 3519
imp 391 3520
all 3521
all 3522
all 3523
spec 430 598 443
spec 3524 866 3525
spec 3516 54 3526
spec 3508 598 3527
spec 3501 8 3528
mp 357 3529 449
= 2328 608
+ 676 925
= 3532 676
imp 3531 3533
imp 454 3534
+ 685 933
= 3536 386
imp 2336 3537
imp 454 3538
all 3539
+ 636 636
= 3541 8
+ 695 2343
= 3543 213
imp 3542 3544
imp 473 3545
all 3546
all 3547
spec 3402 597 3403
spec 3548 54 3549
spec 3540 597 3550
spec 3535 20 3551
mp 454 3552 522
spec 2360 96 2380
mp 596 3554 662
mp 596 3555 662
mp 2323 3553 3556
mp 3495 3530 3557
mp 3443 3493 3558
= 8 3440
= 20 3439
+ 349 3444
= 96 3562
+ 3562 0
= 184 3564
imp 183 3565
imp 3563 3566
= 206 11
imp 744 3568
imp 754 3569
all 3570
spec 1554 8 1555
spec 3571 3439 3572
spec 3567 3440 3573
= 0 3562
= 3562 0
+ 1 742
+ 1 3444
= 3578 5
= 3444 0
+ 1 609
= 3581 5
= 609 0
+ 96 608
= 3584 97
= 608 0
= 608 2
spec 52 96 250
refl 597
law 3589
subst 3587 361 1 3588 3590
subst 3586 595 1 780 3591
refl 776
law 3593
subst 3585 597 1 3592 3594
+ 0 608
= 609 3596
refl 598
law 3598
subst 3597 340 20 828 3599
subst 3583 776 824 3595 3600
subst 3583 824 20 826 3601
refl 769
law 3603
subst 3582 598 20 3602 3604
+ 0 609
= 3444 3606
refl 742
law 3608
subst 3607 349 1 838 3609
subst 3580 769 814 3605 3610
subst 3580 814 20 815 3611
refl 3577
law 3613
subst 3579 742 20 3612 3614
+ 0 3444
= 3562 3616
refl 3439
law 3618
subst 3617 51 1 803 3619
subst 3576 3577 814 3615 3620
subst 3576 814 20 815 3621
subst 3575 3439 20 3622 3619
mp 3561 3574 3623
+ 349 3445
= 0 3625
= 3625 0
+ 1 1041
+ 1 3445
= 3629 5
= 3445 0
+ 20 875
= 3632 28
= 875 0
+ 1 608
= 3635 5
refl 1051
law 3637
subst 3636 597 1 3592 3638
= 875 3596
refl 866
law 3641
subst 3640 195 1 782 3642
subst 3634 1051 595 3639 3643
subst 3634 595 1 780 3644
refl 1047
law 3646
subst 3633 866 1 3645 3647
+ 0 875
= 3445 3649
refl 1041
law 3651
subst 3650 339 8 792 3652
subst 3631 1047 772 3648 3653
subst 3631 772 8 774 3654
refl 3628
law 3656
subst 3630 1041 8 3655 3657
+ 0 3445
= 3625 3659
refl 3440
law 3661
subst 3660 51 1 803 3662
subst 3627 3628 766 3658 3663
subst 3627 766 8 767 3664
subst 3626 3440 8 3665 3662
mp 3560 3624 3666
subst 3438 3441 3287 3559 3667
mp 3416 3437 3668
+ 349 3293
= 0 3670
= 3670 0
spec 6 96 250
+ 1 811
+ 1 3293
= 3675 5
= 3293 0
+ 1 610
= 3678 5
= 610 0
+ 1 376
= 3681 5
= 376 0
+ 96 1
add0 96
law 3685
= 376 2
spec 56 96 250
refl 359
law 3689
subst 3687 358 96 3688 3690
subst 3683 3684 96 3686 3691
refl 821
law 3693
subst 3682 359 96 3692 3694
+ 0 376
= 610 3696
refl 599
law 3698
subst 3697 195 1 782 3699
subst 3680 821 541 3695 3700
subst 3680 541 96 3673 3701
refl 817
law 3703
subst 3679 599 96 3702 3704
+ 0 610
= 3293 3706
refl 811
law 3708
subst 3707 349 1 838 3709
subst 3677 817 541 3705 3710
subst 3677 541 96 3673 3711
refl 3674
law 3713
subst 3676 811 96 3712 3714
+ 0 3293
= 3670 3716
refl 3288
law 3718
subst 3717 51 1 803 3719
subst 3672 3674 541 3715 3720
subst 3672 541 96 3673 3721
subst 3671 3288 96 3722 3719
mp 3415 3669 3723
subst 3286 3289 3128 3414 3724
mp 3262 3285 3725
+ 51 990
+ 349 866
+ 55 3728
+ 3727 3729
+ 990 3728
= 3731 990
+ 195 875
+ 3134 3733
= 3734 3134
+ 51 3134
+ 55 3733
+ 3736 3737
= 3738 3139
imp 3735 3739
imp 357 3740
+ 361 885
+ 3146 3742
= 3743 8
+ 51 3146
+ 55 3742
+ 3745 3746
= 3747 386
imp 3744 3748
imp 357 3749
all 3750
+ 378 2303
+ 3157 3752
= 3753 8
+ 51 3157
+ 55 3752
+ 3755 3756
= 3757 213
imp 3754 3758
imp 391 3759
all 3760
all 3761
+ 3325 54
+ 635 3763
+ 395 3764
+ 3765 96
= 3766 8
+ 51 3765
+ 3768 414
= 3769 213
imp 3767 3770
imp 391 3771
all 3772
all 3773
all 3774
spec 430 990 443
spec 3775 3728 3776
spec 3762 54 3777
spec 3751 990 3778
spec 3741 0 3779
mp 357 3780 449
= 876 380
+ 878 1099
= 3783 878
imp 3782 3784
imp 596 3785
+ 888 1110
= 3787 616
imp 887 3788
imp 596 3789
all 3790
+ 897 2303
= 3792 8
+ 51 2303
+ 900 3794
= 3795 213
imp 3793 3796
imp 621 3797
all 3798
all 3799
+ 3764 96
= 3801 8
+ 51 3764
+ 3803 487
= 3804 213
imp 3802 3805
imp 621 3806
all 3807
all 3808
all 3809
spec 655 363 656
spec 3810 866 3811
spec 3800 1 3812
spec 3791 363 3813
spec 3786 8 3814
mp 596 3815 662
= 923 379
= 926 467
imp 3817 3818
imp 596 3819
= 934 616
imp 932 3821
imp 596 3822
all 3823
+ 896 636
= 3825 8
+ 942 2343
= 3827 213
imp 3826 3828
imp 621 3829
all 3830
all 3831
+ 3763 96
= 3833 8
+ 51 3763
+ 3835 487
= 3836 213
imp 3834 3837
imp 621 3838
all 3839
all 3840
all 3841
spec 655 362 656
spec 3842 597 3843
spec 3832 1 3844
spec 3824 362 3845
spec 3820 20 3846
mp 596 3847 662
spec 959 96 982
mp 596 3849 662
mp 454 3850 522
mp 917 3848 3851
mp 868 3816 3852
mp 3732 3781 3853
= 0 3729
= 54 3727
+ 349 3134
= 54 3857
+ 3857 0
= 858 3859
imp 88 3860
imp 3858 3861
spec 1001 3727 1004
spec 3862 3729 3863
spec 1011 990 1013
= 54 363
spec 1017 363 1023
= 54 362
spec 1027 362 1033
= 54 1028
imp 1008 3870
+ 395 0
= 8 3872
imp 88 3873
all 3874
spec 200 96 250
spec 3875 54 3876
spec 3871 54 3877
mp 1025 3878 1036
mp 3868 3869 3879
mp 3866 3867 3880
mp 991 3865 3881
mp 3856 3864 3882
+ 339 3733
= 0 3884
= 3884 0
+ 0 3728
+ 8 3733
= 3888 11
= 3733 0
+ 1 866
+ 1 875
= 3892 5
refl 3891
law 3894
subst 3893 866 1 3645 3895
= 3733 3649
refl 3728
law 3898
subst 3897 349 1 838 3899
subst 3890 3891 595 3896 3900
subst 3890 595 1 780 3901
refl 3887
law 3903
subst 3889 3728 1 3902 3904
+ 0 3733
= 3884 3906
refl 3729
law 3908
subst 3907 55 0 1067 3909
subst 3886 3887 2 3905 3910
subst 3886 2 0 1045 3911
subst 3885 3729 0 3912 3909
mp 3855 3883 3913
subst 859 3730 3129 3854 3914
subst 563 192 3129 3915 1076
mp 3261 3726 3916
subst 3126 3130 3124 3260 3917
refl 3114
law 3919
subst 3125 3114 3124 3918 3920
+ 51 3728
+ 3124 3922
+ 1207 3728
= 3924 1207
+ 3136 3733
= 3926 3136
+ 51 3733
+ 3141 3928
= 3929 3141
imp 3927 3930
imp 454 3931
+ 358 1106
+ 3933 3742
= 3934 8
+ 55 3933
+ 51 3742
+ 3936 3937
= 3938 386
imp 3935 3939
imp 454 3940
all 3941
+ 375 1118
+ 3943 3752
= 3944 8
+ 55 3943
+ 51 3752
+ 3946 3947
= 3948 213
imp 3945 3949
imp 473 3950
all 3951
all 3952
+ 3168 54
+ 408 3954
+ 392 3955
+ 3956 96
= 3957 8
+ 55 3956
+ 3959 487
= 3960 213
imp 3958 3961
imp 473 3962
all 3963
all 3964
all 3965
spec 503 1207 516
spec 3966 3728 3967
spec 3953 54 3968
spec 3942 1207 3969
spec 3932 0 3970
mp 454 3971 522
= 1096 1095
= 1100 1098
imp 3973 3974
imp 454 3975
= 1111 386
imp 1108 3977
imp 454 3978
all 3979
+ 1118 2303
= 3981 8
+ 1121 3794
= 3983 213
imp 3982 3984
imp 473 3985
all 3986
all 3987
+ 3955 96
= 3989 8
+ 55 3955
+ 3991 487
= 3992 213
imp 3990 3993
imp 473 3994
all 3995
all 3996
all 3997
spec 503 366 516
spec 3998 866 3999
spec 3988 54 4000
spec 3980 366 4001
spec 3976 8 4002
mp 454 4003 522
= 1143 1094
= 1146 1145
imp 4005 4006
imp 454 4007
= 1154 386
imp 1152 4009
imp 454 4010
all 4011
+ 1117 636
= 4013 8
+ 1162 2343
= 4015 213
imp 4014 4016
imp 473 4017
all 4018
all 4019
+ 3954 96
= 4021 8
+ 55 3954
+ 4023 487
= 4024 213
imp 4022 4025
imp 473 4026
all 4027
all 4028
all 4029
spec 503 365 516
spec 4030 597 4031
spec 4020 54 4032
spec 4012 365 4033
spec 4008 20 4034
mp 454 4035 522
spec 1179 96 1199
mp 454 4037 522
mp 454 4038 522
mp 1138 4036 4039
mp 1088 4004 4040
mp 3925 3972 4041
= 1 3922
= 3115 3124
+ 339 3136
= 3056 4045
+ 4045 0
= 3122 4047
imp 1209 4048
imp 4046 4049
= 3079 8
+ 3079 1
= 4052 11
imp 1209 4053
imp 4051 4054
all 4055
= 3100 8
+ 3100 20
= 4058 11
imp 183 4059
imp 4057 4060
all 4061
all 4062
spec 190 3115 250
spec 4063 1 4064
spec 4056 3124 4065
spec 4050 3922 4066
= 3056 0
+ 54 3063
+ 54 3055
= 4070 0
+ 55 3127
+ 3727 4072
+ 990 3127
= 4074 1207
+ 3134 3133
= 4076 3136
+ 55 3133
+ 3736 4078
= 4079 3141
imp 4077 4080
imp 357 4081
+ 3146 3145
= 4083 8
+ 55 3145
+ 3745 4085
= 4086 386
imp 4084 4087
imp 357 4088
all 4089
+ 3157 3156
= 4091 8
+ 55 3156
+ 3755 4093
= 4094 213
imp 4092 4095
imp 391 4096
all 4097
all 4098
spec 3775 3127 3776
spec 4099 54 4100
spec 4090 1207 4101
spec 4082 0 4102
mp 357 4103 449
= 1246 1095
= 1249 1098
imp 4105 4106
imp 357 4107
= 1257 386
imp 1255 4109
imp 357 4110
all 4111
+ 897 410
= 4113 8
+ 900 3200
= 4115 213
imp 4114 4116
imp 391 4117
all 4118
all 4119
+ 3803 414
= 4121 213
imp 3802 4122
imp 391 4123
all 4124
all 4125
all 4126
spec 430 363 443
spec 4127 360 4128
spec 4120 54 4129
spec 4112 366 4130
spec 4108 8 4131
mp 357 4132 449
= 1276 1094
= 1278 1145
imp 4134 4135
imp 357 4136
= 1285 386
imp 1284 4138
imp 357 4139
all 4140
+ 896 409
= 4142 8
+ 942 486
= 4144 213
imp 4143 4145
imp 391 4146
all 4147
all 4148
+ 3835 414
= 4150 213
imp 3834 4151
imp 391 4152
all 4153
all 4154
all 4155
spec 430 362 443
spec 4156 359 4157
spec 4149 54 4158
spec 4141 365 4159
spec 4137 20 4160
mp 357 4161 449
spec 1307 96 1327
mp 357 4163 449
mp 454 4164 522
mp 1271 4162 4165
mp 1240 4133 4166
mp 4075 4104 4167
= 3063 4072
= 3055 0
= 4070 3859
imp 4170 4171
imp 3858 4172
= 3078 0
+ 54 3078
= 4175 11
imp 4174 4176
imp 996 4177
all 4178
spec 1002 3063 1003
spec 4179 3727 4180
spec 4173 4072 4181
mp 3856 4182 3882
+ 55 561
+ 4184 3440
+ 561 1041
= 4186 3127
+ 195 377
+ 4188 3445
= 4189 3133
+ 55 4188
+ 4191 3449
= 4192 4078
imp 4190 4193
imp 454 4194
+ 361 394
+ 4196 3455
= 4197 8
+ 55 4196
+ 4199 3459
= 4200 386
imp 4198 4201
imp 454 4202
all 4203
+ 378 410
+ 4205 3466
= 4206 8
+ 55 4205
+ 4208 3470
= 4209 213
imp 4207 4210
imp 473 4211
all 4212
all 4213
+ 395 3170
+ 4215 96
= 4216 8
+ 55 4215
+ 4218 487
= 4219 213
imp 4217 4220
imp 473 4221
all 4222
all 4223
all 4224
spec 503 561 516
spec 4225 1041 4226
spec 4214 54 4227
spec 4204 3127 4228
spec 4195 0 4229
mp 454 4230 522
+ 360 866
= 4232 360
+ 377 875
= 4234 377
+ 383 879
= 4236 1248
imp 4235 4237
imp 357 4238
+ 394 885
= 4240 8
+ 400 889
= 4242 386
imp 4241 4243
imp 357 4244
all 4245
+ 410 2303
= 4247 8
+ 413 2306
= 4249 213
imp 4248 4250
imp 391 4251
all 4252
all 4253
+ 51 3170
+ 4255 414
= 4256 213
imp 3208 4257
imp 391 4258
all 4259
all 4260
all 4261
spec 430 360 443
spec 4262 866 4263
spec 4254 54 4264
spec 4246 360 4265
spec 4239 8 4266
mp 357 4267 449
= 1401 376
+ 466 925
= 4270 466
imp 4269 4271
imp 454 4272
+ 476 933
= 4274 386
imp 1409 4275
imp 454 4276
all 4277
+ 409 636
= 4279 8
+ 486 2343
= 4281 213
imp 4280 4282
imp 473 4283
all 4284
all 4285
spec 3248 597 3249
spec 4286 54 4287
spec 4278 359 4288
spec 4273 20 4289
mp 454 4290 522
spec 1433 96 1445
mp 454 4292 522
mp 596 4293 662
mp 1396 4291 4294
mp 4233 4268 4295
mp 4187 4231 4296
= 3062 4184
+ 339 4188
= 3054 4299
+ 4299 0
= 3055 4301
imp 183 4302
imp 4300 4303
= 3077 8
= 3078 11
imp 744 4306
imp 4305 4307
all 4308
= 3098 8
+ 3098 20
= 4311 11
imp 183 4312
imp 4310 4313
all 4314
all 4315
spec 190 3062 250
spec 4316 8 4317
spec 4309 4184 4318
spec 4304 3440 4319
= 3054 0
+ 51 561
+ 4322 3729
+ 561 3728
= 4324 561
+ 4188 3733
= 4326 4188
+ 51 4188
+ 4328 3737
= 4329 4191
imp 4327 4330
imp 357 4331
+ 4196 3742
= 4333 8
+ 51 4196
+ 4335 3746
= 4336 386
imp 4334 4337
imp 357 4338
all 4339
+ 4205 3752
= 4341 8
+ 51 4205
+ 4343 3756
= 4344 213
imp 4342 4345
imp 391 4346
all 4347
all 4348
+ 51 4215
+ 4350 414
= 4351 213
imp 4217 4352
imp 391 4353
all 4354
all 4355
all 4356
spec 430 561 443
spec 4357 3728 4358
spec 4349 54 4359
spec 4340 561 4360
spec 4332 0 4361
mp 357 4362 449
+ 383 1099
= 4364 383
imp 4235 4365
imp 596 4366
+ 400 1110
= 4368 616
imp 4241 4369
imp 596 4370
all 4371
+ 413 3794
= 4373 213
imp 4248 4374
imp 621 4375
all 4376
all 4377
+ 4255 487
= 4379 213
imp 3208 4380
imp 621 4381
all 4382
all 4383
all 4384
spec 655 360 656
spec 4385 866 4386
spec 4378 1 4387
spec 4372 360 4388
spec 4367 8 4389
mp 596 4390 662
mp 4233 4391 4295
mp 4325 4363 4392
= 184 4322
+ 349 4188
= 206 4395
+ 4395 0
= 3054 4397
imp 88 4398
imp 4396 4399
= 204 8
+ 204 20
= 4402 11
imp 183 4403
imp 4401 4404
all 4405
all 4406
spec 190 184 250
spec 4407 0 4408
spec 3432 4322 4409
spec 4400 3729 4410
= 206 0
+ 3288 3439
+ 811 742
= 4414 561
+ 3293 3444
= 4416 4188
+ 3297 3448
= 4418 4328
imp 4417 4419
imp 596 4420
+ 3303 3454
= 4422 8
+ 3307 3458
= 4424 616
imp 4423 4425
imp 596 4426
all 4427
+ 3314 3465
= 4429 8
+ 3318 3469
= 4431 213
imp 4430 4432
imp 621 4433
all 4434
all 4435
+ 635 3169
+ 395 4437
+ 4438 96
= 4439 8
+ 51 4438
+ 4441 487
= 4442 213
imp 4440 4443
imp 621 4444
all 4445
all 4446
all 4447
spec 655 811 656
spec 4448 742 4449
spec 4436 1 4450
spec 4428 561 4451
spec 4421 0 4452
mp 596 4453 662
= 1359 377
+ 614 613
= 4456 383
imp 4455 4457
imp 596 4458
+ 628 627
= 4460 616
imp 1368 4461
imp 596 4462
all 4463
+ 1376 637
= 4465 8
+ 1499 640
= 4467 213
imp 4466 4468
imp 621 4469
all 4470
all 4471
+ 4437 96
= 4473 8
+ 51 4437
+ 4475 487
= 4476 213
imp 4474 4477
imp 621 4478
all 4479
all 4480
all 4481
spec 655 599 656
spec 4482 598 4483
spec 4472 1 4484
spec 4464 360 4485
spec 4459 8 4486
mp 596 4487 662
= 1403 466
imp 4269 4489
imp 357 4490
= 1410 386
imp 1409 4492
imp 357 4493
all 4494
+ 1416 695
= 4496 213
imp 4280 4497
imp 391 4498
all 4499
all 4500
+ 51 3169
+ 4502 414
= 4503 213
imp 3240 4504
imp 391 4505
all 4506
all 4507
all 4508
spec 430 359 443
spec 4509 597 4510
spec 4501 54 4511
spec 4495 359 4512
spec 4491 20 4513
mp 357 4514 449
mp 1396 4515 4294
mp 1353 4488 4516
mp 4415 4454 4517
= 111 3670
+ 3670 0
= 206 4520
imp 744 4521
imp 4519 4522
= 3076 11
imp 749 4524
imp 1548 4525
all 4526
= 202 8
+ 202 20
= 4529 11
imp 183 4530
imp 4528 4531
all 4532
all 4533
spec 190 96 250
spec 4534 20 4535
spec 4527 3288 4536
spec 4523 3439 4537
mp 3415 4538 3723
mp 3561 4539 3623
subst 4412 4413 4322 4518 4540
mp 4394 4411 4541
mp 3855 4542 3913
subst 4321 4323 4184 4393 4543
mp 4298 4320 4544
mp 3560 4545 3666
subst 4170 4185 4072 4297 4546
mp 4169 4183 4547
subst 4071 4073 3124 4168 4548
spec 193 3063 250
subst 4068 4069 3124 4549 4550
mp 4044 4067 4551
= 1 3728
spec 1572 3728 1573
= 1 866
spec 1577 866 1578
= 1 597
spec 1582 597 1583
= 1 1028
imp 1209 4559
spec 3875 1 3876
spec 4560 1 4561
mp 1580 4562 1586
mp 4557 4558 4563
mp 4555 4556 4564
mp 4553 4554 4565
mp 4043 4552 4566
subst 3123 3923 3124 4042 4567
subst 3123 3124 3114 3921 4568
mp 3120 3121 4569
intro 4570
mp 3075 3118 4571
+ 3065 0
= 4573 3054
imp 4574 83
all 4575
imp 4576 83
+ 3081 0
= 4578 3077
imp 4579 83
all 4580
imp 4581 83
+ 3077 8
= 3087 4583
imp 4584 83
all 4585
imp 4586 83
imp 166 4587
imp 4582 4588
+ 3274 0
= 4590 3098
imp 4591 83
all 4592
imp 4593 83
+ 3276 0
+ 3098 8
= 4595 4596
imp 4597 83
all 4598
imp 4599 83
imp 92 4600
imp 4594 4601
all 4602
+ 204 1735
+ 4604 0
= 4605 96
imp 4606 83
all 4607
imp 4608 83
+ 4604 20
+ 4610 0
= 4611 119
imp 4612 83
all 4613
imp 4614 83
imp 92 4615
imp 4609 4616
all 4617
all 4618
spec 128 3113 250
spec 4619 3062 4620
spec 4603 147 4621
spec 4589 8 4622
= 3062 206
imp 4624 83
all 4625
imp 4626 83
+ 206 0
= 4628 3076
imp 4629 83
all 4630
imp 4631 83
+ 3076 8
= 4578 4633
imp 4634 83
all 4635
imp 4636 83
imp 1721 4637
imp 4632 4638
+ 3076 0
= 4640 204
imp 4641 83
all 4642
imp 4643 83
+ 3077 0
+ 204 8
= 4645 4646
imp 4647 83
all 4648
imp 4649 83
imp 92 4650
imp 4644 4651
all 4652
+ 204 0
= 4654 96
imp 4655 83
all 4656
imp 4657 83
+ 4402 0
= 4659 119
imp 4660 83
all 4661
imp 4662 83
imp 92 4663
imp 4658 4664
all 4665
all 4666
spec 128 21 250
spec 4667 184 4668
spec 4653 96 4669
spec 4639 0 4670
= 4628 1666
imp 4672 83
all 4673
imp 4674 83
imp 105 4675
imp 227 4676
+ 202 8
= 1674 4678
imp 4679 83
all 4680
imp 4681 83
imp 92 4682
imp 3024 4683
all 4684
= 1728 96
imp 4686 83
all 4687
imp 4688 83
+ 4529 0
= 4690 119
imp 4691 83
all 4692
imp 4693 83
imp 92 4694
imp 4689 4695
all 4696
all 4697
spec 128 20 250
spec 4698 96 4699
spec 4685 8 4700
spec 4677 20 4701
mp 1654 4702 250
mp 1650 4703 1690
mp 4627 4671 4704
imp 749 1721
spec 94 96 250
spec 4706 0 4707
subst 1695 0 96 250 1697
mp 744 4708 4709
mp 1658 4705 4710
mp 4577 4623 4711
mp 174 4712 250
mp 3071 4572 4713
mp 3061 3064 4714
intro 4715
mp 271 273 4716
intro 4717
intro 4718
intro 4719
gen 4720
gen 4721
gen 4722
gen 4723
spec 3053 111 4724
spec 3046 96 4725
spec 3035 8 4726
spec 3027 0 4727
mp 227 4728 250
mp 228 4729 250
mp 247 4730 250
intro 4731
spec 2506 20 2997
mp 2973 4733 250
mp 246 250 4734
mp 247 4732 4735
intro 4736
imp 1658 83
= 10 111
imp 4739 83
all 4740
imp 4741 83
imp 4738 4742
spec 176 20 250
spec 4743 111 4744
mp 3020 4745 250
mp 2973 4737 4746
mp 92 250 4747
intro 4748
imp 3047 105
imp 3025 4750
imp 234 4751
= 1728 203
imp 4753 83
all 4754
imp 4755 83
imp 247 92
imp 3032 4757
imp 4756 4758
all 4759
= 1742 96
imp 4761 83
all 4762
imp 4763 83
imp 261 267
imp 4764 4765
all 4766
all 4767
imp 228 267
imp 116 4769
all 4770
all 4771
all 4772
+ 2439 20
s 4774
+ 4775 0
= 4776 4774
imp 4777 83
all 4778
imp 4779 83
+ 1596 8
spec 143 4781 250
+ 293 9
+ 4783 0
= 4784 4774
imp 4785 83
all 4786
imp 4787 83
= 4776 4783
imp 4789 83
all 4790
imp 4791 83
+ 576 96
s 4793
+ 4794 0
+ 314 130
= 4795 4796
imp 4797 83
all 4798
imp 4799 83
+ 4796 0
= 4801 8
imp 4802 83
all 4803
imp 4804 83
= 4795 8
imp 4806 83
all 4807
imp 4808 83
imp 4805 4809
imp 4800 4810
+ 1627 96
+ 4812 111
s 4813
+ 4814 0
= 4815 20
imp 4816 83
all 4817
imp 4818 83
= 4815 8
imp 4820 83
all 4821
imp 4822 83
imp 92 4823
imp 4819 4824
all 4825
+ 274 147
s 4781
spec 109 4828 250
spec 4826 4827 4829
spec 4811 4781 4830
+ 4828 1
= 4832 4827
spec 4790 1 250
+ 4775 1
= 4835 0
= 0 4783
= 4783 0
= 274 3128
= 293 3263
= 4783 3265
imp 563 4841
imp 4840 4842
= 314 8
= 4796 11
imp 569 4845
imp 4844 4846
all 4847
+ 202 111
+ 4849 203
= 4850 8
+ 4850 20
= 4852 11
imp 183 4853
imp 4851 4854
all 4855
all 4856
spec 190 274 250
spec 4857 147 4858
spec 4848 3128 4859
spec 4843 3129 4860
+ 51 1452
+ 4862 3439
+ 1452 742
= 4864 3127
+ 340 610
+ 4866 3444
= 4867 3133
+ 51 4866
+ 4869 3448
= 4870 3138
imp 4868 4871
imp 596 4872
+ 358 624
+ 4874 3454
= 4875 8
+ 51 4874
+ 4877 3458
= 4878 616
imp 4876 4879
imp 596 4880
all 4881
+ 375 1376
+ 4883 3465
= 4884 8
+ 51 4883
+ 4886 3469
= 4887 213
imp 4885 4888
imp 621 4889
all 4890
all 4891
+ 392 4437
+ 4893 96
= 4894 8
+ 51 4893
+ 4896 487
= 4897 213
imp 4895 4898
imp 621 4899
all 4900
all 4901
all 4902
spec 655 1452 656
spec 4903 742 4904
spec 4892 1 4905
spec 4882 3127 4906
spec 4873 0 4907
mp 596 4908 662
= 1362 1248
imp 4455 4910
imp 454 4911
= 1370 386
imp 1368 4913
imp 454 4914
all 4915
+ 1379 640
= 4917 213
imp 4466 4918
imp 473 4919
all 4920
all 4921
+ 55 4437
+ 4923 487
= 4924 213
imp 4474 4925
imp 473 4926
all 4927
all 4928
all 4929
spec 503 599 516
spec 4930 598 4931
spec 4922 54 4932
spec 4916 360 4933
spec 4912 8 4934
mp 454 4935 522
mp 1353 4936 4516
mp 4865 4909 4937
= 119 4862
+ 349 4866
= 117 4940
+ 4940 0
= 293 4942
imp 744 4943
imp 4941 4944
= 314 11
imp 749 4946
imp 1463 4947
all 4948
= 4849 8
+ 4849 20
= 4951 11
imp 183 4952
imp 4950 4953
all 4954
all 4955
spec 190 119 250
spec 4956 20 4957
spec 4949 4862 4958
spec 4945 3439 4959
= 117 0
+ 3288 3440
+ 811 1041
= 4963 1452
+ 3293 3445
= 4965 4866
+ 3297 3449
= 4967 4869
imp 4966 4968
imp 596 4969
+ 3303 3455
= 4971 8
+ 3307 3459
= 4973 616
imp 4972 4974
imp 596 4975
all 4976
+ 3314 3466
= 4978 8
+ 3318 3470
= 4980 213
imp 4979 4981
imp 621 4982
all 4983
all 4984
spec 4448 1041 4449
spec 4985 1 4986
spec 4977 1452 4987
spec 4970 0 4988
mp 596 4989 662
= 1484 610
= 1486 1361
imp 4991 4992
imp 357 4993
= 1493 386
imp 1492 4995
imp 357 4996
all 4997
+ 1376 2303
= 4999 8
+ 1499 2306
= 5001 213
imp 5000 5002
imp 391 5003
all 5004
all 5005
+ 4475 414
= 5007 213
imp 4474 5008
imp 391 5009
all 5010
all 5011
all 5012
spec 430 599 443
spec 5013 866 5014
spec 5006 54 5015
spec 4998 599 5016
spec 4994 8 5017
mp 357 5018 449
= 1517 677
imp 4269 5020
imp 596 5021
= 1522 616
imp 1409 5023
imp 596 5024
all 5025
+ 1416 2343
= 5027 213
imp 4280 5028
imp 621 5029
all 5030
all 5031
+ 4502 487
= 5033 213
imp 3240 5034
imp 621 5035
all 5036
all 5037
all 5038
spec 655 359 656
spec 5039 597 5040
spec 5032 1 5041
spec 5026 359 5042
spec 5022 20 5043
mp 596 5044 662
mp 1396 5045 4294
mp 1479 5019 5046
mp 4964 4990 5047
= 117 4520
imp 183 5049
imp 4519 5050
= 313 11
imp 744 5052
imp 1548 5053
all 5054
spec 4534 8 4535
spec 5055 3288 5056
spec 5051 3440 5057
mp 3415 5058 3723
mp 3560 5059 3666
subst 4961 4962 4862 5048 5060
mp 4939 4960 5061
mp 3561 5062 3623
subst 1338 4863 3128 4938 5063
mp 4839 4861 5064
mp 3261 5065 3916
subst 4838 3130 3124 3260 5066
refl 4827
law 5068
subst 4837 4827 3124 5067 5069
= 4828 3124
= 4775 4045
= 4835 4047
imp 1209 5073
imp 5072 5074
= 4794 8
+ 4794 1
= 5077 11
imp 1209 5078
imp 5076 5079
all 5080
= 4814 8
+ 4814 20
= 5083 11
imp 183 5084
imp 5082 5085
all 5086
all 5087
spec 190 4828 250
spec 5088 1 5089
spec 5081 3124 5090
spec 5075 3922 5091
= 4775 0
+ 54 4781
+ 54 4774
= 5095 0
= 4781 4072
= 4774 0
= 5095 3859
imp 5098 5099
imp 3858 5100
= 4793 0
+ 54 4793
= 5103 11
imp 5102 5104
imp 996 5105
all 5106
spec 1002 4781 1003
spec 5107 3727 5108
spec 5101 4072 5109
mp 3856 5110 3882
= 1596 4184
= 2439 4299
= 4774 4301
imp 183 5114
imp 5113 5115
= 576 8
= 4793 11
imp 744 5118
imp 5117 5119
all 5120
= 4812 8
+ 4812 20
= 5123 11
imp 183 5124
imp 5122 5125
all 5126
all 5127
spec 190 1596 250
spec 5128 8 5129
spec 5121 4184 5130
spec 5116 3440 5131
= 2439 0
= 282 4322
= 296 4395
= 2439 4397
imp 88 5136
imp 5135 5137
= 1627 8
= 1633 11
imp 183 5140
imp 5139 5141
all 5142
all 5143
spec 190 282 250
spec 5144 0 5145
spec 580 4322 5146
spec 5138 3729 5147
= 296 0
+ 3439 3288
+ 742 811
= 5151 561
+ 3444 3293
= 5153 4188
+ 3448 3297
= 5155 4328
imp 5154 5156
imp 596 5157
+ 3454 3303
= 5159 8
+ 3458 3307
= 5161 616
imp 5160 5162
imp 596 5163
all 5164
+ 3465 3314
= 5166 8
+ 3469 3318
= 5168 213
imp 5167 5169
imp 621 5170
all 5171
all 5172
spec 3487 811 3488
spec 5173 1 5174
spec 5165 561 5175
spec 5158 0 5176
mp 596 5177 662
= 615 383
imp 3345 5179
imp 596 5180
= 629 616
imp 626 5182
imp 596 5183
all 5184
+ 640 1499
= 5186 213
imp 3354 5187
imp 621 5188
all 5189
all 5190
+ 3517 487
= 5192 213
imp 3362 5193
imp 621 5194
all 5195
all 5196
all 5197
spec 655 598 656
spec 5198 599 5199
spec 5191 1 5200
spec 5185 360 5201
spec 5181 8 5202
mp 596 5203 662
mp 601 5204 3412
mp 5152 5178 5205
= 296 3564
imp 749 5207
imp 3563 5208
= 574 11
imp 3423 5210
imp 754 5211
all 5212
spec 1554 96 1555
spec 5213 3439 5214
spec 5209 3288 5215
mp 3561 5216 3623
mp 3415 5217 3723
subst 5149 5150 4322 5206 5218
mp 5134 5148 5219
mp 3855 5220 3913
subst 5133 4323 4184 4393 5221
mp 5112 5132 5222
mp 3560 5223 3666
subst 5098 4185 4072 4297 5224
mp 5097 5111 5225
subst 5096 4073 3124 4168 5226
spec 193 4781 250
subst 5093 5094 3124 5227 5228
mp 5071 5092 5229
mp 4043 5230 4566
subst 4836 3923 3124 4042 5231
subst 4836 3124 4827 5070 5232
mp 4833 4834 5233
intro 5234
mp 4792 4831 5235
+ 293 0
= 5237 2439
imp 5238 83
all 5239
imp 5240 83
+ 314 0
= 5242 576
imp 5243 83
all 5244
imp 5245 83
+ 576 8
= 4801 5247
imp 5248 83
all 5249
imp 5250 83
imp 166 5251
imp 5246 5252
+ 4850 0
= 5254 4812
imp 5255 83
all 5256
imp 5257 83
+ 4852 0
+ 4812 8
= 5259 5260
imp 5261 83
all 5262
imp 5263 83
imp 92 5264
imp 5258 5265
all 5266
+ 1735 203
+ 5268 202
+ 5269 0
= 5270 96
imp 5271 83
all 5272
imp 5273 83
+ 5269 20
+ 5275 0
= 5276 119
imp 5277 83
all 5278
imp 5279 83
imp 92 5280
imp 5274 5281
all 5282
all 5283
spec 128 274 250
spec 5284 1596 5285
spec 5267 147 5286
spec 5253 8 5287
= 118 296
imp 5289 83
all 5290
imp 5291 83
+ 313 0
= 5293 574
imp 5294 83
all 5295
imp 5296 83
+ 574 8
= 5242 5298
imp 5299 83
all 5300
imp 5301 83
imp 1658 5302
imp 5297 5303
+ 4849 0
= 5305 1627
imp 5306 83
all 5307
imp 5308 83
+ 4951 0
+ 1627 8
= 5310 5311
imp 5312 83
all 5313
imp 5314 83
imp 92 5315
imp 5309 5316
all 5317
+ 5268 0
= 5319 96
imp 5320 83
all 5321
imp 5322 83
+ 5268 20
+ 5324 0
= 5325 119
imp 5326 83
all 5327
imp 5328 83
imp 92 5329
imp 5323 5330
all 5331
all 5332
spec 128 119 250
spec 5333 282 5334
spec 5318 20 5335
spec 5304 0 5336
= 28 111
imp 5338 83
all 5339
imp 5340 83
= 5293 1659
imp 5342 83
all 5343
imp 5344 83
imp 105 5345
imp 234 5346
= 4690 1666
imp 5348 83
all 5349
imp 5350 83
imp 92 5351
imp 4756 5352
all 5353
+ 1735 20
+ 5355 0
= 5356 119
imp 5357 83
all 5358
imp 5359 83
imp 92 5360
imp 4764 5361
all 5362
all 5363
spec 128 96 250
spec 5364 20 5365
spec 5354 8 5366
spec 5347 96 5367
mp 116 5368 250
spec 1687 96 1688
mp 228 5370 250
mp 5341 5369 5371
mp 5292 5337 5372
mp 105 5373 1699
mp 5241 5288 5374
mp 174 5375 250
mp 4788 5236 5376
mp 4780 4782 5377
intro 5378
mp 271 273 5379
intro 5380
intro 5381
intro 5382
gen 5383
gen 5384
gen 5385
gen 5386
spec 4773 96 5387
spec 4768 20 5388
spec 4760 8 5389
spec 4752 0 5390
mp 116 5391 250
mp 228 5392 250
mp 241 5393 250
intro 5394
mp 240 250 250
mp 241 5395 5396
mp 92 250 5397
intro 5398
mp 3020 4749 5399
intro 5400
dne 5401
intro 5402
imp 1732 83
= 10 202
imp 5405 83
all 5406
imp 5407 83
imp 5404 5408
spec 176 111 250
spec 5409 96 5410
mp 3015 5411 250
mp 3019 5403 5412
mp 92 250 5413
intro 5414
imp 4756 1732
imp 1721 5416
= 1742 20
imp 5418 83
all 5419
imp 5420 83
imp 5421 1746
imp 92 5422
all 5423
imp 101 105
imp 92 5425
all 5426
all 5427
= 284 1766
imp 5429 83
all 5430
imp 5431 83
= 1768 283
imp 5433 83
all 5434
imp 5435 83
= 1788 297
imp 5437 83
all 5438
imp 5439 83
imp 306 1804
imp 5440 5441
spec 1820 329 1824
spec 5442 1773 5443
+ 1823 1
= 5445 329
spec 5434 1 250
+ 1767 1
= 5448 0
= 5448 1210
imp 1209 5450
imp 2181 5451
+ 1787 1
= 5453 11
imp 1209 5454
imp 2185 5455
all 5456
spec 2197 1 2198
spec 5457 343 5458
spec 5452 1083 5459
mp 2180 5460 2408
mp 1205 5461 1589
subst 5449 1084 343 1204 5462
subst 5449 343 329 1082 5463
mp 5446 5447 5464
intro 5465
mp 5436 5444 5466
= 1596 328
imp 5468 83
all 5469
imp 5470 83
= 1601 282
imp 5472 83
all 5473
imp 5474 83
= 302 2426
imp 5476 83
all 5477
imp 5478 83
imp 166 5479
imp 5475 5480
= 1613 296
imp 5482 83
all 5483
imp 5484 83
= 1618 2439
imp 5486 83
all 5487
imp 5488 83
imp 92 5489
imp 5485 5490
all 5491
spec 1642 16 1643
spec 5492 147 5493
spec 5481 20 5494
= 1601 21
imp 5496 83
all 5497
imp 5498 83
imp 1658 5499
imp 101 5500
spec 126 20 2478
spec 5501 8 5502
mp 92 5503 250
mp 101 5504 250
mp 5471 5495 5505
mp 1763 5506 250
mp 5432 5467 5507
mp 1772 1774 5508
intro 5509
mp 1764 1765 5510
intro 5511
intro 5512
gen 5513
gen 5514
gen 5515
spec 5428 111 5516
spec 5424 96 5517
spec 5417 20 5518
mp 116 5519 250
mp 234 5520 250
mp 246 250 5521
mp 247 1717 5522
intro 5523
mp 234 250 250
mp 235 5524 5525
mp 92 250 5526
intro 5527
mp 3015 5415 5528
intro 5529
dne 5530
intro 5531
mp 227 250 250
mp 228 5532 5533
mp 92 250 5534
intro 5535
mp 249 3014 5536
intro 5537
dne 5538
intro 5539
imp 248 83
imp 242 5541
mp 248 250 250
intro 5543
intro 5544
mp 5542 250 5545
intro 5546
dne 5547
mp 248 5540 5548
intro 5549
mp 242 250 250
intro 5551
intro 5552
mp 5542 250 5553
intro 5554
dne 5555
mp 242 5550 5556
intro 5557
imp 236 83
imp 229 5559
mp 236 250 250
intro 5561
intro 5562
mp 5560 250 5563
intro 5564
dne 5565
mp 236 5558 5566
intro 5567
mp 229 250 250
intro 5569
intro 5570
mp 5560 250 5571
intro 5572
dne 5573
mp 229 5568 5574
intro 5575
intro 5576
intro 5577
gen 5578
gen 5579
gen 5580
gen 5581
gen 5582
intro 5583
* 1735 8
+ 5585 203
* 202 8
+ 5587 111
+ 5586 5588
= 5589 0
* 204 0
+ 5591 206
+ 1735 202
* 5593 8
+ 5594 3076
= 5595 0
+ 70 206
* 96 8
+ 5598 3076
+ 5598 0
= 5599 5600
refl 5597
law 5602
subst 5601 206 8 250 5603
+ 64 3076
= 5595 5605
refl 5592
law 5607
subst 5606 204 20 250 5608
subst 5596 5597 213 5604 5609
* 0 203
* 0 202
+ 5612 296
+ 5611 5613
= 0 5595
+ 5611 5612
+ 5616 296
* 8 202
* 8 1735
+ 5618 5619
+ 5620 0
+ 5619 0
+ 5618 5622
= 5621 5623
* 20 1735
+ 5625 8
+ 5626 0
+ 5625 11
= 5627 5628
all 5629
spec 26 5611 250
spec 5630 5612 5631
spec 5624 296 5632
+ 5616 206
+ 5620 3076
= 5635 5621
+ 0 203
= 230 5637
spec 18 111 250
spec 5638 96 5639
refl 5634
law 5641
subst 5636 206 296 5640 5642
+ 0 3076
= 5595 5644
= 5594 0
* 1627 0
+ 202 1735
* 5648 8
= 5649 0
+ 210 208
+ 5587 5585
= 5652 0
+ 5611 208
+ 5618 5585
+ 5618 0
= 5655 5656
* 1735 0
* 0 1735
= 5658 5659
spec 66 202 250
spec 5660 0 5661
refl 5654
law 5663
subst 5657 208 5612 5662 5664
+ 0 5585
= 5652 5666
= 208 5612
spec 66 203 250
spec 5668 0 5669
refl 5651
law 5671
subst 5667 210 5611 5670 5672
subst 5653 5654 5616 5665 5673
* 5648 0
+ 208 5658
= 5675 5676
+ 1735 8
* 5678 0
+ 5658 59
= 5679 5680
all 5681
spec 80 203 250
spec 5682 202 5683
spec 5677 0 5684
subst 5650 5651 5616 5674 5685
= 5594 64
+ 0 1735
= 1742 5688
spec 18 202 250
spec 5689 203 5690
refl 5591
law 5692
subst 5687 204 1627 5691 5693
subst 5646 5647 5616 5686 5694
subst 5645 5591 5616 5695 5608
subst 5596 5634 5617 5643 5696
subst 5596 5617 5614 5633 5697
subst 5615 5592 5614 5698 5608
+ 5612 111
+ 5611 96
+ 5700 5701
+ 5619 203
+ 5618 111
+ 5703 5704
= 5705 0
+ 5611 296
+ 5612 5707
+ 5619 5656
= 5709 5623
* 20 3036
+ 5711 11
+ 5711 0
+ 8 5713
= 5712 5714
all 5715
spec 37 5612 250
spec 5716 5611 5717
spec 5710 296 5718
+ 111 5701
+ 5612 5720
+ 203 5704
+ 5619 5722
= 5723 5622
= 5722 0
+ 5611 206
+ 5618 3076
= 5727 5656
refl 5726
law 5729
subst 5728 206 296 5640 5730
+ 203 5656
+ 5618 230
= 5732 5733
+ 202 11
+ 8 1728
= 5735 5736
all 5737
spec 37 111 250
spec 5738 5611 5739
spec 5734 96 5740
subst 5725 5726 5707 5731 5741
refl 5721
law 5743
subst 5724 5720 5707 5742 5744
+ 5703 0
+ 5619 230
= 5746 5747
+ 5711 8
+ 5749 0
= 5750 5712
all 5751
spec 26 5612 250
spec 5752 111 5753
spec 5748 5701 5754
subst 5706 5721 5708 5745 5755
subst 5706 5708 5614 5719 5756
+ 5700 211
+ 5703 5588
= 5759 5746
+ 0 111
= 5588 5761
refl 211
law 5763
subst 5762 210 5611 5670 5764
refl 5758
law 5766
subst 5760 211 5701 5765 5767
+ 0 5588
= 5589 5769
= 5586 5637
refl 209
law 5772
subst 5771 208 5612 5662 5773
refl 212
law 5775
subst 5770 209 5700 5774 5776
subst 5590 5758 5702 5768 5777
subst 5590 5702 5614 5757 5778
subst 5590 5614 5592 5699 5779
subst 5590 5592 213 5610 5780
intro 5781
intro 5782
gen 5783
gen 5784
gen 5785
gen 5786
gen 5787
gen 5788
gen 5789
mp 223 5584 5790
intro 5791
+ 361 8
= 0 5793
= 5793 0
spec 6 0 250
= 5793 16
refl 196
law 5798
subst 5797 195 1 782 5799
subst 5795 5 0 5796 5800
subst 5794 196 0 5801 5799
subst 183 0 196 5802 250
intro 5803
gen 5804
gen 5805
gen 5806
mp 201 5792 5807
intro 5808
+ 0 54
spec 18 0 250
spec 17 54 5811
+ 8 54
= 0 5813
= 5813 0
s 2
s 772
= 5817 147
refl 5816
law 5819
subst 5818 2 0 1045 5820
addS 0 1
law 5822
subst 5815 5816 147 5821 5823
refl 5810
law 5825
subst 5814 5810 147 5824 5826
subst 563 5810 192 5812 5827
gen 5828
mp 194 5809 5829
intro 5830
= 282 28
refl 328
law 5833
subst 5832 20 0 250 5834
+ 0 96
= 206 5836
refl 184
law 5838
subst 5837 96 8 250 5839
subst 4412 328 11 5835 5840
intro 5841
intro 5842
gen 5843
gen 5844
gen 5845
gen 5846
mp 191 5831 5847
intro 5848
imp 158 83
spec 176 0 250
spec 175 8 5851
mp 5850 5852 250
mp 166 250 5853
intro 5854
dne 5855
intro 5856
gen 5857
gen 5858
mp 181 5849 5859
intro 5860
imp 1695 83
spec 169 0 250
spec 168 8 5863
imp 105 83
= 11 96
imp 5866 83
all 5867
imp 5868 83
imp 5865 5869
spec 160 8 250
spec 5870 0 5871
mp 154 5872 250
mp 158 5864 5873
spec 1687 0 1688
subst 1695 0 8 250 1697
mp 88 5875 5876
mp 92 250 5877
intro 5878
mp 5862 5874 5879
intro 5880
gen 5881
gen 5882
mp 177 5861 5883
intro 5884
spec 152 0 250
mp 146 5886 250
spec 2959 0 250
+ 1789 8
= 5889 0
= 0 117
refl 119
law 5892
subst 5891 119 20 250 5893
refl 20
law 5895
subst 3047 20 119 5894 5896
= 5889 112
refl 8
law 5899
subst 241 8 147 250 5900
+ 54 5836
+ 96 147
+ 111 9
= 0 5904
= 5904 0
+ 96 192
+ 111 858
= 5908 0
+ 54 97
+ 54 1659
= 5911 192
= 112 5761
spec 18 96 250
spec 5913 0 5914
refl 5910
law 5916
subst 5912 97 5836 5915 5917
+ 111 192
+ 54 112
= 5919 5920
+ 203 11
+ 8 230
= 5922 5923
all 5924
spec 37 96 250
spec 5925 54 5926
spec 5921 0 5927
subst 5909 5910 5902 5918 5928
= 5904 112
refl 5903
law 5931
subst 5930 147 192 5828 5932
subst 5906 5907 5902 5929 5933
subst 5905 5903 5902 5934 5932
+ 970 0
+ 2137 8
= 5937 0
+ 2137 0
= 5939 5920
+ 858 0
+ 54 11
= 5941 5942
all 5943
spec 26 54 250
spec 5944 96 5945
spec 5940 0 5946
subst 5938 5910 5902 5918 5947
= 5889 16
+ 96 54
spec 5913 54 5914
+ 111 54
= 0 5952
= 5952 0
s 3684
+ 111 1
s 5956
= 5957 147
refl 5955
law 5959
subst 5958 3684 96 3686 5960
addS 96 1
law 5962
subst 5954 5955 1750 5961 5963
refl 5950
law 5965
subst 5953 5950 1750 5964 5966
subst 2065 5950 970 5951 5967
refl 1751
law 5969
subst 5949 1750 970 5968 5970
subst 5890 5936 5902 5948 5971
subst 5890 5902 5903 5935 5972
subst 5898 147 8 5901 5973
subst 5890 119 20 5897 5974
mp 1752 5888 5975
intro 5976
mp 2961 250 5977
intro 5978
gen 5979
mp 150 5887 5980
intro 5981
dne 5982
mp 1755 250 5983
intro 5984
= 96 97
subst 1695 0 1 250 1697
= 0 3684
refl 824
law 5989
subst 5988 824 20 826 5990
subst 5986 1 0 5987 5991
subst 744 28 8 250 5992
mp 40 250 5993
intro 5994
dne 5995
mp 1755 250 5996
intro 5997
mp 146 5985 5998
intro 5999
dne 6000
mp 1755 250 6001
intro 6002
gen 6003
mp 91 250 6004
intro 6005
dne 6006
intro 6007
intro 6008
gen 6009
gen 6010
mp 170 5885 6011
intro 6012
= 11 130
imp 6014 83
all 6015
imp 6016 83
imp 178 6017
all 6018
imp 160 6019
all 6020
imp 86 83
= 11 1
imp 6023 83
all 6024
imp 6025 83
imp 6022 6026
all 6027
ind 160
spec 86 0 250
mp 86 250 6030
intro 6031
dne 6032
intro 6033
gen 6034
mp 6028 6029 6035
= 28 1750
imp 6037 83
all 6038
imp 6039 83
= 11 1789
imp 6041 83
all 6042
imp 6043 83
spec 137 0 250
spec 136 20 6045
= 11 111
imp 6047 83
all 6048
imp 6049 83
imp 4738 6050
spec 6051 0 250
= 2467 9
imp 6053 83
all 6054
imp 6055 83
imp 1658 6056
spec 137 20 250
spec 6057 0 6058
mp 105 6059 250
subst 2471 147 8 5901 6060
mp 1755 250 6061
intro 6062
mp 5865 6052 6063
mp 5869 6046 6064
subst 6044 147 8 5901 6065
mp 6040 250 6066
intro 6067
gen 6068
mp 150 5887 6069
intro 6070
dne 6071
mp 6017 250 6072
intro 6073
= 11 1750
imp 6075 83
all 6076
imp 6077 83
spec 86 9 250
subst 6078 1 0 5987 6079
mp 6017 250 6080
intro 6081
mp 146 6074 6082
intro 6083
dne 6084
intro 6085
gen 6086
intro 6087
gen 6088
mp 6021 6036 6089
mp 161 6013 6090
intro 6091
= 147 1
imp 6093 83
= 9 147
imp 6095 83
all 6096
imp 6097 83
imp 6094 6098
imp 152 6099
all 6100
imp 1580 83
= 1 147
imp 6103 83
all 6104
imp 6105 83
imp 6102 6106
ind 152
mp 1580 250 1586
intro 6109
dne 6110
intro 6111
mp 6107 6108 6112
= 147 147
spec 6096 0 250
refl 147
law 6116
mp 6114 6115 6117
intro 6118
intro 6119
intro 6120
gen 6121
mp 6101 6113 6122
mp 153 6092 6123
intro 6124
nz 0
law 6126
+ 8 147
= 6128 772
+ 0 9
= 6130 2
= 9 1
imp 6131 6132
+ 0 130
= 6134 16
= 130 8
imp 6135 6136
all 6137
spec 49 147 250
spec 6138 1 6139
spec 6133 8 6140
+ 20 9
= 6142 0
+ 130 8
= 6144 0
= 0 824
refl 772
law 6147
subst 6146 772 8 774 6148
subst 6145 8 772 6149 250
= 0 6144
+ 997 8
= 6152 0
+ 54 21
= 6154 192
= 28 45
spec 18 8 250
spec 6156 0 6157
refl 5942
law 6159
subst 6155 11 16 6158 6160
+ 997 0
+ 54 28
= 6162 6163
spec 5944 8 5945
spec 6164 0 6165
subst 6153 5942 2857 6161 6166
= 6144 16
spec 6156 54 6157
+ 20 54
= 0 6170
= 6170 0
s 824
= 6173 147
refl 5817
law 6175
subst 6174 772 8 774 6176
addS 8 1
law 6178
subst 6172 5817 9 6177 6179
refl 5813
law 6181
subst 6171 5813 9 6180 6182
subst 569 5813 858 6169 6183
refl 10
law 6185
subst 6168 9 858 6184 6186
subst 6145 5941 2857 6167 6187
subst 6151 10 2857 6188 6186
+ 8 192
+ 20 858
= 6191 0
+ 20 192
= 6193 6163
+ 96 11
+ 8 97
= 6195 6196
all 6197
spec 37 8 250
spec 6198 54 6199
spec 6194 0 6200
subst 6192 5942 2857 6161 6201
= 6142 28
refl 6128
law 6204
subst 6203 147 192 5828 6205
subst 6143 6190 2857 6202 6206
subst 6143 2857 10 6189 6207
subst 6143 10 772 6150 6208
mp 6129 6141 6209
mp 6093 6127 6210
mp 83 250 6211
intro 6212
gen 6213
mp 141 250 6214
intro 6215
dne 6216
intro 6217
gen 6218
mp 144 6125 6219
intro 6220
= 1751 130
imp 6222 83
all 6223
imp 6224 83
spec 6223 0 250
+ 1750 8
= 6227 147
= 0 119
refl 28
law 6230
subst 6229 28 8 250 6231
subst 241 8 28 6232 5900
= 6227 0
+ 54 45
s 28
s 119
= 0 6237
= 6237 0
+ 45 54
+ 8 96
+ 6241 54
= 6242 0
+ 0 997
= 6190 5942
spec 37 0 250
spec 36 54 6246
spec 6245 20 6247
+ 0 6170
+ 8 5950
= 6250 11
= 97 5836
spec 18 20 250
spec 6252 54 6253
refl 6249
law 6255
subst 6251 6170 997 6254 6256
+ 6241 0
= 6258 6196
spec 26 0 250
spec 25 20 6260
spec 6259 54 6261
subst 6243 6249 6244 6257 6262
subst 6243 6244 6235 6248 6263
s 45
= 0 6242
+ 45 1
s 6267
+ 6241 1
s 6269
= 6270 147
add0 45
law 6272
refl 6268
law 6274
subst 6271 6267 45 6273 6275
addS 45 1
law 6277
subst 6243 6268 6265 6276 6278
refl 6240
law 6280
subst 6266 6240 6265 6279 6281
= 6237 147
spec 6252 0 6253
refl 6236
law 6285
subst 6283 28 45 6284 6286
subst 6239 6265 6240 6282 6287
subst 6239 6240 6235 6264 6288
subst 6238 6236 6235 6289 6286
+ 970 8
= 6291 0
+ 54 119
= 6293 192
refl 6163
law 6295
subst 6294 28 45 6284 6296
= 5936 5910
spec 5944 20 5945
spec 6298 0 6299
subst 6292 6163 6235 6297 6300
= 6227 16
= 0 5950
= 5950 0
= 5955 147
refl 6173
law 6306
subst 6305 824 20 826 6307
addS 20 1
law 6309
subst 6304 6173 130 6308 6310
refl 6170
law 6312
subst 6303 6170 130 6311 6313
subst 2061 6170 997 6254 6314
refl 131
law 6316
subst 6302 130 997 6315 6317
subst 6234 6162 6235 6301 6318
subst 6234 6235 6236 6290 6319
subst 6228 28 8 6233 6320
mp 132 6226 6321
intro 6322
mp 6225 250 6323
intro 6324
gen 6325
mp 91 250 6326
intro 6327
dne 6328
intro 6329
gen 6330
gen 6331
mp 138 6221 6332
intro 6333
= 5293 117
imp 6335 83
all 6336
imp 6337 83
= 5305 313
imp 6339 83
all 6340
imp 6341 83
+ 313 11
= 6343 117
spec 6340 11 250
+ 4849 21
= 6346 5836
= 0 4529
refl 1666
law 6349
subst 6348 1666 111 250 6350
refl 111
law 6352
subst 258 111 1666 6351 6353
= 6346 4690
= 0 1659
refl 97
law 6357
subst 6356 97 20 250 6358
subst 3047 20 97 6359 5896
= 6346 0
+ 96 203
+ 8 6362
+ 0 6363
+ 1666 97
+ 4529 1659
= 0 6366
= 6366 0
+ 8 203
+ 6369 5836
+ 20 202
+ 8 111
+ 6371 6372
= 6373 0
+ 0 6362
+ 8 6375
spec 6198 0 6199
spec 35 6362 6377
+ 203 5836
+ 8 6379
+ 202 6372
+ 20 6381
= 6382 28
= 6381 0
+ 0 313
+ 8 4849
= 6386 11
+ 0 202
= 1728 6388
spec 18 203 250
spec 6389 96 6390
refl 6385
law 6392
subst 6387 313 6362 6391 6393
+ 1735 11
+ 8 1742
= 6395 6396
all 6397
spec 37 203 250
spec 6398 0 6399
spec 5737 96 6400
subst 6384 6385 6375 6394 6401
refl 6380
law 6403
subst 6383 6379 6375 6402 6404
+ 6371 0
+ 20 1728
= 6406 6407
+ 119 0
= 6409 6195
all 6410
spec 26 8 250
spec 6411 203 6412
spec 6408 5836 6413
subst 6374 6380 6376 6405 6414
subst 6374 6376 6364 6378 6415
+ 6369 97
+ 6371 1659
= 6418 6406
refl 6417
law 6420
subst 6419 97 5836 5915 6421
+ 0 1659
= 6366 6423
spec 6389 8 6390
refl 6365
law 6426
subst 6424 1666 6369 6425 6427
subst 6368 6417 6370 6422 6428
subst 6368 6370 6364 6416 6429
subst 6367 6365 6364 6430 6427
+ 6362 16
+ 111 202
+ 6433 328
= 6434 0
+ 0 6369
+ 96 6436
+ 8 6371
+ 111 6438
= 6439 0
+ 96 6369
+ 0 6441
+ 111 6371
+ 8 6443
= 6444 11
+ 111 28
+ 20 112
= 6446 6447
spec 5925 8 5926
spec 6448 203 6449
refl 6442
law 6451
subst 6445 6441 6363 6450 6452
+ 111 11
+ 8 112
= 6454 6455
spec 5925 0 5926
spec 6456 6369 6457
subst 6440 6442 6364 6453 6458
+ 203 16
+ 96 6460
+ 202 328
+ 111 6462
= 6463 112
= 6462 0
+ 0 1666
+ 8 4529
= 6467 11
refl 6466
law 6469
subst 6468 1666 6369 6425 6470
spec 5737 8 6400
subst 6465 6466 6436 6471 6472
refl 6461
law 6474
subst 6464 6460 6436 6473 6475
+ 6433 0
+ 111 1728
= 6477 6478
+ 1666 0
= 6480 5922
all 6481
spec 26 96 250
spec 6482 203 6483
spec 6479 16 6484
subst 6435 6461 6437 6476 6485
subst 6435 6437 6364 6459 6486
+ 6362 11
+ 6433 21
= 6489 6477
refl 6488
law 6491
subst 6490 11 16 6158 6492
+ 0 21
= 6346 6494
refl 6343
law 6496
subst 6495 313 6362 6391 6497
subst 6361 6488 6432 6493 6498
subst 6361 6432 6364 6487 6499
subst 6361 6364 6365 6431 6500
subst 6355 97 20 6360 6501
subst 6347 1666 111 6354 6502
mp 6344 6345 6503
intro 6504
mp 6342 250 6505
intro 6506
gen 6507
mp 100 250 6508
intro 6509
dne 6510
mp 6338 250 6511
intro 6512
gen 6513
mp 115 250 6514
intro 6515
dne 6516
intro 6517
intro 6518
gen 6519
gen 6520
gen 6521
gen 6522
mp 129 6334 6523
intro 6524
= 112 20
imp 6526 83
all 6527
imp 6528 83
= 6454 20
spec 244 11 250
+ 203 21
= 6532 0
= 6532 16
= 0 1549
refl 1659
law 6536
subst 6535 1659 96 250 6537
refl 96
law 6539
subst 247 96 1659 6538 6540
+ 0 6372
+ 1659 0
+ 1549 8
= 0 6544
= 6544 0
+ 6372 0
+ 20 203
+ 6548 8
= 6549 0
+ 8 5761
spec 35 111 6377
+ 20 1666
= 6553 28
spec 5638 0 5639
refl 6455
law 6556
subst 6554 112 5761 6555 6557
+ 6548 0
+ 20 230
= 6559 6560
spec 6411 111 6412
spec 6561 0 6562
subst 6550 6455 6551 6558 6563
subst 6550 6551 6542 6552 6564
= 6544 16
spec 5638 8 5639
refl 6543
law 6568
subst 6566 1659 6372 6567 6569
subst 6546 6547 6542 6565 6570
subst 6545 6543 6542 6571 6569
+ 111 16
+ 203 328
= 6574 0
+ 8 1549
= 6576 11
refl 6423
law 6578
subst 6577 1659 6372 6567 6579
spec 5738 0 5739
spec 5924 8 6581
subst 6575 6423 6542 6580 6582
= 6532 230
refl 6454
law 6585
subst 6584 11 16 6158 6586
subst 6533 6573 6542 6583 6587
subst 6533 6542 6543 6572 6588
subst 6534 1659 96 6541 6589
subst 6533 97 20 6360 6590
mp 6530 6531 6591
intro 6592
mp 246 250 6593
intro 6594
gen 6595
mp 100 250 6596
intro 6597
dne 6598
mp 6529 250 6599
intro 6600
gen 6601
mp 100 250 6602
intro 6603
dne 6604
intro 6605
intro 6606
gen 6607
gen 6608
gen 6609
mp 110 6525 6610
intro 6611
= 772 0
spec 90 1 250
= 824 0
subst 6615 8 0 250 774
mp 6613 6614 6616
intro 6617
intro 6618
gen 6619
gen 6620
mp 95 6612 6621
intro 6622
spec 84 0 250
mp 6 6624 5796
intro 6625
gen 6626
mp 87 6623 6627
intro 6628
* 184 8
= 6630 0
* 0 21
* 8 184
= 6633 0
* 0 20
+ 6635 64
* 8 96
* 8 20
+ 6637 6638
= 6639 0
+ 70 64
+ 5598 6638
= 6642 5600
spec 66 0 250
spec 65 8 6644
refl 6641
law 6646
subst 6643 64 59 6645 6647
+ 0 6638
= 6639 6649
spec 65 20 6644
refl 6636
law 6652
subst 6650 6635 70 6651 6653
subst 6640 6641 77 6648 6654
* 8 97
+ 6637 59
= 6656 6657
spec 74 0 250
spec 73 20 6659
spec 6658 8 6660
subst 6634 6636 77 6655 6661
* 184 0
* 0 184
= 6663 6664
spec 66 21 250
spec 6665 0 6666
subst 6631 6632 77 6662 6667
gen 6668
gen 6669
gen 6670
mp 81 6629 6671
intro 6672
* 20 6128
* 20 147
+ 69 6675
= 6674 6676
imp 72 6677
all 6678
* 8 2
* 8 1
+ 59 6681
= 6680 6682
ind 72
* 20 772
= 6685 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6689 6690
* 20 1
= 0 6692
mul0 8
law 6694
refl 6681
law 6696
subst 6693 6681 1 6695 6697
refl 6688
law 6699
subst 6691 1 6681 6698 6700
= 0 6689
add0 59
law 6703
subst 6702 6688 59 6704 6700
subst 6687 6688 6682 6701 6705
= 6685 70
refl 6680
law 6708
subst 6707 2 0 1045 6709
subst 6686 59 6682 6706 6710
mp 6683 6684 6711
* 96 6142
= 6713 0
* 20 12
s 21
* 96 6716
= 6717 0
+ 68 20
* 96 21
+ 6720 96
= 6721 0
+ 71 20
* 96 20
+ 6724 5598
+ 6725 96
= 6726 0
+ 70 20
+ 69 6728
+ 5598 96
+ 6724 6730
+ 6724 0
= 6731 6732
* 96 9
= 0 6734
mulS 20 0
law 6736
refl 6675
law 6738
subst 6735 6675 6728 6737 6739
refl 6729
law 6741
subst 6733 6728 6675 6740 6742
+ 6725 0
+ 6724 5600
= 6744 6745
* 111 96
+ 6747 8
+ 6748 0
+ 6747 11
= 6749 6750
all 6751
spec 26 69 250
spec 6752 70 6753
spec 6746 20 6754
subst 6727 6729 6676 6743 6755
= 6721 5836
refl 6719
law 6758
subst 6757 68 71 250 6759
subst 6722 6723 6676 6756 6760
mulS 20 11
law 6762
subst 6718 6719 6676 6761 6763
* 96 0
= 6713 6765
addS 8 0
law 6767
refl 6674
law 6769
subst 6766 6128 12 6768 6770
subst 6714 6715 6676 6764 6771
intro 6772
gen 6773
mp 6679 6712 6774
gen 6775
gen 6776
mp 75 6673 6777
intro 6778
* 8 147
* 147 8
= 6780 6781
imp 65 6782
all 6783
* 0 1
= 6785 51
ind 65
= 6681 0
= 0 349
refl 51
law 6790
subst 6789 51 1 803 6791
mul0 0
law 6793
subst 6788 1 51 6792 6794
mp 6786 6787 6795
* 20 9
= 6797 0
+ 59 8
+ 69 20
= 6800 0
+ 64 8
* 9 20
= 0 6803
spec 62 0 250
spec 61 8 6805
refl 6781
law 6807
subst 6804 6781 6802 6806 6808
= 6800 45
refl 6799
law 6811
subst 6810 59 64 250 6812
subst 6801 6802 6781 6809 6813
mulS 8 0
law 6815
subst 6798 6799 6781 6814 6816
intro 6817
gen 6818
mp 6784 6796 6819
gen 6820
mp 67 6779 6821
intro 6822
* 9 147
+ 6780 147
= 6824 6825
imp 61 6826
all 6827
* 147 1
+ 6785 1
= 6829 6830
ind 61
* 9 1
= 6833 0
+ 6681 1
= 0 6835
add0 6785
law 6837
refl 6830
law 6839
subst 6836 6830 6785 6838 6840
= 0 6681
refl 6785
law 6843
subst 6842 6785 1 6794 6844
subst 1209 6785 6830 6841 6845
mul0 147
law 6847
subst 6834 1 6830 6846 6848
mp 6831 6832 6849
* 130 9
= 6851 0
+ 58 9
* 130 8
+ 6854 130
= 6855 0
+ 60 9
+ 69 8
+ 6858 130
= 6859 0
+ 60 8
s 6861
+ 6858 20
s 6863
= 6864 0
+ 6799 0
s 6866
+ 6800 8
s 6868
= 6869 0
+ 6799 147
+ 6800 9
= 6872 6130
= 0 6797
refl 6780
law 6875
subst 6874 6780 6799 6816 6876
refl 6871
law 6878
subst 6873 6799 6780 6877 6879
= 0 6872
addS 6799 0
law 6882
subst 6881 6871 6867 6883 6879
subst 6870 6871 6825 6880 6884
= 6864 147
+ 6858 0
+ 6690 8
= 6887 6888
+ 6724 8
+ 6890 0
+ 6732 8
= 6891 6892
all 6893
spec 32 59 250
spec 6894 0 6895
spec 6889 8 6896
refl 6862
law 6898
subst 6886 6861 6866 6897 6899
subst 6865 6867 6825 6885 6900
addS 60 8
law 6902
subst 6860 6862 6825 6901 6903
= 6855 6134
refl 6853
law 6906
subst 6905 58 60 250 6907
subst 6856 6857 6825 6904 6908
mulS 9 0
law 6910
subst 6852 6853 6825 6909 6911
intro 6912
gen 6913
mp 6828 6850 6914
gen 6915
mp 63 6823 6916
intro 6917
* 54 147
= 6919 147
imp 56 6920
all 6921
* 54 1
= 6923 1
ind 56
mul0 54
law 6926
mp 6924 6925 6927
* 54 9
= 6929 0
= 2571 0
s 524
s 2643
= 6933 0
s 55
s 339
= 6936 147
refl 6935
law 6938
subst 6937 55 0 250 6939
= 6933 147
add0 55
law 6942
refl 6932
law 6944
subst 6941 524 55 6943 6945
subst 6934 6935 147 6940 6946
addS 55 1
law 6948
subst 6931 6932 147 6947 6949
mulS 54 0
law 6951
subst 6930 527 147 6950 6952
intro 6953
gen 6954
mp 6922 6928 6955
mp 57 6918 6956
intro 6957
* 1 147
= 6959 1
imp 52 6960
all 6961
* 1 1
= 6963 1
ind 52
mul0 1
law 6966
mp 6964 6965 6967
* 1 9
= 6969 0
= 2728 0
add0 51
law 6972
subst 6971 51 1 250 6973
mulS 1 0
law 6975
subst 6970 709 1 6974 6976
intro 6977
gen 6978
mp 6962 6968 6979
mp 53 6958 6980
intro 6981
= 97 28
= 96 20
imp 6983 6984
= 112 11
imp 6986 754
all 6987
spec 43 20 250
spec 6988 8 6989
spec 6985 0 6990
= 6241 0
spec 17 8 5811
subst 6992 16 11 6993 250
subst 1474 45 11 6994 6284
mp 39 6991 6995
intro 6996
gen 6997
gen 6998
gen 6999
mp 50 6982 7000
intro 7001
+ 20 147
= 7003 6128
imp 7004 40
imp 41 7005
all 7006
= 772 2
imp 7008 88
ind 41
subst 6615 2 0 1045 250
subst 183 772 0 7011 6149
intro 7012
mp 7009 7010 7013
= 6236 12
inj 28 11
law 7016
+ 96 9
= 7018 0
subst 7019 6128 12 6768 250
= 0 7018
addS 20 0
law 7022
refl 7003
law 7024
subst 7021 7003 6236 7023 7025
subst 6239 7003 12 7020 7026
mp 7015 7017 7027
mp 39 250 7028
intro 7029
intro 7030
gen 7031
mp 7007 7014 7032
gen 7033
gen 7034
mp 44 7002 7035
intro 7036
+ 96 21
= 7038 0
+ 184 8
= 7040 0
+ 328 0
+ 20 97
= 1596 7043
spec 6411 20 6412
spec 7044 0 7045
= 7040 16
spec 6252 8 6253
refl 22
law 7049
subst 7047 21 328 7048 7050
subst 7041 7042 34 7046 7051
= 0 7040
+ 96 28
= 3062 7054
= 6543 6454
all 7056
spec 26 20 250
spec 7057 8 7058
spec 7055 0 7059
subst 7053 22 23 7060 7050
subst 7039 22 34 7052 7061
gen 7062
gen 7063
gen 7064
mp 38 7037 7065
intro 7066
+ 20 16
= 0 274
spec 7057 0 7058
spec 6410 8 7070
refl 29
law 7072
subst 7069 29 7068 7071 7073
= 7038 97
refl 23
law 7076
subst 7075 11 16 6158 7077
subst 7039 7068 29 7074 7078
subst 7041 23 29 7079 7060
gen 7080
gen 7081
gen 7082
mp 33 7067 7083
intro 7084
+ 21 147
+ 20 6128
= 7086 7087
imp 24 7088
all 7089
+ 11 1
+ 8 2
= 7091 7092
ind 24
+ 21 1
= 7095 0
= 21 28
= 0 772
refl 2
law 7099
subst 7098 2 0 1045 7100
refl 11
law 7102
subst 7097 0 2 7101 7103
add0 11
law 7105
subst 7096 11 7092 7104 7106
mp 7093 7094 7107
+ 184 9
= 7109 0
s 22
s 7040
= 7112 0
s 23
s 7038
= 7115 0
+ 20 12
+ 96 6716
= 7118 97
= 0 6142
subst 7120 6128 12 6768 6205
refl 7117
law 7122
subst 7119 12 6128 7121 7123
= 0 7118
addS 20 11
law 7126
subst 7125 7117 7114 7127 7123
subst 7116 7117 7087 7124 7128
= 7112 147
refl 7111
law 7131
subst 7130 22 23 250 7132
subst 7113 7114 7087 7129 7133
addS 21 0
law 7135
subst 7110 7111 7087 7134 7136
intro 7137
gen 7138
mp 7090 7108 7139
gen 7140
gen 7141
mp 27 7085 7142
intro 7143
+ 147 8
= 6128 7145
imp 17 7146
all 7147
= 2 5
ind 17
= 0 766
refl 5
law 7152
subst 7151 5 0 5796 7153
subst 6613 0 5 7154 1045
mp 7149 7150 7155
= 6716 0
+ 9 20
= 0 7158
spec 14 0 250
spec 13 8 7160
refl 7145
law 7162
subst 7159 7145 2558 7161 7163
= 6716 147
refl 12
law 7166
subst 7165 11 16 250 7167
subst 7157 2558 7145 7164 7168
subst 6143 12 7145 7169 6768
intro 7170
gen 7171
mp 7148 7156 7172
gen 7173
mp 19 7144 7174
intro 7175
s 6128
= 2557 7177
imp 13 7178
all 7179
+ 147 1
= 7181 5816
ind 13
+ 9 1
= 7184 0
subst 6095 0 2 7101 6117
add0 147
law 7187
subst 7185 147 5816 7186 7188
mp 7182 7183 7189
s 10
s 6144
= 7192 0
s 12
s 6716
= 7195 147
refl 7194
law 7197
subst 7196 12 6128 7121 7198
= 7192 147
refl 7191
law 7201
subst 7200 10 12 250 7202
subst 7193 7194 7177 7199 7203
addS 9 0
law 7205
subst 2570 7191 7177 7204 7206
intro 7207
gen 7208
mp 7180 7190 7209
gen 7210
mp 15 7176 7211
intro 7212
+ 1 147
= 7214 147
imp 6 7215
all 7216
ind 6
mp 596 7218 780
+ 1 9
= 7220 0
s 5
s 766
= 7223 147
refl 7222
law 7225
subst 7224 5 0 250 7226
addS 1 0
law 7228
subst 7221 7222 147 7227 7229
intro 7230
gen 7231
mp 7217 7219 7232
mp 7 7213 7233
intro 7234
gen 1045
mp 4 7235 7236"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = n0)) → False)) → False) → ((((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (n4 = n2)) → ((((∀ n5 : Nat, (((n0 + n5) = n2) → False)) → False) → (n4 = n0)) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = n0))) → ((((∃ n5 : Nat, ((n2 + n5) = n0)) → (n4 = n2)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n2)) → (n4 = n0))) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
