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
= 5 1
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
v n5
+ 2 41
= 42 17
imp 40 43
+ 0 8
= 45 2
imp 46 13
all 47
imp 48 13
= 41 1
imp 49 50
imp 51 13
imp 44 52
imp 53 13
v n4
= 55 2
imp 4 56
s 41
+ 58 8
= 59 11
imp 60 13
all 61
imp 62 13
+ 24 41
= 64 2
imp 65 13
all 66
imp 67 13
imp 68 13
imp 63 69
imp 70 13
imp 16 71
imp 72 13
imp 57 73
imp 74 13
v n3
+ 41 55
= 76 77
imp 4 78
s 55
+ 80 8
= 81 11
imp 82 13
all 83
imp 84 13
+ 24 55
+ 5 41
= 86 87
imp 88 13
all 89
imp 90 13
imp 91 13
imp 85 92
imp 93 13
imp 16 94
imp 95 13
imp 79 96
imp 97 13
+ 11 8
= 99 1
imp 100 13
all 101
imp 102 13
v n2
+ 3 104
= 105 1
imp 103 106
+ 1 8
= 108 11
imp 109 13
all 110
imp 111 13
= 104 1
imp 112 113
imp 114 13
imp 107 115
imp 116 13
= 99 2
imp 118 13
all 119
imp 120 13
v n1
+ 3 122
= 123 2
imp 121 124
= 122 1
imp 16 126
imp 127 13
imp 125 128
imp 129 13
= 99 87
imp 131 13
all 132
imp 133 13
+ 3 8
= 135 77
imp 134 136
+ 87 8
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
= 17 5
imp 154 13
= 76 17
imp 155 156
imp 153 157
imp 147 158
imp 130 159
imp 117 160
imp 98 161
imp 75 162
imp 54 163
imp 36 164
all 165
all 166
all 167
all 168
all 169
all 170
all 171
all 172
all 173"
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
v n8
= 221 558
imp 559 95
all 560
imp 561 95
+ 57 237
= 563 539
imp 562 564
+ 558 0
= 566 57
imp 567 95
all 568
imp 569 95
= 237 1
imp 570 571
+ 534 0
= 573 1
imp 574 95
all 575
imp 576 95
+ 558 57
+ 578 20
= 579 1
imp 577 580
= 5 534
imp 582 95
all 583
imp 584 95
imp 585 293
= 573 57
imp 587 95
all 588
imp 589 95
+ 578 8
= 591 57
imp 590 592
imp 538 444
= 573 363
imp 595 95
all 596
imp 597 95
+ 578 0
+ 237 128
= 599 600
imp 598 601
+ 363 0
= 603 534
imp 604 95
all 605
imp 606 95
imp 607 183
+ 534 534
= 221 609
imp 610 95
all 611
imp 612 95
= 362 20
imp 613 614
imp 577 615
s 57
+ 617 0
= 618 609
imp 619 95
all 620
imp 621 95
= 128 8
imp 622 623
imp 590 624
s 363
+ 626 0
= 627 609
imp 628 95
all 629
imp 630 95
= 113 0
imp 631 632
imp 598 633
+ 539 0
= 635 1
imp 636 95
all 637
imp 638 95
+ 362 0
= 640 558
imp 641 95
all 642
imp 643 95
+ 237 0
= 645 57
imp 646 95
all 647
imp 648 95
= 129 363
imp 650 95
all 651
imp 652 95
= 114 1
imp 654 95
all 655
imp 656 95
= 28 57
imp 658 95
all 659
imp 660 95
= 11 363
imp 662 95
all 663
imp 664 95
= 362 1
imp 538 666
= 618 534
imp 668 95
all 669
imp 670 95
= 128 57
imp 671 672
= 627 534
imp 674 95
all 675
imp 676 95
= 113 600
imp 677 678
imp 562 95
= 113 539
hyp
s 558
+ 683 0
= 684 57
imp 685 95
all 686
imp 687 95
= 539 362
= 11 1
imp 690 95
all 691
imp 692 95
s 533
+ 694 0
= 695 57
imp 696 95
all 697
imp 698 95
= 558 0
imp 699 700
imp 693 701
= 161 57
imp 703 95
all 704
imp 705 95
imp 706 105
imp 693 707
all 708
imp 510 281
imp 122 710
spec 206 8 682
spec 711 0 712
imp 231 95
spec 343 0 682
spec 342 8 715
+ 57 20
s 717
+ 718 0
= 719 717
imp 720 95
all 721
imp 722 95
+ 57 8
spec 173 724 682
+ 160 9
+ 726 0
= 727 717
imp 728 95
all 729
imp 730 95
= 719 726
imp 732 95
all 733
imp 734 95
+ 57 113
s 736
+ 737 0
+ 258 160
= 738 739
imp 740 95
all 741
imp 742 95
+ 739 0
= 744 8
imp 745 95
all 746
imp 747 95
= 738 8
imp 749 95
all 750
imp 751 95
imp 748 752
imp 743 753
+ 57 128
s 755
+ 756 0
= 757 20
imp 758 95
all 759
imp 760 95
= 757 8
imp 762 95
all 763
imp 764 95
imp 109 765
imp 761 766
all 767
+ 9 185
s 724
spec 126 770 682
spec 768 769 771
spec 754 724 772
+ 770 0
= 774 769
spec 733 0 682
+ 718 8
= 777 0
* 57 8
+ 779 617
+ 61 780
= 0 726
= 726 0
+ 779 57
+ 54 784
* 1 8
+ 786 57
+ 61 787
+ 785 788
+ 784 787
= 790 780
+ 1 57
= 792 57
* 57 20
+ 794 57
+ 355 57
+ 795 796
+ 794 617
= 797 798
+ 54 795
+ 61 796
+ 800 801
+ 61 798
= 802 803
imp 799 804
imp 793 805
* 57 113
+ 807 57
* 1 113
+ 809 57
+ 808 810
= 811 8
+ 54 808
+ 61 810
+ 813 814
+ 61 8
= 815 816
imp 812 817
imp 793 818
all 819
= 792 20
* 57 128
+ 822 57
* 1 128
+ 824 57
+ 823 825
= 826 8
+ 54 823
+ 61 825
+ 828 829
= 830 372
imp 827 831
imp 821 832
all 833
all 834
* 57 237
+ 836 57
+ 837 113
= 838 8
+ 54 837
+ 61 113
+ 840 841
= 842 372
imp 839 843
imp 821 844
all 845
all 846
all 847
+ 54 128
+ 849 841
= 850 372
imp 366 851
imp 821 852
all 853
all 854
all 855
all 856
+ 1 237
= 858 20
+ 849 370
= 860 372
imp 366 861
imp 859 862
all 863
all 864
all 865
all 866
all 867
spec 381 1 682
spec 868 57 869
spec 857 784 870
spec 848 787 871
spec 835 57 872
spec 820 780 873
spec 806 0 874
spec 6 57 682
mp 793 875 876
+ 57 57
= 878 617
+ 57 1
= 880 57
+ 61 57
+ 54 57
+ 882 883
+ 61 617
= 884 885
imp 879 886
imp 881 887
= 878 8
= 884 816
imp 889 890
imp 881 891
all 892
= 880 20
= 884 372
imp 889 895
imp 894 896
all 897
all 898
= 736 8
+ 54 113
+ 882 901
= 902 372
imp 900 903
imp 894 904
all 905
all 906
all 907
+ 61 128
+ 909 901
= 910 372
imp 366 911
imp 894 912
all 913
all 914
all 915
all 916
= 563 20
+ 909 370
= 919 372
imp 366 920
imp 918 921
all 922
all 923
all 924
all 925
all 926
spec 381 57 682
spec 927 1 928
spec 917 57 929
spec 908 57 930
spec 899 57 931
spec 893 617 932
spec 888 8 933
spec 3 57 682
mp 881 934 935
= 878 0
s 880
= 938 185
refl 938
law 940
subst 939 880 57 935 941
addS 57 1
law 943
subst 937 938 617 942 944
mp 879 936 945
mp 791 877 946
= 185 788
= 9 785
+ 786 795
= 160 950
= 9 0
+ 950 0
= 726 953
imp 952 954
imp 951 955
= 258 8
= 160 0
= 739 11
imp 958 959
imp 957 960
all 961
= 235 8
+ 235 20
= 964 11
imp 281 965
imp 963 966
all 967
all 968
spec 351 9 682
spec 969 185 970
spec 962 785 971
spec 956 788 972
= 717 0
+ 54 787
+ 779 1
+ 54 976
+ 975 977
+ 787 976
= 979 784
+ 1 1
= 981 1
+ 794 1
+ 796 983
= 984 795
+ 54 796
+ 54 983
+ 986 987
= 988 800
imp 985 989
imp 982 990
+ 807 1
+ 810 992
= 993 8
+ 54 810
+ 54 992
+ 995 996
+ 54 8
= 997 998
imp 994 999
imp 982 1000
all 1001
= 981 20
+ 822 1
+ 825 1004
= 1005 8
+ 54 825
+ 54 1004
+ 1007 1008
= 1009 372
imp 1006 1010
imp 1003 1011
all 1012
all 1013
* 1 237
+ 1015 57
+ 1016 113
= 1017 8
+ 54 1016
+ 1019 901
= 1020 372
imp 1018 1021
imp 1003 1022
all 1023
all 1024
all 1025
+ 849 901
= 1027 372
imp 366 1028
imp 1003 1029
all 1030
all 1031
all 1032
all 1033
spec 868 1 869
spec 1034 787 1035
spec 1026 976 1036
spec 1014 1 1037
spec 1002 784 1038
spec 991 0 1039
spec 3 1 682
mp 982 1040 1041
+ 61 1
+ 883 1043
= 1044 882
imp 881 1045
imp 793 1046
= 880 8
= 1044 816
imp 1048 1049
imp 793 1050
all 1051
= 1044 372
imp 1048 1053
imp 821 1054
all 1055
all 1056
+ 883 841
= 1058 372
imp 900 1059
imp 821 1060
all 1061
all 1062
all 1063
spec 857 57 870
spec 1064 1 1065
spec 1057 57 1066
spec 1052 57 1067
spec 1047 8 1068
mp 793 1069 876
mp 881 1070 935
mp 980 1042 1071
= 8 977
= 57 975
+ 786 796
= 57 1075
+ 1075 0
= 717 1077
imp 281 1078
imp 1076 1079
= 57 8
= 736 11
imp 632 1082
imp 1081 1083
all 1084
= 717 11
imp 281 1086
imp 1081 1087
all 1088
all 1089
spec 351 57 682
spec 1090 8 1091
spec 1085 975 1092
spec 1080 977 1093
= 57 787
= 57 0
+ 786 0
= 57 1097
imp 1096 1098
spec 360 0 682
spec 359 57 1100
spec 1099 787 1101
= 57 57
= 57 356
imp 1096 1104
+ 809 0
= 8 1106
imp 105 1107
all 1108
spec 360 8 682
spec 1109 57 1110
spec 1105 57 1111
refl 57
law 1113
mp 1103 1112 1114
mp 1095 1102 1115
mp 1074 1094 1116
+ 786 983
= 0 1118
= 1118 0
+ 1 8
spec 6 8 682
+ 1 976
+ 1 983
= 1124 5
= 983 0
+ 8 1
add0 8
law 1128
= 983 2
spec 62 8 682
refl 976
law 1132
subst 1130 779 8 1131 1133
subst 1126 1127 8 1129 1134
refl 1123
law 1136
subst 1125 976 8 1135 1137
+ 0 983
= 1118 1139
spec 55 0 682
refl 977
law 1142
subst 1140 54 1 1141 1143
subst 1120 1123 1121 1138 1144
subst 1120 1121 8 1122 1145
subst 1119 977 8 1146 1143
mp 1073 1117 1147
subst 974 978 785 1072 1148
spec 353 8 682
subst 958 724 785 1149 1150
mp 949 973 1151
= 724 0
+ 786 1
+ 61 1154
+ 975 1155
+ 787 1154
= 1157 787
+ 355 1
+ 796 1159
= 1160 796
+ 61 1159
+ 986 1162
= 1163 801
imp 1161 1164
imp 793 1165
+ 809 1
+ 810 1167
= 1168 8
+ 61 1167
+ 995 1170
= 1171 816
imp 1169 1172
imp 793 1173
all 1174
+ 824 1
+ 825 1176
= 1177 8
+ 61 1176
+ 1007 1179
= 1180 372
imp 1178 1181
imp 821 1182
all 1183
all 1184
+ 1019 841
= 1186 372
imp 1018 1187
imp 821 1188
all 1189
all 1190
all 1191
spec 857 787 870
spec 1192 1154 1193
spec 1185 57 1194
spec 1175 787 1195
spec 1166 0 1196
mp 793 1197 876
+ 54 1
+ 883 1199
= 1200 883
imp 881 1201
imp 982 1202
= 1200 998
imp 1048 1204
imp 982 1205
all 1206
= 1200 372
imp 1048 1208
imp 1003 1209
all 1210
all 1211
+ 883 901
= 1213 372
imp 900 1214
imp 1003 1215
all 1216
all 1217
all 1218
spec 1034 57 1035
spec 1219 1 1220
spec 1212 1 1221
spec 1207 57 1222
spec 1203 8 1223
mp 982 1224 1041
mp 881 1225 935
mp 1158 1198 1226
= 0 1155
= 724 1077
imp 105 1229
imp 1076 1230
spec 1090 0 1091
spec 1089 975 1232
spec 1231 1155 1233
mp 1074 1234 1116
+ 779 1159
= 0 1236
= 1236 0
add0 0
law 1239
+ 0 1154
+ 8 1159
= 1242 11
= 1159 0
add0 1
law 1245
= 1159 2
spec 55 8 682
refl 1154
law 1249
subst 1247 786 1 1248 1250
subst 1244 981 1 1246 1251
refl 1241
law 1253
subst 1243 1154 1 1252 1254
+ 0 1159
= 1236 1256
spec 62 0 682
refl 1155
law 1259
subst 1257 61 0 1258 1260
subst 1238 1241 2 1255 1261
subst 1238 2 0 1240 1262
subst 1237 1155 0 1263 1260
mp 1228 1235 1264
subst 1153 1156 788 1227 1265
spec 353 0 682
subst 952 221 788 1266 1267
mp 948 1152 1268
subst 783 789 781 947 1269
refl 769
law 1271
subst 782 769 781 1270 1272
+ 54 780
+ 1274 1155
+ 780 1154
= 1276 780
+ 798 1159
= 1278 798
+ 54 798
+ 1280 1162
= 1281 803
imp 1279 1282
imp 793 1283
+ 807 617
+ 1285 1167
= 1286 8
+ 54 1285
+ 1288 1170
= 1289 816
imp 1287 1290
imp 793 1291
all 1292
+ 822 617
+ 1294 1176
= 1295 8
+ 54 1294
+ 1297 1179
= 1298 372
imp 1296 1299
imp 821 1300
all 1301
all 1302
+ 836 617
+ 1304 113
= 1305 8
+ 54 1304
+ 1307 841
= 1308 372
imp 1306 1309
imp 821 1310
all 1311
all 1312
all 1313
spec 857 780 870
spec 1314 1154 1315
spec 1303 57 1316
spec 1293 780 1317
spec 1284 0 1318
mp 793 1319 876
+ 617 1
= 1321 617
+ 885 1199
= 1323 885
imp 1322 1324
imp 881 1325
= 1321 8
= 1323 816
imp 1327 1328
imp 881 1329
all 1330
= 1323 372
imp 1327 1332
imp 894 1333
all 1334
all 1335
+ 617 113
= 1337 8
+ 885 901
= 1339 372
imp 1338 1340
imp 894 1341
all 1342
all 1343
all 1344
spec 917 617 929
spec 1345 1 1346
spec 1336 57 1347
spec 1331 617 1348
spec 1326 8 1349
mp 881 1350 935
spec 3 617 682
mp 1322 1351 1352
mp 1277 1320 1353
= 770 1274
+ 786 798
= 718 1356
+ 1356 0
= 777 1358
imp 105 1359
imp 1357 1360
= 737 8
+ 737 20
= 1363 11
imp 281 1364
imp 1362 1365
all 1366
= 756 8
+ 756 20
= 1369 11
imp 281 1370
imp 1368 1371
all 1372
all 1373
spec 351 770 682
spec 1374 0 1375
spec 1367 1274 1376
spec 1361 1155 1377
= 718 0
+ 57 724
+ 57 717
= 1381 0
+ 975 785
+ 787 784
= 1384 780
+ 796 795
= 1386 798
+ 986 800
= 1388 1280
imp 1387 1389
imp 982 1390
+ 810 808
= 1392 8
+ 995 813
= 1394 998
imp 1393 1395
imp 982 1396
all 1397
+ 825 823
= 1399 8
+ 1007 828
= 1401 372
imp 1400 1402
imp 1003 1403
all 1404
all 1405
spec 1026 784 1036
spec 1406 1 1407
spec 1398 780 1408
spec 1391 0 1409
mp 982 1410 1041
+ 883 882
= 1412 885
imp 879 1413
imp 793 1414
= 1412 816
imp 889 1416
imp 793 1417
all 1418
= 1412 372
imp 889 1420
imp 821 1421
all 1422
all 1423
spec 1064 57 1065
spec 1424 57 1425
spec 1419 617 1426
spec 1415 8 1427
mp 793 1428 876
mp 879 1429 945
mp 1385 1411 1430
= 724 785
= 1381 1077
imp 974 1433
imp 1076 1434
= 736 0
+ 57 736
= 1437 11
imp 1436 1438
imp 1081 1439
all 1440
spec 1090 724 1091
spec 1441 975 1442
spec 1435 785 1443
mp 1074 1444 1116
mp 1432 1445 1149
subst 1382 1383 1274 1431 1446
spec 353 724 682
subst 1379 1380 1274 1447 1448
mp 1355 1378 1449
mp 1228 1450 1264
subst 778 1275 781 1354 1451
subst 778 781 769 1273 1452
mp 775 776 1453
intro 1454
mp 735 773 1455
= 259 57
imp 1457 95
all 1458
imp 1459 95
= 744 724
imp 1461 95
all 1462
imp 1463 95
imp 178 1464
imp 1460 1465
= 236 57
imp 1467 95
all 1468
imp 1469 95
+ 964 0
= 1471 724
imp 1472 95
all 1473
imp 1474 95
imp 109 1475
imp 1470 1476
all 1477
= 547 113
imp 1479 95
all 1480
imp 1481 95
+ 238 20
+ 1483 0
= 1484 136
imp 1485 95
all 1486
imp 1487 95
imp 109 1488
imp 1482 1489
all 1490
all 1491
spec 145 9 682
spec 1492 57 1493
spec 1478 185 1494
spec 1466 8 1495
mp 706 1496 682
mp 231 1497 682
mp 731 1456 1498
mp 723 725 1499
intro 1500
mp 714 716 1501
mp 109 713 1502
= 259 8
imp 1504 95
all 1505
imp 1506 95
imp 1507 95
imp 1508 510
spec 343 8 682
spec 1509 0 1510
s 1121
+ 1512 0
= 1513 1121
imp 1514 95
all 1515
imp 1516 95
spec 173 5 682
+ 8 160
+ 1519 0
= 1520 1121
imp 1521 95
all 1522
imp 1523 95
= 1513 1519
imp 1525 95
all 1526
imp 1527 95
+ 1 20
s 1529
+ 1530 0
+ 20 258
= 1531 1532
imp 1533 95
all 1534
imp 1535 95
+ 1532 0
= 1537 8
imp 1538 95
all 1539
imp 1540 95
= 1531 8
imp 1542 95
all 1543
imp 1544 95
imp 1541 1545
imp 1536 1546
+ 1 113
s 1548
+ 1549 0
= 1550 20
imp 1551 95
all 1552
imp 1553 95
= 1550 8
imp 1555 95
all 1556
imp 1557 95
imp 109 1558
imp 1554 1559
all 1560
+ 0 9
s 5
spec 126 1563 682
spec 1561 1562 1564
spec 1547 5 1565
+ 1563 8
= 1567 1562
spec 1526 8 682
+ 1512 20
= 1570 0
+ 61 784
= 0 1519
= 1519 0
+ 1155 785
+ 1154 784
= 1576 784
+ 1159 795
= 1578 795
+ 1162 800
+ 61 795
= 1580 1581
imp 1579 1582
imp 881 1583
+ 1167 808
= 1585 8
+ 1170 813
= 1587 816
imp 1586 1588
imp 881 1589
all 1590
+ 1176 823
= 1592 8
+ 1179 828
= 1594 372
imp 1593 1595
imp 894 1596
all 1597
all 1598
+ 1015 1
+ 1600 113
= 1601 8
+ 61 1600
+ 1603 901
= 1604 372
imp 1602 1605
imp 894 1606
all 1607
all 1608
all 1609
spec 917 1154 929
spec 1610 784 1611
spec 1599 57 1612
spec 1591 784 1613
spec 1584 0 1614
mp 881 1615 935
+ 1199 882
= 1617 882
imp 793 1618
imp 793 1619
= 792 8
= 1617 816
imp 1621 1622
imp 793 1623
all 1624
= 1617 372
imp 1621 1626
imp 821 1627
all 1628
all 1629
= 1548 8
+ 1199 841
= 1632 372
imp 1631 1633
imp 821 1634
all 1635
all 1636
all 1637
spec 857 1 870
spec 1638 57 1639
spec 1630 57 1640
spec 1625 57 1641
spec 1620 8 1642
mp 793 1643 876
mp 793 1644 876
mp 1577 1616 1645
= 8 1236
+ 1236 0
= 1519 1648
imp 958 1649
imp 1647 1650
= 258 0
= 1532 11
imp 1652 1653
imp 40 1654
all 1655
spec 351 0 682
spec 350 9 1657
spec 1656 1155 1658
spec 1651 785 1659
mp 1228 1660 1264
mp 949 1661 1151
subst 1574 1575 1572 1646 1662
refl 1562
law 1664
subst 1573 1562 1572 1663 1665
+ 788 977
+ 801 987
= 1668 1581
imp 985 1669
imp 881 1670
+ 814 996
= 1672 816
imp 994 1673
imp 881 1674
all 1675
+ 829 1008
= 1677 372
imp 1006 1678
imp 894 1679
all 1680
all 1681
+ 61 1016
+ 1683 901
= 1684 372
imp 1018 1685
imp 894 1686
all 1687
all 1688
all 1689
spec 917 787 929
spec 1690 976 1691
spec 1682 57 1692
spec 1676 784 1693
spec 1671 0 1694
mp 881 1695 935
mp 980 1696 1071
= 1563 788
+ 779 796
= 1512 1699
+ 1699 0
= 1570 1701
imp 281 1702
imp 1700 1703
= 1530 8
+ 1530 113
= 1706 11
imp 632 1707
imp 1705 1708
all 1709
= 1549 8
+ 1549 20
= 1712 11
imp 281 1713
imp 1711 1714
all 1715
all 1716
spec 351 1563 682
spec 1717 8 1718
spec 1710 788 1719
spec 1704 977 1720
= 1512 0
+ 57 5
+ 57 1121
= 1724 0
= 5 1155
= 1121 0
= 1724 1077
imp 1727 1728
imp 1076 1729
= 1529 0
+ 57 1529
= 1732 11
imp 1731 1733
imp 1081 1734
all 1735
spec 1090 5 1091
spec 1736 975 1737
spec 1730 1155 1738
mp 1074 1739 1116
+ 54 1154
+ 1741 1155
+ 1154 1154
= 1743 1154
+ 1159 1159
= 1745 1159
+ 54 1159
+ 1747 1162
= 1748 1162
imp 1746 1749
imp 793 1750
+ 1167 1167
= 1752 8
+ 54 1167
+ 1754 1170
= 1755 816
imp 1753 1756
imp 793 1757
all 1758
+ 1176 1176
= 1760 8
+ 54 1176
+ 1762 1179
= 1763 372
imp 1761 1764
imp 821 1765
all 1766
all 1767
+ 54 1600
+ 1769 841
= 1770 372
imp 1602 1771
imp 821 1772
all 1773
all 1774
all 1775
spec 857 1154 870
spec 1776 1154 1777
spec 1768 57 1778
spec 1759 1154 1779
spec 1751 0 1780
mp 793 1781 876
+ 1199 1199
= 1783 1199
imp 982 1784
imp 982 1785
= 981 8
= 1783 998
imp 1787 1788
imp 982 1789
all 1790
= 1783 372
imp 1787 1792
imp 1003 1793
all 1794
all 1795
+ 1199 901
= 1797 372
imp 1631 1798
imp 1003 1799
all 1800
all 1801
all 1802
spec 1034 1 1035
spec 1803 1 1804
spec 1796 1 1805
spec 1791 1 1806
spec 1786 8 1807
mp 982 1808 1041
mp 982 1809 1041
mp 1744 1782 1810
= 1 1741
+ 786 1159
= 1 1813
+ 1813 0
= 1121 1815
imp 105 1816
imp 1814 1817
= 1 8
= 1529 11
imp 281 1820
imp 1819 1821
all 1822
all 1823
spec 351 1 682
spec 1824 0 1825
spec 1823 1741 1826
spec 1818 1155 1827
= 1 1154
= 1 0
= 1 1097
imp 1830 1831
spec 359 1 1100
spec 1832 1154 1833
= 1 1
= 1 356
imp 1830 1836
spec 1109 1 1110
spec 1837 1 1838
refl 1
law 1840
mp 1835 1839 1841
mp 1829 1834 1842
mp 1812 1828 1843
mp 1228 1844 1264
subst 1727 1742 1155 1811 1845
mp 1726 1740 1846
subst 1725 1156 788 1227 1847
spec 353 5 682
subst 1722 1723 788 1848 1849
mp 1698 1721 1850
mp 1073 1851 1147
subst 1571 1667 1572 1697 1852
subst 1571 1572 1562 1666 1853
mp 1568 1569 1854
intro 1855
mp 1528 1566 1856
= 28 1
imp 1858 95
all 1859
imp 1860 95
= 1537 1121
imp 1862 95
all 1863
imp 1864 95
imp 1507 1865
imp 1861 1866
+ 345 0
= 1868 1121
imp 1869 95
all 1870
imp 1871 95
imp 109 1872
imp 657 1873
all 1874
spec 145 0 682
spec 144 1 1876
spec 1875 9 1877
spec 1867 0 1878
mp 693 1879 682
mp 178 1880 682
mp 1524 1857 1881
mp 1517 1518 1882
intro 1883
mp 341 1511 1884
mp 196 1503 1885
intro 1886
intro 1887
gen 1888
gen 1889
spec 709 539 1890
spec 702 362 1891
mp 639 1892 682
mp 688 1893 682
mp 689 682 1894
intro 1895
dne 1896
intro 1897
imp 225 95
= 10 57
imp 1900 95
all 1901
imp 1902 95
imp 1899 1903
spec 233 57 682
spec 1904 539 1905
mp 680 1906 682
mp 688 1898 1907
mp 681 682 1908
intro 1909
+ 57 362
= 1911 558
= 237 57
= 0 363
= 0 558
imp 1914 1915
imp 1913 1916
imp 1912 1917
+ 57 539
= 1919 533
= 8 57
+ 539 8
= 0 1922
= 0 533
imp 1923 1924
imp 1921 1925
imp 1920 1926
all 1927
v n10
= 717 1929
= 0 21
= 0 1929
imp 1931 1932
imp 1921 1933
imp 1930 1934
all 1935
all 1936
= 717 113
imp 1931 317
imp 1921 1939
imp 1938 1940
all 1941
all 1942
all 1943
= 129 8
imp 1945 95
all 1946
imp 1947 95
= 11 128
imp 1949 95
all 1950
imp 1951 95
spec 206 0 682
spec 205 113 1953
= 236 8
imp 1955 95
all 1956
imp 1957 95
imp 1958 95
= 547 8
imp 1960 95
all 1961
imp 1962 95
imp 1963 95
= 11 237
imp 1965 95
all 1966
imp 1967 95
imp 1964 1968
spec 343 113 682
spec 1969 0 1970
+ 128 57
+ 1972 345
+ 1973 8
s 1974
+ 1975 0
= 1976 1974
imp 1977 95
all 1978
imp 1979 95
+ 113 57
+ 1981 21
+ 1982 0
spec 173 1983 682
+ 736 20
+ 1985 8
+ 1986 235
+ 1987 0
= 1988 1974
imp 1989 95
all 1990
imp 1991 95
= 1976 1987
imp 1993 95
all 1994
imp 1995 95
+ 237 57
+ 1997 365
+ 1998 20
s 1999
+ 2000 0
+ 755 113
+ 2002 20
+ 2003 238
= 2001 2004
imp 2005 95
all 2006
imp 2007 95
+ 2004 0
= 2009 8
imp 2010 95
all 2011
imp 2012 95
= 2001 8
imp 2014 95
all 2015
imp 2016 95
imp 2013 2017
imp 2008 2018
+ 362 57
+ 2020 600
+ 2021 113
s 2022
+ 2023 0
= 2024 20
imp 2025 95
all 2026
imp 2027 95
= 2024 8
imp 2029 95
all 2030
imp 2031 95
imp 109 2032
imp 2028 2033
all 2034
+ 717 8
+ 2036 0
+ 2037 258
s 1983
spec 126 2039 682
spec 2035 2038 2040
spec 2019 1983 2041
+ 2039 1
= 2043 2038
spec 1994 1 682
+ 1975 1
= 2046 0
+ 794 1285
+ 779 2048
+ 61 2049
= 0 1987
= 1987 0
+ 794 810
+ 779 2053
+ 61 2054
+ 355 808
+ 786 2056
+ 54 2057
+ 2055 2058
+ 2054 2057
= 2060 2049
+ 807 825
+ 794 2062
+ 809 823
+ 355 2064
+ 2063 2065
+ 807 1294
+ 794 2067
= 2066 2068
+ 61 2063
+ 54 2065
+ 2070 2071
+ 61 2068
= 2072 2073
imp 2069 2074
imp 881 2075
+ 822 1016
+ 807 2077
+ 824 837
+ 809 2079
+ 2078 2080
= 2081 8
+ 61 2078
+ 54 2080
+ 2083 2084
= 2085 816
imp 2082 2086
imp 881 2087
all 2088
* 1 362
+ 2090 57
+ 836 2091
+ 822 2092
* 57 362
+ 2094 57
+ 1015 2095
+ 824 2096
+ 2093 2097
= 2098 8
+ 61 2093
+ 54 2097
+ 2100 2101
= 2102 372
imp 2099 2103
imp 894 2104
all 2105
all 2106
* 1 539
+ 2108 57
+ 2094 2109
+ 836 2110
+ 2111 113
= 2112 8
+ 61 2111
+ 2114 901
= 2115 372
imp 2113 2116
imp 894 2117
all 2118
all 2119
all 2120
spec 917 2054 929
spec 2121 2057 2122
spec 2107 57 2123
spec 2089 2049 2124
spec 2076 0 2125
mp 881 2126 935
+ 2053 2056
= 2128 2048
+ 2062 2064
= 2130 2067
+ 61 2062
+ 54 2064
+ 2132 2133
+ 61 2067
= 2134 2135
imp 2131 2136
imp 881 2137
+ 2077 2079
= 2139 8
+ 61 2077
+ 54 2079
+ 2141 2142
= 2143 816
imp 2140 2144
imp 881 2145
all 2146
+ 2092 2096
= 2148 8
+ 61 2092
+ 54 2096
+ 2150 2151
= 2152 372
imp 2149 2153
imp 894 2154
all 2155
all 2156
+ 2110 113
= 2158 8
+ 61 2110
+ 2160 901
= 2161 372
imp 2159 2162
imp 894 2163
all 2164
all 2165
all 2166
spec 917 2053 929
spec 2167 2056 2168
spec 2157 57 2169
spec 2147 2048 2170
spec 2138 8 2171
mp 881 2172 935
= 1392 1285
= 1399 1294
+ 829 828
+ 61 1294
= 2176 2177
imp 2175 2178
imp 881 2179
+ 1016 837
= 2181 8
+ 1683 840
= 2183 816
imp 2182 2184
imp 881 2185
all 2186
+ 2091 2095
= 2188 8
+ 61 2091
+ 54 2095
+ 2190 2191
= 2192 372
imp 2189 2193
imp 894 2194
all 2195
all 2196
+ 2109 113
= 2198 8
+ 61 2109
+ 2200 901
= 2201 372
imp 2199 2202
imp 894 2203
all 2204
all 2205
all 2206
spec 917 810 929
spec 2207 808 2208
spec 2197 57 2209
spec 2187 1285 2210
spec 2180 20 2211
mp 881 2212 935
spec 1415 113 1427
mp 793 2214 876
mp 879 2215 945
mp 2174 2213 2216
mp 2129 2173 2217
mp 2061 2127 2218
= 258 2058
= 2037 2055
+ 779 2063
= 1986 2222
= 235 0
+ 2222 0
= 1987 2225
imp 2224 2226
imp 2223 2227
= 2003 8
= 238 0
= 2004 11
imp 2230 2231
imp 2229 2232
all 2233
+ 563 128
+ 2235 113
= 2236 8
+ 2236 20
= 2238 11
imp 281 2239
imp 2237 2240
all 2241
all 2242
spec 351 2037 682
spec 2243 258 2244
spec 2234 2055 2245
spec 2228 2058 2246
= 1986 0
+ 54 2054
+ 355 1167
+ 786 2250
+ 61 2251
+ 2249 2252
+ 2054 2251
= 2254 2054
+ 809 1176
+ 355 2256
+ 2063 2257
= 2258 2063
+ 54 2063
+ 61 2257
+ 2260 2261
= 2262 2070
imp 2259 2263
imp 793 2264
+ 824 1600
+ 809 2266
+ 2078 2267
= 2268 8
+ 54 2078
+ 61 2267
+ 2270 2271
= 2272 816
imp 2269 2273
imp 793 2274
all 2275
+ 2090 1
+ 1015 2277
+ 824 2278
+ 2093 2279
= 2280 8
+ 54 2093
+ 61 2279
+ 2282 2283
= 2284 372
imp 2281 2285
imp 821 2286
all 2287
all 2288
+ 54 2111
+ 2290 841
= 2291 372
imp 2113 2292
imp 821 2293
all 2294
all 2295
all 2296
spec 857 2054 870
spec 2297 2251 2298
spec 2289 57 2299
spec 2276 2054 2300
spec 2265 0 2301
mp 793 2302 876
+ 2053 2250
= 2304 2053
+ 2062 2256
= 2306 2062
+ 54 2256
+ 2132 2308
= 2309 2132
imp 2307 2310
imp 881 2311
+ 2077 2266
= 2313 8
+ 54 2266
+ 2141 2315
= 2316 816
imp 2314 2317
imp 881 2318
all 2319
+ 2092 2278
= 2321 8
+ 54 2278
+ 2150 2323
= 2324 372
imp 2322 2325
imp 894 2326
all 2327
all 2328
spec 2167 2250 2168
spec 2329 57 2330
spec 2320 2053 2331
spec 2312 8 2332
mp 881 2333 935
= 1168 810
= 1177 825
+ 829 1762
= 2337 829
imp 2336 2338
imp 881 2339
+ 1016 1600
= 2341 8
+ 1683 1769
= 2343 816
imp 2342 2344
imp 881 2345
all 2346
+ 2091 2277
= 2348 8
+ 54 2277
+ 2190 2350
= 2351 372
imp 2349 2352
imp 894 2353
all 2354
all 2355
spec 2207 1167 2208
spec 2356 57 2357
spec 2347 810 2358
spec 2340 20 2359
mp 881 2360 935
spec 1203 113 1223
mp 982 2362 1041
mp 881 2363 935
mp 2335 2361 2364
mp 2305 2334 2365
mp 2255 2303 2366
= 0 2252
= 2036 2249
+ 786 2063
= 1985 2370
+ 2370 0
= 1986 2372
imp 105 2373
imp 2371 2374
= 2002 8
= 2003 11
imp 281 2377
imp 2376 2378
all 2379
= 2235 8
+ 2235 20
= 2382 11
imp 281 2383
imp 2381 2384
all 2385
all 2386
spec 351 2036 682
spec 2387 0 2388
spec 2380 2249 2389
spec 2375 2252 2390
= 1985 0
+ 786 2053
+ 54 2393
+ 779 2250
+ 54 2395
+ 2394 2396
+ 2393 2395
= 2398 2054
+ 355 2062
+ 794 2256
+ 2400 2401
= 2402 2063
+ 54 2400
+ 54 2401
+ 2404 2405
= 2406 2260
imp 2403 2407
imp 982 2408
+ 809 2077
+ 807 2266
+ 2410 2411
= 2412 8
+ 54 2410
+ 54 2411
+ 2414 2415
= 2416 998
imp 2413 2417
imp 982 2418
all 2419
+ 824 2092
+ 822 2278
+ 2421 2422
= 2423 8
+ 54 2421
+ 54 2422
+ 2425 2426
= 2427 372
imp 2424 2428
imp 1003 2429
all 2430
all 2431
+ 1015 2110
+ 2433 113
= 2434 8
+ 54 2433
+ 2436 901
= 2437 372
imp 2435 2438
imp 1003 2439
all 2440
all 2441
all 2442
spec 1034 2393 1035
spec 2443 2395 2444
spec 2432 1 2445
spec 2420 2054 2446
spec 2409 0 2447
mp 982 2448 1041
+ 54 2062
+ 61 2256
+ 2450 2451
= 2452 2132
imp 2307 2453
imp 793 2454
+ 54 2077
+ 61 2266
+ 2456 2457
= 2458 816
imp 2314 2459
imp 793 2460
all 2461
+ 54 2092
+ 61 2278
+ 2463 2464
= 2465 372
imp 2322 2466
imp 821 2467
all 2468
all 2469
+ 54 2110
+ 2471 841
= 2472 372
imp 2159 2473
imp 821 2474
all 2475
all 2476
all 2477
spec 857 2053 870
spec 2478 2250 2479
spec 2470 57 2480
spec 2462 2053 2481
spec 2455 8 2482
mp 793 2483 876
mp 2305 2484 2365
mp 2399 2449 2485
= 8 2396
= 717 2394
+ 786 2400
= 736 2489
+ 2489 0
= 1985 2491
imp 281 2492
imp 2490 2493
= 755 8
= 2002 11
imp 632 2496
imp 2495 2497
all 2498
= 563 8
+ 563 20
= 2501 11
imp 281 2502
imp 2500 2503
all 2504
all 2505
spec 351 717 682
spec 2506 8 2507
spec 2499 2394 2508
spec 2494 2396 2509
+ 355 810
+ 786 2511
+ 54 2512
+ 794 1167
+ 786 2514
+ 54 2515
+ 2513 2516
+ 2512 2515
= 2518 2393
+ 809 825
+ 355 2520
+ 807 1176
+ 355 2522
+ 2521 2523
= 2524 2400
+ 54 2521
+ 54 2523
+ 2526 2527
= 2528 2404
imp 2525 2529
imp 982 2530
+ 824 1016
+ 809 2532
+ 822 1600
+ 809 2534
+ 2533 2535
= 2536 8
+ 54 2533
+ 54 2535
+ 2538 2539
= 2540 998
imp 2537 2541
imp 982 2542
all 2543
+ 1015 2091
+ 824 2545
+ 836 2277
+ 824 2547
+ 2546 2548
= 2549 8
+ 54 2546
+ 54 2548
+ 2551 2552
= 2553 372
imp 2550 2554
imp 1003 2555
all 2556
all 2557
+ 2090 2109
+ 1015 2559
+ 2560 113
= 2561 8
+ 54 2560
+ 2563 901
= 2564 372
imp 2562 2565
imp 1003 2566
all 2567
all 2568
all 2569
spec 1034 2512 1035
spec 2570 2515 2571
spec 2558 1 2572
spec 2544 2393 2573
spec 2531 0 2574
mp 982 2575 1041
+ 2511 2514
= 2577 2053
+ 2520 2522
= 2579 2062
+ 54 2520
+ 54 2522
+ 2581 2582
= 2583 2450
imp 2580 2584
imp 982 2585
+ 2532 2534
= 2587 8
+ 54 2532
+ 54 2534
+ 2589 2590
= 2591 998
imp 2588 2592
imp 982 2593
all 2594
+ 2545 2547
= 2596 8
+ 54 2545
+ 54 2547
+ 2598 2599
= 2600 372
imp 2597 2601
imp 1003 2602
all 2603
all 2604
+ 2559 113
= 2606 8
+ 54 2559
+ 2608 901
= 2609 372
imp 2607 2610
imp 1003 2611
all 2612
all 2613
all 2614
spec 1034 2511 1035
spec 2615 2514 2616
spec 2605 1 2617
spec 2595 2053 2618
spec 2586 8 2619
mp 982 2620 1041
= 1180 829
imp 2336 2622
imp 793 2623
+ 1019 1603
= 2625 816
imp 2342 2626
imp 793 2627
all 2628
+ 54 2091
+ 61 2277
+ 2630 2631
= 2632 372
imp 2349 2633
imp 821 2634
all 2635
all 2636
+ 54 2109
+ 2638 841
= 2639 372
imp 2199 2640
imp 821 2641
all 2642
all 2643
all 2644
spec 857 810 870
spec 2645 1167 2646
spec 2637 57 2647
spec 2629 810 2648
spec 2624 20 2649
mp 793 2650 876
mp 2335 2651 2364
mp 2578 2621 2652
mp 2519 2576 2653
= 20 2516
= 57 2513
+ 786 2521
= 57 2657
+ 2657 0
= 736 2659
imp 632 2660
imp 2658 2661
= 128 0
= 755 11
imp 2663 2664
imp 1081 2665
all 2666
spec 1090 20 1091
spec 2667 2513 2668
spec 2662 2516 2669
= 57 2512
spec 1099 2512 1101
= 57 2511
spec 1105 2511 1111
= 57 810
= 57 1106
imp 1096 2676
+ 824 0
= 8 2678
imp 105 2679
all 2680
spec 360 20 682
spec 2681 57 2682
spec 2677 810 2683
= 57 2678
imp 1096 2685
+ 1015 0
= 8 2687
imp 105 2688
all 2689
spec 360 113 682
spec 2690 57 2691
spec 2686 57 2692
mp 1103 2693 1114
mp 2675 2684 2694
mp 2673 2674 2695
mp 2671 2672 2696
mp 2656 2670 2697
+ 786 2523
= 0 2699
= 2699 0
spec 6 20 682
+ 1 2515
+ 1 2523
= 2704 5
= 2523 0
+ 1 2514
+ 1 2522
= 2708 5
= 2522 0
+ 20 1
add0 20
law 2712
+ 20 1167
+ 113 1176
= 2715 114
= 1176 0
= 1176 2
spec 55 113 682
refl 1167
law 2720
subst 2718 809 1 2719 2721
subst 2717 981 1 1246 2722
refl 2714
law 2724
subst 2716 1167 1 2723 2725
+ 0 1176
= 2522 2727
spec 62 20 682
refl 2514
law 2730
subst 2728 794 20 2729 2731
subst 2710 2714 2711 2726 2732
subst 2710 2711 20 2713 2733
refl 2707
law 2735
subst 2709 2514 20 2734 2736
+ 0 2522
= 2523 2738
refl 2515
law 2740
subst 2739 786 1 1248 2741
subst 2706 2707 1529 2737 2742
subst 2706 1529 20 2702 2743
refl 2703
law 2745
subst 2705 2515 20 2744 2746
+ 0 2523
= 2699 2748
refl 2516
law 2750
subst 2749 54 1 1141 2751
subst 2701 2703 1529 2747 2752
subst 2701 1529 20 2702 2753
subst 2700 2516 20 2754 2751
mp 2655 2698 2755
subst 1436 2517 2394 2654 2756
mp 2488 2510 2757
+ 786 2401
= 0 2759
= 2759 0
+ 1 2395
+ 1 2401
= 2763 5
= 2401 0
+ 8 2250
+ 20 2256
= 2767 28
= 2256 0
+ 1 1167
+ 1 1176
= 2771 5
refl 2770
law 2773
subst 2772 1167 1 2723 2774
= 2256 2727
spec 55 20 682
refl 2250
law 2778
subst 2776 355 1 2777 2779
subst 2769 2770 981 2775 2780
subst 2769 981 1 1246 2781
refl 2766
law 2783
subst 2768 2250 1 2782 2784
+ 0 2256
= 2401 2786
refl 2395
law 2788
subst 2787 779 8 1131 2789
subst 2765 2766 1127 2785 2790
subst 2765 1127 8 1129 2791
refl 2762
law 2793
subst 2764 2395 8 2792 2794
+ 0 2401
= 2759 2796
refl 2396
law 2798
subst 2797 54 1 1141 2799
subst 2761 2762 1121 2795 2800
subst 2761 1121 8 1122 2801
subst 2760 2396 8 2802 2799
mp 2487 2758 2803
subst 2392 2397 2249 2486 2804
mp 2369 2391 2805
+ 779 2257
= 0 2807
= 2807 0
+ 0 2251
+ 8 2257
= 2811 11
= 2257 0
+ 1 2250
+ 1 2256
= 2815 5
refl 2814
law 2817
subst 2816 2250 1 2782 2818
= 2257 2786
refl 2251
law 2821
subst 2820 786 1 1248 2822
subst 2813 2814 981 2819 2823
subst 2813 981 1 1246 2824
refl 2810
law 2826
subst 2812 2251 1 2825 2827
+ 0 2257
= 2807 2829
refl 2252
law 2831
subst 2830 61 0 1258 2832
subst 2809 2810 2 2828 2833
subst 2809 2 0 1240 2834
subst 2808 2252 0 2835 2832
mp 2368 2806 2836
subst 2248 2253 2055 2367 2837
mp 2221 2247 2838
= 755 0
+ 355 992
+ 786 2841
+ 54 2842
+ 2513 2843
+ 2512 2842
= 2845 2057
+ 809 1004
+ 355 2847
+ 2521 2848
= 2849 2065
+ 54 2848
+ 2526 2851
= 2852 2071
imp 2850 2853
imp 982 2854
+ 836 1
+ 824 2856
+ 809 2857
+ 2533 2858
= 2859 8
+ 54 2858
+ 2538 2861
= 2862 998
imp 2860 2863
imp 982 2864
all 2865
+ 2094 1
+ 1015 2867
+ 824 2868
+ 2546 2869
= 2870 8
+ 54 2869
+ 2551 2872
= 2873 372
imp 2871 2874
imp 1003 2875
all 2876
all 2877
spec 2570 2842 2571
spec 2878 1 2879
spec 2866 2057 2880
spec 2855 0 2881
mp 982 2882 1041
+ 2511 2841
= 2884 2056
+ 2520 2847
= 2886 2064
+ 54 2847
+ 2581 2888
= 2889 2133
imp 2887 2890
imp 982 2891
+ 2532 2857
= 2893 8
+ 54 2857
+ 2589 2895
= 2896 998
imp 2894 2897
imp 982 2898
all 2899
+ 2545 2868
= 2901 8
+ 54 2868
+ 2598 2903
= 2904 372
imp 2902 2905
imp 1003 2906
all 2907
all 2908
spec 2615 2841 2616
spec 2909 1 2910
spec 2900 2056 2911
spec 2892 8 2912
mp 982 2913 1041
= 993 808
= 1005 823
= 1009 828
imp 2916 2917
imp 982 2918
+ 1016 2856
= 2920 8
+ 54 2856
+ 1019 2922
= 2923 998
imp 2921 2924
imp 982 2925
all 2926
+ 2091 2867
= 2928 8
+ 54 2867
+ 2630 2930
= 2931 372
imp 2929 2932
imp 1003 2933
all 2934
all 2935
+ 2638 901
= 2937 372
imp 2199 2938
imp 1003 2939
all 2940
all 2941
all 2942
spec 1034 810 1035
spec 2943 992 2944
spec 2936 1 2945
spec 2927 808 2946
spec 2919 20 2947
mp 982 2948 1041
spec 1047 113 1068
mp 793 2950 876
mp 881 2951 935
mp 2915 2949 2952
mp 2885 2914 2953
mp 2846 2883 2954
= 113 2843
= 755 2659
imp 2663 2957
imp 2658 2958
= 237 0
= 563 11
imp 2960 2961
imp 1081 2962
all 2963
spec 1090 113 1091
spec 2964 2513 2965
spec 2959 2843 2966
mp 2656 2967 2697
+ 786 2848
= 0 2969
= 2969 0
spec 6 113 682
+ 1 2842
+ 1 2848
= 2974 5
= 2848 0
+ 1 2841
+ 1 2847
= 2978 5
= 2847 0
+ 1 992
+ 1 1004
= 2982 5
= 1004 0
+ 113 1
add0 113
law 2986
= 1004 2
spec 62 113 682
refl 992
law 2990
subst 2988 807 113 2989 2991
subst 2984 2985 113 2987 2992
refl 2981
law 2994
subst 2983 992 113 2993 2995
+ 0 1004
= 2847 2997
refl 2841
law 2999
subst 2998 355 1 2777 3000
subst 2980 2981 1548 2996 3001
subst 2980 1548 113 2972 3002
refl 2977
law 3004
subst 2979 2841 113 3003 3005
+ 0 2847
= 2848 3007
refl 2842
law 3009
subst 3008 786 1 1248 3010
subst 2976 2977 1548 3006 3011
subst 2976 1548 113 2972 3012
refl 2973
law 3014
subst 2975 2842 113 3013 3015
+ 0 2848
= 2969 3017
refl 2843
law 3019
subst 3018 54 1 1141 3020
subst 2971 2973 1548 3016 3021
subst 2971 1548 113 2972 3022
subst 2970 2843 113 3023 3020
mp 2956 2968 3024
subst 2840 2844 2058 2955 3025
spec 353 113 682
subst 2224 736 2058 3026 3027
mp 2220 2839 3028
subst 2052 2059 2050 2219 3029
refl 2038
law 3031
subst 2051 2038 2050 3030 3032
+ 54 2251
+ 2050 3034
+ 2049 2251
= 3036 2049
+ 2068 2257
= 3038 2068
+ 54 2257
+ 2073 3040
= 3041 2073
imp 3039 3042
imp 881 3043
+ 822 1304
+ 807 3045
+ 3046 2267
= 3047 8
+ 61 3046
+ 54 2267
+ 3049 3050
= 3051 816
imp 3048 3052
imp 881 3053
all 3054
+ 2094 617
+ 836 3056
+ 822 3057
+ 3058 2279
= 3059 8
+ 61 3058
+ 54 2279
+ 3061 3062
= 3063 372
imp 3060 3064
imp 894 3065
all 3066
all 3067
* 57 539
+ 3069 617
+ 2094 3070
+ 836 3071
+ 3072 113
= 3073 8
+ 61 3072
+ 3075 901
= 3076 372
imp 3074 3077
imp 894 3078
all 3079
all 3080
all 3081
spec 917 2049 929
spec 3082 2251 3083
spec 3068 57 3084
spec 3055 2049 3085
spec 3044 0 3086
mp 881 3087 935
+ 2048 2250
= 3089 2048
+ 2067 2256
= 3091 2067
+ 2135 2308
= 3093 2135
imp 3092 3094
imp 881 3095
+ 3045 2266
= 3097 8
+ 61 3045
+ 3099 2315
= 3100 816
imp 3098 3101
imp 881 3102
all 3103
+ 3057 2278
= 3105 8
+ 61 3057
+ 3107 2323
= 3108 372
imp 3106 3109
imp 894 3110
all 3111
all 3112
+ 3071 113
= 3114 8
+ 61 3071
+ 3116 901
= 3117 372
imp 3115 3118
imp 894 3119
all 3120
all 3121
all 3122
spec 917 2048 929
spec 3123 2250 3124
spec 3113 57 3125
spec 3104 2048 3126
spec 3096 8 3127
mp 881 3128 935
= 1286 1285
= 1295 1294
+ 2177 1762
= 3132 2177
imp 3131 3133
imp 881 3134
+ 1304 1600
= 3136 8
+ 61 1304
+ 3138 1769
= 3139 816
imp 3137 3140
imp 881 3141
all 3142
+ 3056 2277
= 3144 8
+ 61 3056
+ 3146 2350
= 3147 372
imp 3145 3148
imp 894 3149
all 3150
all 3151
+ 3070 113
= 3153 8
+ 61 3070
+ 3155 901
= 3156 372
imp 3154 3157
imp 894 3158
all 3159
all 3160
all 3161
spec 917 1285 929
spec 3162 1167 3163
spec 3152 57 3164
spec 3143 1285 3165
spec 3135 20 3166
mp 881 3167 935
spec 1326 113 1349
mp 881 3169 935
mp 1322 3170 1352
mp 3130 3168 3171
mp 3090 3129 3172
mp 3037 3088 3173
= 1 3034
= 2039 2050
+ 779 2068
= 1975 3177
+ 3177 0
= 2046 3179
imp 1830 3180
imp 3178 3181
= 2000 8
+ 2000 1
= 3184 11
imp 1830 3185
imp 3183 3186
all 3187
= 2023 8
+ 2023 20
= 3190 11
imp 281 3191
imp 3189 3192
all 3193
all 3194
spec 351 2039 682
spec 3195 1 3196
spec 3188 2050 3197
spec 3182 3034 3198
= 1975 0
+ 57 1983
+ 57 1974
= 3202 0
+ 794 808
+ 779 3204
+ 61 3205
+ 2513 3206
+ 2512 3205
= 3208 2049
+ 807 823
+ 794 3210
+ 2521 3211
= 3212 2068
+ 61 3211
+ 2526 3214
= 3215 2073
imp 3213 3216
imp 793 3217
+ 822 837
+ 807 3219
+ 2533 3220
= 3221 8
+ 61 3220
+ 2538 3223
= 3224 816
imp 3222 3225
imp 793 3226
all 3227
+ 836 2095
+ 822 3229
+ 2546 3230
= 3231 8
+ 61 3230
+ 2551 3233
= 3234 372
imp 3232 3235
imp 821 3236
all 3237
all 3238
+ 2563 841
= 3240 372
imp 2562 3241
imp 821 3242
all 3243
all 3244
all 3245
spec 857 2512 870
spec 3246 3205 3247
spec 3239 57 3248
spec 3228 2049 3249
spec 3218 0 3250
mp 793 3251 876
+ 2511 3204
= 3253 2048
+ 2520 3210
= 3255 2067
+ 61 3210
+ 2581 3257
= 3258 2135
imp 3256 3259
imp 793 3260
+ 2532 3219
= 3262 8
+ 61 3219
+ 2589 3264
= 3265 816
imp 3263 3266
imp 793 3267
all 3268
+ 2545 3229
= 3270 8
+ 61 3229
+ 2598 3272
= 3273 372
imp 3271 3274
imp 821 3275
all 3276
all 3277
+ 2608 841
= 3279 372
imp 2607 3280
imp 821 3281
all 3282
all 3283
all 3284
spec 857 2511 870
spec 3285 3204 3286
spec 3278 57 3287
spec 3269 2048 3288
spec 3261 8 3289
mp 793 3290 876
+ 61 823
+ 1007 3292
= 3293 2177
imp 2175 3294
imp 793 3295
+ 61 837
+ 1019 3297
= 3298 816
imp 2182 3299
imp 793 3300
all 3301
+ 61 2095
+ 2630 3303
= 3304 372
imp 2189 3305
imp 821 3306
all 3307
all 3308
spec 2645 808 2646
spec 3309 57 3310
spec 3302 1285 3311
spec 3296 20 3312
mp 793 3313 876
mp 2174 3314 2216
mp 3254 3291 3315
mp 3209 3252 3316
= 1983 3206
= 1974 0
= 3202 2659
imp 3319 3320
imp 2658 3321
= 1999 0
+ 57 1999
= 3324 11
imp 3323 3325
imp 1081 3326
all 3327
spec 1090 1983 1091
spec 3328 2513 3329
spec 3322 3206 3330
mp 2656 3331 2697
+ 54 3205
+ 3333 2252
+ 3205 2251
= 3335 3205
+ 3211 2257
= 3337 3211
+ 54 3211
+ 3339 2261
= 3340 3214
imp 3338 3341
imp 793 3342
+ 3220 2267
= 3344 8
+ 54 3220
+ 3346 2271
= 3347 816
imp 3345 3348
imp 793 3349
all 3350
+ 3230 2279
= 3352 8
+ 54 3230
+ 3354 2283
= 3355 372
imp 3353 3356
imp 821 3357
all 3358
all 3359
+ 3069 57
+ 2094 3361
+ 836 3362
+ 3363 113
= 3364 8
+ 54 3363
+ 3366 841
= 3367 372
imp 3365 3368
imp 821 3369
all 3370
all 3371
all 3372
spec 857 3205 870
spec 3373 2251 3374
spec 3360 57 3375
spec 3351 3205 3376
spec 3343 0 3377
mp 793 3378 876
+ 3204 2250
= 3380 3204
+ 3210 2256
= 3382 3210
+ 3257 2308
= 3384 3257
imp 3383 3385
imp 881 3386
+ 3219 2266
= 3388 8
+ 3264 2315
= 3390 816
imp 3389 3391
imp 881 3392
all 3393
+ 3229 2278
= 3395 8
+ 3272 2323
= 3397 372
imp 3396 3398
imp 894 3399
all 3400
all 3401
+ 3362 113
= 3403 8
+ 61 3362
+ 3405 901
= 3406 372
imp 3404 3407
imp 894 3408
all 3409
all 3410
all 3411
spec 917 3204 929
spec 3412 2250 3413
spec 3402 57 3414
spec 3394 3204 3415
spec 3387 8 3416
mp 881 3417 935
+ 808 1167
= 3419 808
+ 823 1176
= 3421 823
+ 3292 1762
= 3423 3292
imp 3422 3424
imp 881 3425
+ 837 1600
= 3427 8
+ 3297 1769
= 3429 816
imp 3428 3430
imp 881 3431
all 3432
+ 2095 2277
= 3434 8
+ 3303 2350
= 3436 372
imp 3435 3437
imp 894 3438
all 3439
all 3440
+ 3361 113
= 3442 8
+ 61 3361
+ 3444 901
= 3445 372
imp 3443 3446
imp 894 3447
all 3448
all 3449
all 3450
spec 917 808 929
spec 3451 1167 3452
spec 3441 57 3453
spec 3433 808 3454
spec 3426 20 3455
mp 881 3456 935
+ 882 1199
= 3458 882
imp 881 3459
imp 881 3460
= 3458 816
imp 1048 3462
imp 881 3463
all 3464
= 3458 372
imp 1048 3466
imp 894 3467
all 3468
all 3469
spec 908 1 930
spec 3470 57 3471
spec 3465 57 3472
spec 3461 113 3473
mp 881 3474 935
mp 881 3475 935
mp 3420 3457 3476
mp 3381 3418 3477
mp 3336 3379 3478
= 1982 3333
+ 786 3211
= 1973 3481
+ 3481 0
= 1974 3483
imp 105 3484
imp 3482 3485
= 1998 8
= 1999 11
imp 281 3488
imp 3487 3489
all 3490
= 2021 8
+ 2021 20
= 3493 11
imp 281 3494
imp 3492 3495
all 3496
all 3497
spec 351 1982 682
spec 3498 0 3499
spec 3491 3333 3500
spec 3486 2252 3501
= 1973 0
+ 779 2514
+ 54 3504
+ 2058 3505
+ 2057 3504
= 3507 3205
+ 794 2522
+ 2065 3509
= 3510 3211
+ 54 3509
+ 2071 3512
= 3513 3339
imp 3511 3514
imp 982 3515
+ 807 2534
+ 2080 3517
= 3518 8
+ 54 3517
+ 2084 3520
= 3521 998
imp 3519 3522
imp 982 3523
all 3524
+ 822 2547
+ 2097 3526
= 3527 8
+ 54 3526
+ 2101 3529
= 3530 372
imp 3528 3531
imp 1003 3532
all 3533
all 3534
+ 2090 3361
+ 1015 3536
+ 3537 113
= 3538 8
+ 54 3537
+ 3540 901
= 3541 372
imp 3539 3542
imp 1003 3543
all 3544
all 3545
all 3546
spec 1034 2057 1035
spec 3547 3504 3548
spec 3535 1 3549
spec 3525 3205 3550
spec 3516 0 3551
mp 982 3552 1041
+ 2056 2514
= 3554 3204
+ 2064 2522
= 3556 3210
+ 61 2522
+ 2133 3558
= 3559 3257
imp 3557 3560
imp 793 3561
+ 2079 2534
= 3563 8
+ 61 2534
+ 2142 3565
= 3566 816
imp 3564 3567
imp 793 3568
all 3569
+ 2096 2547
= 3571 8
+ 61 2547
+ 2151 3573
= 3574 372
imp 3572 3575
imp 821 3576
all 3577
all 3578
+ 3536 113
= 3580 8
+ 54 3536
+ 3582 841
= 3583 372
imp 3581 3584
imp 821 3585
all 3586
all 3587
all 3588
spec 857 2056 870
spec 3589 2514 3590
spec 3579 57 3591
spec 3570 3204 3592
spec 3562 8 3593
mp 793 3594 876
+ 828 1179
= 3596 3292
imp 3422 3597
imp 793 3598
+ 840 1603
= 3600 816
imp 3428 3601
imp 793 3602
all 3603
+ 2191 2631
= 3605 372
imp 3435 3606
imp 821 3607
all 3608
all 3609
+ 54 3361
+ 3611 841
= 3612 372
imp 3443 3613
imp 821 3614
all 3615
all 3616
all 3617
spec 857 808 870
spec 3618 1167 3619
spec 3610 57 3620
spec 3604 808 3621
spec 3599 20 3622
mp 793 3623 876
mp 3420 3624 3476
mp 3555 3595 3625
mp 3508 3553 3626
= 21 3505
= 1981 2058
+ 786 2065
= 1972 3630
= 345 0
+ 3630 0
= 1973 3633
imp 3632 3634
imp 3631 3635
= 1997 8
= 365 0
= 1998 11
imp 3638 3639
imp 3637 3640
all 3641
= 2020 8
+ 2020 20
= 3644 11
imp 281 3645
imp 3643 3646
all 3647
all 3648
spec 351 1981 682
spec 3649 21 3650
spec 3642 2058 3651
spec 3636 3505 3652
= 1972 0
+ 2843 2513
+ 2842 2512
= 3656 2057
+ 2848 2521
= 3658 2065
+ 2851 2526
= 3660 2071
imp 3659 3661
imp 982 3662
+ 2858 2533
= 3664 8
+ 2861 2538
= 3666 998
imp 3665 3667
imp 982 3668
all 3669
+ 2869 2546
= 3671 8
+ 2872 2551
= 3673 372
imp 3672 3674
imp 1003 3675
all 3676
all 3677
+ 3069 1
+ 2090 3679
+ 1015 3680
+ 3681 113
= 3682 8
+ 54 3681
+ 3684 901
= 3685 372
imp 3683 3686
imp 1003 3687
all 3688
all 3689
all 3690
spec 1034 2842 1035
spec 3691 2512 3692
spec 3678 1 3693
spec 3670 2057 3694
spec 3663 0 3695
mp 982 3696 1041
+ 2841 2511
= 3698 2056
+ 2847 2520
= 3700 2064
+ 2888 2581
= 3702 2133
imp 3701 3703
imp 982 3704
+ 2857 2532
= 3706 8
+ 2895 2589
= 3708 998
imp 3707 3709
imp 982 3710
all 3711
+ 2868 2545
= 3713 8
+ 2903 2598
= 3715 372
imp 3714 3716
imp 1003 3717
all 3718
all 3719
+ 3680 113
= 3721 8
+ 54 3680
+ 3723 901
= 3724 372
imp 3722 3725
imp 1003 3726
all 3727
all 3728
all 3729
spec 1034 2841 1035
spec 3730 2511 3731
spec 3720 1 3732
spec 3712 2056 3733
spec 3705 8 3734
mp 982 3735 1041
+ 992 810
= 3737 808
+ 1004 825
= 3739 823
+ 1008 1007
= 3741 828
imp 3740 3742
imp 982 3743
+ 2856 1016
= 3745 8
+ 2922 1019
= 3747 998
imp 3746 3748
imp 982 3749
all 3750
+ 2867 2091
= 3752 8
+ 2930 2630
= 3754 372
imp 3753 3755
imp 1003 3756
all 3757
all 3758
+ 3679 113
= 3760 8
+ 54 3679
+ 3762 901
= 3763 372
imp 3761 3764
imp 1003 3765
all 3766
all 3767
all 3768
spec 1034 992 1035
spec 3769 810 3770
spec 3759 1 3771
spec 3751 808 3772
spec 3744 20 3773
mp 982 3774 1041
+ 1043 883
= 3776 882
imp 793 3777
imp 881 3778
= 3776 816
imp 1621 3780
imp 881 3781
all 3782
= 3776 372
imp 1621 3784
imp 894 3785
all 3786
all 3787
+ 1043 901
= 3789 372
imp 1631 3790
imp 894 3791
all 3792
all 3793
all 3794
spec 917 1 929
spec 3795 57 3796
spec 3788 57 3797
spec 3783 57 3798
spec 3779 113 3799
mp 881 3800 935
mp 793 3801 876
mp 3738 3775 3802
mp 3699 3736 3803
mp 3657 3697 3804
= 128 2969
+ 2969 0
= 1972 3807
imp 1096 3808
imp 3806 3809
= 237 8
= 1997 11
imp 1096 3812
imp 3811 3813
all 3814
= 362 8
+ 362 20
= 3817 11
imp 281 3818
imp 3816 3819
all 3820
all 3821
spec 351 113 682
spec 3822 57 3823
spec 3815 2843 3824
spec 3810 2513 3825
mp 2956 3826 3024
mp 2656 3827 2697
subst 3654 3655 2058 3805 3828
mp 3629 3653 3829
+ 2516 2396
+ 2515 2395
= 3832 3504
+ 2523 2401
= 3834 3509
+ 2527 2405
= 3836 3512
imp 3835 3837
imp 982 3838
+ 2535 2411
= 3840 8
+ 2539 2415
= 3842 998
imp 3841 3843
imp 982 3844
all 3845
+ 2548 2422
= 3847 8
+ 2552 2426
= 3849 372
imp 3848 3850
imp 1003 3851
all 3852
all 3853
+ 2108 1
+ 2094 3855
+ 1015 3856
+ 3857 113
= 3858 8
+ 54 3857
+ 3860 901
= 3861 372
imp 3859 3862
imp 1003 3863
all 3864
all 3865
all 3866
spec 1034 2515 1035
spec 3867 2395 3868
spec 3854 1 3869
spec 3846 3504 3870
spec 3839 0 3871
mp 982 3872 1041
+ 2514 2250
= 3874 2514
+ 2522 2256
= 3876 2522
+ 2582 2451
= 3878 3558
imp 3877 3879
imp 793 3880
+ 2534 2266
= 3882 8
+ 2590 2457
= 3884 816
imp 3883 3885
imp 793 3886
all 3887
+ 2547 2278
= 3889 8
+ 2599 2464
= 3891 372
imp 3890 3892
imp 821 3893
all 3894
all 3895
+ 3856 113
= 3897 8
+ 54 3856
+ 3899 841
= 3900 372
imp 3898 3901
imp 821 3902
all 3903
all 3904
all 3905
spec 857 2514 870
spec 3906 2250 3907
spec 3896 57 3908
spec 3888 2514 3909
spec 3881 8 3910
mp 793 3911 876
= 1752 1167
= 1760 1176
+ 1179 1762
= 3915 1179
imp 3914 3916
imp 881 3917
+ 1600 1600
= 3919 8
+ 1603 1769
= 3921 816
imp 3920 3922
imp 881 3923
all 3924
+ 2277 2277
= 3926 8
+ 2631 2350
= 3928 372
imp 3927 3929
imp 894 3930
all 3931
all 3932
+ 3855 113
= 3934 8
+ 61 3855
+ 3936 901
= 3937 372
imp 3935 3938
imp 894 3939
all 3940
all 3941
all 3942
spec 917 1167 929
spec 3943 1167 3944
spec 3933 57 3945
spec 3925 1167 3946
spec 3918 20 3947
mp 881 3948 935
spec 1786 113 1807
mp 982 3950 1041
mp 982 3951 1041
mp 3913 3949 3952
mp 3875 3912 3953
mp 3833 3873 3954
= 113 2699
+ 2699 0
= 345 3957
imp 281 3958
imp 3956 3959
= 365 11
imp 632 3961
imp 623 3962
all 3963
+ 237 20
= 3965 11
imp 281 3966
imp 3811 3967
all 3968
all 3969
spec 351 20 682
spec 3970 8 3971
spec 3964 2516 3972
spec 3960 2396 3973
mp 2655 3974 2755
mp 2487 3975 2803
subst 3632 3831 3505 3955 3976
mp 3628 3830 3977
subst 3503 3506 3333 3627 3978
mp 3480 3502 3979
mp 2368 3980 2836
subst 3319 3334 3206 3479 3981
mp 3318 3332 3982
subst 3203 3207 2050 3317 3983
spec 353 1983 682
subst 3200 3201 2050 3984 3985
mp 3176 3199 3986
= 1 2251
spec 1832 2251 1833
= 1 2250
spec 1837 2250 1838
= 1 1167
= 1 1106
imp 1830 3993
spec 2681 1 2682
spec 3994 1167 3995
= 1 2678
imp 1830 3997
spec 2690 1 2691
spec 3998 1 3999
mp 1835 4000 1841
mp 3992 3996 4001
mp 3990 3991 4002
mp 3988 3989 4003
mp 3175 3987 4004
subst 2047 3035 2050 3174 4005
subst 2047 2050 2038 3033 4006
mp 2044 2045 4007
intro 4008
mp 1996 2042 4009
+ 1986 0
= 4011 1973
imp 4012 95
all 4013
imp 4014 95
+ 2003 0
= 4016 1998
imp 4017 95
all 4018
imp 4019 95
+ 1998 8
= 2009 4021
imp 4022 95
all 4023
imp 4024 95
imp 1963 4025
imp 4020 4026
+ 2236 0
= 4028 2021
imp 4029 95
all 4030
imp 4031 95
+ 2238 0
+ 2021 8
= 4033 4034
imp 4035 95
all 4036
imp 4037 95
imp 109 4038
imp 4032 4039
all 4040
+ 1911 237
+ 4042 128
+ 4043 0
= 4044 113
imp 4045 95
all 4046
imp 4047 95
+ 4043 20
+ 4049 0
= 4050 136
imp 4051 95
all 4052
imp 4053 95
imp 109 4054
imp 4048 4055
all 4056
all 4057
spec 145 2037 682
spec 4058 1982 4059
spec 4041 258 4060
spec 4027 0 4061
= 11 345
imp 4063 95
all 4064
imp 4065 95
+ 1985 0
= 4067 1972
imp 4068 95
all 4069
imp 4070 95
+ 2002 0
= 4072 1997
imp 4073 95
all 4074
imp 4075 95
+ 1997 8
= 4016 4077
imp 4078 95
all 4079
imp 4080 95
imp 109 4081
imp 4076 4082
+ 2235 0
= 4084 2020
imp 4085 95
all 4086
imp 4087 95
+ 2382 0
+ 2020 8
= 4089 4090
imp 4091 95
all 4092
imp 4093 95
imp 109 4094
imp 4088 4095
all 4096
+ 4042 0
= 4098 113
imp 4099 95
all 4100
imp 4101 95
+ 4042 20
+ 4103 0
= 4104 136
imp 4105 95
all 4106
imp 4107 95
imp 109 4108
imp 4102 4109
all 4110
all 4111
spec 145 2036 682
spec 4112 1981 4113
spec 4097 0 4114
spec 4083 21 4115
+ 736 0
= 4117 128
imp 4118 95
all 4119
imp 4120 95
+ 755 0
= 4122 237
imp 4123 95
all 4124
imp 4125 95
+ 237 8
= 4072 4127
imp 4128 95
all 4129
imp 4130 95
imp 122 4131
imp 4126 4132
+ 563 0
= 4134 362
imp 4135 95
all 4136
imp 4137 95
+ 2501 0
+ 362 8
= 4139 4140
imp 4141 95
all 4142
imp 4143 95
imp 109 4144
imp 4138 4145
all 4146
+ 1911 0
= 4148 113
imp 4149 95
all 4150
imp 4151 95
+ 1911 20
+ 4153 0
= 4154 136
imp 4155 95
all 4156
imp 4157 95
imp 109 4158
imp 4152 4159
all 4160
all 4161
spec 145 717 682
spec 4162 113 4163
spec 4147 8 4164
spec 4133 57 4165
= 4122 8
imp 4167 95
all 4168
imp 4169 95
imp 1436 4170
spec 111 717 682
spec 4171 113 4172
mp 1938 4173 682
mp 4121 4166 4174
imp 281 122
spec 111 8 682
spec 4176 57 4177
mp 1921 4178 682
mp 661 4175 4179
mp 4071 4116 4180
spec 111 0 682
spec 110 21 4182
mp 1931 4183 682
mp 4066 4181 4184
mp 4015 4062 4185
mp 1958 4186 682
mp 1992 4010 4187
mp 1980 1984 4188
intro 4189
mp 1959 1971 4190
mp 1952 1954 4191
imp 449 95
spec 342 113 715
+ 1986 128
s 4195
+ 4196 0
= 4197 4195
imp 4198 95
all 4199
imp 4200 95
+ 2037 113
spec 173 4202 682
+ 1973 9
+ 4204 0
= 4205 4195
imp 4206 95
all 4207
imp 4208 95
= 4197 4204
imp 4210 95
all 4211
imp 4212 95
+ 2003 237
s 4214
+ 4215 0
+ 1998 160
= 4216 4217
imp 4218 95
all 4219
imp 4220 95
+ 4217 0
= 4222 8
imp 4223 95
all 4224
imp 4225 95
= 4216 8
imp 4227 95
all 4228
imp 4229 95
imp 4226 4230
imp 4221 4231
+ 2236 362
s 4233
+ 4234 0
= 4235 20
imp 4236 95
all 4237
imp 4238 95
= 4235 8
imp 4240 95
all 4241
imp 4242 95
imp 109 4243
imp 4239 4244
all 4245
+ 1982 185
s 4202
spec 126 4248 682
spec 4246 4247 4249
spec 4232 4202 4250
+ 4248 1
= 4252 4247
spec 4211 1 682
+ 4196 1
= 4255 0
= 0 4204
= 4204 0
+ 61 2512
+ 3333 4259
+ 3205 2512
= 4261 2049
+ 3211 2521
= 4263 2068
+ 61 2521
+ 3339 4265
= 4266 2073
imp 4264 4267
imp 793 4268
+ 3220 2533
= 4270 8
+ 61 2533
+ 3346 4272
= 4273 816
imp 4271 4274
imp 793 4275
all 4276
+ 3230 2546
= 4278 8
+ 61 2546
+ 3354 4280
= 4281 372
imp 4279 4282
imp 821 4283
all 4284
all 4285
spec 3373 2512 3374
spec 4286 57 4287
spec 4277 2049 4288
spec 4269 0 4289
mp 793 4290 876
+ 3204 2511
= 4292 2048
+ 3210 2520
= 4294 2067
+ 3257 2581
= 4296 2135
imp 4295 4297
imp 881 4298
+ 3219 2532
= 4300 8
+ 3264 2589
= 4302 816
imp 4301 4303
imp 881 4304
all 4305
+ 3229 2545
= 4307 8
+ 3272 2598
= 4309 372
imp 4308 4310
imp 894 4311
all 4312
all 4313
spec 3412 2511 3413
spec 4314 57 4315
spec 4306 2048 4316
spec 4299 8 4317
mp 881 4318 935
= 811 1285
= 826 1294
+ 3292 1007
= 4322 2177
imp 4321 4323
imp 881 4324
+ 837 1016
= 4326 8
+ 3297 1019
= 4328 816
imp 4327 4329
imp 881 4330
all 4331
+ 2095 2091
= 4333 8
+ 3303 2630
= 4335 372
imp 4334 4336
imp 894 4337
all 4338
all 4339
spec 3451 810 3452
spec 4340 57 4341
spec 4332 1285 4342
spec 4325 20 4343
mp 881 4344 935
spec 888 113 933
mp 881 4346 935
mp 879 4347 945
mp 4320 4345 4348
mp 4293 4319 4349
mp 4262 4291 4350
= 185 4259
= 4204 3483
imp 952 4353
imp 3482 4354
= 4217 11
imp 958 4356
imp 3487 4357
all 4358
spec 3498 185 3499
spec 4359 3333 4360
spec 4355 4259 4361
mp 3480 4362 3979
+ 2513 2252
+ 2512 2251
= 4365 2512
+ 2521 2257
= 4367 2521
+ 2526 2261
= 4369 4265
imp 4368 4370
imp 793 4371
+ 2533 2267
= 4373 8
+ 2538 2271
= 4375 816
imp 4374 4376
imp 793 4377
all 4378
+ 2546 2279
= 4380 8
+ 2551 2283
= 4382 372
imp 4381 4383
imp 821 4384
all 4385
all 4386
spec 3246 2251 3247
spec 4387 57 4388
spec 4379 2512 4389
spec 4372 0 4390
mp 793 4391 876
+ 2511 2250
= 4393 2511
+ 2520 2256
= 4395 2520
+ 2581 2308
= 4397 2581
imp 4396 4398
imp 982 4399
+ 2532 2266
= 4401 8
+ 2589 2315
= 4403 998
imp 4402 4404
imp 982 4405
all 4406
+ 2545 2278
= 4408 8
+ 2598 2323
= 4410 372
imp 4409 4411
imp 1003 4412
all 4413
all 4414
spec 2615 2250 2616
spec 4415 1 4416
spec 4407 2511 4417
spec 4400 8 4418
mp 982 4419 1041
+ 1007 1762
= 4421 1007
imp 2336 4422
imp 982 4423
+ 1019 1769
= 4425 998
imp 2342 4426
imp 982 4427
all 4428
+ 2630 2350
= 4430 372
imp 2349 4431
imp 1003 4432
all 4433
all 4434
spec 2943 1167 2944
spec 4435 1 4436
spec 4429 810 4437
spec 4424 20 4438
mp 982 4439 1041
mp 2335 4440 2364
mp 4394 4420 4441
mp 4366 4392 4442
= 724 2659
imp 105 4444
imp 2658 4445
spec 1089 2513 1232
spec 4446 2252 4447
mp 2656 4448 2697
mp 2368 4449 2836
subst 1153 4364 4259 4443 4450
subst 952 221 4259 4451 1267
mp 4352 4363 4452
subst 4258 4260 2050 4351 4453
refl 4247
law 4455
subst 4257 4247 2050 4454 4456
= 4248 2050
= 4196 3177
= 4255 3179
imp 1830 4460
imp 4459 4461
= 4215 8
+ 4215 1
= 4464 11
imp 1830 4465
imp 4463 4466
all 4467
= 4234 8
+ 4234 20
= 4470 11
imp 281 4471
imp 4469 4472
all 4473
all 4474
spec 351 4248 682
spec 4475 1 4476
spec 4468 2050 4477
spec 4462 3034 4478
= 4196 0
+ 57 4202
+ 57 4195
= 4482 0
= 4202 3206
= 4195 0
= 4482 2659
imp 4485 4486
imp 2658 4487
= 4214 0
+ 57 4214
= 4490 11
imp 4489 4491
imp 1081 4492
all 4493
spec 1090 4202 1091
spec 4494 2513 4495
spec 4488 3206 4496
mp 2656 4497 2697
+ 2055 2843
+ 2054 2842
= 4500 3205
+ 2063 2848
= 4502 3211
+ 2070 2851
= 4504 3214
imp 4503 4505
imp 881 4506
+ 2078 2858
= 4508 8
+ 2083 2861
= 4510 816
imp 4509 4511
imp 881 4512
all 4513
+ 2093 2869
= 4515 8
+ 2100 2872
= 4517 372
imp 4516 4518
imp 894 4519
all 4520
all 4521
spec 2121 2842 2122
spec 4522 57 4523
spec 4514 3205 4524
spec 4507 0 4525
mp 881 4526 935
+ 2053 2841
= 4528 3204
+ 2062 2847
= 4530 3210
+ 2132 2888
= 4532 3257
imp 4531 4533
imp 881 4534
+ 2077 2857
= 4536 8
+ 2141 2895
= 4538 816
imp 4537 4539
imp 881 4540
all 4541
+ 2092 2868
= 4543 8
+ 2150 2903
= 4545 372
imp 4544 4546
imp 894 4547
all 4548
all 4549
spec 2167 2841 2168
spec 4550 57 4551
spec 4542 3204 4552
spec 4535 8 4553
mp 881 4554 935
= 1677 3292
imp 2916 4556
imp 881 4557
+ 1683 2922
= 4559 816
imp 2921 4560
imp 881 4561
all 4562
+ 2190 2930
= 4564 372
imp 2929 4565
imp 894 4566
all 4567
all 4568
spec 2207 992 2208
spec 4569 57 4570
spec 4563 808 4571
spec 4558 20 4572
mp 881 4573 935
mp 2915 4574 2952
mp 4529 4555 4575
mp 4501 4527 4576
= 4195 2225
imp 2663 4578
imp 2223 4579
= 4214 11
imp 2960 4581
imp 2229 4582
all 4583
spec 2243 113 2244
spec 4584 2055 4585
spec 4580 2843 4586
mp 2221 4587 2838
mp 2956 4588 3024
subst 4485 4499 3206 4577 4589
mp 4484 4498 4590
subst 4483 3207 2050 3317 4591
spec 353 4202 682
subst 4480 4481 2050 4592 4593
mp 4458 4479 4594
mp 3175 4595 4004
subst 4256 3035 2050 3174 4596
subst 4256 2050 4247 4457 4597
mp 4253 4254 4598
intro 4599
mp 4213 4251 4600
+ 1973 0
= 4602 1986
imp 4603 95
all 4604
imp 4605 95
+ 1998 0
= 4607 2003
imp 4608 95
all 4609
imp 4610 95
+ 2003 8
= 4222 4612
imp 4613 95
all 4614
imp 4615 95
imp 178 4616
imp 4611 4617
+ 2021 0
= 4619 2236
imp 4620 95
all 4621
imp 4622 95
+ 3493 0
+ 2236 8
= 4624 4625
imp 4626 95
all 4627
imp 4628 95
imp 109 4629
imp 4623 4630
all 4631
+ 539 57
+ 4633 363
+ 4634 0
= 4635 113
imp 4636 95
all 4637
imp 4638 95
+ 4634 20
+ 4640 0
= 4641 136
imp 4642 95
all 4643
imp 4644 95
imp 109 4645
imp 4639 4646
all 4647
all 4648
spec 145 1982 682
spec 4649 2037 4650
spec 4632 185 4651
spec 4618 113 4652
= 1868 8
imp 4654 95
all 4655
imp 4656 95
+ 1972 0
= 4658 1985
imp 4659 95
all 4660
imp 4661 95
+ 1997 0
= 4663 2002
imp 4664 95
all 4665
imp 4666 95
+ 365 0
= 4668 8
imp 4669 95
all 4670
imp 4671 95
+ 2002 8
= 4607 4673
imp 4674 95
all 4675
imp 4676 95
imp 4672 4677
imp 4667 4678
+ 2020 0
= 4680 2235
imp 4681 95
all 4682
imp 4683 95
+ 3644 0
+ 2235 8
= 4685 4686
imp 4687 95
all 4688
imp 4689 95
imp 109 4690
imp 4684 4691
all 4692
+ 4633 0
= 4694 113
imp 4695 95
all 4696
imp 4697 95
+ 4633 20
+ 4699 0
= 4700 136
imp 4701 95
all 4702
imp 4703 95
imp 109 4704
imp 4698 4705
all 4706
all 4707
spec 145 1981 682
spec 4708 2036 4709
spec 4693 21 4710
spec 4679 0 4711
= 129 736
imp 4713 95
all 4714
imp 4715 95
= 645 755
imp 4717 95
all 4718
imp 4719 95
+ 755 8
= 4663 4721
imp 4722 95
all 4723
imp 4724 95
imp 225 4725
imp 4720 4726
= 640 563
imp 4728 95
all 4729
imp 4730 95
+ 3817 0
+ 563 8
= 4732 4733
imp 4734 95
all 4735
imp 4736 95
imp 109 4737
imp 4731 4738
all 4739
= 635 113
imp 4741 95
all 4742
imp 4743 95
+ 539 20
+ 4745 0
= 4746 136
imp 4747 95
all 4748
imp 4749 95
imp 109 4750
imp 4744 4751
all 4752
all 4753
spec 145 113 682
spec 4754 717 4755
spec 4740 57 4756
spec 4727 8 4757
= 113 717
= 645 8
imp 4760 95
all 4761
imp 4762 95
imp 2663 4763
spec 111 113 682
spec 4764 717 4765
= 0 736
refl 717
law 4768
subst 4767 717 113 682 4769
mp 4759 4766 4770
mp 4716 4758 4771
imp 1096 225
spec 111 57 682
spec 4773 8 4774
refl 8
law 4776
subst 494 8 57 682 4777
mp 1081 4775 4778
mp 471 4772 4779
mp 4662 4712 4780
= 21 0
imp 3632 4672
spec 111 21 682
spec 4783 0 4784
= 0 8
refl 0
law 4787
subst 4786 0 21 682 4788
mp 4782 4785 4789
mp 4657 4781 4790
mp 4606 4653 4791
mp 449 4792 682
mp 4209 4601 4793
mp 4201 4203 4794
intro 4795
mp 4193 4194 4796
mp 1948 4192 4797
intro 4798
intro 4799
intro 4800
gen 4801
gen 4802
gen 4803
gen 4804
spec 1944 539 4805
spec 1937 237 4806
spec 1928 128 4807
spec 1918 113 4808
mp 564 4809 682
mp 672 4810 682
mp 678 4811 682
intro 4812
= 684 534
imp 4814 95
all 4815
imp 4816 95
+ 1929 57
= 695 4818
imp 4819 95
all 4820
imp 4821 95
= 11 57
imp 4823 95
all 4824
imp 4825 95
s 1922
+ 4827 0
= 4828 4818
imp 4829 95
all 4830
imp 4831 95
imp 1912 4832
imp 4826 4833
imp 4822 4834
s 1929
+ 4836 0
v n11
+ 4838 57
= 4837 4839
imp 4840 95
all 4841
imp 4842 95
= 724 533
s 21
+ 4845 0
= 4846 4839
imp 4847 95
all 4848
imp 4849 95
imp 4844 4850
imp 4826 4851
imp 4843 4852
all 4853
v n12
+ 4855 57
= 259 4856
imp 4857 95
all 4858
imp 4859 95
= 724 20
= 4846 4856
imp 4862 95
all 4863
imp 4864 95
imp 4861 4865
imp 4826 4866
imp 4860 4867
all 4868
all 4869
= 259 1972
imp 4871 95
all 4872
imp 4873 95
= 4846 1972
imp 4875 95
all 4876
imp 4877 95
imp 4861 4878
imp 4826 4879
imp 4874 4880
all 4881
all 4882
all 4883
= 4658 21
imp 4885 95
all 4886
imp 4887 95
imp 4888 95
= 4663 8
imp 4890 95
all 4891
imp 4892 95
imp 4893 95
= 10 1997
imp 4895 95
all 4896
imp 4897 95
imp 4894 4898
spec 233 1981 682
spec 4899 11 4900
+ 1972 57
+ 4902 113
+ 4903 21
s 4904
+ 4905 0
= 4906 4904
imp 4907 95
all 4908
imp 4909 95
+ 1981 57
+ 4911 20
+ 4912 11
spec 173 4913 682
+ 258 8
+ 4915 717
+ 4916 1972
+ 4917 0
= 4918 4904
imp 4919 95
all 4920
imp 4921 95
= 4906 4917
imp 4923 95
all 4924
imp 4925 95
+ 1997 57
+ 4927 128
+ 4928 345
s 4929
+ 4930 0
+ 964 736
+ 4932 1997
= 4931 4933
imp 4934 95
all 4935
imp 4936 95
+ 4933 0
= 4938 8
imp 4939 95
all 4940
imp 4941 95
= 4931 8
imp 4943 95
all 4944
imp 4945 95
imp 4942 4946
imp 4937 4947
+ 2020 57
+ 4949 237
+ 4950 365
s 4951
+ 4952 0
= 4953 20
imp 4954 95
all 4955
imp 4956 95
= 4953 8
imp 4958 95
all 4959
imp 4960 95
imp 109 4961
imp 4957 4962
all 4963
+ 161 724
+ 4965 1981
s 4913
spec 126 4967 682
spec 4964 4966 4968
spec 4948 4913 4969
+ 4967 1
= 4971 4966
spec 4924 1 682
+ 4905 1
= 4974 0
s 617
+ 807 4976
+ 794 4977
+ 779 4978
+ 61 4979
= 0 4917
= 4917 0
+ 809 617
+ 794 4983
+ 779 4984
+ 61 4985
+ 4986 2058
+ 4985 2057
= 4988 4979
+ 824 617
+ 807 4990
+ 794 4991
+ 4992 2065
+ 822 4976
+ 807 4994
+ 794 4995
= 4993 4996
+ 61 4992
+ 4998 2071
+ 61 4996
= 4999 5000
imp 4997 5001
imp 881 5002
+ 1015 617
+ 822 5004
+ 807 5005
+ 5006 2080
= 5007 8
+ 61 5006
+ 5009 2084
= 5010 816
imp 5008 5011
imp 881 5012
all 5013
+ 2090 617
+ 836 5015
+ 822 5016
+ 5017 2097
= 5018 8
+ 61 5017
+ 5020 2101
= 5021 372
imp 5019 5022
imp 894 5023
all 5024
all 5025
+ 2108 617
+ 2094 5027
+ 836 5028
+ 5029 113
= 5030 8
+ 61 5029
+ 5032 901
= 5033 372
imp 5031 5034
imp 894 5035
all 5036
all 5037
all 5038
spec 917 4985 929
spec 5039 2057 5040
spec 5026 57 5041
spec 5014 4979 5042
spec 5003 0 5043
mp 881 5044 935
+ 4984 2056
= 5046 4978
+ 4991 2064
= 5048 4995
+ 61 4991
+ 5050 2133
+ 61 4995
= 5051 5052
imp 5049 5053
imp 881 5054
+ 5005 2079
= 5056 8
+ 61 5005
+ 5058 2142
= 5059 816
imp 5057 5060
imp 881 5061
all 5062
+ 5016 2096
= 5064 8
+ 61 5016
+ 5066 2151
= 5067 372
imp 5065 5068
imp 894 5069
all 5070
all 5071
+ 5028 113
= 5073 8
+ 61 5028
+ 5075 901
= 5076 372
imp 5074 5077
imp 894 5078
all 5079
all 5080
all 5081
spec 917 4984 929
spec 5082 2056 5083
spec 5072 57 5084
spec 5063 4978 5085
spec 5055 8 5086
mp 881 5087 935
+ 4983 808
= 5089 4977
+ 4990 823
= 5091 4994
+ 61 4990
+ 5093 828
+ 61 4994
= 5094 5095
imp 5092 5096
imp 881 5097
+ 5004 837
= 5099 8
+ 61 5004
+ 5101 840
= 5102 816
imp 5100 5103
imp 881 5104
all 5105
+ 5015 2095
= 5107 8
+ 61 5015
+ 5109 2191
= 5110 372
imp 5108 5111
imp 894 5112
all 5113
all 5114
+ 5027 113
= 5116 8
+ 61 5027
+ 5118 901
= 5119 372
imp 5117 5120
imp 894 5121
all 5122
all 5123
all 5124
spec 917 4983 929
spec 5125 808 5126
spec 5115 57 5127
spec 5106 4977 5128
spec 5098 20 5129
mp 881 5130 935
+ 617 57
= 5132 4976
+ 54 617
+ 5134 882
+ 61 4976
= 5135 5136
imp 5133 5137
imp 793 5138
= 5132 8
= 5135 816
imp 5140 5141
imp 793 5142
all 5143
= 5135 372
imp 5140 5145
imp 821 5146
all 5147
all 5148
+ 5134 841
= 5150 372
imp 1338 5151
imp 821 5152
all 5153
all 5154
all 5155
spec 857 617 870
spec 5156 57 5157
spec 5149 57 5158
spec 5144 4976 5159
spec 5139 113 5160
mp 793 5161 876
= 5132 0
s 1321
= 5164 185
refl 5164
law 5166
subst 5165 1321 617 1352 5167
addS 617 1
law 5169
subst 5163 5164 4976 5168 5170
mp 5133 5162 5171
mp 5090 5131 5172
mp 5047 5088 5173
mp 4989 5045 5174
= 4965 4986
+ 779 4992
= 4916 5177
+ 5177 0
= 4917 5179
imp 3654 5180
imp 5178 5181
= 4932 8
= 1997 0
= 4933 11
imp 5184 5185
imp 5183 5186
all 5187
+ 238 113
+ 5189 755
= 5190 8
+ 5190 20
= 5192 11
imp 281 5193
imp 5191 5194
all 5195
all 5196
spec 351 4965 682
spec 5197 1981 5198
spec 5188 4986 5199
spec 5182 2058 5200
= 4916 0
+ 61 2393
+ 779 2511
+ 54 5204
+ 5203 5205
+ 2393 5204
= 5207 4985
+ 794 2520
+ 2400 5209
= 5210 4992
+ 61 2400
+ 54 5209
+ 5212 5213
= 5214 4998
imp 5211 5215
imp 881 5216
+ 807 2532
+ 2410 5218
= 5219 8
+ 61 2410
+ 54 5218
+ 5221 5222
= 5223 816
imp 5220 5224
imp 881 5225
all 5226
+ 822 2545
+ 2421 5228
= 5229 8
+ 61 2421
+ 54 5228
+ 5231 5232
= 5233 372
imp 5230 5234
imp 894 5235
all 5236
all 5237
+ 61 2433
+ 5239 901
= 5240 372
imp 2435 5241
imp 894 5242
all 5243
all 5244
all 5245
spec 917 2393 929
spec 5246 5204 5247
spec 5238 57 5248
spec 5227 4985 5249
spec 5217 0 5250
mp 881 5251 935
+ 2053 2511
= 5253 4984
+ 2062 2520
= 5255 4991
+ 61 2520
+ 2450 5257
= 5258 5050
imp 5256 5259
imp 793 5260
+ 2077 2532
= 5262 8
+ 61 2532
+ 2456 5264
= 5265 816
imp 5263 5266
imp 793 5267
all 5268
+ 2092 2545
= 5270 8
+ 61 2545
+ 2463 5272
= 5273 372
imp 5271 5274
imp 821 5275
all 5276
all 5277
spec 2478 2511 2479
spec 5278 57 5279
spec 5269 4984 5280
spec 5261 8 5281
mp 793 5282 876
+ 810 810
= 5284 4983
+ 825 825
= 5286 4990
+ 829 1007
= 5288 5093
imp 5287 5289
imp 881 5290
+ 1016 1016
= 5292 8
+ 1683 1019
= 5294 816
imp 5293 5295
imp 881 5296
all 5297
+ 2091 2091
= 5299 8
+ 2190 2630
= 5301 372
imp 5300 5302
imp 894 5303
all 5304
all 5305
spec 2207 810 2208
spec 5306 57 5307
spec 5298 4983 5308
spec 5291 20 5309
mp 881 5310 935
+ 883 883
= 5312 5134
imp 879 5313
imp 982 5314
= 5312 998
imp 889 5316
imp 982 5317
all 5318
= 5312 372
imp 889 5320
imp 1003 5321
all 5322
all 5323
spec 1219 57 1220
spec 5324 1 5325
spec 5319 617 5326
spec 5315 113 5327
mp 982 5328 1041
mp 879 5329 945
mp 5285 5311 5330
mp 5254 5283 5331
mp 5208 5252 5332
= 724 5205
= 161 5203
+ 779 2400
= 4915 5336
+ 5336 0
= 4916 5338
imp 974 5339
imp 5337 5340
= 964 8
= 4932 11
imp 1436 5343
imp 5342 5344
all 5345
= 5189 8
+ 5189 20
= 5348 11
imp 281 5349
imp 5347 5350
all 5351
all 5352
spec 351 161 682
spec 5353 724 5354
spec 5346 5203 5355
spec 5341 5205 5356
= 4915 0
+ 2394 2252
+ 2393 2251
= 5360 2393
+ 2400 2257
= 5362 2400
+ 2404 2261
= 5364 5212
imp 5363 5365
imp 793 5366
+ 2410 2267
= 5368 8
+ 2414 2271
= 5370 816
imp 5369 5371
imp 793 5372
all 5373
+ 2421 2279
= 5375 8
+ 2425 2283
= 5377 372
imp 5376 5378
imp 821 5379
all 5380
all 5381
+ 2436 841
= 5383 372
imp 2435 5384
imp 821 5385
all 5386
all 5387
all 5388
spec 857 2393 870
spec 5389 2251 5390
spec 5382 57 5391
spec 5374 2393 5392
spec 5367 0 5393
mp 793 5394 876
+ 2450 2308
= 5396 2450
imp 2307 5397
imp 982 5398
+ 2456 2315
= 5400 998
imp 2314 5401
imp 982 5402
all 5403
+ 2463 2323
= 5405 372
imp 2322 5406
imp 1003 5407
all 5408
all 5409
+ 2471 901
= 5411 372
imp 2159 5412
imp 1003 5413
all 5414
all 5415
all 5416
spec 1034 2053 1035
spec 5417 2250 5418
spec 5410 1 5419
spec 5404 2053 5420
spec 5399 8 5421
mp 982 5422 1041
mp 2305 5423 2365
mp 5361 5395 5424
= 160 2394
= 258 2489
= 4915 2491
imp 105 5428
imp 5427 5429
= 238 8
= 1483 11
imp 281 5432
imp 5431 5433
all 5434
all 5435
spec 351 160 682
spec 5436 0 5437
spec 968 2394 5438
spec 5430 2252 5439
spec 353 20 682
subst 1652 717 2394 2757 5441
mp 5426 5440 5442
mp 2368 5443 2836
subst 5358 5359 5203 5425 5444
mp 5335 5357 5445
+ 2513 2396
+ 2512 2395
= 5448 5204
+ 2521 2401
= 5450 5209
+ 2526 2405
= 5452 5213
imp 5451 5453
imp 982 5454
+ 2533 2411
= 5456 8
+ 2538 2415
= 5458 998
imp 5457 5459
imp 982 5460
all 5461
+ 2546 2422
= 5463 8
+ 2551 2426
= 5465 372
imp 5464 5466
imp 1003 5467
all 5468
all 5469
spec 2570 2395 2571
spec 5470 1 5471
spec 5462 5204 5472
spec 5455 0 5473
mp 982 5474 1041
+ 2581 2451
= 5476 5257
imp 4396 5477
imp 793 5478
+ 2589 2457
= 5480 816
imp 4402 5481
imp 793 5482
all 5483
+ 2598 2464
= 5485 372
imp 4409 5486
imp 821 5487
all 5488
all 5489
spec 3285 2250 3286
spec 5490 57 5491
spec 5484 2511 5492
spec 5479 8 5493
mp 793 5494 876
mp 4394 5495 4441
mp 5449 5475 5496
= 717 2659
imp 281 5498
imp 2658 5499
spec 1085 2513 1092
spec 5500 2396 5501
mp 2656 5502 2697
mp 2487 5503 2803
subst 974 5447 5205 5497 5504
mp 5334 5446 5505
subst 5202 5206 4986 5333 5506
mp 5176 5201 5507
mp 3629 5508 3829
subst 4982 4987 4980 5175 5509
refl 4966
law 5511
subst 4981 4966 4980 5510 5512
+ 4980 3034
+ 4979 2251
= 5515 4979
+ 4996 2257
= 5517 4996
+ 5000 3040
= 5519 5000
imp 5518 5520
imp 881 5521
+ 836 4976
+ 822 5523
+ 807 5524
+ 5525 2267
= 5526 8
+ 61 5525
+ 5528 3050
= 5529 816
imp 5527 5530
imp 881 5531
all 5532
+ 2094 4976
+ 836 5534
+ 822 5535
+ 5536 2279
= 5537 8
+ 61 5536
+ 5539 3062
= 5540 372
imp 5538 5541
imp 894 5542
all 5543
all 5544
+ 3069 4976
+ 2094 5546
+ 836 5547
+ 5548 113
= 5549 8
+ 61 5548
+ 5551 901
= 5552 372
imp 5550 5553
imp 894 5554
all 5555
all 5556
all 5557
spec 917 4979 929
spec 5558 2251 5559
spec 5545 57 5560
spec 5533 4979 5561
spec 5522 0 5562
mp 881 5563 935
+ 4978 2250
= 5565 4978
+ 4995 2256
= 5567 4995
+ 5052 2308
= 5569 5052
imp 5568 5570
imp 881 5571
+ 5524 2266
= 5573 8
+ 61 5524
+ 5575 2315
= 5576 816
imp 5574 5577
imp 881 5578
all 5579
+ 5535 2278
= 5581 8
+ 61 5535
+ 5583 2323
= 5584 372
imp 5582 5585
imp 894 5586
all 5587
all 5588
+ 5547 113
= 5590 8
+ 61 5547
+ 5592 901
= 5593 372
imp 5591 5594
imp 894 5595
all 5596
all 5597
all 5598
spec 917 4978 929
spec 5599 2250 5600
spec 5589 57 5601
spec 5580 4978 5602
spec 5572 8 5603
mp 881 5604 935
+ 4977 1167
= 5606 4977
+ 4994 1176
= 5608 4994
+ 5095 1762
= 5610 5095
imp 5609 5611
imp 881 5612
+ 5523 1600
= 5614 8
+ 61 5523
+ 5616 1769
= 5617 816
imp 5615 5618
imp 881 5619
all 5620
+ 5534 2277
= 5622 8
+ 61 5534
+ 5624 2350
= 5625 372
imp 5623 5626
imp 894 5627
all 5628
all 5629
+ 5546 113
= 5631 8
+ 61 5546
+ 5633 901
= 5634 372
imp 5632 5635
imp 894 5636
all 5637
all 5638
all 5639
spec 917 4977 929
spec 5640 1167 5641
spec 5630 57 5642
spec 5621 4977 5643
spec 5613 20 5644
mp 881 5645 935
+ 4976 1
= 5647 4976
+ 5136 1199
= 5649 5136
imp 5648 5650
imp 881 5651
= 5647 8
= 5649 816
imp 5653 5654
imp 881 5655
all 5656
= 5649 372
imp 5653 5658
imp 894 5659
all 5660
all 5661
+ 4976 113
= 5663 8
+ 5136 901
= 5665 372
imp 5664 5666
imp 894 5667
all 5668
all 5669
all 5670
spec 917 4976 929
spec 5671 1 5672
spec 5662 57 5673
spec 5657 4976 5674
spec 5652 113 5675
mp 881 5676 935
spec 3 4976 682
mp 5648 5677 5678
mp 5607 5646 5679
mp 5566 5605 5680
mp 5516 5564 5681
= 4967 4980
+ 779 4996
= 4905 5684
+ 5684 0
= 4974 5686
imp 1830 5687
imp 5685 5688
= 4930 8
+ 4930 1
= 5691 11
imp 1830 5692
imp 5690 5693
all 5694
= 4952 8
+ 4952 20
= 5697 11
imp 281 5698
imp 5696 5699
all 5700
all 5701
spec 351 4967 682
spec 5702 1 5703
spec 5695 4980 5704
spec 5689 3034 5705
= 4905 0
+ 57 4913
+ 57 4904
= 5709 0
+ 2513 2050
+ 2512 2049
= 5712 4979
+ 2521 2068
= 5714 4996
+ 2526 2073
= 5716 5000
imp 5715 5717
imp 793 5718
+ 2533 3046
= 5720 8
+ 2538 3049
= 5722 816
imp 5721 5723
imp 793 5724
all 5725
+ 2546 3058
= 5727 8
+ 2551 3061
= 5729 372
imp 5728 5730
imp 821 5731
all 5732
all 5733
spec 3246 2049 3247
spec 5734 57 5735
spec 5726 4979 5736
spec 5719 0 5737
mp 793 5738 876
+ 2511 2048
= 5740 4978
+ 2520 2067
= 5742 4995
+ 2581 2135
= 5744 5052
imp 5743 5745
imp 793 5746
+ 2532 3045
= 5748 8
+ 2589 3099
= 5750 816
imp 5749 5751
imp 793 5752
all 5753
+ 2545 3057
= 5755 8
+ 2598 3107
= 5757 372
imp 5756 5758
imp 821 5759
all 5760
all 5761
spec 3285 2048 3286
spec 5762 57 5763
spec 5754 4978 5764
spec 5747 8 5765
mp 793 5766 876
+ 810 1285
= 5768 4977
+ 825 1294
= 5770 4994
+ 1007 2177
= 5772 5095
imp 5771 5773
imp 793 5774
+ 1016 1304
= 5776 8
+ 1019 3138
= 5778 816
imp 5777 5779
imp 793 5780
all 5781
+ 2091 3056
= 5783 8
+ 2630 3146
= 5785 372
imp 5784 5786
imp 821 5787
all 5788
all 5789
spec 2645 1285 2646
spec 5790 57 5791
spec 5782 4977 5792
spec 5775 20 5793
mp 793 5794 876
+ 57 617
= 5796 4976
+ 883 885
= 5798 5136
imp 5797 5799
imp 793 5800
= 5796 8
= 5798 816
imp 5802 5803
imp 793 5804
all 5805
= 5798 372
imp 5802 5807
imp 821 5808
all 5809
all 5810
spec 1064 617 1065
spec 5811 57 5812
spec 5806 4976 5813
spec 5801 113 5814
mp 793 5815 876
= 5796 0
+ 0 57
= 221 5818
spec 18 57 682
spec 5819 617 5820
subst 5817 5132 4976 5171 5821
mp 5797 5816 5822
mp 5769 5795 5823
mp 5741 5767 5824
mp 5713 5739 5825
= 4913 2050
= 4904 0
= 5709 2659
imp 5828 5829
imp 2658 5830
= 4929 0
+ 57 4929
= 5833 11
imp 5832 5834
imp 1081 5835
all 5836
spec 1090 4913 1091
spec 5837 2513 5838
spec 5831 2050 5839
mp 2656 5840 2697
+ 786 2048
+ 54 5842
+ 61 2395
+ 5843 5844
+ 5842 2395
= 5846 2049
+ 355 2067
+ 5848 2401
= 5849 2068
+ 54 5848
+ 61 2401
+ 5851 5852
= 5853 2073
imp 5850 5854
imp 793 5855
+ 809 3045
+ 5857 2411
= 5858 8
+ 54 5857
+ 61 2411
+ 5860 5861
= 5862 816
imp 5859 5863
imp 793 5864
all 5865
+ 824 3057
+ 5867 2422
= 5868 8
+ 54 5867
+ 61 2422
+ 5870 5871
= 5872 372
imp 5869 5873
imp 821 5874
all 5875
all 5876
+ 1015 3071
+ 5878 113
= 5879 8
+ 54 5878
+ 5881 841
= 5882 372
imp 5880 5883
imp 821 5884
all 5885
all 5886
all 5887
spec 857 5842 870
spec 5888 2395 5889
spec 5877 57 5890
spec 5866 2049 5891
spec 5856 0 5892
mp 793 5893 876
+ 54 2067
+ 5895 2451
= 5896 2135
imp 3092 5897
imp 793 5898
+ 54 3045
+ 5900 2457
= 5901 816
imp 3098 5902
imp 793 5903
all 5904
+ 54 3057
+ 5906 2464
= 5907 372
imp 3106 5908
imp 821 5909
all 5910
all 5911
+ 54 3071
+ 5913 841
= 5914 372
imp 3115 5915
imp 821 5916
all 5917
all 5918
all 5919
spec 857 2048 870
spec 5920 2250 5921
spec 5912 57 5922
spec 5905 2048 5923
spec 5899 8 5924
mp 793 5925 876
mp 3090 5926 3172
mp 5847 5894 5927
= 11 5844
= 4912 5843
+ 786 5848
= 4903 5931
+ 5931 0
= 4904 5933
imp 4782 5934
imp 5932 5935
= 4928 8
= 4929 11
imp 3632 5938
imp 5937 5939
all 5940
= 4950 8
+ 4950 20
= 5943 11
imp 281 5944
imp 5942 5945
all 5946
all 5947
spec 351 4912 682
spec 5948 11 5949
spec 5941 5843 5950
spec 5936 5844 5951
= 4903 0
+ 355 1285
+ 786 5954
+ 54 5955
+ 5956 2516
+ 5955 2515
= 5958 5842
+ 809 1294
+ 355 5960
+ 5961 2523
= 5962 5848
+ 54 5961
+ 5964 2527
= 5965 5851
imp 5963 5966
imp 982 5967
+ 824 1304
+ 809 5969
+ 5970 2535
= 5971 8
+ 54 5970
+ 5973 2539
= 5974 998
imp 5972 5975
imp 982 5976
all 5977
+ 1015 3056
+ 824 5979
+ 5980 2548
= 5981 8
+ 54 5980
+ 5983 2552
= 5984 372
imp 5982 5985
imp 1003 5986
all 5987
all 5988
+ 2090 3070
+ 1015 5990
+ 5991 113
= 5992 8
+ 54 5991
+ 5994 901
= 5995 372
imp 5993 5996
imp 1003 5997
all 5998
all 5999
all 6000
spec 1034 5955 1035
spec 6001 2515 6002
spec 5989 1 6003
spec 5978 5842 6004
spec 5968 0 6005
mp 982 6006 1041
+ 5954 2514
= 6008 2048
+ 5960 2522
= 6010 2067
+ 54 5960
+ 6012 2582
= 6013 5895
imp 6011 6014
imp 982 6015
+ 5969 2534
= 6017 8
+ 54 5969
+ 6019 2590
= 6020 998
imp 6018 6021
imp 982 6022
all 6023
+ 5979 2547
= 6025 8
+ 54 5979
+ 6027 2599
= 6028 372
imp 6026 6029
imp 1003 6030
all 6031
all 6032
+ 5990 113
= 6034 8
+ 54 5990
+ 6036 901
= 6037 372
imp 6035 6038
imp 1003 6039
all 6040
all 6041
all 6042
spec 1034 5954 1035
spec 6043 2514 6044
spec 6033 1 6045
spec 6024 2048 6046
spec 6016 8 6047
mp 982 6048 1041
= 1298 2177
imp 3131 6050
imp 793 6051
+ 1307 1603
= 6053 816
imp 3137 6054
imp 793 6055
all 6056
+ 54 3056
+ 6058 2631
= 6059 372
imp 3145 6060
imp 821 6061
all 6062
all 6063
+ 54 3070
+ 6065 841
= 6066 372
imp 3154 6067
imp 821 6068
all 6069
all 6070
all 6071
spec 857 1285 870
spec 6072 1167 6073
spec 6064 57 6074
spec 6057 1285 6075
spec 6052 20 6076
mp 793 6077 876
mp 3130 6078 3171
mp 6009 6049 6079
mp 5959 6007 6080
= 4911 5956
+ 786 5961
= 4902 6083
+ 6083 0
= 4903 6085
imp 632 6086
imp 6084 6087
= 4927 8
= 4928 11
imp 2663 6090
imp 6089 6091
all 6092
= 4949 8
+ 4949 20
= 6095 11
imp 281 6096
imp 6094 6097
all 6098
all 6099
spec 351 4911 682
spec 6100 20 6101
spec 6093 5956 6102
spec 6088 2516 6103
= 4902 0
+ 2058 2513
+ 2057 2512
= 6107 5955
+ 2065 2521
= 6109 5961
+ 2071 2526
= 6111 5964
imp 6110 6112
imp 982 6113
+ 2080 2533
= 6115 8
+ 2084 2538
= 6117 998
imp 6116 6118
imp 982 6119
all 6120
+ 2097 2546
= 6122 8
+ 2101 2551
= 6124 372
imp 6123 6125
imp 1003 6126
all 6127
all 6128
spec 3547 2512 3548
spec 6129 1 6130
spec 6121 5955 6131
spec 6114 0 6132
mp 982 6133 1041
+ 2056 2511
= 6135 5954
+ 2064 2520
= 6137 5960
+ 2133 2581
= 6139 6012
imp 6138 6140
imp 982 6141
+ 2079 2532
= 6143 8
+ 2142 2589
= 6145 998
imp 6144 6146
imp 982 6147
all 6148
+ 2096 2545
= 6150 8
+ 2151 2598
= 6152 372
imp 6151 6153
imp 1003 6154
all 6155
all 6156
+ 3582 901
= 6158 372
imp 3581 6159
imp 1003 6160
all 6161
all 6162
all 6163
spec 1034 2056 1035
spec 6164 2511 6165
spec 6157 1 6166
spec 6149 5954 6167
spec 6142 8 6168
mp 982 6169 1041
+ 828 1007
= 6171 1297
imp 4321 6172
imp 982 6173
+ 840 1019
= 6175 998
imp 4327 6176
imp 982 6177
all 6178
+ 2191 2630
= 6180 372
imp 4334 6181
imp 1003 6182
all 6183
all 6184
+ 3611 901
= 6186 372
imp 3443 6187
imp 1003 6188
all 6189
all 6190
all 6191
spec 1034 808 1035
spec 6192 810 6193
spec 6185 1 6194
spec 6179 1285 6195
spec 6174 20 6196
mp 982 6197 1041
mp 4320 6198 4348
mp 6136 6170 6199
mp 6108 6134 6200
= 4902 3633
imp 1096 6202
imp 3631 6203
= 4927 11
imp 1096 6205
imp 3637 6206
all 6207
spec 3649 57 3650
spec 6208 2058 6209
spec 6204 2513 6210
mp 3629 6211 3829
mp 2656 6212 2697
subst 6105 6106 5956 6201 6213
mp 6082 6104 6214
mp 2655 6215 2755
subst 5953 5957 5843 6081 6216
mp 5930 5952 6217
+ 2396 2252
+ 2395 2251
= 6220 2395
+ 2401 2257
= 6222 2401
+ 2405 2261
= 6224 5852
imp 6223 6225
imp 793 6226
+ 2411 2267
= 6228 8
+ 2415 2271
= 6230 816
imp 6229 6231
imp 793 6232
all 6233
+ 2422 2279
= 6235 8
+ 2426 2283
= 6237 372
imp 6236 6238
imp 821 6239
all 6240
all 6241
+ 2090 3855
+ 836 6243
+ 6244 113
= 6245 8
+ 54 6244
+ 6247 841
= 6248 372
imp 6246 6249
imp 821 6250
all 6251
all 6252
all 6253
spec 857 2395 870
spec 6254 2251 6255
spec 6242 57 6256
spec 6234 2395 6257
spec 6227 0 6258
mp 793 6259 876
+ 2250 2250
= 6261 2250
+ 2256 2256
= 6263 2256
+ 2451 2308
= 6265 2451
imp 6264 6266
imp 881 6267
+ 2266 2266
= 6269 8
+ 2457 2315
= 6271 816
imp 6270 6272
imp 881 6273
all 6274
+ 2278 2278
= 6276 8
+ 2464 2323
= 6278 372
imp 6277 6279
imp 894 6280
all 6281
all 6282
+ 6243 113
= 6284 8
+ 61 6243
+ 6286 901
= 6287 372
imp 6285 6288
imp 894 6289
all 6290
all 6291
all 6292
spec 917 2250 929
spec 6293 2250 6294
spec 6283 57 6295
spec 6275 2250 6296
spec 6268 8 6297
mp 881 6298 935
+ 1762 1762
= 6300 1762
imp 3914 6301
imp 982 6302
+ 1769 1769
= 6304 998
imp 3920 6305
imp 982 6306
all 6307
+ 2350 2350
= 6309 372
imp 3927 6310
imp 1003 6311
all 6312
all 6313
+ 54 3855
+ 6315 901
= 6316 372
imp 3935 6317
imp 1003 6318
all 6319
all 6320
all 6321
spec 1034 1167 1035
spec 6322 1167 6323
spec 6314 1 6324
spec 6308 1167 6325
spec 6303 20 6326
mp 982 6327 1041
mp 3913 6328 3952
mp 6262 6299 6329
mp 6221 6260 6330
= 20 2759
+ 2759 0
= 21 6333
imp 105 6334
imp 6332 6335
= 134 11
imp 281 6337
imp 623 6338
all 6339
all 6340
spec 351 8 682
spec 6341 0 6342
spec 349 2396 6343
spec 6336 2252 6344
mp 2487 6345 2803
mp 2368 6346 2836
subst 4782 6219 5844 6331 6347
mp 5929 6218 6348
subst 5828 5845 2050 5928 6349
mp 5827 5841 6350
subst 5710 5711 4980 5826 6351
spec 353 4913 682
subst 5707 5708 4980 6352 6353
mp 5683 5706 6354
mp 3175 6355 4004
subst 4975 5514 4980 5682 6356
subst 4975 4980 4966 5513 6357
mp 4972 4973 6358
intro 6359
mp 4926 4970 6360
+ 4916 0
= 6362 4903
imp 6363 95
all 6364
imp 6365 95
+ 4932 0
= 6367 4928
imp 6368 95
all 6369
imp 6370 95
+ 4928 8
= 4938 6372
imp 6373 95
all 6374
imp 6375 95
imp 4893 6376
imp 6371 6377
+ 5190 0
= 6379 4950
imp 6380 95
all 6381
imp 6382 95
+ 5192 0
+ 4950 8
= 6384 6385
imp 6386 95
all 6387
imp 6388 95
imp 109 6389
imp 6383 6390
all 6391
s 362
+ 6393 128
+ 6394 563
+ 6395 0
= 6396 113
imp 6397 95
all 6398
imp 6399 95
+ 6395 20
+ 6401 0
= 6402 136
imp 6403 95
all 6404
imp 6405 95
imp 109 6406
imp 6400 6407
all 6408
all 6409
spec 145 4965 682
spec 6410 4912 6411
spec 6392 1981 6412
spec 6378 11 6413
+ 717 0
= 6415 113
imp 6416 95
all 6417
imp 6418 95
+ 4915 0
= 6420 4902
imp 6421 95
all 6422
imp 6423 95
= 1471 4927
imp 6425 95
all 6426
imp 6427 95
= 4117 8
imp 6429 95
all 6430
imp 6431 95
+ 4927 8
= 6367 6433
imp 6434 95
all 6435
imp 6436 95
imp 6432 6437
imp 6428 6438
+ 5189 0
= 6440 4949
imp 6441 95
all 6442
imp 6443 95
+ 5348 0
+ 4949 8
= 6445 6446
imp 6447 95
all 6448
imp 6449 95
imp 109 6450
imp 6444 6451
all 6452
+ 6394 0
= 6454 113
imp 6455 95
all 6456
imp 6457 95
+ 6394 20
+ 6459 0
= 6460 136
imp 6461 95
all 6462
imp 6463 95
imp 109 6464
imp 6458 6465
all 6466
all 6467
spec 145 161 682
spec 6468 4911 6469
spec 6453 724 6470
spec 6439 20 6471
= 236 1997
imp 6473 95
all 6474
imp 6475 95
= 1471 4077
imp 6477 95
all 6478
imp 6479 95
imp 109 6480
imp 6476 6481
= 547 2020
imp 6483 95
all 6484
imp 6485 95
= 1484 4090
imp 6487 95
all 6488
imp 6489 95
imp 109 6490
imp 6486 6491
all 6492
+ 6393 0
= 6494 113
imp 6495 95
all 6496
imp 6497 95
+ 6393 20
+ 6499 0
= 6500 136
imp 6501 95
all 6502
imp 6503 95
imp 109 6504
imp 6498 6505
all 6506
all 6507
spec 145 160 682
spec 6508 1981 6509
spec 6493 0 6510
spec 6482 57 6511
mp 4874 6512 682
mp 4826 6513 682
mp 6424 6472 6514
imp 974 6432
spec 111 724 682
spec 6516 20 6517
mp 4861 6518 682
mp 6419 6515 6519
mp 6366 6414 6520
mp 4888 6521 682
mp 4922 6361 6522
mp 4910 4914 6523
intro 6524
mp 4889 4901 6525
intro 6526
intro 6527
intro 6528
gen 6529
gen 6530
gen 6531
gen 6532
spec 4884 558 6533
spec 4870 539 6534
spec 4854 237 6535
spec 4835 128 6536
mp 4817 6537 682
mp 649 6538 682
mp 564 6539 682
mp 677 682 6540
mp 678 4813 6541
intro 6542
= 10 4818
imp 6544 95
all 6545
imp 6546 95
= 618 4818
imp 6548 95
all 6549
imp 6550 95
imp 225 6551
imp 6547 6552
+ 20 57
= 10 6554
imp 6555 95
all 6556
imp 6557 95
= 618 6554
imp 6559 95
all 6560
imp 6561 95
imp 225 6562
imp 6558 6563
all 6564
+ 6554 0
= 6566 57
imp 6567 95
all 6568
imp 6569 95
imp 6570 95
+ 1981 0
= 6572 8
imp 6573 95
all 6574
imp 6575 95
imp 6576 95
= 10 1981
imp 6578 95
all 6579
imp 6580 95
imp 6577 6581
+ 8 57
spec 233 6583 682
spec 6582 57 6584
+ 6554 8
+ 6586 57
s 6587
+ 6588 0
= 6589 6587
imp 6590 95
all 6591
imp 6592 95
+ 6583 0
+ 6594 57
spec 173 6595 682
+ 9 57
+ 6597 6554
+ 6598 0
= 6599 6587
imp 6600 95
all 6601
imp 6602 95
= 6589 6598
imp 6604 95
all 6605
imp 6606 95
+ 1981 20
+ 6608 57
s 6609
+ 6610 0
+ 160 57
+ 6612 1981
= 6611 6613
imp 6614 95
all 6615
imp 6616 95
+ 6613 0
= 6618 8
imp 6619 95
all 6620
imp 6621 95
= 6611 8
imp 6623 95
all 6624
imp 6625 95
imp 6622 6626
imp 6617 6627
+ 1972 113
+ 6629 57
s 6630
+ 6631 0
= 6632 20
imp 6633 95
all 6634
imp 6635 95
= 6632 8
imp 6637 95
all 6638
imp 6639 95
imp 109 6640
imp 6636 6641
all 6642
+ 185 57
+ 6644 6583
s 6595
spec 126 6646 682
spec 6643 6645 6647
spec 6628 6595 6648
+ 6646 1
= 6650 6645
spec 6605 1 682
+ 6588 1
= 6653 0
+ 779 4976
+ 61 6655
= 0 6598
= 6598 0
+ 786 617
+ 61 6659
+ 6660 785
+ 6659 784
= 6662 6655
+ 355 617
+ 6664 795
+ 794 4976
= 6665 6666
+ 61 6664
+ 6668 800
+ 61 6666
= 6669 6670
imp 6667 6671
imp 881 6672
= 5089 8
+ 61 4983
+ 6675 813
= 6676 816
imp 6674 6677
imp 881 6678
all 6679
= 5091 8
= 5094 372
imp 6681 6682
imp 894 6683
all 6684
all 6685
+ 5004 113
= 6687 8
+ 5101 901
= 6689 372
imp 6688 6690
imp 894 6691
all 6692
all 6693
all 6694
spec 917 6659 929
spec 6695 784 6696
spec 6686 57 6697
spec 6680 6655 6698
spec 6673 0 6699
mp 881 6700 935
spec 5139 8 5160
mp 793 6702 876
mp 5133 6703 5171
mp 6663 6701 6704
= 6583 785
= 6644 6660
+ 779 6664
= 6597 6708
= 6554 0
+ 6708 0
= 6598 6711
imp 6710 6712
imp 6709 6713
= 6612 8
= 1981 0
= 6613 11
imp 6716 6717
imp 6715 6718
all 6719
+ 258 57
= 6721 8
+ 6721 20
= 6723 11
imp 281 6724
imp 6722 6725
all 6726
all 6727
spec 351 6644 682
spec 6728 6583 6729
spec 6720 6660 6730
spec 6714 785 6731
= 6597 0
+ 788 975
+ 787 787
= 6735 6659
+ 796 796
= 6737 6664
+ 801 986
= 6739 6668
imp 6738 6740
imp 881 6741
= 5284 8
+ 814 995
= 6744 816
imp 6743 6745
imp 881 6746
all 6747
= 5286 8
= 5288 372
imp 6749 6750
imp 894 6751
all 6752
all 6753
spec 1690 787 1691
spec 6754 57 6755
spec 6748 6659 6756
spec 6742 0 6757
mp 881 6758 935
spec 5315 8 5327
mp 982 6760 1041
mp 879 6761 945
mp 6736 6759 6762
= 9 1699
= 6597 1701
imp 1096 6765
imp 6764 6766
= 160 8
= 6612 11
imp 1096 6769
imp 6768 6770
all 6771
+ 258 20
= 6773 11
imp 281 6774
imp 957 6775
all 6776
all 6777
spec 351 185 682
spec 6778 57 6779
spec 6772 788 6780
spec 6767 975 6781
mp 948 6782 1268
mp 1074 6783 1116
subst 6733 6734 6660 6763 6784
mp 6707 6732 6785
+ 977 975
+ 976 787
= 6788 784
+ 983 796
= 6790 795
+ 987 986
= 6792 800
imp 6791 6793
imp 982 6794
= 3737 8
+ 996 995
= 6797 998
imp 6796 6798
imp 982 6799
all 6800
= 3739 8
= 3741 372
imp 6802 6803
imp 1003 6804
all 6805
all 6806
+ 2856 113
= 6808 8
+ 2922 901
= 6810 372
imp 6809 6811
imp 1003 6812
all 6813
all 6814
all 6815
spec 1034 976 1035
spec 6816 787 6817
spec 6807 1 6818
spec 6801 784 6819
spec 6795 0 6820
mp 982 6821 1041
spec 3779 8 3799
mp 881 6823 935
mp 793 6824 876
mp 6789 6822 6825
= 20 1118
+ 1118 0
= 6554 6828
imp 1096 6829
imp 6827 6830
= 1981 11
imp 1096 6832
imp 280 6833
all 6834
spec 6341 57 6342
spec 6835 977 6836
spec 6831 975 6837
mp 1073 6838 1147
mp 1074 6839 1116
subst 6710 6787 785 6826 6840
mp 6706 6786 6841
subst 6658 6661 6656 6705 6842
refl 6645
law 6844
subst 6657 6645 6656 6843 6845
+ 6656 1741
+ 6655 1154
= 6848 6655
+ 6666 1159
= 6850 6666
+ 6670 1747
= 6852 6670
imp 6851 6853
imp 881 6854
= 5606 8
+ 61 4977
+ 6857 1754
= 6858 816
imp 6856 6859
imp 881 6860
all 6861
= 5608 8
= 5610 372
imp 6863 6864
imp 894 6865
all 6866
all 6867
+ 5523 113
= 6869 8
+ 5616 901
= 6871 372
imp 6870 6872
imp 894 6873
all 6874
all 6875
all 6876
spec 917 6655 929
spec 6877 1154 6878
spec 6868 57 6879
spec 6862 6655 6880
spec 6855 0 6881
mp 881 6882 935
spec 5652 8 5675
mp 881 6884 935
mp 5648 6885 5678
mp 6849 6883 6886
= 6646 6656
+ 779 6666
= 6588 6889
+ 6889 0
= 6653 6891
imp 1830 6892
imp 6890 6893
= 6610 8
+ 6610 1
= 6896 11
imp 1830 6897
imp 6895 6898
all 6899
= 6631 8
+ 6631 20
= 6902 11
imp 281 6903
imp 6901 6904
all 6905
all 6906
spec 351 6646 682
spec 6907 1 6908
spec 6900 6656 6909
spec 6894 1741 6910
= 6588 0
+ 57 6595
+ 57 6587
= 6914 0
+ 975 781
+ 787 780
= 6917 6655
+ 796 798
= 6919 6666
+ 986 803
= 6921 6670
imp 6920 6922
imp 793 6923
= 5768 8
+ 61 1285
+ 995 6926
= 6927 816
imp 6925 6928
imp 793 6929
all 6930
= 5770 8
= 5772 372
imp 6932 6933
imp 821 6934
all 6935
all 6936
spec 1192 780 1193
spec 6937 57 6938
spec 6931 6655 6939
spec 6924 0 6940
mp 793 6941 876
spec 5801 8 5814
mp 793 6943 876
mp 5797 6944 5822
mp 6918 6942 6945
= 6595 781
= 6587 0
= 6914 1077
imp 6948 6949
imp 1076 6950
= 6609 0
+ 57 6609
= 6953 11
imp 6952 6954
imp 1081 6955
all 6956
spec 1090 6595 1091
spec 6957 975 6958
spec 6951 781 6959
mp 1074 6960 1116
+ 1572 975
+ 1581 986
= 6963 803
imp 799 6964
imp 881 6965
+ 61 808
+ 6967 995
= 6968 816
imp 812 6969
imp 881 6970
all 6971
= 4322 372
imp 827 6973
imp 894 6974
all 6975
all 6976
+ 3297 901
= 6978 372
imp 839 6979
imp 894 6980
all 6981
all 6982
all 6983
spec 917 784 929
spec 6984 787 6985
spec 6977 57 6986
spec 6972 780 6987
spec 6966 0 6988
mp 881 6989 935
mp 791 6990 946
= 6594 1572
+ 779 795
= 6586 6993
+ 6993 0
= 6587 6995
imp 1096 6996
imp 6994 6997
= 6608 8
= 6609 11
imp 1096 7000
imp 6999 7001
all 7002
= 6629 8
+ 6629 20
= 7005 11
imp 281 7006
imp 7004 7007
all 7008
all 7009
spec 351 6594 682
spec 7010 57 7011
spec 7003 1572 7012
spec 6998 975 7013
= 6586 0
+ 785 1155
+ 784 1154
= 7017 784
+ 795 1159
= 7019 795
+ 800 1162
= 7021 1581
imp 7020 7022
imp 793 7023
= 3419 8
+ 813 1170
= 7026 816
imp 7025 7027
imp 793 7028
all 7029
= 3421 8
= 3596 372
imp 7031 7032
imp 821 7033
all 7034
all 7035
spec 848 1154 871
spec 7036 57 7037
spec 7030 784 7038
spec 7024 0 7039
mp 793 7040 876
spec 3461 8 3473
mp 881 7042 935
mp 881 7043 935
mp 7018 7041 7044
= 6554 950
= 6586 953
imp 105 7047
imp 7046 7048
= 1981 8
= 6608 11
imp 281 7051
imp 7050 7052
all 7053
= 1972 8
+ 1972 20
= 7056 11
imp 281 7057
imp 7055 7058
all 7059
all 7060
spec 351 6583 682
spec 7061 0 7062
spec 7054 785 7063
spec 7049 1155 7064
mp 6706 7065 6841
mp 1228 7066 1264
subst 7015 7016 1572 7045 7067
mp 6992 7014 7068
mp 1074 7069 1116
subst 6948 6962 781 6991 7070
mp 6947 6961 7071
subst 6915 6916 6656 6946 7072
spec 353 6595 682
subst 6912 6913 6656 7073 7074
mp 6888 6911 7075
mp 1812 7076 1843
subst 6654 6847 6656 6887 7077
subst 6654 6656 6645 6846 7078
mp 6651 6652 7079
intro 7080
mp 6607 6649 7081
+ 6597 0
= 7083 6586
imp 7084 95
all 7085
imp 7086 95
+ 6612 0
= 7088 6608
imp 7089 95
all 7090
imp 7091 95
+ 6608 8
= 6618 7093
imp 7094 95
all 7095
imp 7096 95
imp 6576 7097
imp 7092 7098
+ 6721 0
= 7100 6629
imp 7101 95
all 7102
imp 7103 95
+ 6723 0
+ 6629 8
= 7105 7106
imp 7107 95
all 7108
imp 7109 95
imp 109 7110
imp 7104 7111
all 7112
+ 235 57
+ 7114 0
= 7115 113
imp 7116 95
all 7117
imp 7118 95
+ 7114 20
+ 7120 0
= 7121 136
imp 7122 95
all 7123
imp 7124 95
imp 109 7125
imp 7119 7126
all 7127
all 7128
spec 145 6644 682
spec 7129 6594 7130
spec 7113 6583 7131
spec 7099 57 7132
= 161 1981
imp 7134 95
all 7135
imp 7136 95
+ 1981 8
= 7088 7138
imp 7139 95
all 7140
imp 7141 95
imp 225 7142
imp 7137 7143
+ 6773 0
+ 1972 8
= 7145 7146
imp 7147 95
all 7148
imp 7149 95
imp 109 7150
imp 4874 7151
all 7152
= 236 113
imp 7154 95
all 7155
imp 7156 95
= 1471 136
imp 7158 95
all 7159
imp 7160 95
imp 109 7161
imp 7157 7162
all 7163
all 7164
spec 145 185 682
spec 7165 6583 7166
spec 7153 57 7167
spec 7144 0 7168
mp 6558 7169 682
mp 225 7170 682
mp 7087 7133 7171
mp 6570 7172 682
mp 6603 7082 7173
mp 6593 6596 7174
intro 7175
mp 6571 6585 7176
intro 7177
intro 7178
gen 7179
gen 7180
spec 6565 558 7181
spec 6553 539 7182
mp 4817 7183 682
mp 562 7184 682
mp 671 682 7185
mp 672 6543 7186
intro 7187
mp 562 682 682
mp 564 7188 7189
mp 681 682 7190
intro 7191
mp 680 1910 7192
intro 7193
dne 7194
intro 7195
= 635 533
imp 7197 95
all 7198
imp 7199 95
+ 1922 0
= 7201 4818
imp 7202 95
all 7203
imp 7204 95
imp 4826 7205
imp 7200 7206
imp 4822 7207
= 28 1929
imp 7209 95
all 7210
imp 7211 95
= 22 4839
imp 7213 95
all 7214
imp 7215 95
imp 4826 7216
imp 7212 7217
imp 4843 7218
all 7219
= 22 4856
imp 7221 95
all 7222
imp 7223 95
imp 4826 7224
imp 211 7225
imp 4860 7226
all 7227
all 7228
= 22 1972
imp 7230 95
all 7231
imp 7232 95
imp 4826 7233
imp 211 7234
imp 4874 7235
all 7236
all 7237
all 7238
s 1972
+ 7240 0
= 7241 21
imp 7242 95
all 7243
imp 7244 95
imp 7245 95
s 1997
+ 7247 0
= 7248 8
imp 7249 95
all 7250
imp 7251 95
imp 7252 95
= 11 1997
imp 7254 95
all 7255
imp 7256 95
imp 7253 7257
spec 343 1981 682
spec 7258 11 7259
+ 6630 21
s 7261
+ 7262 0
= 7263 7261
imp 7264 95
all 7265
imp 7266 95
+ 6609 11
spec 173 7268 682
+ 6773 8
+ 7270 7240
+ 7271 0
= 7272 7261
imp 7273 95
all 7274
imp 7275 95
= 7263 7271
imp 7277 95
all 7278
imp 7279 95
+ 1997 128
+ 7281 57
+ 7282 345
s 7283
+ 7284 0
+ 235 113
+ 7286 20
+ 7287 7247
= 7285 7288
imp 7289 95
all 7290
imp 7291 95
+ 7288 0
= 7293 8
imp 7294 95
all 7295
imp 7296 95
= 7285 8
imp 7298 95
all 7299
imp 7300 95
imp 7297 7301
imp 7292 7302
+ 2020 237
+ 7304 57
+ 7305 365
s 7306
+ 7307 0
= 7308 20
imp 7309 95
all 7310
imp 7311 95
= 7308 8
imp 7313 95
all 7314
imp 7315 95
imp 109 7316
imp 7312 7317
all 7318
+ 160 8
+ 7320 0
s 1981
+ 7321 7322
s 7268
spec 126 7324 682
spec 7319 7323 7325
spec 7303 7268 7326
+ 7324 1
= 7328 7323
spec 7278 1 682
+ 7262 1
= 7331 0
= 0 7271
= 7271 0
+ 2055 5956
+ 2054 5955
= 7336 4979
+ 2063 5961
= 7338 4996
+ 2070 5964
= 7340 5000
imp 7339 7341
imp 881 7342
+ 2078 5970
= 7344 8
+ 2083 5973
= 7346 816
imp 7345 7347
imp 881 7348
all 7349
+ 2093 5980
= 7351 8
+ 2100 5983
= 7353 372
imp 7352 7354
imp 894 7355
all 7356
all 7357
spec 2121 5955 2122
spec 7358 57 7359
spec 7350 4979 7360
spec 7343 0 7361
mp 881 7362 935
+ 2053 5954
= 7364 4978
+ 2062 5960
= 7366 4995
+ 2132 6012
= 7368 5052
imp 7367 7369
imp 881 7370
+ 2077 5969
= 7372 8
+ 2141 6019
= 7374 816
imp 7373 7375
imp 881 7376
all 7377
+ 2092 5979
= 7379 8
+ 2150 6027
= 7381 372
imp 7380 7382
imp 894 7383
all 7384
all 7385
spec 2167 5954 2168
spec 7386 57 7387
spec 7378 4978 7388
spec 7371 8 7389
mp 881 7390 935
+ 829 1297
= 7392 5095
imp 5771 7393
imp 881 7394
+ 1683 1307
= 7396 816
imp 5777 7397
imp 881 7398
all 7399
+ 2190 6058
= 7401 372
imp 5784 7402
imp 894 7403
all 7404
all 7405
spec 2207 1285 2208
spec 7406 57 7407
spec 7400 4977 7408
spec 7395 20 7409
mp 881 7410 935
mp 5769 7411 5823
mp 7365 7391 7412
mp 7337 7363 7413
= 7322 5956
= 7321 2055
= 7270 2222
= 7240 0
= 7271 2225
imp 7418 7419
imp 7417 7420
= 7287 8
= 7247 0
= 7288 11
imp 7423 7424
imp 7422 7425
all 7426
+ 238 128
+ 7428 113
= 7429 8
+ 7429 20
= 7431 11
imp 281 7432
imp 7430 7433
all 7434
all 7435
spec 351 7321 682
spec 7436 7322 7437
spec 7427 2055 7438
spec 7421 5956 7439
= 7270 0
= 7320 2249
= 6773 2370
= 7270 2372
imp 105 7444
imp 7443 7445
= 7286 8
= 7287 11
imp 281 7448
imp 7447 7449
all 7450
= 7428 8
+ 7428 20
= 7453 11
imp 281 7454
imp 7452 7455
all 7456
all 7457
spec 351 7320 682
spec 7458 0 7459
spec 7451 2249 7460
spec 7446 2252 7461
= 6773 0
= 6773 2491
imp 281 7464
imp 5427 7465
= 7286 11
imp 632 7467
imp 963 7468
all 7469
spec 5436 8 5437
spec 7470 2394 7471
spec 7466 2396 7472
mp 5426 7473 5442
mp 2487 7474 2803
subst 7463 2397 2249 2486 7475
mp 7442 7462 7476
mp 2368 7477 2836
subst 7441 2253 2055 2367 7478
mp 7416 7440 7479
+ 57 1981
+ 57 1972
= 7482 0
+ 2513 2058
+ 2512 2057
= 7485 5955
+ 2521 2065
= 7487 5961
+ 2526 2071
= 7489 5964
imp 7488 7490
imp 982 7491
+ 2533 2080
= 7493 8
+ 2538 2084
= 7495 998
imp 7494 7496
imp 982 7497
all 7498
+ 2546 2097
= 7500 8
+ 2551 2101
= 7502 372
imp 7501 7503
imp 1003 7504
all 7505
all 7506
spec 2570 2057 2571
spec 7507 1 7508
spec 7499 5955 7509
spec 7492 0 7510
mp 982 7511 1041
+ 2511 2056
= 7513 5954
+ 2520 2064
= 7515 5960
+ 2581 2133
= 7517 6012
imp 7516 7518
imp 982 7519
+ 2532 2079
= 7521 8
+ 2589 2142
= 7523 998
imp 7522 7524
imp 982 7525
all 7526
+ 2545 2096
= 7528 8
+ 2598 2151
= 7530 372
imp 7529 7531
imp 1003 7532
all 7533
all 7534
spec 2615 2056 2616
spec 7535 1 7536
spec 7527 5954 7537
spec 7520 8 7538
mp 982 7539 1041
= 1401 1297
imp 2175 7541
imp 982 7542
+ 1019 840
= 7544 998
imp 2182 7545
imp 982 7546
all 7547
+ 2630 2191
= 7549 372
imp 2189 7550
imp 1003 7551
all 7552
all 7553
spec 2943 808 2944
spec 7554 1 7555
spec 7548 1285 7556
spec 7543 20 7557
mp 982 7558 1041
mp 2174 7559 2216
mp 7514 7540 7560
mp 7486 7512 7561
= 7482 2659
imp 3654 7563
imp 2658 7564
+ 57 1997
= 7566 11
imp 5184 7567
imp 1081 7568
all 7569
spec 1090 1981 1091
spec 7570 2513 7571
spec 7565 2058 7572
mp 2656 7573 2697
mp 3629 7574 3829
subst 7483 7484 5956 7562 7575
spec 353 1981 682
subst 7418 7481 5956 7576 7577
mp 7415 7480 7578
subst 7334 7335 4980 7414 7579
refl 7323
law 7581
subst 7333 7323 4980 7580 7582
= 7324 4980
= 7262 5684
= 7331 5686
imp 1830 7586
imp 7585 7587
= 7284 8
+ 7284 1
= 7590 11
imp 1830 7591
imp 7589 7592
all 7593
= 7307 8
+ 7307 20
= 7596 11
imp 281 7597
imp 7595 7598
all 7599
all 7600
spec 351 7324 682
spec 7601 1 7602
spec 7594 4980 7603
spec 7588 3034 7604
= 7262 0
+ 57 7268
+ 57 7261
= 7608 0
= 7268 2050
= 7261 0
= 7608 2659
imp 7611 7612
imp 2658 7613
= 7283 0
+ 57 7283
= 7616 11
imp 7615 7617
imp 1081 7618
all 7619
spec 1090 7268 1091
spec 7620 2513 7621
spec 7614 2050 7622
mp 2656 7623 2697
= 6609 5843
= 6630 5931
= 7261 5933
imp 4782 7627
imp 7626 7628
= 7282 8
= 7283 11
imp 3632 7631
imp 7630 7632
all 7633
= 7305 8
+ 7305 20
= 7636 11
imp 281 7637
imp 7635 7638
all 7639
all 7640
spec 351 6609 682
spec 7641 11 7642
spec 7634 5843 7643
spec 7629 5844 7644
= 6630 0
+ 786 3204
+ 54 7647
+ 7648 2513
+ 7647 2512
= 7650 5842
+ 355 3210
+ 7652 2521
= 7653 5848
+ 54 7652
+ 7655 2526
= 7656 5851
imp 7654 7657
imp 982 7658
+ 809 3219
+ 7660 2533
= 7661 8
+ 54 7660
+ 7663 2538
= 7664 998
imp 7662 7665
imp 982 7666
all 7667
+ 824 3229
+ 7669 2546
= 7670 8
+ 54 7669
+ 7672 2551
= 7673 372
imp 7671 7674
imp 1003 7675
all 7676
all 7677
+ 1015 3362
+ 7679 113
= 7680 8
+ 54 7679
+ 7682 901
= 7683 372
imp 7681 7684
imp 1003 7685
all 7686
all 7687
all 7688
spec 1034 7647 1035
spec 7689 2512 7690
spec 7678 1 7691
spec 7668 5842 7692
spec 7659 0 7693
mp 982 7694 1041
+ 54 3210
+ 7696 2581
= 7697 5895
imp 4295 7698
imp 982 7699
+ 54 3219
+ 7701 2589
= 7702 998
imp 4301 7703
imp 982 7704
all 7705
+ 54 3229
+ 7707 2598
= 7708 372
imp 4308 7709
imp 1003 7710
all 7711
all 7712
+ 54 3362
+ 7714 901
= 7715 372
imp 3404 7716
imp 1003 7717
all 7718
all 7719
all 7720
spec 1034 3204 1035
spec 7721 2511 7722
spec 7713 1 7723
spec 7706 2048 7724
spec 7700 8 7725
mp 982 7726 1041
mp 4293 7727 4349
mp 7651 7695 7728
= 6608 7648
+ 786 7652
= 6629 7731
+ 7731 0
= 6630 7733
imp 1096 7734
imp 7732 7735
= 7281 8
= 7282 11
imp 1096 7738
imp 7737 7739
all 7740
= 7304 8
+ 7304 20
= 7743 11
imp 281 7744
imp 7742 7745
all 7746
all 7747
spec 351 6608 682
spec 7748 57 7749
spec 7741 7648 7750
spec 7736 2513 7751
= 6629 0
+ 2058 2516
+ 2057 2515
= 7755 7647
+ 2065 2523
= 7757 7652
+ 2071 2527
= 7759 7655
imp 7758 7760
imp 982 7761
+ 2080 2535
= 7763 8
+ 2084 2539
= 7765 998
imp 7764 7766
imp 982 7767
all 7768
+ 2097 2548
= 7770 8
+ 2101 2552
= 7772 372
imp 7771 7773
imp 1003 7774
all 7775
all 7776
spec 3547 2515 3548
spec 7777 1 7778
spec 7769 7647 7779
spec 7762 0 7780
mp 982 7781 1041
+ 2133 2582
= 7783 7696
imp 3557 7784
imp 982 7785
+ 2142 2590
= 7787 998
imp 3564 7788
imp 982 7789
all 7790
+ 2151 2599
= 7792 372
imp 3572 7793
imp 1003 7794
all 7795
all 7796
spec 6164 2514 6165
spec 7797 1 7798
spec 7791 3204 7799
spec 7786 8 7800
mp 982 7801 1041
mp 3555 7802 3625
mp 7756 7782 7803
= 6629 3633
imp 632 7805
imp 3631 7806
= 7281 11
imp 2663 7808
imp 3637 7809
all 7810
spec 3649 20 3650
spec 7811 2058 7812
spec 7807 2516 7813
mp 3629 7814 3829
mp 2655 7815 2755
subst 7753 7754 7648 7804 7816
mp 7730 7752 7817
mp 2656 7818 2697
subst 7646 7649 5843 7729 7819
mp 7625 7645 7820
mp 5929 7821 6348
subst 7611 5845 2050 5928 7822
mp 7610 7624 7823
subst 7609 5711 4980 5826 7824
spec 353 7268 682
subst 7606 7607 4980 7825 7826
mp 7584 7605 7827
mp 3175 7828 4004
subst 7332 5514 4980 5682 7829
subst 7332 4980 7323 7583 7830
mp 7329 7330 7831
intro 7832
mp 7280 7327 7833
+ 7270 0
= 7835 6630
imp 7836 95
all 7837
imp 7838 95
+ 7287 0
= 7840 7282
imp 7841 95
all 7842
imp 7843 95
+ 7282 8
= 7293 7845
imp 7846 95
all 7847
imp 7848 95
imp 7252 7849
imp 7844 7850
+ 7429 0
= 7852 7305
imp 7853 95
all 7854
imp 7855 95
+ 7431 0
+ 7305 8
= 7857 7858
imp 7859 95
all 7860
imp 7861 95
imp 109 7862
imp 7856 7863
all 7864
+ 6393 237
+ 7866 128
+ 7867 0
= 7868 113
imp 7869 95
all 7870
imp 7871 95
+ 7867 20
+ 7873 0
= 7874 136
imp 7875 95
all 7876
imp 7877 95
imp 109 7878
imp 7872 7879
all 7880
all 7881
spec 145 7321 682
spec 7882 6609 7883
spec 7865 7322 7884
spec 7851 11 7885
= 7145 6629
imp 7887 95
all 7888
imp 7889 95
+ 7286 0
= 7891 7281
imp 7892 95
all 7893
imp 7894 95
+ 7281 8
= 7840 7896
imp 7897 95
all 7898
imp 7899 95
imp 109 7900
imp 7895 7901
+ 7428 0
= 7903 7304
imp 7904 95
all 7905
imp 7906 95
+ 7453 0
+ 7304 8
= 7908 7909
imp 7910 95
all 7911
imp 7912 95
imp 109 7913
imp 7907 7914
all 7915
+ 7866 0
= 7917 113
imp 7918 95
all 7919
imp 7920 95
+ 7866 20
+ 7922 0
= 7923 136
imp 7924 95
all 7925
imp 7926 95
imp 109 7927
imp 7921 7928
all 7929
all 7930
spec 145 7320 682
spec 7931 6608 7932
spec 7916 0 7933
spec 7902 57 7934
= 7891 4077
imp 7936 95
all 7937
imp 7938 95
imp 122 7939
imp 6476 7940
spec 6493 8 6510
spec 7941 20 7942
mp 4874 7943 682
mp 211 7944 682
mp 7890 7935 7945
mp 4826 7946 682
mp 7839 7886 7947
mp 7245 7948 682
mp 7276 7834 7949
mp 7267 7269 7950
intro 7951
mp 7246 7260 7952
intro 7953
intro 7954
intro 7955
gen 7956
gen 7957
gen 7958
gen 7959
spec 7239 558 7960
spec 7229 539 7961
spec 7220 237 7962
spec 7208 128 7963
mp 4817 7964 682
mp 644 7965 682
mp 649 7966 682
mp 607 682 7967
mp 183 7196 7968
intro 7969
= 221 4818
imp 7971 95
all 7972
imp 7973 95
imp 6547 7974
= 221 6554
imp 7976 95
all 7977
imp 7978 95
imp 6558 7979
all 7980
s 6554
+ 7982 0
= 7983 57
imp 7984 95
all 7985
imp 7986 95
imp 7987 95
+ 7322 0
= 7989 8
imp 7990 95
all 7991
imp 7992 95
imp 7993 95
= 11 1981
imp 7995 95
all 7996
imp 7997 95
imp 7994 7998
spec 343 6583 682
spec 7999 57 8000
= 618 57
imp 8002 95
all 8003
imp 8004 95
spec 173 57 682
= 618 7982
imp 8007 95
all 8008
imp 8009 95
= 618 7322
imp 8011 95
all 8012
imp 8013 95
= 618 8
imp 8015 95
all 8016
imp 8017 95
imp 7993 8018
imp 8014 8019
= 618 20
imp 8021 95
all 8022
imp 8023 95
imp 109 8018
imp 8024 8025
all 8026
s 6583
spec 126 617 682
spec 8027 8028 8029
spec 8020 57 8030
+ 617 8
= 8032 8028
spec 8008 8 682
+ 617 20
= 8035 0
= 0 7982
= 7982 0
+ 57 6583
+ 57 6554
= 8040 0
= 8040 1077
imp 6710 8042
imp 1076 8043
= 7481 11
imp 6716 8045
imp 1081 8046
all 8047
spec 1090 6583 1091
spec 8048 975 8049
spec 8044 785 8050
mp 1074 8051 1116
mp 6706 8052 6841
subst 8041 1383 1274 1431 8053
spec 353 6583 682
subst 8038 8039 1274 8054 8055
refl 8028
law 8057
subst 8037 8028 1274 8056 8058
+ 54 6659
+ 8060 977
+ 6659 976
= 8062 780
+ 6664 983
= 8064 798
+ 54 6664
+ 8066 987
= 8067 1280
imp 8065 8068
imp 982 8069
+ 4983 992
= 8071 8
+ 54 4983
+ 8073 996
= 8074 998
imp 8072 8075
imp 982 8076
all 8077
+ 4990 1004
= 8079 8
+ 54 4990
+ 8081 1008
= 8082 372
imp 8080 8083
imp 1003 8084
all 8085
all 8086
+ 54 5004
+ 8088 901
= 8089 372
imp 6688 8090
imp 1003 8091
all 8092
all 8093
all 8094
spec 1034 6659 1035
spec 8095 976 8096
spec 8087 1 8097
spec 8078 780 8098
spec 8070 0 8099
mp 982 8100 1041
+ 5134 1043
= 8102 885
imp 1322 8103
imp 793 8104
= 8102 816
imp 1327 8106
imp 793 8107
all 8108
= 8102 372
imp 1327 8110
imp 821 8111
all 8112
all 8113
spec 5156 1 5157
spec 8114 57 8115
spec 8109 617 8116
spec 8105 8 8117
mp 793 8118 876
mp 1322 8119 1352
mp 8063 8101 8120
= 617 8060
+ 786 6664
= 617 8123
+ 8123 0
= 8035 8125
imp 281 8126
imp 8124 8127
= 617 8
= 1337 11
imp 632 8130
imp 8129 8131
all 8132
= 8035 11
imp 281 8134
imp 8129 8135
all 8136
all 8137
spec 351 617 682
spec 8138 8 8139
spec 8133 8060 8140
spec 8128 977 8141
= 617 0
+ 975 975
+ 986 986
= 8145 8066
imp 6738 8146
imp 982 8147
+ 995 995
= 8149 998
imp 6743 8150
imp 982 8151
all 8152
+ 1007 1007
= 8154 372
imp 6749 8155
imp 1003 8156
all 8157
all 8158
spec 1026 787 1036
spec 8159 1 8160
spec 8153 6659 8161
spec 8148 0 8162
mp 982 8163 1041
mp 6736 8164 6762
= 878 1077
imp 1096 8166
imp 1076 8167
= 878 11
imp 1096 8169
imp 1081 8170
all 8171
spec 1090 57 1091
spec 8172 975 8173
spec 8168 975 8174
mp 1074 8175 1116
mp 1074 8176 1116
subst 937 8144 8060 8165 8177
spec 353 57 682
subst 8143 878 8060 8178 8179
mp 8122 8142 8180
mp 1073 8181 1147
subst 8036 8061 1274 8121 8182
subst 8036 1274 8028 8059 8183
mp 8033 8034 8184
intro 8185
mp 8010 8031 8186
mp 7987 8187 682
mp 8005 8006 8188
intro 8189
mp 7988 8001 8190
intro 8191
gen 8192
gen 8193
spec 7981 558 8194
spec 7975 539 8195
mp 4817 8196 682
mp 538 682 8197
mp 444 7970 8198
intro 8199
= 5 4818
imp 8201 95
all 8202
imp 8203 95
imp 6547 8204
= 5 6554
imp 8206 95
all 8207
imp 8208 95
imp 6558 8209
all 8210
= 7983 1
imp 8212 95
all 8213
imp 8214 95
imp 8215 95
spec 7999 1 8000
= 221 1
imp 8218 95
all 8219
imp 8220 95
spec 173 1 682
= 221 7982
imp 8223 95
all 8224
imp 8225 95
= 221 7322
imp 8227 95
all 8228
imp 8229 95
imp 7993 225
imp 8230 8231
imp 109 225
imp 471 8233
all 8234
spec 126 57 682
spec 8235 8028 8236
spec 8232 1 8237
= 1380 8028
spec 8224 724 682
= 880 0
+ 975 1741
+ 986 1747
= 8243 986
imp 1161 8244
imp 982 8245
+ 995 1754
= 8247 998
imp 1169 8248
imp 982 8249
all 8250
= 4421 372
imp 1178 8252
imp 1003 8253
all 8254
all 8255
spec 1026 1154 1036
spec 8256 1 8257
spec 8251 787 8258
spec 8246 0 8259
mp 982 8260 1041
mp 1158 8261 1226
= 880 1077
imp 1830 8263
imp 1076 8264
= 880 11
imp 1830 8266
imp 1081 8267
all 8268
spec 1090 1 1091
spec 8269 975 8270
spec 8265 1741 8271
mp 1074 8272 1116
mp 1812 8273 1843
subst 8241 8242 975 8262 8274
spec 353 1 682
subst 1096 880 975 8275 8276
mp 1074 1444 8277
mp 1432 8278 1149
subst 1382 1383 1274 1431 8279
subst 1382 1274 8028 8059 8280
mp 8239 8240 8281
intro 8282
mp 8226 8238 8283
mp 8215 8284 682
mp 8221 8222 8285
intro 8286
mp 8216 8217 8287
intro 8288
gen 8289
gen 8290
spec 8211 558 8291
spec 8205 539 8292
mp 4817 8293 682
mp 585 682 8294
mp 293 8200 8295
intro 8296
= 6566 1
imp 8298 95
all 8299
imp 8300 95
imp 8301 95
spec 6582 1 6584
= 221 1981
imp 8304 95
all 8305
imp 8306 95
imp 6576 225
imp 8307 8308
spec 8235 6583 8236
spec 8309 1 8310
= 724 6583
spec 7977 8 682
= 0 6554
refl 6583
law 8315
subst 8314 6583 785 6841 8316
mp 1074 1094 8277
mp 1073 8318 1147
subst 974 978 785 1072 8319
subst 974 785 6583 8317 8320
mp 8312 8313 8321
intro 8322
mp 7979 8311 8323
mp 8301 8324 682
mp 8221 8222 8325
intro 8326
mp 8302 8303 8327
intro 8328
gen 8329
gen 8330
spec 7981 558 8331
spec 7975 539 8332
mp 4817 8333 682
mp 538 682 8334
mp 556 8297 8335
intro 8336
mp 551 8337 8335
intro 8338
mp 545 8339 8335
intro 8340
= 578 1
= 600 600
imp 8342 8343
* 534 0
+ 8345 363
= 8346 363
imp 8347 95
all 8348
imp 8349 95
imp 8350 95
imp 677 8351
imp 8352 95
imp 538 8353
imp 8354 95
imp 8344 8355
imp 8356 95
imp 8342 678
+ 8345 128
= 8359 363
imp 8360 95
all 8361
imp 8362 95
imp 8363 95
imp 556 8364
imp 8365 95
imp 538 8366
imp 8367 95
imp 8358 8368
imp 8369 95
= 534 1
= 128 363
imp 8371 8372
= 547 4818
imp 8374 95
all 8375
imp 8376 95
* 4818 0
+ 8378 237
+ 539 362
= 8379 8380
imp 8381 95
all 8382
imp 8383 95
imp 8384 95
imp 8377 8385
imp 8386 95
imp 7974 8387
imp 8388 95
imp 8373 8389
imp 8390 95
imp 8371 1914
+ 8378 8
= 8393 8380
imp 8394 95
all 8395
imp 8396 95
imp 8397 95
imp 6547 8398
imp 8399 95
imp 7974 8400
imp 8401 95
imp 8392 8402
imp 8403 95
imp 8404 2663
imp 8391 8405
= 4818 1
= 8 8380
imp 8407 8408
= 221 4839
imp 8410 95
all 8411
imp 8412 95
= 161 4839
imp 8414 95
all 8415
imp 8416 95
* 4839 0
+ 8418 20
+ 558 539
= 8419 8420
imp 8421 95
all 8422
imp 8423 95
imp 8424 95
imp 8417 8425
imp 8426 95
imp 8413 8427
imp 8428 95
imp 8409 8429
imp 8430 95
= 0 8380
imp 8407 8432
= 10 4839
imp 8434 95
all 8435
imp 8436 95
+ 8418 8
= 8438 8420
imp 8439 95
all 8440
imp 8441 95
imp 8442 95
imp 8437 8443
imp 8444 95
imp 8413 8445
imp 8446 95
imp 8433 8447
imp 8448 95
imp 8449 105
imp 8431 8450
all 8451
= 8 8420
imp 293 8453
+ 533 558
= 305 8455
imp 8456 95
all 8457
imp 8458 95
imp 8459 95
imp 303 8460
imp 8461 95
imp 299 8462
imp 8463 95
imp 8454 8464
imp 8465 95
= 0 8420
imp 293 8467
= 323 8455
imp 8469 95
all 8470
imp 8471 95
imp 8472 95
imp 322 8473
imp 8474 95
imp 299 8475
imp 8476 95
imp 8468 8477
imp 8478 95
imp 8479 105
imp 8466 8480
all 8481
all 8482
spec 339 600 682
spec 8483 578 8484
spec 8452 113 8485
spec 8406 600 8486
mp 8370 8487 682
refl 600
law 8489
intro 8490
mp 8344 682 8491
mp 677 682 682
* 578 1
+ 8494 600
= 8495 600
spec 8348 1 682
* 534 1
+ 8498 363
= 8499 0
+ 128 237
+ 0 362
= 640 8502
spec 18 237 682
spec 8503 128 8504
subst 1914 600 8501 8505 8490
+ 1 8501
spec 6 8501 682
+ 1 600
+ 1 363
= 8510 5
refl 8509
law 8512
subst 8511 600 8501 8505 8513
+ 0 363
= 8499 8515
= 8498 0
+ 57 558
* 8518 1
mul0 8518
law 8520
= 8498 51
+ 533 0
+ 0 533
= 8523 8524
spec 18 558 682
spec 8525 57 8526
refl 8494
law 8528
subst 8522 578 8518 8527 8529
subst 8517 8519 1 8521 8530
refl 8495
law 8532
subst 8516 8494 1 8531 8533
subst 8500 8509 8507 8514 8534
subst 8500 8507 8501 8508 8535
subst 8500 8501 600 8506 8536
mp 8496 8497 8537
intro 8538
mp 8350 8493 8539
intro 8540
intro 8541
mp 8354 8492 8542
intro 8543
mp 8357 8488 8544
intro 8545
mp 679 8341 8546
intro 8547
imp 8342 1103
+ 8345 57
= 8550 57
imp 8551 95
all 8552
imp 8553 95
imp 8554 95
imp 671 8555
imp 8556 95
imp 538 8557
imp 8558 95
imp 8549 8559
imp 8560 95
imp 8342 672
+ 8345 237
= 8563 57
imp 8564 95
all 8565
imp 8566 95
imp 8567 95
imp 551 8568
imp 8569 95
imp 538 8570
imp 8571 95
imp 8562 8572
imp 8573 95
imp 8371 1913
= 6494 4818
imp 8576 95
all 8577
imp 8578 95
+ 8378 362
= 8580 57
imp 8581 95
all 8582
imp 8583 95
imp 8584 95
imp 8579 8585
imp 8586 95
imp 7974 8587
imp 8588 95
imp 8575 8589
imp 8590 95
= 0 57
imp 8371 8592
= 8393 57
imp 8594 95
all 8595
imp 8596 95
imp 8597 95
imp 6547 8598
imp 8599 95
imp 7974 8600
imp 8601 95
imp 8593 8602
imp 8603 95
imp 8604 2960
imp 8591 8605
imp 8407 1921
= 8419 57
imp 8608 95
all 8609
imp 8610 95
imp 8611 95
imp 8417 8612
imp 8613 95
imp 8413 8614
imp 8615 95
imp 8607 8616
imp 8617 95
imp 8407 8592
= 8438 57
imp 8620 95
all 8621
imp 8622 95
imp 8623 95
imp 8437 8624
imp 8625 95
imp 8413 8626
imp 8627 95
imp 8619 8628
imp 8629 95
imp 8630 105
imp 8618 8631
all 8632
imp 293 1921
= 305 57
imp 8635 95
all 8636
imp 8637 95
imp 8638 95
imp 303 8639
imp 8640 95
imp 299 8641
imp 8642 95
imp 8634 8643
imp 8644 95
imp 293 8592
= 323 57
imp 8647 95
all 8648
imp 8649 95
imp 8650 95
imp 322 8651
imp 8652 95
imp 299 8653
imp 8654 95
imp 8646 8655
imp 8656 95
imp 8657 105
imp 8645 8658
all 8659
all 8660
spec 339 57 682
spec 8661 578 8662
spec 8633 128 8663
spec 8606 57 8664
mp 8574 8665 682
intro 1114
mp 8549 682 8667
mp 671 682 682
+ 8494 57
= 8670 57
spec 8552 1 682
+ 8498 57
= 8673 0
= 8673 5818
refl 8670
law 8676
subst 8675 8494 1 8531 8677
subst 8674 792 57 876 8678
mp 8671 8672 8679
intro 8680
mp 8554 8669 8681
intro 8682
intro 8683
mp 8558 8668 8684
intro 8685
mp 8561 8666 8686
intro 8687
mp 673 8548 8688
intro 8689
imp 8342 1835
+ 8345 1
= 8692 1
imp 8693 95
all 8694
imp 8695 95
imp 8696 95
imp 538 8697
imp 8698 95
imp 538 8699
imp 8700 95
imp 8691 8701
imp 8702 95
imp 8342 666
+ 8345 539
= 8705 1
imp 8706 95
all 8707
imp 8708 95
imp 8709 95
imp 545 8710
imp 8711 95
imp 538 8712
imp 8713 95
imp 8704 8714
imp 8715 95
= 539 1
imp 8371 8717
= 684 4818
imp 8719 95
all 8720
imp 8721 95
+ 8378 558
= 8723 1
imp 8724 95
all 8725
imp 8726 95
imp 8727 95
imp 8722 8728
imp 8729 95
imp 7974 8730
imp 8731 95
imp 8718 8732
imp 8733 95
imp 8371 183
= 8393 1
imp 8736 95
all 8737
imp 8738 95
imp 8739 95
imp 6547 8740
imp 8741 95
imp 7974 8742
imp 8743 95
imp 8735 8744
imp 8745 95
= 539 0
imp 8746 8747
imp 8734 8748
imp 8407 444
= 8419 1
imp 8751 95
all 8752
imp 8753 95
imp 8754 95
imp 8417 8755
imp 8756 95
imp 8413 8757
imp 8758 95
imp 8750 8759
imp 8760 95
imp 8407 183
= 8438 1
imp 8763 95
all 8764
imp 8765 95
imp 8766 95
imp 8437 8767
imp 8768 95
imp 8413 8769
imp 8770 95
imp 8762 8771
imp 8772 95
imp 8773 105
imp 8761 8774
all 8775
= 305 1
imp 8777 95
all 8778
imp 8779 95
imp 8780 95
imp 303 8781
imp 8782 95
imp 299 8783
imp 8784 95
imp 445 8785
imp 8786 95
imp 293 183
= 323 1
imp 8789 95
all 8790
imp 8791 95
imp 8792 95
imp 322 8793
imp 8794 95
imp 299 8795
imp 8796 95
imp 8788 8797
imp 8798 95
imp 8799 105
imp 8787 8800
all 8801
all 8802
spec 339 1 682
spec 8803 578 8804
spec 8776 362 8805
spec 8749 1 8806
mp 8716 8807 682
intro 1841
mp 8691 682 8809
mp 538 682 682
+ 8494 1
= 8812 1
spec 8694 1 682
+ 8498 1
= 8815 0
= 8815 2
refl 8812
law 8818
subst 8817 8494 1 8531 8819
subst 8816 981 1 1246 8820
mp 8813 8814 8821
intro 8822
mp 8696 8811 8823
intro 8824
intro 8825
mp 8700 8810 8826
intro 8827
mp 8703 8808 8828
intro 8829
mp 667 8690 8830
intro 8831
imp 8746 183
spec 531 578 682
spec 8833 362 8834
mp 8716 8835 682
mp 666 8832 8836
intro 8837
imp 608 95
imp 602 8839
imp 8840 95
+ 4818 0
= 8842 8380
imp 8843 95
all 8844
imp 8845 95
imp 8846 595
+ 8380 0
= 8848 4818
imp 8849 95
all 8850
imp 8851 95
imp 8852 183
imp 8853 95
imp 8847 8854
imp 8855 95
= 11 8380
imp 8857 95
all 8858
imp 8859 95
imp 8856 8860
= 28 8420
imp 8862 95
all 8863
imp 8864 95
imp 8865 8857
+ 8420 0
= 8867 20
imp 8868 95
all 8869
imp 8870 95
imp 8871 183
imp 8872 95
imp 8866 8873
imp 8874 95
= 11 8420
imp 8876 95
all 8877
imp 8878 95
imp 8875 8879
all 8880
spec 517 600 682
spec 8881 578 8882
spec 8861 0 8883
mp 8841 8884 682
mp 665 8838 8885
intro 8886
imp 594 95
imp 593 8888
imp 8889 95
= 8842 57
imp 8891 95
all 8892
imp 8893 95
imp 8894 587
imp 7974 183
imp 8896 95
imp 8895 8897
imp 8898 95
imp 8899 4826
imp 661 4823
imp 471 183
imp 8902 95
imp 8901 8903
imp 8904 95
imp 8905 4826
all 8906
spec 517 57 682
spec 8907 578 8908
spec 8900 8 8909
mp 8890 8910 682
mp 661 8887 8911
intro 8912
imp 586 95
imp 581 8914
imp 8915 95
= 8842 1
imp 8917 95
all 8918
imp 8919 95
imp 8920 574
imp 8204 183
imp 8922 95
imp 8921 8923
imp 8924 95
imp 8925 693
imp 1861 690
= 5 20
imp 8928 95
all 8929
imp 8930 95
imp 8931 183
imp 8932 95
imp 8927 8933
imp 8934 95
imp 8935 693
all 8936
spec 517 1 682
spec 8937 578 8938
spec 8926 20 8939
mp 8916 8940 682
mp 657 8913 8941
intro 8942
imp 8404 8860
imp 444 8432
= 372 8420
imp 8946 95
all 8947
imp 8948 95
imp 8949 95
imp 231 8950
imp 8951 95
imp 471 8952
imp 8953 95
imp 8945 8954
imp 8955 95
imp 8956 8879
all 8957
spec 513 600 682
spec 8958 578 8959
spec 8944 113 8960
mp 8370 8961 682
mp 653 8943 8962
intro 8963
imp 8604 4826
imp 444 8592
= 372 57
imp 8967 95
all 8968
imp 8969 95
imp 8970 95
imp 231 8971
imp 8972 95
imp 471 8973
imp 8974 95
imp 8966 8975
imp 8976 95
imp 8977 4826
all 8978
spec 513 57 682
spec 8979 578 8980
spec 8965 128 8981
mp 8574 8982 682
mp 649 8964 8983
intro 8984
imp 572 95
imp 565 8986
imp 8987 95
= 221 533
imp 8989 95
all 8990
imp 8991 95
imp 8992 559
= 8523 57
imp 8994 95
all 8995
imp 8996 95
imp 8997 183
imp 8998 95
imp 8993 8999
imp 9000 95
= 11 533
imp 9002 95
all 9003
imp 9004 95
imp 9001 9005
imp 7212 9002
+ 1929 0
= 9008 20
imp 9009 95
all 9010
imp 9011 95
imp 9012 183
imp 9013 95
imp 9007 9014
imp 9015 95
= 11 1929
imp 9017 95
all 9018
imp 9019 95
imp 9016 9020
all 9021
spec 517 539 682
spec 9022 57 9023
spec 9006 237 9024
mp 8988 9025 682
mp 644 8985 9026
intro 9027
imp 8746 693
imp 529 693
all 9030
spec 513 1 682
spec 9031 578 9032
spec 9029 362 9033
mp 8716 9034 682
mp 639 9028 9035
intro 9036
= 0 600
imp 8342 9038
= 10 534
imp 9040 95
all 9041
imp 9042 95
+ 8345 8
= 9044 363
imp 9045 95
all 9046
imp 9047 95
imp 9048 95
imp 9043 9049
imp 9050 95
imp 538 9051
imp 9052 95
imp 9039 9053
imp 9054 95
spec 8406 0 8486
mp 8370 9056 682
imp 8407 1923
all 9058
= 4839 1
imp 9060 1931
all 9061
all 9062
= 1981 1
imp 9064 1931
all 9065
all 9066
all 9067
spec 205 21 1953
s 345
+ 9070 0
= 9071 8
imp 9072 95
all 9073
imp 9074 95
imp 9075 95
s 365
+ 9077 0
= 9078 8
imp 9079 95
all 9080
imp 9081 95
imp 9082 95
= 11 365
imp 9084 95
all 9085
imp 9086 95
imp 9083 9087
spec 343 21 682
spec 9088 0 9089
= 4658 1
imp 9091 95
all 9092
imp 9093 95
= 221 1972
imp 9095 95
all 9096
imp 9097 95
= 221 1997
imp 9099 95
all 9100
imp 9101 95
imp 4893 225
imp 9102 9103
spec 8235 1981 8236
spec 9104 1 9105
= 736 1981
spec 9096 113 682
= 0 1972
refl 1981
law 9110
subst 9109 1981 2058 3829 9111
+ 2513 3034
+ 2526 3040
= 9114 2526
imp 4368 9115
imp 982 9116
+ 2538 3050
= 9118 998
imp 4374 9119
imp 982 9120
all 9121
+ 2551 3062
= 9123 372
imp 4381 9124
imp 1003 9125
all 9126
all 9127
spec 2570 2251 2571
spec 9128 1 9129
spec 9122 2512 9130
spec 9117 0 9131
mp 982 9132 1041
mp 4366 9133 4442
= 880 2659
imp 1830 9135
imp 2658 9136
spec 8269 2513 8270
spec 9137 3034 9138
mp 2656 9139 2697
mp 3175 9140 4004
subst 8241 9113 2513 9134 9141
subst 1096 880 2513 9142 8276
mp 2656 2967 9143
mp 2956 9144 3024
subst 2840 2844 2058 2955 9145
subst 2840 2058 1981 9112 9146
mp 9107 9108 9147
intro 9148
mp 9098 9106 9149
imp 3654 4893
spec 111 1981 682
spec 9151 1 9152
mp 9064 9153 682
mp 9094 9150 9154
mp 8221 8222 9155
intro 9156
mp 9076 9090 9157
mp 4066 9069 9158
= 10 345
imp 9160 95
all 9161
imp 9162 95
imp 9163 95
spec 342 21 715
mp 9164 9165 9157
mp 4657 9159 9166
intro 9167
gen 9168
gen 9169
gen 9170
gen 9171
spec 9068 558 9172
spec 9063 237 9173
spec 9059 128 9174
spec 8392 0 9175
mp 8342 9176 682
intro 9177
mp 9039 682 9178
s 8380
+ 9180 0
+ 4818 4818
= 9181 9182
imp 9183 95
all 9184
imp 9185 95
imp 9186 6547
imp 595 9187
= 8842 1922
+ 558 20
s 9190
+ 9191 0
+ 4839 4839
= 9192 9193
imp 9194 95
all 9195
imp 9196 95
imp 9197 8437
imp 9189 9198
all 9199
+ 4839 0
= 9201 21
+ 4856 4856
= 9071 9203
imp 9204 95
all 9205
imp 9206 95
= 10 4856
imp 9208 95
all 9209
imp 9210 95
imp 9207 9211
imp 9202 9212
all 9213
all 9214
= 6572 21
+ 1972 1972
= 9071 9217
imp 9218 95
all 9219
imp 9220 95
= 10 1972
imp 9222 95
all 9223
imp 9224 95
imp 9221 9225
imp 9216 9226
all 9227
all 9228
all 9229
= 4658 8
imp 9231 95
all 9232
imp 9233 95
imp 9234 95
spec 4899 0 4900
+ 345 9217
+ 9237 8
s 9238
+ 9239 0
= 9240 9238
imp 9241 95
all 9242
imp 9243 95
+ 1981 1981
+ 21 9245
+ 9246 0
spec 173 9247 682
+ 7146 9070
+ 9249 1972
+ 9250 0
= 9251 9238
imp 9252 95
all 9253
imp 9254 95
= 9240 9250
imp 9256 95
all 9257
imp 9258 95
+ 1997 1997
+ 365 9260
+ 9261 20
s 9262
+ 9263 0
+ 1997 20
+ 9265 9077
+ 9266 1997
= 9264 9267
imp 9268 95
all 9269
imp 9270 95
+ 9267 0
= 9272 8
imp 9273 95
all 9274
imp 9275 95
= 9264 8
imp 9277 95
all 9278
imp 9279 95
imp 9276 9280
imp 9271 9281
+ 2020 2020
+ 600 9283
+ 9284 113
s 9285
+ 9286 0
= 9287 20
imp 9288 95
all 9289
imp 9290 95
= 9287 8
imp 9292 95
all 9293
imp 9294 95
imp 109 9295
imp 9291 9296
all 9297
+ 6572 4845
+ 9299 1981
s 9247
spec 126 9301 682
spec 9298 9300 9302
spec 9282 9247 9303
+ 9301 1
= 9305 9300
spec 9257 1 682
+ 9239 1
= 9308 0
* 617 113
+ 9310 4976
+ 794 9311
+ 779 9312
+ 61 9313
= 0 9250
= 9250 0
+ 2050 2058
+ 2049 2057
= 9318 9313
+ 2068 2065
* 617 128
+ 9321 4976
+ 807 9322
+ 794 9323
= 9320 9324
+ 2073 2071
+ 61 9324
= 9326 9327
imp 9325 9328
imp 881 9329
+ 3046 2080
= 9331 8
+ 3049 2084
= 9333 816
imp 9332 9334
imp 881 9335
all 9336
+ 3058 2097
= 9338 8
+ 3061 2101
= 9340 372
imp 9339 9341
imp 894 9342
all 9343
all 9344
spec 3082 2057 3083
spec 9345 57 9346
spec 9337 9313 9347
spec 9330 0 9348
mp 881 9349 935
+ 2048 2056
= 9351 9312
+ 2067 2064
= 9353 9323
+ 2135 2133
+ 61 9323
= 9355 9356
imp 9354 9357
imp 881 9358
+ 3045 2079
= 9360 8
+ 3099 2142
= 9362 816
imp 9361 9363
imp 881 9364
all 9365
+ 3057 2096
= 9367 8
+ 3107 2151
= 9369 372
imp 9368 9370
imp 894 9371
all 9372
all 9373
spec 3123 2056 3124
spec 9374 57 9375
spec 9366 9312 9376
spec 9359 8 9377
mp 881 9378 935
+ 1285 808
= 9380 9311
+ 1294 823
= 9382 9322
+ 2177 828
+ 61 9322
= 9384 9385
imp 9383 9386
imp 881 9387
+ 1304 837
= 9389 8
+ 3138 840
= 9391 816
imp 9390 9392
imp 881 9393
all 9394
+ 3056 2095
= 9396 8
+ 3146 2191
= 9398 372
imp 9397 9399
imp 894 9400
all 9401
all 9402
spec 3162 808 3163
spec 9403 57 9404
spec 9395 9311 9405
spec 9388 20 9406
mp 881 9407 935
+ 885 882
* 617 0
+ 9410 4976
= 9409 9411
imp 5133 9412
imp 879 9413
+ 9410 8
= 9409 9415
imp 5140 9416
imp 879 9417
all 9418
= 878 20
= 9409 372
imp 5140 9421
imp 9420 9422
all 9423
all 9424
+ 885 841
= 9426 372
imp 1338 9427
imp 9420 9428
all 9429
all 9430
all 9431
+ 909 841
= 9433 372
imp 366 9434
imp 9420 9435
all 9436
all 9437
all 9438
all 9439
spec 927 57 928
spec 9440 617 9441
spec 9432 57 9442
spec 9425 617 9443
spec 9419 4976 9444
spec 9414 113 9445
mp 879 9446 945
mp 5133 9447 5171
mp 9381 9408 9448
mp 9352 9379 9449
mp 9319 9350 9450
= 9299 2050
= 9249 3177
= 9250 3179
imp 3654 9454
imp 9453 9455
= 9266 8
= 9267 11
imp 5184 9458
imp 9457 9459
all 9460
+ 2020 113
s 600
+ 9462 9463
= 9464 8
+ 9464 20
= 9466 11
imp 281 9467
imp 9465 9468
all 9469
all 9470
spec 351 9299 682
spec 9471 1981 9472
spec 9461 2050 9473
spec 9456 2058 9474
= 9249 0
+ 61 2057
+ 9477 2249
+ 2057 2054
= 9479 2049
+ 2065 2063
= 9481 2068
+ 61 2065
+ 9483 2260
= 9484 2073
imp 9482 9485
imp 881 9486
+ 2080 2078
= 9488 8
+ 61 2080
+ 9490 2270
= 9491 816
imp 9489 9492
imp 881 9493
all 9494
+ 2097 2093
= 9496 8
+ 61 2097
+ 9498 2282
= 9499 372
imp 9497 9500
imp 894 9501
all 9502
all 9503
+ 61 3537
+ 9505 901
= 9506 372
imp 3539 9507
imp 894 9508
all 9509
all 9510
all 9511
spec 917 2057 929
spec 9512 2054 9513
spec 9504 57 9514
spec 9495 2049 9515
spec 9487 0 9516
mp 881 9517 935
+ 2056 2053
= 9519 2048
+ 2064 2062
= 9521 2067
+ 2133 2132
= 9523 2135
imp 9522 9524
imp 793 9525
+ 2079 2077
= 9527 8
+ 2142 2141
= 9529 816
imp 9528 9530
imp 793 9531
all 9532
+ 2096 2092
= 9534 8
+ 2151 2150
= 9536 372
imp 9535 9537
imp 821 9538
all 9539
all 9540
spec 3589 2053 3590
spec 9541 57 9542
spec 9533 2048 9543
spec 9526 8 9544
mp 793 9545 876
= 830 2177
imp 4321 9547
imp 793 9548
+ 840 1683
= 9550 816
imp 4327 9551
imp 793 9552
all 9553
+ 2191 2190
= 9555 372
imp 4334 9556
imp 821 9557
all 9558
all 9559
spec 3618 810 3619
spec 9560 57 9561
spec 9554 1285 9562
spec 9549 20 9563
mp 793 9564 876
mp 4320 9565 4348
mp 9520 9546 9566
mp 9480 9518 9567
= 4845 2249
= 6572 9477
+ 779 2065
= 7146 9571
= 9070 0
+ 9571 0
= 9249 9574
imp 9573 9575
imp 9572 9576
= 9265 8
= 9077 0
= 9266 11
imp 9579 9580
imp 9578 9581
all 9582
= 9462 8
+ 9462 20
= 9585 11
imp 281 9586
imp 9584 9587
all 9588
all 9589
spec 351 6572 682
spec 9590 4845 9591
spec 9583 9477 9592
spec 9577 2249 9593
= 7146 0
+ 2058 2252
+ 2057 2251
= 9597 2057
+ 2065 2257
= 9599 2065
+ 2071 2261
= 9601 9483
imp 9600 9602
imp 793 9603
+ 2080 2267
= 9605 8
+ 2084 2271
= 9607 816
imp 9606 9608
imp 793 9609
all 9610
+ 2097 2279
= 9612 8
+ 2101 2283
= 9614 372
imp 9613 9615
imp 821 9616
all 9617
all 9618
+ 3540 841
= 9620 372
imp 3539 9621
imp 821 9622
all 9623
all 9624
all 9625
spec 857 2057 870
spec 9626 2251 9627
spec 9619 57 9628
spec 9611 2057 9629
spec 9604 0 9630
mp 793 9631 876
+ 2056 2250
= 9633 2056
+ 2064 2256
= 9635 2064
+ 2133 2308
= 9637 2133
imp 9636 9638
imp 982 9639
+ 2079 2266
= 9641 8
+ 2142 2315
= 9643 998
imp 9642 9644
imp 982 9645
all 9646
+ 2096 2278
= 9648 8
+ 2151 2323
= 9650 372
imp 9649 9651
imp 1003 9652
all 9653
all 9654
spec 6164 2250 6165
spec 9655 1 9656
spec 9647 2056 9657
spec 9640 8 9658
mp 982 9659 1041
+ 828 1762
= 9661 828
imp 3422 9662
imp 982 9663
+ 840 1769
= 9665 998
imp 3428 9666
imp 982 9667
all 9668
+ 2191 2350
= 9670 372
imp 3435 9671
imp 1003 9672
all 9673
all 9674
spec 6192 1167 6193
spec 9675 1 9676
spec 9669 808 9677
spec 9664 20 9678
mp 982 9679 1041
mp 3420 9680 3476
mp 9634 9660 9681
mp 9598 9632 9682
= 7146 3633
imp 105 9684
imp 3631 9685
= 9265 11
imp 281 9687
imp 3637 9688
all 9689
spec 3649 0 3650
spec 9690 2058 9691
spec 9686 2252 9692
mp 3629 9693 3829
mp 2368 9694 2836
subst 9595 9596 9477 9683 9695
mp 9570 9594 9696
+ 57 21
+ 57 345
= 9699 0
+ 2513 3505
+ 2512 3504
= 9702 2054
+ 2521 3509
= 9704 2063
+ 2526 3512
= 9706 2260
imp 9705 9707
imp 982 9708
+ 2533 3517
= 9710 8
+ 2538 3520
= 9712 998
imp 9711 9713
imp 982 9714
all 9715
+ 2546 3526
= 9717 8
+ 2551 3529
= 9719 372
imp 9718 9720
imp 1003 9721
all 9722
all 9723
spec 2570 3504 2571
spec 9724 1 9725
spec 9716 2054 9726
spec 9709 0 9727
mp 982 9728 1041
+ 2581 3558
= 9730 2132
imp 2580 9731
imp 793 9732
+ 2589 3565
= 9734 816
imp 2588 9735
imp 793 9736
all 9737
+ 2598 3573
= 9739 372
imp 2597 9740
imp 821 9741
all 9742
all 9743
spec 3285 2514 3286
spec 9744 57 9745
spec 9738 2053 9746
spec 9733 8 9747
mp 793 9748 876
mp 2578 9749 2652
mp 9703 9729 9750
= 9699 2659
imp 3632 9752
imp 2658 9753
+ 57 365
= 9755 11
imp 3638 9756
imp 1081 9757
all 9758
spec 1090 21 1091
spec 9759 2513 9760
spec 9754 3505 9761
mp 2656 9762 2697
mp 3628 9763 3977
subst 9700 9701 2249 9751 9764
spec 353 21 682
subst 9573 9698 2249 9765 9766
mp 9569 9697 9767
subst 9476 9478 2050 9568 9768
mp 9452 9475 9769
mp 3629 9770 3829
subst 9316 9317 9314 9451 9771
refl 9300
law 9773
subst 9315 9300 9314 9772 9774
+ 9314 3034
+ 9313 2251
= 9777 9313
+ 9324 2257
= 9779 9324
+ 9327 3040
= 9781 9327
imp 9780 9782
imp 881 9783
* 617 237
+ 9785 4976
+ 822 9786
+ 807 9787
+ 9788 2267
= 9789 8
+ 61 9788
+ 9791 3050
= 9792 816
imp 9790 9793
imp 881 9794
all 9795
* 617 362
+ 9797 4976
+ 836 9798
+ 822 9799
+ 9800 2279
= 9801 8
+ 61 9800
+ 9803 3062
= 9804 372
imp 9802 9805
imp 894 9806
all 9807
all 9808
* 617 539
+ 9810 4976
+ 2094 9811
+ 836 9812
+ 9813 113
= 9814 8
+ 61 9813
+ 9816 901
= 9817 372
imp 9815 9818
imp 894 9819
all 9820
all 9821
all 9822
spec 917 9313 929
spec 9823 2251 9824
spec 9809 57 9825
spec 9796 9313 9826
spec 9784 0 9827
mp 881 9828 935
+ 9312 2250
= 9830 9312
+ 9323 2256
= 9832 9323
+ 9356 2308
= 9834 9356
imp 9833 9835
imp 881 9836
+ 9787 2266
= 9838 8
+ 61 9787
+ 9840 2315
= 9841 816
imp 9839 9842
imp 881 9843
all 9844
+ 9799 2278
= 9846 8
+ 61 9799
+ 9848 2323
= 9849 372
imp 9847 9850
imp 894 9851
all 9852
all 9853
+ 9812 113
= 9855 8
+ 61 9812
+ 9857 901
= 9858 372
imp 9856 9859
imp 894 9860
all 9861
all 9862
all 9863
spec 917 9312 929
spec 9864 2250 9865
spec 9854 57 9866
spec 9845 9312 9867
spec 9837 8 9868
mp 881 9869 935
+ 9311 1167
= 9871 9311
+ 9322 1176
= 9873 9322
+ 9385 1762
= 9875 9385
imp 9874 9876
imp 881 9877
+ 9786 1600
= 9879 8
+ 61 9786
+ 9881 1769
= 9882 816
imp 9880 9883
imp 881 9884
all 9885
+ 9798 2277
= 9887 8
+ 61 9798
+ 9889 2350
= 9890 372
imp 9888 9891
imp 894 9892
all 9893
all 9894
+ 9811 113
= 9896 8
+ 61 9811
+ 9898 901
= 9899 372
imp 9897 9900
imp 894 9901
all 9902
all 9903
all 9904
spec 917 9311 929
spec 9905 1167 9906
spec 9895 57 9907
spec 9886 9311 9908
spec 9878 20 9909
mp 881 9910 935
+ 9411 1199
= 9912 9411
imp 5648 9913
imp 1322 9914
= 9912 9415
imp 5653 9916
imp 1322 9917
all 9918
= 1321 20
= 9912 372
imp 5653 9921
imp 9920 9922
all 9923
all 9924
+ 9411 901
= 9926 372
imp 5664 9927
imp 9920 9928
all 9929
all 9930
all 9931
+ 9410 128
+ 9933 901
= 9934 372
imp 366 9935
imp 9920 9936
all 9937
all 9938
all 9939
all 9940
+ 617 237
= 9942 20
+ 9933 370
= 9944 372
imp 366 9945
imp 9943 9946
all 9947
all 9948
all 9949
all 9950
all 9951
spec 381 617 682
spec 9952 1 9953
spec 9941 4976 9954
spec 9932 1 9955
spec 9925 617 9956
spec 9919 4976 9957
spec 9915 113 9958
mp 1322 9959 1352
mp 5648 9960 5678
mp 9872 9911 9961
mp 9831 9870 9962
mp 9778 9829 9963
= 9301 9314
+ 779 9324
= 9239 9966
+ 9966 0
= 9308 9968
imp 1830 9969
imp 9967 9970
= 9263 8
+ 9263 1
= 9973 11
imp 1830 9974
imp 9972 9975
all 9976
= 9286 8
+ 9286 20
= 9979 11
imp 281 9980
imp 9978 9981
all 9982
all 9983
spec 351 9301 682
spec 9984 1 9985
spec 9977 9314 9986
spec 9971 3034 9987
= 9239 0
+ 57 9247
+ 57 9238
= 9991 0
+ 9310 617
+ 794 9993
+ 779 9994
+ 61 9995
+ 2513 9996
+ 2512 9995
= 9998 9313
+ 9321 617
+ 807 10000
+ 794 10001
+ 2521 10002
= 10003 9324
+ 61 10002
+ 2526 10005
= 10006 9327
imp 10004 10007
imp 793 10008
+ 9785 617
+ 822 10010
+ 807 10011
+ 2533 10012
= 10013 8
+ 61 10012
+ 2538 10015
= 10016 816
imp 10014 10017
imp 793 10018
all 10019
+ 9797 617
+ 836 10021
+ 822 10022
+ 2546 10023
= 10024 8
+ 61 10023
+ 2551 10026
= 10027 372
imp 10025 10028
imp 821 10029
all 10030
all 10031
spec 3246 9995 3247
spec 10032 57 10033
spec 10020 9313 10034
spec 10009 0 10035
mp 793 10036 876
+ 2511 9994
= 10038 9312
+ 2520 10001
= 10040 9323
+ 61 10001
+ 2581 10042
= 10043 9356
imp 10041 10044
imp 793 10045
+ 2532 10011
= 10047 8
+ 61 10011
+ 2589 10049
= 10050 816
imp 10048 10051
imp 793 10052
all 10053
+ 2545 10022
= 10055 8
+ 61 10022
+ 2598 10057
= 10058 372
imp 10056 10059
imp 821 10060
all 10061
all 10062
spec 3285 9994 3286
spec 10063 57 10064
spec 10054 9312 10065
spec 10046 8 10066
mp 793 10067 876
+ 810 9993
= 10069 9311
+ 825 10000
= 10071 9322
+ 61 10000
+ 1007 10073
= 10074 9385
imp 10072 10075
imp 793 10076
+ 1016 10010
= 10078 8
+ 61 10010
+ 1019 10080
= 10081 816
imp 10079 10082
imp 793 10083
all 10084
+ 2091 10021
= 10086 8
+ 61 10021
+ 2630 10088
= 10089 372
imp 10087 10090
imp 821 10091
all 10092
all 10093
spec 2645 9993 2646
spec 10094 57 10095
spec 10085 9311 10096
spec 10077 20 10097
mp 793 10098 876
+ 1 617
= 10100 617
+ 9410 617
+ 883 10102
= 10103 9411
imp 5797 10104
imp 10101 10105
= 10103 9415
imp 5802 10107
imp 10101 10108
all 10109
= 10100 20
= 10103 372
imp 5802 10112
imp 10111 10113
all 10114
all 10115
+ 9410 113
+ 883 10117
= 10118 372
imp 900 10119
imp 10111 10120
all 10121
all 10122
all 10123
+ 849 10117
= 10125 372
imp 366 10126
imp 10111 10127
all 10128
all 10129
all 10130
all 10131
spec 868 617 869
spec 10132 57 10133
spec 10124 617 10134
spec 10116 617 10135
spec 10110 4976 10136
spec 10106 113 10137
spec 6 617 682
mp 10101 10138 10139
mp 5797 10140 5822
mp 10070 10099 10141
mp 10039 10068 10142
mp 9999 10037 10143
= 9247 9996
= 9238 0
= 9991 2659
imp 10146 10147
imp 2658 10148
= 9262 0
+ 57 9262
= 10151 11
imp 10150 10152
imp 1081 10153
all 10154
spec 1090 9247 1091
spec 10155 2513 10156
spec 10149 9996 10157
mp 2656 10158 2697
+ 54 9995
+ 10160 2252
+ 9995 2251
= 10162 9995
+ 10002 2257
= 10164 10002
+ 54 10002
+ 10166 2261
= 10167 10005
imp 10165 10168
imp 793 10169
+ 10012 2267
= 10171 8
+ 54 10012
+ 10173 2271
= 10174 816
imp 10172 10175
imp 793 10176
all 10177
+ 10023 2279
= 10179 8
+ 54 10023
+ 10181 2283
= 10182 372
imp 10180 10183
imp 821 10184
all 10185
all 10186
+ 9810 617
+ 2094 10188
+ 836 10189
+ 10190 113
= 10191 8
+ 54 10190
+ 10193 841
= 10194 372
imp 10192 10195
imp 821 10196
all 10197
all 10198
all 10199
spec 857 9995 870
spec 10200 2251 10201
spec 10187 57 10202
spec 10178 9995 10203
spec 10170 0 10204
mp 793 10205 876
+ 9994 2250
= 10207 9994
+ 10001 2256
= 10209 10001
+ 10042 2308
= 10211 10042
imp 10210 10212
imp 881 10213
+ 10011 2266
= 10215 8
+ 10049 2315
= 10217 816
imp 10216 10218
imp 881 10219
all 10220
+ 10022 2278
= 10222 8
+ 10057 2323
= 10224 372
imp 10223 10225
imp 894 10226
all 10227
all 10228
+ 10189 113
= 10230 8
+ 61 10189
+ 10232 901
= 10233 372
imp 10231 10234
imp 894 10235
all 10236
all 10237
all 10238
spec 917 9994 929
spec 10239 2250 10240
spec 10229 57 10241
spec 10221 9994 10242
spec 10214 8 10243
mp 881 10244 935
+ 9993 1167
= 10246 9993
+ 10000 1176
= 10248 10000
+ 10073 1762
= 10250 10073
imp 10249 10251
imp 881 10252
+ 10010 1600
= 10254 8
+ 10080 1769
= 10256 816
imp 10255 10257
imp 881 10258
all 10259
+ 10021 2277
= 10261 8
+ 10088 2350
= 10263 372
imp 10262 10264
imp 894 10265
all 10266
all 10267
+ 10188 113
= 10269 8
+ 61 10188
+ 10271 901
= 10272 372
imp 10270 10273
imp 894 10274
all 10275
all 10276
all 10277
spec 917 9993 929
spec 10278 1167 10279
spec 10268 57 10280
spec 10260 9993 10281
spec 10253 20 10282
mp 881 10283 935
+ 10102 1199
= 10285 10102
imp 1322 10286
imp 1322 10287
= 10285 9415
imp 1327 10289
imp 1322 10290
all 10291
= 10285 372
imp 1327 10293
imp 9920 10294
all 10295
all 10296
+ 10102 901
= 10298 372
imp 1338 10299
imp 9920 10300
all 10301
all 10302
all 10303
spec 9941 617 9954
spec 10304 1 10305
spec 10297 617 10306
spec 10292 617 10307
spec 10288 113 10308
mp 1322 10309 1352
mp 1322 10310 1352
mp 10247 10284 10311
mp 10208 10245 10312
mp 10163 10206 10313
= 9246 10160
+ 786 10002
= 9237 10316
+ 10316 0
= 9238 10318
imp 105 10319
imp 10317 10320
= 9261 8
= 9262 11
imp 281 10323
imp 10322 10324
all 10325
= 9284 8
+ 9284 20
= 10328 11
imp 281 10329
imp 10327 10330
all 10331
all 10332
spec 351 9246 682
spec 10333 0 10334
spec 10326 10160 10335
spec 10321 2252 10336
= 9237 0
+ 355 9993
+ 786 10339
+ 54 10340
+ 3505 10341
+ 3504 10340
= 10343 9995
+ 809 10000
+ 355 10345
+ 3509 10346
= 10347 10002
+ 54 10346
+ 3512 10349
= 10350 10166
imp 10348 10351
imp 982 10352
+ 824 10010
+ 809 10354
+ 3517 10355
= 10356 8
+ 54 10355
+ 3520 10358
= 10359 998
imp 10357 10360
imp 982 10361
all 10362
+ 1015 10021
+ 824 10364
+ 3526 10365
= 10366 8
+ 54 10365
+ 3529 10368
= 10369 372
imp 10367 10370
imp 1003 10371
all 10372
all 10373
+ 836 3856
+ 10375 113
= 10376 8
+ 54 10375
+ 10378 901
= 10379 372
imp 10377 10380
imp 1003 10381
all 10382
all 10383
all 10384
spec 1034 3504 1035
spec 10385 10340 10386
spec 10374 1 10387
spec 10363 9995 10388
spec 10353 0 10389
mp 982 10390 1041
+ 2514 10339
= 10392 9994
+ 2522 10345
= 10394 10001
+ 54 10345
+ 3558 10396
= 10397 10042
imp 10395 10398
imp 881 10399
+ 2534 10354
= 10401 8
+ 54 10354
+ 3565 10403
= 10404 816
imp 10402 10405
imp 881 10406
all 10407
+ 2547 10364
= 10409 8
+ 54 10364
+ 3573 10411
= 10412 372
imp 10410 10413
imp 894 10414
all 10415
all 10416
+ 61 3856
+ 10418 901
= 10419 372
imp 3898 10420
imp 894 10421
all 10422
all 10423
all 10424
spec 917 2514 929
spec 10425 10339 10426
spec 10417 57 10427
spec 10408 9994 10428
spec 10400 8 10429
mp 881 10430 935
+ 1167 9993
= 10432 9993
+ 1176 10000
= 10434 10000
+ 54 10000
+ 1179 10436
= 10437 10073
imp 10435 10438
imp 881 10439
+ 1600 10010
= 10441 8
+ 54 10010
+ 1603 10443
= 10444 816
imp 10442 10445
imp 881 10446
all 10447
+ 2277 10021
= 10449 8
+ 54 10021
+ 2631 10451
= 10452 372
imp 10450 10453
imp 894 10454
all 10455
all 10456
spec 3943 9993 3944
spec 10457 57 10458
spec 10448 9993 10459
spec 10440 20 10460
mp 881 10461 935
+ 1199 10102
= 10463 10102
imp 10101 10464
imp 10101 10465
= 10100 8
= 10463 9415
imp 10467 10468
imp 10101 10469
all 10470
= 10463 372
imp 10467 10472
imp 10111 10473
all 10474
all 10475
+ 1199 10117
= 10477 372
imp 1631 10478
imp 10111 10479
all 10480
all 10481
all 10482
spec 10132 1 10133
spec 10483 617 10484
spec 10476 617 10485
spec 10471 617 10486
spec 10466 113 10487
mp 10101 10488 10139
mp 10101 10489 10139
mp 10433 10462 10490
mp 10393 10431 10491
mp 10344 10391 10492
= 9245 10341
+ 786 3509
= 345 10495
= 9217 0
+ 10495 0
= 9237 10498
imp 10497 10499
imp 10496 10500
= 9260 0
= 9261 11
imp 10502 10503
imp 366 10504
all 10505
= 600 8
+ 600 20
= 10508 11
imp 281 10509
imp 10507 10510
all 10511
all 10512
spec 351 21 682
spec 10513 9245 10514
spec 10506 3505 10515
spec 10501 10341 10516
mp 3628 10517 3977
+ 2058 2058
+ 2057 2057
= 10520 10340
+ 2065 2065
= 10522 10346
+ 2071 2071
= 10524 10349
imp 10523 10525
imp 982 10526
+ 2080 2080
= 10528 8
+ 2084 2084
= 10530 998
imp 10529 10531
imp 982 10532
all 10533
+ 2097 2097
= 10535 8
+ 2101 2101
= 10537 372
imp 10536 10538
imp 1003 10539
all 10540
all 10541
spec 3547 2057 3548
spec 10542 1 10543
spec 10534 10340 10544
spec 10527 0 10545
mp 982 10546 1041
+ 2056 2056
= 10548 10339
+ 2064 2064
= 10550 10345
+ 2133 2133
= 10552 10396
imp 10551 10553
imp 982 10554
+ 2079 2079
= 10556 8
+ 2142 2142
= 10558 998
imp 10557 10559
imp 982 10560
all 10561
+ 2096 2096
= 10563 8
+ 2151 2151
= 10565 372
imp 10564 10566
imp 1003 10567
all 10568
all 10569
spec 6164 2056 6165
spec 10570 1 10571
spec 10562 10339 10572
spec 10555 8 10573
mp 982 10574 1041
+ 808 808
= 10576 9993
+ 823 823
= 10578 10000
+ 828 828
= 10580 10436
imp 10579 10581
imp 982 10582
+ 837 837
= 10584 8
+ 840 840
= 10586 998
imp 10585 10587
imp 982 10588
all 10589
+ 2095 2095
= 10591 8
+ 2191 2191
= 10593 372
imp 10592 10594
imp 1003 10595
all 10596
all 10597
spec 6192 808 6193
spec 10598 1 10599
spec 10590 9993 10600
spec 10583 20 10601
mp 982 10602 1041
+ 882 882
= 10604 10102
imp 879 10605
imp 879 10606
= 10604 9415
imp 889 10608
imp 879 10609
all 10610
= 10604 372
imp 889 10612
imp 9420 10613
all 10614
all 10615
+ 882 841
= 10617 372
imp 900 10618
imp 9420 10619
all 10620
all 10621
all 10622
spec 9440 57 9441
spec 10623 57 10624
spec 10616 617 10625
spec 10611 617 10626
spec 10607 113 10627
mp 879 10628 945
mp 879 10629 945
mp 10577 10603 10630
mp 10549 10575 10631
mp 10521 10547 10632
= 9217 3633
imp 3654 10634
imp 3631 10635
= 9260 11
imp 5184 10637
imp 3637 10638
all 10639
spec 3649 1981 3650
spec 10640 2058 10641
spec 10636 2058 10642
mp 3629 10643 3829
mp 3629 10644 3829
subst 10497 10519 10341 10633 10645
mp 10494 10518 10646
subst 10338 10342 10160 10493 10647
mp 10315 10337 10648
mp 2368 10649 2836
subst 10146 10161 9996 10314 10650
mp 10145 10159 10651
subst 9992 9997 9314 10144 10652
spec 353 9247 682
subst 9989 9990 9314 10653 10654
mp 9965 9988 10655
mp 3175 10656 4004
subst 9309 9776 9314 9964 10657
subst 9309 9314 9300 9775 10658
mp 9306 9307 10659
intro 10660
mp 9259 9304 10661
+ 9249 0
= 10663 9237
imp 10664 95
all 10665
imp 10666 95
+ 9266 0
= 10668 9261
imp 10669 95
all 10670
imp 10671 95
+ 9261 8
= 9272 10673
imp 10674 95
all 10675
imp 10676 95
imp 4893 10677
imp 10672 10678
+ 9464 0
= 10680 9284
imp 10681 95
all 10682
imp 10683 95
+ 9466 0
+ 9284 8
= 10685 10686
imp 10687 95
all 10688
imp 10689 95
imp 109 10690
imp 10684 10691
all 10692
+ 4633 128
+ 10694 626
+ 10695 0
= 10696 113
imp 10697 95
all 10698
imp 10699 95
+ 10695 20
+ 10701 0
= 10702 136
imp 10703 95
all 10704
imp 10705 95
imp 109 10706
imp 10700 10707
all 10708
all 10709
spec 145 9299 682
spec 10710 9246 10711
spec 10693 1981 10712
spec 10679 0 10713
+ 7146 0
= 10715 345
imp 10716 95
all 10717
imp 10718 95
+ 9265 0
= 10720 365
imp 10721 95
all 10722
imp 10723 95
+ 365 8
= 10668 10725
imp 10726 95
all 10727
imp 10728 95
imp 9082 10729
imp 10724 10730
+ 9462 0
= 10732 600
imp 10733 95
all 10734
imp 10735 95
+ 9585 0
+ 600 8
= 10737 10738
imp 10739 95
all 10740
imp 10741 95
imp 109 10742
imp 10736 10743
all 10744
+ 10694 0
= 10746 113
imp 10747 95
all 10748
imp 10749 95
+ 10694 20
+ 10751 0
= 10752 136
imp 10753 95
all 10754
imp 10755 95
imp 109 10756
imp 10750 10757
all 10758
all 10759
spec 145 6572 682
spec 10760 21 10761
spec 10745 4845 10762
spec 10731 9245 10763
= 10720 8
imp 10765 95
all 10766
imp 10767 95
imp 9595 10768
spec 111 6572 682
spec 10769 21 10770
mp 9216 10771 682
mp 10719 10764 10772
mp 9221 10773 682
mp 10667 10714 10774
mp 9234 10775 682
mp 9255 10662 10776
mp 9244 9248 10777
intro 10778
mp 9235 9236 10779
intro 10780
intro 10781
gen 10782
gen 10783
gen 10784
gen 10785
spec 9230 558 10786
spec 9215 237 10787
spec 9200 128 10788
spec 9188 0 10789
mp 601 10790 682
mp 631 10791 682
mp 9043 682 10792
* 578 57
+ 10794 0
= 10795 600
spec 9046 57 682
* 534 57
+ 10798 0
= 10799 363
imp 595 10800
* 4818 57
+ 10802 0
= 10803 1922
imp 9189 10804
all 10805
* 4839 57
+ 10807 0
= 10808 21
imp 9202 10809
all 10810
all 10811
* 1981 57
+ 10813 0
= 10814 21
imp 9216 10815
all 10816
all 10817
all 10818
* 1972 57
+ 10820 8
= 1868 10821
imp 10822 95
all 10823
imp 10824 95
+ 10821 0
= 10826 345
imp 10827 95
all 10828
imp 10829 95
* 1997 57
+ 10831 20
+ 10832 0
= 10833 8
imp 10834 95
all 10835
imp 10836 95
= 11 10832
imp 10838 95
all 10839
imp 10840 95
= 10821 0
imp 10841 10842
imp 10837 10843
spec 206 10814 682
spec 10844 21 10845
= 9071 10821
imp 10847 95
all 10848
imp 10849 95
imp 10850 95
spec 9088 10814 9089
+ 345 10821
s 10853
+ 10854 0
= 10855 10853
imp 10856 95
all 10857
imp 10858 95
+ 21 10814
spec 173 10860 682
= 10663 10853
imp 10862 95
all 10863
imp 10864 95
= 10855 9249
imp 10866 95
all 10867
imp 10868 95
+ 365 10832
s 10870
+ 10871 0
= 10872 9266
imp 10873 95
all 10874
imp 10875 95
= 10668 8
imp 10877 95
all 10878
imp 10879 95
= 10872 8
imp 10881 95
all 10882
imp 10883 95
imp 10880 10884
imp 10876 10885
* 2020 57
+ 10887 113
+ 600 10888
s 10889
+ 10890 0
= 10891 20
imp 10892 95
all 10893
imp 10894 95
= 10891 8
imp 10896 95
all 10897
imp 10898 95
imp 109 10899
imp 10895 10900
all 10901
s 10860
spec 126 10903 682
spec 10902 9299 10904
spec 10886 10860 10905
+ 10903 1
= 10907 9299
spec 10867 1 682
+ 10854 1
= 10910 0
= 0 9249
refl 9299
law 10913
subst 10912 9299 2050 9769 10914
= 10903 2050
= 10854 3177
= 10910 3179
imp 1830 10918
imp 10917 10919
= 10871 8
+ 10871 1
= 10922 11
imp 1830 10923
imp 10921 10924
all 10925
= 10890 8
+ 10890 20
= 10928 11
imp 281 10929
imp 10927 10930
all 10931
all 10932
spec 351 10903 682
spec 10933 1 10934
spec 10926 2050 10935
spec 10920 3034 10936
= 10854 0
+ 57 10860
+ 57 10853
= 10940 0
= 10860 3206
= 10853 0
= 10940 2659
imp 10943 10944
imp 2658 10945
= 10870 0
+ 57 10870
= 10948 11
imp 10947 10949
imp 1081 10950
all 10951
spec 1090 10860 1091
spec 10952 2513 10953
spec 10946 3206 10954
mp 2656 10955 2697
+ 3505 9477
+ 3504 2057
= 10958 3205
+ 3509 2065
= 10960 3211
+ 3512 9483
= 10962 3214
imp 10961 10963
imp 793 10964
+ 3517 2080
= 10966 8
+ 3520 9490
= 10968 816
imp 10967 10969
imp 793 10970
all 10971
+ 3526 2097
= 10973 8
+ 3529 9498
= 10975 372
imp 10974 10976
imp 821 10977
all 10978
all 10979
+ 10378 841
= 10981 372
imp 10377 10982
imp 821 10983
all 10984
all 10985
all 10986
spec 857 3504 870
spec 10987 2057 10988
spec 10980 57 10989
spec 10972 3205 10990
spec 10965 0 10991
mp 793 10992 876
+ 2514 2056
= 10994 3204
+ 2522 2064
= 10996 3210
+ 3558 2133
= 10998 3257
imp 10997 10999
imp 881 11000
+ 2534 2079
= 11002 8
+ 3565 2142
= 11004 816
imp 11003 11005
imp 881 11006
all 11007
+ 2547 2096
= 11009 8
+ 3573 2151
= 11011 372
imp 11010 11012
imp 894 11013
all 11014
all 11015
spec 10425 2056 10426
spec 11016 57 11017
spec 11008 3204 11018
spec 11001 8 11019
mp 881 11020 935
= 1585 808
= 1592 823
= 1594 3292
imp 11023 11024
imp 881 11025
+ 1600 837
= 11027 8
+ 1603 840
= 11029 816
imp 11028 11030
imp 881 11031
all 11032
+ 2277 2095
= 11034 8
+ 2631 2191
= 11036 372
imp 11035 11037
imp 894 11038
all 11039
all 11040
spec 3943 808 3944
spec 11041 57 11042
spec 11033 808 11043
spec 11026 20 11044
mp 881 11045 935
spec 1620 113 1642
mp 793 11047 876
mp 793 11048 876
mp 11022 11046 11049
mp 10995 11021 11050
mp 10959 10993 11051
= 10814 9477
= 10853 10498
imp 10842 11054
imp 10496 11055
= 10832 0
= 10870 11
imp 11057 11058
imp 366 11059
all 11060
spec 10513 10814 10514
spec 11061 3505 11062
spec 11056 9477 11063
mp 3628 11064 3977
= 10813 2058
= 10820 3630
= 10821 3633
imp 105 11068
imp 11067 11069
= 10831 8
= 10832 11
imp 281 11072
imp 11071 11073
all 11074
= 10887 8
+ 10887 20
= 11077 11
imp 281 11078
imp 11076 11079
all 11080
all 11081
spec 351 10813 682
spec 11082 0 11083
spec 11075 2058 11084
spec 11070 2252 11085
= 10820 0
* 57 1981
* 57 1972
= 11089 0
* 57 2058
* 57 2057
= 11092 2057
* 57 1
= 11094 1
* 57 2065
= 11096 2065
* 57 2071
= 11098 2071
imp 11097 11099
imp 11095 11100
* 57 2080
= 11102 8
* 57 2084
= 11104 998
imp 11103 11105
imp 11095 11106
all 11107
= 11094 20
* 57 2097
= 11110 8
* 57 2101
= 11112 372
imp 11111 11113
imp 11109 11114
all 11115
all 11116
= 807 8
* 57 901
= 11119 372
imp 11118 11120
imp 11109 11121
all 11122
all 11123
all 11124
= 822 20
* 57 396
= 11127 372
imp 11118 11128
imp 11126 11129
all 11130
all 11131
all 11132
all 11133
spec 405 57 682
spec 11134 1 11135
spec 11125 2057 11136
spec 11117 1 11137
spec 11108 2057 11138
spec 11101 0 11139
spec 52 57 682
mp 11095 11140 11141
* 57 2056
= 11143 2056
* 57 2064
= 11145 2064
* 57 2133
= 11147 2133
imp 11146 11148
imp 11095 11149
* 57 2079
= 11151 8
* 57 2142
= 11153 998
imp 11152 11154
imp 11095 11155
all 11156
* 57 2096
= 11158 8
* 57 2151
= 11160 372
imp 11159 11161
imp 11109 11162
all 11163
all 11164
spec 11125 2056 11136
spec 11165 1 11166
spec 11157 2056 11167
spec 11150 8 11168
mp 11095 11169 11141
* 57 808
= 11171 808
* 57 823
= 11173 823
* 57 828
= 11175 828
imp 11174 11176
imp 11095 11177
* 57 837
= 11179 8
* 57 840
= 11181 998
imp 11180 11182
imp 11095 11183
all 11184
* 57 2095
= 11186 8
* 57 2191
= 11188 372
imp 11187 11189
imp 11109 11190
all 11191
all 11192
spec 11125 808 11136
spec 11193 1 11194
spec 11185 808 11195
spec 11178 20 11196
mp 11095 11197 11141
* 57 57
= 11199 57
* 57 882
= 11201 882
imp 11200 11202
imp 11200 11203
= 11199 8
= 11201 816
imp 11205 11206
imp 11200 11207
all 11208
= 11199 20
= 11201 372
imp 11205 11211
imp 11210 11212
all 11213
all 11214
* 57 841
= 11216 372
imp 11118 11217
imp 11210 11218
all 11219
all 11220
all 11221
spec 11134 57 11135
spec 11222 57 11223
spec 11215 57 11224
spec 11209 57 11225
spec 11204 113 11226
spec 59 57 682
mp 11200 11227 11228
mp 11200 11229 11228
mp 11172 11198 11230
mp 11144 11170 11231
mp 11093 11142 11232
= 11089 61
imp 3654 11234
imp 1103 11235
* 57 1997
= 11237 65
imp 5184 11238
imp 1081 11239
all 11240
= 794 65
imp 281 11242
imp 1081 11243
all 11244
all 11245
spec 389 57 682
spec 11246 1981 11247
spec 11241 57 11248
spec 11236 2058 11249
mp 1103 11250 1114
mp 3629 11251 3829
subst 11090 11091 2058 11233 11252
* 1972 0
* 0 1972
= 11254 11255
spec 72 1981 682
spec 11256 57 11257
subst 11087 11088 2058 11253 11258
mp 11066 11086 11259
mp 2368 11260 2836
subst 10842 9596 9477 9683 11261
mp 11053 11065 11262
subst 10943 10957 3206 11052 11263
mp 10942 10956 11264
subst 10941 3207 2050 3317 11265
spec 353 10860 682
subst 10938 10939 2050 11266 11267
mp 10916 10937 11268
mp 3175 11269 4004
subst 10911 3035 2050 3174 11270
subst 10911 2050 9299 10915 11271
mp 10908 10909 11272
intro 11273
mp 10869 10906 11274
spec 10731 10814 10763
mp 10719 11276 10772
mp 10850 11277 682
mp 10865 11275 11278
mp 10859 10861 11279
intro 11280
mp 10851 10852 11281
mp 10830 10846 11282
s 10821
+ 11284 0
= 11285 345
imp 11286 95
all 11287
imp 11288 95
imp 11289 95
s 10832
+ 11291 0
= 11292 8
imp 11293 95
all 11294
imp 11295 95
imp 11296 95
imp 11297 10841
spec 343 10814 682
spec 11298 21 11299
+ 7146 345
s 11301
+ 11302 0
= 11303 11301
imp 11304 95
all 11305
imp 11306 95
+ 6572 21
spec 173 11308 682
+ 345 11284
+ 11310 0
= 11311 11301
imp 11312 95
all 11313
imp 11314 95
= 11303 11310
imp 11316 95
all 11317
imp 11318 95
+ 9265 365
s 11320
+ 11321 0
+ 365 11291
= 11322 11323
imp 11324 95
all 11325
imp 11326 95
+ 11323 0
= 11328 8
imp 11329 95
all 11330
imp 11331 95
= 11322 8
imp 11333 95
all 11334
imp 11335 95
imp 11332 11336
imp 11327 11337
+ 9462 600
s 11339
+ 11340 0
= 11341 20
imp 11342 95
all 11343
imp 11344 95
= 11341 8
imp 11346 95
all 11347
imp 11348 95
imp 109 11349
imp 11345 11350
all 11351
s 10814
+ 21 11353
s 11308
spec 126 11355 682
spec 11352 11354 11356
spec 11338 11308 11357
+ 11355 1
= 11359 11354
spec 11317 1 682
+ 11302 1
= 11362 0
= 0 11310
= 11310 0
+ 61 5955
+ 3505 11366
+ 3504 5955
= 11368 2049
+ 3509 5961
= 11370 2068
+ 61 5961
+ 3512 11372
= 11373 2073
imp 11371 11374
imp 793 11375
+ 3517 5970
= 11377 8
+ 61 5970
+ 3520 11379
= 11380 816
imp 11378 11381
imp 793 11382
all 11383
+ 3526 5980
= 11385 8
+ 61 5980
+ 3529 11387
= 11388 372
imp 11386 11389
imp 821 11390
all 11391
all 11392
spec 10987 5955 10988
spec 11393 57 11394
spec 11384 2049 11395
spec 11376 0 11396
mp 793 11397 876
+ 2514 5954
= 11399 2048
+ 2522 5960
= 11401 2067
+ 3558 6012
= 11403 2135
imp 11402 11404
imp 881 11405
+ 2534 5969
= 11407 8
+ 3565 6019
= 11409 816
imp 11408 11410
imp 881 11411
all 11412
+ 2547 5979
= 11414 8
+ 3573 6027
= 11416 372
imp 11415 11417
imp 894 11418
all 11419
all 11420
spec 10425 5954 10426
spec 11421 57 11422
spec 11413 2048 11423
spec 11406 8 11424
mp 881 11425 935
+ 1167 1285
= 11427 1285
+ 1176 1294
= 11429 1294
+ 1179 1297
= 11431 2177
imp 11430 11432
imp 881 11433
+ 1600 1304
= 11435 8
+ 1603 1307
= 11437 816
imp 11436 11438
imp 881 11439
all 11440
+ 2277 3056
= 11442 8
+ 2631 6058
= 11444 372
imp 11443 11445
imp 894 11446
all 11447
all 11448
spec 3943 1285 3944
spec 11449 57 11450
spec 11441 1285 11451
spec 11434 20 11452
mp 881 11453 935
+ 1199 885
= 11455 885
imp 10101 11456
imp 793 11457
= 11455 816
imp 10467 11459
imp 793 11460
all 11461
= 11455 372
imp 10467 11463
imp 821 11464
all 11465
all 11466
spec 1638 617 1639
spec 11467 57 11468
spec 11462 617 11469
spec 11458 113 11470
mp 793 11471 876
mp 10101 11472 10139
mp 11428 11454 11473
mp 11400 11426 11474
mp 11369 11398 11475
= 11353 11366
= 11284 0
= 11310 10498
imp 11478 11479
imp 10496 11480
= 11291 0
= 11323 11
imp 11482 11483
imp 366 11484
all 11485
spec 10513 11353 10514
spec 11486 3505 11487
spec 11481 11366 11488
mp 3628 11489 3977
+ 57 10814
+ 57 10821
= 11492 0
+ 2513 9477
+ 2526 9483
= 11495 11372
imp 7488 11496
imp 793 11497
+ 2538 9490
= 11499 816
imp 7494 11500
imp 793 11501
all 11502
+ 2551 9498
= 11504 372
imp 7501 11505
imp 821 11506
all 11507
all 11508
spec 3246 2057 3247
spec 11509 57 11510
spec 11503 5955 11511
spec 11498 0 11512
mp 793 11513 876
mp 7486 11514 7561
= 11492 2659
imp 10842 11516
imp 2658 11517
+ 57 10832
= 11519 11
imp 11057 11520
imp 1081 11521
all 11522
spec 1090 10814 1091
spec 11523 2513 11524
spec 11518 9477 11525
mp 2656 11526 2697
mp 11053 11527 11262
subst 11493 11494 11366 11515 11528
spec 353 10814 682
subst 11478 11491 11366 11529 11530
mp 11477 11490 11531
subst 11365 11367 2050 11476 11532
refl 11354
law 11534
subst 11364 11354 2050 11533 11535
= 11355 2050
= 11302 3177
= 11362 3179
imp 1830 11539
imp 11538 11540
= 11321 8
+ 11321 1
= 11543 11
imp 1830 11544
imp 11542 11545
all 11546
= 11340 8
+ 11340 20
= 11549 11
imp 281 11550
imp 11548 11551
all 11552
all 11553
spec 351 11355 682
spec 11554 1 11555
spec 11547 2050 11556
spec 11541 3034 11557
= 11302 0
+ 57 11308
+ 57 11301
= 11561 0
= 11308 3206
= 11301 0
= 11561 2659
imp 11564 11565
imp 2658 11566
= 11320 0
+ 57 11320
= 11569 11
imp 11568 11570
imp 1081 11571
all 11572
spec 1090 11308 1091
spec 11573 2513 11574
spec 11567 3206 11575
mp 2656 11576 2697
+ 9477 3505
+ 9483 3512
= 11579 3214
imp 3511 11580
imp 881 11581
+ 9490 3520
= 11583 816
imp 3519 11584
imp 881 11585
all 11586
+ 9498 3529
= 11588 372
imp 3528 11589
imp 894 11590
all 11591
all 11592
spec 9512 3504 9513
spec 11593 57 11594
spec 11587 3205 11595
spec 11582 0 11596
mp 881 11597 935
mp 3508 11598 3626
= 11301 9574
imp 3632 11600
imp 9572 11601
= 11320 11
imp 3638 11603
imp 9578 11604
all 11605
spec 9590 21 9591
spec 11606 9477 11607
spec 11602 3505 11608
mp 9570 11609 9696
mp 3628 11610 3977
subst 11564 11578 3206 11599 11611
mp 11563 11577 11612
subst 11562 3207 2050 3317 11613
spec 353 11308 682
subst 11559 11560 2050 11614 11615
mp 11537 11558 11616
mp 3175 11617 4004
subst 11363 3035 2050 3174 11618
subst 11363 2050 11354 11536 11619
mp 11360 11361 11620
intro 11621
mp 11319 11358 11622
= 1868 7146
imp 11624 95
all 11625
imp 11626 95
= 4668 9265
imp 11628 95
all 11629
imp 11630 95
+ 9265 8
= 11328 11632
imp 11633 95
all 11634
imp 11635 95
imp 11296 11636
imp 11631 11637
+ 600 0
= 11639 9462
imp 11640 95
all 11641
imp 11642 95
+ 10508 0
+ 9462 8
= 11644 11645
imp 11646 95
all 11647
imp 11648 95
imp 109 11649
imp 11643 11650
all 11651
= 603 113
imp 11653 95
all 11654
imp 11655 95
+ 363 20
+ 11657 0
= 11658 136
imp 11659 95
all 11660
imp 11661 95
imp 109 11662
imp 11656 11663
all 11664
all 11665
spec 145 21 682
spec 11666 6572 11667
spec 11652 11353 11668
spec 11638 21 11669
= 21 6572
spec 4783 6572 4784
= 0 7146
refl 6572
law 11674
subst 11673 6572 21 682 11675
mp 11671 11672 11676
mp 11627 11670 11677
mp 11289 11678 682
mp 11315 11623 11679
mp 11307 11309 11680
intro 11681
mp 11290 11300 11682
mp 10825 11283 11683
intro 11684
gen 11685
gen 11686
gen 11687
gen 11688
spec 10819 558 11689
spec 10812 237 11690
spec 10806 128 11691
spec 10801 0 11692
mp 601 11693 682
mp 10796 10797 11694
intro 11695
mp 9048 10793 11696
intro 11697
intro 11698
mp 9052 9179 11699
intro 11700
mp 9055 9057 11701
intro 11702
imp 8856 8847
imp 8875 8866
all 11705
spec 219 600 682
spec 11706 578 11707
spec 11704 0 11708
mp 8841 11709 682
mp 598 11710 682
mp 601 11703 11711
intro 11712
intro 11713
mp 634 9037 11714
intro 11715
imp 8342 1921
= 161 534
imp 11718 95
all 11719
imp 11720 95
+ 8345 20
= 11722 57
imp 11723 95
all 11724
imp 11725 95
imp 11726 95
imp 11721 11727
imp 11728 95
imp 538 11729
imp 11730 95
imp 11717 11731
imp 11732 95
spec 8606 8 8664
mp 8574 11734 682
= 6583 1
imp 11736 8592
all 11737
spec 205 57 1953
imp 8018 95
imp 11740 4826
spec 343 57 682
spec 11741 0 11742
imp 6710 6576
spec 111 6583 682
spec 11744 1 11745
mp 11736 11746 682
mp 8301 8324 11747
mp 8221 8222 11748
intro 11749
mp 11740 11743 11750
mp 4826 11739 11751
imp 1903 95
spec 342 57 715
mp 11753 11754 11750
mp 225 11752 11755
intro 11756
gen 11757
gen 11758
spec 11738 558 11759
spec 8593 8 11760
mp 8342 11761 682
intro 11762
mp 11717 682 11763
imp 587 6547
= 6594 57
imp 11766 6558
all 11767
= 6566 8
imp 11769 95
all 11770
imp 11771 95
imp 11772 95
spec 6582 0 6584
= 774 724
imp 11775 95
all 11776
imp 11777 95
spec 173 221 682
+ 6586 6554
+ 11780 0
= 11781 724
imp 11782 95
all 11783
imp 11784 95
= 774 11780
imp 11786 95
all 11787
imp 11788 95
+ 6608 1981
= 719 11790
imp 11791 95
all 11792
imp 11793 95
+ 11790 0
= 11795 8
imp 11796 95
all 11797
imp 11798 95
= 719 8
imp 11800 95
all 11801
imp 11802 95
imp 11799 11803
imp 11794 11804
= 738 20
imp 11806 95
all 11807
imp 11808 95
imp 109 752
imp 11809 11810
all 11811
+ 6594 6583
s 221
spec 126 11814 682
spec 11812 11813 11815
spec 11805 221 11816
* 617 8
+ 11814 11818
= 11819 11813
spec 11787 11818 682
* 617 20
+ 770 11822
= 11823 0
+ 11818 617
+ 61 11825
= 0 11780
= 11780 0
+ 1572 785
+ 784 784
= 11830 11825
+ 795 795
+ 11822 617
= 11832 11833
+ 1581 800
+ 61 11833
= 11835 11836
imp 11834 11837
imp 881 11838
= 10576 8
+ 6967 813
= 11841 816
imp 11840 11842
imp 881 11843
all 11844
= 10578 8
+ 3292 828
= 11847 372
imp 11846 11848
imp 894 11849
all 11850
all 11851
spec 6984 784 6985
spec 11852 57 11853
spec 11845 11825 11854
spec 11839 0 11855
mp 881 11856 935
spec 10607 8 10627
mp 879 11858 945
mp 879 11859 945
mp 11831 11857 11860
= 11780 6995
imp 6710 11862
imp 6994 11863
= 11790 11
imp 6716 11865
imp 6999 11866
all 11867
spec 7010 6583 7011
spec 11868 1572 11869
spec 11864 785 11870
mp 6992 11871 7068
mp 6706 11872 6841
subst 11828 11829 11826 11861 11873
refl 11813
law 11875
subst 11827 11813 11826 11874 11876
+ 11818 1
+ 54 11878
+ 6660 11879
+ 6659 11878
= 11881 11825
+ 11822 1
+ 6664 11883
= 11884 11833
+ 54 11883
+ 6668 11886
= 11887 11836
imp 11885 11888
imp 881 11889
+ 9310 1
+ 4983 11891
= 11892 8
+ 54 11891
+ 6675 11894
= 11895 816
imp 11893 11896
imp 881 11897
all 11898
+ 9321 1
+ 4990 11900
= 11901 8
+ 54 11900
+ 5093 11903
= 11904 372
imp 11902 11905
imp 894 11906
all 11907
all 11908
spec 6695 11878 6696
spec 11909 57 11910
spec 11899 11825 11911
spec 11890 0 11912
mp 881 11913 935
+ 9410 1
+ 5134 11915
= 11916 10102
imp 1322 11917
imp 10101 11918
= 11916 9415
imp 1327 11920
imp 10101 11921
all 11922
= 11916 372
imp 1327 11924
imp 10111 11925
all 11926
all 11927
+ 5134 10117
= 11929 372
imp 1338 11930
imp 10111 11931
all 11932
all 11933
all 11934
spec 10132 617 10133
spec 11935 1 11936
spec 11928 617 11937
spec 11923 617 11938
spec 11919 8 11939
mp 10101 11940 10139
mp 1322 11941 1352
mp 11882 11914 11942
= 11818 11879
= 11814 6660
= 770 6708
= 11822 0
= 11823 6711
imp 11947 11948
imp 11946 11949
= 718 8
= 9310 0
+ 718 9310
= 11953 11
imp 11952 11954
imp 11951 11955
all 11956
all 1367
spec 351 11814 682
spec 11958 11818 11959
spec 11957 6660 11960
spec 11950 11879 11961
= 770 0
+ 57 221
= 1380 0
+ 975 788
+ 986 801
= 11967 6668
imp 6738 11968
imp 793 11969
+ 995 814
= 11971 816
imp 6743 11972
imp 793 11973
all 11974
+ 1007 829
= 11976 372
imp 6749 11977
imp 821 11978
all 11979
all 11980
spec 1192 787 1193
spec 11981 57 11982
spec 11975 6659 11983
spec 11970 0 11984
mp 793 11985 876
mp 6736 11986 6762
= 221 788
= 1380 1077
imp 1153 11989
imp 1076 11990
= 1381 11
imp 974 11992
imp 1081 11993
all 11994
spec 1090 221 1091
spec 11995 975 11996
spec 11991 788 11997
mp 1074 11998 1116
mp 11988 11999 1266
subst 11965 11966 6660 11987 12000
spec 353 221 682
subst 11963 11964 6660 12001 12002
mp 11945 11962 12003
* 617 977
* 617 976
= 12006 11878
* 617 1
= 12008 1
* 617 983
= 12010 11883
* 617 987
= 12012 11886
imp 12011 12013
imp 12009 12014
* 617 992
= 12016 8
* 617 996
= 12018 998
imp 12017 12019
imp 12009 12020
all 12021
= 12008 20
* 617 1004
= 12024 8
* 617 1008
= 12026 372
imp 12025 12027
imp 12023 12028
all 12029
all 12030
= 9310 8
* 617 901
= 12033 372
imp 12032 12034
imp 12023 12035
all 12036
all 12037
all 12038
= 9321 20
* 617 396
= 12041 372
imp 12032 12042
imp 12040 12043
all 12044
all 12045
all 12046
all 12047
spec 405 617 682
spec 12048 1 12049
spec 12039 976 12050
spec 12031 1 12051
spec 12022 11878 12052
spec 12015 0 12053
spec 52 617 682
mp 12009 12054 12055
* 617 57
= 12057 617
* 617 1043
= 12059 11915
imp 12009 12060
imp 12058 12061
= 12008 8
= 12059 9415
imp 12063 12064
imp 12058 12065
all 12066
= 12057 20
= 12059 372
imp 12063 12069
imp 12068 12070
all 12071
all 12072
* 617 841
= 12074 372
imp 12032 12075
imp 12068 12076
all 12077
all 12078
all 12079
spec 12048 57 12049
spec 12080 1 12081
spec 12073 617 12082
spec 12067 1 12083
spec 12062 8 12084
spec 59 617 682
mp 12058 12085 12086
mp 12009 12087 12055
mp 12007 12056 12088
= 617 617
= 11822 9410
imp 281 12091
imp 12090 12092
= 9310 65
imp 632 12094
imp 8129 12095
all 12096
= 11822 65
imp 281 12098
imp 8129 12099
all 12100
all 12101
spec 389 617 682
spec 12102 8 12103
spec 12097 617 12104
spec 12093 977 12105
refl 617
law 12107
mp 12090 12106 12108
mp 1073 12109 1147
subst 11947 12005 11879 12089 12110
mp 11944 12004 12111
subst 11824 11880 11826 11943 12112
subst 11824 11826 11813 11877 12113
mp 11820 11821 12114
intro 12115
mp 11789 11817 12116
+ 6586 0
= 12118 57
imp 12119 95
all 12120
imp 12121 95
+ 6608 0
= 12123 57
imp 12124 95
all 12125
imp 12126 95
= 11795 724
imp 12128 95
all 12129
imp 12130 95
imp 6576 12131
imp 12127 12132
+ 6629 0
= 12134 57
imp 12135 95
all 12136
imp 12137 95
+ 7005 0
= 12139 724
imp 12140 95
all 12141
imp 12142 95
imp 109 12143
imp 12138 12144
all 12145
+ 7281 0
= 12147 113
imp 12148 95
all 12149
imp 12150 95
+ 7281 20
+ 12152 0
= 12153 136
imp 12154 95
all 12155
imp 12156 95
imp 109 12157
imp 12151 12158
all 12159
all 12160
spec 145 6594 682
spec 12161 57 12162
spec 12146 6583 12163
spec 12133 0 12164
= 12123 8
imp 12166 95
all 12167
imp 12168 95
imp 7015 12169
spec 111 6594 682
spec 12170 57 12171
mp 11766 12172 682
mp 12122 12165 12173
mp 11772 12174 682
mp 11785 12117 12175
mp 11778 11779 12176
intro 12177
mp 11773 11774 12178
intro 12179
gen 12180
gen 12181
spec 11768 558 12182
spec 11765 8 12183
mp 592 12184 682
mp 11721 682 12185
+ 10794 8
= 12187 57
spec 11724 57 682
= 10799 57
imp 587 12190
* 6583 57
+ 12192 0
= 12193 57
imp 11766 12194
all 12195
* 6554 57
+ 12197 8
= 221 12198
imp 12199 95
all 12200
imp 12201 95
+ 12198 0
= 12203 57
imp 12204 95
all 12205
imp 12206 95
+ 10813 20
+ 12208 0
= 12209 8
imp 12210 95
all 12211
imp 12212 95
= 11 12208
imp 12214 95
all 12215
imp 12216 95
= 12198 0
imp 12217 12218
imp 12213 12219
spec 206 12193 682
spec 12220 57 12221
= 618 12198
imp 12223 95
all 12224
imp 12225 95
imp 12226 95
spec 11741 12193 11742
+ 57 12198
s 12229
+ 12230 0
= 12231 12229
imp 12232 95
all 12233
imp 12234 95
+ 57 12193
spec 173 12236 682
+ 6586 617
+ 12238 0
= 12239 12229
imp 12240 95
all 12241
imp 12242 95
= 12231 12238
imp 12244 95
all 12245
imp 12246 95
+ 57 12208
s 12248
+ 12249 0
+ 6608 617
= 12250 12251
imp 12252 95
all 12253
imp 12254 95
+ 12251 0
= 12256 8
imp 12257 95
all 12258
imp 12259 95
= 12250 8
imp 12261 95
all 12262
imp 12263 95
imp 12260 12264
imp 12255 12265
+ 10820 113
+ 57 12267
s 12268
+ 12269 0
= 12270 20
imp 12271 95
all 12272
imp 12273 95
= 12270 8
imp 12275 95
all 12276
imp 12277 95
imp 109 12278
imp 12274 12279
all 12280
+ 6594 617
s 12236
spec 126 12283 682
spec 12281 12282 12284
spec 12266 12236 12285
+ 12283 1
= 12287 12282
spec 12245 1 682
+ 12230 1
= 12290 0
= 0 12238
= 12238 0
+ 1572 8060
+ 784 6659
= 12295 6655
+ 795 6664
= 12297 6666
+ 1581 8066
= 12299 6670
imp 12298 12300
imp 881 12301
+ 808 4983
= 12303 8
+ 6967 8073
= 12305 816
imp 12304 12306
imp 881 12307
all 12308
+ 823 4990
= 12310 8
+ 3292 8081
= 12312 372
imp 12311 12313
imp 894 12314
all 12315
all 12316
spec 6984 6659 6985
spec 12317 57 12318
spec 12309 6655 12319
spec 12302 0 12320
mp 881 12321 935
+ 882 5134
= 12323 5136
imp 5797 12324
imp 881 12325
= 12323 816
imp 5802 12327
imp 881 12328
all 12329
= 12323 372
imp 5802 12331
imp 894 12332
all 12333
all 12334
spec 908 617 930
spec 12335 57 12336
spec 12330 4976 12337
spec 12326 8 12338
mp 881 12339 935
mp 5797 12340 5822
mp 12296 12322 12341
= 12238 6995
imp 8143 12343
imp 6994 12344
= 12251 11
imp 8143 12346
imp 6999 12347
all 12348
spec 7010 617 7011
spec 12349 1572 12350
spec 12345 8060 12351
mp 6992 12352 7068
mp 8122 12353 8180
subst 12293 12294 6656 12342 12354
refl 12282
law 12356
subst 12292 12282 6656 12355 12357
= 12283 6656
= 12230 6889
= 12290 6891
imp 1830 12361
imp 12360 12362
= 12249 8
+ 12249 1
= 12365 11
imp 1830 12366
imp 12364 12367
all 12368
= 12269 8
+ 12269 20
= 12371 11
imp 281 12372
imp 12370 12373
all 12374
all 12375
spec 351 12283 682
spec 12376 1 12377
spec 12369 6656 12378
spec 12363 1741 12379
= 12230 0
+ 57 12236
+ 57 12229
= 12383 0
= 12236 781
= 12229 0
= 12383 1077
imp 12386 12387
imp 1076 12388
= 12248 0
+ 57 12248
= 12391 11
imp 12390 12392
imp 1081 12393
all 12394
spec 1090 12236 1091
spec 12395 975 12396
spec 12389 781 12397
mp 1074 12398 1116
+ 975 1572
+ 986 1581
= 12401 803
imp 1387 12402
imp 793 12403
+ 995 6967
= 12405 816
imp 1393 12406
imp 793 12407
all 12408
= 3293 372
imp 1400 12410
imp 821 12411
all 12412
all 12413
spec 1192 784 1193
spec 12414 57 12415
spec 12409 780 12416
spec 12404 0 12417
mp 793 12418 876
mp 1385 12419 1430
= 12193 1572
= 12229 1077
imp 12218 12422
imp 1076 12423
= 12208 0
= 12248 11
imp 12425 12426
imp 1081 12427
all 12428
spec 1090 12193 1091
spec 12429 975 12430
spec 12424 1572 12431
mp 1074 12432 1116
= 12192 785
= 12197 950
= 12198 953
imp 105 12436
imp 12435 12437
= 10813 8
= 12208 11
imp 281 12440
imp 12439 12441
all 12442
= 10820 8
+ 10820 20
= 12445 11
imp 281 12446
imp 12444 12447
all 12448
all 12449
spec 351 12192 682
spec 12450 0 12451
spec 12443 785 12452
spec 12438 1155 12453
= 12197 0
* 57 6583
* 57 6554
= 12457 0
* 57 785
* 57 784
= 12460 784
* 57 795
= 12462 795
* 57 800
= 12464 800
imp 12463 12465
imp 11095 12466
= 11171 8
* 57 813
= 12469 998
imp 12468 12470
imp 11095 12471
all 12472
= 11173 8
= 11175 372
imp 12474 12475
imp 11109 12476
all 12477
all 12478
spec 11125 784 11136
spec 12479 1 12480
spec 12473 784 12481
spec 12467 0 12482
mp 11095 12483 11141
spec 11204 8 11226
mp 11200 12485 11228
mp 11200 12486 11228
mp 12461 12484 12487
= 12457 61
imp 6710 12489
imp 1103 12490
= 11088 65
imp 6716 12492
imp 1081 12493
all 12494
spec 11246 6583 11247
spec 12495 57 12496
spec 12491 785 12497
mp 1103 12498 1114
mp 6706 12499 6841
subst 12458 12459 785 12488 12500
* 6554 0
* 0 6554
= 12502 12503
spec 72 6583 682
spec 12504 57 12505
subst 12455 12456 785 12501 12506
mp 12434 12454 12507
mp 1228 12508 1264
subst 12218 7016 1572 7045 12509
mp 12421 12433 12510
subst 12386 12400 781 12420 12511
mp 12385 12399 12512
subst 12384 6916 6656 6946 12513
spec 353 12236 682
subst 12381 12382 6656 12514 12515
mp 12359 12380 12516
mp 1812 12517 1843
subst 12291 6847 6656 6887 12518
subst 12291 6656 12282 12358 12519
mp 12288 12289 12520
intro 12521
mp 12247 12286 12522
= 12256 724
imp 12524 95
all 12525
imp 12526 95
imp 8018 12527
imp 12127 12528
spec 12146 617 12163
spec 12529 12193 12530
mp 12122 12531 12173
mp 12226 12532 682
mp 12243 12523 12533
mp 12235 12237 12534
intro 12535
mp 12227 12228 12536
mp 12207 12222 12537
s 12198
+ 12539 0
= 12540 57
imp 12541 95
all 12542
imp 12543 95
imp 12544 95
s 12208
+ 12546 0
= 12547 8
imp 12548 95
all 12549
imp 12550 95
imp 12551 95
imp 12552 12217
spec 343 12193 682
spec 12553 57 12554
= 618 12539
imp 12556 95
all 12557
imp 12558 95
= 618 12546
imp 12560 95
all 12561
imp 12562 95
imp 12551 8018
imp 12563 12564
s 12193
spec 8027 12566 8029
spec 12565 57 12567
+ 617 16
= 12569 12566
spec 12557 16 682
+ 8 20
+ 617 12572
= 12573 0
= 0 12539
= 12539 0
spec 353 12193 682
subst 12576 12236 781 12512 12577
refl 12566
law 12579
subst 12575 12566 781 12578 12580
+ 61 976
+ 8060 12582
+ 61 983
+ 8066 12584
= 12585 803
imp 8065 12586
imp 793 12587
+ 61 992
+ 8073 12589
= 12590 816
imp 8072 12591
imp 793 12592
all 12593
+ 61 1004
+ 8081 12595
= 12596 372
imp 8080 12597
imp 821 12598
all 12599
all 12600
+ 8088 841
= 12602 372
imp 6688 12603
imp 821 12604
all 12605
all 12606
all 12607
spec 857 6659 870
spec 12608 976 12609
spec 12601 57 12610
spec 12594 780 12611
spec 12588 0 12612
mp 793 12613 876
mp 8063 12614 8120
= 16 12582
= 12572 0
= 12573 8125
imp 12617 12618
imp 8124 12619
+ 20 113
= 12621 0
+ 617 12621
= 12623 11
imp 12622 12624
imp 8129 12625
all 12626
spec 8138 16 8139
spec 12627 8060 12628
spec 12620 12582 12629
mp 8122 12630 8180
+ 1155 977
+ 1154 976
= 12633 976
+ 1159 983
= 12635 983
+ 1162 987
= 12637 12584
imp 12636 12638
imp 881 12639
+ 1167 992
= 12641 8
+ 1170 996
= 12643 816
imp 12642 12644
imp 881 12645
all 12646
+ 1176 1004
= 12648 8
+ 1179 1008
= 12650 372
imp 12649 12651
imp 894 12652
all 12653
all 12654
spec 1610 976 1611
spec 12655 57 12656
spec 12647 976 12657
spec 12640 0 12658
mp 881 12659 935
+ 1199 1043
= 12661 1043
imp 982 12662
imp 793 12663
= 12661 816
imp 1787 12665
imp 793 12666
all 12667
= 12661 372
imp 1787 12669
imp 821 12670
all 12671
all 12672
spec 1638 1 1639
spec 12673 57 12674
spec 12668 1 12675
spec 12664 8 12676
mp 793 12677 876
mp 982 12678 1041
mp 12634 12660 12679
= 12572 1648
imp 281 12681
imp 1647 12682
= 12621 11
imp 632 12684
imp 40 12685
all 12686
spec 350 8 1657
spec 12687 1155 12688
spec 12683 977 12689
mp 1228 12690 1264
mp 1073 12691 1147
subst 12617 12632 12582 12680 12692
mp 12616 12631 12693
subst 12574 12583 781 12615 12694
subst 12574 781 12566 12581 12695
mp 12570 12571 12696
intro 12697
mp 12559 12568 12698
mp 12544 12699 682
mp 8005 8006 12700
intro 12701
mp 12545 12555 12702
mp 12202 12538 12703
intro 12704
gen 12705
gen 12706
spec 12196 558 12707
spec 12191 8 12708
mp 592 12709 682
mp 12188 12189 12710
intro 12711
mp 11726 12186 12712
intro 12713
intro 12714
mp 11730 11764 12715
intro 12716
mp 11733 11735 12717
intro 12718
imp 8899 8895
imp 8905 8901
all 12721
spec 219 57 682
spec 12722 578 12723
spec 12720 8 12724
mp 8890 12725 682
mp 590 12726 682
mp 592 12719 12727
intro 12728
intro 12729
mp 625 11716 12730
intro 12731
imp 8342 293
= 259 534
imp 12734 95
all 12735
imp 12736 95
+ 8345 113
= 12738 1
imp 12739 95
all 12740
imp 12741 95
imp 12742 95
imp 12737 12743
imp 12744 95
imp 538 12745
imp 12746 95
imp 12733 12747
imp 12748 95
spec 8749 20 8806
mp 8716 12750 682
imp 574 183
= 6594 1
imp 12753 183
all 12754
spec 205 1 1953
imp 1899 693
spec 343 1 682
spec 12757 0 12758
= 12118 1
imp 12760 95
all 12761
imp 12762 95
= 221 6586
imp 12764 95
all 12765
imp 12766 95
= 221 6608
imp 12768 95
all 12769
imp 12770 95
imp 12169 225
imp 12771 12772
spec 8235 6594 8236
spec 12773 1 12774
+ 57 16
= 12776 6594
spec 12765 16 682
+ 57 12572
= 12779 0
= 0 6586
refl 6594
law 12782
subst 12781 6594 1572 7068 12783
+ 975 12582
+ 986 12584
= 12786 1581
imp 985 12787
imp 793 12788
+ 995 12589
= 12790 816
imp 994 12791
imp 793 12792
all 12793
+ 1007 12595
= 12795 372
imp 1006 12796
imp 821 12797
all 12798
all 12799
spec 1192 976 1193
spec 12800 57 12801
spec 12794 784 12802
spec 12789 0 12803
mp 793 12804 876
mp 980 12805 1071
= 12779 1077
imp 12617 12807
imp 1076 12808
+ 57 12621
= 12810 11
imp 12622 12811
imp 1081 12812
all 12813
spec 1090 16 1091
spec 12814 975 12815
spec 12809 12582 12816
mp 1074 12817 8277
mp 12616 12818 12693
subst 12780 12785 1572 12806 12819
subst 12780 1572 6594 12784 12820
mp 12777 12778 12821
intro 12822
mp 12767 12775 12823
spec 12170 1 12171
mp 12753 12825 682
mp 12763 12824 12826
mp 8221 8222 12827
intro 12828
mp 1899 12759 12829
mp 693 12756 12830
= 10 1
imp 12832 95
all 12833
imp 12834 95
imp 12835 95
spec 342 1 715
mp 12836 12837 12829
mp 103 12831 12838
intro 12839
gen 12840
gen 12841
spec 12755 558 12842
spec 12752 20 12843
mp 580 12844 682
intro 12845
mp 12733 682 12846
imp 574 6547
imp 12753 6558
all 12849
mp 11773 11774 12829
intro 12851
gen 12852
gen 12853
spec 12850 558 12854
spec 12848 20 12855
mp 580 12856 682
mp 12737 682 12857
+ 10794 20
= 12859 1
spec 12740 57 682
= 10799 1
imp 574 12862
= 12193 1
imp 12753 12864
all 12865
= 5 12198
imp 12867 95
all 12868
imp 12869 95
= 12203 1
imp 12871 95
all 12872
imp 12873 95
spec 12220 1 12221
imp 12202 95
spec 12757 12193 12758
mp 12876 12877 12829
mp 12874 12875 12878
= 12540 1
imp 12880 95
all 12881
imp 12882 95
imp 12883 95
spec 12553 1 12554
mp 12884 12885 12829
mp 12870 12879 12886
intro 12887
gen 12888
gen 12889
spec 12866 558 12890
spec 12863 20 12891
mp 580 12892 682
mp 12860 12861 12893
intro 12894
mp 12742 12858 12895
intro 12896
intro 12897
mp 12746 12847 12898
intro 12899
mp 12749 12751 12900
intro 12901
imp 8925 8921
imp 8935 8927
all 12904
spec 219 1 682
spec 12905 578 12906
spec 12903 20 12907
mp 8916 12908 682
mp 577 12909 682
mp 580 12902 12910
intro 12911
intro 12912
mp 616 12732 12913
intro 12914
mp 608 682 682
intro 12916
intro 12917
mp 8840 682 12918
intro 12919
dne 12920
mp 608 12915 12921
intro 12922
mp 602 682 682
intro 12924
intro 12925
mp 8840 682 12926
intro 12927
dne 12928
mp 602 12923 12929
intro 12930
mp 594 682 682
intro 12932
intro 12933
mp 8889 682 12934
intro 12935
dne 12936
mp 594 12931 12937
intro 12938
mp 593 682 682
intro 12940
intro 12941
mp 8889 682 12942
intro 12943
dne 12944
mp 593 12939 12945
intro 12946
mp 586 682 682
intro 12948
intro 12949
mp 8915 682 12950
intro 12951
dne 12952
mp 586 12947 12953
intro 12954
mp 581 682 682
intro 12956
intro 12957
mp 8915 682 12958
intro 12959
dne 12960
mp 581 12955 12961
intro 12962
mp 572 682 682
intro 12964
intro 12965
mp 8987 682 12966
intro 12967
dne 12968
mp 572 12963 12969
intro 12970
mp 565 682 682
intro 12972
intro 12973
mp 8987 682 12974
intro 12975
dne 12976
mp 565 12971 12977
intro 12978
mp 8367 682 682
intro 12980
intro 12981
mp 8369 682 12982
intro 12983
dne 12984
mp 538 12985 682
mp 556 682 682
intro 12987
intro 12988
mp 8365 12986 12989
intro 12990
dne 12991
intro 12992
mp 557 12979 12993
intro 12994
mp 8571 682 682
intro 12996
intro 12997
mp 8573 682 12998
intro 12999
dne 13000
mp 538 13001 682
mp 551 682 682
intro 13003
intro 13004
mp 8569 13002 13005
intro 13006
dne 13007
intro 13008
mp 552 12995 13009
intro 13010
mp 8713 682 682
intro 13012
intro 13013
mp 8715 682 13014
intro 13015
dne 13016
mp 538 13017 682
mp 545 682 682
intro 13019
intro 13020
mp 8711 13018 13021
intro 13022
dne 13023
intro 13024
mp 546 13011 13025
intro 13026
intro 13027
intro 13028
intro 13029
intro 13030
intro 13031
intro 13032
intro 13033
intro 13034
gen 13035
gen 13036
gen 13037
gen 13038
gen 13039
gen 13040
gen 13041
gen 13042
gen 13043
intro 13044
imp 444 1835
+ 76 1
= 13047 1
imp 13048 95
all 13049
imp 13050 95
imp 13051 95
imp 471 13052
imp 13053 95
imp 471 13054
imp 13055 95
imp 13046 13056
imp 13057 95
= 113 1
imp 13059 444
= 221 128
imp 13061 95
all 13062
imp 13063 95
= 161 128
imp 13065 95
all 13066
imp 13067 95
+ 395 20
= 13069 1
imp 13070 95
all 13071
imp 13072 95
imp 13073 95
imp 13068 13074
imp 13075 95
imp 13064 13076
imp 13077 95
imp 13060 13078
imp 13079 95
imp 13059 183
+ 395 8
= 13082 1
imp 13083 95
all 13084
imp 13085 95
imp 13086 95
imp 449 13087
imp 13088 95
imp 13064 13089
imp 13090 95
imp 13081 13091
imp 13092 95
imp 13093 105
imp 13080 13094
all 13095
spec 8803 8 8804
spec 13096 0 13097
spec 8801 1 13098
mp 529 13099 682
mp 13046 682 8809
mp 471 682 682
* 8 1
+ 13103 1
= 13104 1
spec 13049 1 682
* 20 1
+ 13107 1
= 13108 0
= 13108 2
mul0 8
law 13111
refl 13104
law 13113
subst 13110 13103 1 13112 13114
subst 13109 981 1 1246 13115
mp 13105 13106 13116
intro 13117
mp 13051 13102 13118
intro 13119
intro 13120
mp 13055 13101 13121
intro 13122
mp 13058 13100 13123
intro 13124
gen 13125
gen 13126
mp 532 13045 13127
intro 13128
imp 118 95
= 16 20
spec 508 8 682
mp 212 682 682
intro 13133
intro 13134
mp 215 682 13135
intro 13136
dne 13137
imp 1948 95
imp 13139 1952
spec 198 20 682
spec 13140 8 13141
mp 13130 13142 682
mp 211 13138 13143
spec 18 0 682
spec 17 8 13145
subst 12617 11 20 13144 13146
mp 13131 13132 13147
intro 13148
mp 510 682 13149
intro 13150
mp 213 682 682
intro 13152
intro 13153
mp 215 682 13154
intro 13155
dne 13156
mp 118 13157 682
subst 4786 0 1 13158 4788
spec 103 20 682
subst 1952 1 0 13159 13160
mp 510 682 13161
intro 13162
mp 13130 13151 13163
intro 13164
dne 13165
intro 13166
gen 13167
gen 13168
gen 13169
mp 518 13129 13170
intro 13171
+ 149 0
= 13173 128
imp 13174 95
imp 449 13175
imp 13176 95
imp 13177 95
all 13178
imp 13179 95
imp 299 13180
imp 13181 95
imp 8788 13182
imp 13183 95
imp 13184 95
all 13185
= 430 237
imp 13187 95
imp 322 13188
imp 13189 95
imp 13190 95
all 13191
imp 13192 95
imp 471 13193
imp 13194 95
imp 467 13195
imp 13196 95
imp 13197 95
all 13198
imp 13199 95
spec 479 20 682
spec 13200 8 13201
= 28 128
imp 13203 95
all 13204
imp 13205 95
+ 8 76
= 13207 113
spec 13204 76 682
+ 20 149
= 13210 0
= 148 237
imp 13212 95
imp 273 13213
imp 13214 95
imp 13215 95
all 13216
imp 13217 95
imp 13064 13218
imp 13219 95
imp 13060 13220
imp 13221 95
= 0 128
imp 13059 13223
= 13082 237
imp 13225 95
all 13226
imp 13227 95
imp 13228 95
imp 449 13229
imp 13230 95
imp 13064 13231
imp 13232 95
imp 13224 13233
imp 13234 95
imp 13235 13174
imp 13222 13236
= 128 1
imp 13238 444
= 221 237
imp 13240 95
all 13241
imp 13242 95
= 10 362
imp 13244 95
all 13245
imp 13246 95
* 237 20
+ 13248 0
= 13249 362
imp 13250 95
imp 13247 13251
imp 13252 95
imp 13253 95
all 13254
imp 13255 95
imp 13243 13256
imp 13257 95
imp 13239 13258
imp 13259 95
= 0 237
imp 13238 13261
+ 369 8
= 13263 362
imp 13264 95
all 13265
imp 13266 95
imp 13267 95
imp 273 13268
imp 13269 95
imp 13243 13270
imp 13271 95
imp 13262 13272
imp 13273 95
imp 13274 276
imp 13260 13275
all 13276
= 450 539
imp 13278 95
imp 449 13279
imp 13280 95
imp 13281 95
all 13282
imp 13283 95
imp 299 13284
imp 13285 95
imp 445 13286
imp 13287 95
= 0 362
imp 293 13289
= 323 539
imp 13291 95
all 13292
imp 13293 95
imp 13294 95
imp 322 13295
imp 13296 95
imp 299 13297
imp 13298 95
imp 13290 13299
imp 13300 95
= 430 362
imp 13301 13302
imp 13288 13303
all 13304
all 13305
spec 492 113 682
spec 13306 20 13307
spec 13277 0 13308
spec 13237 8 13309
mp 13184 13310 682
mp 316 13311 682
* 0 20
+ 13313 8
+ 149 20
= 0 13315
= 13315 45
* 0 113
= 304 13318
spec 72 20 682
spec 13319 0 13320
refl 372
law 13322
subst 13317 76 13313 13321 13323
subst 13316 372 13314 13324 13323
+ 8 13313
= 28 45
spec 18 8 682
spec 13327 13313 13328
= 13210 28
refl 13207
law 13331
subst 13330 76 13313 13321 13332
subst 13211 13326 13314 13329 13333
subst 13211 13314 372 13325 13334
subst 13211 372 113 13312 13335
mp 13208 13209 13336
intro 13337
mp 13206 682 13338
intro 13339
gen 13340
mp 13186 13202 13341
intro 13342
dne 13343
intro 13344
gen 13345
gen 13346
gen 13347
mp 514 13172 13348
intro 13349
imp 293 95
imp 13059 293
+ 264 0
= 13353 237
imp 13354 95
imp 273 13355
imp 13356 95
imp 13357 95
all 13358
imp 13359 95
imp 13064 13360
imp 13361 95
imp 13352 13362
imp 13363 95
imp 13235 454
imp 13364 13365
imp 13064 13366
imp 13274 279
imp 13260 13368
imp 13243 13369
all 13370
imp 13302 95
imp 322 13372
imp 13373 95
imp 13301 13374
imp 13288 13375
imp 299 13376
all 13377
all 13378
spec 486 113 682
spec 13379 20 13380
spec 13371 8 13381
spec 13367 0 13382
= 1 20
imp 13384 95
= 5 113
imp 13386 95
all 13387
imp 13388 95
imp 1830 95
imp 13390 225
imp 103 13391
spec 202 1 682
spec 13392 20 13393
mp 13389 13394 13160
subst 183 1 20 682 1841
mp 293 682 13396
intro 13397
mp 13385 13395 13398
mp 299 13383 13399
mp 461 13400 682
mp 334 13401 682
mp 431 682 682
intro 13403
intro 13404
mp 433 13402 13405
intro 13406
dne 13407
mp 431 682 13408
intro 13409
+ 383 8
= 13411 0
mp 318 682 682
intro 13413
intro 13414
mp 333 682 13415
intro 13416
dne 13417
mp 293 13418 682
spec 6 0 682
= 13411 16
= 383 0
= 383 13313
refl 75
law 13424
subst 13423 20 1 682 13425
subst 13422 786 1 1248 13426
refl 430
law 13428
subst 13421 75 1 13427 13429
subst 13412 5 0 13420 13430
subst 13412 0 113 13419 13431
mp 431 682 13432
intro 13433
mp 13351 13410 13434
intro 13435
dne 13436
intro 13437
intro 13438
gen 13439
gen 13440
gen 13441
gen 13442
mp 493 13350 13443
intro 13444
mp 458 682 682
intro 13446
intro 13447
mp 460 682 13448
intro 13449
dne 13450
mp 299 13451 682
= 13411 128
imp 13453 95
imp 13068 13454
imp 13455 95
= 13069 237
imp 13457 95
all 13458
imp 13459 95
imp 13460 95
imp 13068 13461
imp 13462 95
imp 263 13458
imp 13464 95
+ 391 0
= 13466 362
imp 13467 95
imp 13247 13468
imp 13469 95
= 8 20
imp 13471 95
imp 632 13472
= 161 237
imp 13474 95
all 13475
imp 13476 95
+ 264 8
= 13478 237
imp 13479 95
imp 13477 13480
imp 13481 95
= 259 362
imp 13483 95
all 13484
imp 13485 95
+ 391 20
= 13487 362
imp 13488 95
imp 13486 13489
imp 13490 95
* 237 8
+ 13492 0
= 13493 362
imp 13494 95
imp 13247 13495
imp 13496 95
imp 623 282
imp 13498 95
imp 13497 13499
imp 13491 13500
= 236 539
imp 13502 95
all 13503
imp 13504 95
* 362 237
+ 13506 113
= 13507 539
imp 13508 95
imp 13505 13509
imp 13510 95
= 10 539
imp 13512 95
all 13513
imp 13514 95
* 362 8
+ 13516 0
= 13517 539
imp 13518 95
imp 13515 13519
imp 13520 95
imp 632 95
imp 3811 13522
imp 13523 95
imp 13521 13524
imp 13511 13525
all 13526
= 259 558
imp 13528 95
all 13529
imp 13530 95
* 539 362
+ 13532 20
= 13533 558
imp 13534 95
imp 13531 13535
imp 13536 95
= 10 558
imp 13538 95
all 13539
imp 13540 95
* 539 8
+ 13542 0
= 13543 558
imp 13544 95
imp 13541 13545
imp 13546 95
imp 3816 282
imp 13548 95
imp 13547 13549
imp 13537 13550
all 13551
all 13552
= 259 533
imp 13554 95
all 13555
imp 13556 95
* 558 113
+ 13558 20
= 13559 533
imp 13560 95
imp 13557 13561
imp 13562 95
= 10 533
imp 13564 95
all 13565
imp 13566 95
* 558 8
+ 13568 0
= 13569 533
imp 13570 95
imp 13567 13571
imp 13572 95
imp 13573 284
imp 13563 13574
all 13575
all 13576
all 13577
= 265 1929
imp 13579 95
imp 263 13580
imp 13581 95
= 275 1929
imp 13583 95
imp 273 13584
imp 13585 95
imp 13586 284
imp 13582 13587
all 13588
all 13589
all 13590
all 13591
spec 291 237 682
spec 13592 128 13593
spec 13578 113 13594
spec 13553 8 13595
spec 13527 0 13596
spec 13501 20 13597
mp 13482 13598 682
mp 13465 13599 682
mp 13471 682 682
intro 13601
intro 13602
mp 13473 13600 13603
intro 13604
dne 13605
subst 13470 8 20 13606 682
intro 13607
mp 263 682 682
mp 13457 13609 682
intro 13610
mp 13465 13608 13611
mp 269 682 13612
intro 13613
gen 13614
mp 13459 682 13615
intro 13616
dne 13617
intro 13618
mp 13460 682 682
intro 13620
intro 13621
mp 13462 682 13622
intro 13623
dne 13624
mp 13460 13619 13625
intro 13626
mp 13068 682 682
intro 13628
intro 13629
mp 13462 682 13630
intro 13631
dne 13632
mp 13068 13627 13633
intro 13634
= 8 128
imp 13059 13636
imp 13064 13463
imp 13638 95
imp 13637 13639
mp 13638 682 682
intro 13641
intro 13642
mp 13640 682 13643
intro 13644
dne 13645
mp 13064 13646 682
mp 13463 13635 13647
intro 13648
mp 451 682 682
intro 13650
intro 13651
mp 453 682 13652
intro 13653
dne 13654
mp 451 13649 13655
intro 13656
mp 449 682 682
intro 13658
intro 13659
mp 453 682 13660
intro 13661
dne 13662
mp 449 13657 13663
intro 13664
mp 454 13665 682
mp 13456 682 13666
intro 13667
gen 13668
mp 456 13452 13669
intro 13670
dne 13671
intro 13672
intro 13673
intro 13674
gen 13675
gen 13676
gen 13677
gen 13678
mp 487 13445 13679
intro 13680
= 430 128
imp 13682 95
imp 322 13683
imp 13684 95
imp 13685 95
all 13686
imp 13687 95
imp 13688 95
all 13689
imp 13690 95
imp 225 13691
spec 442 8 682
spec 13692 0 13693
spec 13392 0 13393
spec 103 0 682
mp 103 13695 13696
subst 183 1 0 682 1841
mp 183 682 13698
intro 13699
mp 13390 13697 13700
mp 225 13694 13701
imp 13186 95
imp 279 95
all 13704
imp 13705 95
imp 13064 13706
imp 13707 95
imp 13081 13708
imp 13709 95
imp 13710 95
all 13711
imp 13712 95
spec 13711 8 682
imp 454 13364
imp 279 13260
all 13716
imp 13374 13288
all 13718
all 13719
spec 465 113 682
spec 13720 20 13721
spec 13717 8 13722
spec 13715 0 13723
mp 434 13724 682
mp 461 13714 13725
intro 13726
mp 13713 682 13727
intro 13728
gen 13729
mp 436 682 13730
intro 13731
dne 13732
mp 13703 682 13733
intro 13734
gen 13735
mp 439 13702 13736
intro 13737
dne 13738
mp 478 682 13739
intro 13740
imp 183 1835
+ 13103 0
= 13743 20
imp 13744 95
imp 231 13745
imp 13746 95
imp 13747 95
all 13748
imp 13749 95
imp 225 13750
imp 13751 95
imp 13742 13752
imp 13753 95
spec 476 1 682
mp 13742 682 8809
imp 225 13390
spec 181 1 682
spec 13757 0 13758
mp 225 13759 682
subst 4786 0 1 682 4788
mp 1830 13760 13761
intro 13762
dne 13763
intro 13764
mp 13751 13756 13765
intro 13766
mp 13754 13755 13767
intro 13768
mp 478 682 13769
intro 13770
mp 184 13741 13771
intro 13772
dne 13773
gen 13774
gen 13775
mp 480 13681 13776
intro 13777
spec 13757 20 13758
= 221 160
imp 13780 95
all 13781
imp 13782 95
imp 178 225
imp 13783 13784
spec 8235 185 8236
spec 13785 20 13786
imp 103 410
spec 167 1 682
spec 13788 0 13789
mp 103 13790 13696
mp 410 13787 13791
mp 322 682 682
intro 13793
intro 13794
mp 433 682 13795
intro 13796
dne 13797
mp 322 13792 13798
mp 299 13779 13799
refl 20
law 13801
subst 317 20 1 682 13802
mp 13384 13800 13803
intro 13804
dne 13805
intro 13806
mp 445 682 13807
spec 455 0 682
mp 434 13809 682
intro 13810
intro 13811
mp 458 13808 13812
intro 13813
intro 13814
gen 13815
gen 13816
gen 13817
gen 13818
mp 466 13778 13819
intro 13820
spec 226 0 682
mp 225 13822 682
imp 13180 95
all 13824
imp 13825 95
imp 13193 95
all 13827
imp 13828 95
subst 494 8 185 682 4777
= 10 160
imp 13831 95
all 13832
imp 13833 95
* 160 0
+ 13835 8
= 13836 128
imp 13837 95
all 13838
imp 13839 95
imp 13840 95
imp 13834 13841
imp 13842 95
imp 13843 95
all 13844
spec 428 0 682
spec 427 20 13846
= 10 235
imp 13848 95
all 13849
imp 13850 95
* 258 8
+ 13852 0
= 13853 237
imp 13854 95
imp 13851 13855
imp 13856 95
imp 13857 95
all 13858
imp 13859 95
imp 13860 95
all 13861
imp 13862 95
= 10 238
imp 13864 95
all 13865
imp 13866 95
+ 243 0
= 13868 362
imp 13869 95
imp 13867 13870
imp 13871 95
imp 13872 95
all 13873
imp 13874 95
imp 13875 95
all 13876
imp 13877 95
spec 13876 0 682
= 161 258
imp 13880 95
all 13881
imp 13882 95
imp 13883 13838
imp 13884 95
spec 13858 8 682
mp 13883 682 682
mp 13837 13887 682
intro 13888
mp 13885 13886 13889
intro 13890
mp 13860 13879 13891
intro 13892
mp 13878 682 13893
intro 13894
gen 13895
mp 13839 682 13896
intro 13897
dne 13898
intro 13899
mp 13840 682 682
intro 13901
intro 13902
mp 13842 682 13903
intro 13904
dne 13905
mp 13840 13900 13906
intro 13907
mp 13834 682 682
intro 13909
intro 13910
mp 13842 682 13911
intro 13912
dne 13913
mp 13834 13908 13914
intro 13915
mp 13843 13916 682
mp 13863 682 13917
intro 13918
gen 13919
mp 13845 13847 13920
intro 13921
dne 13922
subst 13829 185 8 13830 13923
mp 13826 682 13924
intro 13925
gen 13926
mp 188 13823 13927
intro 13928
dne 13929
intro 13930
gen 13931
gen 13932
mp 443 13821 13933
intro 13934
= 417 160
imp 13936 95
all 13937
imp 13938 95
imp 13939 95
imp 415 13940
imp 13941 95
imp 13942 95
all 13943
imp 13944 95
imp 427 13945
all 13946
= 13836 1
imp 13948 95
all 13949
imp 13950 95
imp 13951 95
imp 13834 13952
imp 13953 95
imp 13954 95
all 13955
imp 13956 95
ind 427
+ 64 1
= 13959 1
imp 13960 95
all 13961
imp 13962 95
imp 13963 95
imp 410 13964
imp 13965 95
spec 13955 1 682
spec 410 0 682
mp 410 682 13968
* 185 1
+ 13970 1
= 13971 1
spec 13961 1 682
* 9 1
+ 13974 1
= 13975 0
mul0 185
law 13977
add0 13970
law 13979
subst 13976 13970 1 13978 13980
mp 13972 13973 13981
intro 13982
mp 13963 13969 13983
intro 13984
mp 13966 13967 13985
intro 13986
mp 13957 13958 13987
+ 246 8
= 13989 258
imp 13990 95
all 13991
imp 13992 95
imp 13993 95
imp 13851 13994
imp 13995 95
imp 13996 95
all 13997
imp 13998 95
mp 421 682 682
intro 14000
intro 14001
mp 423 682 14002
intro 14003
dne 14004
* 238 0
+ 14006 8
= 14007 235
imp 14008 95
all 14009
imp 14010 95
imp 14011 95
imp 13867 14012
imp 14013 95
imp 14014 95
all 14015
imp 14016 95
= 9 258
imp 14018 95
s 160
+ 14020 0
= 14021 235
imp 14022 95
all 14023
imp 14024 95
+ 246 160
= 14026 258
imp 14027 95
all 14028
imp 14029 95
imp 14030 95
imp 14025 14031
imp 14032 95
spec 14015 9 682
= 161 235
imp 14035 95
all 14036
imp 14037 95
imp 958 95
s 258
+ 14040 0
= 14041 8
imp 14042 95
all 14043
imp 14044 95
imp 14039 14045
imp 1507 14046
spec 202 9 682
spec 14047 258 14048
mp 14038 14049 682
mp 14019 14050 682
mp 14025 682 14051
+ 416 9
= 14053 160
spec 14028 0 682
+ 243 160
= 14056 0
s 417
+ 243 20
s 14059
= 14060 185
refl 14058
law 14062
subst 14061 417 20 682 14063
addS 416 8
law 14065
subst 14057 14058 160 14064 14066
mp 14054 14055 14067
intro 14068
mp 14030 14052 14069
intro 14070
mp 14033 14034 14071
intro 14072
mp 14017 682 14073
intro 14074
= 221 235
imp 14076 95
all 14077
imp 14078 95
+ 246 1
= 14080 258
imp 14081 95
all 14082
imp 14083 95
imp 14084 95
imp 14079 14085
imp 14086 95
spec 14015 1 682
spec 410 113 682
mp 14079 682 14089
* 258 185
+ 14091 1
= 14092 160
spec 14082 185 682
* 235 9
+ 14095 1
= 14096 0
+ 416 258
+ 243 235
= 14099 0
+ 70 0
+ 70 160
= 14101 14102
= 0 235
= 0 160
refl 9
law 14106
subst 14105 9 258 682 14107
refl 258
law 14109
subst 14104 258 9 14108 14110
+ 64 9
refl 14112
law 14113
subst 14103 9 258 14111 14114
subst 14100 14053 160 14067 14115
mulS 258 0
law 14117
add0 14091
law 14119
subst 14097 14091 14098 14118 14120
subst 14097 14098 160 14116 14121
mp 14093 14094 14122
intro 14123
mp 14084 14090 14124
intro 14125
mp 14087 14088 14126
intro 14127
mp 14017 682 14128
intro 14129
mp 14019 14075 14130
intro 14131
dne 14132
mp 14017 682 14133
intro 14134
gen 14135
mp 420 14005 14136
intro 14137
dne 14138
intro 14139
mp 415 682 682
intro 14141
intro 14142
mp 423 682 14143
intro 14144
dne 14145
mp 415 14140 14146
mp 13999 682 14147
intro 14148
gen 14149
mp 426 682 14150
intro 14151
dne 14152
intro 14153
gen 14154
mp 13947 13988 14155
gen 14156
mp 429 13935 14157
intro 14158
gen 13791
mp 411 14159 14160
intro 14161
+ 13492 128
* 362 14163
= 14164 0
* 391 0
+ 14166 393
* 13506 8
* 362 128
+ 14168 14169
= 14170 0
+ 76 393
+ 149 14169
= 14173 13173
refl 14172
law 14175
subst 14174 393 8 682 14176
+ 70 14169
= 14170 14178
refl 14167
law 14180
subst 14179 391 20 682 14181
subst 14171 14172 372 14177 14182
* 128 237
* 0 14184
* 113 237
+ 14185 14186
= 0 14170
+ 14185 393
* 237 362
* 8 14190
+ 14191 14169
+ 14191 0
= 14192 14193
* 0 362
= 367 14195
spec 72 237 682
spec 14196 113 14197
refl 14189
law 14199
subst 14194 393 14186 14198 14200
+ 0 14169
= 14170 14202
= 14168 0
* 14184 0
* 14190 8
= 14206 0
* 0 237
* 128 14208
* 8 362
* 237 14210
= 14211 0
* 0 128
* 14213 237
* 8 237
* 14215 0
* 8 369
= 14216 14217
spec 92 0 682
spec 91 128 14219
spec 14218 237 14220
* 395 237
* 13492 362
= 14223 14195
= 369 14208
spec 72 128 682
spec 14225 0 14226
refl 14222
law 14228
subst 14224 395 14213 14227 14229
= 0 14223
* 13492 0
* 237 65
= 14232 14233
* 13516 0
* 362 65
= 14235 14236
all 14237
spec 92 128 682
spec 14238 0 14239
spec 14234 237 14240
subst 14231 14222 14209 14241 14229
subst 14212 14222 14214 14230 14242
subst 14212 14214 14185 14221 14243
* 128 369
* 237 13516
= 14246 369
spec 14196 0 14197
refl 14245
law 14249
subst 14247 369 14208 14248 14250
* 14190 0
* 237 367
= 14252 14253
spec 14238 237 14239
spec 14254 0 14255
subst 14207 14245 14209 14251 14256
subst 14207 14209 14185 14244 14257
= 14168 70
spec 14196 128 14197
refl 14166
law 14261
subst 14259 391 14184 14260 14262
subst 14204 14205 14185 14258 14263
subst 14203 14166 14185 14264 14181
subst 14171 14189 14187 14201 14265
subst 14188 14167 14187 14266 14181
+ 14213 113
* 237 14268
+ 14215 128
* 362 14270
= 14271 0
* 237 14213
+ 14273 393
* 362 14215
+ 14275 14169
= 14276 0
= 14276 14202
= 14275 0
* 0 391
* 8 13506
= 14281 65
refl 14280
law 14283
subst 14282 391 14184 14260 14284
* 14208 128
* 14210 0
* 8 367
= 14287 14288
spec 91 237 14219
spec 14289 128 14290
* 369 128
* 13516 237
= 14293 14208
refl 14292
law 14295
subst 14294 369 14208 14248 14296
= 0 14293
* 13542 0
* 539 65
= 14299 14300
all 14301
spec 92 237 682
spec 14302 0 14303
spec 14237 128 14304
subst 14298 14292 14273 14305 14296
subst 14279 14292 14286 14297 14306
subst 14279 14286 14280 14291 14307
subst 14279 14280 14185 14285 14308
refl 14274
law 14310
subst 14278 14273 14185 14309 14311
subst 14277 14189 14187 14201 14312
+ 14215 0
* 362 14314
+ 14275 367
= 14315 14316
* 539 11
* 539 0
+ 13542 14319
= 14318 14320
all 14321
spec 80 237 682
spec 14322 14213 14323
spec 14317 113 14324
subst 14272 14274 14187 14313 14325
= 14164 367
+ 0 128
= 14163 14328
refl 396
law 14330
subst 14329 395 14213 14227 14331
refl 397
law 14333
subst 14327 396 14268 14332 14334
subst 14165 14269 14187 14326 14335
subst 14165 14187 14167 14267 14336
subst 14165 14167 372 14183 14337
intro 14338
intro 14339
gen 14340
gen 14341
gen 14342
gen 14343
gen 14344
gen 14345
mp 406 14162 14346
intro 14347
= 264 0
* 8 20
* 20 113
= 14351 76
refl 14350
law 14353
subst 14352 20 0 682 14354
= 264 13318
refl 383
law 14357
subst 14356 113 8 682 14358
subst 14349 14350 65 14355 14359
intro 14360
intro 14361
gen 14362
gen 14363
gen 14364
gen 14365
mp 390 14348 14366
intro 14367
+ 13542 237
+ 13516 128
+ 14369 14370
= 14371 0
* 363 0
+ 14373 365
* 8380 8
+ 14375 600
= 14376 0
+ 76 365
+ 149 600
= 14379 13173
refl 14378
law 14381
subst 14380 365 8 682 14382
+ 70 600
= 14376 14384
refl 14374
law 14386
subst 14385 363 20 682 14387
subst 14377 14378 372 14383 14388
+ 113 128
+ 14195 14390
+ 14208 14391
= 0 14376
+ 14208 14195
+ 14394 14390
* 8 539
+ 14210 14396
+ 14397 0
+ 14396 0
+ 14210 14399
= 14398 14400
* 20 539
+ 14402 8
+ 14403 0
+ 14402 11
= 14404 14405
all 14406
spec 26 14208 682
spec 14407 14195 14408
spec 14401 14390 14409
+ 14394 365
+ 14397 600
= 14412 14398
+ 0 237
= 645 14414
spec 18 128 682
spec 14415 113 14416
refl 14411
law 14418
subst 14413 365 14390 14417 14419
+ 0 600
= 14376 14421
= 14375 0
+ 237 362
* 14424 0
+ 362 539
* 14426 8
= 14427 0
+ 369 367
+ 13516 13542
= 14430 0
+ 14208 367
+ 14210 13542
+ 14210 0
= 14433 14434
* 0 539
= 14319 14436
spec 72 362 682
spec 14437 0 14438
refl 14432
law 14440
subst 14435 367 14195 14439 14441
+ 0 13542
= 14430 14443
refl 14429
law 14445
subst 14444 369 14208 14248 14446
subst 14431 14432 14394 14442 14447
* 14426 0
+ 367 14319
= 14449 14450
* 1922 0
+ 14319 65
= 14452 14453
all 14454
spec 86 237 682
spec 14455 362 14456
spec 14451 0 14457
subst 14428 14429 14394 14448 14458
= 14375 70
+ 0 539
= 635 14461
spec 18 362 682
spec 14462 237 14463
refl 14373
law 14465
subst 14460 363 14424 14464 14466
subst 14423 14425 14394 14459 14467
subst 14422 14373 14394 14468 14387
subst 14377 14411 14395 14420 14469
subst 14377 14395 14392 14410 14470
subst 14393 14374 14392 14471 14387
+ 14195 128
+ 14208 113
+ 14473 14474
+ 14396 237
+ 14210 128
+ 14476 14477
= 14478 0
+ 14208 14390
+ 14195 14480
+ 14396 14434
= 14482 14400
* 20 558
+ 14484 11
+ 14484 0
+ 8 14486
= 14485 14487
all 14488
spec 37 14195 682
spec 14489 14208 14490
spec 14483 14390 14491
+ 128 14474
+ 14195 14493
+ 237 14477
+ 14396 14495
= 14496 14399
= 14495 0
+ 14208 365
+ 14210 600
= 14500 14434
refl 14499
law 14502
subst 14501 365 14390 14417 14503
+ 237 14434
+ 14210 645
= 14505 14506
+ 362 11
+ 8 640
= 14508 14509
all 14510
spec 37 128 682
spec 14511 14208 14512
spec 14507 113 14513
subst 14498 14499 14480 14504 14514
refl 14494
law 14516
subst 14497 14493 14480 14515 14517
+ 14476 0
+ 14396 645
= 14519 14520
+ 14484 8
+ 14522 0
= 14523 14485
all 14524
spec 26 14195 682
spec 14525 128 14526
spec 14521 14474 14527
subst 14479 14494 14481 14518 14528
subst 14479 14481 14392 14492 14529
+ 14473 370
+ 14476 14370
= 14532 14519
= 14370 14328
refl 370
law 14535
subst 14534 369 14208 14248 14536
refl 14531
law 14538
subst 14533 370 14474 14537 14539
+ 0 14370
= 14371 14541
= 14369 14414
refl 368
law 14544
subst 14543 367 14195 14439 14545
refl 371
law 14547
subst 14542 368 14473 14546 14548
subst 14372 14531 14475 14540 14549
subst 14372 14475 14392 14530 14550
subst 14372 14392 14374 14472 14551
subst 14372 14374 372 14389 14552
intro 14553
intro 14554
gen 14555
gen 14556
gen 14557
gen 14558
gen 14559
gen 14560
gen 14561
mp 382 14368 14562
intro 14563
+ 809 8
= 0 14565
= 14565 0
= 14565 16
refl 356
law 14569
subst 14568 355 1 2777 14570
subst 14567 5 0 13420 14571
subst 14566 356 0 14572 14570
subst 281 0 356 14573 682
intro 14574
gen 14575
gen 14576
gen 14577
mp 361 14564 14578
intro 14579
spec 17 57 13145
= 0 6583
= 6583 0
s 2
s 1127
= 14585 185
refl 14584
law 14587
subst 14586 2 0 1240 14588
addS 0 1
law 14590
subst 14583 14584 185 14589 14591
refl 5818
law 14593
subst 14582 5818 185 14592 14594
subst 952 5818 221 14581 14595
gen 14596
mp 354 14580 14597
intro 14598
= 12621 28
refl 12572
law 14601
subst 14600 20 0 682 14602
+ 0 113
= 365 14604
refl 345
law 14606
subst 14605 113 8 682 14607
subst 3638 12572 11 14603 14608
intro 14609
intro 14610
gen 14611
gen 14612
gen 14613
gen 14614
mp 352 14599 14615
intro 14616
imp 196 95
spec 233 0 682
spec 232 8 14619
mp 14618 14620 682
mp 178 682 14621
intro 14622
dne 14623
intro 14624
gen 14625
gen 14626
mp 344 14617 14627
intro 14628
= 259 128
imp 14630 95
all 14631
imp 14632 95
imp 14633 307
imp 14634 95
= 113 20
imp 14636 95
imp 105 14637
= 236 237
imp 14639 95
all 14640
imp 14641 95
+ 274 113
= 14643 237
imp 14644 95
imp 14642 14645
imp 14646 95
= 547 362
imp 14648 95
all 14649
imp 14650 95
+ 13248 128
= 14652 362
imp 14653 95
imp 14651 14654
imp 14655 95
imp 2663 95
imp 40 14657
imp 14658 95
imp 13497 14659
imp 14656 14660
= 6494 539
imp 14662 95
all 14663
imp 14664 95
* 362 113
+ 14666 237
= 14667 539
imp 14668 95
imp 14665 14669
imp 14670 95
imp 2960 95
imp 280 14672
imp 14673 95
imp 13521 14674
imp 14671 14675
all 14676
* 539 128
+ 14678 20
= 14679 558
imp 14680 95
imp 13531 14681
imp 14682 95
imp 13547 13499
imp 14683 14684
all 14685
all 14686
spec 13578 8 13594
spec 14687 113 14688
spec 14677 0 14689
spec 14661 20 14690
mp 14647 14691 682
mp 13465 14692 682
mp 14636 682 682
intro 14694
intro 14695
mp 14638 14693 14696
intro 14697
dne 14698
intro 14699
mp 13465 14700 13611
mp 14636 682 14701
intro 14702
gen 14703
mp 13459 682 14704
intro 14705
dne 14706
intro 14707
mp 13460 14708 13625
intro 14709
mp 13068 14710 13633
intro 14711
= 1 113
imp 14713 95
= 5 128
imp 14715 95
all 14716
imp 14717 95
spec 13392 113 13393
spec 103 113 682
mp 14718 14719 14720
subst 183 1 113 682 1841
mp 13059 682 14722
intro 14723
mp 14714 14721 14724
mp 13064 13646 14725
mp 13463 14712 14726
intro 14727
mp 14633 682 682
mp 306 14729 682
intro 14730
mp 14635 14728 14731
mp 40 682 14732
intro 14733
gen 14734
mp 308 682 14735
intro 14736
dne 14737
intro 14738
mp 309 682 682
intro 14740
intro 14741
mp 311 682 14742
intro 14743
dne 14744
mp 309 14739 14745
intro 14746
mp 303 682 682
intro 14748
intro 14749
mp 311 682 14750
intro 14751
dne 14752
mp 303 14747 14753
intro 14754
mp 313 682 682
intro 14756
intro 14757
mp 315 682 14758
intro 14759
dne 14760
mp 299 14761 13399
mp 312 14755 14762
mp 105 682 14763
intro 14764
subst 4786 0 113 13419 4788
mp 295 682 682
intro 14767
intro 14768
mp 315 682 14769
intro 14770
dne 14771
mp 293 14772 682
subst 281 113 0 14766 14773
mp 105 682 14774
intro 14775
mp 13351 14765 14776
intro 14777
dne 14778
intro 14779
intro 14780
gen 14781
gen 14782
gen 14783
gen 14784
mp 340 14629 14785
intro 14786
= 237 185
imp 14788 95
all 14789
spec 226 128 682
= 221 258
imp 14792 95
all 14793
imp 14794 95
imp 1958 225
imp 14079 14796
spec 8235 160 8236
spec 14797 128 14798
spec 13788 20 13789
mp 13389 14800 13160
mp 14795 14799 14801
intro 13609
intro 14803
mp 268 682 14804
intro 14805
dne 14806
mp 263 14802 14807
mp 13243 14791 14808
= 128 20
imp 280 95
imp 14810 14811
imp 14812 95
= 236 9
imp 14814 95
all 14815
imp 14816 95
* 185 128
+ 14818 113
= 14819 362
imp 14820 95
imp 14817 14821
imp 14822 95
* 185 20
+ 14824 8
= 14825 362
imp 14826 95
imp 165 14827
imp 14828 95
= 114 237
imp 14830 95
all 14831
imp 14832 95
= 645 113
imp 14834 95
all 14835
imp 14836 95
= 640 8
imp 14838 95
all 14839
imp 14840 95
= 11 362
imp 14842 95
all 14843
imp 14844 95
imp 14845 2960
imp 14841 14846
spec 206 128 682
spec 14847 20 14848
= 259 160
imp 14850 95
all 14851
imp 14852 95
* 9 113
+ 14854 20
= 14855 539
+ 64 128
= 14857 539
imp 14858 1952
imp 14856 14859
imp 14853 14860
= 236 258
imp 14862 95
all 14863
imp 14864 95
* 160 8
+ 14866 113
= 14867 558
+ 13835 237
= 14869 558
imp 14870 196
imp 14868 14871
imp 14865 14872
all 14873
= 547 235
imp 14875 95
all 14876
imp 14877 95
+ 13852 128
= 14879 533
+ 416 20
= 14881 533
imp 14882 196
imp 14880 14883
imp 14878 14884
all 14885
all 14886
= 244 1929
= 247 1929
imp 14889 196
imp 14888 14890
imp 242 14891
all 14892
all 14893
all 14894
= 244 4838
= 247 4838
imp 14897 196
imp 14896 14898
imp 242 14899
all 14900
all 14901
all 14902
all 14903
spec 256 362 682
spec 14904 0 14905
spec 14895 8 14906
spec 14887 113 14907
spec 14874 20 14908
spec 14861 128 14909
mp 165 14910 682
mp 14826 14911 682
mp 14820 14912 682
mp 14837 14849 14913
= 547 160
imp 14915 95
all 14916
imp 14917 95
* 9 237
+ 14919 128
= 14920 539
+ 64 20
= 14922 539
imp 14923 14845
imp 14921 14924
imp 14918 14925
= 6494 258
imp 14927 95
all 14928
imp 14929 95
+ 14866 237
= 14931 558
+ 13835 113
= 14933 558
imp 14934 196
imp 14932 14935
imp 14930 14936
all 14937
= 541 235
imp 14939 95
all 14940
imp 14941 95
+ 13852 362
= 14943 533
imp 14944 14883
imp 14942 14945
all 14946
all 14947
spec 14895 113 14906
spec 14948 8 14949
spec 14938 128 14950
spec 14926 20 14951
mp 14817 14952 682
mp 14820 14953 682
mp 14826 14954 682
mp 14833 14914 14955
mp 14810 682 14956
+ 14818 8
= 14819 14958
= 14328 45
imp 14960 14810
= 14414 16
imp 14962 3811
all 14963
spec 49 113 682
spec 14964 8 14965
spec 14961 14818 14966
= 14920 0
= 14855 14922
refl 128
law 14970
subst 13261 128 20 14956 14971
refl 14825
law 14973
subst 14969 20 128 14972 14974
= 0 14855
subst 14976 14825 362 682 14974
subst 8747 14825 14958 14975 14977
subst 14968 362 14958 14978 682
mp 14959 14967 14979
mp 280 14957 14980
intro 14981
intro 14982
mp 14826 682 682
intro 14984
intro 14985
mp 14828 682 14986
intro 14987
dne 14988
mp 14826 14983 14989
intro 14990
mp 165 682 682
intro 14992
intro 14993
mp 14828 682 14994
intro 14995
dne 14996
mp 165 14991 14997
intro 14998
+ 13318 20
= 15000 539
imp 15001 95
imp 1507 15002
imp 15003 95
subst 15004 237 185 682 682
mp 14829 14999 15005
intro 15006
mp 14820 682 682
intro 15008
intro 15009
mp 14822 682 15010
intro 15011
dne 15012
mp 14820 15007 15013
intro 15014
mp 14817 682 682
intro 15016
intro 15017
mp 14822 682 15018
intro 15019
dne 15020
mp 14817 15015 15021
intro 15022
+ 14208 128
= 15024 539
imp 15025 95
imp 1963 15026
imp 15027 95
subst 15028 237 185 682 682
mp 14823 15023 15029
mp 14813 682 15030
intro 15031
gen 15032
mp 14790 14809 15033
intro 15034
dne 15035
intro 15036
intro 15037
gen 15038
gen 15039
gen 15040
gen 15041
gen 15042
gen 15043
mp 292 14787 15044
intro 15045
* 238 20
+ 15047 128
s 15048
+ 15049 0
= 15050 15048
imp 15051 95
all 15052
imp 15053 95
spec 173 244 682
* 238 8
+ 15056 113
+ 15057 0
= 15058 15048
imp 15059 95
all 15060
imp 15061 95
= 15050 15057
imp 15063 95
all 15064
imp 15065 95
* 6393 113
+ 15067 237
s 15068
+ 15069 0
* 6393 20
+ 15071 128
= 15070 15072
imp 15073 95
all 15074
imp 15075 95
+ 15072 0
= 15077 8
imp 15078 95
all 15079
imp 15080 95
= 15070 8
imp 15082 95
all 15083
imp 15084 95
imp 15081 15085
imp 15076 15086
* 540 128
+ 15088 362
s 15089
+ 15090 0
= 15091 20
imp 15092 95
all 15093
imp 15094 95
= 15091 8
imp 15096 95
all 15097
imp 15098 95
imp 109 15099
imp 15095 15100
all 15101
s 244
spec 126 15103 682
spec 15102 247 15104
spec 15087 244 15105
+ 15047 238
+ 15107 0
= 15108 15057
imp 15109 95
all 15110
imp 15111 95
= 15050 15107
imp 15113 95
all 15114
imp 15115 95
+ 15067 6393
= 15070 15117
imp 15118 95
all 15119
imp 15120 95
+ 15117 0
= 15122 8
imp 15123 95
all 15124
imp 15125 95
imp 15126 15085
imp 15121 15127
spec 15102 14099 15104
spec 15128 247 15129
+ 15047 235
+ 15131 0
= 15132 15107
imp 15133 95
all 15134
imp 15135 95
= 15050 15131
imp 15137 95
all 15138
imp 15139 95
+ 15067 238
= 15070 15141
imp 15142 95
all 15143
imp 15144 95
+ 15141 0
= 15146 8
imp 15147 95
all 15148
imp 15149 95
imp 15150 15085
imp 15145 15151
+ 243 258
spec 15102 15153 15104
spec 15152 14099 15154
= 15103 15153
= 15049 0
imp 15157 15085
spec 111 15103 682
spec 15158 15153 15159
= 0 15131
addS 243 113
law 15162
refl 15153
law 15164
subst 15161 15153 15103 15163 15165
mp 15156 15160 15166
mp 15140 15155 15167
+ 15047 0
= 15169 15047
imp 15170 95
all 15171
imp 15172 95
+ 15067 0
= 15174 15067
imp 15175 95
all 15176
imp 15177 95
+ 15067 8
= 15146 15179
imp 15180 95
all 15181
imp 15182 95
imp 1963 15183
imp 15178 15184
+ 15088 0
= 15186 15088
imp 15187 95
all 15188
imp 15189 95
+ 15088 20
+ 15191 0
+ 15088 8
= 15192 15193
imp 15194 95
all 15195
imp 15196 95
imp 109 15197
imp 15190 15198
all 15199
* 683 237
+ 15201 0
= 15202 113
imp 15203 95
all 15204
imp 15205 95
+ 15201 20
+ 15207 0
= 15208 136
imp 15209 95
all 15210
imp 15211 95
imp 109 15212
imp 15206 15213
all 15214
all 15215
spec 145 243 682
spec 15216 243 15217
spec 15200 258 15218
spec 15185 235 15219
spec 98 243 682
mp 15173 15220 15221
mp 242 15222 682
mp 15136 15168 15223
mp 15116 15130 15224
+ 15056 0
= 15226 15057
imp 15227 95
all 15228
imp 15229 95
= 15108 15056
imp 15231 95
all 15232
imp 15233 95
= 15122 15071
imp 15235 95
all 15236
imp 15237 95
+ 15071 0
= 15239 8
imp 15240 95
all 15241
imp 15242 95
imp 15243 15126
imp 15238 15244
+ 15088 540
+ 15246 0
= 15247 20
imp 15248 95
all 15249
imp 15250 95
= 15247 8
imp 15252 95
all 15253
imp 15254 95
imp 109 15255
imp 15251 15256
all 15257
spec 126 14099 682
spec 15258 246 15259
spec 15245 247 15260
* 238 160
+ 15262 0
= 15263 15056
imp 15264 95
all 15265
imp 15266 95
= 15108 15262
imp 15268 95
all 15269
imp 15270 95
* 6393 258
= 15122 15272
imp 15273 95
all 15274
imp 15275 95
+ 15272 0
= 15277 8
imp 15278 95
all 15279
imp 15280 95
imp 15281 15126
imp 15276 15282
spec 15258 14095 15259
spec 15283 246 15284
= 14099 14095
= 15107 0
imp 15287 15126
spec 111 14099 682
spec 15288 14095 15289
= 0 15262
mulS 235 8
law 15292
refl 14095
law 15294
subst 15291 14095 14099 15293 15295
mp 15286 15290 15296
mp 15271 15285 15297
= 547 238
imp 15299 95
all 15300
imp 15301 95
= 6494 6393
imp 15303 95
all 15304
imp 15305 95
* 6393 8
= 15277 15307
imp 15308 95
all 15309
imp 15310 95
imp 1507 15311
imp 15306 15312
= 541 540
imp 15314 95
all 15315
imp 15316 95
* 540 20
+ 15318 0
* 540 8
= 15319 15320
imp 15321 95
all 15322
imp 15323 95
imp 109 15324
imp 15317 15325
all 15326
= 684 113
imp 15328 95
all 15329
imp 15330 95
* 683 20
+ 15332 0
= 15333 149
imp 15334 95
all 15335
imp 15336 95
imp 109 15337
imp 15331 15338
all 15339
all 15340
spec 158 235 682
spec 15341 235 15342
spec 15327 9 15343
spec 15313 0 15344
spec 98 235 682
mp 15302 15345 15346
mp 178 15347 682
mp 15267 15298 15348
mp 15234 15261 15349
= 247 247
spec 15228 20 682
refl 247
law 15353
mp 15351 15352 15354
intro 15355
mp 15230 15350 15356
mp 15112 15225 15357
mp 15066 15106 15358
= 247 244
= 15057 0
imp 15361 15081
spec 111 247 682
spec 15362 244 15363
= 0 15048
refl 244
law 15366
subst 15365 244 237 682 15367
subst 15361 237 244 15368 682
mp 15360 15364 15369
mp 15062 15359 15370
mp 15054 15055 15371
intro 15372
mp 178 15373 14621
intro 15374
dne 15375
intro 15376
intro 15377
intro 15378
gen 15379
gen 15380
gen 15381
gen 15382
gen 15383
gen 15384
mp 257 15046 15385
intro 15386
imp 4786 95
spec 202 0 682
spec 201 8 15389
imp 122 95
imp 15391 510
spec 198 8 682
spec 15392 0 15393
mp 192 15394 682
mp 196 15390 15395
spec 4176 0 4177
subst 4786 0 8 682 4788
mp 105 15397 15398
mp 109 682 15399
intro 15400
mp 15388 15396 15401
intro 15402
gen 15403
gen 15404
mp 234 15387 15405
intro 15406
spec 190 0 682
mp 184 15408 13763
intro 15409
gen 15410
mp 227 15407 15411
intro 15412
mp 211 13138 682
intro 15414
intro 15415
gen 15416
gen 15417
gen 15418
mp 220 15413 15419
intro 15420
= 161 20
imp 15422 95
all 15423
imp 15424 95
spec 173 8 682
= 259 20
imp 15427 95
all 15428
imp 15429 95
imp 109 1507
imp 15430 15431
= 236 20
imp 15433 95
all 15434
imp 15435 95
imp 109 1958
imp 15436 15437
all 15438
spec 126 9 682
spec 15439 0 15440
spec 15432 8 15441
imp 282 1507
imp 122 15443
spec 202 8 682
spec 15444 0 15445
mp 109 15446 682
mp 179 15447 682
mp 178 15442 15448
mp 196 15449 682
mp 15425 15426 15450
intro 15451
dne 15452
intro 15453
intro 15454
gen 15455
gen 15456
mp 207 15421 15457
intro 15458
mp 184 15408 682
spec 7155 0 682
+ 235 8
= 15462 0
= 0 134
refl 136
law 15465
subst 15464 136 20 682 15466
subst 317 20 136 15467 13802
= 15462 129
+ 57 14604
+ 113 185
+ 128 9
= 0 15472
= 15472 0
+ 113 221
+ 128 724
= 15476 0
+ 57 114
+ 128 8
+ 57 15479
= 15480 221
= 129 14328
spec 18 113 682
spec 15482 0 15483
refl 15478
law 15485
subst 15481 114 14604 15484 15486
+ 128 221
+ 57 129
= 15488 15489
+ 237 11
+ 8 645
= 15491 15492
all 15493
spec 37 113 682
spec 15494 57 15495
spec 15490 0 15496
subst 15477 15478 15470 15487 15497
= 15472 129
refl 15471
law 15500
subst 15499 185 221 14596 15501
subst 15474 15475 15470 15498 15502
subst 15473 15471 15470 15503 15501
= 4721 0
= 4122 15489
+ 724 0
+ 57 11
= 15507 15508
all 15509
spec 26 57 682
spec 15510 113 15511
spec 15506 0 15512
subst 15505 15478 15470 15487 15513
= 15462 16
spec 15482 57 15483
s 2985
+ 128 1
s 15518
= 15519 185
refl 15517
law 15521
subst 15520 2985 113 2987 15522
addS 113 1
law 15524
subst 3654 15517 258 15523 15525
subst 9109 1981 258 15526 9111
subst 2224 1981 736 15516 15527
refl 259
law 15529
subst 15515 258 736 15528 15530
subst 15463 4117 15470 15514 15531
subst 15463 15470 15471 15504 15532
subst 15469 185 8 13830 15533
subst 15463 136 20 15468 15534
mp 15427 15461 15535
intro 15536
mp 7157 682 15537
intro 15538
gen 15539
mp 188 15460 15540
intro 15541
dne 15542
mp 15430 682 15543
intro 15544
= 113 114
= 0 2985
refl 2711
law 15548
subst 15547 2711 20 2713 15549
subst 15546 1 0 13761 15550
subst 632 28 8 682 15551
mp 40 682 15552
intro 15553
dne 15554
mp 15430 682 15555
intro 15556
mp 184 15545 15557
intro 15558
dne 15559
mp 15430 682 15560
intro 15561
gen 15562
mp 108 682 15563
intro 15564
dne 15565
intro 15566
intro 15567
gen 15568
gen 15569
mp 203 15459 15570
intro 15571
= 11 160
imp 15573 95
all 15574
imp 15575 95
imp 341 15576
all 15577
imp 198 15578
all 15579
imp 103 95
imp 15581 693
all 15582
ind 198
mp 103 682 13696
intro 15585
dne 15586
intro 15587
gen 15588
mp 15583 15584 15589
= 28 258
imp 15591 95
all 15592
imp 15593 95
= 11 235
imp 15595 95
all 15596
imp 15597 95
spec 167 0 682
spec 166 20 15599
spec 13140 0 682
imp 1948 14817
spec 167 20 682
spec 15602 0 15603
mp 122 15604 682
subst 1958 185 8 13830 15605
mp 15430 682 15606
intro 15607
mp 15391 15601 15608
mp 510 15600 15609
subst 15598 185 8 13830 15610
mp 15594 682 15611
intro 15612
gen 15613
mp 188 15460 15614
intro 15615
dne 15616
mp 15576 682 15617
intro 15618
= 11 258
imp 15620 95
all 15621
imp 15622 95
spec 103 9 682
subst 15623 1 0 13761 15624
mp 15576 682 15625
intro 15626
mp 184 15619 15627
intro 15628
dne 15629
intro 15630
gen 15631
intro 15632
gen 15633
mp 15580 15590 15634
mp 199 15572 15635
intro 15636
= 185 1
imp 15638 95
= 9 185
imp 15640 95
all 15641
imp 15642 95
imp 15639 15643
imp 190 15644
all 15645
imp 1835 95
= 1 185
imp 15648 95
all 15649
imp 15650 95
imp 15647 15651
ind 190
mp 1835 682 1841
intro 15654
dne 15655
intro 15656
mp 15652 15653 15657
= 185 185
spec 15641 0 682
refl 185
law 15661
mp 15659 15660 15662
intro 15663
intro 15664
intro 15665
gen 15666
mp 15646 15658 15667
mp 191 15637 15668
intro 15669
mp 178 15442 682
spec 110 8 4182
subst 494 8 0 682 4777
mp 4786 15672 15673
mp 196 15671 15674
mp 15425 15426 15675
intro 15676
intro 15677
gen 15678
gen 15679
mp 182 15670 15680
intro 15681
nz 0
law 15683
+ 8 185
= 15685 1127
= 1562 2
= 9 1
imp 15687 15688
+ 0 160
= 15690 16
imp 15691 6768
all 15692
spec 49 185 682
spec 15693 1 15694
spec 15689 8 15695
+ 20 9
= 15697 0
= 7320 0
= 0 2711
refl 1127
law 15701
subst 15700 1127 8 1129 15702
subst 15699 8 1127 15703 682
= 0 7320
= 2036 0
= 9698 221
spec 13327 0 13328
refl 15508
law 15709
subst 15707 11 16 15708 15710
+ 57 28
= 6415 15712
spec 15510 8 15511
spec 15713 0 15714
subst 15706 15508 12776 15711 15715
= 7320 16
spec 13327 57 13328
s 2711
= 15719 185
refl 14585
law 15721
subst 15720 1127 8 1129 15722
addS 8 1
law 15724
subst 6710 14585 9 15723 15725
subst 8314 6583 9 15726 8316
subst 958 6583 724 15718 15727
refl 10
law 15729
subst 15717 9 724 15728 15730
subst 15699 15507 12776 15716 15731
subst 15705 10 12776 15732 15730
+ 8 221
+ 20 724
= 15735 0
+ 20 221
= 15737 15712
+ 113 11
+ 8 114
= 15739 15740
all 15741
spec 37 8 682
spec 15742 57 15743
spec 15738 0 15744
subst 15736 15508 12776 15711 15745
= 15697 28
refl 15685
law 15748
subst 15747 185 221 14596 15749
subst 15698 15734 12776 15746 15750
subst 15698 12776 10 15733 15751
subst 15698 10 1127 15704 15752
mp 15686 15696 15753
mp 15638 15684 15754
mp 95 682 15755
intro 15756
gen 15757
mp 171 682 15758
intro 15759
dne 15760
intro 15761
gen 15762
mp 174 15682 15763
intro 15764
spec 14851 0 682
= 4915 185
= 0 136
refl 28
law 15769
subst 15768 28 8 682 15770
subst 494 8 28 15771 4777
+ 57 45
s 28
s 136
= 0 15775
= 15775 0
+ 45 57
+ 8 113
+ 15779 57
= 15780 0
+ 0 717
= 15734 15508
spec 37 0 682
spec 36 57 15784
spec 15783 20 15785
+ 0 6554
+ 8 1981
= 15788 11
= 114 14604
spec 18 20 682
spec 15790 57 15791
refl 15787
law 15793
subst 15789 6554 717 15792 15794
+ 15779 0
= 15796 15740
spec 26 0 682
spec 25 20 15798
spec 15797 57 15799
subst 15781 15787 15782 15795 15800
subst 15781 15782 15773 15786 15801
s 45
= 0 15780
+ 45 1
s 15805
+ 15779 1
s 15807
= 15808 185
add0 45
law 15810
refl 15806
law 15812
subst 15809 15805 45 15811 15813
addS 45 1
law 15815
subst 15781 15806 15803 15814 15816
refl 15778
law 15818
subst 15804 15778 15803 15817 15819
= 15775 185
spec 15790 0 15791
refl 15774
law 15823
subst 15821 28 45 15822 15824
subst 15777 15803 15778 15820 15825
subst 15777 15778 15773 15802 15826
subst 15776 15774 15773 15827 15824
+ 736 8
= 15829 0
+ 57 136
= 15831 221
refl 15712
law 15833
subst 15832 28 45 15822 15834
= 4117 15478
spec 15510 20 15511
spec 15836 0 15837
subst 15830 15712 15773 15835 15838
= 4915 16
= 0 1981
= 15517 185
refl 15719
law 15843
subst 15842 2711 20 2713 15844
addS 20 1
law 15846
subst 6716 15719 160 15845 15847
refl 6554
law 15849
subst 15841 6554 160 15848 15850
subst 1652 6554 717 15792 15851
refl 161
law 15853
subst 15840 160 717 15852 15854
subst 5358 6415 15773 15839 15855
subst 5358 15773 15774 15828 15856
subst 15767 28 8 15772 15857
mp 162 15766 15858
intro 15859
mp 14853 682 15860
intro 15861
gen 15862
mp 108 682 15863
intro 15864
dne 15865
intro 15866
gen 15867
gen 15868
mp 168 15765 15869
intro 15870
+ 393 0
= 15872 147
imp 15873 95
all 15874
imp 15875 95
+ 14169 0
= 15877 393
imp 15878 95
all 15879
imp 15880 95
* 8 113
+ 15882 395
+ 393 15883
= 15884 147
spec 15879 15883 682
* 20 128
+ 15887 70
+ 14169 15888
= 15889 13318
= 0 3817
refl 4127
law 15892
subst 15891 4127 128 682 15893
subst 13261 128 4127 15894 14971
* 3817 8
+ 15887 15896
+ 14169 15897
* 3817 0
= 15898 15899
= 0 15479
refl 114
law 15902
subst 15901 114 20 682 15903
subst 317 20 114 15904 13802
= 15898 0
+ 15882 14186
+ 14208 15907
+ 70 15908
* 4127 114
* 3817 15479
= 0 15911
= 15911 0
+ 8 237
* 15914 14604
+ 20 362
+ 8 128
* 15916 15917
= 15918 0
+ 70 15882
+ 14208 14186
+ 15920 15921
+ 14350 15887
* 128 362
+ 14210 15924
+ 15923 15925
= 15926 0
+ 15882 15921
+ 70 15928
+ 15887 15925
+ 14350 15930
+ 14350 0
= 15931 15932
+ 15887 14434
+ 15887 0
+ 14210 15935
= 15934 15936
+ 14186 11
+ 14186 0
+ 8 15939
= 15938 15940
all 15941
spec 37 15882 682
spec 15942 14208 15943
spec 15937 14186 15944
refl 15929
law 15946
subst 15933 15928 15908 15945 15947
+ 15923 0
+ 14350 15935
= 15949 15950
+ 14351 8
+ 15952 0
+ 14351 11
= 15953 15954
all 15955
spec 26 70 682
spec 15956 15882 15957
spec 15951 15921 15958
subst 15927 15929 15909 15948 15959
* 8 14604
* 237 14604
+ 15961 15962
* 20 15917
* 362 15917
+ 15964 15965
= 15966 0
+ 15920 15962
+ 15923 15965
= 15969 15949
= 15965 0
+ 369 393
+ 13516 14169
= 15973 0
+ 14208 393
+ 14210 14169
= 15976 14434
refl 15975
law 15978
subst 15977 393 14186 14198 15979
= 15973 14202
refl 15972
law 15982
subst 15981 369 14208 14248 15983
subst 15974 15975 15921 15980 15984
* 362 11
+ 13516 367
= 15986 15987
spec 14322 0 14323
spec 15988 113 15989
subst 15971 15972 15921 15985 15990
refl 15968
law 15992
subst 15970 15962 15921 15991 15993
+ 0 15965
= 15966 15995
= 15964 0
+ 65 15882
+ 75 15887
+ 0 15887
= 15999 16000
= 76 13313
spec 72 8 682
spec 16002 0 16003
refl 15998
law 16005
subst 16001 65 70 16004 16006
* 113 11
+ 149 304
= 16008 16009
all 16010
spec 80 8 682
spec 16011 0 16012
spec 78 113 16013
subst 15997 15998 15920 16007 16014
refl 15963
law 16016
subst 15996 15961 15920 16015 16017
subst 15967 15968 15922 15994 16018
* 15916 0
+ 76 367
= 16020 16021
* 136 0
+ 304 65
= 16023 16024
all 16025
spec 86 8 682
spec 16026 237 16027
spec 16022 14604 16028
subst 15919 15963 15922 16019 16029
subst 15919 15922 15909 15960 16030
* 15914 114
* 15916 15479
= 16033 16020
refl 16032
law 16035
subst 16034 114 14604 15484 16036
* 0 15479
= 15911 16038
spec 8503 8 8504
refl 15910
law 16041
subst 16039 4127 15914 16040 16042
subst 15913 16032 15915 16037 16043
subst 15913 15915 15909 16031 16044
subst 15912 15910 15909 16045 16042
+ 14208 15882
+ 70 16047
+ 14186 16048
+ 14210 15887
+ 14350 16050
+ 15924 16051
= 16052 0
+ 14186 16047
+ 70 16054
+ 15924 16050
+ 14350 16056
= 16057 15932
= 16056 0
+ 14186 15882
+ 14208 16060
+ 15924 15887
+ 14210 16062
= 16063 14434
+ 15924 0
+ 0 15924
= 16065 16066
spec 18 14186 682
spec 16067 15882 16068
refl 16061
law 16070
subst 16064 16060 15907 16069 16071
+ 15924 14434
+ 14210 16065
= 16073 16074
* 237 539
+ 16076 11
+ 16076 0
+ 8 16078
= 16077 16079
all 16080
spec 37 14186 682
spec 16081 14208 16082
spec 16075 15882 16083
subst 16059 16061 15908 16072 16084
refl 16055
law 16086
subst 16058 16054 15908 16085 16087
+ 15924 15932
+ 14350 16065
= 16089 16090
spec 16081 70 16082
spec 16091 16047 16092
subst 16053 16055 15909 16088 16093
* 4127 0
+ 15882 16095
+ 14186 16096
+ 15924 15897
= 16098 16065
= 15897 0
+ 70 14208
+ 15882 16101
+ 14350 14210
+ 15887 16103
= 16104 0
+ 15882 14208
+ 70 16106
+ 15887 14210
+ 14350 16108
= 16109 15932
= 15935 16000
spec 18 15882 682
spec 16111 14208 16112
refl 16107
law 16114
subst 16110 16106 16047 16113 16115
+ 15887 15932
= 16117 15950
spec 15942 70 15943
spec 16118 14208 16119
subst 16105 16107 16048 16116 16120
= 15897 15935
= 15896 0
* 15914 0
* 15916 8
= 16125 0
+ 65 369
+ 75 13516
= 16128 0
+ 70 369
+ 14350 13516
= 16131 15932
refl 16130
law 16133
subst 16132 369 14208 14248 16134
+ 0 13516
= 16128 16136
refl 16127
law 16138
subst 16137 65 70 16004 16139
subst 16129 16130 16101 16135 16140
spec 16022 0 16028
subst 16126 16127 16101 16141 16142
= 15896 70
refl 16095
law 16145
subst 16144 4127 15914 16040 16146
subst 16123 16124 16101 16143 16147
refl 16096
law 16149
subst 16122 16095 16101 16148 16150
subst 16100 16102 16048 16121 16151
refl 16097
law 16153
subst 16099 16096 16048 16152 16154
+ 0 15897
= 15898 16156
+ 393 16096
refl 16158
law 16159
subst 16157 393 14186 14198 16160
subst 15906 16097 16049 16155 16161
subst 15906 16049 15909 16094 16162
subst 15906 15909 15910 16046 16163
subst 15900 114 20 15905 16164
subst 15890 4127 128 15895 16165
mp 15885 15886 16166
intro 16167
mp 15881 682 16168
intro 16169
gen 16170
mp 117 682 16171
intro 16172
dne 16173
mp 15876 682 16174
intro 16175
gen 16176
mp 132 682 16177
intro 16178
dne 16179
intro 16180
intro 16181
gen 16182
gen 16183
gen 16184
gen 16185
mp 159 15871 16186
intro 16187
+ 237 113
+ 16189 0
= 16190 134
imp 16191 95
all 16192
imp 16193 95
+ 362 128
+ 16195 0
= 16196 16189
imp 16197 95
all 16198
imp 16199 95
+ 16189 11
= 16201 134
spec 16198 11 682
+ 16195 21
= 16204 14604
= 16204 4732
= 16204 0
+ 113 237
+ 8 16208
+ 0 16209
+ 4127 114
+ 3817 15479
= 0 16212
= 16212 0
+ 15914 14604
+ 15916 15917
= 16216 0
+ 0 16208
+ 8 16218
spec 15742 0 15743
spec 35 16208 16220
+ 237 14604
+ 8 16222
+ 362 15917
+ 20 16224
= 16225 28
= 16224 0
+ 0 16189
+ 8 16195
= 16229 11
spec 8503 113 8504
refl 16228
law 16232
subst 16230 16189 16208 16231 16233
+ 539 11
+ 8 635
= 16235 16236
all 16237
spec 37 237 682
spec 16238 0 16239
spec 14510 113 16240
subst 16227 16228 16218 16234 16241
refl 16223
law 16243
subst 16226 16222 16218 16242 16244
+ 15916 0
+ 20 640
= 16246 16247
+ 136 0
= 16249 15739
all 16250
spec 26 8 682
spec 16251 237 16252
spec 16248 14604 16253
subst 16217 16223 16219 16245 16254
subst 16217 16219 16210 16221 16255
+ 15914 114
+ 15916 15479
= 16258 16246
refl 16257
law 16260
subst 16259 114 14604 15484 16261
+ 0 15479
= 16212 16263
refl 16211
law 16265
subst 16264 4127 15914 16040 16266
subst 16214 16257 16215 16262 16267
subst 16214 16215 16210 16256 16268
subst 16213 16211 16210 16269 16266
+ 16208 16
+ 128 362
+ 16272 12572
= 16273 0
+ 0 15914
+ 113 16275
+ 8 15916
+ 128 16277
= 16278 0
+ 113 15914
+ 0 16280
+ 128 15916
+ 8 16282
= 16283 11
+ 128 28
+ 20 129
= 16285 16286
spec 15494 8 15495
spec 16287 237 16288
refl 16281
law 16290
subst 16284 16280 16209 16289 16291
+ 128 11
+ 8 129
= 16293 16294
spec 15494 0 15495
spec 16295 15914 16296
subst 16279 16281 16210 16292 16297
+ 237 16
+ 113 16299
+ 362 12572
+ 128 16301
= 16302 129
= 16301 0
+ 0 4127
+ 8 3817
= 16306 11
refl 16305
law 16308
subst 16307 4127 15914 16040 16309
spec 14510 8 16240
subst 16304 16305 16275 16310 16311
refl 16300
law 16313
subst 16303 16299 16275 16312 16314
+ 16272 0
+ 128 640
= 16316 16317
+ 4127 0
= 16319 15491
all 16320
spec 26 113 682
spec 16321 237 16322
spec 16318 16 16323
subst 16274 16300 16276 16315 16324
subst 16274 16276 16210 16298 16325
+ 16208 11
+ 16272 21
= 16328 16316
refl 16327
law 16330
subst 16329 11 16 15708 16331
+ 0 21
= 16204 16333
refl 16201
law 16335
subst 16334 16189 16208 16231 16336
subst 16207 16327 16271 16332 16337
subst 16207 16271 16210 16326 16338
subst 16207 16210 16211 16270 16339
subst 16206 114 20 15905 16340
subst 16205 4127 128 15895 16341
mp 16202 16203 16342
intro 16343
mp 16200 682 16344
intro 16345
gen 16346
mp 117 682 16347
intro 16348
dne 16349
mp 16194 682 16350
intro 16351
gen 16352
mp 132 682 16353
intro 16354
dne 16355
intro 16356
intro 16357
gen 16358
gen 16359
gen 16360
gen 16361
mp 146 16188 16362
intro 16363
= 129 20
imp 16365 95
all 16366
imp 16367 95
= 16293 20
spec 14835 11 682
+ 237 21
= 16371 0
= 16371 16
= 0 3965
refl 15479
law 16375
subst 16374 15479 113 682 16376
refl 113
law 16378
subst 13223 113 15479 16377 16379
+ 0 15917
+ 15479 0
+ 3965 8
= 0 16383
= 16383 0
+ 15917 0
+ 20 237
+ 16387 8
= 16388 0
+ 8 14328
spec 35 128 16220
+ 20 4127
= 16392 28
spec 14415 0 14416
refl 16294
law 16395
subst 16393 129 14328 16394 16396
+ 16387 0
+ 20 645
= 16398 16399
spec 16251 128 16252
spec 16400 0 16401
subst 16389 16294 16390 16397 16402
subst 16389 16390 16381 16391 16403
= 16383 16
spec 14415 8 14416
refl 16382
law 16407
subst 16405 15479 15917 16406 16408
subst 16385 16386 16381 16404 16409
subst 16384 16382 16381 16410 16408
+ 128 16
+ 237 12572
= 16413 0
+ 8 3965
= 16415 11
refl 16263
law 16417
subst 16416 15479 15917 16406 16418
spec 14511 0 14512
spec 15493 8 16420
subst 16414 16263 16381 16419 16421
= 16371 645
refl 16293
law 16424
subst 16423 11 16 15708 16425
subst 16372 16412 16381 16422 16426
subst 16372 16381 16382 16411 16427
subst 16373 15479 113 16380 16428
subst 16372 114 20 15905 16429
mp 16369 16370 16430
intro 16431
mp 14837 682 16432
intro 16433
gen 16434
mp 117 682 16435
intro 16436
dne 16437
mp 16368 682 16438
intro 16439
gen 16440
mp 117 682 16441
intro 16442
dne 16443
intro 16444
intro 16445
gen 16446
gen 16447
gen 16448
mp 127 16364 16449
intro 16450
= 1127 0
spec 107 1 682
= 2711 0
subst 16454 8 0 682 1129
mp 16452 16453 16455
intro 16456
intro 16457
gen 16458
gen 16459
mp 112 16451 16460
intro 16461
spec 101 0 682
mp 6 16463 13420
intro 16464
gen 16465
mp 104 16462 16466
intro 16467
spec 96 1 682
mp 3 16469 1240
intro 16470
gen 16471
mp 99 16468 16472
intro 16473
* 75 185
* 8 185
* 20 16476
= 16475 16477
imp 90 16478
all 16479
* 65 1
* 8 51
= 16481 16482
ind 90
* 75 1
= 16485 0
= 13107 76
= 0 13103
mul0 0
law 16489
refl 51
law 16491
subst 16488 51 1 16490 16492
refl 13103
law 16494
subst 16487 1 51 16493 16495
= 0 13107
subst 16497 13103 1 13112 16495
subst 1830 13103 16482 16496 16498
mul0 65
law 16500
subst 16486 1 16482 16499 16501
mp 16483 16484 16502
* 383 9
= 16504 0
+ 88 75
* 383 8
+ 16507 383
= 16508 0
+ 89 75
* 113 75
+ 16511 383
= 16512 0
+ 65 8
* 20 16514
+ 75 20
* 113 16516
= 16517 304
* 20 9
= 0 16519
mulS 8 0
law 16521
refl 16476
law 16523
subst 16520 16476 16514 16522 16524
refl 16515
law 16526
subst 16518 16514 16476 16525 16527
= 0 16517
* 113 430
+ 16511 304
= 16530 16531
* 128 11
+ 274 395
= 16533 16534
all 16535
spec 80 20 682
spec 16536 65 16537
spec 16532 8 16538
subst 16529 16515 16510 16539 16527
subst 16513 16515 16477 16528 16540
+ 0 383
= 16508 16542
refl 16506
law 16544
subst 16543 88 89 682 16545
subst 16509 16510 16477 16541 16546
mulS 75 0
law 16548
subst 16505 16506 16477 16547 16549
intro 16550
gen 16551
mp 16480 16503 16552
gen 16553
gen 16554
mp 93 16474 16555
intro 16556
* 345 8
= 16558 0
* 0 21
* 8 345
= 16561 0
+ 13313 70
+ 15882 14350
= 16564 0
+ 76 70
+ 149 14350
= 16567 13173
spec 72 0 682
spec 71 8 16569
refl 16566
law 16571
subst 16568 70 65 16570 16572
+ 0 14350
= 16564 16574
spec 71 20 16569
refl 16563
law 16577
subst 16575 13313 76 16576 16578
subst 16565 16566 83 16573 16579
* 8 114
+ 15882 65
= 16581 16582
spec 80 0 682
spec 79 20 16584
spec 16583 8 16585
subst 16562 16563 83 16580 16586
* 345 0
* 0 345
= 16588 16589
spec 72 21 682
spec 16590 0 16591
subst 16559 16560 83 16587 16592
gen 16593
gen 16594
gen 16595
mp 87 16557 16596
intro 16597
* 20 15685
* 20 185
+ 75 16600
= 16599 16601
imp 78 16602
all 16603
* 8 2
+ 65 13103
= 16605 16606
ind 78
* 20 1127
= 16609 0
= 75 0
+ 65 1
+ 75 1
= 16613 430
refl 16612
law 16615
subst 16614 1 13103 16498 16616
= 0 16613
add0 65
law 16619
subst 16618 16612 65 16620 16616
subst 16611 16612 16606 16617 16621
= 16609 76
refl 16605
law 16624
subst 16623 2 0 1240 16625
subst 16610 65 16606 16622 16626
mp 16607 16608 16627
* 113 15697
= 16629 0
* 20 12
* 113 4845
= 16632 0
+ 74 20
* 113 21
+ 16635 113
= 16636 0
+ 77 20
+ 383 149
+ 16639 113
= 16640 0
+ 76 20
+ 75 16642
+ 149 113
+ 383 16644
= 16645 450
* 113 9
= 0 16647
mulS 20 0
law 16649
refl 16600
law 16651
subst 16648 16600 16642 16650 16652
refl 16643
law 16654
subst 16646 16642 16600 16653 16655
+ 16639 0
+ 383 13173
= 16657 16658
+ 13478 0
+ 264 11
= 16660 16661
all 16662
spec 26 75 682
spec 16663 76 16664
spec 16659 20 16665
subst 16641 16643 16601 16656 16666
= 16636 14604
refl 16634
law 16669
subst 16668 74 77 682 16670
subst 16637 16638 16601 16667 16671
mulS 20 11
law 16673
subst 16633 16634 16601 16672 16674
= 16629 304
addS 8 0
law 16677
refl 16599
law 16679
subst 16676 15685 12 16678 16680
subst 16630 16631 16601 16675 16681
intro 16682
gen 16683
mp 16604 16628 16684
gen 16685
gen 16686
mp 81 16598 16687
intro 16688
* 185 8
= 16476 16690
imp 71 16691
all 16692
= 51 54
ind 71
= 13103 0
= 0 786
refl 54
law 16698
subst 16697 54 1 1141 16699
subst 16696 1 54 16700 16490
mp 16694 16695 16701
= 16519 0
= 16516 0
+ 70 8
* 9 20
= 0 16706
spec 68 0 682
spec 67 8 16708
refl 16690
law 16710
subst 16707 16690 16705 16709 16711
= 16516 45
refl 16514
law 16714
subst 16713 65 70 682 16715
subst 16704 16705 16690 16712 16716
subst 16703 16514 16690 16717 16522
intro 16718
gen 16719
mp 16693 16702 16720
gen 16721
mp 73 16689 16722
intro 16723
* 9 185
+ 16476 185
= 16725 16726
imp 67 16727
all 16728
+ 51 1
= 13970 16730
ind 67
= 13974 0
= 0 13104
add0 51
law 16735
refl 16730
law 16737
subst 16734 16730 51 16736 16738
subst 1830 51 16730 16739 16493
subst 16733 1 16730 16740 13978
mp 16731 16732 16741
* 160 9
= 16743 0
+ 14866 160
= 16745 0
+ 66 9
+ 75 8
+ 16748 160
= 16749 0
+ 66 8
s 16751
+ 16748 20
s 16753
= 16754 0
+ 16514 0
s 16756
+ 16516 8
s 16758
= 16759 0
+ 16514 185
+ 16516 9
= 16762 1562
refl 16761
law 16764
subst 16763 16514 16476 16525 16765
= 0 16762
addS 16514 0
law 16768
subst 16767 16761 16757 16769 16765
subst 16760 16761 16726 16766 16770
= 16754 185
+ 16748 0
+ 430 8
= 16773 16774
+ 13411 0
+ 450 8
= 16776 16777
all 16778
spec 32 65 682
spec 16779 0 16780
spec 16775 8 16781
refl 16752
law 16783
subst 16772 16751 16756 16782 16784
subst 16755 16757 16726 16771 16785
addS 66 8
law 16787
subst 16750 16752 16726 16786 16788
= 16745 15690
subst 16790 64 66 682 14114
subst 16746 16747 16726 16789 16791
mulS 9 0
law 16793
subst 16744 14112 16726 16792 16794
intro 16795
gen 16796
mp 16729 16742 16797
gen 16798
mp 69 16724 16799
intro 16800
* 57 185
= 16802 185
imp 62 16803
all 16804
ind 62
mul0 57
law 16807
mp 11095 16806 16808
* 57 9
= 16810 0
= 784 0
s 1043
s 976
= 16814 0
s 61
s 779
= 16817 185
refl 16816
law 16819
subst 16818 61 0 682 16820
= 16814 185
add0 61
law 16823
refl 16813
law 16825
subst 16822 1043 61 16824 16826
subst 16815 16816 185 16821 16827
addS 61 1
law 16829
subst 16812 16813 185 16828 16830
mulS 57 0
law 16832
subst 16811 882 185 16831 16833
intro 16834
gen 16835
mp 16805 16809 16836
mp 63 16801 16837
intro 16838
* 8 57
= 16840 0
+ 51 0
+ 13103 8
= 16843 0
= 16843 16
refl 16842
law 16846
subst 16845 51 1 16490 16847
subst 16844 5 0 13420 16848
mulS 0 1
law 16850
subst 16841 16842 0 16849 16851
gen 16852
mp 60 16839 16853
intro 16854
* 1 185
= 16856 1
imp 55 16857
all 16858
* 1 1
= 16860 1
ind 55
mul0 1
law 16863
mp 16861 16862 16864
* 1 9
= 16866 0
= 1154 0
add0 54
law 16869
subst 16868 54 1 682 16870
mulS 1 0
law 16872
subst 16867 1199 1 16871 16873
intro 16874
gen 16875
mp 16859 16865 16876
mp 56 16855 16877
intro 16878
gen 16490
mp 53 16879 16880
intro 16881
= 114 28
imp 16883 14636
= 129 11
imp 16885 623
all 16886
spec 43 20 682
spec 16887 8 16888
spec 16884 0 16889
= 136 0
= 15779 0
subst 16892 16 11 13146 682
subst 16891 45 11 16893 15822
mp 39 16890 16894
intro 16895
gen 16896
gen 16897
gen 16898
mp 50 16882 16899
intro 16900
+ 20 185
= 16902 15685
imp 16903 40
imp 41 16904
all 16905
= 1127 2
imp 16907 105
ind 41
subst 16454 2 0 1240 682
subst 281 1127 0 16910 15703
intro 16911
mp 16908 16909 16912
= 15774 12
inj 28 11
law 16915
+ 113 9
= 16917 0
subst 16918 15685 12 16678 682
= 0 16917
addS 20 0
law 16921
refl 16902
law 16923
subst 16920 16902 15774 16922 16924
subst 15777 16902 12 16919 16925
mp 16914 16916 16926
mp 39 682 16927
intro 16928
intro 16929
gen 16930
mp 16906 16913 16931
gen 16932
gen 16933
mp 44 16901 16934
intro 16935
+ 113 21
= 16937 0
+ 345 8
= 16939 0
+ 12572 0
+ 12621 0
+ 20 114
= 16942 16943
spec 16251 20 16252
spec 16944 0 16945
= 16939 16
spec 15790 8 15791
refl 22
law 16949
subst 16947 21 12572 16948 16950
subst 16940 16941 34 16946 16951
= 0 16939
+ 113 28
= 1868 16954
= 16382 16293
all 16956
spec 26 20 682
spec 16957 8 16958
spec 16955 0 16959
subst 16953 22 23 16960 16950
subst 16938 22 34 16952 16961
gen 16962
gen 16963
gen 16964
mp 38 16936 16965
intro 16966
+ 20 16
+ 136 20
= 0 16969
spec 16957 0 16958
spec 16250 8 16971
refl 29
law 16973
subst 16970 29 16968 16972 16974
= 16937 114
refl 23
law 16977
subst 16976 11 16 15708 16978
subst 16938 16968 29 16975 16979
subst 16940 23 29 16980 16960
gen 16981
gen 16982
gen 16983
mp 33 16967 16984
intro 16985
+ 21 185
+ 20 15685
= 16987 16988
imp 24 16989
all 16990
+ 11 1
+ 8 2
= 16992 16993
ind 24
+ 21 1
= 16996 0
= 21 28
= 0 1127
refl 2
law 17000
subst 16999 2 0 1240 17001
refl 11
law 17003
subst 16998 0 2 17002 17004
add0 11
law 17006
subst 16997 11 16993 17005 17007
mp 16994 16995 17008
+ 345 9
= 17010 0
s 22
s 16939
= 17013 0
s 23
s 16937
= 17016 0
+ 20 12
+ 113 4845
= 17019 114
= 0 15697
subst 17021 15685 12 16678 15749
refl 17018
law 17023
subst 17020 12 15685 17022 17024
= 0 17019
addS 20 11
law 17027
subst 17026 17018 17015 17028 17024
subst 17017 17018 16988 17025 17029
= 17013 185
refl 17012
law 17032
subst 17031 22 23 682 17033
subst 17014 17015 16988 17030 17034
addS 21 0
law 17036
subst 17011 17012 16988 17035 17037
intro 17038
gen 17039
mp 16991 17009 17040
gen 17041
gen 17042
mp 27 16986 17043
intro 17044
+ 185 8
= 15685 17046
imp 17 17047
all 17048
= 2 5
ind 17
= 0 1121
refl 5
law 17053
subst 17052 5 0 13420 17054
subst 16452 0 5 17055 1240
mp 17050 17051 17056
= 4845 0
s 16
+ 9 20
= 0 17060
spec 14 0 682
spec 13 8 17062
refl 17046
law 17064
subst 17061 17046 17059 17063 17065
= 4845 185
refl 12
law 17068
subst 17067 11 16 682 17069
subst 17058 17059 17046 17066 17070
subst 15698 12 17046 17071 16678
intro 17072
gen 17073
mp 17049 17057 17074
gen 17075
mp 19 17045 17076
intro 17077
s 15685
= 769 17079
imp 13 17080
all 17081
+ 185 1
= 17083 14584
ind 13
+ 9 1
= 17086 0
subst 15640 0 2 17002 15662
add0 185
law 17089
subst 17087 185 14584 17088 17090
mp 17084 17085 17091
s 10
s 7320
= 17094 0
s 12
s 4845
= 17097 185
refl 17096
law 17099
subst 17098 12 15685 17022 17100
= 17094 185
refl 17093
law 17103
subst 17102 10 12 682 17104
subst 17095 17096 17079 17101 17105
addS 9 0
law 17107
subst 783 17093 17079 17106 17108
intro 17109
gen 17110
mp 17082 17092 17111
gen 17112
mp 15 17078 17113
intro 17114
+ 1 185
= 17116 185
imp 6 17117
all 17118
ind 6
mp 982 17120 1246
+ 1 9
= 17122 0
= 1512 185
refl 1563
law 17125
subst 17124 5 0 682 17126
addS 1 0
law 17128
subst 17123 1563 185 17127 17129
intro 17130
gen 17131
mp 17119 17121 17132
mp 7 17115 17133
intro 17134
gen 1240
mp 4 17135 17136"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n2) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n1) → False)) → False) → (((Nat.succ 0) + n3) = n1)) → ((((∀ n9 : Nat, (((n1 + n9) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = (Nat.succ 0))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n4) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n5 = (n3 + n4))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n9 : Nat, (((((n0 + (Nat.succ 0)) * n9) + n5) = (n3 + n4)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = 0) → False)) → False) → (((n0 + (Nat.succ 0)) + n6) = 0)) → ((((∀ n9 : Nat, (((0 + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = (Nat.succ 0)) → False)) → False) → (((n0 + (Nat.succ 0)) + n7) = (Nat.succ 0))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((n0 + (Nat.succ 0)) + n9) = (n3 + n4)) → False)) → False) → (((n0 + (Nat.succ 0)) + n8) = (n3 + n4))) → ((((∀ n9 : Nat, ((((n3 + n4) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (n8 = 0)) → False)) → False) → (((∀ n9 : Nat, ((((Nat.succ n1) + n9) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n2) → False) → (n5 = n1))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n2) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n2) = 0))))) → ((((∃ n9 : Nat, (((Nat.succ 0) + n9) = n1)) → (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n9 : Nat, ((n1 + n9) = (Nat.succ 0))) → (n3 = 0))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = (Nat.succ 0))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n4) = (Nat.succ 0)))))) → (((((n0 + (Nat.succ 0)) = 0) → (n5 = (n3 + n4))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (n0 + (Nat.succ 0)))) ∧ (∃ n9 : Nat, ((((n0 + (Nat.succ 0)) * n9) + n5) = (n3 + n4)))))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = 0)) → (((n0 + (Nat.succ 0)) + n6) = 0)) ∧ ((∃ n9 : Nat, ((0 + n9) = (n0 + (Nat.succ 0)))) → (n6 = 0))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = (Nat.succ 0))) → (((n0 + (Nat.succ 0)) + n7) = (Nat.succ 0))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = (n0 + (Nat.succ 0)))) → (n7 = 0))) → ((((∃ n9 : Nat, (((n0 + (Nat.succ 0)) + n9) = (n3 + n4))) → (((n0 + (Nat.succ 0)) + n8) = (n3 + n4))) ∧ ((∃ n9 : Nat, (((n3 + n4) + n9) = (n0 + (Nat.succ 0)))) → (n8 = 0))) → ((∃ n9 : Nat, (((Nat.succ n1) + n9) = (n0 + (Nat.succ 0)))) → (((n1 = n2) → False) → (n5 = n1))))))))))))))))))) :=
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
