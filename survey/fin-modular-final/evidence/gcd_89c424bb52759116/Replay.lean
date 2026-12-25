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
v n0
+ 3 4
v n5
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n2
+ 12 2
v n1
+ 13 14
v n4
= 15 16
imp 11 17
+ 6 4
= 19 3
imp 20 8
all 21
imp 22 8
= 14 1
imp 23 24
imp 25 8
imp 18 26
imp 27 8
+ 16 2
+ 29 4
= 30 6
imp 31 8
all 32
imp 33 8
= 5 16
imp 34 35
= 19 29
imp 37 8
all 38
imp 39 8
= 4 1
imp 40 41
imp 42 8
imp 36 43
imp 44 8
s 16
+ 46 4
= 47 6
imp 48 8
all 49
imp 50 8
s 0
+ 52 4
= 53 6
imp 54 8
all 55
imp 56 8
+ 16 4
= 58 0
imp 59 8
all 60
imp 61 8
+ 12 4
= 63 14
imp 64 8
all 65
imp 66 8
imp 62 67
imp 57 68
imp 51 69
imp 45 70
imp 28 71
all 72
all 73
all 74
all 75
all 76"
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
= 28 96
imp 171 83
all 172
imp 173 83
imp 174 155
imp 101 145
imp 176 83
imp 175 177
imp 178 83
= 11 96
imp 180 83
all 181
imp 182 83
imp 179 183
all 184
all 185
all 186
= 10 20
imp 188 83
all 189
imp 190 83
imp 154 191
all 192
all 193
imp 166 83
imp 195 158
all 196
all 197
= 96 8
= 20 0
+ 96 20
= 201 11
imp 200 202
imp 199 203
all 204
all 205
all 206
all 207
+ 54 0
= 147 209
all 210
* 1 20
+ 212 0
= 8 213
imp 88 214
all 215
all 216
all 217
v n6
v n5
+ 219 220
= 221 20
+ 111 96
= 223 8
* 219 0
+ 225 111
* 220 0
+ 227 96
+ 226 228
+ 70 8
= 229 230
imp 224 231
imp 222 232
all 233
all 234
all 235
all 236
all 237
all 238
all 239
+ 96 54
+ 241 0
= 242 220
imp 243 83
all 244
imp 245 83
+ 20 54
+ 247 8
= 248 111
imp 246 249
+ 220 0
= 251 241
imp 252 83
all 253
imp 254 83
= 8 1
imp 255 256
+ 111 54
+ 258 0
= 259 220
imp 260 83
all 261
imp 262 83
= 242 111
imp 263 264
= 251 258
imp 266 83
all 267
imp 268 83
imp 269 145
= 28 220
imp 271 83
all 272
imp 273 83
= 11 220
imp 275 83
all 276
imp 277 83
= 251 111
imp 279 83
all 280
imp 281 83
+ 241 20
= 283 220
imp 260 105
imp 284 285
imp 282 286
+ 219 0
= 288 220
imp 289 83
all 290
imp 291 83
+ 258 8
= 293 219
+ 220 54
+ 295 0
= 296 219
imp 297 92
imp 294 298
imp 292 299
all 300
v n7
+ 302 0
= 303 96
imp 304 83
all 305
imp 306 83
= 248 302
+ 219 54
+ 309 0
= 310 302
imp 311 92
imp 308 312
imp 307 313
all 314
all 315
v n8
= 248 317
= 242 317
imp 319 92
imp 318 320
imp 116 321
all 322
all 323
all 324
imp 264 92
imp 249 326
imp 116 327
all 328
all 329
all 330
all 331
imp 191 83
hyp
spec 197 0 334
spec 196 8 335
+ 96 220
+ 337 293
+ 338 20
s 339
+ 340 0
= 341 339
imp 342 83
all 343
imp 344 83
+ 20 111
+ 346 242
+ 347 8
spec 143 348 334
+ 111 283
+ 350 220
+ 351 9
+ 352 0
= 353 339
imp 354 83
all 355
imp 356 83
= 341 352
imp 358 83
all 359
imp 360 83
+ 111 219
+ 295 20
+ 362 363
+ 364 96
s 365
+ 366 0
+ 258 96
+ 220 368
+ 369 219
+ 370 130
= 367 371
imp 372 83
all 373
imp 374 83
+ 371 0
= 376 8
imp 377 83
all 378
imp 379 83
= 367 8
imp 381 83
all 382
imp 383 83
imp 380 384
imp 375 385
+ 220 302
+ 309 96
+ 387 388
+ 389 111
s 390
+ 391 0
= 392 20
imp 393 83
all 394
imp 395 83
= 392 8
imp 397 83
all 398
imp 399 83
imp 92 400
imp 396 401
all 402
+ 96 248
+ 404 111
+ 405 147
s 348
spec 109 407 334
spec 403 406 408
spec 386 348 409
+ 407 1
= 411 406
spec 359 1 334
+ 340 1
= 414 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 419 420
+ 418 421
+ 417 422
+ 416 423
+ 55 424
= 0 352
= 352 0
+ 419 54
+ 418 428
+ 417 429
+ 416 430
+ 51 431
* 1 8
* 1 96
* 1 111
+ 435 54
+ 434 436
+ 212 437
+ 433 438
+ 55 439
+ 432 440
+ 431 439
= 442 424
+ 1 54
= 444 54
* 54 220
+ 446 54
+ 419 447
+ 418 448
+ 417 449
* 1 220
+ 451 54
+ 435 452
+ 434 453
+ 212 454
+ 450 455
+ 446 420
+ 419 457
+ 418 458
+ 417 459
= 456 460
+ 51 450
+ 55 455
+ 462 463
+ 55 460
= 464 465
imp 461 466
imp 445 467
* 54 219
+ 469 54
+ 446 470
+ 419 471
+ 418 472
* 1 219
+ 474 54
+ 451 475
+ 435 476
+ 434 477
+ 473 478
= 479 8
+ 51 473
+ 55 478
+ 481 482
+ 55 8
= 483 484
imp 480 485
imp 445 486
all 487
= 444 20
* 54 302
+ 490 54
+ 469 491
+ 446 492
+ 419 493
* 1 302
+ 495 54
+ 474 496
+ 451 497
+ 435 498
+ 494 499
= 500 8
+ 51 494
+ 55 499
+ 502 503
= 504 230
imp 501 505
imp 489 506
all 507
all 508
* 54 317
+ 510 54
+ 490 511
+ 469 512
+ 446 513
+ 514 96
= 515 8
+ 51 514
+ 55 96
+ 517 518
= 519 230
imp 516 520
imp 489 521
all 522
all 523
all 524
+ 51 111
+ 526 518
= 527 230
imp 224 528
imp 489 529
all 530
all 531
all 532
all 533
+ 1 220
= 535 20
+ 526 228
= 537 230
imp 224 538
imp 536 539
all 540
all 541
all 542
all 543
all 544
spec 239 1 334
spec 545 54 546
spec 534 431 547
spec 525 439 548
spec 509 54 549
spec 488 424 550
spec 468 0 551
spec 6 54 334
mp 445 552 553
+ 430 438
= 555 423
+ 54 1
= 557 54
+ 449 454
= 559 459
+ 55 449
+ 51 454
+ 561 562
+ 55 459
= 563 564
imp 560 565
imp 558 566
+ 472 477
= 568 8
+ 55 472
+ 51 477
+ 570 571
= 572 484
imp 569 573
imp 558 574
all 575
= 557 20
+ 493 498
= 578 8
+ 55 493
+ 51 498
+ 580 581
= 582 230
imp 579 583
imp 577 584
all 585
all 586
+ 513 96
= 588 8
+ 55 513
+ 51 96
+ 590 591
= 592 230
imp 589 593
imp 577 594
all 595
all 596
all 597
+ 55 111
+ 599 591
= 600 230
imp 224 601
imp 577 602
all 603
all 604
all 605
all 606
+ 54 220
= 608 20
+ 599 228
= 610 230
imp 224 611
imp 609 612
all 613
all 614
all 615
all 616
all 617
spec 239 54 334
spec 618 1 619
spec 607 430 620
spec 598 438 621
spec 587 54 622
spec 576 423 623
spec 567 8 624
spec 3 54 334
mp 558 625 626
+ 429 437
= 628 422
+ 448 453
= 630 458
+ 55 448
+ 51 453
+ 632 633
+ 55 458
= 634 635
imp 631 636
imp 558 637
+ 471 476
= 639 8
+ 55 471
+ 51 476
+ 641 642
= 643 484
imp 640 644
imp 558 645
all 646
+ 492 497
= 648 8
+ 55 492
+ 51 497
+ 650 651
= 652 230
imp 649 653
imp 577 654
all 655
all 656
+ 512 96
= 658 8
+ 55 512
+ 660 591
= 661 230
imp 659 662
imp 577 663
all 664
all 665
all 666
spec 607 429 620
spec 667 437 668
spec 657 54 669
spec 647 422 670
spec 638 20 671
mp 558 672 626
+ 428 436
= 674 421
+ 447 452
= 676 457
+ 55 447
+ 51 452
+ 678 679
+ 55 457
= 680 681
imp 677 682
imp 558 683
+ 470 475
= 685 8
+ 55 470
+ 51 475
+ 687 688
= 689 484
imp 686 690
imp 558 691
all 692
+ 491 496
= 694 8
+ 55 491
+ 51 496
+ 696 697
= 698 230
imp 695 699
imp 577 700
all 701
all 702
+ 511 96
= 704 8
+ 55 511
+ 706 591
= 707 230
imp 705 708
imp 577 709
all 710
all 711
all 712
spec 607 428 620
spec 713 436 714
spec 703 54 715
spec 693 421 716
spec 684 96 717
mp 558 718 626
+ 54 54
= 720 420
+ 55 54
+ 51 54
+ 722 723
+ 55 420
= 724 725
imp 721 726
imp 558 727
= 720 8
= 724 484
imp 729 730
imp 558 731
all 732
= 724 230
imp 729 734
imp 577 735
all 736
all 737
+ 54 96
= 739 8
+ 722 591
= 741 230
imp 740 742
imp 577 743
all 744
all 745
all 746
spec 607 54 620
spec 747 54 748
spec 738 54 749
spec 733 420 750
spec 728 111 751
mp 558 752 626
= 720 0
s 557
= 755 147
refl 755
law 757
subst 756 557 54 626 758
addS 54 1
law 760
subst 754 755 420 759 761
mp 721 753 762
mp 675 719 763
mp 629 673 764
mp 556 627 765
mp 443 554 766
= 147 440
= 405 432
+ 433 450
= 351 770
= 9 0
+ 770 0
= 352 773
imp 772 774
imp 771 775
= 370 8
= 130 0
= 371 11
imp 778 779
imp 777 780
all 781
+ 295 111
+ 219 783
+ 784 302
= 785 8
+ 785 20
= 787 11
imp 200 788
imp 786 789
all 790
all 791
spec 207 405 334
spec 792 147 793
spec 782 432 794
spec 776 440 795
= 351 0
+ 418 436
+ 417 798
+ 416 799
+ 51 800
+ 419 1
+ 434 802
+ 212 803
+ 433 804
+ 51 805
+ 801 806
+ 800 805
= 808 431
+ 1 1
= 810 1
+ 419 452
+ 418 812
+ 417 813
+ 446 1
+ 435 815
+ 434 816
+ 212 817
+ 814 818
= 819 450
+ 51 814
+ 51 818
+ 821 822
= 823 462
imp 820 824
imp 811 825
+ 446 475
+ 419 827
+ 418 828
+ 469 1
+ 451 830
+ 435 831
+ 434 832
+ 829 833
= 834 8
+ 51 829
+ 51 833
+ 836 837
+ 51 8
= 838 839
imp 835 840
imp 811 841
all 842
= 810 20
+ 469 496
+ 446 845
+ 419 846
+ 490 1
+ 474 848
+ 451 849
+ 435 850
+ 847 851
= 852 8
+ 51 847
+ 51 851
+ 854 855
= 856 230
imp 853 857
imp 844 858
all 859
all 860
* 1 317
+ 862 54
+ 490 863
+ 469 864
+ 446 865
+ 866 96
= 867 8
+ 51 866
+ 869 591
= 870 230
imp 868 871
imp 844 872
all 873
all 874
all 875
+ 526 591
= 877 230
imp 224 878
imp 844 879
all 880
all 881
all 882
all 883
spec 545 1 546
spec 884 800 885
spec 876 805 886
spec 861 1 887
spec 843 431 888
spec 826 0 889
spec 3 1 334
mp 811 890 891
+ 799 804
= 893 430
+ 813 817
= 895 449
+ 55 813
+ 51 817
+ 897 898
= 899 561
imp 896 900
imp 558 901
+ 828 832
= 903 8
+ 55 828
+ 51 832
+ 905 906
= 907 484
imp 904 908
imp 558 909
all 910
+ 846 850
= 912 8
+ 55 846
+ 51 850
+ 914 915
= 916 230
imp 913 917
imp 577 918
all 919
all 920
+ 865 96
= 922 8
+ 55 865
+ 924 591
= 925 230
imp 923 926
imp 577 927
all 928
all 929
all 930
spec 607 799 620
spec 931 804 932
spec 921 54 933
spec 911 430 934
spec 902 8 935
mp 558 936 626
+ 798 803
= 938 429
+ 812 816
= 940 448
+ 55 812
+ 51 816
+ 942 943
= 944 632
imp 941 945
imp 558 946
+ 827 831
= 948 8
+ 55 827
+ 51 831
+ 950 951
= 952 484
imp 949 953
imp 558 954
all 955
+ 845 849
= 957 8
+ 55 845
+ 51 849
+ 959 960
= 961 230
imp 958 962
imp 577 963
all 964
all 965
+ 864 96
= 967 8
+ 55 864
+ 969 591
= 970 230
imp 968 971
imp 577 972
all 973
all 974
all 975
spec 607 798 620
spec 976 803 977
spec 966 54 978
spec 956 429 979
spec 947 20 980
mp 558 981 626
+ 436 802
= 983 428
+ 452 815
= 985 447
+ 55 452
+ 51 815
+ 987 988
= 989 678
imp 986 990
imp 558 991
+ 475 830
= 993 8
+ 55 475
+ 51 830
+ 995 996
= 997 484
imp 994 998
imp 558 999
all 1000
+ 496 848
= 1002 8
+ 55 496
+ 51 848
+ 1004 1005
= 1006 230
imp 1003 1007
imp 577 1008
all 1009
all 1010
+ 863 96
= 1012 8
+ 55 863
+ 1014 591
= 1015 230
imp 1013 1016
imp 577 1017
all 1018
all 1019
all 1020
spec 607 436 620
spec 1021 802 1022
spec 1011 54 1023
spec 1001 428 1024
spec 992 96 1025
mp 558 1026 626
+ 55 1
+ 723 1028
= 1029 722
imp 558 1030
imp 445 1031
= 557 8
= 1029 484
imp 1033 1034
imp 445 1035
all 1036
= 1029 230
imp 1033 1038
imp 489 1039
all 1040
all 1041
+ 723 518
= 1043 230
imp 740 1044
imp 489 1045
all 1046
all 1047
all 1048
spec 534 54 547
spec 1049 1 1050
spec 1042 54 1051
spec 1037 54 1052
spec 1032 111 1053
mp 445 1054 553
mp 558 1055 626
mp 984 1027 1056
mp 939 982 1057
mp 894 937 1058
mp 809 892 1059
= 111 806
= 404 801
+ 433 814
= 350 1063
= 220 0
+ 1063 0
= 351 1066
imp 1065 1067
imp 1064 1068
= 369 8
= 219 0
= 370 11
imp 1071 1072
imp 1070 1073
all 1074
= 784 8
+ 784 20
= 1077 11
imp 200 1078
imp 1076 1079
all 1080
all 1081
spec 207 404 334
spec 1082 111 1083
spec 1075 801 1084
spec 1069 806 1085
= 350 0
+ 435 1
+ 418 1088
+ 212 1089
+ 433 1090
+ 51 1091
+ 417 437
+ 416 1093
+ 51 1094
+ 1092 1095
+ 1091 1094
= 1097 800
+ 451 1
+ 419 1099
+ 434 1100
+ 212 1101
+ 418 453
+ 417 1103
+ 1102 1104
= 1105 814
+ 51 1102
+ 51 1104
+ 1107 1108
= 1109 821
imp 1106 1110
imp 811 1111
+ 474 1
+ 446 1113
+ 435 1114
+ 434 1115
+ 419 476
+ 418 1117
+ 1116 1118
= 1119 8
+ 51 1116
+ 51 1118
+ 1121 1122
= 1123 839
imp 1120 1124
imp 811 1125
all 1126
+ 495 1
+ 469 1128
+ 451 1129
+ 435 1130
+ 446 497
+ 419 1132
+ 1131 1133
= 1134 8
+ 51 1131
+ 51 1133
+ 1136 1137
= 1138 230
imp 1135 1139
imp 844 1140
all 1141
all 1142
+ 862 1
+ 490 1144
+ 474 1145
+ 451 1146
+ 1147 96
= 1148 8
+ 51 1147
+ 1150 591
= 1151 230
imp 1149 1152
imp 844 1153
all 1154
all 1155
all 1156
spec 884 1091 885
spec 1157 1094 1158
spec 1143 1 1159
spec 1127 800 1160
spec 1112 0 1161
mp 811 1162 891
+ 1090 1093
= 1164 799
+ 1101 1103
= 1166 813
+ 51 1101
+ 55 1103
+ 1168 1169
= 1170 897
imp 1167 1171
imp 445 1172
+ 1115 1117
= 1174 8
+ 51 1115
+ 55 1117
+ 1176 1177
= 1178 484
imp 1175 1179
imp 445 1180
all 1181
+ 1130 1132
= 1183 8
+ 51 1130
+ 55 1132
+ 1185 1186
= 1187 230
imp 1184 1188
imp 489 1189
all 1190
all 1191
+ 1146 96
= 1193 8
+ 51 1146
+ 1195 518
= 1196 230
imp 1194 1197
imp 489 1198
all 1199
all 1200
all 1201
spec 534 1090 547
spec 1202 1093 1203
spec 1192 54 1204
spec 1182 799 1205
spec 1173 8 1206
mp 445 1207 553
+ 1089 437
= 1209 798
+ 1100 453
= 1211 812
+ 51 1100
+ 55 453
+ 1213 1214
= 1215 942
imp 1212 1216
imp 445 1217
+ 1114 476
= 1219 8
+ 51 1114
+ 55 476
+ 1221 1222
= 1223 484
imp 1220 1224
imp 445 1225
all 1226
+ 1129 497
= 1228 8
+ 51 1129
+ 55 497
+ 1230 1231
= 1232 230
imp 1229 1233
imp 489 1234
all 1235
all 1236
+ 1145 96
= 1238 8
+ 51 1145
+ 1240 518
= 1241 230
imp 1239 1242
imp 489 1243
all 1244
all 1245
all 1246
spec 534 1089 547
spec 1247 437 1248
spec 1237 54 1249
spec 1227 798 1250
spec 1218 20 1251
mp 445 1252 553
+ 1088 436
= 1254 436
+ 1099 452
= 1256 452
+ 55 1099
+ 1258 679
= 1259 987
imp 1257 1260
imp 558 1261
+ 1113 475
= 1263 8
+ 55 1113
+ 1265 688
= 1266 484
imp 1264 1267
imp 558 1268
all 1269
+ 1128 496
= 1271 8
+ 55 1128
+ 1273 697
= 1274 230
imp 1272 1275
imp 577 1276
all 1277
all 1278
+ 1144 96
= 1280 8
+ 55 1144
+ 1282 591
= 1283 230
imp 1281 1284
imp 577 1285
all 1286
all 1287
all 1288
spec 607 1088 620
spec 1289 436 1290
spec 1279 54 1291
spec 1270 436 1292
spec 1262 96 1293
mp 558 1294 626
+ 51 1
+ 1296 723
= 1297 723
imp 445 1298
imp 811 1299
= 444 8
= 1297 839
imp 1301 1302
imp 811 1303
all 1304
= 1297 230
imp 1301 1306
imp 844 1307
all 1308
all 1309
+ 1 96
= 1311 8
+ 1296 591
= 1313 230
imp 1312 1314
imp 844 1315
all 1316
all 1317
all 1318
spec 884 1 885
spec 1319 54 1320
spec 1310 1 1321
spec 1305 54 1322
spec 1300 111 1323
mp 811 1324 891
mp 445 1325 553
mp 1255 1295 1326
mp 1210 1253 1327
mp 1165 1208 1328
mp 1098 1163 1329
= 248 1095
= 96 1092
+ 433 1102
= 111 1333
= 283 0
+ 1333 0
= 350 1336
imp 1335 1337
imp 1334 1338
= 220 8
= 368 0
= 369 11
imp 1341 1342
imp 1340 1343
all 1344
= 219 8
+ 219 20
= 1347 11
imp 200 1348
imp 1346 1349
all 1350
all 1351
spec 207 96 334
spec 1352 248 1353
spec 1345 1092 1354
spec 1339 1095 1355
= 0 1333
= 1333 0
spec 6 96 334
+ 1 1091
+ 1 1102
= 1361 5
= 1102 0
+ 1 1090
+ 1 1101
= 1365 5
= 1101 0
+ 1 1089
+ 1 1100
= 1369 5
= 1100 0
+ 96 1
add0 96
law 1373
+ 96 1088
+ 111 1099
= 1376 112
= 1099 0
add0 1
law 1379
= 1099 2
spec 52 111 334
refl 1088
law 1383
subst 1381 435 1 1382 1384
subst 1378 810 1 1380 1385
refl 1375
law 1387
subst 1377 1088 1 1386 1388
+ 0 1099
= 1100 1390
spec 56 96 334
refl 1089
law 1393
subst 1391 418 96 1392 1394
subst 1371 1375 1372 1389 1395
subst 1371 1372 96 1374 1396
refl 1368
law 1398
subst 1370 1089 96 1397 1399
+ 0 1100
= 1101 1401
spec 52 20 334
refl 1090
law 1404
subst 1402 212 1 1403 1405
subst 1367 1368 1311 1400 1406
subst 1367 1311 96 1359 1407
refl 1364
law 1409
subst 1366 1090 96 1408 1410
+ 0 1101
= 1102 1412
spec 52 8 334
refl 1091
law 1415
subst 1413 433 1 1414 1416
subst 1363 1364 1311 1411 1417
subst 1363 1311 96 1359 1418
refl 1360
law 1420
subst 1362 1091 96 1419 1421
+ 0 1102
= 1333 1423
spec 52 0 334
refl 1092
law 1426
subst 1424 51 1 1425 1427
subst 1358 1360 1311 1422 1428
subst 1358 1311 96 1359 1429
subst 1357 1092 96 1430 1427
mp 1332 1356 1431
+ 433 1093
+ 51 1433
+ 434 1088
+ 212 1435
+ 416 1436
+ 51 1437
+ 1434 1438
+ 1433 1437
= 1440 1094
+ 212 1103
+ 435 1099
+ 434 1443
+ 417 1444
+ 1442 1445
= 1446 1104
+ 51 1442
+ 51 1445
+ 1448 1449
= 1450 1108
imp 1447 1451
imp 811 1452
+ 434 1117
+ 451 1113
+ 435 1455
+ 418 1456
+ 1454 1457
= 1458 8
+ 51 1454
+ 51 1457
+ 1460 1461
= 1462 839
imp 1459 1463
imp 811 1464
all 1465
+ 435 1132
+ 474 1128
+ 451 1468
+ 419 1469
+ 1467 1470
= 1471 8
+ 51 1467
+ 51 1470
+ 1473 1474
= 1475 230
imp 1472 1476
imp 844 1477
all 1478
all 1479
+ 495 863
+ 469 1481
+ 451 1482
+ 1483 96
= 1484 8
+ 51 1483
+ 1486 591
= 1487 230
imp 1485 1488
imp 844 1489
all 1490
all 1491
all 1492
spec 884 1433 885
spec 1493 1437 1494
spec 1480 1 1495
spec 1466 1094 1496
spec 1453 0 1497
mp 811 1498 891
+ 1093 1436
= 1500 1093
+ 1103 1444
= 1502 1103
+ 51 1103
+ 55 1444
+ 1504 1505
= 1506 1169
imp 1503 1507
imp 445 1508
+ 1117 1456
= 1510 8
+ 51 1117
+ 55 1456
+ 1512 1513
= 1514 484
imp 1511 1515
imp 445 1516
all 1517
+ 1132 1469
= 1519 8
+ 51 1132
+ 55 1469
+ 1521 1522
= 1523 230
imp 1520 1524
imp 489 1525
all 1526
all 1527
+ 1482 96
= 1529 8
+ 51 1482
+ 1531 518
= 1532 230
imp 1530 1533
imp 489 1534
all 1535
all 1536
all 1537
spec 534 1093 547
spec 1538 1436 1539
spec 1528 54 1540
spec 1518 1093 1541
spec 1509 8 1542
mp 445 1543 553
+ 437 1435
= 1545 437
+ 453 1443
= 1547 453
+ 51 1443
+ 1214 1549
= 1550 1214
imp 1548 1551
imp 558 1552
+ 476 1455
= 1554 8
+ 51 1455
+ 1222 1556
= 1557 484
imp 1555 1558
imp 558 1559
all 1560
+ 497 1468
= 1562 8
+ 51 1468
+ 1231 1564
= 1565 230
imp 1563 1566
imp 577 1567
all 1568
all 1569
+ 1481 96
= 1571 8
+ 55 1481
+ 1573 591
= 1574 230
imp 1572 1575
imp 577 1576
all 1577
all 1578
all 1579
spec 607 437 620
spec 1580 1435 1581
spec 1570 54 1582
spec 1561 437 1583
spec 1553 20 1584
mp 558 1585 626
+ 436 1088
= 1587 436
+ 452 1099
= 1589 452
+ 51 1099
+ 679 1591
= 1592 679
imp 1590 1593
imp 811 1594
+ 475 1113
= 1596 8
+ 51 1113
+ 688 1598
= 1599 839
imp 1597 1600
imp 811 1601
all 1602
+ 496 1128
= 1604 8
+ 51 1128
+ 697 1606
= 1607 230
imp 1605 1608
imp 844 1609
all 1610
all 1611
+ 51 863
+ 1613 591
= 1614 230
imp 1013 1615
imp 844 1616
all 1617
all 1618
all 1619
spec 884 436 885
spec 1620 1088 1621
spec 1612 1 1622
spec 1603 436 1623
spec 1595 96 1624
mp 811 1625 891
+ 723 1296
= 1627 723
imp 558 1628
imp 811 1629
= 1627 839
imp 1033 1631
imp 811 1632
all 1633
= 1627 230
imp 1033 1635
imp 844 1636
all 1637
all 1638
+ 723 591
= 1640 230
imp 740 1641
imp 844 1642
all 1643
all 1644
all 1645
spec 884 54 885
spec 1646 1 1647
spec 1639 1 1648
spec 1634 54 1649
spec 1630 111 1650
mp 811 1651 891
mp 558 1652 626
mp 1588 1626 1653
mp 1546 1586 1654
mp 1501 1544 1655
mp 1441 1499 1656
= 8 1438
= 247 1434
+ 433 1442
= 241 1660
+ 1660 0
= 283 1662
imp 200 1663
imp 1661 1664
= 258 8
= 96 0
= 368 11
imp 1667 1668
imp 1666 1669
all 1670
= 295 8
= 363 11
imp 200 1673
imp 1672 1674
all 1675
all 1676
spec 207 247 334
spec 1677 8 1678
spec 1671 1434 1679
spec 1665 1438 1680
= 241 0
+ 417 1435
+ 433 1683
+ 51 1684
+ 51 439
+ 1685 1686
+ 1684 439
= 1688 1433
+ 418 1443
+ 212 1690
+ 1691 455
= 1692 1442
+ 51 1691
+ 51 455
+ 1694 1695
= 1696 1448
imp 1693 1697
imp 811 1698
+ 419 1455
+ 434 1700
+ 1701 478
= 1702 8
+ 51 1701
+ 51 478
+ 1704 1705
= 1706 839
imp 1703 1707
imp 811 1708
all 1709
+ 446 1468
+ 435 1711
+ 1712 499
= 1713 8
+ 51 1712
+ 51 499
+ 1715 1716
= 1717 230
imp 1714 1718
imp 844 1719
all 1720
all 1721
+ 495 1144
+ 469 1723
+ 451 1724
+ 1725 96
= 1726 8
+ 51 1725
+ 1728 591
= 1729 230
imp 1727 1730
imp 844 1731
all 1732
all 1733
all 1734
spec 884 1684 885
spec 1735 439 1736
spec 1722 1 1737
spec 1710 1433 1738
spec 1699 0 1739
mp 811 1740 891
+ 1683 438
= 1742 1093
+ 1690 454
= 1744 1103
+ 51 1690
+ 1746 562
= 1747 1504
imp 1745 1748
imp 811 1749
+ 1700 477
= 1751 8
+ 51 1700
+ 1753 571
= 1754 839
imp 1752 1755
imp 811 1756
all 1757
+ 1711 498
= 1759 8
+ 51 1711
+ 1761 581
= 1762 230
imp 1760 1763
imp 844 1764
all 1765
all 1766
+ 1724 96
= 1768 8
+ 51 1724
+ 1770 591
= 1771 230
imp 1769 1772
imp 844 1773
all 1774
all 1775
all 1776
spec 884 1683 885
spec 1777 438 1778
spec 1767 1 1779
spec 1758 1093 1780
spec 1750 8 1781
mp 811 1782 891
+ 1435 437
= 1784 437
+ 1443 453
= 1786 453
+ 55 1443
+ 1788 633
= 1789 1214
imp 1787 1790
imp 558 1791
+ 1455 476
= 1793 8
+ 55 1455
+ 1795 642
= 1796 484
imp 1794 1797
imp 558 1798
all 1799
+ 1468 497
= 1801 8
+ 55 1468
+ 1803 651
= 1804 230
imp 1802 1805
imp 577 1806
all 1807
all 1808
+ 1723 96
= 1810 8
+ 55 1723
+ 1812 591
= 1813 230
imp 1811 1814
imp 577 1815
all 1816
all 1817
all 1818
spec 607 1435 620
spec 1819 437 1820
spec 1809 54 1821
spec 1800 437 1822
spec 1792 20 1823
mp 558 1824 626
+ 1591 679
= 1826 679
imp 1257 1827
imp 811 1828
+ 1598 688
= 1830 839
imp 1264 1831
imp 811 1832
all 1833
+ 1606 697
= 1835 230
imp 1272 1836
imp 844 1837
all 1838
all 1839
+ 51 1144
+ 1841 591
= 1842 230
imp 1281 1843
imp 844 1844
all 1845
all 1846
all 1847
spec 884 1088 885
spec 1848 436 1849
spec 1840 1 1850
spec 1834 436 1851
spec 1829 96 1852
mp 811 1853 891
mp 1255 1854 1326
mp 1785 1825 1855
mp 1743 1783 1856
mp 1689 1741 1857
= 54 1686
= 20 1685
+ 433 1691
= 96 1861
= 54 0
+ 1861 0
= 241 1864
imp 1863 1865
imp 1862 1866
= 111 8
= 258 11
imp 1863 1869
imp 1868 1870
all 1871
+ 220 20
= 1873 11
imp 200 1874
imp 1340 1875
all 1876
all 1877
spec 207 20 334
spec 1878 54 1879
spec 1872 1685 1880
spec 1867 1686 1881
= 0 1861
= 1861 0
+ 1 20
spec 6 20 334
+ 1 1684
+ 1 1691
= 1888 5
= 1691 0
+ 1 1683
+ 1 1690
= 1892 5
= 1690 0
+ 20 1
add0 20
law 1896
+ 20 1435
+ 96 1443
= 1899 97
= 1443 0
+ 1 1088
+ 1 1099
= 1903 5
refl 1902
law 1905
subst 1904 1088 1 1386 1906
= 1443 1390
spec 52 96 334
refl 1435
law 1910
subst 1908 434 1 1909 1911
subst 1901 1902 810 1907 1912
subst 1901 810 1 1380 1913
refl 1898
law 1915
subst 1900 1435 1 1914 1916
+ 0 1443
= 1690 1918
spec 56 20 334
refl 1683
law 1921
subst 1919 417 20 1920 1922
subst 1894 1898 1895 1917 1923
subst 1894 1895 20 1897 1924
refl 1891
law 1926
subst 1893 1683 20 1925 1927
+ 0 1690
= 1691 1929
refl 1684
law 1931
subst 1930 433 1 1414 1932
subst 1890 1891 1885 1928 1933
subst 1890 1885 20 1886 1934
refl 1887
law 1936
subst 1889 1684 20 1935 1937
+ 0 1691
= 1861 1939
refl 1685
law 1941
subst 1940 51 1 1425 1942
subst 1884 1887 1885 1938 1943
subst 1884 1885 20 1886 1944
subst 1883 1685 20 1945 1942
mp 1860 1882 1946
= 54 439
+ 433 0
= 54 1949
imp 1863 1950
spec 217 0 334
spec 216 54 1952
spec 1951 439 1953
= 54 438
= 54 213
imp 1863 1956
+ 434 0
= 8 1958
imp 88 1959
all 1960
spec 217 8 334
spec 1961 54 1962
spec 1957 438 1963
= 54 437
= 54 1958
imp 1863 1966
+ 435 0
= 8 1968
imp 88 1969
all 1970
spec 217 20 334
spec 1971 54 1972
spec 1967 437 1973
= 54 436
= 54 1968
imp 1863 1976
+ 451 0
= 8 1978
imp 88 1979
all 1980
spec 217 96 334
spec 1981 54 1982
spec 1977 436 1983
= 54 54
= 54 1978
imp 1863 1986
+ 474 0
= 8 1988
imp 88 1989
all 1990
spec 217 111 334
spec 1991 54 1992
spec 1987 54 1993
refl 54
law 1995
mp 1985 1994 1996
mp 1975 1984 1997
mp 1965 1974 1998
mp 1955 1964 1999
mp 1948 1954 2000
mp 1859 1947 2001
subst 1682 1687 1434 1858 2002
mp 1659 1681 2003
+ 433 1445
= 0 2005
= 2005 0
+ 1 8
spec 6 8 334
+ 1 1437
+ 1 1445
= 2011 5
= 1445 0
+ 8 1
add0 8
law 2015
+ 8 1436
+ 20 1444
= 2018 28
= 1444 0
+ 1 1435
+ 1 1443
= 2022 5
refl 2021
law 2024
subst 2023 1435 1 1914 2025
= 1444 1918
refl 1436
law 2028
subst 2027 212 1 1403 2029
subst 2020 2021 810 2026 2030
subst 2020 810 1 1380 2031
refl 2017
law 2033
subst 2019 1436 1 2032 2034
+ 0 1444
= 1445 2036
spec 56 8 334
refl 1437
law 2039
subst 2037 416 8 2038 2040
subst 2013 2017 2014 2035 2041
subst 2013 2014 8 2016 2042
refl 2010
law 2044
subst 2012 1437 8 2043 2045
+ 0 1445
= 2005 2047
refl 1438
law 2049
subst 2048 51 1 1425 2050
subst 2007 2010 2008 2046 2051
subst 2007 2008 8 2009 2052
subst 2006 1438 8 2053 2050
mp 1658 2004 2054
subst 1335 1439 1095 1657 2055
mp 1331 1432 2056
subst 1087 1096 801 1330 2057
mp 1062 1086 2058
+ 433 818
= 0 2060
= 2060 0
+ 1 111
spec 6 111 334
+ 1 805
+ 1 818
= 2066 5
= 818 0
+ 1 804
+ 1 817
= 2070 5
= 817 0
+ 1 803
+ 1 816
= 2074 5
= 816 0
+ 1 802
+ 1 815
= 2078 5
= 815 0
+ 111 1
add0 111
law 2082
= 815 2
spec 56 111 334
refl 802
law 2086
subst 2084 419 111 2085 2087
subst 2080 2081 111 2083 2088
refl 2077
law 2090
subst 2079 802 111 2089 2091
+ 0 815
= 816 2093
refl 803
law 2095
subst 2094 434 1 1909 2096
subst 2076 2077 2063 2092 2097
subst 2076 2063 111 2064 2098
refl 2073
law 2100
subst 2075 803 111 2099 2101
+ 0 816
= 817 2103
refl 804
law 2105
subst 2104 212 1 1403 2106
subst 2072 2073 2063 2102 2107
subst 2072 2063 111 2064 2108
refl 2069
law 2110
subst 2071 804 111 2109 2111
+ 0 817
= 818 2113
refl 805
law 2115
subst 2114 433 1 1414 2116
subst 2068 2069 2063 2112 2117
subst 2068 2063 111 2064 2118
refl 2065
law 2120
subst 2067 805 111 2119 2121
+ 0 818
= 2060 2123
refl 806
law 2125
subst 2124 51 1 1425 2126
subst 2062 2065 2063 2122 2127
subst 2062 2063 111 2064 2128
subst 2061 806 111 2129 2126
mp 1061 2059 2130
subst 797 807 432 1060 2131
mp 769 796 2132
+ 54 8
= 2134 0
+ 433 1436
+ 55 2136
+ 1686 2137
+ 439 2136
= 2139 439
+ 212 1444
+ 455 2141
= 2142 455
+ 55 2141
+ 1695 2144
= 2145 463
imp 2143 2146
imp 445 2147
+ 434 1456
+ 478 2149
= 2150 8
+ 55 2149
+ 1705 2152
= 2153 484
imp 2151 2154
imp 445 2155
all 2156
+ 435 1469
+ 499 2158
= 2159 8
+ 55 2158
+ 1716 2161
= 2162 230
imp 2160 2163
imp 489 2164
all 2165
all 2166
+ 474 1481
+ 451 2168
+ 2169 96
= 2170 8
+ 51 2169
+ 2172 518
= 2173 230
imp 2171 2174
imp 489 2175
all 2176
all 2177
all 2178
spec 534 439 547
spec 2179 2136 2180
spec 2167 54 2181
spec 2157 439 2182
spec 2148 0 2183
mp 445 2184 553
+ 438 1436
= 2186 438
+ 454 1444
= 2188 454
+ 51 1444
+ 562 2190
= 2191 562
imp 2189 2192
imp 811 2193
+ 477 1456
= 2195 8
+ 51 1456
+ 571 2197
= 2198 839
imp 2196 2199
imp 811 2200
all 2201
+ 498 1469
= 2203 8
+ 51 1469
+ 581 2205
= 2206 230
imp 2204 2207
imp 844 2208
all 2209
all 2210
+ 2168 96
= 2212 8
+ 51 2168
+ 2214 591
= 2215 230
imp 2213 2216
imp 844 2217
all 2218
all 2219
all 2220
spec 884 438 885
spec 2221 1436 2222
spec 2211 1 2223
spec 2202 438 2224
spec 2194 8 2225
mp 811 2226 891
+ 633 1549
= 2228 633
imp 1548 2229
imp 811 2230
+ 642 1556
= 2232 839
imp 1555 2233
imp 811 2234
all 2235
+ 651 1564
= 2237 230
imp 1563 2238
imp 844 2239
all 2240
all 2241
+ 51 1481
+ 2243 591
= 2244 230
imp 1572 2245
imp 844 2246
all 2247
all 2248
all 2249
spec 884 437 885
spec 2250 1435 2251
spec 2242 1 2252
spec 2236 437 2253
spec 2231 20 2254
mp 811 2255 891
mp 1546 2256 1654
mp 2187 2227 2257
mp 2140 2185 2258
= 0 2137
+ 433 455
= 54 2261
+ 2261 0
= 2134 2263
imp 88 2264
imp 2262 2265
= 54 8
+ 54 20
= 2268 11
imp 200 2269
imp 2267 2270
all 2271
all 2272
spec 207 54 334
spec 2273 0 2274
spec 2272 1686 2275
spec 2266 2137 2276
mp 1859 2277 2001
+ 416 2141
= 0 2279
= 2279 0
add0 0
law 2282
+ 0 2136
+ 8 2141
= 2285 11
= 2141 0
+ 1 1436
+ 1 1444
= 2289 5
refl 2288
law 2291
subst 2290 1436 1 2032 2292
= 2141 2036
refl 2136
law 2295
subst 2294 433 1 1414 2296
subst 2287 2288 810 2293 2297
subst 2287 810 1 1380 2298
refl 2284
law 2300
subst 2286 2136 1 2299 2301
+ 0 2141
= 2279 2303
spec 56 0 334
refl 2137
law 2306
subst 2304 55 0 2305 2307
subst 2281 2284 2 2302 2308
subst 2281 2 0 2283 2309
subst 2280 2137 0 2310 2307
mp 2260 2278 2311
subst 2135 2138 440 2259 2312
spec 210 0 334
subst 772 209 440 2313 2314
mp 768 2133 2315
subst 427 441 425 767 2316
refl 406
law 2318
subst 426 406 425 2317 2319
+ 51 2136
+ 425 2321
+ 424 2136
= 2323 424
+ 460 2141
= 2325 460
+ 51 2141
+ 465 2327
= 2328 465
imp 2326 2329
imp 558 2330
+ 469 420
+ 446 2332
+ 419 2333
+ 418 2334
+ 2335 2149
= 2336 8
+ 55 2335
+ 51 2149
+ 2338 2339
= 2340 484
imp 2337 2341
imp 558 2342
all 2343
+ 490 420
+ 469 2345
+ 446 2346
+ 419 2347
+ 2348 2158
= 2349 8
+ 55 2348
+ 51 2158
+ 2351 2352
= 2353 230
imp 2350 2354
imp 577 2355
all 2356
all 2357
+ 510 420
+ 490 2359
+ 469 2360
+ 446 2361
+ 2362 96
= 2363 8
+ 55 2362
+ 2365 591
= 2366 230
imp 2364 2367
imp 577 2368
all 2369
all 2370
all 2371
spec 607 424 620
spec 2372 2136 2373
spec 2358 54 2374
spec 2344 424 2375
spec 2331 0 2376
mp 558 2377 626
+ 423 1436
= 2379 423
+ 459 1444
= 2381 459
+ 564 2190
= 2383 564
imp 2382 2384
imp 558 2385
+ 2334 1456
= 2387 8
+ 55 2334
+ 2389 2197
= 2390 484
imp 2388 2391
imp 558 2392
all 2393
+ 2347 1469
= 2395 8
+ 55 2347
+ 2397 2205
= 2398 230
imp 2396 2399
imp 577 2400
all 2401
all 2402
+ 2361 96
= 2404 8
+ 55 2361
+ 2406 591
= 2407 230
imp 2405 2408
imp 577 2409
all 2410
all 2411
all 2412
spec 607 423 620
spec 2413 1436 2414
spec 2403 54 2415
spec 2394 423 2416
spec 2386 8 2417
mp 558 2418 626
+ 422 1435
= 2420 422
+ 458 1443
= 2422 458
+ 635 1549
= 2424 635
imp 2423 2425
imp 558 2426
+ 2333 1455
= 2428 8
+ 55 2333
+ 2430 1556
= 2431 484
imp 2429 2432
imp 558 2433
all 2434
+ 2346 1468
= 2436 8
+ 55 2346
+ 2438 1564
= 2439 230
imp 2437 2440
imp 577 2441
all 2442
all 2443
+ 2360 96
= 2445 8
+ 55 2360
+ 2447 591
= 2448 230
imp 2446 2449
imp 577 2450
all 2451
all 2452
all 2453
spec 607 422 620
spec 2454 1435 2455
spec 2444 54 2456
spec 2435 422 2457
spec 2427 20 2458
mp 558 2459 626
+ 421 1088
= 2461 421
+ 457 1099
= 2463 457
+ 681 1591
= 2465 681
imp 2464 2466
imp 558 2467
+ 2332 1113
= 2469 8
+ 55 2332
+ 2471 1598
= 2472 484
imp 2470 2473
imp 558 2474
all 2475
+ 2345 1128
= 2477 8
+ 55 2345
+ 2479 1606
= 2480 230
imp 2478 2481
imp 577 2482
all 2483
all 2484
+ 2359 96
= 2486 8
+ 55 2359
+ 2488 591
= 2489 230
imp 2487 2490
imp 577 2491
all 2492
all 2493
all 2494
spec 607 421 620
spec 2495 1088 2496
spec 2485 54 2497
spec 2476 421 2498
spec 2468 96 2499
mp 558 2500 626
+ 420 1
= 2502 420
+ 725 1296
= 2504 725
imp 2503 2505
imp 558 2506
= 2502 8
= 2504 484
imp 2508 2509
imp 558 2510
all 2511
= 2504 230
imp 2508 2513
imp 577 2514
all 2515
all 2516
+ 420 96
= 2518 8
+ 725 591
= 2520 230
imp 2519 2521
imp 577 2522
all 2523
all 2524
all 2525
spec 607 420 620
spec 2526 1 2527
spec 2517 54 2528
spec 2512 420 2529
spec 2507 111 2530
mp 558 2531 626
spec 3 420 334
mp 2503 2532 2533
mp 2462 2501 2534
mp 2421 2460 2535
mp 2380 2419 2536
mp 2324 2378 2537
= 1 2321
= 407 425
+ 416 460
= 340 2541
= 1 0
+ 2541 0
= 414 2544
imp 2543 2545
imp 2542 2546
= 366 8
+ 366 1
= 2549 11
imp 2543 2550
imp 2548 2551
all 2552
= 391 8
+ 391 20
= 2555 11
imp 200 2556
imp 2554 2557
all 2558
all 2559
spec 207 407 334
spec 2560 1 2561
spec 2553 425 2562
spec 2547 2321 2563
= 340 0
+ 54 348
+ 54 339
= 2567 0
+ 55 431
+ 1686 2569
+ 439 431
= 2571 424
+ 455 450
= 2573 460
+ 55 450
+ 1695 2575
= 2576 465
imp 2574 2577
imp 445 2578
+ 478 473
= 2580 8
+ 55 473
+ 1705 2582
= 2583 484
imp 2581 2584
imp 445 2585
all 2586
+ 499 494
= 2588 8
+ 55 494
+ 1716 2590
= 2591 230
imp 2589 2592
imp 489 2593
all 2594
all 2595
spec 2179 431 2180
spec 2596 54 2597
spec 2587 424 2598
spec 2579 0 2599
mp 445 2600 553
+ 438 430
= 2602 423
+ 454 449
= 2604 459
+ 562 561
= 2606 564
imp 2605 2607
imp 445 2608
+ 477 472
= 2610 8
+ 571 570
= 2612 484
imp 2611 2613
imp 445 2614
all 2615
+ 498 493
= 2617 8
+ 581 580
= 2619 230
imp 2618 2620
imp 489 2621
all 2622
all 2623
+ 2214 518
= 2625 230
imp 2213 2626
imp 489 2627
all 2628
all 2629
all 2630
spec 534 438 547
spec 2631 430 2632
spec 2624 54 2633
spec 2616 423 2634
spec 2609 8 2635
mp 445 2636 553
+ 437 429
= 2638 422
+ 453 448
= 2640 458
+ 633 632
= 2642 635
imp 2641 2643
imp 445 2644
+ 476 471
= 2646 8
+ 642 641
= 2648 484
imp 2647 2649
imp 445 2650
all 2651
+ 497 492
= 2653 8
+ 651 650
= 2655 230
imp 2654 2656
imp 489 2657
all 2658
all 2659
+ 2243 518
= 2661 230
imp 1572 2662
imp 489 2663
all 2664
all 2665
all 2666
spec 534 437 547
spec 2667 429 2668
spec 2660 54 2669
spec 2652 422 2670
spec 2645 20 2671
mp 445 2672 553
+ 436 428
= 2674 421
+ 452 447
= 2676 457
+ 679 678
= 2678 681
imp 2677 2679
imp 445 2680
+ 475 470
= 2682 8
+ 688 687
= 2684 484
imp 2683 2685
imp 445 2686
all 2687
+ 496 491
= 2689 8
+ 697 696
= 2691 230
imp 2690 2692
imp 489 2693
all 2694
all 2695
+ 1613 518
= 2697 230
imp 1013 2698
imp 489 2699
all 2700
all 2701
all 2702
spec 534 436 547
spec 2703 428 2704
spec 2696 54 2705
spec 2688 421 2706
spec 2681 96 2707
mp 445 2708 553
+ 723 722
= 2710 725
imp 721 2711
imp 445 2712
= 2710 484
imp 729 2714
imp 445 2715
all 2716
= 2710 230
imp 729 2718
imp 489 2719
all 2720
all 2721
spec 1049 54 1050
spec 2722 54 2723
spec 2717 420 2724
spec 2713 111 2725
mp 445 2726 553
mp 721 2727 762
mp 2675 2709 2728
mp 2639 2673 2729
mp 2603 2637 2730
mp 2572 2601 2731
= 348 2569
= 339 0
= 2567 2263
imp 2734 2735
imp 2262 2736
= 365 0
+ 54 365
= 2739 11
imp 2738 2740
imp 2267 2741
all 2742
spec 2273 348 2274
spec 2743 1686 2744
spec 2737 2569 2745
mp 1859 2746 2001
+ 433 430
+ 55 2748
+ 2749 1438
+ 2748 1437
= 2751 431
+ 212 449
+ 2753 1445
= 2754 450
+ 55 2753
+ 2756 1449
= 2757 2575
imp 2755 2758
imp 558 2759
+ 434 472
+ 2761 1457
= 2762 8
+ 55 2761
+ 2764 1461
= 2765 484
imp 2763 2766
imp 558 2767
all 2768
+ 435 493
+ 2770 1470
= 2771 8
+ 55 2770
+ 2773 1474
= 2774 230
imp 2772 2775
imp 577 2776
all 2777
all 2778
+ 451 513
+ 2780 96
= 2781 8
+ 55 2780
+ 2783 591
= 2784 230
imp 2782 2785
imp 577 2786
all 2787
all 2788
all 2789
spec 607 2748 620
spec 2790 1437 2791
spec 2779 54 2792
spec 2769 431 2793
spec 2760 0 2794
mp 558 2795 626
+ 430 1436
= 2797 430
+ 449 1444
= 2799 449
+ 51 449
+ 2801 1505
= 2802 561
imp 2800 2803
imp 445 2804
+ 472 1456
= 2806 8
+ 51 472
+ 2808 1513
= 2809 484
imp 2807 2810
imp 445 2811
all 2812
+ 493 1469
= 2814 8
+ 51 493
+ 2816 1522
= 2817 230
imp 2815 2818
imp 489 2819
all 2820
all 2821
+ 51 513
+ 2823 518
= 2824 230
imp 589 2825
imp 489 2826
all 2827
all 2828
all 2829
spec 534 430 547
spec 2830 1436 2831
spec 2822 54 2832
spec 2813 430 2833
spec 2805 8 2834
mp 445 2835 553
+ 429 1435
= 2837 429
+ 448 1443
= 2839 448
+ 632 1549
= 2841 632
imp 2840 2842
imp 558 2843
+ 471 1455
= 2845 8
+ 641 1556
= 2847 484
imp 2846 2848
imp 558 2849
all 2850
+ 492 1468
= 2852 8
+ 650 1564
= 2854 230
imp 2853 2855
imp 577 2856
all 2857
all 2858
spec 667 1435 668
spec 2859 54 2860
spec 2851 429 2861
spec 2844 20 2862
mp 558 2863 626
+ 428 1088
= 2865 428
+ 447 1099
= 2867 447
+ 678 1591
= 2869 678
imp 2868 2870
imp 558 2871
+ 470 1113
= 2873 8
+ 687 1598
= 2875 484
imp 2874 2876
imp 558 2877
all 2878
+ 491 1128
= 2880 8
+ 696 1606
= 2882 230
imp 2881 2883
imp 577 2884
all 2885
all 2886
spec 713 1088 714
spec 2887 54 2888
spec 2879 428 2889
spec 2872 96 2890
mp 558 2891 626
+ 722 1296
= 2893 722
imp 558 2894
imp 558 2895
= 2893 484
imp 1033 2897
imp 558 2898
all 2899
= 2893 230
imp 1033 2901
imp 577 2902
all 2903
all 2904
spec 747 1 748
spec 2905 54 2906
spec 2900 54 2907
spec 2896 111 2908
mp 558 2909 626
mp 558 2910 626
mp 2866 2892 2911
mp 2838 2864 2912
mp 2798 2836 2913
mp 2752 2796 2914
= 347 2749
+ 416 2753
= 338 2917
+ 2917 0
= 339 2919
imp 200 2920
imp 2918 2921
= 364 8
= 365 11
imp 1667 2924
imp 2923 2925
all 2926
= 389 8
+ 389 20
= 2929 11
imp 200 2930
imp 2928 2931
all 2932
all 2933
spec 207 347 334
spec 2934 8 2935
spec 2927 2749 2936
spec 2922 1438 2937
= 338 0
+ 417 803
+ 433 2940
+ 51 2941
+ 212 798
+ 433 2943
+ 55 2944
+ 2942 2945
+ 2941 2944
= 2947 2748
+ 418 816
+ 212 2949
+ 434 812
+ 212 2951
+ 2950 2952
= 2953 2753
+ 51 2950
+ 55 2952
+ 2955 2956
= 2957 2756
imp 2954 2958
imp 445 2959
+ 419 831
+ 434 2961
+ 435 827
+ 434 2963
+ 2962 2964
= 2965 8
+ 51 2962
+ 55 2964
+ 2967 2968
= 2969 484
imp 2966 2970
imp 445 2971
all 2972
+ 446 849
+ 435 2974
+ 451 845
+ 435 2976
+ 2975 2977
= 2978 8
+ 51 2975
+ 55 2977
+ 2980 2981
= 2982 230
imp 2979 2983
imp 489 2984
all 2985
all 2986
+ 510 1
+ 495 2988
+ 469 2989
+ 451 2990
+ 2991 96
= 2992 8
+ 51 2991
+ 2994 518
= 2995 230
imp 2993 2996
imp 489 2997
all 2998
all 2999
all 3000
spec 534 2941 547
spec 3001 2944 3002
spec 2987 54 3003
spec 2973 2748 3004
spec 2960 0 3005
mp 445 3006 553
+ 2940 2943
= 3008 430
+ 2949 2951
= 3010 449
+ 51 2949
+ 51 2951
+ 3012 3013
= 3014 2801
imp 3011 3015
imp 811 3016
+ 2961 2963
= 3018 8
+ 51 2961
+ 51 2963
+ 3020 3021
= 3022 839
imp 3019 3023
imp 811 3024
all 3025
+ 2974 2976
= 3027 8
+ 51 2974
+ 51 2976
+ 3029 3030
= 3031 230
imp 3028 3032
imp 844 3033
all 3034
all 3035
+ 2990 96
= 3037 8
+ 51 2990
+ 3039 591
= 3040 230
imp 3038 3041
imp 844 3042
all 3043
all 3044
all 3045
spec 884 2940 885
spec 3046 2943 3047
spec 3036 1 3048
spec 3026 430 3049
spec 3017 8 3050
mp 811 3051 891
+ 803 798
= 3053 429
+ 816 812
= 3055 448
+ 55 816
+ 51 812
+ 3057 3058
= 3059 632
imp 3056 3060
imp 558 3061
+ 831 827
= 3063 8
+ 55 831
+ 51 827
+ 3065 3066
= 3067 484
imp 3064 3068
imp 558 3069
all 3070
+ 849 845
= 3072 8
+ 55 849
+ 51 845
+ 3074 3075
= 3076 230
imp 3073 3077
imp 577 3078
all 3079
all 3080
+ 2989 96
= 3082 8
+ 55 2989
+ 3084 591
= 3085 230
imp 3083 3086
imp 577 3087
all 3088
all 3089
all 3090
spec 607 803 620
spec 3091 798 3092
spec 3081 54 3093
spec 3071 429 3094
spec 3062 20 3095
mp 558 3096 626
+ 802 436
= 3098 428
+ 815 452
= 3100 447
+ 988 987
= 3102 678
imp 3101 3103
imp 445 3104
+ 830 475
= 3106 8
+ 996 995
= 3108 484
imp 3107 3109
imp 445 3110
all 3111
+ 848 496
= 3113 8
+ 1005 1004
= 3115 230
imp 3114 3116
imp 489 3117
all 3118
all 3119
+ 2988 96
= 3121 8
+ 51 2988
+ 3123 518
= 3124 230
imp 3122 3125
imp 489 3126
all 3127
all 3128
all 3129
spec 534 802 547
spec 3130 436 3131
spec 3120 54 3132
spec 3112 428 3133
spec 3105 96 3134
mp 445 3135 553
+ 1028 723
= 3137 722
imp 445 3138
imp 558 3139
= 3137 484
imp 1301 3141
imp 558 3142
all 3143
= 3137 230
imp 1301 3145
imp 577 3146
all 3147
all 3148
+ 1028 591
= 3150 230
imp 1312 3151
imp 577 3152
all 3153
all 3154
all 3155
spec 607 1 620
spec 3156 54 3157
spec 3149 54 3158
spec 3144 54 3159
spec 3140 111 3160
mp 558 3161 626
mp 445 3162 553
mp 3099 3136 3163
mp 3054 3097 3164
mp 3009 3052 3165
mp 2948 3007 3166
= 242 2945
= 346 2942
+ 433 2950
= 337 3170
= 293 0
+ 3170 0
= 338 3173
imp 3172 3174
imp 3171 3175
= 362 8
= 363 0
= 364 11
imp 3178 3179
imp 3177 3180
all 3181
= 387 8
+ 387 20
= 3184 11
imp 200 3185
imp 3183 3186
all 3187
all 3188
spec 207 346 334
spec 3189 242 3190
spec 3182 2942 3191
spec 3176 2945 3192
= 337 0
+ 1685 806
+ 1684 805
= 3196 2941
+ 1691 818
= 3198 2950
+ 1694 822
= 3200 2955
imp 3199 3201
imp 811 3202
+ 1701 833
= 3204 8
+ 1704 837
= 3206 839
imp 3205 3207
imp 811 3208
all 3209
+ 1712 851
= 3211 8
+ 1715 855
= 3213 230
imp 3212 3214
imp 844 3215
all 3216
all 3217
spec 1735 805 1736
spec 3218 1 3219
spec 3210 2941 3220
spec 3203 0 3221
mp 811 3222 891
+ 1683 804
= 3224 2940
+ 1690 817
= 3226 2949
+ 1746 898
= 3228 3012
imp 3227 3229
imp 811 3230
+ 1700 832
= 3232 8
+ 1753 906
= 3234 839
imp 3233 3235
imp 811 3236
all 3237
+ 1711 850
= 3239 8
+ 1761 915
= 3241 230
imp 3240 3242
imp 844 3243
all 3244
all 3245
spec 1777 804 1778
spec 3246 1 3247
spec 3238 2940 3248
spec 3231 8 3249
mp 811 3250 891
+ 1435 803
= 3252 803
+ 1443 816
= 3254 816
+ 1788 943
= 3256 3057
imp 3255 3257
imp 558 3258
+ 1455 831
= 3260 8
+ 1795 951
= 3262 484
imp 3261 3263
imp 558 3264
all 3265
+ 1468 849
= 3267 8
+ 1803 960
= 3269 230
imp 3268 3270
imp 577 3271
all 3272
all 3273
spec 1819 803 1820
spec 3274 54 3275
spec 3266 803 3276
spec 3259 20 3277
mp 558 3278 626
+ 1088 802
= 3280 802
+ 1099 815
= 3282 815
+ 1591 988
= 3284 988
imp 3283 3285
imp 811 3286
+ 1113 830
= 3288 8
+ 1598 996
= 3290 839
imp 3289 3291
imp 811 3292
all 3293
+ 1128 848
= 3295 8
+ 1606 1005
= 3297 230
imp 3296 3298
imp 844 3299
all 3300
all 3301
spec 1848 802 1849
spec 3302 1 3303
spec 3294 802 3304
spec 3287 96 3305
mp 811 3306 891
+ 1296 1028
= 3308 1028
imp 811 3309
imp 445 3310
= 810 8
= 3308 484
imp 3312 3313
imp 445 3314
all 3315
= 3308 230
imp 3312 3317
imp 489 3318
all 3319
all 3320
+ 1296 518
= 3322 230
imp 1312 3323
imp 489 3324
all 3325
all 3326
all 3327
spec 534 1 547
spec 3328 1 3329
spec 3321 54 3330
spec 3316 1 3331
spec 3311 111 3332
mp 445 3333 553
mp 811 3334 891
mp 3281 3307 3335
mp 3253 3279 3336
mp 3225 3251 3337
mp 3197 3223 3338
= 337 1864
imp 1065 3340
imp 1862 3341
= 362 11
imp 1071 3343
imp 1868 3344
all 3345
spec 1878 111 1879
spec 3346 1685 3347
spec 3342 806 3348
mp 1860 3349 1946
mp 1061 3350 2130
subst 3194 3195 2942 3339 3351
mp 3169 3193 3352
+ 51 2944
+ 3354 2137
+ 2944 2136
= 3356 2944
+ 2952 2141
= 3358 2952
+ 51 2952
+ 3360 2144
= 3361 2956
imp 3359 3362
imp 445 3363
+ 2964 2149
= 3365 8
+ 51 2964
+ 3367 2152
= 3368 484
imp 3366 3369
imp 445 3370
all 3371
+ 2977 2158
= 3373 8
+ 51 2977
+ 3375 2161
= 3376 230
imp 3374 3377
imp 489 3378
all 3379
all 3380
+ 474 864
+ 451 3382
+ 3383 96
= 3384 8
+ 51 3383
+ 3386 518
= 3387 230
imp 3385 3388
imp 489 3389
all 3390
all 3391
all 3392
spec 534 2944 547
spec 3393 2136 3394
spec 3381 54 3395
spec 3372 2944 3396
spec 3364 0 3397
mp 445 3398 553
+ 2943 1436
= 3400 2943
+ 2951 1444
= 3402 2951
+ 3013 2190
= 3404 3013
imp 3403 3405
imp 811 3406
+ 2963 1456
= 3408 8
+ 3021 2197
= 3410 839
imp 3409 3411
imp 811 3412
all 3413
+ 2976 1469
= 3415 8
+ 3030 2205
= 3417 230
imp 3416 3418
imp 844 3419
all 3420
all 3421
+ 3382 96
= 3423 8
+ 51 3382
+ 3425 591
= 3426 230
imp 3424 3427
imp 844 3428
all 3429
all 3430
all 3431
spec 884 2943 885
spec 3432 1436 3433
spec 3422 1 3434
spec 3414 2943 3435
spec 3407 8 3436
mp 811 3437 891
+ 798 1435
= 3439 798
+ 812 1443
= 3441 812
+ 3058 1549
= 3443 3058
imp 3442 3444
imp 811 3445
+ 827 1455
= 3447 8
+ 3066 1556
= 3449 839
imp 3448 3450
imp 811 3451
all 3452
+ 845 1468
= 3454 8
+ 3075 1564
= 3456 230
imp 3455 3457
imp 844 3458
all 3459
all 3460
+ 51 864
+ 3462 591
= 3463 230
imp 968 3464
imp 844 3465
all 3466
all 3467
all 3468
spec 884 798 885
spec 3469 1435 3470
spec 3461 1 3471
spec 3453 798 3472
spec 3446 20 3473
mp 811 3474 891
+ 987 1591
= 3476 987
imp 1590 3477
imp 558 3478
+ 995 1598
= 3480 484
imp 1597 3481
imp 558 3482
all 3483
+ 1004 1606
= 3485 230
imp 1605 3486
imp 577 3487
all 3488
all 3489
spec 1021 1088 1022
spec 3490 54 3491
spec 3484 436 3492
spec 3479 96 3493
mp 558 3494 626
mp 1588 3495 1653
mp 3440 3475 3496
mp 3401 3438 3497
mp 3357 3399 3498
= 241 3354
+ 433 2952
= 258 3501
+ 3501 0
= 293 3503
imp 88 3504
imp 3502 3505
= 309 8
+ 309 20
= 3508 11
imp 200 3509
imp 3507 3510
all 3511
all 3512
spec 207 241 334
spec 3513 0 3514
spec 1676 3354 3515
spec 3506 2137 3516
= 258 0
+ 1092 1686
+ 1091 439
= 3520 2944
+ 1102 455
= 3522 2952
+ 1107 1695
= 3524 3360
imp 3523 3525
imp 811 3526
+ 1116 478
= 3528 8
+ 1121 1705
= 3530 839
imp 3529 3531
imp 811 3532
all 3533
+ 1131 499
= 3535 8
+ 1136 1716
= 3537 230
imp 3536 3538
imp 844 3539
all 3540
all 3541
spec 1157 439 1158
spec 3542 1 3543
spec 3534 2944 3544
spec 3527 0 3545
mp 811 3546 891
+ 1090 438
= 3548 2943
+ 1101 454
= 3550 2951
+ 1168 562
= 3552 3013
imp 3551 3553
imp 811 3554
+ 1115 477
= 3556 8
+ 1176 571
= 3558 839
imp 3557 3559
imp 811 3560
all 3561
+ 1130 498
= 3563 8
+ 1185 581
= 3565 230
imp 3564 3566
imp 844 3567
all 3568
all 3569
+ 1195 591
= 3571 230
imp 1194 3572
imp 844 3573
all 3574
all 3575
all 3576
spec 884 1090 885
spec 3577 438 3578
spec 3570 1 3579
spec 3562 2943 3580
spec 3555 8 3581
mp 811 3582 891
+ 1213 633
= 3584 3058
imp 1212 3585
imp 811 3586
+ 1221 642
= 3588 839
imp 1220 3589
imp 811 3590
all 3591
+ 1230 651
= 3593 230
imp 1229 3594
imp 844 3595
all 3596
all 3597
+ 1240 591
= 3599 230
imp 1239 3600
imp 844 3601
all 3602
all 3603
all 3604
spec 884 1089 885
spec 3605 437 3606
spec 3598 1 3607
spec 3592 798 3608
spec 3587 20 3609
mp 811 3610 891
mp 1210 3611 1327
mp 3549 3583 3612
mp 3521 3547 3613
= 258 1336
imp 1863 3615
imp 1334 3616
= 295 11
imp 1863 3618
imp 1340 3619
all 3620
spec 1352 54 1353
spec 3621 1092 3622
spec 3617 1686 3623
mp 1332 3624 1431
mp 1859 3625 2001
subst 3518 3519 3354 3614 3626
mp 3500 3517 3627
mp 2260 3628 2311
subst 3172 3355 2945 3499 3629
mp 3168 3353 3630
subst 2939 2946 2749 3167 3631
mp 2916 2938 3632
mp 1658 3633 2054
subst 2734 2750 2569 2915 3634
mp 2733 2747 3635
subst 2568 2570 425 2732 3636
spec 210 348 334
subst 2565 2566 425 3637 3638
mp 2540 2564 3639
= 1 2136
= 1 1949
imp 2543 3642
spec 216 1 1952
spec 3643 2136 3644
= 1 1436
= 1 213
imp 2543 3647
spec 1961 1 1962
spec 3648 1436 3649
= 1 1435
= 1 1958
imp 2543 3652
spec 1971 1 1972
spec 3653 1435 3654
= 1 1088
= 1 1968
imp 2543 3657
spec 1981 1 1982
spec 3658 1088 3659
= 1 1
= 1 1978
imp 2543 3662
spec 1991 1 1992
spec 3663 1 3664
refl 1
law 3666
mp 3661 3665 3667
mp 3656 3660 3668
mp 3651 3655 3669
mp 3646 3650 3670
mp 3641 3645 3671
mp 2539 3640 3672
subst 415 2322 425 2538 3673
subst 415 425 406 2320 3674
mp 412 413 3675
intro 3676
mp 361 410 3677
+ 351 0
= 3679 338
imp 3680 83
all 3681
imp 3682 83
+ 370 0
= 3684 364
imp 3685 83
all 3686
imp 3687 83
+ 364 8
= 376 3689
imp 3690 83
all 3691
imp 3692 83
imp 166 3693
imp 3688 3694
+ 785 0
= 3696 389
imp 3697 83
all 3698
imp 3699 83
+ 787 0
+ 389 8
= 3701 3702
imp 3703 83
all 3704
imp 3705 83
imp 92 3706
imp 3700 3707
all 3708
+ 309 220
+ 302 3710
+ 3711 317
+ 3712 0
= 3713 96
imp 3714 83
all 3715
imp 3716 83
+ 3712 20
+ 3718 0
= 3719 119
imp 3720 83
all 3721
imp 3722 83
imp 92 3723
imp 3717 3724
all 3725
all 3726
spec 128 405 334
spec 3727 347 3728
spec 3709 147 3729
spec 3695 8 3730
= 251 293
imp 3732 83
all 3733
imp 3734 83
+ 350 0
= 3736 337
imp 3737 83
all 3738
imp 3739 83
+ 369 0
= 3741 362
imp 3742 83
all 3743
imp 3744 83
= 288 8
imp 3746 83
all 3747
imp 3748 83
+ 362 8
= 3684 3750
imp 3751 83
all 3752
imp 3753 83
imp 3749 3754
imp 3745 3755
+ 784 0
= 3757 387
imp 3758 83
all 3759
imp 3760 83
+ 1077 0
+ 387 8
= 3762 3763
imp 3764 83
all 3765
imp 3766 83
imp 92 3767
imp 3761 3768
all 3769
+ 3711 0
= 3771 96
imp 3772 83
all 3773
imp 3774 83
+ 3711 20
+ 3776 0
= 3777 119
imp 3778 83
all 3779
imp 3780 83
imp 92 3781
imp 3775 3782
all 3783
all 3784
spec 128 404 334
spec 3785 346 3786
spec 3770 111 3787
spec 3756 242 3788
+ 283 0
= 3790 220
imp 3791 83
all 3792
imp 3793 83
+ 368 0
= 3795 8
imp 3796 83
all 3797
imp 3798 83
+ 111 8
= 3741 3800
imp 3801 83
all 3802
imp 3803 83
imp 3799 3804
imp 282 3805
+ 1347 0
+ 220 8
= 3807 3808
imp 3809 83
all 3810
imp 3811 83
imp 92 3812
imp 292 3813
all 3814
+ 302 20
+ 3816 0
= 3817 119
imp 3818 83
all 3819
imp 3820 83
imp 92 3821
imp 307 3822
all 3823
all 3824
spec 128 96 334
spec 3825 20 3826
spec 3815 248 3827
spec 3806 111 3828
mp 116 3829 334
imp 1335 3799
spec 94 248 334
spec 3831 111 3832
mp 249 3833 334
mp 3794 3830 3834
mp 3740 3789 3835
= 111 242
imp 1065 3749
spec 94 111 334
spec 3838 242 3839
= 0 293
refl 242
law 3842
subst 3841 242 111 334 3843
mp 3837 3840 3844
mp 3735 3836 3845
mp 3683 3731 3846
mp 191 3847 334
mp 357 3678 3848
mp 345 349 3849
intro 3850
mp 333 336 3851
intro 3852
intro 3853
intro 3854
gen 3855
gen 3856
gen 3857
gen 3858
gen 3859
spec 332 111 3860
spec 325 96 3861
spec 316 20 3862
spec 301 8 3863
spec 287 0 3864
mp 116 3865 334
mp 249 3866 334
mp 264 3867 334
intro 3868
s 111
+ 3870 0
= 3871 220
imp 3872 83
all 3873
imp 3874 83
= 10 219
imp 3876 83
all 3877
imp 3878 83
+ 8 54
+ 3880 0
= 3881 219
imp 3882 83
all 3883
imp 3884 83
imp 3879 3885
= 3881 20
imp 3887 83
all 3888
imp 3889 83
imp 191 3890
all 3891
= 131 3880
imp 3893 83
all 3894
imp 3895 83
imp 3896 83
s 96
+ 3898 0
= 3899 8
imp 3900 83
all 3901
imp 3902 83
imp 3903 83
imp 3904 183
+ 0 54
spec 197 8 334
spec 3905 3906 3907
+ 20 3880
s 3909
+ 3910 0
= 3911 3909
imp 3912 83
all 3913
imp 3914 83
+ 8 3906
spec 143 3916 334
+ 9 130
+ 3918 0
= 3919 3909
imp 3920 83
all 3921
imp 3922 83
= 3911 3918
imp 3924 83
all 3925
imp 3926 83
+ 96 247
s 3928
+ 3929 0
+ 130 3898
= 3930 3931
imp 3932 83
all 3933
imp 3934 83
+ 3931 0
= 3936 8
imp 3937 83
all 3938
imp 3939 83
= 3930 8
imp 3941 83
all 3942
imp 3943 83
imp 3940 3944
imp 3935 3945
+ 111 241
s 3947
+ 3948 0
= 3949 20
imp 3950 83
all 3951
imp 3952 83
= 3949 8
imp 3954 83
all 3955
imp 3956 83
imp 92 3957
imp 3953 3958
all 3959
+ 147 9
s 3916
spec 109 3962 334
spec 3960 3961 3963
spec 3946 3916 3964
+ 3962 1
= 3966 3961
spec 3925 1 334
+ 3910 1
= 3969 0
+ 416 420
+ 55 3971
= 0 3918
= 3918 0
+ 433 54
+ 55 3975
+ 416 54
+ 51 3977
+ 3976 3978
+ 3975 3977
= 3980 3971
+ 212 54
+ 417 54
+ 3982 3983
+ 417 420
= 3984 3985
+ 55 3982
+ 51 3983
+ 3987 3988
+ 55 3985
= 3989 3990
imp 3986 3991
imp 558 3992
+ 434 54
+ 418 54
+ 3994 3995
= 3996 8
+ 55 3994
+ 51 3995
+ 3998 3999
= 4000 484
imp 3997 4001
imp 558 4002
all 4003
= 2674 8
+ 55 436
+ 51 428
+ 4006 4007
= 4008 230
imp 4005 4009
imp 577 4010
all 4011
all 4012
+ 452 96
= 4014 8
+ 987 591
= 4016 230
imp 4015 4017
imp 577 4018
all 4019
all 4020
all 4021
spec 607 3975 620
spec 4022 3977 4023
spec 4013 54 4024
spec 4004 3971 4025
spec 3993 0 4026
mp 558 4027 626
spec 2713 8 2725
mp 445 4029 553
mp 721 4030 762
mp 3981 4028 4031
= 9 3978
= 147 3976
+ 416 3982
= 9 4035
+ 4035 0
= 3918 4037
imp 778 4038
imp 4036 4039
= 130 8
= 3898 0
= 3931 11
imp 4042 4043
imp 4041 4044
all 4045
= 3898 8
+ 3898 20
= 4048 11
imp 200 4049
imp 4047 4050
all 4051
all 4052
spec 207 147 334
spec 4053 9 4054
spec 4046 3976 4055
spec 4040 3978 4056
+ 51 3975
+ 433 1
+ 55 4059
+ 4058 4060
+ 3975 4059
= 4062 3975
+ 212 1
+ 3982 4064
= 4065 3982
+ 51 3982
+ 55 4064
+ 4067 4068
= 4069 3987
imp 4066 4070
imp 445 4071
+ 434 1
+ 3994 4073
= 4074 8
+ 51 3994
+ 55 4073
+ 4076 4077
= 4078 484
imp 4075 4079
imp 445 4080
all 4081
= 1587 8
+ 51 436
+ 55 1088
+ 4084 4085
= 4086 230
imp 4083 4087
imp 489 4088
all 4089
all 4090
+ 679 518
= 4092 230
imp 4015 4093
imp 489 4094
all 4095
all 4096
all 4097
spec 534 3975 547
spec 4098 4059 4099
spec 4091 54 4100
spec 4082 3975 4101
spec 4072 0 4102
mp 445 4103 553
spec 1630 8 1650
mp 811 4105 891
mp 558 4106 626
mp 4063 4104 4107
= 0 4060
= 54 4058
+ 433 3982
= 54 4111
+ 4111 0
= 2134 4113
imp 88 4114
imp 4112 4115
spec 2272 4058 2275
spec 4116 4060 4117
= 54 3975
spec 1951 3975 1953
spec 1957 54 1963
mp 1985 4121 1996
mp 4119 4120 4122
mp 4110 4118 4123
+ 416 4064
= 0 4125
= 4125 0
+ 0 4059
+ 8 4064
= 4129 11
= 4064 0
= 4064 2
refl 4059
law 4133
subst 4132 433 1 1414 4134
subst 4131 810 1 1380 4135
refl 4128
law 4137
subst 4130 4059 1 4136 4138
+ 0 4064
= 4125 4140
refl 4060
law 4142
subst 4141 55 0 2305 4143
subst 4127 4128 2 4139 4144
subst 4127 2 0 2283 4145
subst 4126 4060 0 4146 4143
mp 4109 4124 4147
subst 2135 4061 3976 4108 4148
subst 772 209 3976 4149 2314
mp 4034 4057 4150
= 2268 0
+ 416 1
+ 51 4153
+ 4058 4154
+ 3975 4153
= 4156 3977
+ 417 1
+ 3982 4158
= 4159 3983
+ 51 4158
+ 4067 4161
= 4162 3988
imp 4160 4163
imp 811 4164
+ 418 1
+ 3994 4166
= 4167 8
+ 51 4166
+ 4076 4169
= 4170 839
imp 4168 4171
imp 811 4172
all 4173
= 983 8
+ 51 802
+ 4084 4176
= 4177 230
imp 4175 4178
imp 844 4179
all 4180
all 4181
+ 679 591
= 4183 230
imp 4015 4184
imp 844 4185
all 4186
all 4187
all 4188
spec 884 3975 885
spec 4189 4153 4190
spec 4182 1 4191
spec 4174 3977 4192
spec 4165 0 4193
mp 811 4194 891
spec 1032 8 1053
mp 445 4196 553
mp 558 4197 626
mp 4157 4195 4198
= 8 4154
= 2268 4113
imp 200 4201
imp 4112 4202
= 739 11
imp 1667 4204
imp 2267 4205
all 4206
spec 2273 8 2274
spec 4207 4058 4208
spec 4203 4154 4209
mp 4110 4210 4123
+ 433 4158
= 0 4212
= 4212 0
+ 1 4153
+ 1 4158
= 4216 5
= 4158 0
= 4158 2
refl 4153
law 4220
subst 4219 416 8 2038 4221
subst 4218 2014 8 2016 4222
refl 4215
law 4224
subst 4217 4153 8 4223 4225
+ 0 4158
= 4212 4227
refl 4154
law 4229
subst 4228 51 1 1425 4230
subst 4214 4215 2008 4226 4231
subst 4214 2008 8 2009 4232
subst 4213 4154 8 4233 4230
mp 4200 4211 4234
subst 4152 4155 3978 4199 4235
spec 210 8 334
subst 778 2134 3978 4236 4237
mp 4033 4151 4238
subst 3974 3979 3972 4032 4239
refl 3961
law 4241
subst 3973 3961 3972 4240 4242
+ 51 4059
+ 3972 4244
+ 3971 4059
= 4246 3971
+ 3985 4064
= 4248 3985
+ 51 4064
+ 3990 4250
= 4251 3990
imp 4249 4252
imp 558 4253
+ 418 420
+ 4255 4073
= 4256 8
+ 55 4255
+ 51 4073
+ 4258 4259
= 4260 484
imp 4257 4261
imp 558 4262
all 4263
= 2461 8
+ 55 421
+ 51 1088
+ 4266 4267
= 4268 230
imp 4265 4269
imp 577 4270
all 4271
all 4272
+ 457 96
= 4274 8
+ 681 591
= 4276 230
imp 4275 4277
imp 577 4278
all 4279
all 4280
all 4281
spec 607 3971 620
spec 4282 4059 4283
spec 4273 54 4284
spec 4264 3971 4285
spec 4254 0 4286
mp 558 4287 626
spec 2507 8 2530
mp 558 4289 626
mp 2503 4290 2533
mp 4247 4288 4291
= 1 4244
= 3962 3972
+ 416 3985
= 3910 4295
+ 4295 0
= 3969 4297
imp 2543 4298
imp 4296 4299
= 3929 8
+ 3929 1
= 4302 11
imp 2543 4303
imp 4301 4304
all 4305
= 3948 8
+ 3948 20
= 4308 11
imp 200 4309
imp 4307 4310
all 4311
all 4312
spec 207 3962 334
spec 4313 1 4314
spec 4306 3972 4315
spec 4300 4244 4316
= 3910 0
+ 54 3916
+ 54 3909
= 4320 0
+ 55 3977
+ 4058 4322
+ 55 3983
+ 4067 4324
= 4325 3990
imp 3986 4326
imp 445 4327
+ 55 3995
+ 4076 4329
= 4330 484
imp 3997 4331
imp 445 4332
all 4333
+ 55 428
+ 4084 4335
= 4336 230
imp 4005 4337
imp 489 4338
all 4339
all 4340
spec 4098 3977 4099
spec 4341 54 4342
spec 4334 3971 4343
spec 4328 0 4344
mp 445 4345 553
mp 3981 4346 4031
= 3916 4322
= 3909 0
= 4320 4113
imp 4349 4350
imp 4112 4351
= 3928 0
+ 54 3928
= 4354 11
imp 4353 4355
imp 2267 4356
all 4357
spec 2273 3916 2274
spec 4358 4058 4359
spec 4352 4322 4360
mp 4110 4361 4123
+ 4154 3976
+ 4153 3975
= 4364 3977
+ 4158 3982
= 4366 3983
+ 4161 3987
= 4368 4324
imp 4367 4369
imp 445 4370
+ 4166 3994
= 4372 8
+ 4169 3998
= 4374 484
imp 4373 4375
imp 445 4376
all 4377
= 3098 8
+ 4176 4006
= 4380 230
imp 4379 4381
imp 489 4382
all 4383
all 4384
+ 815 96
= 4386 8
+ 988 518
= 4388 230
imp 4387 4389
imp 489 4390
all 4391
all 4392
all 4393
spec 534 4153 547
spec 4394 3975 4395
spec 4385 54 4396
spec 4378 3977 4397
spec 4371 0 4398
mp 445 4399 553
spec 3140 8 3160
mp 558 4401 626
mp 445 4402 553
mp 4365 4400 4403
= 3906 3976
= 20 4212
= 3880 0
+ 4212 0
= 3909 4408
imp 4407 4409
imp 4406 4410
= 247 0
= 3928 11
imp 4412 4413
imp 199 4414
all 4415
= 117 11
imp 200 4417
imp 1868 4418
all 4419
all 4420
spec 207 8 334
spec 4421 3906 4422
spec 4416 4154 4423
spec 4411 3976 4424
mp 4200 4425 4234
+ 4060 4058
+ 4059 3975
= 4428 3975
+ 4064 3982
= 4430 3982
+ 4068 4067
= 4432 3987
imp 4431 4433
imp 558 4434
+ 4073 3994
= 4436 8
+ 4077 4076
= 4438 484
imp 4437 4439
imp 558 4440
all 4441
= 1254 8
+ 4085 4084
= 4444 230
imp 4443 4445
imp 577 4446
all 4447
all 4448
+ 1099 96
= 4450 8
+ 1258 591
= 4452 230
imp 4451 4453
imp 577 4454
all 4455
all 4456
all 4457
spec 607 4059 620
spec 4458 3975 4459
spec 4449 54 4460
spec 4442 3975 4461
spec 4435 0 4462
mp 558 4463 626
spec 1300 8 1323
mp 811 4465 891
mp 445 4466 553
mp 4429 4464 4467
= 8 4125
+ 4125 0
= 3880 4470
imp 1863 4471
imp 4469 4472
= 247 11
imp 1863 4474
imp 40 4475
all 4476
spec 207 0 334
spec 206 54 4478
spec 4477 4060 4479
spec 4473 4058 4480
mp 4109 4481 4147
mp 4110 4482 4123
subst 4407 4427 3976 4468 4483
mp 4405 4426 4484
subst 4349 4363 4322 4404 4485
mp 4348 4362 4486
subst 4321 4323 3972 4347 4487
spec 210 3916 334
subst 4318 4319 3972 4488 4489
mp 4294 4317 4490
= 1 4059
spec 3643 4059 3644
spec 3648 1 3649
mp 3661 4494 3667
mp 4492 4493 4495
mp 4293 4491 4496
subst 3970 4245 3972 4292 4497
subst 3970 3972 3961 4243 4498
mp 3967 3968 4499
intro 4500
mp 3927 3965 4501
= 131 96
imp 4503 83
all 4504
imp 4505 83
= 3936 119
imp 4507 83
all 4508
imp 4509 83
imp 3903 4510
imp 4506 4511
= 3899 111
imp 4513 83
all 4514
imp 4515 83
+ 4048 0
= 4517 3800
imp 4518 83
all 4519
imp 4520 83
imp 92 4521
imp 4516 4522
all 4523
= 3871 96
imp 4525 83
all 4526
imp 4527 83
+ 3870 20
+ 4529 0
= 4530 119
imp 4531 83
all 4532
imp 4533 83
imp 92 4534
imp 4528 4535
all 4536
all 4537
spec 128 147 334
spec 4538 8 4539
spec 4524 9 4540
spec 4512 3906 4541
mp 191 4542 334
mp 3896 4543 334
mp 3923 4502 4544
mp 3915 3917 4545
intro 4546
mp 3897 3908 4547
intro 4548
gen 4549
gen 4550
spec 3892 111 4551
spec 3886 96 4552
mp 3875 4553 334
mp 263 334 4554
mp 264 3869 4555
intro 4556
= 3899 220
imp 4558 83
all 4559
imp 4560 83
spec 3886 20 4552
mp 4561 4562 334
mp 246 334 4563
mp 249 4557 4564
intro 4565
imp 270 83
imp 265 4567
imp 4568 83
imp 297 83
all 4570
imp 4571 83
imp 4572 260
= 288 295
imp 4574 83
all 4575
imp 4576 83
imp 4577 145
imp 4578 83
imp 4573 4579
imp 4580 83
= 11 219
imp 4582 83
all 4583
imp 4584 83
imp 4581 4585
= 28 302
imp 4587 83
all 4588
imp 4589 83
imp 4590 4582
= 303 20
imp 4592 83
all 4593
imp 4594 83
imp 4595 145
imp 4596 83
imp 4591 4597
imp 4598 83
= 11 302
imp 4600 83
all 4601
imp 4602 83
imp 4599 4603
all 4604
spec 186 111 334
spec 4605 241 4606
spec 4586 0 4607
mp 4569 4608 334
mp 278 4566 4609
intro 4610
imp 257 83
imp 250 4612
imp 4613 83
= 259 219
imp 4615 83
all 4616
imp 4617 83
imp 4618 243
= 288 258
imp 4620 83
all 4621
imp 4622 83
imp 4623 145
imp 4624 83
imp 4619 4625
imp 4626 83
imp 4627 4585
spec 4605 247 4606
spec 4628 8 4629
mp 4614 4630 334
mp 274 4611 4631
intro 4632
mp 270 334 334
intro 4634
intro 4635
mp 4568 334 4636
intro 4637
dne 4638
mp 270 4633 4639
intro 4640
mp 265 334 334
intro 4642
intro 4643
mp 4568 334 4644
intro 4645
dne 4646
mp 265 4641 4647
intro 4648
mp 257 334 334
intro 4650
intro 4651
mp 4613 334 4652
intro 4653
dne 4654
mp 257 4649 4655
intro 4656
mp 250 334 334
intro 4658
intro 4659
mp 4613 334 4660
intro 4661
dne 4662
mp 250 4657 4663
intro 4664
intro 4665
intro 4666
intro 4667
intro 4668
gen 4669
gen 4670
gen 4671
gen 4672
gen 4673
intro 4674
* 302 8
+ 4676 220
* 219 8
+ 4678 111
+ 4677 4679
= 4680 0
* 221 0
+ 4682 223
+ 302 219
* 4684 8
+ 220 111
+ 4685 4686
= 4687 0
+ 70 223
* 96 8
+ 4690 4686
+ 4690 0
= 4691 4692
refl 4689
law 4694
subst 4693 223 8 334 4695
+ 64 4686
= 4687 4697
refl 4683
law 4699
subst 4698 221 20 334 4700
subst 4688 4689 230 4696 4701
* 0 220
* 0 219
+ 96 111
+ 4704 4705
+ 4703 4706
= 0 4687
+ 4703 4704
+ 4709 4705
* 8 219
* 8 302
+ 4711 4712
+ 4713 0
+ 4712 0
+ 4711 4715
= 4714 4716
* 20 302
+ 4718 8
+ 4719 0
+ 4718 11
= 4720 4721
all 4722
spec 26 4703 334
spec 4723 4704 4724
spec 4717 4705 4725
+ 4709 223
+ 4713 4686
= 4728 4714
+ 0 220
= 251 4730
spec 18 111 334
spec 4731 96 4732
refl 4727
law 4734
subst 4729 223 4705 4733 4735
+ 0 4686
= 4687 4737
= 4685 0
+ 220 219
* 4740 0
+ 219 302
* 4742 8
= 4743 0
+ 227 225
+ 4678 4676
= 4746 0
+ 4703 225
+ 4711 4676
+ 4711 0
= 4749 4750
* 302 0
* 0 302
= 4752 4753
spec 66 219 334
spec 4754 0 4755
refl 4748
law 4757
subst 4751 225 4704 4756 4758
+ 0 4676
= 4746 4760
= 225 4704
spec 66 220 334
spec 4762 0 4763
refl 4745
law 4765
subst 4761 227 4703 4764 4766
subst 4747 4748 4709 4759 4767
* 4742 0
+ 225 4752
= 4769 4770
+ 302 8
* 4772 0
+ 4752 59
= 4773 4774
all 4775
spec 80 220 334
spec 4776 219 4777
spec 4771 0 4778
subst 4744 4745 4709 4768 4779
= 4685 64
+ 0 302
= 303 4782
spec 18 219 334
spec 4783 220 4784
refl 4682
law 4786
subst 4781 221 4740 4785 4787
subst 4739 4741 4709 4780 4788
subst 4738 4682 4709 4789 4700
subst 4688 4727 4710 4736 4790
subst 4688 4710 4707 4726 4791
subst 4708 4683 4707 4792 4700
+ 4704 111
+ 4703 96
+ 4794 4795
+ 4712 220
+ 4711 111
+ 4797 4798
= 4799 0
+ 4703 4705
+ 4704 4801
+ 4712 4750
= 4803 4716
* 20 317
+ 4805 11
+ 4805 0
+ 8 4807
= 4806 4808
all 4809
spec 37 4704 334
spec 4810 4703 4811
spec 4804 4705 4812
+ 111 4795
+ 4704 4814
+ 220 4798
+ 4712 4816
= 4817 4715
= 4816 0
+ 4703 223
+ 4711 4686
= 4821 4750
refl 4820
law 4823
subst 4822 223 4705 4733 4824
+ 220 4750
+ 4711 251
= 4826 4827
+ 219 11
+ 8 288
= 4829 4830
all 4831
spec 37 111 334
spec 4832 4703 4833
spec 4828 96 4834
subst 4819 4820 4801 4825 4835
refl 4815
law 4837
subst 4818 4814 4801 4836 4838
+ 4797 0
+ 4712 251
= 4840 4841
+ 4805 8
+ 4843 0
= 4844 4806
all 4845
spec 26 4704 334
spec 4846 111 4847
spec 4842 4795 4848
subst 4800 4815 4802 4839 4849
subst 4800 4802 4707 4813 4850
+ 4794 228
+ 4797 4679
= 4853 4840
+ 0 111
= 4679 4855
refl 228
law 4857
subst 4856 227 4703 4764 4858
refl 4852
law 4860
subst 4854 228 4795 4859 4861
+ 0 4679
= 4680 4863
= 4677 4730
refl 226
law 4866
subst 4865 225 4704 4756 4867
refl 229
law 4869
subst 4864 226 4794 4868 4870
subst 4681 4852 4796 4862 4871
subst 4681 4796 4707 4851 4872
subst 4681 4707 4683 4793 4873
subst 4681 4683 230 4702 4874
intro 4875
intro 4876
gen 4877
gen 4878
gen 4879
gen 4880
gen 4881
gen 4882
gen 4883
mp 240 4675 4884
intro 4885
+ 434 8
= 0 4887
= 4887 0
spec 6 0 334
= 4887 16
refl 213
law 4892
subst 4891 212 1 1403 4893
subst 4889 5 0 4890 4894
subst 4888 213 0 4895 4893
subst 200 0 213 4896 334
intro 4897
gen 4898
gen 4899
gen 4900
mp 218 4886 4901
intro 4902
spec 18 0 334
spec 17 54 4904
= 0 3880
s 2
s 2014
= 4908 147
refl 4907
law 4910
subst 4909 2 0 2283 4911
addS 0 1
law 4913
subst 4407 4907 147 4912 4914
refl 3906
law 4916
subst 4906 3906 147 4915 4917
subst 772 3906 209 4905 4918
gen 4919
mp 211 4903 4920
intro 4921
= 223 0
+ 8 20
+ 20 96
= 4925 28
refl 4924
law 4927
subst 4926 20 0 334 4928
+ 0 96
= 223 4930
refl 201
law 4932
subst 4931 96 8 334 4933
subst 4923 4924 11 4929 4934
intro 4935
intro 4936
gen 4937
gen 4938
gen 4939
gen 4940
mp 208 4922 4941
intro 4942
imp 158 83
spec 193 0 334
spec 192 8 4945
mp 4944 4946 334
mp 166 334 4947
intro 4948
dne 4949
intro 4950
gen 4951
gen 4952
mp 198 4943 4953
intro 4954
= 0 8
imp 4956 83
spec 169 0 334
spec 168 8 4958
imp 105 83
imp 4960 183
spec 160 8 334
spec 4961 0 4962
mp 154 4963 334
mp 158 4959 4964
imp 200 105
spec 94 8 334
spec 4966 0 4967
refl 0
law 4969
subst 4956 0 8 334 4970
mp 88 4968 4971
mp 92 334 4972
intro 4973
mp 4957 4965 4974
intro 4975
gen 4976
gen 4977
mp 194 4955 4978
intro 4979
imp 101 83
= 16 20
spec 181 8 334
= 4924 0
mp 175 334 334
intro 4985
intro 4986
mp 178 334 4987
intro 4988
dne 4989
= 112 8
imp 4991 83
all 4992
imp 4993 83
imp 4994 83
= 11 111
imp 4996 83
all 4997
imp 4998 83
imp 4995 4999
spec 160 20 334
spec 5000 8 5001
mp 4981 5002 334
mp 174 4990 5003
spec 17 8 4904
subst 4984 11 20 5004 5005
mp 4982 4983 5006
intro 5007
mp 183 334 5008
intro 5009
mp 176 334 334
intro 5011
intro 5012
mp 178 334 5013
intro 5014
dne 5015
mp 101 5016 334
subst 4956 0 1 5017 4970
spec 86 20 334
subst 4999 1 0 5018 5019
mp 183 334 5020
intro 5021
mp 4981 5010 5022
intro 5023
dne 5024
intro 5025
gen 5026
gen 5027
gen 5028
mp 187 4980 5029
intro 5030
= 3899 20
imp 5032 83
all 5033
imp 5034 83
spec 152 0 334
mp 146 5036 334
spec 4526 0 334
+ 3870 8
= 5039 0
= 0 96
= 0 117
refl 119
law 5043
subst 5042 119 20 334 5044
refl 20
law 5046
subst 5041 20 119 5045 5047
= 5039 112
= 0 20
refl 8
law 5051
subst 5050 8 147 334 5052
+ 54 4930
+ 96 147
+ 111 9
= 0 5056
= 5056 0
+ 96 209
+ 111 2134
= 5060 0
+ 54 97
+ 54 3800
= 5063 209
= 112 4855
spec 18 96 334
spec 5065 0 5066
refl 5062
law 5068
subst 5064 97 4930 5067 5069
+ 111 209
+ 54 112
= 5071 5072
+ 220 11
+ 8 251
= 5074 5075
all 5076
spec 37 96 334
spec 5077 54 5078
spec 5073 0 5079
subst 5061 5062 5054 5070 5080
= 5056 112
refl 5055
law 5083
subst 5082 147 209 4919 5084
subst 5058 5059 5054 5081 5085
subst 5057 5055 5054 5086 5084
+ 739 0
+ 54 111
+ 5089 8
= 5090 0
+ 5089 0
= 5092 5072
+ 2134 0
+ 54 11
= 5094 5095
all 5096
spec 26 54 334
spec 5097 96 5098
spec 5093 0 5099
subst 5091 5062 5054 5070 5100
= 5039 16
= 3870 0
spec 5065 54 5066
= 0 258
s 1372
s 2081
= 5107 147
refl 5106
law 5109
subst 5108 1372 96 1374 5110
addS 96 1
law 5112
subst 3518 5106 3898 5111 5113
refl 241
law 5115
subst 5105 241 3898 5114 5116
subst 5103 241 739 5104 5117
refl 3899
law 5119
subst 5102 3898 739 5118 5120
subst 5040 5088 5054 5101 5121
subst 5040 5054 5055 5087 5122
subst 5049 147 8 5053 5123
subst 5040 119 20 5048 5124
mp 5032 5038 5125
intro 5126
mp 4528 334 5127
intro 5128
gen 5129
mp 150 5037 5130
intro 5131
dne 5132
mp 5035 334 5133
intro 5134
= 96 97
subst 4956 0 1 334 4970
= 0 1372
refl 1895
law 5139
subst 5138 1895 20 1897 5140
subst 5136 1 0 5137 5141
subst 1667 28 8 334 5142
mp 40 334 5143
intro 5144
dne 5145
mp 5035 334 5146
intro 5147
mp 146 5135 5148
intro 5149
dne 5150
mp 5035 334 5151
intro 5152
gen 5153
mp 91 334 5154
intro 5155
dne 5156
intro 5157
intro 5158
gen 5159
gen 5160
mp 170 5031 5161
intro 5162
= 11 130
imp 5164 83
all 5165
imp 5166 83
imp 195 5167
all 5168
imp 160 5169
all 5170
imp 86 83
= 11 1
imp 5173 83
all 5174
imp 5175 83
imp 5172 5176
all 5177
ind 160
spec 86 0 334
mp 86 334 5180
intro 5181
dne 5182
intro 5183
gen 5184
mp 5178 5179 5185
= 28 3898
imp 5187 83
all 5188
imp 5189 83
= 11 3870
imp 5191 83
all 5192
imp 5193 83
spec 137 0 334
spec 136 20 5195
spec 5000 0 334
= 3871 8
imp 5198 83
all 5199
imp 5200 83
= 3871 9
imp 5202 83
all 5203
imp 5204 83
imp 4994 5205
spec 137 20 334
spec 5206 0 5207
mp 105 5208 334
subst 5201 147 8 5053 5209
mp 5035 334 5210
intro 5211
mp 4960 5197 5212
mp 183 5196 5213
subst 5194 147 8 5053 5214
mp 5190 334 5215
intro 5216
gen 5217
mp 150 5037 5218
intro 5219
dne 5220
mp 5167 334 5221
intro 5222
= 11 3898
imp 5224 83
all 5225
imp 5226 83
spec 86 9 334
subst 5227 1 0 5137 5228
mp 5167 334 5229
intro 5230
mp 146 5223 5231
intro 5232
dne 5233
intro 5234
gen 5235
intro 5236
gen 5237
mp 5171 5186 5238
mp 161 5163 5239
intro 5240
= 147 1
imp 5242 83
= 9 147
imp 5244 83
all 5245
imp 5246 83
imp 5243 5247
imp 152 5248
all 5249
imp 3661 83
= 1 147
imp 5252 83
all 5253
imp 5254 83
imp 5251 5255
ind 152
mp 3661 334 3667
intro 5258
dne 5259
intro 5260
mp 5256 5257 5261
= 147 147
spec 5245 0 334
refl 147
law 5265
mp 5263 5264 5266
intro 5267
intro 5268
intro 5269
gen 5270
mp 5250 5262 5271
mp 153 5241 5272
intro 5273
nz 0
law 5275
+ 8 147
= 5277 2014
+ 0 9
= 5279 2
= 9 1
imp 5280 5281
+ 0 130
= 5283 16
imp 5284 4041
all 5285
spec 49 147 334
spec 5286 1 5287
spec 5282 8 5288
+ 20 9
= 5290 0
+ 130 8
= 5292 0
= 0 1895
refl 2014
law 5295
subst 5294 2014 8 2016 5296
subst 5293 8 2014 5297 334
+ 54 16
= 0 5292
+ 2268 8
= 5301 0
+ 54 21
= 5303 209
= 28 45
spec 18 8 334
spec 5305 0 5306
refl 5095
law 5308
subst 5304 11 16 5307 5309
+ 2268 0
+ 54 28
= 5311 5312
spec 5097 8 5098
spec 5313 0 5314
subst 5302 5095 5299 5310 5315
= 5292 16
spec 5305 54 5306
= 0 247
s 1895
= 5320 147
refl 4908
law 5322
subst 5321 2014 8 2016 5323
addS 8 1
law 5325
subst 4412 4908 9 5324 5326
refl 3880
law 5328
subst 5319 3880 9 5327 5329
subst 778 3880 2134 5318 5330
refl 10
law 5332
subst 5317 9 2134 5331 5333
subst 5293 5094 5299 5316 5334
subst 5300 10 5299 5335 5333
+ 8 209
+ 20 2134
= 5338 0
+ 20 209
= 5340 5312
+ 96 11
+ 8 97
= 5342 5343
all 5344
spec 37 8 334
spec 5345 54 5346
spec 5341 0 5347
subst 5339 5095 5299 5310 5348
= 5290 28
refl 5277
law 5351
subst 5350 147 209 4919 5352
subst 5291 5337 5299 5349 5353
subst 5291 5299 10 5336 5354
subst 5291 10 2014 5298 5355
mp 5278 5289 5356
mp 5242 5276 5357
mp 83 334 5358
intro 5359
gen 5360
mp 141 334 5361
intro 5362
dne 5363
intro 5364
gen 5365
mp 144 5274 5366
intro 5367
= 3899 130
imp 5369 83
all 5370
imp 5371 83
spec 5370 0 334
+ 3898 8
= 5374 147
= 0 119
refl 28
law 5377
subst 5376 28 8 334 5378
subst 5050 8 28 5379 5052
= 5374 0
+ 54 45
s 28
s 119
= 0 5384
= 5384 0
+ 45 54
+ 8 96
+ 5388 54
= 5389 0
+ 0 2268
= 5337 5095
spec 37 0 334
spec 36 54 5393
spec 5392 20 5394
+ 0 247
+ 8 241
= 5397 11
= 97 4930
spec 18 20 334
spec 5399 54 5400
refl 5396
law 5402
subst 5398 247 2268 5401 5403
+ 5388 0
= 5405 5343
spec 26 0 334
spec 25 20 5407
spec 5406 54 5408
subst 5390 5396 5391 5404 5409
subst 5390 5391 5382 5395 5410
s 45
= 0 5389
+ 45 1
s 5414
+ 5388 1
s 5416
= 5417 147
add0 45
law 5419
refl 5415
law 5421
subst 5418 5414 45 5420 5422
addS 45 1
law 5424
subst 5390 5415 5412 5423 5425
refl 5387
law 5427
subst 5413 5387 5412 5426 5428
= 5384 147
spec 5399 0 5400
refl 5383
law 5432
subst 5430 28 45 5431 5433
subst 5386 5412 5387 5429 5434
subst 5386 5387 5382 5411 5435
subst 5385 5383 5382 5436 5433
+ 739 8
= 5438 0
+ 54 119
= 5440 209
refl 5312
law 5442
subst 5441 28 45 5431 5443
= 5088 5062
spec 5097 20 5098
spec 5445 0 5446
subst 5439 5312 5382 5444 5447
= 5374 16
= 0 241
= 5106 147
refl 5320
law 5452
subst 5451 1895 20 1897 5453
addS 20 1
law 5455
subst 1682 5320 130 5454 5456
refl 247
law 5458
subst 5450 247 130 5457 5459
subst 4042 247 2268 5401 5460
refl 131
law 5462
subst 5449 130 2268 5461 5463
subst 5381 5311 5382 5448 5464
subst 5381 5382 5383 5437 5465
subst 5375 28 8 5380 5466
mp 132 5373 5467
intro 5468
mp 5372 334 5469
intro 5470
gen 5471
mp 91 334 5472
intro 5473
dne 5474
intro 5475
gen 5476
gen 5477
mp 138 5368 5478
intro 5479
+ 220 96
+ 5481 0
= 5482 117
imp 5483 83
all 5484
imp 5485 83
+ 219 111
+ 5487 0
= 5488 5481
imp 5489 83
all 5490
imp 5491 83
+ 5481 11
= 5493 117
spec 5490 11 334
+ 5487 21
= 5496 4930
= 0 220
= 0 1347
refl 3808
law 5500
subst 5499 3808 111 334 5501
refl 111
law 5503
subst 5498 111 3808 5502 5504
= 5496 3807
= 0 3800
refl 97
law 5508
subst 5507 97 20 334 5509
subst 5041 20 97 5510 5047
= 5496 0
+ 8 337
+ 0 5513
+ 3808 97
+ 1347 3800
= 0 5516
= 5516 0
+ 8 220
+ 5519 4930
+ 20 219
+ 8 111
+ 5521 5522
= 5523 0
+ 0 337
+ 8 5525
spec 5345 0 5346
spec 35 337 5527
+ 220 4930
+ 8 5529
+ 219 5522
+ 20 5531
= 5532 28
= 5531 0
+ 0 5481
+ 8 5487
= 5536 11
+ 0 219
= 288 5538
spec 18 220 334
spec 5539 96 5540
refl 5535
law 5542
subst 5537 5481 337 5541 5543
+ 302 11
+ 8 303
= 5545 5546
all 5547
spec 37 220 334
spec 5548 0 5549
spec 4831 96 5550
subst 5534 5535 5525 5544 5551
refl 5530
law 5553
subst 5533 5529 5525 5552 5554
+ 5521 0
+ 20 288
= 5556 5557
+ 119 0
= 5559 5342
all 5560
spec 26 8 334
spec 5561 220 5562
spec 5558 4930 5563
subst 5524 5530 5526 5555 5564
subst 5524 5526 5514 5528 5565
+ 5519 97
+ 5521 3800
= 5568 5556
refl 5567
law 5570
subst 5569 97 4930 5067 5571
+ 0 3800
= 5516 5573
spec 5539 8 5540
refl 5515
law 5576
subst 5574 3808 5519 5575 5577
subst 5518 5567 5520 5572 5578
subst 5518 5520 5514 5566 5579
subst 5517 5515 5514 5580 5577
+ 337 16
+ 362 4924
= 5583 0
+ 0 5519
+ 96 5585
+ 8 5521
+ 111 5587
= 5588 0
+ 96 5519
+ 0 5590
+ 111 5521
+ 8 5592
= 5593 11
+ 111 28
+ 20 112
= 5595 5596
spec 5077 8 5078
spec 5597 220 5598
refl 5591
law 5600
subst 5594 5590 5513 5599 5601
+ 111 11
+ 8 112
= 5603 5604
spec 5077 0 5078
spec 5605 5519 5606
subst 5589 5591 5514 5602 5607
+ 220 16
+ 96 5609
+ 219 4924
+ 111 5611
= 5612 112
= 5611 0
+ 0 3808
+ 8 1347
= 5616 11
refl 5615
law 5618
subst 5617 3808 5519 5575 5619
spec 4831 8 5550
subst 5614 5615 5585 5620 5621
refl 5610
law 5623
subst 5613 5609 5585 5622 5624
+ 362 0
+ 111 288
= 5626 5627
+ 3808 0
= 5629 5074
all 5630
spec 26 96 334
spec 5631 220 5632
spec 5628 16 5633
subst 5584 5610 5586 5625 5634
subst 5584 5586 5514 5608 5635
+ 337 11
+ 362 21
= 5638 5626
refl 5637
law 5640
subst 5639 11 16 5307 5641
+ 0 21
= 5496 5643
refl 5493
law 5645
subst 5644 5481 337 5541 5646
subst 5512 5637 5582 5642 5647
subst 5512 5582 5514 5636 5648
subst 5512 5514 5515 5581 5649
subst 5506 97 20 5511 5650
subst 5497 3808 111 5505 5651
mp 5494 5495 5652
intro 5653
mp 5492 334 5654
intro 5655
gen 5656
mp 100 334 5657
intro 5658
dne 5659
mp 5486 334 5660
intro 5661
gen 5662
mp 115 334 5663
intro 5664
dne 5665
intro 5666
intro 5667
gen 5668
gen 5669
gen 5670
gen 5671
mp 129 5480 5672
intro 5673
= 112 20
imp 5675 83
all 5676
imp 5677 83
= 251 96
imp 5679 83
all 5680
imp 5681 83
= 5603 20
spec 5680 11 334
+ 220 21
= 5685 0
= 5685 16
= 0 111
= 0 1873
refl 3800
law 5690
subst 5689 3800 96 334 5691
refl 96
law 5693
subst 5688 96 3800 5692 5694
+ 0 5522
+ 3800 0
+ 1873 8
= 0 5698
= 5698 0
+ 5522 0
+ 20 220
+ 5702 8
= 5703 0
+ 8 4855
spec 35 111 5527
+ 20 3808
= 5707 28
spec 4731 0 4732
refl 5604
law 5710
subst 5708 112 4855 5709 5711
+ 5702 0
+ 20 251
= 5713 5714
spec 5561 111 5562
spec 5715 0 5716
subst 5704 5604 5705 5712 5717
subst 5704 5705 5696 5706 5718
= 5698 16
spec 4731 8 4732
refl 5697
law 5722
subst 5720 3800 5522 5721 5723
subst 5700 5701 5696 5719 5724
subst 5699 5697 5696 5725 5723
+ 111 16
+ 220 4924
= 5728 0
+ 8 1873
= 5730 11
refl 5573
law 5732
subst 5731 3800 5522 5721 5733
spec 4832 0 4833
spec 5076 8 5735
subst 5729 5573 5696 5734 5736
= 5685 251
refl 5603
law 5739
subst 5738 11 16 5307 5740
subst 5686 5727 5696 5737 5741
subst 5686 5696 5697 5726 5742
subst 5687 3800 96 5695 5743
subst 5686 97 20 5511 5744
mp 5683 5684 5745
intro 5746
mp 5682 334 5747
intro 5748
gen 5749
mp 100 334 5750
intro 5751
dne 5752
mp 5678 334 5753
intro 5754
gen 5755
mp 100 334 5756
intro 5757
dne 5758
intro 5759
intro 5760
gen 5761
gen 5762
gen 5763
mp 110 5674 5764
intro 5765
= 2014 0
spec 90 1 334
= 1895 0
subst 5769 8 0 334 2016
mp 5767 5768 5770
intro 5771
intro 5772
gen 5773
gen 5774
mp 95 5766 5775
intro 5776
spec 84 0 334
mp 6 5778 4890
intro 5779
gen 5780
mp 87 5777 5781
intro 5782
* 201 8
= 5784 0
* 0 21
* 8 201
= 5787 0
* 0 20
+ 5789 64
* 8 96
* 8 20
+ 5791 5792
= 5793 0
+ 70 64
+ 4690 5792
= 5796 4692
spec 66 0 334
spec 65 8 5798
refl 5795
law 5800
subst 5797 64 59 5799 5801
+ 0 5792
= 5793 5803
spec 65 20 5798
refl 5790
law 5806
subst 5804 5789 70 5805 5807
subst 5794 5795 77 5802 5808
* 8 97
+ 5791 59
= 5810 5811
spec 74 0 334
spec 73 20 5813
spec 5812 8 5814
subst 5788 5790 77 5809 5815
* 201 0
* 0 201
= 5817 5818
spec 66 21 334
spec 5819 0 5820
subst 5785 5786 77 5816 5821
gen 5822
gen 5823
gen 5824
mp 81 5783 5825
intro 5826
* 20 5277
* 20 147
+ 69 5829
= 5828 5830
imp 72 5831
all 5832
* 8 2
* 8 1
+ 59 5835
= 5834 5836
ind 72
* 20 2014
= 5839 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5843 5844
* 20 1
= 0 5846
mul0 8
law 5848
refl 5835
law 5850
subst 5847 5835 1 5849 5851
refl 5842
law 5853
subst 5845 1 5835 5852 5854
= 0 5843
add0 59
law 5857
subst 5856 5842 59 5858 5854
subst 5841 5842 5836 5855 5859
= 5839 70
refl 5834
law 5862
subst 5861 2 0 2283 5863
subst 5840 59 5836 5860 5864
mp 5837 5838 5865
* 96 5290
= 5867 0
* 20 12
s 21
* 96 5870
= 5871 0
+ 68 20
* 96 21
+ 5874 96
= 5875 0
+ 71 20
* 96 20
+ 5878 4690
+ 5879 96
= 5880 0
+ 70 20
+ 69 5882
+ 4690 96
+ 5878 5884
+ 5878 0
= 5885 5886
* 96 9
= 0 5888
mulS 20 0
law 5890
refl 5829
law 5892
subst 5889 5829 5882 5891 5893
refl 5883
law 5895
subst 5887 5882 5829 5894 5896
+ 5879 0
+ 5878 4692
= 5898 5899
* 111 96
+ 5901 8
+ 5902 0
+ 5901 11
= 5903 5904
all 5905
spec 26 69 334
spec 5906 70 5907
spec 5900 20 5908
subst 5881 5883 5830 5897 5909
= 5875 4930
refl 5873
law 5912
subst 5911 68 71 334 5913
subst 5876 5877 5830 5910 5914
mulS 20 11
law 5916
subst 5872 5873 5830 5915 5917
* 96 0
= 5867 5919
addS 8 0
law 5921
refl 5828
law 5923
subst 5920 5277 12 5922 5924
subst 5868 5869 5830 5918 5925
intro 5926
gen 5927
mp 5833 5866 5928
gen 5929
gen 5930
mp 75 5827 5931
intro 5932
* 8 147
* 147 8
= 5934 5935
imp 65 5936
all 5937
* 0 1
= 5939 51
ind 65
= 5835 0
= 0 433
refl 51
law 5944
subst 5943 51 1 1425 5945
mul0 0
law 5947
subst 5942 1 51 5946 5948
mp 5940 5941 5949
* 20 9
= 5951 0
+ 59 8
+ 69 20
= 5954 0
+ 64 8
* 9 20
= 0 5957
spec 62 0 334
spec 61 8 5959
refl 5935
law 5961
subst 5958 5935 5956 5960 5962
= 5954 45
refl 5953
law 5965
subst 5964 59 64 334 5966
subst 5955 5956 5935 5963 5967
mulS 8 0
law 5969
subst 5952 5953 5935 5968 5970
intro 5971
gen 5972
mp 5938 5950 5973
gen 5974
mp 67 5933 5975
intro 5976
* 9 147
+ 5934 147
= 5978 5979
imp 61 5980
all 5981
* 147 1
+ 5939 1
= 5983 5984
ind 61
* 9 1
= 5987 0
+ 5835 1
= 0 5989
add0 5939
law 5991
refl 5984
law 5993
subst 5990 5984 5939 5992 5994
= 0 5835
refl 5939
law 5997
subst 5996 5939 1 5948 5998
subst 2543 5939 5984 5995 5999
mul0 147
law 6001
subst 5988 1 5984 6000 6002
mp 5985 5986 6003
* 130 9
= 6005 0
+ 58 9
* 130 8
+ 6008 130
= 6009 0
+ 60 9
+ 69 8
+ 6012 130
= 6013 0
+ 60 8
s 6015
+ 6012 20
s 6017
= 6018 0
+ 5953 0
s 6020
+ 5954 8
s 6022
= 6023 0
+ 5953 147
+ 5954 9
= 6026 5279
= 0 5951
refl 5934
law 6029
subst 6028 5934 5953 5970 6030
refl 6025
law 6032
subst 6027 5953 5934 6031 6033
= 0 6026
addS 5953 0
law 6036
subst 6035 6025 6021 6037 6033
subst 6024 6025 5979 6034 6038
= 6018 147
+ 6012 0
+ 5844 8
= 6041 6042
+ 5878 8
+ 6044 0
+ 5886 8
= 6045 6046
all 6047
spec 32 59 334
spec 6048 0 6049
spec 6043 8 6050
refl 6016
law 6052
subst 6040 6015 6020 6051 6053
subst 6019 6021 5979 6039 6054
addS 60 8
law 6056
subst 6014 6016 5979 6055 6057
= 6009 5283
refl 6007
law 6060
subst 6059 58 60 334 6061
subst 6010 6011 5979 6058 6062
mulS 9 0
law 6064
subst 6006 6007 5979 6063 6065
intro 6066
gen 6067
mp 5982 6004 6068
gen 6069
mp 63 5977 6070
intro 6071
* 54 147
= 6073 147
imp 56 6074
all 6075
* 54 1
= 6077 1
ind 56
mul0 54
law 6080
mp 6078 6079 6081
* 54 9
= 6083 0
= 3977 0
s 1028
s 4153
= 6087 0
s 55
s 416
= 6090 147
refl 6089
law 6092
subst 6091 55 0 334 6093
= 6087 147
add0 55
law 6096
refl 6086
law 6098
subst 6095 1028 55 6097 6099
subst 6088 6089 147 6094 6100
addS 55 1
law 6102
subst 6085 6086 147 6101 6103
mulS 54 0
law 6105
subst 6084 722 147 6104 6106
intro 6107
gen 6108
mp 6076 6082 6109
mp 57 6072 6110
intro 6111
* 1 147
= 6113 1
imp 52 6114
all 6115
* 1 1
= 6117 1
ind 52
mul0 1
law 6120
mp 6118 6119 6121
* 1 9
= 6123 0
= 4059 0
add0 51
law 6126
subst 6125 51 1 334 6127
mulS 1 0
law 6129
subst 6124 1296 1 6128 6130
intro 6131
gen 6132
mp 6116 6122 6133
mp 53 6112 6134
intro 6135
= 97 28
= 96 20
imp 6137 6138
= 112 11
imp 6140 1868
all 6141
spec 43 20 334
spec 6142 8 6143
spec 6139 0 6144
= 119 0
= 5388 0
subst 6147 16 11 5005 334
subst 6146 45 11 6148 5431
mp 39 6145 6149
intro 6150
gen 6151
gen 6152
gen 6153
mp 50 6136 6154
intro 6155
+ 20 147
= 6157 5277
imp 6158 40
imp 41 6159
all 6160
= 2014 2
imp 6162 88
ind 41
subst 5769 2 0 2283 334
subst 200 2014 0 6165 5297
intro 6166
mp 6163 6164 6167
= 5383 12
inj 28 11
law 6170
+ 96 9
= 6172 0
subst 6173 5277 12 5922 334
= 0 6172
addS 20 0
law 6176
refl 6157
law 6178
subst 6175 6157 5383 6177 6179
subst 5386 6157 12 6174 6180
mp 6169 6171 6181
mp 39 334 6182
intro 6183
intro 6184
gen 6185
mp 6161 6168 6186
gen 6187
gen 6188
mp 44 6156 6189
intro 6190
+ 96 21
= 6192 0
+ 201 8
= 6194 0
+ 4924 0
+ 4925 0
+ 20 97
= 6197 6198
spec 5561 20 5562
spec 6199 0 6200
= 6194 16
spec 5399 8 5400
refl 22
law 6204
subst 6202 21 4924 6203 6205
subst 6195 6196 34 6201 6206
= 0 6194
+ 201 0
+ 96 28
= 6209 6210
= 5697 5603
all 6212
spec 26 20 334
spec 6213 8 6214
spec 6211 0 6215
subst 6208 22 23 6216 6205
subst 6193 22 34 6207 6217
gen 6218
gen 6219
gen 6220
mp 38 6191 6221
intro 6222
+ 20 16
+ 119 20
= 0 6225
spec 6213 0 6214
spec 5560 8 6227
refl 29
law 6229
subst 6226 29 6224 6228 6230
= 6192 97
refl 23
law 6233
subst 6232 11 16 5307 6234
subst 6193 6224 29 6231 6235
subst 6195 23 29 6236 6216
gen 6237
gen 6238
gen 6239
mp 33 6223 6240
intro 6241
+ 21 147
+ 20 5277
= 6243 6244
imp 24 6245
all 6246
+ 11 1
+ 8 2
= 6248 6249
ind 24
+ 21 1
= 6252 0
= 21 28
= 0 2014
refl 2
law 6256
subst 6255 2 0 2283 6257
refl 11
law 6259
subst 6254 0 2 6258 6260
add0 11
law 6262
subst 6253 11 6249 6261 6263
mp 6250 6251 6264
+ 201 9
= 6266 0
s 22
s 6194
= 6269 0
s 23
s 6192
= 6272 0
+ 20 12
+ 96 5870
= 6275 97
= 0 5290
subst 6277 5277 12 5922 5352
refl 6274
law 6279
subst 6276 12 5277 6278 6280
= 0 6275
addS 20 11
law 6283
subst 6282 6274 6271 6284 6280
subst 6273 6274 6244 6281 6285
= 6269 147
refl 6268
law 6288
subst 6287 22 23 334 6289
subst 6270 6271 6244 6286 6290
addS 21 0
law 6292
subst 6267 6268 6244 6291 6293
intro 6294
gen 6295
mp 6247 6265 6296
gen 6297
gen 6298
mp 27 6242 6299
intro 6300
+ 147 8
= 5277 6302
imp 17 6303
all 6304
= 2 5
ind 17
= 0 2008
refl 5
law 6309
subst 6308 5 0 4890 6310
subst 5767 0 5 6311 2283
mp 6306 6307 6312
= 5870 0
s 16
+ 9 20
= 0 6316
spec 14 0 334
spec 13 8 6318
refl 6302
law 6320
subst 6317 6302 6315 6319 6321
= 5870 147
refl 12
law 6324
subst 6323 11 16 334 6325
subst 6314 6315 6302 6322 6326
subst 5291 12 6302 6327 5922
intro 6328
gen 6329
mp 6305 6313 6330
gen 6331
mp 19 6301 6332
intro 6333
+ 9 147
s 5277
= 6335 6336
imp 13 6337
all 6338
+ 147 1
= 6340 4907
ind 13
+ 9 1
= 6343 0
subst 5244 0 2 6258 5266
add0 147
law 6346
subst 6344 147 4907 6345 6347
mp 6341 6342 6348
+ 130 9
= 6350 0
s 10
s 5292
= 6353 0
s 12
s 5870
= 6356 147
refl 6355
law 6358
subst 6357 12 5277 6278 6359
= 6353 147
refl 6352
law 6362
subst 6361 10 12 334 6363
subst 6354 6355 6336 6360 6364
addS 9 0
law 6366
subst 6351 6352 6336 6365 6367
intro 6368
gen 6369
mp 6339 6349 6370
gen 6371
mp 15 6334 6372
intro 6373
+ 1 147
= 6375 147
imp 6 6376
all 6377
ind 6
mp 811 6379 1380
+ 1 9
= 6381 0
s 5
s 2008
= 6384 147
refl 6383
law 6386
subst 6385 5 0 334 6387
addS 1 0
law 6389
subst 6382 6383 147 6388 6390
intro 6391
gen 6392
mp 6378 6380 6393
mp 7 6374 6394
intro 6395
gen 2283
mp 4 6396 6397"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((∃ n5 : Nat, ((n1 + n5) = n2)) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))))) :=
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
