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
= 75 10
imp 76 13
all 77
imp 78 13
s 37
+ 80 8
= 81 11
imp 82 13
all 83
imp 84 13
= 17 5
imp 86 13
+ 0 8
= 88 5
imp 89 13
all 90
imp 91 13
= 61 37
imp 93 13
all 94
imp 95 13
imp 92 96
imp 96 92
imp 98 13
imp 97 99
imp 100 13
imp 87 101
imp 85 102
imp 79 103
imp 73 104
imp 55 105
imp 36 106
all 107
all 108
all 109
all 110
all 111
all 112"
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
= 526 116
imp 554 83
all 555
imp 556 83
+ 225 0
= 558 20
imp 559 83
all 560
imp 561 83
imp 557 562
imp 562 557
hyp
imp 511 83
= 224 54
imp 567 83
all 568
imp 569 83
= 101 20
+ 226 0
= 572 54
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
spec 194 8 565
spec 588 0 589
imp 219 83
spec 331 0 565
spec 330 8 592
+ 54 20
s 594
+ 595 0
= 596 594
imp 597 83
all 598
imp 599 83
spec 161 512 565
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
spec 114 646 565
spec 644 645 647
spec 630 512 648
+ 646 0
= 650 645
spec 609 0 565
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
spec 369 1 565
spec 745 54 746
spec 734 661 747
spec 725 664 748
spec 712 54 749
spec 697 657 750
spec 683 0 751
spec 6 54 565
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
spec 369 54 565
spec 805 1 806
spec 794 54 807
spec 785 54 808
spec 776 54 809
spec 770 656 810
spec 765 8 811
spec 3 54 565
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
spec 339 9 565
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
spec 3 1 565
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
spec 339 54 565
spec 969 8 970
spec 964 853 971
spec 958 855 972
= 54 664
= 54 0
+ 663 0
= 54 976
imp 975 977
spec 348 0 565
spec 347 54 979
spec 978 664 980
= 54 54
= 54 344
imp 975 983
+ 686 0
= 8 985
imp 93 986
all 987
spec 348 8 565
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
spec 6 8 565
+ 1 854
+ 1 861
= 1003 5
= 861 0
+ 8 1
add0 8
law 1007
= 861 2
spec 56 8 565
refl 854
law 1011
subst 1009 655 8 1010 1012
subst 1005 1006 8 1008 1013
refl 1002
law 1015
subst 1004 854 8 1014 1016
+ 0 861
= 997 1018
spec 52 0 565
refl 855
law 1021
subst 1019 51 1 1020 1022
subst 999 1002 1000 1017 1023
subst 999 1000 8 1001 1024
subst 998 855 8 1025 1022
mp 951 996 1026
subst 852 856 662 950 1027
spec 341 8 565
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
spec 52 8 565
refl 1033
law 1128
subst 1126 663 1 1127 1129
subst 1123 859 1 1125 1130
refl 1120
law 1132
subst 1122 1033 1 1131 1133
+ 0 1038
= 1115 1135
spec 56 0 565
refl 1034
law 1138
subst 1136 55 0 1137 1139
subst 1117 1120 2 1134 1140
subst 1117 2 0 1119 1141
subst 1116 1034 0 1142 1139
mp 1107 1114 1143
subst 1032 1035 665 1106 1144
spec 341 0 565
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
spec 3 656 565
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
spec 339 646 565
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
spec 341 512 565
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
imp 570 1351
all 1352
= 572 101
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
spec 133 9 565
spec 1367 54 1368
spec 1353 173 1369
spec 1345 8 1370
mp 583 1371 565
mp 219 1372 565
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
spec 331 8 565
spec 1384 0 1385
s 1000
+ 1387 0
= 1388 1000
imp 1389 83
all 1390
imp 1391 83
spec 161 5 565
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
spec 114 1438 565
spec 1436 1437 1439
spec 1422 5 1440
+ 1438 8
= 1442 1437
spec 1401 8 565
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
spec 339 0 565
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
spec 339 1438 565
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
spec 339 1 565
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
spec 341 5 565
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
spec 133 0 565
spec 132 1 1751
spec 1750 9 1752
spec 1742 0 1753
mp 552 1754 565
mp 166 1755 565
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
mp 544 1767 565
mp 570 1768 565
mp 571 565 1769
intro 1770
dne 1771
intro 1772
imp 213 83
= 10 54
imp 1775 83
all 1776
imp 1777 83
imp 1774 1778
spec 221 54 565
spec 1779 101 1780
mp 566 1781 565
mp 570 1773 1782
mp 557 565 1783
intro 1784
+ 350 0
= 1786 8
imp 1787 83
all 1788
imp 1789 83
= 520 225
imp 1791 83
all 1792
imp 1793 83
imp 508 1794
imp 1790 1795
v n7
+ 1797 0
= 1798 8
imp 1799 83
all 1800
imp 1801 83
+ 1797 54
+ 1803 0
= 1804 20
imp 1805 83
all 1806
imp 1807 83
imp 210 1808
imp 1802 1809
all 1810
+ 101 54
+ 1812 0
= 1813 20
imp 1814 83
all 1815
imp 1816 83
imp 210 1817
imp 110 1818
all 1819
all 1820
= 149 1812
imp 1822 83
all 1823
imp 1824 83
imp 1825 83
+ 20 54
spec 1384 1827 1385
+ 8 20
+ 1829 1812
s 1830
+ 1831 0
= 1832 1830
imp 1833 83
all 1834
imp 1835 83
+ 16 1827
spec 161 1837 565
+ 101 512
+ 1839 148
+ 1840 0
= 1841 1830
imp 1842 83
all 1843
imp 1844 83
= 1832 1840
imp 1846 83
all 1847
imp 1848 83
+ 20 101
+ 116 54
+ 1850 1851
s 1852
+ 1853 0
+ 116 594
+ 1855 246
= 1854 1856
imp 1857 83
all 1858
imp 1859 83
+ 1856 0
= 1861 8
imp 1862 83
all 1863
imp 1864 83
= 1854 8
imp 1866 83
all 1867
imp 1868 83
imp 1865 1869
imp 1860 1870
+ 101 116
+ 1872 525
s 1873
+ 1874 0
= 1875 20
imp 1876 83
all 1877
imp 1878 83
= 1875 8
imp 1880 83
all 1881
imp 1882 83
imp 97 1883
imp 1879 1884
all 1885
+ 20 209
+ 1887 9
s 1837
spec 114 1889 565
spec 1886 1888 1890
spec 1871 1837 1891
+ 1889 1
= 1893 1888
spec 1847 1 565
+ 1831 1
= 1896 0
+ 655 675
+ 55 1898
= 0 1840
= 1840 0
+ 55 828
+ 51 1574
+ 1902 1903
+ 828 1574
= 1905 1898
+ 343 685
+ 671 687
+ 1907 1908
+ 671 1164
= 1909 1910
+ 55 1907
+ 51 1908
+ 1912 1913
+ 55 1910
= 1914 1915
imp 1911 1916
imp 758 1917
+ 686 700
+ 684 702
+ 1919 1920
= 1921 8
+ 55 1919
+ 51 1920
+ 1923 1924
= 1925 693
imp 1922 1926
imp 758 1927
all 1928
+ 701 714
+ 699 894
+ 1930 1931
= 1932 8
+ 55 1930
+ 51 1931
+ 1934 1935
= 1936 360
imp 1933 1937
imp 771 1938
all 1939
all 1940
* 54 350
+ 1942 54
+ 893 1943
+ 1944 101
= 1945 8
+ 55 1944
+ 1947 778
= 1948 360
imp 1946 1949
imp 771 1950
all 1951
all 1952
all 1953
spec 794 828 807
spec 1954 1574 1955
spec 1941 54 1956
spec 1929 1898 1957
spec 1918 0 1958
mp 758 1959 813
= 688 1164
+ 55 1164
= 692 1962
imp 1961 1963
imp 670 1964
= 707 693
imp 704 1966
imp 670 1967
all 1968
+ 714 894
= 1970 8
+ 717 1558
= 1972 360
imp 1971 1973
imp 698 1974
all 1975
all 1976
+ 1943 101
= 1978 8
+ 51 1943
+ 1980 718
= 1981 360
imp 1979 1982
imp 698 1983
all 1984
all 1985
all 1986
spec 734 672 747
spec 1987 673 1988
spec 1977 54 1989
spec 1969 675 1990
spec 1965 8 1991
mp 670 1992 753
spec 765 20 811
mp 758 1994 813
mp 756 1995 823
mp 676 1993 1996
mp 1906 1960 1997
= 9 1903
= 1887 1902
+ 655 1907
= 1839 2001
+ 2001 0
= 1840 2003
imp 836 2004
imp 2002 2005
= 1855 8
= 1856 11
imp 1527 2008
imp 2007 2009
all 2010
+ 225 612
= 2012 8
+ 2012 20
= 2014 11
imp 269 2015
imp 2013 2016
all 2017
all 2018
spec 339 1887 565
spec 2019 9 2020
spec 2011 1902 2021
spec 2006 1903 2022
= 1839 0
+ 51 997
+ 55 953
+ 2025 2026
+ 997 953
= 2028 828
+ 343 870
+ 343 687
+ 2030 2031
= 2032 1907
+ 51 2030
+ 55 2031
+ 2034 2035
= 2036 1912
imp 2033 2037
imp 670 2038
+ 686 882
+ 686 702
+ 2040 2041
= 2042 8
+ 51 2040
+ 55 2041
+ 2044 2045
= 2046 693
imp 2043 2047
imp 670 2048
all 2049
+ 713 1
+ 701 2051
+ 701 894
+ 2052 2053
= 2054 8
+ 51 2052
+ 55 2053
+ 2056 2057
= 2058 360
imp 2055 2059
imp 698 2060
all 2061
all 2062
+ 1942 1
+ 893 2064
+ 2065 101
= 2066 8
+ 51 2065
+ 2068 718
= 2069 360
imp 2067 2070
imp 698 2071
all 2072
all 2073
all 2074
spec 734 997 747
spec 2075 953 2076
spec 2063 54 2077
spec 2050 828 2078
spec 2039 0 2079
mp 670 2080 753
+ 861 673
= 2082 672
+ 870 687
= 2084 685
+ 874 873
= 2086 690
imp 2085 2087
imp 860 2088
+ 882 702
= 2090 8
+ 886 885
= 2092 876
imp 2091 2093
imp 860 2094
all 2095
+ 2051 894
= 2097 8
+ 51 2051
+ 2099 897
= 2100 360
imp 2098 2101
imp 881 2102
all 2103
all 2104
+ 2064 101
= 2106 8
+ 51 2064
+ 2108 778
= 2109 360
imp 2107 2110
imp 881 2111
all 2112
all 2113
all 2114
spec 912 861 913
spec 2115 673 2116
spec 2105 1 2117
spec 2096 672 2118
spec 2089 8 2119
mp 860 2120 919
+ 921 760
= 2122 759
imp 670 2123
imp 758 2124
= 2122 693
imp 1496 2126
imp 758 2127
all 2128
= 2122 360
imp 1496 2130
imp 771 2131
all 2132
all 2133
+ 921 778
= 2135 360
imp 1506 2136
imp 771 2137
all 2138
all 2139
all 2140
spec 794 1 807
spec 2141 54 2142
spec 2134 54 2143
spec 2129 54 2144
spec 2125 20 2145
mp 758 2146 813
mp 670 2147 753
mp 2083 2121 2148
mp 2029 2081 2149
= 209 2026
= 20 2025
+ 663 2030
= 101 2153
+ 2153 0
= 1839 2155
imp 1032 2156
imp 2154 2157
= 116 8
= 1855 11
imp 852 2160
imp 2159 2161
all 2162
= 225 8
+ 225 20
= 2165 11
imp 269 2166
imp 2164 2167
all 2168
all 2169
spec 339 20 565
spec 2170 209 2171
spec 2163 2025 2172
spec 2158 2026 2173
= 0 2153
= 2153 0
spec 6 20 565
+ 1 997
+ 1 2030
= 2179 5
= 2030 0
+ 1 870
= 2182 5
= 870 0
+ 20 1
add0 20
law 2186
= 870 2
spec 56 20 565
refl 861
law 2190
subst 2188 671 20 2189 2191
subst 2184 2185 20 2187 2192
refl 1003
law 2194
subst 2183 861 20 2193 2195
+ 0 870
= 2030 2197
refl 997
law 2199
subst 2198 663 1 1127 2200
subst 2181 1003 1404 2196 2201
subst 2181 1404 20 2177 2202
refl 2178
law 2204
subst 2180 997 20 2203 2205
+ 0 2030
= 2153 2207
refl 2025
law 2209
subst 2208 51 1 1020 2210
subst 2176 2178 1404 2206 2211
subst 2176 1404 20 2177 2212
subst 2175 2025 20 2213 2210
mp 2152 2174 2214
+ 51 953
+ 55 1688
+ 2216 2217
+ 953 1688
= 2219 953
+ 343 1046
+ 2031 2221
= 2222 2031
+ 51 2031
+ 55 2221
+ 2224 2225
= 2226 2035
imp 2223 2227
imp 670 2228
+ 686 1055
+ 2041 2230
= 2231 8
+ 51 2041
+ 55 2230
+ 2233 2234
= 2235 693
imp 2232 2236
imp 670 2237
all 2238
+ 701 1475
+ 2053 2240
= 2241 8
+ 51 2053
+ 55 2240
+ 2243 2244
= 2245 360
imp 2242 2246
imp 698 2247
all 2248
all 2249
* 1 350
+ 2251 54
+ 893 2252
+ 2253 101
= 2254 8
+ 51 2253
+ 2256 718
= 2257 360
imp 2255 2258
imp 698 2259
all 2260
all 2261
all 2262
spec 734 953 747
spec 2263 1688 2264
spec 2250 54 2265
spec 2239 953 2266
spec 2229 0 2267
mp 670 2268 753
= 1047 687
+ 873 1629
= 2271 873
imp 2270 2272
imp 860 2273
+ 885 1637
= 2275 876
imp 1057 2276
imp 860 2277
all 2278
+ 894 1475
= 2280 8
+ 897 1644
= 2282 360
imp 2281 2283
imp 881 2284
all 2285
all 2286
+ 2252 101
= 2288 8
+ 51 2252
+ 2290 778
= 2291 360
imp 2289 2292
imp 881 2293
all 2294
all 2295
all 2296
spec 912 673 913
spec 2297 1038 2298
spec 2287 1 2299
spec 2279 673 2300
spec 2274 8 2301
mp 860 2302 919
spec 1082 20 1102
mp 860 2304 919
mp 758 2305 813
mp 1040 2303 2306
mp 2220 2269 2307
= 0 2217
= 54 2216
+ 663 2031
= 54 2311
+ 2311 0
= 512 2313
imp 93 2314
imp 2312 2315
spec 968 2216 1111
spec 2316 2217 2317
spec 978 953 980
= 54 673
spec 984 673 990
= 54 985
imp 975 2322
+ 701 0
= 8 2324
imp 93 2325
all 2326
spec 348 20 565
spec 2327 54 2328
spec 2323 54 2329
mp 982 2330 993
mp 2320 2321 2331
mp 954 2319 2332
mp 2310 2318 2333
+ 655 2221
= 0 2335
= 2335 0
+ 0 1688
+ 8 2221
= 2339 11
= 2221 0
+ 1 1038
+ 1 1046
= 2343 5
= 1046 0
= 1046 2
spec 52 20 565
refl 1038
law 2348
subst 2346 343 1 2347 2349
subst 2345 859 1 1125 2350
refl 2342
law 2352
subst 2344 1038 1 2351 2353
+ 0 1046
= 2221 2355
refl 1688
law 2357
subst 2356 663 1 1127 2358
subst 2341 2342 859 2354 2359
subst 2341 859 1 1125 2360
refl 2338
law 2362
subst 2340 1688 1 2361 2363
+ 0 2221
= 2335 2365
refl 2217
law 2367
subst 2366 55 0 1137 2368
subst 2337 2338 2 2364 2369
subst 2337 2 0 1119 2370
subst 2336 2217 0 2371 2368
mp 2309 2334 2372
subst 1032 2218 2026 2308 2373
mp 2151 2215 2374
subst 2024 2027 1902 2150 2375
mp 2000 2023 2376
+ 51 1115
+ 2216 2378
+ 953 1115
= 2380 1574
+ 671 1046
+ 2031 2382
= 2383 1908
+ 51 2382
+ 2224 2385
= 2386 1913
imp 2384 2387
imp 860 2388
+ 684 1055
+ 2041 2390
= 2391 8
+ 51 2390
+ 2233 2393
= 2394 876
imp 2392 2395
imp 860 2396
all 2397
+ 699 1475
+ 2053 2399
= 2400 8
+ 51 2399
+ 2243 2402
= 2403 360
imp 2401 2404
imp 881 2405
all 2406
all 2407
+ 2256 778
= 2409 360
imp 2255 2410
imp 881 2411
all 2412
all 2413
all 2414
spec 912 953 913
spec 2415 1115 2416
spec 2408 1 2417
spec 2398 1574 2418
spec 2389 0 2419
mp 860 2420 919
= 1050 691
imp 2270 2422
imp 670 2423
= 1059 693
imp 1057 2425
imp 670 2426
all 2427
+ 897 1478
= 2429 360
imp 2281 2430
imp 698 2431
all 2432
all 2433
+ 2290 718
= 2435 360
imp 2289 2436
imp 698 2437
all 2438
all 2439
all 2440
spec 734 673 747
spec 2441 1038 2442
spec 2434 54 2443
spec 2428 673 2444
spec 2424 8 2445
mp 670 2446 753
mp 1040 2447 2306
mp 2381 2421 2448
= 8 2378
= 594 2313
imp 269 2451
imp 2312 2452
spec 964 2216 971
spec 2453 2378 2454
mp 2310 2455 2333
+ 663 2382
= 0 2457
= 2457 0
+ 1 1115
+ 1 2382
= 2461 5
= 2382 0
+ 20 1046
= 2464 28
refl 1121
law 2466
subst 2465 1038 1 2351 2467
= 2382 2355
refl 1115
law 2470
subst 2469 655 8 1010 2471
subst 2463 1121 1006 2468 2472
subst 2463 1006 8 1008 2473
refl 2460
law 2475
subst 2462 1115 8 2474 2476
+ 0 2382
= 2457 2478
refl 2378
law 2480
subst 2479 51 1 1020 2481
subst 2459 2460 1000 2477 2482
subst 2459 1000 8 1001 2483
subst 2458 2378 8 2484 2481
mp 2450 2456 2485
subst 852 2379 1903 2449 2486
subst 836 512 1903 2487 1029
mp 1999 2377 2488
subst 1901 1904 1899 1998 2489
refl 1888
law 2491
subst 1900 1888 1899 2490 2492
+ 51 1688
+ 1899 2494
+ 1898 1688
= 2496 1898
+ 1910 2221
= 2498 1910
+ 51 2221
+ 1915 2500
= 2501 1915
imp 2499 2502
imp 758 2503
+ 684 1173
+ 2505 2230
= 2506 8
+ 55 2505
+ 51 2230
+ 2508 2509
= 2510 693
imp 2507 2511
imp 758 2512
all 2513
+ 699 1183
+ 2515 2240
= 2516 8
+ 55 2515
+ 51 2240
+ 2518 2519
= 2520 360
imp 2517 2521
imp 771 2522
all 2523
all 2524
+ 1942 656
+ 713 2526
+ 2527 101
= 2528 8
+ 55 2527
+ 2530 778
= 2531 360
imp 2529 2532
imp 771 2533
all 2534
all 2535
all 2536
spec 794 1898 807
spec 2537 1688 2538
spec 2525 54 2539
spec 2514 1898 2540
spec 2504 0 2541
mp 758 2542 813
= 1165 1164
+ 1962 1629
= 2545 1962
imp 2544 2546
imp 758 2547
+ 55 1173
+ 2549 1637
= 2550 693
imp 1175 2551
imp 758 2552
all 2553
+ 1183 1475
= 2555 8
+ 55 1183
+ 2557 1644
= 2558 360
imp 2556 2559
imp 771 2560
all 2561
all 2562
+ 2526 101
= 2564 8
+ 55 2526
+ 2566 778
= 2567 360
imp 2565 2568
imp 771 2569
all 2570
all 2571
all 2572
spec 794 675 807
spec 2573 1038 2574
spec 2563 54 2575
spec 2554 675 2576
spec 2548 8 2577
mp 758 2578 813
spec 1205 20 1228
mp 758 2580 813
mp 1201 2581 1231
mp 1158 2579 2582
mp 2497 2543 2583
= 1 2494
= 1889 1899
+ 655 1910
= 1831 2587
+ 2587 0
= 1896 2589
imp 1705 2590
imp 2588 2591
= 1853 8
+ 1853 1
= 2594 11
imp 1705 2595
imp 2593 2596
all 2597
= 1874 8
+ 1874 20
= 2600 11
imp 269 2601
imp 2599 2602
all 2603
all 2604
spec 339 1889 565
spec 2605 1 2606
spec 2598 1899 2607
spec 2592 2494 2608
= 1831 0
+ 54 1837
+ 54 1830
= 2612 0
+ 655 672
+ 55 2614
+ 2216 2615
+ 953 2614
= 2617 1898
+ 671 685
+ 2031 2619
= 2620 1910
+ 55 2619
+ 2224 2622
= 2623 1915
imp 2621 2624
imp 670 2625
+ 684 700
+ 2041 2627
= 2628 8
+ 55 2627
+ 2233 2630
= 2631 693
imp 2629 2632
imp 670 2633
all 2634
+ 699 714
+ 2053 2636
= 2637 8
+ 55 2636
+ 2243 2639
= 2640 360
imp 2638 2641
imp 698 2642
all 2643
all 2644
spec 2263 2614 2264
spec 2645 54 2646
spec 2635 1898 2647
spec 2626 0 2648
mp 670 2649 753
= 1271 1164
+ 55 685
+ 873 2652
= 2653 1962
imp 2651 2654
imp 670 2655
+ 55 700
+ 885 2657
= 2658 693
imp 1279 2659
imp 670 2660
all 2661
+ 894 714
= 2663 8
+ 55 714
+ 897 2665
= 2666 360
imp 2664 2667
imp 698 2668
all 2669
all 2670
spec 2441 672 2442
spec 2671 54 2672
spec 2662 675 2673
spec 2656 8 2674
mp 670 2675 753
spec 1294 20 1306
mp 670 2677 753
mp 756 2678 823
mp 1266 2676 2679
mp 2618 2650 2680
= 1837 2615
= 1830 0
= 2612 2313
imp 2683 2684
imp 2312 2685
= 1852 0
+ 54 1852
= 2688 11
imp 2687 2689
imp 959 2690
all 2691
spec 969 1837 970
spec 2692 2216 2693
spec 2686 2615 2694
mp 2310 2695 2333
+ 55 1115
+ 51 828
+ 2697 2698
+ 1115 828
= 2700 2614
+ 2382 1907
= 2702 2619
+ 55 2382
+ 51 1907
+ 2704 2705
= 2706 2622
imp 2703 2707
imp 758 2708
+ 2390 1919
= 2710 8
+ 55 2390
+ 51 1919
+ 2712 2713
= 2714 693
imp 2711 2715
imp 758 2716
all 2717
+ 2399 1930
= 2719 8
+ 55 2399
+ 51 1930
+ 2721 2722
= 2723 360
imp 2720 2724
imp 771 2725
all 2726
all 2727
+ 2251 1
+ 713 2729
+ 2730 101
= 2731 8
+ 55 2730
+ 2733 778
= 2734 360
imp 2732 2735
imp 771 2736
all 2737
all 2738
all 2739
spec 794 1115 807
spec 2740 828 2741
spec 2728 54 2742
spec 2718 2614 2743
spec 2709 0 2744
mp 758 2745 813
= 1460 685
= 1462 2652
imp 2747 2748
imp 758 2749
= 1469 693
imp 1468 2751
imp 758 2752
all 2753
+ 1475 714
= 2755 8
+ 1478 717
= 2757 360
imp 2756 2758
imp 771 2759
all 2760
all 2761
+ 2729 101
= 2763 8
+ 55 2729
+ 2765 778
= 2766 360
imp 2764 2767
imp 771 2768
all 2769
all 2770
all 2771
spec 794 1038 807
spec 2772 672 2773
spec 2762 54 2774
spec 2754 672 2775
spec 2750 8 2776
mp 758 2777 813
spec 1495 20 1517
mp 670 2779 753
mp 670 2780 753
mp 1454 2778 2781
mp 2701 2746 2782
= 1827 2698
= 16 2697
+ 655 2382
= 1829 2786
= 1812 0
+ 2786 0
= 1830 2789
imp 2788 2790
imp 2787 2791
= 1850 8
= 1851 0
= 1852 11
imp 2794 2795
imp 2793 2796
all 2797
= 1872 8
+ 1872 20
= 2800 11
imp 269 2801
imp 2799 2802
all 2803
all 2804
spec 339 16 565
spec 2805 1827 2806
spec 2798 2697 2807
spec 2792 2698 2808
= 1829 0
+ 2217 2378
+ 1688 1115
= 2812 1115
+ 2221 2382
= 2814 2382
+ 2225 2385
= 2816 2704
imp 2815 2817
imp 758 2818
+ 2230 2390
= 2820 8
+ 2234 2393
= 2822 693
imp 2821 2823
imp 758 2824
all 2825
+ 2240 2399
= 2827 8
+ 2244 2402
= 2829 360
imp 2828 2830
imp 771 2831
all 2832
all 2833
+ 893 2729
+ 2835 101
= 2836 8
+ 55 2835
+ 2838 778
= 2839 360
imp 2837 2840
imp 771 2841
all 2842
all 2843
all 2844
spec 794 1688 807
spec 2845 1115 2846
spec 2834 54 2847
spec 2826 1115 2848
spec 2819 0 2849
mp 758 2850 813
= 1627 1046
= 1630 1049
imp 2852 2853
imp 670 2854
= 1638 693
imp 1636 2856
imp 670 2857
all 2858
+ 1475 1475
= 2860 8
+ 1644 1478
= 2862 360
imp 2861 2863
imp 698 2864
all 2865
all 2866
+ 51 2729
+ 2868 718
= 2869 360
imp 2764 2870
imp 698 2871
all 2872
all 2873
all 2874
spec 734 1038 747
spec 2875 1038 2876
spec 2867 54 2877
spec 2859 1038 2878
spec 2855 8 2879
mp 670 2880 753
spec 1661 20 1682
mp 860 2882 919
mp 860 2883 919
mp 1621 2881 2884
mp 2813 2851 2885
= 8 2335
+ 2335 0
= 1829 2888
imp 269 2889
imp 2887 2890
= 1850 11
imp 960 2892
imp 40 2893
all 2894
spec 338 8 1532
spec 2895 2217 2896
spec 2891 2378 2897
mp 2309 2898 2372
mp 2450 2899 2485
subst 2810 2811 2697 2886 2900
mp 2785 2809 2901
+ 2025 2216
+ 2034 2224
= 2904 2705
imp 2033 2905
imp 860 2906
+ 2044 2233
= 2908 876
imp 2043 2909
imp 860 2910
all 2911
+ 2056 2243
= 2913 360
imp 2055 2914
imp 881 2915
all 2916
all 2917
+ 2068 778
= 2919 360
imp 2067 2920
imp 881 2921
all 2922
all 2923
all 2924
spec 912 997 913
spec 2925 953 2926
spec 2918 1 2927
spec 2912 828 2928
spec 2907 0 2929
mp 860 2930 919
mp 2029 2931 2149
= 1812 2155
imp 975 2933
imp 2154 2934
= 1851 11
imp 975 2936
imp 2159 2937
all 2938
spec 2170 54 2171
spec 2939 2025 2940
spec 2935 2216 2941
mp 2152 2942 2214
mp 2310 2943 2333
subst 2788 2903 2698 2932 2944
mp 2784 2902 2945
subst 2683 2699 2615 2783 2946
mp 2682 2696 2947
subst 2613 2616 1899 2681 2948
spec 341 1837 565
subst 2610 2611 1899 2949 2950
mp 2586 2609 2951
spec 1707 1688 1708
= 1 1038
spec 1712 1038 1713
= 1 985
imp 1705 2956
spec 2327 1 2328
spec 2957 1 2958
mp 1710 2959 1716
mp 2954 2955 2960
mp 1689 2953 2961
mp 2585 2952 2962
subst 1897 2495 1899 2584 2963
subst 1897 1899 1888 2493 2964
mp 1894 1895 2965
intro 2966
mp 1849 1892 2967
+ 1839 0
= 2969 1829
imp 2970 83
all 2971
imp 2972 83
+ 1855 0
= 2974 1850
imp 2975 83
all 2976
imp 2977 83
+ 1850 8
= 1861 2979
imp 2980 83
all 2981
imp 2982 83
imp 1382 2983
imp 2978 2984
+ 2012 0
= 2986 1872
imp 2987 83
all 2988
imp 2989 83
+ 2014 0
+ 1872 8
= 2991 2992
imp 2993 83
all 2994
imp 2995 83
imp 97 2996
imp 2990 2997
all 2998
+ 350 631
+ 3000 0
= 3001 101
imp 3002 83
all 3003
imp 3004 83
+ 3000 20
+ 3006 0
= 3007 124
imp 3008 83
all 3009
imp 3010 83
imp 97 3011
imp 3005 3012
all 3013
all 3014
spec 133 1887 565
spec 3015 16 3016
spec 2999 9 3017
spec 2985 1827 3018
+ 512 0
= 3020 20
imp 3021 83
all 3022
imp 3023 83
= 117 20
imp 3025 83
all 3026
imp 3027 83
+ 594 0
= 3029 8
imp 3030 83
all 3031
imp 3032 83
= 2974 21
imp 3034 83
all 3035
imp 3036 83
imp 3033 3037
imp 3028 3038
= 558 101
imp 3040 83
all 3041
imp 3042 83
+ 2165 0
= 3044 124
imp 3045 83
all 3046
imp 3047 83
imp 97 3048
imp 3043 3049
all 3050
= 1786 101
imp 3052 83
all 3053
imp 3054 83
+ 350 20
+ 3056 0
= 3057 124
imp 3058 83
all 3059
imp 3060 83
imp 97 3061
imp 3055 3062
all 3063
all 3064
spec 133 20 565
spec 3065 0 3066
spec 3051 209 3067
spec 3039 8 3068
mp 110 3069 565
imp 1032 3033
spec 99 209 565
spec 3071 8 3072
mp 210 3073 565
mp 3024 3070 3074
mp 2973 3019 3075
mp 1825 3076 565
mp 1845 2968 3077
mp 1836 1838 3078
intro 3079
mp 1826 1828 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
spec 1821 116 3086
spec 1811 101 3087
spec 1796 8 3088
mp 562 3089 565
mp 513 3090 565
intro 3091
mp 511 565 565
mp 513 3092 3093
mp 557 565 3094
intro 3095
mp 566 1785 3096
intro 3097
dne 3098
intro 3099
= 572 350
imp 3101 83
all 3102
imp 3103 83
= 10 1797
imp 3105 83
all 3106
imp 3107 83
= 5 1803
imp 3109 83
all 3110
imp 3111 83
imp 3108 3112
= 5 1827
imp 3114 83
all 3115
imp 3116 83
imp 219 3117
all 3118
s 1827
+ 3120 0
= 3121 1
imp 3122 83
all 3123
imp 3124 83
imp 3125 83
s 1812
+ 3127 0
= 3128 8
imp 3129 83
all 3130
imp 3131 83
imp 3132 83
= 11 1812
imp 3134 83
all 3135
imp 3136 83
imp 3133 3137
+ 8 54
spec 331 3139 565
spec 3138 1 3140
= 209 1
imp 3142 83
all 3143
imp 3144 83
spec 161 1 565
= 209 3120
imp 3147 83
all 3148
imp 3149 83
= 209 3127
imp 3151 83
all 3152
imp 3153 83
imp 3132 213
imp 3154 3155
imp 97 213
imp 436 3157
all 3158
s 3139
spec 114 54 565
spec 3159 3160 3161
spec 3156 1 3162
= 1259 3160
spec 3148 512 565
= 0 3120
= 3120 0
+ 54 3139
+ 54 1827
= 3169 0
= 3139 662
= 1827 0
= 3169 955
imp 3172 3173
imp 954 3174
+ 54 1812
= 3176 11
imp 2788 3177
imp 959 3178
all 3179
spec 969 3139 970
spec 3180 853 3181
spec 3175 662 3182
mp 952 3183 995
+ 855 853
+ 854 664
= 3186 661
+ 865 864
= 3188 677
imp 2083 3189
imp 860 3190
= 2084 8
= 2086 876
imp 3192 3193
imp 860 3194
all 3195
= 2092 360
imp 2091 3197
imp 881 3198
all 3199
all 3200
+ 2051 101
= 3202 8
+ 2099 778
= 3204 360
imp 3203 3205
imp 881 3206
all 3207
all 3208
all 3209
spec 912 854 913
spec 3210 664 3211
spec 3201 1 3212
spec 3196 661 3213
spec 3191 0 3214
mp 860 3215 919
spec 2125 8 2145
mp 758 3217 813
mp 670 3218 753
mp 3187 3216 3219
= 20 997
+ 997 0
= 1827 3222
imp 975 3223
imp 3221 3224
= 1812 11
imp 975 3226
imp 268 3227
all 3228
= 122 11
imp 269 3230
imp 2159 3231
all 3232
all 3233
spec 339 8 565
spec 3234 54 3235
spec 3229 855 3236
spec 3225 853 3237
mp 951 3238 1026
mp 952 3239 995
subst 3172 3185 662 3220 3240
mp 3171 3184 3241
subst 3170 1262 1153 1310 3242
spec 341 3139 565
subst 3167 3168 1153 3243 3244
refl 3160
law 3246
subst 3166 3160 1153 3245 3247
= 757 0
+ 853 1616
+ 864 1622
= 3251 864
imp 1040 3252
imp 860 3253
= 2271 876
imp 1048 3255
imp 860 3256
all 3257
= 2275 360
imp 1057 3259
imp 881 3260
all 3261
all 3262
spec 904 1033 914
spec 3263 1 3264
spec 3258 664 3265
spec 3254 0 3266
mp 860 3267 919
mp 1037 3268 1105
= 757 955
imp 1705 3270
imp 954 3271
= 757 11
imp 1705 3273
imp 959 3274
all 3275
spec 969 1 970
spec 3276 853 3277
spec 3272 1616 3278
mp 952 3279 995
mp 1687 3280 1718
subst 3249 3250 853 3269 3281
spec 341 1 565
subst 975 757 853 3282 3283
mp 952 1323 3284
mp 1311 3285 1028
subst 1261 1262 1153 1310 3286
subst 1261 1153 3160 3248 3287
mp 3164 3165 3288
intro 3289
mp 3150 3163 3290
mp 3125 3291 565
mp 3145 3146 3292
intro 3293
mp 3126 3141 3294
intro 3295
gen 3296
gen 3297
spec 3119 225 3298
spec 3113 116 3299
mp 3104 3300 565
mp 532 565 3301
mp 171 3100 3302
intro 3303
= 209 1803
imp 3305 83
all 3306
imp 3307 83
imp 3108 3308
= 209 1827
imp 3310 83
all 3311
imp 3312 83
imp 219 3313
all 3314
+ 1827 0
= 3316 1
imp 3317 83
all 3318
imp 3319 83
imp 3320 83
= 1813 8
imp 3322 83
all 3323
imp 3324 83
imp 3325 83
= 10 1812
imp 3327 83
all 3328
imp 3329 83
imp 3326 3330
spec 221 3139 565
spec 3331 1 3332
= 209 1812
imp 3334 83
all 3335
imp 3336 83
imp 3325 213
imp 3337 3338
spec 3159 3139 3161
spec 3339 1 3340
= 512 3139
spec 3311 8 565
= 0 1827
refl 3139
law 3345
subst 3344 3139 662 3241 3346
mp 952 973 3284
mp 951 3348 1026
subst 852 856 662 950 3349
subst 852 662 3139 3347 3350
mp 3342 3343 3351
intro 3352
mp 3313 3341 3353
mp 3320 3354 565
mp 3145 3146 3355
intro 3356
mp 3321 3333 3357
intro 3358
gen 3359
gen 3360
spec 3315 225 3361
spec 3309 116 3362
mp 3104 3363 565
mp 502 565 3364
mp 506 3304 3365
intro 3366
mp 564 565 3367
imp 508 1790
imp 1794 3369
imp 210 1802
imp 1808 3371
all 3372
imp 210 110
imp 1817 3374
all 3375
all 3376
imp 310 83
spec 330 20 592
+ 20 512
+ 3380 101
s 3381
+ 3382 0
= 3383 3381
imp 3384 83
all 3385
imp 3386 83
+ 8 209
+ 3388 20
spec 161 3389 565
+ 1812 20
+ 3391 9
+ 3392 0
= 3393 3381
imp 3394 83
all 3395
imp 3396 83
= 3383 3392
imp 3398 83
all 3399
imp 3400 83
+ 101 594
+ 3402 116
s 3403
+ 3404 0
+ 1851 101
+ 3406 148
= 3405 3407
imp 3408 83
all 3409
imp 3410 83
+ 3407 0
= 3412 8
imp 3413 83
all 3414
imp 3415 83
= 3405 8
imp 3417 83
all 3418
imp 3419 83
imp 3416 3420
imp 3411 3421
+ 116 612
+ 3423 225
s 3424
+ 3425 0
= 3426 20
imp 3427 83
all 3428
imp 3429 83
= 3426 8
imp 3431 83
all 3432
imp 3433 83
imp 97 3434
imp 3430 3435
all 3436
+ 1827 8
+ 3438 173
s 3389
spec 114 3440 565
spec 3437 3439 3441
spec 3422 3389 3442
+ 3440 1
= 3444 3439
spec 3399 1 565
+ 3382 1
= 3447 0
= 0 3392
= 3392 0
+ 51 2614
+ 3451 2026
+ 2614 953
= 3453 1898
+ 2619 2031
= 3455 1910
+ 51 2619
+ 3457 2035
= 3458 1915
imp 3456 3459
imp 670 3460
+ 2627 2041
= 3462 8
+ 51 2627
+ 3464 2045
= 3465 693
imp 3463 3466
imp 670 3467
all 3468
+ 2636 2053
= 3470 8
+ 51 2636
+ 3472 2057
= 3473 360
imp 3471 3474
imp 698 3475
all 3476
all 3477
+ 713 1943
+ 3479 101
= 3480 8
+ 51 3479
+ 3482 718
= 3483 360
imp 3481 3484
imp 698 3485
all 3486
all 3487
all 3488
spec 734 2614 747
spec 3489 953 3490
spec 3478 54 3491
spec 3469 1898 3492
spec 3461 0 3493
mp 670 3494 753
+ 2652 873
= 3496 1962
imp 1961 3497
imp 758 3498
+ 2657 885
= 3500 693
imp 704 3501
imp 758 3502
all 3503
+ 2665 897
= 3505 360
imp 1971 3506
imp 771 3507
all 3508
all 3509
+ 55 1943
+ 3511 778
= 3512 360
imp 1979 3513
imp 771 3514
all 3515
all 3516
all 3517
spec 794 672 807
spec 3518 673 3519
spec 3510 54 3520
spec 3504 675 3521
spec 3499 8 3522
mp 758 3523 813
mp 676 3524 1996
mp 3454 3495 3525
= 173 2026
= 3438 3451
+ 663 2619
= 3391 3529
+ 3529 0
= 3392 3531
imp 830 3532
imp 3530 3533
= 3406 8
= 3407 11
imp 836 3536
imp 3535 3537
all 3538
+ 525 116
= 3540 8
+ 3540 20
= 3542 11
imp 269 3543
imp 3541 3544
all 3545
all 3546
spec 339 3438 565
spec 3547 173 3548
spec 3539 3451 3549
spec 3534 2026 3550
= 3391 0
+ 2698 2378
+ 828 1115
= 3554 2614
+ 1907 2382
= 3556 2619
+ 2705 2385
= 3558 3457
imp 3557 3559
imp 860 3560
+ 1919 2390
= 3562 8
+ 2713 2393
= 3564 876
imp 3563 3565
imp 860 3566
all 3567
+ 1930 2399
= 3569 8
+ 2722 2402
= 3571 360
imp 3570 3572
imp 881 3573
all 3574
all 3575
+ 51 1944
+ 3577 778
= 3578 360
imp 1946 3579
imp 881 3580
all 3581
all 3582
all 3583
spec 912 828 913
spec 3584 1115 3585
spec 3576 1 3586
spec 3568 2614 3587
spec 3561 0 3588
mp 860 3589 919
+ 672 1038
= 3591 672
+ 685 1046
= 3593 685
+ 690 1049
= 3595 2652
imp 3594 3596
imp 670 3597
+ 700 1055
= 3599 8
+ 705 1058
= 3601 693
imp 3600 3602
imp 670 3603
all 3604
+ 714 1475
= 3606 8
+ 717 1478
= 3608 360
imp 3607 3609
imp 698 3610
all 3611
all 3612
spec 1987 1038 1988
spec 3613 54 3614
spec 3605 672 3615
spec 3598 8 3616
mp 670 3617 753
+ 759 1078
= 3619 759
imp 758 3620
imp 758 3621
= 3619 693
imp 926 3623
imp 758 3624
all 3625
= 3619 360
imp 926 3627
imp 771 3628
all 3629
all 3630
spec 785 1 808
spec 3631 54 3632
spec 3626 54 3633
spec 3622 20 3634
mp 758 3635 813
mp 758 3636 813
mp 3592 3618 3637
mp 3555 3590 3638
+ 663 1907
= 1812 3640
+ 3640 0
= 3391 3642
imp 269 3643
imp 3641 3644
= 1851 8
= 3406 11
imp 960 3647
imp 3646 3648
all 3649
= 525 8
+ 525 20
= 3652 11
imp 269 3653
imp 3651 3654
all 3655
all 3656
spec 339 1827 565
spec 3657 8 3658
spec 3650 2698 3659
spec 3645 2378 3660
mp 2784 3661 2945
mp 2450 3662 2485
subst 3552 3553 3451 3639 3663
mp 3528 3551 3664
subst 830 209 2026 2374 1146
mp 3527 3665 3666
subst 3450 3452 1899 3526 3667
refl 3439
law 3669
subst 3449 3439 1899 3668 3670
= 3440 1899
= 3382 2587
= 3447 2589
imp 1705 3674
imp 3673 3675
= 3404 8
+ 3404 1
= 3678 11
imp 1705 3679
imp 3677 3680
all 3681
= 3425 8
+ 3425 20
= 3684 11
imp 269 3685
imp 3683 3686
all 3687
all 3688
spec 339 3440 565
spec 3689 1 3690
spec 3682 1899 3691
spec 3676 2494 3692
= 3382 0
+ 54 3389
+ 54 3381
= 3696 0
= 3389 2615
= 3381 0
= 3696 2313
imp 3699 3700
imp 2312 3701
= 3403 0
+ 54 3403
= 3704 11
imp 3703 3705
imp 959 3706
all 3707
spec 969 3389 970
spec 3708 2216 3709
spec 3702 2615 3710
mp 2310 3711 2333
+ 55 1574
+ 3713 2025
+ 1574 997
= 3715 2614
+ 1908 2030
= 3717 2619
+ 55 1908
+ 3719 2034
= 3720 2622
imp 3718 3721
imp 758 3722
+ 1920 2040
= 3724 8
+ 55 1920
+ 3726 2044
= 3727 693
imp 3725 3728
imp 758 3729
all 3730
+ 1931 2052
= 3732 8
+ 55 1931
+ 3734 2056
= 3735 360
imp 3733 3736
imp 771 3737
all 3738
all 3739
+ 713 2252
+ 3741 101
= 3742 8
+ 55 3741
+ 3744 778
= 3745 360
imp 3743 3746
imp 771 3747
all 3748
all 3749
all 3750
spec 794 1574 807
spec 3751 997 3752
spec 3740 54 3753
spec 3731 2614 3754
spec 3723 0 3755
mp 758 3756 813
= 871 685
= 1547 2652
imp 3758 3759
imp 758 3760
= 1552 693
imp 884 3762
imp 758 3763
all 3764
+ 894 2051
= 3766 8
+ 1558 2099
= 3768 360
imp 3767 3769
imp 771 3770
all 3771
all 3772
+ 55 2252
+ 3774 778
= 3775 360
imp 2289 3776
imp 771 3777
all 3778
all 3779
all 3780
spec 794 673 807
spec 3781 861 3782
spec 3773 54 3783
spec 3765 672 3784
spec 3761 8 3785
mp 758 3786 813
spec 925 20 946
mp 670 3788 753
mp 758 3789 813
mp 863 3787 3790
mp 3716 3757 3791
= 3388 3713
+ 655 1908
= 3380 3794
+ 3794 0
= 3381 3796
imp 960 3797
imp 3795 3798
= 3402 8
= 3403 11
imp 577 3801
imp 3800 3802
all 3803
= 3423 8
+ 3423 20
= 3806 11
imp 269 3807
imp 3805 3808
all 3809
all 3810
spec 339 3388 565
spec 3811 20 3812
spec 3804 3713 3813
spec 3799 2025 3814
= 3380 0
+ 2378 2026
+ 1115 953
= 3818 1574
+ 2382 2031
= 3820 1908
+ 2385 2035
= 3822 3719
imp 3821 3823
imp 670 3824
+ 2390 2041
= 3826 8
+ 2393 2045
= 3828 693
imp 3827 3829
imp 670 3830
all 3831
+ 2399 2053
= 3833 8
+ 2402 2057
= 3835 360
imp 3834 3836
imp 698 3837
all 3838
all 3839
+ 51 2730
+ 3841 718
= 3842 360
imp 2732 3843
imp 698 3844
all 3845
all 3846
all 3847
spec 734 1115 747
spec 3848 953 3849
spec 3840 54 3850
spec 3832 1574 3851
spec 3825 0 3852
mp 670 3853 753
+ 1038 673
= 3855 673
+ 1046 687
= 3857 687
+ 1049 873
= 3859 691
imp 3858 3860
imp 758 3861
+ 1055 702
= 3863 8
+ 1058 885
= 3865 693
imp 3864 3866
imp 758 3867
all 3868
+ 1475 894
= 3870 8
+ 1478 897
= 3872 360
imp 3871 3873
imp 771 3874
all 3875
all 3876
spec 2772 673 2773
spec 3877 54 3878
spec 3869 673 3879
spec 3862 8 3880
mp 758 3881 813
+ 1078 760
= 3883 760
imp 670 3884
imp 860 3885
= 3883 876
imp 1496 3887
imp 860 3888
all 3889
= 3883 360
imp 1496 3891
imp 881 3892
all 3893
all 3894
spec 1678 54 1679
spec 3895 1 3896
spec 3890 54 3897
spec 3886 20 3898
mp 860 3899 919
mp 670 3900 753
mp 3856 3882 3901
mp 3819 3854 3902
= 20 2457
+ 2457 0
= 3380 3905
imp 1032 3906
imp 3904 3907
= 3402 11
imp 852 3909
imp 268 3910
all 3911
spec 3234 209 3235
spec 3912 2378 3913
spec 3908 2026 3914
mp 2450 3915 2485
mp 2151 3916 2374
subst 3816 3817 3713 3903 3917
mp 3793 3815 3918
mp 2152 3919 2214
subst 3699 3714 2615 3792 3920
mp 3698 3712 3921
subst 3697 2616 1899 2681 3922
spec 341 3389 565
subst 3694 3695 1899 3923 3924
mp 3672 3693 3925
mp 2585 3926 2962
subst 3448 2495 1899 2584 3927
subst 3448 1899 3439 3671 3928
mp 3445 3446 3929
intro 3930
mp 3401 3443 3931
+ 3391 0
= 3933 3380
imp 3934 83
all 3935
imp 3936 83
+ 3406 0
= 3938 3402
imp 3939 83
all 3940
imp 3941 83
+ 3402 8
= 3412 3943
imp 3944 83
all 3945
imp 3946 83
imp 166 3947
imp 3942 3948
+ 3540 0
= 3950 3423
imp 3951 83
all 3952
imp 3953 83
+ 3542 0
+ 3423 8
= 3955 3956
imp 3957 83
all 3958
imp 3959 83
imp 97 3960
imp 3954 3961
all 3962
+ 498 225
+ 3964 0
= 3965 101
imp 3966 83
all 3967
imp 3968 83
+ 3964 20
+ 3970 0
= 3971 124
imp 3972 83
all 3973
imp 3974 83
imp 97 3975
imp 3969 3976
all 3977
all 3978
spec 133 3438 565
spec 3979 3388 3980
spec 3963 173 3981
spec 3949 20 3982
= 28 512
imp 3984 83
all 3985
imp 3986 83
+ 1851 0
= 3988 101
imp 3989 83
all 3990
imp 3991 83
= 3938 124
imp 3993 83
all 3994
imp 3995 83
imp 110 3996
imp 3992 3997
+ 3652 0
+ 116 8
= 3999 4000
imp 4001 83
all 4002
imp 4003 83
imp 97 4004
imp 557 4005
all 4006
= 520 101
imp 4008 83
all 4009
imp 4010 83
+ 498 20
+ 4012 0
= 4013 124
imp 4014 83
all 4015
imp 4016 83
imp 97 4017
imp 4011 4018
all 4019
all 4020
spec 133 1827 565
spec 4021 8 4022
spec 4007 8 4023
spec 3998 209 4024
mp 1817 4025 565
= 8 209
imp 269 110
spec 99 8 565
spec 4028 209 4029
= 0 512
refl 209
law 4032
subst 4031 209 8 565 4033
mp 4027 4030 4034
mp 3987 4026 4035
mp 3937 3983 4036
mp 310 4037 565
mp 3397 3932 4038
mp 3387 3390 4039
intro 4040
mp 3378 3379 4041
intro 4042
intro 4043
gen 4044
gen 4045
gen 4046
spec 3377 116 4047
spec 3373 101 4048
spec 3370 8 4049
mp 557 4050 565
mp 513 4051 565
intro 4052
= 520 8
imp 4054 83
all 4055
imp 4056 83
imp 4057 213
= 3316 8
imp 4059 83
all 4060
imp 4061 83
imp 4062 213
all 4063
imp 1778 83
spec 330 54 592
+ 3160 0
= 4067 3139
imp 4068 83
all 4069
imp 4070 83
+ 0 54
spec 161 4072 565
+ 1827 9
+ 4074 0
= 4075 3139
imp 4076 83
all 4077
imp 4078 83
= 4067 4074
imp 4080 83
all 4081
imp 4082 83
+ 1812 148
= 3121 4084
imp 4085 83
all 4086
imp 4087 83
+ 4084 0
= 4089 8
imp 4090 83
all 4091
imp 4092 83
= 3121 8
imp 4094 83
all 4095
imp 4096 83
imp 4093 4097
imp 4088 4098
= 3128 20
imp 4100 83
all 4101
imp 4102 83
imp 97 3132
imp 4103 4104
all 4105
+ 3139 173
s 4072
spec 114 4108 565
spec 4106 4107 4109
spec 4099 4072 4110
+ 4108 8
= 4112 4107
spec 4081 8 565
+ 3160 20
= 4115 0
= 0 4074
= 4074 0
= 1827 828
= 4074 831
imp 830 4120
imp 4119 4121
= 1812 8
= 4084 11
imp 836 4124
imp 4123 4125
all 4126
+ 1851 20
= 4128 11
imp 269 4129
imp 3646 4130
all 4131
all 4132
spec 339 3139 565
spec 4133 173 4134
spec 4127 662 4135
spec 4122 665 4136
mp 3171 4137 3241
mp 826 4138 1147
subst 4118 666 658 825 4139
refl 4107
law 4141
subst 4117 4107 658 4140 4142
+ 663 656
+ 55 4144
+ 4145 855
+ 4144 854
= 4147 657
+ 343 656
+ 4149 861
= 4150 675
+ 55 4149
+ 4152 865
= 4153 680
imp 4151 4154
imp 758 4155
+ 686 656
+ 4157 870
= 4158 8
+ 55 4157
+ 4160 874
= 4161 693
imp 4159 4162
imp 758 4163
all 4164
+ 701 656
+ 4166 882
= 4167 8
+ 55 4166
+ 4169 886
= 4170 360
imp 4168 4171
imp 771 4172
all 4173
all 4174
+ 893 656
+ 4176 101
= 4177 8
+ 55 4176
+ 4179 778
= 4180 360
imp 4178 4181
imp 771 4182
all 4183
all 4184
all 4185
spec 794 4144 807
spec 4186 854 4187
spec 4175 54 4188
spec 4165 657 4189
spec 4156 0 4190
mp 758 4191 813
+ 51 656
+ 4193 921
= 4194 762
imp 1201 4195
imp 670 4196
= 4194 693
imp 1206 4198
imp 670 4199
all 4200
= 4194 360
imp 1206 4202
imp 698 4203
all 4204
all 4205
+ 4193 718
= 4207 360
imp 1217 4208
imp 698 4209
all 4210
all 4211
all 4212
spec 734 656 747
spec 4213 1 4214
spec 4206 54 4215
spec 4201 656 4216
spec 4197 8 4217
mp 670 4218 753
mp 1201 4219 1231
mp 4148 4192 4220
= 4108 4145
+ 655 4149
= 3160 4223
+ 4223 0
= 4115 4225
imp 269 4226
imp 4224 4227
= 3120 8
+ 3120 101
= 4230 11
imp 960 4231
imp 4229 4232
all 4233
= 3127 8
+ 3127 20
= 4236 11
imp 269 4237
imp 4235 4238
all 4239
all 4240
spec 339 4108 565
spec 4241 8 4242
spec 4234 4145 4243
spec 4228 855 4244
= 3160 0
+ 54 4072
= 3168 0
+ 853 665
+ 664 664
= 4250 4144
+ 673 673
= 4252 4149
+ 864 678
= 4254 4152
imp 4253 4255
imp 670 4256
+ 687 687
= 4258 8
+ 873 691
= 4260 693
imp 4259 4261
imp 670 4262
all 4263
+ 702 702
= 4265 8
+ 885 706
= 4267 360
imp 4266 4268
imp 698 4269
all 4270
all 4271
spec 1071 664 1072
spec 4272 54 4273
spec 4264 4144 4274
spec 4257 0 4275
mp 670 4276 753
+ 760 760
= 4278 4193
imp 756 4279
imp 860 4280
= 4278 876
imp 766 4282
imp 860 4283
all 4284
= 4278 360
imp 766 4286
imp 881 4287
all 4288
all 4289
spec 1098 54 1099
spec 4290 1 4291
spec 4285 656 4292
spec 4281 8 4293
mp 860 4294 919
mp 756 4295 823
mp 4251 4277 4296
= 4072 665
= 3139 0
= 3168 955
imp 4299 4300
imp 954 4301
= 3169 11
imp 3172 4303
imp 959 4304
all 4305
spec 969 4072 970
spec 4306 853 4307
spec 4302 665 4308
mp 952 4309 995
+ 1034 853
+ 1033 664
= 4312 664
+ 1041 864
= 4314 678
imp 3856 4315
imp 758 4316
= 3857 8
= 3859 693
imp 4318 4319
imp 758 4320
all 4321
= 3865 360
imp 3864 4323
imp 771 4324
all 4325
all 4326
spec 1485 664 1486
spec 4327 54 4328
spec 4322 664 4329
spec 4317 0 4330
mp 758 4331 813
spec 3886 8 3898
mp 860 4333 919
mp 670 4334 753
mp 4313 4332 4335
= 3139 1523
imp 975 4337
imp 1522 4338
= 1827 11
imp 975 4340
imp 40 4341
all 4342
spec 338 54 1532
spec 4343 1034 4344
spec 4339 853 4345
mp 1107 4346 1143
mp 952 4347 995
subst 4299 4311 665 4336 4348
mp 4298 4310 4349
subst 4248 4249 4145 4297 4350
spec 341 4072 565
subst 4246 4247 4145 4351 4352
mp 4222 4245 4353
mp 951 4354 1026
subst 4116 4146 658 4221 4355
subst 4116 658 4107 4143 4356
mp 4113 4114 4357
intro 4358
mp 4083 4111 4359
= 4089 21
imp 4361 83
all 4362
imp 4363 83
imp 166 4364
imp 1817 4365
+ 4128 0
= 4367 124
imp 4368 83
all 4369
imp 4370 83
imp 97 4371
imp 3992 4372
all 4373
= 526 101
imp 4375 83
all 4376
imp 4377 83
= 3999 124
imp 4379 83
all 4380
imp 4381 83
imp 97 4382
imp 4378 4383
all 4384
all 4385
spec 133 3139 565
spec 4386 0 4387
spec 4374 173 4388
spec 4366 54 4389
mp 4062 4390 565
mp 1778 4391 565
mp 4079 4360 4392
mp 4071 4073 4393
intro 4394
mp 4065 4066 4395
intro 4396
gen 4397
gen 4398
spec 4064 116 4399
spec 4058 101 4400
mp 557 4401 565
mp 511 565 4402
mp 513 4053 4403
intro 4404
mp 506 4405 3365
intro 4406
mp 563 3368 4407
intro 4408
intro 4409
= 525 1
imp 4411 1710
* 498 0
+ 4413 1
= 4414 1
imp 4415 83
all 4416
imp 4417 83
imp 4418 83
imp 502 4419
imp 4420 83
imp 502 4421
imp 4422 83
imp 4412 4423
imp 4424 83
imp 4411 281
+ 4413 101
= 4427 1
imp 4428 83
all 4429
imp 4430 83
imp 4431 83
imp 506 4432
imp 4433 83
imp 502 4434
imp 4435 83
imp 4426 4436
imp 4437 83
= 498 1
= 101 1
imp 4439 4440
= 224 1803
imp 4442 83
all 4443
imp 4444 83
* 1803 0
+ 4446 116
= 4447 1
imp 4448 83
all 4449
imp 4450 83
imp 4451 83
imp 4445 4452
imp 4453 83
imp 3308 4454
imp 4455 83
imp 4441 4456
imp 4457 83
imp 4439 171
= 10 1803
imp 4460 83
all 4461
imp 4462 83
+ 4446 8
= 4464 1
imp 4465 83
all 4466
imp 4467 83
imp 4468 83
imp 4463 4469
imp 4470 83
imp 3308 4471
imp 4472 83
imp 4459 4473
imp 4474 83
imp 4475 960
imp 4458 4476
= 1803 1
imp 4478 408
v n8
+ 4480 54
= 209 4481
imp 4482 83
all 4483
imp 4484 83
= 149 4481
imp 4486 83
all 4487
imp 4488 83
* 4481 0
+ 4490 20
= 4491 1
imp 4492 83
all 4493
imp 4494 83
imp 4495 83
imp 4489 4496
imp 4497 83
imp 4485 4498
imp 4499 83
imp 4479 4500
imp 4501 83
imp 4478 171
= 10 4481
imp 4504 83
all 4505
imp 4506 83
+ 4490 8
= 4508 1
imp 4509 83
all 4510
imp 4511 83
imp 4512 83
imp 4507 4513
imp 4514 83
imp 4485 4515
imp 4516 83
imp 4503 4517
imp 4518 83
imp 4519 93
imp 4502 4520
all 4521
= 293 1
imp 4523 83
all 4524
imp 4525 83
imp 4526 83
imp 291 4527
imp 4528 83
imp 287 4529
imp 4530 83
imp 409 4531
imp 4532 83
imp 281 171
= 311 1
imp 4535 83
all 4536
imp 4537 83
imp 4538 83
imp 310 4539
imp 4540 83
imp 287 4541
imp 4542 83
imp 4534 4543
imp 4544 83
imp 4545 93
imp 4533 4546
all 4547
all 4548
spec 327 1 565
spec 4549 525 4550
spec 4522 20 4551
spec 4477 1 4552
mp 4438 4553 565
intro 1716
mp 4412 565 4555
mp 502 565 565
* 525 1
+ 4558 1
= 4559 1
spec 4416 1 565
* 498 1
+ 4562 1
= 4563 0
= 4563 2
= 4562 0
* 795 1
mul0 795
law 4568
* 0 1
= 4562 4570
+ 0 350
= 1786 4572
spec 18 225 565
spec 4573 54 4574
refl 4558
law 4576
subst 4571 525 795 4575 4577
subst 4566 4567 1 4569 4578
refl 4559
law 4580
subst 4565 4558 1 4579 4581
subst 4564 859 1 1125 4582
mp 4560 4561 4583
intro 4584
mp 4418 4557 4585
intro 4586
intro 4587
mp 4422 4556 4588
intro 4589
mp 4425 4554 4590
intro 4591
mp 553 4410 4592
intro 4593
imp 4475 171
spec 496 525 565
spec 4595 20 4596
mp 4438 4597 565
mp 281 4594 4598
intro 4599
imp 533 83
imp 528 4601
imp 4602 83
= 1804 1
imp 4604 83
all 4605
imp 4606 83
imp 4607 521
imp 3112 171
imp 4609 83
imp 4608 4610
imp 4611 83
imp 4612 552
imp 1736 549
= 5 20
imp 4615 83
all 4616
imp 4617 83
imp 4618 171
imp 4619 83
imp 4614 4620
imp 4621 83
imp 4622 552
all 4623
spec 482 1 565
spec 4624 525 4625
spec 4613 0 4626
mp 4603 4627 565
mp 552 4600 4628
intro 4629
imp 519 83
imp 514 4631
imp 4632 83
= 209 225
imp 4634 83
all 4635
imp 4636 83
imp 4637 508
= 558 54
imp 4639 83
all 4640
imp 4641 83
imp 4642 171
imp 4643 83
imp 4638 4644
imp 4645 83
= 11 225
imp 4647 83
all 4648
imp 4649 83
imp 4646 4650
= 28 350
imp 4652 83
all 4653
imp 4654 83
imp 4655 4647
= 1786 20
imp 4657 83
all 4658
imp 4659 83
imp 4660 171
imp 4661 83
imp 4656 4662
imp 4663 83
= 11 350
imp 4665 83
all 4666
imp 4667 83
imp 4664 4668
all 4669
spec 482 101 565
spec 4670 54 4671
spec 4651 8 4672
mp 4633 4673 565
mp 548 4630 4674
intro 4675
imp 4475 552
imp 494 552
all 4678
spec 478 1 565
spec 4679 525 4680
spec 4677 20 4681
mp 4438 4682 565
mp 544 4676 4683
intro 4684
imp 4411 171
= 10 498
imp 4687 83
all 4688
imp 4689 83
+ 4413 8
= 4691 1
imp 4692 83
all 4693
imp 4694 83
imp 4695 83
imp 4690 4696
imp 4697 83
imp 502 4698
imp 4699 83
imp 4686 4700
imp 4701 83
spec 4477 0 4552
mp 4438 4703 565
imp 521 171
+ 3139 0
= 4706 1
imp 4707 171
all 4708
spec 194 0 565
spec 193 1 4710
imp 1774 552
spec 331 1 565
spec 4712 0 4713
+ 3438 0
= 4715 1
imp 4716 83
all 4717
imp 4718 83
= 209 3438
imp 4720 83
all 4721
imp 4722 83
= 209 3391
imp 4724 83
all 4725
imp 4726 83
= 3933 8
imp 4728 83
all 4729
imp 4730 83
imp 4731 213
imp 4727 4732
spec 3159 4706 3161
spec 4733 1 4734
+ 54 16
= 4736 4706
spec 4721 16 565
+ 54 1829
= 4739 0
= 0 3438
= 3438 0
+ 662 1034
+ 661 1033
= 4744 661
+ 677 1041
= 4746 1456
imp 3592 4747
imp 670 4748
= 3593 8
= 3595 693
imp 4750 4751
imp 670 4752
all 4753
= 3601 360
imp 3600 4755
imp 698 4756
all 4757
all 4758
spec 725 1033 748
spec 4759 54 4760
spec 4754 661 4761
spec 4749 0 4762
mp 670 4763 753
spec 3622 8 3634
mp 758 4765 813
mp 758 4766 813
mp 4745 4764 4767
= 3438 831
imp 93 4769
imp 4119 4770
= 3391 11
imp 269 4772
imp 4123 4773
all 4774
spec 4133 0 4134
spec 4775 662 4776
spec 4771 1034 4777
mp 3171 4778 3241
mp 1107 4779 1143
subst 4742 4743 1447 4768 4780
refl 4706
law 4782
subst 4741 4706 1447 4781 4783
+ 55 854
+ 853 4785
+ 55 861
+ 864 4787
= 4788 1456
imp 863 4789
imp 670 4790
+ 55 870
+ 873 4792
= 4793 693
imp 872 4794
imp 670 4795
all 4796
+ 55 882
+ 885 4798
= 4799 360
imp 884 4800
imp 698 4801
all 4802
all 4803
spec 1071 854 1072
spec 4804 54 4805
spec 4797 661 4806
spec 4791 0 4807
mp 670 4808 753
mp 858 4809 949
= 16 4785
= 4739 955
imp 2810 4812
imp 954 4813
= 1850 0
+ 54 1850
= 4816 11
imp 4815 4817
imp 959 4818
all 4819
spec 969 16 970
spec 4820 853 4821
spec 4814 4785 4822
mp 952 4823 3284
+ 1034 855
+ 1033 854
= 4826 854
+ 1038 861
= 4828 861
+ 1041 865
= 4830 4787
imp 4829 4831
imp 758 4832
+ 1046 870
= 4834 8
+ 1049 874
= 4836 693
imp 4835 4837
imp 758 4838
all 4839
+ 1055 882
= 4841 8
+ 1058 886
= 4843 360
imp 4842 4844
imp 771 4845
all 4846
all 4847
spec 1485 854 1486
spec 4848 54 4849
spec 4840 854 4850
spec 4833 0 4851
mp 758 4852 813
+ 1078 921
= 4854 921
imp 860 4855
imp 670 4856
= 4854 693
imp 1662 4858
imp 670 4859
all 4860
= 4854 360
imp 1662 4862
imp 698 4863
all 4864
all 4865
spec 1513 1 1514
spec 4866 54 4867
spec 4861 1 4868
spec 4857 8 4869
mp 670 4870 753
mp 860 4871 919
mp 4827 4853 4872
= 1829 1523
imp 269 4874
imp 1522 4875
spec 2895 1034 2896
spec 4876 855 4877
mp 1107 4878 1143
mp 951 4879 1026
subst 2810 4825 4785 4873 4880
mp 4811 4824 4881
subst 4740 4786 1447 4810 4882
subst 4740 1447 4706 4784 4883
mp 4737 4738 4884
intro 4885
mp 4723 4735 4886
imp 4742 4731
spec 99 4706 565
spec 4888 1 4889
mp 4707 4890 565
mp 4719 4887 4891
mp 3145 3146 4892
intro 4893
mp 1774 4714 4894
mp 552 4711 4895
= 10 1
imp 4897 83
all 4898
imp 4899 83
imp 4900 83
spec 330 1 592
mp 4901 4902 4894
mp 91 4896 4903
intro 4904
gen 4905
gen 4906
spec 4709 225 4907
spec 4705 0 4908
mp 527 4909 565
intro 4910
mp 4686 565 4911
imp 521 4463
= 10 1827
imp 4914 83
all 4915
imp 4916 83
imp 4707 4917
all 4918
imp 4062 83
spec 3331 0 3332
mp 4920 4921 4894
intro 4922
gen 4923
gen 4924
spec 4919 225 4925
spec 4913 0 4926
mp 527 4927 565
mp 4690 565 4928
* 525 54
+ 4930 0
= 4931 1
spec 4693 54 565
* 498 54
+ 4934 0
= 4935 1
imp 521 4936
* 3139 54
+ 4938 0
= 4939 1
imp 4707 4940
all 4941
* 1827 54
+ 4943 8
= 5 4944
imp 4945 83
all 4946
imp 4947 83
+ 4944 0
= 4949 1
imp 4950 83
all 4951
imp 4952 83
* 1812 54
+ 4954 20
+ 4955 0
= 4956 8
imp 4957 83
all 4958
imp 4959 83
= 11 4955
imp 4961 83
all 4962
imp 4963 83
= 4944 0
imp 4964 4965
imp 4960 4966
spec 194 4939 565
spec 4967 1 4968
= 209 4944
imp 4970 83
all 4971
imp 4972 83
imp 4973 83
spec 4712 4939 4713
mp 4974 4975 4894
mp 4953 4969 4976
s 4944
+ 4978 0
= 4979 1
imp 4980 83
all 4981
imp 4982 83
imp 4983 83
s 4955
+ 4985 0
= 4986 8
imp 4987 83
all 4988
imp 4989 83
imp 4990 83
imp 4991 4964
spec 331 4939 565
spec 4992 1 4993
mp 4984 4994 4894
mp 4948 4977 4995
intro 4996
gen 4997
gen 4998
spec 4942 225 4999
spec 4937 0 5000
mp 527 5001 565
mp 4932 4933 5002
intro 5003
mp 4695 4929 5004
intro 5005
intro 5006
mp 4699 4912 5007
intro 5008
mp 4702 4704 5009
intro 5010
imp 4612 4608
imp 4622 4614
all 5013
spec 207 1 565
spec 5014 525 5015
spec 5012 0 5016
mp 4603 5017 565
mp 524 5018 565
mp 527 5011 5019
intro 5020
intro 5021
mp 540 4685 5022
intro 5023
mp 533 565 565
intro 5025
intro 5026
mp 4602 565 5027
intro 5028
dne 5029
mp 533 5024 5030
intro 5031
mp 528 565 565
intro 5033
intro 5034
mp 4602 565 5035
intro 5036
dne 5037
mp 528 5032 5038
intro 5039
mp 519 565 565
intro 5041
intro 5042
mp 4632 565 5043
intro 5044
dne 5045
mp 519 5040 5046
intro 5047
mp 514 565 565
intro 5049
intro 5050
mp 4632 565 5051
intro 5052
dne 5053
mp 514 5048 5054
intro 5055
mp 4435 565 565
intro 5057
intro 5058
mp 4437 565 5059
intro 5060
dne 5061
mp 502 5062 565
mp 506 565 565
intro 5064
intro 5065
mp 4433 5063 5066
intro 5067
dne 5068
intro 5069
mp 507 5056 5070
intro 5071
intro 5072
intro 5073
intro 5074
intro 5075
intro 5076
gen 5077
gen 5078
gen 5079
gen 5080
gen 5081
gen 5082
intro 5083
imp 408 1710
+ 70 1
= 5086 1
imp 5087 83
all 5088
imp 5089 83
imp 5090 83
imp 436 5091
imp 5092 83
imp 436 5093
imp 5094 83
imp 5085 5095
imp 5096 83
imp 4440 408
= 149 116
imp 5099 83
all 5100
imp 5101 83
* 116 0
+ 5103 20
= 5104 1
imp 5105 83
all 5106
imp 5107 83
imp 5108 83
imp 5102 5109
imp 5110 83
imp 511 5111
imp 5112 83
imp 5098 5113
imp 5114 83
imp 4440 171
+ 5103 8
= 5117 1
imp 5118 83
all 5119
imp 5120 83
imp 5121 83
imp 413 5122
imp 5123 83
imp 511 5124
imp 5125 83
imp 5116 5126
imp 5127 83
imp 5128 93
imp 5115 5129
all 5130
spec 4549 8 4550
spec 5131 0 5132
spec 4547 1 5133
mp 494 5134 565
mp 5085 565 4555
mp 436 565 565
* 8 1
+ 5138 1
= 5139 1
spec 5088 1 565
* 20 1
+ 5142 1
= 5143 0
= 5143 2
mul0 8
law 5146
refl 5139
law 5148
subst 5145 5138 1 5147 5149
subst 5144 859 1 1125 5150
mp 5140 5141 5151
intro 5152
mp 5090 5137 5153
intro 5154
intro 5155
mp 5094 5136 5156
intro 5157
mp 5097 5135 5158
intro 5159
gen 5160
gen 5161
mp 497 5084 5162
intro 5163
imp 106 83
= 16 20
spec 473 8 565
mp 200 565 565
intro 5168
intro 5169
mp 203 565 5170
intro 5171
dne 5172
= 117 8
imp 5174 83
all 5175
imp 5176 83
imp 5177 83
= 11 116
imp 5179 83
all 5180
imp 5181 83
imp 5178 5182
spec 186 20 565
spec 5183 8 5184
mp 5165 5185 565
mp 199 5173 5186
spec 18 0 565
spec 17 8 5188
subst 2810 11 20 5187 5189
mp 5166 5167 5190
intro 5191
mp 475 565 5192
intro 5193
= 0 8
mp 201 565 565
intro 5196
intro 5197
mp 203 565 5198
intro 5199
dne 5200
mp 106 5201 565
refl 0
law 5203
subst 5195 0 1 5202 5204
spec 91 20 565
subst 5182 1 0 5205 5206
mp 475 565 5207
intro 5208
mp 5165 5194 5209
intro 5210
dne 5211
intro 5212
gen 5213
gen 5214
gen 5215
mp 483 5164 5216
intro 5217
+ 137 0
= 5219 116
imp 5220 83
imp 413 5221
imp 5222 83
imp 5223 83
all 5224
imp 5225 83
imp 287 5226
imp 5227 83
imp 4534 5228
imp 5229 83
imp 5230 83
all 5231
= 394 225
imp 5233 83
imp 310 5234
imp 5235 83
imp 5236 83
all 5237
imp 5238 83
imp 436 5239
imp 5240 83
imp 432 5241
imp 5242 83
imp 5243 83
all 5244
imp 5245 83
spec 444 20 565
spec 5246 8 5247
+ 8 70
= 5249 101
spec 546 70 565
+ 20 137
= 5252 0
= 136 225
imp 5254 83
imp 261 5255
imp 5256 83
imp 5257 83
all 5258
imp 5259 83
imp 511 5260
imp 5261 83
imp 5098 5262
imp 5263 83
= 0 116
imp 4440 5265
= 5117 225
imp 5267 83
all 5268
imp 5269 83
imp 5270 83
imp 413 5271
imp 5272 83
imp 511 5273
imp 5274 83
imp 5266 5275
imp 5276 83
imp 5277 5220
imp 5264 5278
= 116 1
imp 5280 408
= 10 350
imp 5282 83
all 5283
imp 5284 83
* 225 20
+ 5286 0
= 5287 350
imp 5288 83
imp 5285 5289
imp 5290 83
imp 5291 83
all 5292
imp 5293 83
imp 4637 5294
imp 5295 83
imp 5281 5296
imp 5297 83
= 0 225
imp 5280 5299
+ 357 8
= 5301 350
imp 5302 83
all 5303
imp 5304 83
imp 5305 83
imp 261 5306
imp 5307 83
imp 4637 5308
imp 5309 83
imp 5300 5310
imp 5311 83
imp 5312 264
imp 5298 5313
all 5314
= 415 1797
imp 5316 83
imp 413 5317
imp 5318 83
imp 5319 83
all 5320
imp 5321 83
imp 287 5322
imp 5323 83
imp 409 5324
imp 5325 83
= 0 350
imp 281 5327
= 311 1797
imp 5329 83
all 5330
imp 5331 83
imp 5332 83
imp 310 5333
imp 5334 83
imp 287 5335
imp 5336 83
imp 5328 5337
imp 5338 83
= 394 350
imp 5339 5340
imp 5326 5341
all 5342
all 5343
spec 457 101 565
spec 5344 20 5345
spec 5315 0 5346
spec 5279 8 5347
mp 5230 5348 565
mp 304 5349 565
* 0 20
+ 5351 8
+ 137 20
= 0 5353
= 5353 45
* 0 101
= 292 5356
spec 66 20 565
spec 5357 0 5358
refl 360
law 5360
subst 5355 70 5351 5359 5361
subst 5354 360 5352 5362 5361
+ 8 5351
= 28 45
spec 18 8 565
spec 5365 5351 5366
= 5252 28
refl 5249
law 5369
subst 5368 70 5351 5359 5370
subst 5253 5364 5352 5367 5371
subst 5253 5352 360 5363 5372
subst 5253 360 101 5350 5373
mp 5250 5251 5374
intro 5375
mp 548 565 5376
intro 5377
gen 5378
mp 5232 5248 5379
intro 5380
dne 5381
intro 5382
gen 5383
gen 5384
gen 5385
mp 479 5218 5386
intro 5387
imp 281 83
imp 4440 281
+ 252 0
= 5391 225
imp 5392 83
imp 261 5393
imp 5394 83
imp 5395 83
all 5396
imp 5397 83
imp 511 5398
imp 5399 83
imp 5390 5400
imp 5401 83
imp 5277 419
imp 5402 5403
imp 511 5404
imp 5312 267
imp 5298 5406
imp 4637 5407
all 5408
imp 5340 83
imp 310 5410
imp 5411 83
imp 5339 5412
imp 5326 5413
imp 287 5414
all 5415
all 5416
spec 451 101 565
spec 5417 20 5418
spec 5409 8 5419
spec 5405 0 5420
= 1 20
imp 5422 83
= 5 101
imp 5424 83
all 5425
imp 5426 83
imp 1705 83
imp 5428 213
imp 91 5429
spec 190 1 565
spec 5430 20 5431
mp 5427 5432 5206
subst 171 1 20 565 1716
mp 281 565 5434
intro 5435
mp 5423 5433 5436
mp 287 5421 5437
mp 426 5438 565
mp 322 5439 565
mp 395 565 565
intro 5441
intro 5442
mp 397 5440 5443
intro 5444
dne 5445
mp 395 565 5446
intro 5447
+ 414 8
= 5449 0
mp 306 565 565
intro 5451
intro 5452
mp 321 565 5453
intro 5454
dne 5455
mp 281 5456 565
spec 6 0 565
= 5449 16
= 414 0
= 414 5351
refl 69
law 5462
subst 5461 20 1 565 5463
subst 5460 663 1 1127 5464
refl 394
law 5466
subst 5459 69 1 5465 5467
subst 5450 5 0 5458 5468
subst 5450 0 101 5457 5469
mp 395 565 5470
intro 5471
mp 5389 5448 5472
intro 5473
dne 5474
intro 5475
intro 5476
gen 5477
gen 5478
gen 5479
gen 5480
mp 458 5388 5481
intro 5482
mp 423 565 565
intro 5484
intro 5485
mp 425 565 5486
intro 5487
dne 5488
mp 287 5489 565
= 5449 116
imp 5491 83
imp 5102 5492
imp 5493 83
= 5104 225
imp 5495 83
all 5496
imp 5497 83
imp 5498 83
imp 5102 5499
imp 5500 83
imp 251 5496
imp 5502 83
* 225 116
+ 5504 0
= 5505 350
imp 5506 83
imp 5285 5507
imp 5508 83
= 8 20
imp 5510 83
imp 960 5511
= 149 225
imp 5513 83
all 5514
imp 5515 83
+ 252 8
= 5517 225
imp 5518 83
imp 5516 5519
imp 5520 83
= 247 350
imp 5522 83
all 5523
imp 5524 83
+ 5504 20
= 5526 350
imp 5527 83
imp 5525 5528
imp 5529 83
* 225 8
+ 5531 0
= 5532 350
imp 5533 83
imp 5285 5534
imp 5535 83
imp 2159 270
imp 5537 83
imp 5536 5538
imp 5530 5539
= 224 1797
imp 5541 83
all 5542
imp 5543 83
* 350 225
+ 5545 101
= 5546 1797
imp 5547 83
imp 5544 5548
imp 5549 83
* 350 8
+ 5551 0
= 5552 1797
imp 5553 83
imp 3108 5554
imp 5555 83
imp 960 83
imp 2164 5557
imp 5558 83
imp 5556 5559
imp 5550 5560
all 5561
= 247 4480
imp 5563 83
all 5564
imp 5565 83
* 1797 350
+ 5567 20
= 5568 4480
imp 5569 83
imp 5566 5570
imp 5571 83
= 10 4480
imp 5573 83
all 5574
imp 5575 83
* 1797 8
+ 5577 0
= 5578 4480
imp 5579 83
imp 5576 5580
imp 5581 83
= 350 8
imp 5583 270
imp 5584 83
imp 5582 5585
imp 5572 5586
all 5587
all 5588
v n9
= 247 5590
imp 5591 83
all 5592
imp 5593 83
* 4480 101
+ 5595 20
= 5596 5590
imp 5597 83
imp 5594 5598
imp 5599 83
= 10 5590
imp 5601 83
all 5602
imp 5603 83
* 4480 8
+ 5605 0
= 5606 5590
imp 5607 83
imp 5604 5608
imp 5609 83
imp 5610 272
imp 5600 5611
all 5612
all 5613
all 5614
v n10
= 253 5616
imp 5617 83
imp 251 5618
imp 5619 83
= 263 5616
imp 5621 83
imp 261 5622
imp 5623 83
imp 5624 272
imp 5620 5625
all 5626
all 5627
all 5628
all 5629
spec 279 225 565
spec 5630 116 5631
spec 5615 101 5632
spec 5589 8 5633
spec 5562 0 5634
spec 5540 20 5635
mp 5521 5636 565
mp 5503 5637 565
mp 5510 565 565
intro 5639
intro 5640
mp 5512 5638 5641
intro 5642
dne 5643
subst 5509 8 20 5644 565
intro 5645
mp 251 565 565
mp 5495 5647 565
intro 5648
mp 5503 5646 5649
mp 257 565 5650
intro 5651
gen 5652
mp 5497 565 5653
intro 5654
dne 5655
intro 5656
mp 5498 565 565
intro 5658
intro 5659
mp 5500 565 5660
intro 5661
dne 5662
mp 5498 5657 5663
intro 5664
mp 5102 565 565
intro 5666
intro 5667
mp 5500 565 5668
intro 5669
dne 5670
mp 5102 5665 5671
intro 5672
= 8 116
imp 4440 5674
imp 511 5501
imp 5676 83
imp 5675 5677
mp 5676 565 565
intro 5679
intro 5680
mp 5678 565 5681
intro 5682
dne 5683
mp 511 5684 565
mp 5501 5673 5685
intro 5686
mp 416 565 565
intro 5688
intro 5689
mp 418 565 5690
intro 5691
dne 5692
mp 416 5687 5693
intro 5694
mp 413 565 565
intro 5696
intro 5697
mp 418 565 5698
intro 5699
dne 5700
mp 413 5695 5701
intro 5702
mp 419 5703 565
mp 5494 565 5704
intro 5705
gen 5706
mp 421 5490 5707
intro 5708
dne 5709
intro 5710
intro 5711
intro 5712
gen 5713
gen 5714
gen 5715
gen 5716
mp 452 5483 5717
intro 5718
= 394 116
imp 5720 83
imp 310 5721
imp 5722 83
imp 5723 83
all 5724
imp 5725 83
imp 5726 83
all 5727
imp 5728 83
imp 213 5729
spec 406 8 565
spec 5730 0 5731
spec 5430 0 5431
spec 91 0 565
mp 91 5733 5734
subst 171 1 0 565 1716
mp 171 565 5736
intro 5737
mp 5428 5735 5738
mp 213 5732 5739
imp 5232 83
imp 267 83
all 5742
imp 5743 83
imp 511 5744
imp 5745 83
imp 5116 5746
imp 5747 83
imp 5748 83
all 5749
imp 5750 83
spec 5749 8 565
imp 419 5402
imp 267 5298
all 5754
imp 5412 5326
all 5756
all 5757
spec 430 101 565
spec 5758 20 5759
spec 5755 8 5760
spec 5753 0 5761
mp 398 5762 565
mp 426 5752 5763
intro 5764
mp 5751 565 5765
intro 5766
gen 5767
mp 400 565 5768
intro 5769
dne 5770
mp 5741 565 5771
intro 5772
gen 5773
mp 403 5740 5774
intro 5775
dne 5776
mp 443 565 5777
intro 5778
imp 171 1710
+ 5138 0
= 5781 20
imp 5782 83
imp 219 5783
imp 5784 83
imp 5785 83
all 5786
imp 5787 83
imp 213 5788
imp 5789 83
imp 5780 5790
imp 5791 83
spec 441 1 565
mp 5780 565 4555
imp 213 5428
spec 169 1 565
spec 5795 0 5796
mp 213 5797 565
subst 5195 0 1 565 5204
mp 1705 5798 5799
intro 5800
dne 5801
intro 5802
mp 5789 5794 5803
intro 5804
mp 5792 5793 5805
intro 5806
mp 443 565 5807
intro 5808
mp 172 5779 5809
intro 5810
dne 5811
gen 5812
gen 5813
mp 445 5719 5814
intro 5815
spec 5795 20 5796
= 209 148
imp 5818 83
all 5819
imp 5820 83
imp 166 213
imp 5821 5822
spec 3159 173 3161
spec 5823 20 5824
imp 91 374
spec 155 1 565
spec 5826 0 5827
mp 91 5828 5734
mp 374 5825 5829
mp 310 565 565
intro 5831
intro 5832
mp 397 565 5833
intro 5834
dne 5835
mp 310 5830 5836
mp 287 5817 5837
refl 20
law 5839
subst 305 20 1 565 5840
mp 5422 5838 5841
intro 5842
dne 5843
intro 5844
mp 409 565 5845
spec 420 0 565
mp 398 5847 565
intro 5848
intro 5849
mp 423 5846 5850
intro 5851
intro 5852
gen 5853
gen 5854
gen 5855
gen 5856
mp 431 5816 5857
intro 5858
spec 214 0 565
mp 213 5860 565
imp 5226 83
all 5862
imp 5863 83
imp 5239 83
all 5865
imp 5866 83
refl 8
law 5868
subst 459 8 173 565 5869
= 10 148
imp 5871 83
all 5872
imp 5873 83
* 148 0
+ 5875 8
= 5876 116
imp 5877 83
all 5878
imp 5879 83
imp 5880 83
imp 5874 5881
imp 5882 83
imp 5883 83
all 5884
spec 392 0 565
spec 391 20 5886
= 10 223
imp 5888 83
all 5889
imp 5890 83
* 246 8
+ 5892 0
= 5893 225
imp 5894 83
imp 5891 5895
imp 5896 83
imp 5897 83
all 5898
imp 5899 83
imp 5900 83
all 5901
imp 5902 83
= 10 226
imp 5904 83
all 5905
imp 5906 83
+ 231 0
= 5908 350
imp 5909 83
imp 5907 5910
imp 5911 83
imp 5912 83
all 5913
imp 5914 83
imp 5915 83
all 5916
imp 5917 83
spec 5916 0 565
= 149 246
imp 5920 83
all 5921
imp 5922 83
imp 5923 5878
imp 5924 83
spec 5898 8 565
mp 5923 565 565
mp 5877 5927 565
intro 5928
mp 5925 5926 5929
intro 5930
mp 5900 5919 5931
intro 5932
mp 5918 565 5933
intro 5934
gen 5935
mp 5879 565 5936
intro 5937
dne 5938
intro 5939
mp 5880 565 565
intro 5941
intro 5942
mp 5882 565 5943
intro 5944
dne 5945
mp 5880 5940 5946
intro 5947
mp 5874 565 565
intro 5949
intro 5950
mp 5882 565 5951
intro 5952
dne 5953
mp 5874 5948 5954
intro 5955
mp 5883 5956 565
mp 5903 565 5957
intro 5958
gen 5959
mp 5885 5887 5960
intro 5961
dne 5962
subst 5867 173 8 5870 5963
mp 5864 565 5964
intro 5965
gen 5966
mp 176 5861 5967
intro 5968
dne 5969
intro 5970
gen 5971
gen 5972
mp 407 5859 5973
intro 5974
= 381 148
imp 5976 83
all 5977
imp 5978 83
imp 5979 83
imp 379 5980
imp 5981 83
imp 5982 83
all 5983
imp 5984 83
imp 391 5985
all 5986
= 5876 1
imp 5988 83
all 5989
imp 5990 83
imp 5991 83
imp 5874 5992
imp 5993 83
imp 5994 83
all 5995
imp 5996 83
ind 391
+ 58 1
= 5999 1
imp 6000 83
all 6001
imp 6002 83
imp 6003 83
imp 374 6004
imp 6005 83
spec 5995 1 565
spec 374 0 565
mp 374 565 6008
* 173 1
+ 6010 1
= 6011 1
spec 6001 1 565
* 9 1
+ 6014 1
= 6015 0
mul0 173
law 6017
add0 6010
law 6019
subst 6016 6010 1 6018 6020
mp 6012 6013 6021
intro 6022
mp 6003 6009 6023
intro 6024
mp 6006 6007 6025
intro 6026
mp 5997 5998 6027
+ 234 8
= 6029 246
imp 6030 83
all 6031
imp 6032 83
imp 6033 83
imp 5891 6034
imp 6035 83
imp 6036 83
all 6037
imp 6038 83
mp 385 565 565
intro 6040
intro 6041
mp 387 565 6042
intro 6043
dne 6044
* 226 0
+ 6046 8
= 6047 223
imp 6048 83
all 6049
imp 6050 83
imp 6051 83
imp 5907 6052
imp 6053 83
imp 6054 83
all 6055
imp 6056 83
= 9 246
imp 6058 83
s 148
+ 6060 0
= 6061 223
imp 6062 83
all 6063
imp 6064 83
+ 234 148
= 6066 246
imp 6067 83
all 6068
imp 6069 83
imp 6070 83
imp 6065 6071
imp 6072 83
spec 6055 9 565
= 149 223
imp 6075 83
all 6076
imp 6077 83
imp 836 83
s 246
+ 6080 0
= 6081 8
imp 6082 83
all 6083
imp 6084 83
imp 6079 6085
imp 1382 6086
spec 190 9 565
spec 6087 246 6088
mp 6078 6089 565
mp 6059 6090 565
mp 6065 565 6091
+ 380 9
= 6093 148
spec 6068 0 565
+ 231 148
= 6096 0
s 381
+ 231 20
s 6099
= 6100 173
refl 6098
law 6102
subst 6101 381 20 565 6103
addS 380 8
law 6105
subst 6097 6098 148 6104 6106
mp 6094 6095 6107
intro 6108
mp 6070 6092 6109
intro 6110
mp 6073 6074 6111
intro 6112
mp 6057 565 6113
intro 6114
= 209 223
imp 6116 83
all 6117
imp 6118 83
+ 234 1
= 6120 246
imp 6121 83
all 6122
imp 6123 83
imp 6124 83
imp 6119 6125
imp 6126 83
spec 6055 1 565
spec 374 101 565
mp 6119 565 6129
* 246 173
+ 6131 1
= 6132 148
spec 6122 173 565
* 223 9
+ 6135 1
= 6136 0
+ 380 246
+ 231 223
= 6139 0
+ 64 0
+ 64 148
= 6141 6142
= 0 223
= 0 148
refl 9
law 6146
subst 6145 9 246 565 6147
refl 246
law 6149
subst 6144 246 9 6148 6150
+ 58 9
refl 6152
law 6153
subst 6143 9 246 6151 6154
subst 6140 6093 148 6107 6155
mulS 246 0
law 6157
add0 6131
law 6159
subst 6137 6131 6138 6158 6160
subst 6137 6138 148 6156 6161
mp 6133 6134 6162
intro 6163
mp 6124 6130 6164
intro 6165
mp 6127 6128 6166
intro 6167
mp 6057 565 6168
intro 6169
mp 6059 6115 6170
intro 6171
dne 6172
mp 6057 565 6173
intro 6174
gen 6175
mp 384 6045 6176
intro 6177
dne 6178
intro 6179
mp 379 565 565
intro 6181
intro 6182
mp 387 565 6183
intro 6184
dne 6185
mp 379 6180 6186
mp 6039 565 6187
intro 6188
gen 6189
mp 390 565 6190
intro 6191
dne 6192
intro 6193
gen 6194
mp 5987 6028 6195
gen 6196
mp 393 5975 6197
intro 6198
gen 5829
mp 375 6199 6200
intro 6201
+ 5577 225
+ 5551 116
+ 6203 6204
= 6205 0
* 351 0
+ 6207 353
+ 1797 350
* 6209 8
+ 225 116
+ 6210 6211
= 6212 0
+ 70 353
+ 137 6211
= 6215 5219
refl 6214
law 6217
subst 6216 353 8 565 6218
+ 64 6211
= 6212 6220
refl 6208
law 6222
subst 6221 351 20 565 6223
subst 6213 6214 360 6219 6224
* 0 225
* 0 350
+ 6227 1872
+ 6226 6228
= 0 6212
+ 6226 6227
+ 6231 1872
* 8 350
* 8 1797
+ 6233 6234
+ 6235 0
+ 6234 0
+ 6233 6237
= 6236 6238
* 20 1797
+ 6240 8
+ 6241 0
+ 6240 11
= 6242 6243
all 6244
spec 26 6226 565
spec 6245 6227 6246
spec 6239 1872 6247
+ 6231 353
+ 6235 6211
= 6250 6236
+ 0 225
= 558 6252
spec 18 116 565
spec 6253 101 6254
refl 6249
law 6256
subst 6251 353 1872 6255 6257
+ 0 6211
= 6212 6259
= 6210 0
+ 225 350
* 6262 0
+ 350 1797
* 6264 8
= 6265 0
+ 357 355
+ 5551 5577
= 6268 0
+ 6226 355
+ 6233 5577
+ 6233 0
= 6271 6272
* 1797 0
* 0 1797
= 6274 6275
spec 66 350 565
spec 6276 0 6277
refl 6270
law 6279
subst 6273 355 6227 6278 6280
+ 0 5577
= 6268 6282
= 355 6227
spec 66 225 565
spec 6284 0 6285
refl 6267
law 6287
subst 6283 357 6226 6286 6288
subst 6269 6270 6231 6281 6289
* 6264 0
+ 355 6274
= 6291 6292
+ 1797 8
* 6294 0
+ 6274 59
= 6295 6296
all 6297
spec 80 225 565
spec 6298 350 6299
spec 6293 0 6300
subst 6266 6267 6231 6290 6301
= 6210 64
+ 0 1797
= 1798 6304
spec 18 350 565
spec 6305 225 6306
refl 6207
law 6308
subst 6303 351 6262 6307 6309
subst 6261 6263 6231 6302 6310
subst 6260 6207 6231 6311 6223
subst 6213 6249 6232 6258 6312
subst 6213 6232 6229 6248 6313
subst 6230 6208 6229 6314 6223
+ 6227 116
+ 6226 101
+ 6316 6317
+ 6234 225
+ 6233 116
+ 6319 6320
= 6321 0
+ 6226 1872
+ 6227 6323
+ 6234 6272
= 6325 6238
* 20 4480
+ 6327 11
+ 6327 0
+ 8 6329
= 6328 6330
all 6331
spec 37 6227 565
spec 6332 6226 6333
spec 6326 1872 6334
+ 116 6317
+ 6227 6336
+ 225 6320
+ 6234 6338
= 6339 6237
= 6338 0
+ 6226 353
+ 6233 6211
= 6343 6272
refl 6342
law 6345
subst 6344 353 1872 6255 6346
+ 225 6272
+ 6233 558
= 6348 6349
+ 350 11
+ 8 1786
= 6351 6352
all 6353
spec 37 116 565
spec 6354 6226 6355
spec 6350 101 6356
subst 6341 6342 6323 6347 6357
refl 6337
law 6359
subst 6340 6336 6323 6358 6360
+ 6319 0
+ 6234 558
= 6362 6363
+ 6327 8
+ 6365 0
= 6366 6328
all 6367
spec 26 6227 565
spec 6368 116 6369
spec 6364 6317 6370
subst 6322 6337 6324 6361 6371
subst 6322 6324 6229 6335 6372
+ 6316 358
+ 6319 6204
= 6375 6362
+ 0 116
= 6204 6377
refl 358
law 6379
subst 6378 357 6226 6286 6380
refl 6374
law 6382
subst 6376 358 6317 6381 6383
+ 0 6204
= 6205 6385
= 6203 6252
refl 356
law 6388
subst 6387 355 6227 6278 6389
refl 359
law 6391
subst 6386 356 6316 6390 6392
subst 6206 6374 6318 6384 6393
subst 6206 6318 6229 6373 6394
subst 6206 6229 6208 6315 6395
subst 6206 6208 360 6225 6396
intro 6397
intro 6398
gen 6399
gen 6400
gen 6401
gen 6402
gen 6403
gen 6404
gen 6405
mp 370 6202 6406
intro 6407
+ 686 8
= 0 6409
= 6409 0
= 6409 16
refl 344
law 6413
subst 6412 343 1 2347 6414
subst 6411 5 0 5458 6415
subst 6410 344 0 6416 6414
subst 269 0 344 6417 565
intro 6418
gen 6419
gen 6420
gen 6421
mp 349 6408 6422
intro 6423
spec 17 54 5188
= 0 3139
s 2
s 1006
= 6428 173
refl 6427
law 6430
subst 6429 2 0 1119 6431
addS 0 1
law 6433
subst 4299 6427 173 6432 6434
refl 4072
law 6436
subst 6426 4072 173 6435 6437
subst 830 4072 209 6425 6438
gen 6439
mp 342 6424 6440
intro 6441
= 353 0
= 1850 28
refl 1829
law 6445
subst 6444 20 0 565 6446
+ 0 101
= 353 6448
refl 333
law 6450
subst 6449 101 8 565 6451
subst 6443 1829 11 6447 6452
intro 6453
intro 6454
gen 6455
gen 6456
gen 6457
gen 6458
mp 340 6442 6459
intro 6460
imp 184 83
spec 221 0 565
spec 220 8 6463
mp 6462 6464 565
mp 166 565 6465
intro 6466
dne 6467
intro 6468
gen 6469
gen 6470
mp 332 6461 6471
intro 6472
= 247 116
imp 6474 83
all 6475
imp 6476 83
imp 6477 295
imp 6478 83
imp 571 83
imp 93 6480
= 224 225
imp 6482 83
all 6483
imp 6484 83
+ 262 101
= 6486 225
imp 6487 83
imp 6485 6488
imp 6489 83
+ 5286 116
= 6491 350
imp 6492 83
imp 3104 6493
imp 6494 83
imp 577 83
imp 40 6496
imp 6497 83
imp 5536 6498
imp 6495 6499
s 350
+ 6501 0
= 6502 1797
imp 6503 83
all 6504
imp 6505 83
* 350 101
+ 6507 225
= 6508 1797
imp 6509 83
imp 6506 6510
imp 6511 83
= 225 0
imp 6513 83
imp 268 6514
imp 6515 83
imp 5556 6516
imp 6512 6517
all 6518
* 1797 116
+ 6520 20
= 6521 4480
imp 6522 83
imp 5566 6523
imp 6524 83
imp 5582 5538
imp 6525 6526
all 6527
all 6528
spec 5615 8 5632
spec 6529 101 6530
spec 6519 0 6531
spec 6500 20 6532
mp 6490 6533 565
mp 5503 6534 565
mp 571 565 565
intro 6536
intro 6537
mp 6481 6535 6538
intro 6539
dne 6540
intro 6541
mp 5503 6542 5649
mp 571 565 6543
intro 6544
gen 6545
mp 5497 565 6546
intro 6547
dne 6548
intro 6549
mp 5498 6550 5663
intro 6551
mp 5102 6552 5671
intro 6553
= 1 101
imp 6555 83
= 5 116
imp 6557 83
all 6558
imp 6559 83
spec 5430 101 5431
spec 91 101 565
mp 6560 6561 6562
subst 171 1 101 565 1716
mp 4440 565 6564
intro 6565
mp 6556 6563 6566
mp 511 5684 6567
mp 5501 6554 6568
intro 6569
mp 6477 565 565
mp 294 6571 565
intro 6572
mp 6479 6570 6573
mp 40 565 6574
intro 6575
gen 6576
mp 296 565 6577
intro 6578
dne 6579
intro 6580
mp 297 565 565
intro 6582
intro 6583
mp 299 565 6584
intro 6585
dne 6586
mp 297 6581 6587
intro 6588
mp 291 565 565
intro 6590
intro 6591
mp 299 565 6592
intro 6593
dne 6594
mp 291 6589 6595
intro 6596
mp 301 565 565
intro 6598
intro 6599
mp 303 565 6600
intro 6601
dne 6602
mp 287 6603 5437
mp 300 6597 6604
mp 93 565 6605
intro 6606
subst 5195 0 101 5457 5204
mp 283 565 565
intro 6609
intro 6610
mp 303 565 6611
intro 6612
dne 6613
mp 281 6614 565
subst 269 101 0 6608 6615
mp 93 565 6616
intro 6617
mp 5389 6607 6618
intro 6619
dne 6620
intro 6621
intro 6622
gen 6623
gen 6624
gen 6625
gen 6626
mp 328 6473 6627
intro 6628
= 225 173
imp 6630 83
all 6631
spec 214 116 565
= 209 246
imp 6634 83
all 6635
imp 6636 83
= 224 8
imp 6638 83
all 6639
imp 6640 83
imp 6641 213
imp 6119 6642
spec 3159 148 3161
spec 6643 116 6644
spec 5826 20 5827
mp 5427 6646 5206
mp 6637 6645 6647
intro 5647
intro 6649
mp 256 565 6650
intro 6651
dne 6652
mp 251 6648 6653
mp 4637 6633 6654
= 116 20
imp 268 83
imp 6656 6657
imp 6658 83
= 224 9
imp 6660 83
all 6661
imp 6662 83
* 173 116
+ 6664 101
= 6665 350
imp 6666 83
imp 6663 6667
imp 6668 83
* 173 20
+ 6670 8
= 6671 350
imp 6672 83
imp 153 6673
imp 6674 83
= 102 225
imp 6676 83
all 6677
imp 6678 83
imp 4668 6513
imp 1790 6680
spec 194 116 565
spec 6681 20 6682
= 247 148
imp 6684 83
all 6685
imp 6686 83
* 9 101
+ 6688 20
= 6689 1797
+ 58 116
= 6691 1797
imp 6692 5182
imp 6690 6693
imp 6687 6694
= 224 246
imp 6696 83
all 6697
imp 6698 83
* 148 8
+ 6700 101
= 6701 4480
+ 5875 225
= 6703 4480
imp 6704 184
imp 6702 6705
imp 6699 6706
all 6707
= 572 223
imp 6709 83
all 6710
imp 6711 83
+ 5892 116
= 6713 5590
+ 380 20
= 6715 5590
imp 6716 184
imp 6714 6717
imp 6712 6718
all 6719
all 6720
= 232 5616
= 235 5616
imp 6723 184
imp 6722 6724
imp 230 6725
all 6726
all 6727
all 6728
v n11
= 232 6730
= 235 6730
imp 6732 184
imp 6731 6733
imp 230 6734
all 6735
all 6736
all 6737
all 6738
spec 244 350 565
spec 6739 0 6740
spec 6729 8 6741
spec 6721 101 6742
spec 6708 20 6743
spec 6695 116 6744
mp 153 6745 565
mp 6672 6746 565
mp 6666 6747 565
mp 3043 6683 6748
= 572 148
imp 6750 83
all 6751
imp 6752 83
* 9 225
+ 6754 116
= 6755 1797
+ 58 20
= 6757 1797
imp 6758 4668
imp 6756 6759
imp 6753 6760
= 6502 246
imp 6762 83
all 6763
imp 6764 83
+ 6700 225
= 6766 4480
+ 5875 101
= 6768 4480
imp 6769 184
imp 6767 6770
imp 6765 6771
all 6772
s 1797
+ 6774 0
= 6775 223
imp 6776 83
all 6777
imp 6778 83
+ 5892 350
= 6780 5590
imp 6781 6717
imp 6779 6782
all 6783
all 6784
spec 6729 101 6741
spec 6785 8 6786
spec 6773 116 6787
spec 6761 20 6788
mp 6663 6789 565
mp 6666 6790 565
mp 6672 6791 565
mp 6679 6749 6792
mp 6656 565 6793
+ 6664 8
= 6665 6795
= 6377 45
imp 6797 6656
= 6252 16
imp 6799 2164
all 6800
spec 49 101 565
spec 6801 8 6802
spec 6798 6664 6803
= 6755 0
= 1797 0
= 6689 6757
refl 116
law 6808
subst 5299 116 20 6793 6809
refl 6671
law 6811
subst 6807 20 116 6810 6812
= 0 6689
subst 6814 6671 350 565 6812
subst 6806 6671 6795 6813 6815
subst 6805 350 6795 6816 565
mp 6796 6804 6817
mp 268 6794 6818
intro 6819
intro 6820
mp 6672 565 565
intro 6822
intro 6823
mp 6674 565 6824
intro 6825
dne 6826
mp 6672 6821 6827
intro 6828
mp 153 565 565
intro 6830
intro 6831
mp 6674 565 6832
intro 6833
dne 6834
mp 153 6829 6835
intro 6836
+ 5356 20
= 6838 1797
imp 6839 83
imp 1382 6840
imp 6841 83
subst 6842 225 173 565 565
mp 6675 6837 6843
intro 6844
mp 6666 565 565
intro 6846
intro 6847
mp 6668 565 6848
intro 6849
dne 6850
mp 6666 6845 6851
intro 6852
mp 6663 565 565
intro 6854
intro 6855
mp 6668 565 6856
intro 6857
dne 6858
mp 6663 6853 6859
intro 6860
= 572 8
imp 6862 83
all 6863
imp 6864 83
+ 6226 116
= 6866 1797
imp 6867 83
imp 6865 6868
imp 6869 83
subst 6870 225 173 565 565
mp 6669 6861 6871
mp 6659 565 6872
intro 6873
gen 6874
mp 6632 6655 6875
intro 6876
dne 6877
intro 6878
intro 6879
gen 6880
gen 6881
gen 6882
gen 6883
gen 6884
gen 6885
mp 280 6629 6886
intro 6887
* 226 20
+ 6889 116
s 6890
+ 6891 0
= 6892 6890
imp 6893 83
all 6894
imp 6895 83
spec 161 232 565
* 226 8
+ 6898 101
+ 6899 0
= 6900 6890
imp 6901 83
all 6902
imp 6903 83
= 6892 6899
imp 6905 83
all 6906
imp 6907 83
* 6501 101
+ 6909 225
s 6910
+ 6911 0
* 6501 20
+ 6913 116
= 6912 6914
imp 6915 83
all 6916
imp 6917 83
+ 6914 0
= 6919 8
imp 6920 83
all 6921
imp 6922 83
= 6912 8
imp 6924 83
all 6925
imp 6926 83
imp 6923 6927
imp 6918 6928
* 6774 116
+ 6930 350
s 6931
+ 6932 0
= 6933 20
imp 6934 83
all 6935
imp 6936 83
= 6933 8
imp 6938 83
all 6939
imp 6940 83
imp 97 6941
imp 6937 6942
all 6943
s 232
spec 114 6945 565
spec 6944 235 6946
spec 6929 232 6947
+ 6889 226
+ 6949 0
= 6950 6899
imp 6951 83
all 6952
imp 6953 83
= 6892 6949
imp 6955 83
all 6956
imp 6957 83
+ 6909 6501
= 6912 6959
imp 6960 83
all 6961
imp 6962 83
+ 6959 0
= 6964 8
imp 6965 83
all 6966
imp 6967 83
imp 6968 6927
imp 6963 6969
spec 6944 6139 6946
spec 6970 235 6971
+ 6889 223
+ 6973 0
= 6974 6949
imp 6975 83
all 6976
imp 6977 83
= 6892 6973
imp 6979 83
all 6980
imp 6981 83
+ 6909 226
= 6912 6983
imp 6984 83
all 6985
imp 6986 83
+ 6983 0
= 6988 8
imp 6989 83
all 6990
imp 6991 83
imp 6992 6927
imp 6987 6993
+ 231 246
spec 6944 6995 6946
spec 6994 6139 6996
= 6945 6995
= 6891 0
imp 6999 6927
spec 99 6945 565
spec 7000 6995 7001
= 0 6973
addS 231 101
law 7004
refl 6995
law 7006
subst 7003 6995 6945 7005 7007
mp 6998 7002 7008
mp 6982 6997 7009
+ 6889 0
= 7011 6889
imp 7012 83
all 7013
imp 7014 83
+ 6909 0
= 7016 6909
imp 7017 83
all 7018
imp 7019 83
+ 6909 8
= 6988 7021
imp 7022 83
all 7023
imp 7024 83
imp 6865 7025
imp 7020 7026
+ 6930 0
= 7028 6930
imp 7029 83
all 7030
imp 7031 83
+ 6930 20
+ 7033 0
+ 6930 8
= 7034 7035
imp 7036 83
all 7037
imp 7038 83
imp 97 7039
imp 7032 7040
all 7041
s 4480
* 7043 225
+ 7044 0
= 7045 101
imp 7046 83
all 7047
imp 7048 83
+ 7044 20
+ 7050 0
= 7051 124
imp 7052 83
all 7053
imp 7054 83
imp 97 7055
imp 7049 7056
all 7057
all 7058
spec 133 231 565
spec 7059 231 7060
spec 7042 246 7061
spec 7027 223 7062
spec 86 231 565
mp 7015 7063 7064
mp 230 7065 565
mp 6978 7010 7066
mp 6958 6972 7067
+ 6898 0
= 7069 6899
imp 7070 83
all 7071
imp 7072 83
= 6950 6898
imp 7074 83
all 7075
imp 7076 83
= 6964 6913
imp 7078 83
all 7079
imp 7080 83
+ 6913 0
= 7082 8
imp 7083 83
all 7084
imp 7085 83
imp 7086 6968
imp 7081 7087
+ 6930 6774
+ 7089 0
= 7090 20
imp 7091 83
all 7092
imp 7093 83
= 7090 8
imp 7095 83
all 7096
imp 7097 83
imp 97 7098
imp 7094 7099
all 7100
spec 114 6139 565
spec 7101 234 7102
spec 7088 235 7103
* 226 148
+ 7105 0
= 7106 6898
imp 7107 83
all 7108
imp 7109 83
= 6950 7105
imp 7111 83
all 7112
imp 7113 83
* 6501 246
= 6964 7115
imp 7116 83
all 7117
imp 7118 83
+ 7115 0
= 7120 8
imp 7121 83
all 7122
imp 7123 83
imp 7124 6968
imp 7119 7125
spec 7101 6135 7102
spec 7126 234 7127
= 6139 6135
= 6949 0
imp 7130 6968
spec 99 6139 565
spec 7131 6135 7132
= 0 7105
mulS 223 8
law 7135
refl 6135
law 7137
subst 7134 6135 6139 7136 7138
mp 7129 7133 7139
mp 7114 7128 7140
= 572 226
imp 7142 83
all 7143
imp 7144 83
= 6502 6501
imp 7146 83
all 7147
imp 7148 83
* 6501 8
= 7120 7150
imp 7151 83
all 7152
imp 7153 83
imp 1382 7154
imp 7149 7155
= 6775 6774
imp 7157 83
all 7158
imp 7159 83
* 6774 20
+ 7161 0
* 6774 8
= 7162 7163
imp 7164 83
all 7165
imp 7166 83
imp 97 7167
imp 7160 7168
all 7169
+ 7043 0
= 7171 101
imp 7172 83
all 7173
imp 7174 83
* 7043 20
+ 7176 0
= 7177 137
imp 7178 83
all 7179
imp 7180 83
imp 97 7181
imp 7175 7182
all 7183
all 7184
spec 146 223 565
spec 7185 223 7186
spec 7170 9 7187
spec 7156 0 7188
spec 86 223 565
mp 7145 7189 7190
mp 166 7191 565
mp 7110 7141 7192
mp 7077 7104 7193
= 235 235
spec 7071 20 565
refl 235
law 7197
mp 7195 7196 7198
intro 7199
mp 7073 7194 7200
mp 6954 7068 7201
mp 6908 6948 7202
= 235 232
= 6899 0
imp 7205 6923
spec 99 235 565
spec 7206 232 7207
= 0 6890
refl 232
law 7210
subst 7209 232 225 565 7211
subst 7205 225 232 7212 565
mp 7204 7208 7213
mp 6904 7203 7214
mp 6896 6897 7215
intro 7216
mp 166 7217 6465
intro 7218
dne 7219
intro 7220
intro 7221
intro 7222
gen 7223
gen 7224
gen 7225
gen 7226
gen 7227
gen 7228
mp 245 6888 7229
intro 7230
imp 5195 83
spec 190 0 565
spec 189 8 7233
imp 110 83
imp 7235 475
spec 186 8 565
spec 7236 0 7237
mp 180 7238 565
mp 184 7234 7239
spec 4028 0 4029
subst 5195 0 8 565 5204
mp 93 7241 7242
mp 97 565 7243
intro 7244
mp 7232 7240 7245
intro 7246
gen 7247
gen 7248
mp 222 7231 7249
intro 7250
spec 178 0 565
mp 172 7252 5801
intro 7253
gen 7254
mp 215 7251 7255
intro 7256
mp 199 5173 565
intro 7258
intro 7259
gen 7260
gen 7261
gen 7262
mp 208 7257 7263
intro 7264
= 149 20
imp 7266 83
all 7267
imp 7268 83
spec 161 8 565
= 247 20
imp 7271 83
all 7272
imp 7273 83
imp 97 1382
imp 7274 7275
= 224 20
imp 7277 83
all 7278
imp 7279 83
imp 97 6641
imp 7280 7281
all 7282
spec 114 9 565
spec 7283 0 7284
spec 7276 8 7285
imp 270 1382
imp 110 7287
spec 190 8 565
spec 7288 0 7289
mp 97 7290 565
mp 167 7291 565
mp 166 7286 7292
mp 184 7293 565
mp 7269 7270 7294
intro 7295
dne 7296
intro 7297
intro 7298
gen 7299
gen 7300
mp 195 7265 7301
intro 7302
mp 172 7252 565
= 224 101
imp 7305 83
all 7306
imp 7307 83
spec 7306 0 565
+ 223 8
= 7310 0
= 0 122
refl 124
law 7313
subst 7312 124 20 565 7314
subst 305 20 124 7315 5840
= 7310 117
+ 54 6448
+ 101 173
+ 116 9
= 0 7320
= 7320 0
+ 101 209
+ 116 512
= 7324 0
+ 54 102
+ 54 4000
= 7327 209
= 117 6377
spec 18 101 565
spec 7329 0 7330
refl 7326
law 7332
subst 7328 102 6448 7331 7333
+ 116 209
+ 54 117
= 7335 7336
+ 225 11
+ 8 558
= 7338 7339
all 7340
spec 37 101 565
spec 7341 54 7342
spec 7337 0 7343
subst 7325 7326 7318 7334 7344
= 7320 117
refl 7319
law 7347
subst 7346 173 209 6439 7348
subst 7322 7323 7318 7345 7349
subst 7321 7319 7318 7350 7348
+ 612 0
+ 631 8
= 7353 0
+ 631 0
= 7355 7336
+ 54 11
= 3020 7357
all 7358
spec 26 54 565
spec 7359 101 7360
spec 7356 0 7361
subst 7354 7326 7318 7334 7362
= 7310 16
= 223 0
spec 7329 54 7330
= 0 1851
+ 101 1
s 7368
+ 116 1
s 7370
= 7371 173
add0 101
law 7373
refl 7369
law 7375
subst 7372 7368 101 7374 7376
addS 101 1
law 7378
subst 2794 7369 246 7377 7379
refl 1812
law 7381
subst 7367 1812 246 7380 7382
subst 7365 1812 612 7366 7383
refl 247
law 7385
subst 7364 246 612 7384 7386
subst 7311 7352 7318 7363 7387
subst 7311 7318 7319 7351 7388
subst 7317 173 8 5870 7389
subst 7311 124 20 7316 7390
mp 7271 7309 7391
intro 7392
mp 7308 565 7393
intro 7394
gen 7395
mp 176 7304 7396
intro 7397
dne 7398
mp 7274 565 7399
intro 7400
= 101 102
= 0 7368
refl 2185
law 7404
subst 7403 2185 20 2187 7405
subst 7402 1 0 5799 7406
subst 960 28 8 565 7407
mp 40 565 7408
intro 7409
dne 7410
mp 7274 565 7411
intro 7412
mp 172 7401 7413
intro 7414
dne 7415
mp 7274 565 7416
intro 7417
gen 7418
mp 96 565 7419
intro 7420
dne 7421
intro 7422
intro 7423
gen 7424
gen 7425
mp 191 7303 7426
intro 7427
= 11 148
imp 7429 83
all 7430
imp 7431 83
imp 329 7432
all 7433
imp 186 7434
all 7435
imp 91 83
imp 7437 552
all 7438
ind 186
mp 91 565 5734
intro 7441
dne 7442
intro 7443
gen 7444
mp 7439 7440 7445
= 28 246
imp 7447 83
all 7448
imp 7449 83
= 11 223
imp 7451 83
all 7452
imp 7453 83
spec 155 0 565
spec 154 20 7455
spec 5183 0 565
imp 5177 6663
spec 155 20 565
spec 7458 0 7459
mp 110 7460 565
subst 6641 173 8 5870 7461
mp 7274 565 7462
intro 7463
mp 7235 7457 7464
mp 475 7456 7465
subst 7454 173 8 5870 7466
mp 7450 565 7467
intro 7468
gen 7469
mp 176 7304 7470
intro 7471
dne 7472
mp 7432 565 7473
intro 7474
= 11 246
imp 7476 83
all 7477
imp 7478 83
spec 91 9 565
subst 7479 1 0 5799 7480
mp 7432 565 7481
intro 7482
mp 172 7475 7483
intro 7484
dne 7485
intro 7486
gen 7487
intro 7488
gen 7489
mp 7436 7446 7490
mp 187 7428 7491
intro 7492
= 173 1
imp 7494 83
= 9 173
imp 7496 83
all 7497
imp 7498 83
imp 7495 7499
imp 178 7500
all 7501
imp 1710 83
= 1 173
imp 7504 83
all 7505
imp 7506 83
imp 7503 7507
ind 178
mp 1710 565 1716
intro 7510
dne 7511
intro 7512
mp 7508 7509 7513
= 173 173
spec 7497 0 565
refl 173
law 7517
mp 7515 7516 7518
intro 7519
intro 7520
intro 7521
gen 7522
mp 7502 7514 7523
mp 179 7493 7524
intro 7525
mp 166 7286 565
spec 99 0 565
spec 98 8 7528
subst 459 8 0 565 5869
mp 5195 7529 7530
mp 184 7527 7531
mp 7269 7270 7532
intro 7533
intro 7534
gen 7535
gen 7536
mp 170 7526 7537
intro 7538
nz 0
law 7540
+ 8 173
= 7542 1006
= 1437 2
= 9 1
imp 7544 7545
+ 0 148
= 7547 16
= 148 8
imp 7548 7549
all 7550
spec 49 173 565
spec 7551 1 7552
spec 7546 8 7553
+ 20 9
= 7555 0
+ 148 8
= 7557 0
= 0 2185
refl 1006
law 7560
subst 7559 1006 8 1008 7561
subst 7558 8 1006 7562 565
= 0 7557
+ 594 8
= 7565 0
+ 54 21
= 7567 209
spec 5365 0 5366
refl 7357
law 7570
subst 7568 11 16 7569 7571
+ 54 28
= 3029 7573
spec 7359 8 7360
spec 7574 0 7575
subst 7566 7357 4736 7572 7576
= 7557 16
spec 5365 54 5366
s 2185
= 7580 173
refl 6428
law 7582
subst 7581 1006 8 1008 7583
addS 8 1
law 7585
subst 3172 6428 9 7584 7586
subst 3344 3139 9 7587 3346
subst 836 3139 512 7579 7588
refl 10
law 7590
subst 7578 9 512 7589 7591
subst 7558 3020 4736 7577 7592
subst 7564 10 4736 7593 7591
= 1887 7573
+ 101 11
+ 8 102
= 7596 7597
all 7598
spec 37 8 565
spec 7599 54 7600
spec 7595 0 7601
subst 3816 7357 4736 7572 7602
= 7555 28
refl 7542
law 7605
subst 7604 173 209 6439 7606
subst 7556 3388 4736 7603 7607
subst 7556 4736 10 7594 7608
subst 7556 10 1006 7563 7609
mp 7543 7554 7610
mp 7494 7541 7611
mp 83 565 7612
intro 7613
gen 7614
mp 159 565 7615
intro 7616
dne 7617
intro 7618
gen 7619
mp 162 7539 7620
intro 7621
spec 6685 0 565
+ 246 8
= 7624 173
= 0 124
refl 28
law 7627
subst 7626 28 8 565 7628
subst 459 8 28 7629 5869
= 7624 0
+ 54 45
s 28
s 124
= 0 7634
= 7634 0
+ 45 54
+ 8 101
+ 7638 54
= 7639 0
+ 0 594
= 3388 7357
spec 37 0 565
spec 36 54 7643
spec 7642 20 7644
+ 0 1827
+ 8 1812
= 7647 11
= 102 6448
spec 18 20 565
spec 7649 54 7650
refl 7646
law 7652
subst 7648 1827 594 7651 7653
+ 7638 0
= 7655 7597
spec 26 0 565
spec 25 20 7657
spec 7656 54 7658
subst 7640 7646 7641 7654 7659
subst 7640 7641 7632 7645 7660
s 45
= 0 7639
+ 45 1
s 7664
+ 7638 1
s 7666
= 7667 173
add0 45
law 7669
refl 7665
law 7671
subst 7668 7664 45 7670 7672
addS 45 1
law 7674
subst 7640 7665 7662 7673 7675
refl 7637
law 7677
subst 7663 7637 7662 7676 7678
= 7634 173
spec 7649 0 7650
refl 7633
law 7682
subst 7680 28 45 7681 7683
subst 7636 7662 7637 7679 7684
subst 7636 7637 7632 7661 7685
subst 7635 7633 7632 7686 7683
+ 612 8
= 7688 0
+ 54 124
= 7690 209
refl 7573
law 7692
subst 7691 28 45 7681 7693
= 7352 7326
spec 7359 20 7360
spec 7695 0 7696
subst 7689 7573 7632 7694 7697
= 7624 16
= 0 1812
= 7369 173
refl 7580
law 7702
subst 7701 2185 20 2187 7703
addS 20 1
law 7705
subst 2788 7580 148 7704 7706
refl 1827
law 7708
subst 7700 1827 148 7707 7709
subst 1527 1827 594 7651 7710
refl 149
law 7712
subst 7699 148 594 7711 7713
subst 7631 3029 7632 7698 7714
subst 7631 7632 7633 7687 7715
subst 7625 28 8 7630 7716
mp 150 7623 7717
intro 7718
mp 6687 565 7719
intro 7720
gen 7721
mp 96 565 7722
intro 7723
dne 7724
intro 7725
gen 7726
gen 7727
mp 156 7622 7728
intro 7729
* 225 101
+ 7731 0
= 7732 135
imp 7733 83
all 7734
imp 7735 83
* 350 116
+ 7737 0
= 7738 7731
imp 7739 83
all 7740
imp 7741 83
* 8 101
+ 7743 5103
+ 7731 7744
= 7745 135
spec 7740 7744 565
* 20 116
+ 7748 64
+ 7737 7749
= 7750 5356
+ 225 8
= 0 3056
refl 7752
law 7754
subst 7753 7752 116 565 7755
subst 5299 116 7752 7756 6809
* 3056 8
+ 7748 7758
+ 7737 7759
* 3056 0
= 7760 7761
= 0 4000
refl 102
law 7764
subst 7763 102 20 565 7765
subst 305 20 102 7766 5840
= 7760 0
* 101 225
+ 7743 7769
+ 6226 7770
+ 64 7771
* 7752 102
* 3056 4000
= 0 7774
= 7774 0
+ 8 225
* 7777 6448
+ 20 350
+ 8 116
* 7779 7780
= 7781 0
+ 64 7743
+ 6226 7769
+ 7783 7784
* 8 20
+ 7786 7748
* 116 350
+ 6233 7788
+ 7787 7789
= 7790 0
+ 7743 7784
+ 64 7792
+ 7748 7789
+ 7786 7794
+ 7786 0
= 7795 7796
+ 7748 6272
+ 7748 0
+ 6233 7799
= 7798 7800
+ 7769 11
+ 7769 0
+ 8 7803
= 7802 7804
all 7805
spec 37 7743 565
spec 7806 6226 7807
spec 7801 7769 7808
refl 7793
law 7810
subst 7797 7792 7771 7809 7811
+ 7787 0
+ 7786 7799
= 7813 7814
* 20 101
+ 7816 8
+ 7817 0
+ 7816 11
= 7818 7819
all 7820
spec 26 64 565
spec 7821 7743 7822
spec 7815 7784 7823
subst 7791 7793 7772 7812 7824
* 8 6448
* 225 6448
+ 7826 7827
* 20 7780
* 350 7780
+ 7829 7830
= 7831 0
+ 7783 7827
+ 7787 7830
= 7834 7813
= 7830 0
+ 357 7731
+ 5551 7737
= 7838 0
+ 6226 7731
+ 6233 7737
= 7841 6272
spec 6284 101 6285
refl 7840
law 7844
subst 7842 7731 7769 7843 7845
+ 0 7737
= 7838 7847
refl 7837
law 7849
subst 7848 357 6226 6286 7850
subst 7839 7840 7784 7846 7851
* 350 11
+ 5551 355
= 7853 7854
* 1797 11
+ 5577 6274
= 7856 7857
all 7858
spec 74 225 565
spec 7859 0 7860
spec 7855 101 7861
subst 7836 7837 7784 7852 7862
refl 7833
law 7864
subst 7835 7827 7784 7863 7865
+ 0 7830
= 7831 7867
= 7829 0
+ 59 7743
+ 69 7748
+ 0 7748
= 7871 7872
= 70 5351
spec 66 8 565
spec 7874 0 7875
refl 7870
law 7877
subst 7873 59 64 7876 7878
* 101 11
+ 137 292
= 7880 7881
all 7882
spec 74 8 565
spec 7883 0 7884
spec 72 101 7885
subst 7869 7870 7783 7879 7886
refl 7828
law 7888
subst 7868 7826 7783 7887 7889
subst 7832 7833 7785 7866 7890
* 7779 0
+ 70 355
= 7892 7893
* 124 0
+ 292 59
= 7895 7896
all 7897
spec 80 8 565
spec 7898 225 7899
spec 7894 6448 7900
subst 7782 7828 7785 7891 7901
subst 7782 7785 7772 7825 7902
* 7777 102
* 7779 4000
= 7905 7892
refl 7904
law 7907
subst 7906 102 6448 7331 7908
* 0 4000
= 7774 7910
spec 4573 8 4574
refl 7773
law 7913
subst 7911 7752 7777 7912 7914
subst 7776 7904 7778 7909 7915
subst 7776 7778 7772 7903 7916
subst 7775 7773 7772 7917 7914
+ 6226 7743
+ 64 7919
+ 7769 7920
+ 6233 7748
+ 7786 7922
+ 7788 7923
= 7924 0
+ 7769 7919
+ 64 7926
+ 7788 7922
+ 7786 7928
= 7929 7796
= 7928 0
+ 7769 7743
+ 6226 7932
+ 7788 7748
+ 6233 7934
= 7935 6272
+ 7788 0
+ 0 7788
= 7937 7938
spec 18 7769 565
spec 7939 7743 7940
refl 7933
law 7942
subst 7936 7932 7770 7941 7943
+ 7788 6272
+ 6233 7937
= 7945 7946
* 225 1797
+ 7948 11
+ 7948 0
+ 8 7950
= 7949 7951
all 7952
spec 37 7769 565
spec 7953 6226 7954
spec 7947 7743 7955
subst 7931 7933 7771 7944 7956
refl 7927
law 7958
subst 7930 7926 7771 7957 7959
+ 7788 7796
+ 7786 7937
= 7961 7962
spec 7953 64 7954
spec 7963 7919 7964
subst 7925 7927 7772 7960 7965
* 7752 0
+ 7743 7967
+ 7769 7968
+ 7788 7759
= 7970 7937
= 7759 0
+ 64 6226
+ 7743 7973
+ 7786 6233
+ 7748 7975
= 7976 0
+ 7743 6226
+ 64 7978
+ 7748 6233
+ 7786 7980
= 7981 7796
= 7799 7872
spec 18 7743 565
spec 7983 6226 7984
refl 7979
law 7986
subst 7982 7978 7919 7985 7987
+ 7748 7796
= 7989 7814
spec 7806 64 7807
spec 7990 6226 7991
subst 7977 7979 7920 7988 7992
= 7759 7799
= 7758 0
* 7777 0
* 7779 8
= 7997 0
+ 59 357
+ 69 5551
= 8000 0
+ 64 357
+ 7786 5551
= 8003 7796
refl 8002
law 8005
subst 8004 357 6226 6286 8006
+ 0 5551
= 8000 8008
refl 7999
law 8010
subst 8009 59 64 7876 8011
subst 8001 8002 7973 8007 8012
spec 7894 0 7900
subst 7998 7999 7973 8013 8014
= 7758 64
refl 7967
law 8017
subst 8016 7752 7777 7912 8018
subst 7995 7996 7973 8015 8019
refl 7968
law 8021
subst 7994 7967 7973 8020 8022
subst 7972 7974 7920 7993 8023
refl 7969
law 8025
subst 7971 7968 7920 8024 8026
+ 0 7759
= 7760 8028
+ 7731 7968
refl 8030
law 8031
subst 8029 7731 7769 7843 8032
subst 7768 7969 7921 8027 8033
subst 7768 7921 7772 7966 8034
subst 7768 7772 7773 7918 8035
subst 7762 102 20 7767 8036
subst 7751 7752 116 7757 8037
mp 7746 7747 8038
intro 8039
mp 7742 565 8040
intro 8041
gen 8042
mp 105 565 8043
intro 8044
dne 8045
mp 7736 565 8046
intro 8047
gen 8048
mp 120 565 8049
intro 8050
dne 8051
intro 8052
intro 8053
gen 8054
gen 8055
gen 8056
gen 8057
mp 147 7730 8058
intro 8059
+ 225 101
+ 8061 0
= 8062 122
imp 8063 83
all 8064
imp 8065 83
+ 350 116
+ 8067 0
= 8068 8061
imp 8069 83
all 8070
imp 8071 83
+ 8061 11
= 8073 122
spec 8070 11 565
+ 8067 21
= 8076 6448
= 8076 3057
= 8076 0
+ 101 225
+ 8 8080
+ 0 8081
+ 7752 102
+ 3056 4000
= 0 8084
= 8084 0
+ 7777 6448
+ 7779 7780
= 8088 0
+ 0 8080
+ 8 8090
spec 7599 0 7600
spec 35 8080 8092
+ 225 6448
+ 8 8094
+ 350 7780
+ 20 8096
= 8097 28
= 8096 0
+ 0 8061
+ 8 8067
= 8101 11
spec 4573 101 4574
refl 8100
law 8104
subst 8102 8061 8080 8103 8105
+ 1797 11
+ 8 1798
= 8107 8108
all 8109
spec 37 225 565
spec 8110 0 8111
spec 6353 101 8112
subst 8099 8100 8090 8106 8113
refl 8095
law 8115
subst 8098 8094 8090 8114 8116
+ 7779 0
+ 20 1786
= 8118 8119
+ 124 0
= 8121 7596
all 8122
spec 26 8 565
spec 8123 225 8124
spec 8120 6448 8125
subst 8089 8095 8091 8117 8126
subst 8089 8091 8082 8093 8127
+ 7777 102
+ 7779 4000
= 8130 8118
refl 8129
law 8132
subst 8131 102 6448 7331 8133
+ 0 4000
= 8084 8135
refl 8083
law 8137
subst 8136 7752 7777 7912 8138
subst 8086 8129 8087 8134 8139
subst 8086 8087 8082 8128 8140
subst 8085 8083 8082 8141 8138
+ 8080 16
+ 116 350
+ 8144 1829
= 8145 0
+ 0 7777
+ 101 8147
+ 8 7779
+ 116 8149
= 8150 0
+ 101 7777
+ 0 8152
+ 116 7779
+ 8 8154
= 8155 11
+ 116 28
+ 20 117
= 8157 8158
spec 7341 8 7342
spec 8159 225 8160
refl 8153
law 8162
subst 8156 8152 8081 8161 8163
+ 116 11
+ 8 117
= 8165 8166
spec 7341 0 7342
spec 8167 7777 8168
subst 8151 8153 8082 8164 8169
+ 225 16
+ 101 8171
+ 350 1829
+ 116 8173
= 8174 117
= 8173 0
+ 0 7752
+ 8 3056
= 8178 11
refl 8177
law 8180
subst 8179 7752 7777 7912 8181
spec 6353 8 8112
subst 8176 8177 8147 8182 8183
refl 8172
law 8185
subst 8175 8171 8147 8184 8186
+ 8144 0
+ 116 1786
= 8188 8189
+ 7752 0
= 8191 7338
all 8192
spec 26 101 565
spec 8193 225 8194
spec 8190 16 8195
subst 8146 8172 8148 8187 8196
subst 8146 8148 8082 8170 8197
+ 8080 11
+ 8144 21
= 8200 8188
refl 8199
law 8202
subst 8201 11 16 7569 8203
+ 0 21
= 8076 8205
refl 8073
law 8207
subst 8206 8061 8080 8103 8208
subst 8079 8199 8143 8204 8209
subst 8079 8143 8082 8198 8210
subst 8079 8082 8083 8142 8211
subst 8078 102 20 7767 8212
subst 8077 7752 116 7757 8213
mp 8074 8075 8214
intro 8215
mp 8072 565 8216
intro 8217
gen 8218
mp 105 565 8219
intro 8220
dne 8221
mp 8066 565 8222
intro 8223
gen 8224
mp 120 565 8225
intro 8226
dne 8227
intro 8228
intro 8229
gen 8230
gen 8231
gen 8232
gen 8233
mp 134 8060 8234
intro 8235
= 8165 20
spec 3041 11 565
+ 225 21
= 8239 0
= 8239 16
= 0 2165
refl 4000
law 8243
subst 8242 4000 101 565 8244
refl 101
law 8246
subst 5265 101 4000 8245 8247
+ 0 7780
+ 4000 0
+ 2165 8
= 0 8251
= 8251 0
+ 7780 0
+ 20 225
+ 8255 8
= 8256 0
+ 8 6377
spec 35 116 8092
+ 20 7752
= 8260 28
spec 6253 0 6254
refl 8166
law 8263
subst 8261 117 6377 8262 8264
+ 8255 0
+ 20 558
= 8266 8267
spec 8123 116 8124
spec 8268 0 8269
subst 8257 8166 8258 8265 8270
subst 8257 8258 8249 8259 8271
= 8251 16
spec 6253 8 6254
refl 8250
law 8275
subst 8273 4000 7780 8274 8276
subst 8253 8254 8249 8272 8277
subst 8252 8250 8249 8278 8276
+ 116 16
+ 225 1829
= 8281 0
+ 8 2165
= 8283 11
refl 8135
law 8285
subst 8284 4000 7780 8274 8286
spec 6354 0 6355
spec 7340 8 8288
subst 8282 8135 8249 8287 8289
= 8239 558
refl 8165
law 8292
subst 8291 11 16 7569 8293
subst 8240 8280 8249 8290 8294
subst 8240 8249 8250 8279 8295
subst 8241 4000 101 8248 8296
subst 8240 102 20 7767 8297
mp 8237 8238 8298
intro 8299
mp 3043 565 8300
intro 8301
gen 8302
mp 105 565 8303
intro 8304
dne 8305
mp 3028 565 8306
intro 8307
gen 8308
mp 105 565 8309
intro 8310
dne 8311
intro 8312
intro 8313
gen 8314
gen 8315
gen 8316
mp 115 8236 8317
intro 8318
= 1006 0
spec 95 1 565
= 2185 0
subst 8322 8 0 565 1008
mp 8320 8321 8323
intro 8324
intro 8325
gen 8326
gen 8327
mp 100 8319 8328
intro 8329
spec 89 0 565
mp 6 8331 5458
intro 8332
gen 8333
mp 92 8330 8334
intro 8335
spec 84 1 565
mp 3 8337 1119
intro 8338
gen 8339
mp 87 8336 8340
intro 8341
* 333 8
= 8343 0
* 0 21
* 8 333
= 8346 0
+ 5351 64
+ 7743 7786
= 8349 0
+ 70 64
+ 137 7786
= 8352 5219
spec 66 0 565
spec 65 8 8354
refl 8351
law 8356
subst 8353 64 59 8355 8357
+ 0 7786
= 8349 8359
spec 65 20 8354
refl 8348
law 8362
subst 8360 5351 70 8361 8363
subst 8350 8351 77 8358 8364
* 8 102
+ 7743 59
= 8366 8367
spec 74 0 565
spec 73 20 8369
spec 8368 8 8370
subst 8347 8348 77 8365 8371
* 333 0
* 0 333
= 8373 8374
spec 66 21 565
spec 8375 0 8376
subst 8344 8345 77 8372 8377
gen 8378
gen 8379
gen 8380
mp 81 8342 8381
intro 8382
* 20 7542
* 20 173
+ 69 8385
= 8384 8386
imp 72 8387
all 8388
* 8 2
+ 59 5138
= 8390 8391
ind 72
* 20 1006
= 8394 0
= 69 0
+ 59 1
+ 69 1
= 8398 394
= 0 5142
refl 5138
law 8401
subst 8400 5138 1 5147 8402
refl 8397
law 8404
subst 8399 1 5138 8403 8405
= 0 8398
add0 59
law 8408
subst 8407 8397 59 8409 8405
subst 8396 8397 8391 8406 8410
= 8394 70
refl 8390
law 8413
subst 8412 2 0 1119 8414
subst 8395 59 8391 8411 8415
mp 8392 8393 8416
* 101 7555
= 8418 0
* 20 12
s 21
* 101 8421
= 8422 0
+ 68 20
* 101 21
+ 8425 101
= 8426 0
+ 71 20
+ 414 137
+ 8429 101
= 8430 0
+ 70 20
+ 69 8432
+ 137 101
+ 414 8434
= 8435 415
* 101 9
= 0 8437
mulS 20 0
law 8439
refl 8385
law 8441
subst 8438 8385 8432 8440 8442
refl 8433
law 8444
subst 8436 8432 8385 8443 8445
+ 8429 0
+ 414 5219
= 8447 8448
+ 5517 0
+ 252 11
= 8450 8451
all 8452
spec 26 69 565
spec 8453 70 8454
spec 8449 20 8455
subst 8431 8433 8386 8446 8456
= 8426 6448
refl 8424
law 8459
subst 8458 68 71 565 8460
subst 8427 8428 8386 8457 8461
mulS 20 11
law 8463
subst 8423 8424 8386 8462 8464
= 8418 292
addS 8 0
law 8467
refl 8384
law 8469
subst 8466 7542 12 8468 8470
subst 8419 8420 8386 8465 8471
intro 8472
gen 8473
mp 8389 8417 8474
gen 8475
gen 8476
mp 75 8383 8477
intro 8478
* 8 173
* 173 8
= 8480 8481
imp 65 8482
all 8483
= 4570 51
ind 65
= 5138 0
= 0 663
refl 51
law 8489
subst 8488 51 1 1020 8490
mul0 0
law 8492
subst 8487 1 51 8491 8493
mp 8485 8486 8494
* 20 9
= 8496 0
+ 59 8
+ 69 20
= 8499 0
+ 64 8
* 9 20
= 0 8502
spec 62 0 565
spec 61 8 8504
refl 8481
law 8506
subst 8503 8481 8501 8505 8507
= 8499 45
refl 8498
law 8510
subst 8509 59 64 565 8511
subst 8500 8501 8481 8508 8512
mulS 8 0
law 8514
subst 8497 8498 8481 8513 8515
intro 8516
gen 8517
mp 8484 8495 8518
gen 8519
mp 67 8479 8520
intro 8521
* 9 173
+ 8480 173
= 8523 8524
imp 61 8525
all 8526
+ 4570 1
= 6010 8528
ind 61
= 6014 0
= 0 5139
add0 4570
law 8533
refl 8528
law 8535
subst 8532 8528 4570 8534 8536
= 0 5138
refl 4570
law 8539
subst 8538 4570 1 8493 8540
subst 1705 4570 8528 8537 8541
subst 8531 1 8528 8542 6018
mp 8529 8530 8543
* 148 9
= 8545 0
+ 6700 148
= 8547 0
+ 60 9
+ 69 8
+ 8550 148
= 8551 0
+ 60 8
s 8553
+ 8550 20
s 8555
= 8556 0
+ 8498 0
s 8558
+ 8499 8
s 8560
= 8561 0
+ 8498 173
+ 8499 9
= 8564 1437
= 0 8496
refl 8480
law 8567
subst 8566 8480 8498 8515 8568
refl 8563
law 8570
subst 8565 8498 8480 8569 8571
= 0 8564
addS 8498 0
law 8574
subst 8573 8563 8559 8575 8571
subst 8562 8563 8524 8572 8576
= 8556 173
+ 8550 0
+ 394 8
= 8579 8580
+ 5449 0
+ 415 8
= 8582 8583
all 8584
spec 32 59 565
spec 8585 0 8586
spec 8581 8 8587
refl 8554
law 8589
subst 8578 8553 8558 8588 8590
subst 8557 8559 8524 8577 8591
addS 60 8
law 8593
subst 8552 8554 8524 8592 8594
= 8547 7547
subst 8596 58 60 565 6154
subst 8548 8549 8524 8595 8597
mulS 9 0
law 8599
subst 8546 6152 8524 8598 8600
intro 8601
gen 8602
mp 8527 8544 8603
gen 8604
mp 63 8522 8605
intro 8606
* 54 173
= 8608 173
imp 56 8609
all 8610
* 54 1
= 8612 1
ind 56
mul0 54
law 8615
mp 8613 8614 8616
* 54 9
= 8618 0
= 661 0
s 921
s 854
= 8622 0
s 55
s 655
= 8625 173
refl 8624
law 8627
subst 8626 55 0 565 8628
= 8622 173
add0 55
law 8631
refl 8621
law 8633
subst 8630 921 55 8632 8634
subst 8623 8624 173 8629 8635
addS 55 1
law 8637
subst 8620 8621 173 8636 8638
mulS 54 0
law 8640
subst 8619 759 173 8639 8641
intro 8642
gen 8643
mp 8611 8617 8644
mp 57 8607 8645
intro 8646
* 1 173
= 8648 1
imp 52 8649
all 8650
* 1 1
= 8652 1
ind 52
mul0 1
law 8655
mp 8653 8654 8656
* 1 9
= 8658 0
= 1033 0
add0 51
law 8661
subst 8660 51 1 565 8662
mulS 1 0
law 8664
subst 8659 1078 1 8663 8665
intro 8666
gen 8667
mp 8651 8657 8668
mp 53 8647 8669
intro 8670
= 102 28
imp 8672 571
= 117 11
imp 8674 2159
all 8675
spec 43 20 565
spec 8676 8 8677
spec 8673 0 8678
= 124 0
= 7638 0
subst 8681 16 11 5189 565
subst 8680 45 11 8682 7681
mp 39 8679 8683
intro 8684
gen 8685
gen 8686
gen 8687
mp 50 8671 8688
intro 8689
+ 20 173
= 8691 7542
imp 8692 40
imp 41 8693
all 8694
= 1006 2
imp 8696 93
ind 41
subst 8322 2 0 1119 565
subst 269 1006 0 8699 7562
intro 8700
mp 8697 8698 8701
= 7633 12
inj 28 11
law 8704
+ 101 9
= 8706 0
subst 8707 7542 12 8468 565
= 0 8706
addS 20 0
law 8710
refl 8691
law 8712
subst 8709 8691 7633 8711 8713
subst 7636 8691 12 8708 8714
mp 8703 8705 8715
mp 39 565 8716
intro 8717
intro 8718
gen 8719
mp 8695 8702 8720
gen 8721
gen 8722
mp 44 8690 8723
intro 8724
+ 101 21
= 8726 0
+ 333 8
= 8728 0
+ 1829 0
+ 1850 0
+ 20 102
= 8731 8732
spec 8123 20 8124
spec 8733 0 8734
= 8728 16
spec 7649 8 7650
refl 22
law 8738
subst 8736 21 1829 8737 8739
subst 8729 8730 34 8735 8740
= 0 8728
+ 101 28
= 1743 8743
= 8250 8165
all 8745
spec 26 20 565
spec 8746 8 8747
spec 8744 0 8748
subst 8742 22 23 8749 8739
subst 8727 22 34 8741 8750
gen 8751
gen 8752
gen 8753
mp 38 8725 8754
intro 8755
+ 20 16
+ 124 20
= 0 8758
spec 8746 0 8747
spec 8122 8 8760
refl 29
law 8762
subst 8759 29 8757 8761 8763
= 8726 102
refl 23
law 8766
subst 8765 11 16 7569 8767
subst 8727 8757 29 8764 8768
subst 8729 23 29 8769 8749
gen 8770
gen 8771
gen 8772
mp 33 8756 8773
intro 8774
+ 21 173
+ 20 7542
= 8776 8777
imp 24 8778
all 8779
+ 11 1
+ 8 2
= 8781 8782
ind 24
+ 21 1
= 8785 0
= 21 28
= 0 1006
refl 2
law 8789
subst 8788 2 0 1119 8790
refl 11
law 8792
subst 8787 0 2 8791 8793
add0 11
law 8795
subst 8786 11 8782 8794 8796
mp 8783 8784 8797
+ 333 9
= 8799 0
s 22
s 8728
= 8802 0
s 23
s 8726
= 8805 0
+ 20 12
+ 101 8421
= 8808 102
= 0 7555
subst 8810 7542 12 8468 7606
refl 8807
law 8812
subst 8809 12 7542 8811 8813
= 0 8808
addS 20 11
law 8816
subst 8815 8807 8804 8817 8813
subst 8806 8807 8777 8814 8818
= 8802 173
refl 8801
law 8821
subst 8820 22 23 565 8822
subst 8803 8804 8777 8819 8823
addS 21 0
law 8825
subst 8800 8801 8777 8824 8826
intro 8827
gen 8828
mp 8780 8798 8829
gen 8830
gen 8831
mp 27 8775 8832
intro 8833
+ 173 8
= 7542 8835
imp 17 8836
all 8837
= 2 5
ind 17
= 0 1000
refl 5
law 8842
subst 8841 5 0 5458 8843
subst 8320 0 5 8844 1119
mp 8839 8840 8845
= 8421 0
s 16
+ 9 20
= 0 8849
spec 14 0 565
spec 13 8 8851
refl 8835
law 8853
subst 8850 8835 8848 8852 8854
= 8421 173
refl 12
law 8857
subst 8856 11 16 565 8858
subst 8847 8848 8835 8855 8859
subst 7556 12 8835 8860 8468
intro 8861
gen 8862
mp 8838 8846 8863
gen 8864
mp 19 8834 8865
intro 8866
s 7542
= 645 8868
imp 13 8869
all 8870
+ 173 1
= 8872 6427
ind 13
+ 9 1
= 8875 0
subst 7496 0 2 8791 7518
add0 173
law 8878
subst 8876 173 6427 8877 8879
mp 8873 8874 8880
s 10
s 7557
= 8883 0
s 12
s 8421
= 8886 173
refl 8885
law 8888
subst 8887 12 7542 8811 8889
= 8883 173
refl 8882
law 8892
subst 8891 10 12 565 8893
subst 8884 8885 8868 8890 8894
addS 9 0
law 8896
subst 660 8882 8868 8895 8897
intro 8898
gen 8899
mp 8871 8881 8900
gen 8901
mp 15 8867 8902
intro 8903
+ 1 173
= 8905 173
imp 6 8906
all 8907
ind 6
mp 860 8909 1125
+ 1 9
= 8911 0
= 1387 173
refl 1438
law 8914
subst 8913 5 0 565 8915
addS 1 0
law 8917
subst 8912 1438 173 8916 8918
intro 8919
gen 8920
mp 8908 8910 8921
mp 7 8904 8922
intro 8923
gen 1119
mp 4 8924 8925"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) * n6) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n2) → False)) → False) → (((Nat.succ 0) + n4) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = 0) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = 0)) → ((((∀ n6 : Nat, (((0 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n2 = n3) → False) → (((((∀ n6 : Nat, (((n1 + n6) = n4) → False)) → False) → ((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = n2) → False)) → False)) → ((((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n1 + n6) = n4) → False)) → False)) → False)) → False))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (n0 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) * n6) + n3) = 0))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n2)) → (((Nat.succ 0) + n4) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = 0)) → (((n0 + (Nat.succ 0)) + n5) = 0)) ∧ ((∃ n6 : Nat, ((0 + n6) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (n0 + (Nat.succ 0)))) → (((n2 = n3) → False) → (((∃ n6 : Nat, ((n1 + n6) = n4)) → (∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = n2))) ∧ ((∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = n2)) → (∃ n6 : Nat, ((n1 + n6) = n4)))))))))))))))) :=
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
