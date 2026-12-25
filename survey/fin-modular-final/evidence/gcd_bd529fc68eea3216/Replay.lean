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
  peanis_table% "v n6
z
s 1
+ 0 2
= 3 1
v n3
v n5
= 5 6
imp 4 7
v n0
+ 2 9
v n7
+ 11 2
= 10 12
bot
imp 13 14
all 15
imp 16 14
v n4
s 18
+ 19 9
= 20 12
imp 21 14
all 22
imp 23 14
* 12 9
+ 25 18
= 26 0
imp 27 14
all 28
imp 29 14
imp 30 14
imp 24 31
imp 32 14
imp 17 33
imp 34 14
imp 8 35
imp 36 14
v n2
= 38 18
imp 4 39
s 5
+ 41 9
= 42 12
imp 43 14
all 44
imp 45 14
+ 25 5
= 47 6
imp 48 14
all 49
imp 50 14
imp 51 14
imp 46 52
imp 53 14
imp 17 54
imp 55 14
imp 40 56
imp 57 14
+ 12 9
= 59 0
imp 60 14
all 61
imp 62 14
v n1
+ 3 64
= 65 6
imp 63 66
+ 0 9
= 68 12
imp 69 14
all 70
imp 71 14
= 64 1
imp 72 73
imp 74 14
imp 67 75
imp 76 14
= 59 6
imp 78 14
all 79
imp 80 14
+ 3 9
= 82 18
imp 81 83
+ 6 9
= 85 12
imp 86 14
all 87
imp 88 14
= 9 1
imp 89 90
imp 91 14
imp 84 92
imp 93 14
= 85 11
imp 95 14
all 96
imp 97 14
= 68 6
imp 99 14
all 100
imp 101 14
+ 18 9
= 103 5
imp 104 14
all 105
imp 106 14
imp 102 107
imp 98 108
imp 94 109
imp 77 110
imp 58 111
imp 37 112
all 113
all 114
all 115
all 116
all 117
all 118
all 119"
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
v n7
+ 519 57
= 221 520
imp 521 95
all 522
imp 523 95
= 236 520
imp 525 95
all 526
imp 527 95
imp 524 528
= 259 520
imp 530 95
all 531
imp 532 95
imp 524 533
+ 520 0
= 535 362
imp 536 95
all 537
imp 538 95
+ 362 57
+ 540 8
= 541 237
imp 539 542
+ 362 0
= 544 520
imp 545 95
all 546
imp 547 95
imp 548 444
= 535 237
imp 550 95
all 551
imp 552 95
+ 540 0
= 554 128
imp 553 555
+ 237 0
= 557 520
imp 558 95
all 559
imp 560 95
imp 561 183
s 362
+ 563 0
+ 520 520
= 564 565
imp 566 95
all 567
imp 568 95
imp 569 280
imp 539 570
+ 238 0
= 572 565
imp 573 95
all 574
imp 575 95
imp 576 281
imp 553 577
= 129 362
imp 579 95
all 580
imp 581 95
= 114 237
imp 583 95
all 584
imp 585 95
= 28 362
imp 587 95
all 588
imp 589 95
= 11 237
imp 591 95
all 592
imp 593 95
= 564 520
imp 595 95
all 596
imp 597 95
= 113 237
imp 598 599
= 572 520
imp 601 95
all 602
imp 603 95
= 20 128
imp 604 605
= 544 237
imp 607 95
all 608
imp 609 95
+ 519 0
= 611 362
imp 612 95
all 613
imp 614 95
= 557 519
imp 616 95
all 617
imp 618 95
= 0 237
= 557 8
imp 621 95
all 622
imp 623 95
imp 620 624
imp 619 625
imp 615 626
v n8
+ 628 0
= 629 519
imp 630 95
all 631
imp 632 95
= 28 628
imp 634 95
all 635
imp 636 95
= 0 362
imp 638 109
imp 637 639
imp 633 640
all 641
v n9
+ 643 0
= 644 113
imp 645 95
all 646
imp 647 95
= 28 643
imp 649 95
all 650
imp 651 95
imp 494 109
imp 652 653
imp 648 654
all 655
all 656
= 28 128
imp 658 95
all 659
imp 660 95
imp 661 653
imp 133 662
all 663
all 664
all 665
imp 231 95
hyp
spec 343 0 668
spec 342 8 669
+ 113 128
+ 671 8
+ 672 20
s 673
+ 674 0
= 675 673
imp 676 95
all 677
imp 678 95
+ 20 113
+ 680 0
+ 681 8
spec 173 682 668
+ 134 113
+ 684 9
+ 685 0
= 686 673
imp 687 95
all 688
imp 689 95
= 675 685
imp 691 95
all 692
imp 693 95
+ 128 237
+ 695 20
+ 696 113
s 697
+ 698 0
+ 237 113
+ 700 128
+ 701 160
= 699 702
imp 703 95
all 704
imp 705 95
+ 702 0
= 707 8
imp 708 95
all 709
imp 710 95
= 699 8
imp 712 95
all 713
imp 714 95
imp 711 715
imp 706 716
+ 237 362
+ 718 113
+ 719 128
s 720
+ 721 0
= 722 20
imp 723 95
all 724
imp 725 95
= 722 8
imp 727 95
all 728
imp 729 95
imp 109 730
imp 726 731
all 732
+ 136 20
+ 734 185
s 682
spec 126 736 668
spec 733 735 737
spec 717 682 738
+ 736 1
= 740 735
spec 692 1 668
+ 674 1
= 743 0
* 57 8
* 57 20
* 57 113
+ 747 57
+ 746 748
+ 745 749
+ 61 750
= 0 685
= 685 0
+ 747 1
+ 746 754
+ 745 755
+ 54 756
* 1 8
* 1 113
+ 759 57
+ 355 760
+ 758 761
+ 61 762
+ 757 763
+ 756 762
= 765 750
+ 1 57
= 767 57
* 57 128
+ 769 1
+ 747 770
+ 746 771
* 1 128
+ 773 57
+ 759 774
+ 355 775
+ 772 776
+ 769 57
+ 747 778
+ 746 779
= 777 780
+ 54 772
+ 61 776
+ 782 783
+ 61 780
= 784 785
imp 781 786
imp 768 787
* 57 237
+ 789 1
+ 769 790
+ 747 791
* 1 237
+ 793 57
+ 773 794
+ 759 795
+ 792 796
= 797 8
+ 54 792
+ 61 796
+ 799 800
+ 61 8
= 801 802
imp 798 803
imp 768 804
all 805
= 767 20
* 57 362
+ 808 1
+ 789 809
+ 769 810
* 1 362
+ 812 57
+ 793 813
+ 773 814
+ 811 815
= 816 8
+ 54 811
+ 61 815
+ 818 819
= 820 372
imp 817 821
imp 807 822
all 823
all 824
* 57 519
+ 826 1
+ 808 827
+ 789 828
+ 829 113
= 830 8
+ 54 829
+ 61 113
+ 832 833
= 834 372
imp 831 835
imp 807 836
all 837
all 838
all 839
+ 54 128
+ 841 833
= 842 372
imp 366 843
imp 807 844
all 845
all 846
all 847
all 848
+ 1 237
= 850 20
+ 841 370
= 852 372
imp 366 853
imp 851 854
all 855
all 856
all 857
all 858
all 859
spec 381 1 668
spec 860 57 861
spec 849 756 862
spec 840 762 863
spec 825 57 864
spec 806 750 865
spec 788 0 866
spec 6 57 668
mp 768 867 868
+ 755 761
= 870 749
+ 57 1
= 872 57
+ 771 775
= 874 779
+ 61 771
+ 54 775
+ 876 877
+ 61 779
= 878 879
imp 875 880
imp 873 881
+ 791 795
= 883 8
+ 61 791
+ 54 795
+ 885 886
= 887 802
imp 884 888
imp 873 889
all 890
= 872 20
+ 810 814
= 893 8
+ 61 810
+ 54 814
+ 895 896
= 897 372
imp 894 898
imp 892 899
all 900
all 901
+ 828 113
= 903 8
+ 61 828
+ 54 113
+ 905 906
= 907 372
imp 904 908
imp 892 909
all 910
all 911
all 912
+ 61 128
+ 914 906
= 915 372
imp 366 916
imp 892 917
all 918
all 919
all 920
all 921
+ 57 237
= 923 20
+ 914 370
= 925 372
imp 366 926
imp 924 927
all 928
all 929
all 930
all 931
all 932
spec 381 57 668
spec 933 1 934
spec 922 755 935
spec 913 761 936
spec 902 57 937
spec 891 749 938
spec 882 8 939
spec 3 57 668
mp 873 940 941
+ 754 760
= 943 748
+ 770 774
= 945 778
+ 61 770
+ 54 774
+ 947 948
+ 61 778
= 949 950
imp 946 951
imp 873 952
+ 790 794
= 954 8
+ 61 790
+ 54 794
+ 956 957
= 958 802
imp 955 959
imp 873 960
all 961
+ 809 813
= 963 8
+ 61 809
+ 54 813
+ 965 966
= 967 372
imp 964 968
imp 892 969
all 970
all 971
+ 827 113
= 973 8
+ 61 827
+ 975 906
= 976 372
imp 974 977
imp 892 978
all 979
all 980
all 981
spec 922 754 935
spec 982 760 983
spec 972 57 984
spec 962 748 985
spec 953 20 986
mp 873 987 941
+ 61 1
+ 54 57
+ 989 990
+ 61 57
= 991 992
imp 768 993
imp 873 994
= 767 8
= 991 802
imp 996 997
imp 873 998
all 999
= 991 372
imp 996 1001
imp 892 1002
all 1003
all 1004
+ 1 113
= 1006 8
+ 989 906
= 1008 372
imp 1007 1009
imp 892 1010
all 1011
all 1012
all 1013
spec 922 1 935
spec 1014 57 1015
spec 1005 57 1016
spec 1000 57 1017
spec 995 113 1018
mp 873 1019 941
mp 768 1020 868
mp 944 988 1021
mp 871 942 1022
mp 766 869 1023
= 185 763
= 734 757
+ 758 772
= 684 1027
= 9 0
+ 1027 0
= 685 1030
imp 1029 1031
imp 1028 1032
= 701 8
= 160 0
= 702 11
imp 1035 1036
imp 1034 1037
all 1038
+ 362 128
+ 1040 237
= 1041 8
+ 1041 20
= 1043 11
imp 281 1044
imp 1042 1045
all 1046
all 1047
spec 351 734 668
spec 1048 185 1049
spec 1039 757 1050
spec 1033 763 1051
= 684 0
+ 355 754
+ 745 1054
+ 54 1055
+ 759 1
+ 746 1057
+ 758 1058
+ 54 1059
+ 1056 1060
+ 1055 1059
= 1062 756
+ 1 1
= 1064 1
+ 759 770
+ 746 1066
+ 773 1
+ 747 1068
+ 355 1069
+ 1067 1070
= 1071 772
+ 54 1067
+ 54 1070
+ 1073 1074
= 1075 782
imp 1072 1076
imp 1065 1077
+ 773 790
+ 747 1079
+ 793 1
+ 769 1081
+ 759 1082
+ 1080 1083
= 1084 8
+ 54 1080
+ 54 1083
+ 1086 1087
+ 54 8
= 1088 1089
imp 1085 1090
imp 1065 1091
all 1092
= 1064 20
+ 793 809
+ 769 1095
+ 812 1
+ 789 1097
+ 773 1098
+ 1096 1099
= 1100 8
+ 54 1096
+ 54 1099
+ 1102 1103
= 1104 372
imp 1101 1105
imp 1094 1106
all 1107
all 1108
+ 812 827
+ 789 1110
+ 1111 113
= 1112 8
+ 54 1111
+ 1114 906
= 1115 372
imp 1113 1116
imp 1094 1117
all 1118
all 1119
all 1120
+ 841 906
= 1122 372
imp 366 1123
imp 1094 1124
all 1125
all 1126
all 1127
all 1128
spec 860 1 861
spec 1129 1055 1130
spec 1121 1059 1131
spec 1109 1 1132
spec 1093 756 1133
spec 1078 0 1134
spec 3 1 668
mp 1065 1135 1136
+ 1054 1058
= 1138 755
+ 1066 1069
= 1140 771
+ 61 1066
+ 54 1069
+ 1142 1143
= 1144 876
imp 1141 1145
imp 873 1146
+ 1079 1082
= 1148 8
+ 61 1079
+ 54 1082
+ 1150 1151
= 1152 802
imp 1149 1153
imp 873 1154
all 1155
+ 1095 1098
= 1157 8
+ 61 1095
+ 54 1098
+ 1159 1160
= 1161 372
imp 1158 1162
imp 892 1163
all 1164
all 1165
+ 1110 113
= 1167 8
+ 61 1110
+ 1169 906
= 1170 372
imp 1168 1171
imp 892 1172
all 1173
all 1174
all 1175
spec 922 1054 935
spec 1176 1058 1177
spec 1166 57 1178
spec 1156 755 1179
spec 1147 8 1180
mp 873 1181 941
+ 754 1057
= 1183 754
+ 770 1068
= 1185 770
+ 54 770
+ 61 1068
+ 1187 1188
= 1189 947
imp 1186 1190
imp 768 1191
+ 790 1081
= 1193 8
+ 54 790
+ 61 1081
+ 1195 1196
= 1197 802
imp 1194 1198
imp 768 1199
all 1200
+ 809 1097
= 1202 8
+ 54 809
+ 61 1097
+ 1204 1205
= 1206 372
imp 1203 1207
imp 807 1208
all 1209
all 1210
+ 54 827
+ 1212 833
= 1213 372
imp 974 1214
imp 807 1215
all 1216
all 1217
all 1218
spec 849 754 862
spec 1219 1057 1220
spec 1211 57 1221
spec 1201 754 1222
spec 1192 20 1223
mp 768 1224 868
+ 54 1
+ 989 1226
= 1227 989
imp 1065 1228
imp 873 1229
= 1064 8
= 1227 802
imp 1231 1232
imp 873 1233
all 1234
= 1227 372
imp 1231 1236
imp 892 1237
all 1238
all 1239
spec 1014 1 1015
spec 1240 57 1241
spec 1235 1 1242
spec 1230 113 1243
mp 873 1244 941
mp 1065 1245 1136
mp 1184 1225 1246
mp 1139 1182 1247
mp 1063 1137 1248
= 20 1060
= 136 1056
+ 758 1067
= 134 1252
= 113 0
+ 1252 0
= 684 1255
imp 1254 1256
imp 1253 1257
= 700 8
= 128 0
= 701 11
imp 1260 1261
imp 1259 1262
all 1263
= 1040 8
+ 1040 20
= 1266 11
imp 281 1267
imp 1265 1268
all 1269
all 1270
spec 351 136 668
spec 1271 20 1272
spec 1264 1056 1273
spec 1258 1060 1274
= 134 0
+ 758 1054
+ 54 1277
+ 355 1057
+ 745 1279
+ 54 1280
+ 1278 1281
+ 1277 1280
= 1283 1055
+ 355 1066
+ 759 1068
+ 746 1286
+ 1285 1287
= 1288 1067
+ 54 1285
+ 54 1287
+ 1290 1291
= 1292 1073
imp 1289 1293
imp 1065 1294
+ 759 1079
+ 773 1081
+ 747 1297
+ 1296 1298
= 1299 8
+ 54 1296
+ 54 1298
+ 1301 1302
= 1303 1089
imp 1300 1304
imp 1065 1305
all 1306
+ 773 1095
+ 793 1097
+ 769 1309
+ 1308 1310
= 1311 8
+ 54 1308
+ 54 1310
+ 1313 1314
= 1315 372
imp 1312 1316
imp 1094 1317
all 1318
all 1319
+ 793 1110
+ 1321 113
= 1322 8
+ 54 1321
+ 1324 906
= 1325 372
imp 1323 1326
imp 1094 1327
all 1328
all 1329
all 1330
spec 1129 1277 1130
spec 1331 1280 1332
spec 1320 1 1333
spec 1307 1055 1334
spec 1295 0 1335
mp 1065 1336 1136
+ 1054 1279
= 1338 1054
+ 1066 1286
= 1340 1066
+ 54 1066
+ 61 1286
+ 1342 1343
= 1344 1142
imp 1341 1345
imp 768 1346
+ 1079 1297
= 1348 8
+ 54 1079
+ 61 1297
+ 1350 1351
= 1352 802
imp 1349 1353
imp 768 1354
all 1355
+ 1095 1309
= 1357 8
+ 54 1095
+ 61 1309
+ 1359 1360
= 1361 372
imp 1358 1362
imp 807 1363
all 1364
all 1365
+ 54 1110
+ 1367 833
= 1368 372
imp 1168 1369
imp 807 1370
all 1371
all 1372
all 1373
spec 849 1054 862
spec 1374 1279 1375
spec 1366 57 1376
spec 1356 1054 1377
spec 1347 8 1378
mp 768 1379 868
+ 54 1068
+ 1187 1381
= 1382 1187
imp 1186 1383
imp 1065 1384
+ 54 1081
+ 1195 1386
= 1387 1089
imp 1194 1388
imp 1065 1389
all 1390
+ 54 1097
+ 1204 1392
= 1393 372
imp 1203 1394
imp 1094 1395
all 1396
all 1397
+ 1212 906
= 1399 372
imp 974 1400
imp 1094 1401
all 1402
all 1403
all 1404
spec 1129 754 1130
spec 1405 1057 1406
spec 1398 1 1407
spec 1391 754 1408
spec 1385 20 1409
mp 1065 1410 1136
mp 1184 1411 1246
mp 1339 1380 1412
mp 1284 1337 1413
= 8 1281
= 113 1278
+ 758 1285
= 128 1417
+ 1417 0
= 134 1419
imp 281 1420
imp 1418 1421
= 237 8
= 700 11
imp 1254 1424
imp 1423 1425
all 1426
= 362 8
+ 362 20
= 1429 11
imp 281 1430
imp 1428 1431
all 1432
all 1433
spec 351 113 668
spec 1434 8 1435
spec 1427 1278 1436
spec 1422 1281 1437
= 0 1417
= 1417 0
spec 6 113 668
+ 1 1277
+ 1 1285
= 1443 5
= 1285 0
+ 1 1054
+ 1 1066
= 1447 5
= 1066 0
+ 1 754
+ 1 770
= 1451 5
= 770 0
+ 113 1
add0 113
law 1455
= 770 2
spec 62 113 668
refl 754
law 1459
subst 1457 747 113 1458 1460
subst 1453 1454 113 1456 1461
refl 1450
law 1463
subst 1452 754 113 1462 1464
+ 0 770
= 1066 1466
spec 55 20 668
refl 1054
law 1469
subst 1467 355 1 1468 1470
subst 1449 1450 1006 1465 1471
subst 1449 1006 113 1441 1472
refl 1446
law 1474
subst 1448 1054 113 1473 1475
+ 0 1066
= 1285 1477
spec 55 8 668
refl 1277
law 1480
subst 1478 758 1 1479 1481
subst 1445 1446 1006 1476 1482
subst 1445 1006 113 1441 1483
refl 1442
law 1485
subst 1444 1277 113 1484 1486
+ 0 1285
= 1417 1488
spec 55 0 668
refl 1278
law 1491
subst 1489 54 1 1490 1492
subst 1440 1442 1006 1487 1493
subst 1440 1006 113 1441 1494
subst 1439 1278 113 1495 1492
mp 1416 1438 1496
+ 758 1287
= 0 1498
= 1498 0
+ 1 8
spec 6 8 668
+ 1 1280
+ 1 1287
= 1504 5
= 1287 0
+ 8 1
add0 8
law 1508
+ 8 1279
+ 20 1286
= 1511 28
= 1286 0
add0 1
law 1514
+ 1 1057
+ 1 1068
= 1517 5
= 1068 0
= 1068 2
spec 55 113 668
refl 1057
law 1522
subst 1520 759 1 1521 1523
subst 1519 1064 1 1515 1524
refl 1516
law 1526
subst 1518 1057 1 1525 1527
+ 0 1068
= 1286 1529
refl 1279
law 1531
subst 1530 355 1 1468 1532
subst 1513 1516 1064 1528 1533
subst 1513 1064 1 1515 1534
refl 1510
law 1536
subst 1512 1279 1 1535 1537
+ 0 1286
= 1287 1539
spec 62 8 668
refl 1280
law 1542
subst 1540 745 8 1541 1543
subst 1506 1510 1507 1538 1544
subst 1506 1507 8 1509 1545
refl 1503
law 1547
subst 1505 1280 8 1546 1548
+ 0 1287
= 1498 1550
refl 1281
law 1552
subst 1551 54 1 1490 1553
subst 1500 1503 1501 1549 1554
subst 1500 1501 8 1502 1555
subst 1499 1281 8 1556 1553
mp 1415 1497 1557
subst 1276 1282 1056 1414 1558
mp 1251 1275 1559
+ 758 1070
= 0 1561
= 1561 0
+ 1 20
spec 6 20 668
+ 1 1059
+ 1 1070
= 1567 5
= 1070 0
+ 1 1058
+ 1 1069
= 1571 5
= 1069 0
+ 20 1
add0 20
law 1575
+ 20 1057
+ 113 1068
= 1578 114
refl 1577
law 1580
subst 1579 1057 1 1525 1581
= 1069 1529
spec 62 20 668
refl 1058
law 1585
subst 1583 746 20 1584 1586
subst 1573 1577 1574 1582 1587
subst 1573 1574 20 1576 1588
refl 1570
law 1590
subst 1572 1058 20 1589 1591
+ 0 1069
= 1070 1593
refl 1059
law 1595
subst 1594 758 1 1479 1596
subst 1569 1570 1564 1592 1597
subst 1569 1564 20 1565 1598
refl 1566
law 1600
subst 1568 1059 20 1599 1601
+ 0 1070
= 1561 1603
refl 1060
law 1605
subst 1604 54 1 1490 1606
subst 1563 1566 1564 1602 1607
subst 1563 1564 20 1565 1608
subst 1562 1060 20 1609 1606
mp 1250 1560 1610
subst 1053 1061 757 1249 1611
mp 1026 1052 1612
+ 57 8
= 1614 0
+ 54 762
+ 758 1279
+ 61 1617
+ 1616 1618
+ 762 1617
= 1620 762
+ 355 1286
+ 776 1622
= 1623 776
+ 54 776
+ 61 1622
+ 1625 1626
= 1627 783
imp 1624 1628
imp 768 1629
+ 759 1297
+ 796 1631
= 1632 8
+ 54 796
+ 61 1631
+ 1634 1635
= 1636 802
imp 1633 1637
imp 768 1638
all 1639
+ 773 1309
+ 815 1641
= 1642 8
+ 54 815
+ 61 1641
+ 1644 1645
= 1646 372
imp 1643 1647
imp 807 1648
all 1649
all 1650
* 1 519
+ 1652 57
+ 812 1653
+ 793 1654
+ 1655 113
= 1656 8
+ 54 1655
+ 1658 833
= 1659 372
imp 1657 1660
imp 807 1661
all 1662
all 1663
all 1664
spec 849 762 862
spec 1665 1617 1666
spec 1651 57 1667
spec 1640 762 1668
spec 1630 0 1669
mp 768 1670 868
+ 761 1279
= 1672 761
+ 775 1286
= 1674 775
+ 54 1286
+ 877 1676
= 1677 877
imp 1675 1678
imp 1065 1679
+ 795 1297
= 1681 8
+ 54 1297
+ 886 1683
= 1684 1089
imp 1682 1685
imp 1065 1686
all 1687
+ 814 1309
= 1689 8
+ 54 1309
+ 896 1691
= 1692 372
imp 1690 1693
imp 1094 1694
all 1695
all 1696
+ 1654 113
= 1698 8
+ 54 1654
+ 1700 906
= 1701 372
imp 1699 1702
imp 1094 1703
all 1704
all 1705
all 1706
spec 1129 761 1130
spec 1707 1279 1708
spec 1697 1 1709
spec 1688 761 1710
spec 1680 8 1711
mp 1065 1712 1136
+ 760 1057
= 1714 760
+ 774 1068
= 1716 774
+ 948 1381
= 1718 948
imp 1717 1719
imp 1065 1720
+ 794 1081
= 1722 8
+ 957 1386
= 1724 1089
imp 1723 1725
imp 1065 1726
all 1727
+ 813 1097
= 1729 8
+ 966 1392
= 1731 372
imp 1730 1732
imp 1094 1733
all 1734
all 1735
+ 1653 113
= 1737 8
+ 54 1653
+ 1739 906
= 1740 372
imp 1738 1741
imp 1094 1742
all 1743
all 1744
all 1745
spec 1129 760 1130
spec 1746 1057 1747
spec 1736 1 1748
spec 1728 760 1749
spec 1721 20 1750
mp 1065 1751 1136
+ 990 1226
= 1753 990
imp 873 1754
imp 1065 1755
= 872 8
= 1753 1089
imp 1757 1758
imp 1065 1759
all 1760
= 1753 372
imp 1757 1762
imp 1094 1763
all 1764
all 1765
+ 57 113
= 1767 8
+ 990 906
= 1769 372
imp 1768 1770
imp 1094 1771
all 1772
all 1773
all 1774
spec 1129 57 1130
spec 1775 1 1776
spec 1766 1 1777
spec 1761 57 1778
spec 1756 113 1779
mp 1065 1780 1136
mp 873 1781 941
mp 1715 1752 1782
mp 1673 1713 1783
mp 1621 1671 1784
= 0 1618
= 57 1616
+ 758 776
= 57 1788
+ 1788 0
= 1614 1790
imp 105 1791
imp 1789 1792
= 57 8
+ 57 20
= 1795 11
imp 281 1796
imp 1794 1797
all 1798
all 1799
spec 351 57 668
spec 1800 0 1801
spec 1799 1616 1802
spec 1793 1618 1803
= 57 762
= 57 0
+ 758 0
= 57 1807
imp 1806 1808
spec 360 0 668
spec 359 57 1810
spec 1809 762 1811
= 57 761
= 57 356
imp 1806 1814
+ 759 0
= 8 1816
imp 105 1817
all 1818
spec 360 8 668
spec 1819 57 1820
spec 1815 761 1821
= 57 760
= 57 1816
imp 1806 1824
+ 773 0
= 8 1826
imp 105 1827
all 1828
spec 360 20 668
spec 1829 57 1830
spec 1825 760 1831
= 57 57
= 57 1826
imp 1806 1834
+ 793 0
= 8 1836
imp 105 1837
all 1838
spec 360 113 668
spec 1839 57 1840
spec 1835 57 1841
refl 57
law 1843
mp 1833 1842 1844
mp 1823 1832 1845
mp 1813 1822 1846
mp 1805 1812 1847
mp 1787 1804 1848
+ 745 1622
= 0 1850
= 1850 0
add0 0
law 1853
+ 0 1617
+ 8 1622
= 1856 11
= 1622 0
+ 1 1279
+ 1 1286
= 1860 5
refl 1859
law 1862
subst 1861 1279 1 1535 1863
= 1622 1539
refl 1617
law 1866
subst 1865 758 1 1479 1867
subst 1858 1859 1064 1864 1868
subst 1858 1064 1 1515 1869
refl 1855
law 1871
subst 1857 1617 1 1870 1872
+ 0 1622
= 1850 1874
spec 62 0 668
refl 1618
law 1877
subst 1875 61 0 1876 1878
subst 1852 1855 2 1873 1879
subst 1852 2 0 1854 1880
subst 1851 1618 0 1881 1878
mp 1786 1849 1882
subst 1615 1619 763 1785 1883
spec 353 0 668
subst 1029 221 763 1884 1885
mp 1025 1613 1886
subst 753 764 751 1024 1887
refl 735
law 1889
subst 752 735 751 1888 1890
+ 54 1617
+ 751 1892
+ 750 1617
= 1894 750
+ 780 1622
= 1896 780
+ 54 1622
+ 785 1898
= 1899 785
imp 1897 1900
imp 873 1901
+ 789 57
+ 769 1903
+ 747 1904
+ 1905 1631
= 1906 8
+ 61 1905
+ 54 1631
+ 1908 1909
= 1910 802
imp 1907 1911
imp 873 1912
all 1913
+ 808 57
+ 789 1915
+ 769 1916
+ 1917 1641
= 1918 8
+ 61 1917
+ 54 1641
+ 1920 1921
= 1922 372
imp 1919 1923
imp 892 1924
all 1925
all 1926
+ 826 57
+ 808 1928
+ 789 1929
+ 1930 113
= 1931 8
+ 61 1930
+ 1933 906
= 1934 372
imp 1932 1935
imp 892 1936
all 1937
all 1938
all 1939
spec 922 750 935
spec 1940 1617 1941
spec 1927 57 1942
spec 1914 750 1943
spec 1902 0 1944
mp 873 1945 941
+ 749 1279
= 1947 749
+ 779 1286
= 1949 779
+ 879 1676
= 1951 879
imp 1950 1952
imp 873 1953
+ 1904 1297
= 1955 8
+ 61 1904
+ 1957 1683
= 1958 802
imp 1956 1959
imp 873 1960
all 1961
+ 1916 1309
= 1963 8
+ 61 1916
+ 1965 1691
= 1966 372
imp 1964 1967
imp 892 1968
all 1969
all 1970
+ 1929 113
= 1972 8
+ 61 1929
+ 1974 906
= 1975 372
imp 1973 1976
imp 892 1977
all 1978
all 1979
all 1980
spec 922 749 935
spec 1981 1279 1982
spec 1971 57 1983
spec 1962 749 1984
spec 1954 8 1985
mp 873 1986 941
+ 748 1057
= 1988 748
+ 778 1068
= 1990 778
+ 950 1381
= 1992 950
imp 1991 1993
imp 873 1994
+ 1903 1081
= 1996 8
+ 61 1903
+ 1998 1386
= 1999 802
imp 1997 2000
imp 873 2001
all 2002
+ 1915 1097
= 2004 8
+ 61 1915
+ 2006 1392
= 2007 372
imp 2005 2008
imp 892 2009
all 2010
all 2011
+ 1928 113
= 2013 8
+ 61 1928
+ 2015 906
= 2016 372
imp 2014 2017
imp 892 2018
all 2019
all 2020
all 2021
spec 922 748 935
spec 2022 1057 2023
spec 2012 57 2024
spec 2003 748 2025
spec 1995 20 2026
mp 873 2027 941
+ 992 1226
= 2029 992
imp 873 2030
imp 873 2031
= 2029 802
imp 1757 2033
imp 873 2034
all 2035
= 2029 372
imp 1757 2037
imp 892 2038
all 2039
all 2040
+ 992 906
= 2042 372
imp 1768 2043
imp 892 2044
all 2045
all 2046
all 2047
spec 922 57 935
spec 2048 1 2049
spec 2041 57 2050
spec 2036 57 2051
spec 2032 113 2052
mp 873 2053 941
mp 873 2054 941
mp 1989 2028 2055
mp 1948 1987 2056
mp 1895 1946 2057
= 1 1892
= 736 751
+ 745 780
= 674 2061
= 1 0
+ 2061 0
= 743 2064
imp 2063 2065
imp 2062 2066
= 698 8
+ 698 1
= 2069 11
imp 2063 2070
imp 2068 2071
all 2072
= 721 8
+ 721 20
= 2075 11
imp 281 2076
imp 2074 2077
all 2078
all 2079
spec 351 736 668
spec 2080 1 2081
spec 2073 751 2082
spec 2067 1892 2083
= 674 0
+ 57 682
+ 57 673
= 2087 0
+ 61 756
+ 1616 2089
+ 762 756
= 2091 750
+ 776 772
= 2093 780
+ 61 772
+ 1625 2095
= 2096 785
imp 2094 2097
imp 768 2098
+ 796 792
= 2100 8
+ 61 792
+ 1634 2102
= 2103 802
imp 2101 2104
imp 768 2105
all 2106
+ 815 811
= 2108 8
+ 61 811
+ 1644 2110
= 2111 372
imp 2109 2112
imp 807 2113
all 2114
all 2115
spec 1665 756 1666
spec 2116 57 2117
spec 2107 750 2118
spec 2099 0 2119
mp 768 2120 868
+ 761 755
= 2122 749
+ 775 771
= 2124 779
+ 877 876
= 2126 879
imp 2125 2127
imp 768 2128
+ 795 791
= 2130 8
+ 886 885
= 2132 802
imp 2131 2133
imp 768 2134
all 2135
+ 814 810
= 2137 8
+ 896 895
= 2139 372
imp 2138 2140
imp 807 2141
all 2142
all 2143
+ 1700 833
= 2145 372
imp 1699 2146
imp 807 2147
all 2148
all 2149
all 2150
spec 849 761 862
spec 2151 755 2152
spec 2144 57 2153
spec 2136 749 2154
spec 2129 8 2155
mp 768 2156 868
+ 760 754
= 2158 748
+ 774 770
= 2160 778
+ 948 947
= 2162 950
imp 2161 2163
imp 768 2164
+ 794 790
= 2166 8
+ 957 956
= 2168 802
imp 2167 2169
imp 768 2170
all 2171
+ 813 809
= 2173 8
+ 966 965
= 2175 372
imp 2174 2176
imp 807 2177
all 2178
all 2179
+ 1739 833
= 2181 372
imp 1738 2182
imp 807 2183
all 2184
all 2185
all 2186
spec 849 760 862
spec 2187 754 2188
spec 2180 57 2189
spec 2172 748 2190
spec 2165 20 2191
mp 768 2192 868
+ 990 989
= 2194 992
imp 873 2195
imp 768 2196
= 2194 802
imp 1757 2198
imp 768 2199
all 2200
= 2194 372
imp 1757 2202
imp 807 2203
all 2204
all 2205
+ 990 833
= 2207 372
imp 1768 2208
imp 807 2209
all 2210
all 2211
all 2212
spec 849 57 862
spec 2213 1 2214
spec 2206 57 2215
spec 2201 57 2216
spec 2197 113 2217
mp 768 2218 868
mp 873 2219 941
mp 2159 2193 2220
mp 2123 2157 2221
mp 2092 2121 2222
= 682 2089
= 673 0
= 2087 1790
imp 2225 2226
imp 1789 2227
= 697 0
+ 57 697
= 2230 11
imp 2229 2231
imp 1794 2232
all 2233
spec 1800 682 1801
spec 2234 1616 2235
spec 2228 2089 2236
mp 1787 2237 1848
+ 758 755
+ 61 2239
+ 2240 1281
+ 2239 1280
= 2242 756
+ 355 771
+ 2244 1287
= 2245 772
+ 61 2244
+ 2247 1291
= 2248 2095
imp 2246 2249
imp 873 2250
+ 759 791
+ 2252 1298
= 2253 8
+ 61 2252
+ 2255 1302
= 2256 802
imp 2254 2257
imp 873 2258
all 2259
+ 773 810
+ 2261 1310
= 2262 8
+ 61 2261
+ 2264 1314
= 2265 372
imp 2263 2266
imp 892 2267
all 2268
all 2269
+ 793 828
+ 2271 113
= 2272 8
+ 61 2271
+ 2274 906
= 2275 372
imp 2273 2276
imp 892 2277
all 2278
all 2279
all 2280
spec 922 2239 935
spec 2281 1280 2282
spec 2270 57 2283
spec 2260 756 2284
spec 2251 0 2285
mp 873 2286 941
+ 755 1279
= 2288 755
+ 771 1286
= 2290 771
+ 54 771
+ 2292 1343
= 2293 876
imp 2291 2294
imp 768 2295
+ 791 1297
= 2297 8
+ 54 791
+ 2299 1351
= 2300 802
imp 2298 2301
imp 768 2302
all 2303
+ 810 1309
= 2305 8
+ 54 810
+ 2307 1360
= 2308 372
imp 2306 2309
imp 807 2310
all 2311
all 2312
+ 54 828
+ 2314 833
= 2315 372
imp 904 2316
imp 807 2317
all 2318
all 2319
all 2320
spec 849 755 862
spec 2321 1279 2322
spec 2313 57 2323
spec 2304 755 2324
spec 2296 8 2325
mp 768 2326 868
+ 947 1381
= 2328 947
imp 1186 2329
imp 873 2330
+ 956 1386
= 2332 802
imp 1194 2333
imp 873 2334
all 2335
+ 965 1392
= 2337 372
imp 1203 2338
imp 892 2339
all 2340
all 2341
spec 982 1057 983
spec 2342 57 2343
spec 2336 754 2344
spec 2331 20 2345
mp 873 2346 941
mp 1184 2347 1246
mp 2289 2327 2348
mp 2243 2287 2349
= 681 2240
+ 745 2244
= 672 2352
+ 2352 0
= 673 2354
imp 281 2355
imp 2353 2356
= 696 8
= 697 11
imp 1254 2359
imp 2358 2360
all 2361
= 719 8
+ 719 20
= 2364 11
imp 281 2365
imp 2363 2366
all 2367
all 2368
spec 351 681 668
spec 2369 8 2370
spec 2362 2240 2371
spec 2357 1281 2372
= 672 0
+ 54 2239
+ 2375 1618
+ 2239 1617
= 2377 2239
+ 2244 1622
= 2379 2244
+ 54 2244
+ 2381 1626
= 2382 2247
imp 2380 2383
imp 768 2384
+ 2252 1631
= 2386 8
+ 54 2252
+ 2388 1635
= 2389 802
imp 2387 2390
imp 768 2391
all 2392
+ 2261 1641
= 2394 8
+ 54 2261
+ 2396 1645
= 2397 372
imp 2395 2398
imp 807 2399
all 2400
all 2401
+ 54 2271
+ 2403 833
= 2404 372
imp 2273 2405
imp 807 2406
all 2407
all 2408
all 2409
spec 849 2239 862
spec 2410 1617 2411
spec 2402 57 2412
spec 2393 2239 2413
spec 2385 0 2414
mp 768 2415 868
+ 2292 1676
= 2417 2292
imp 2291 2418
imp 1065 2419
+ 2299 1683
= 2421 1089
imp 2298 2422
imp 1065 2423
all 2424
+ 2307 1691
= 2426 372
imp 2306 2427
imp 1094 2428
all 2429
all 2430
+ 2314 906
= 2432 372
imp 904 2433
imp 1094 2434
all 2435
all 2436
all 2437
spec 1129 755 1130
spec 2438 1279 2439
spec 2431 1 2440
spec 2425 755 2441
spec 2420 8 2442
mp 1065 2443 1136
mp 2289 2444 2348
mp 2378 2416 2445
= 680 2375
+ 758 2244
= 671 2448
+ 2448 0
= 672 2450
imp 105 2451
imp 2449 2452
= 695 8
= 696 11
imp 281 2455
imp 2454 2456
all 2457
= 718 8
+ 718 20
= 2460 11
imp 281 2461
imp 2459 2462
all 2463
all 2464
spec 351 680 668
spec 2465 0 2466
spec 2458 2375 2467
spec 2453 1618 2468
= 671 0
+ 1060 1278
+ 1059 1277
= 2472 2239
+ 1070 1285
= 2474 2244
+ 1074 1290
= 2476 2381
imp 2475 2477
imp 1065 2478
+ 1083 1296
= 2480 8
+ 1087 1301
= 2482 1089
imp 2481 2483
imp 1065 2484
all 2485
+ 1099 1308
= 2487 8
+ 1103 1313
= 2489 372
imp 2488 2490
imp 1094 2491
all 2492
all 2493
+ 1652 1
+ 808 2495
+ 793 2496
+ 2497 113
= 2498 8
+ 54 2497
+ 2500 906
= 2501 372
imp 2499 2502
imp 1094 2503
all 2504
all 2505
all 2506
spec 1129 1059 1130
spec 2507 1277 2508
spec 2494 1 2509
spec 2486 2239 2510
spec 2479 0 2511
mp 1065 2512 1136
+ 1058 1054
= 2514 755
+ 1069 1066
= 2516 771
+ 1143 1342
= 2518 2292
imp 2517 2519
imp 1065 2520
+ 1082 1079
= 2522 8
+ 1151 1350
= 2524 1089
imp 2523 2525
imp 1065 2526
all 2527
+ 1098 1095
= 2529 8
+ 1160 1359
= 2531 372
imp 2530 2532
imp 1094 2533
all 2534
all 2535
+ 2496 113
= 2537 8
+ 54 2496
+ 2539 906
= 2540 372
imp 2538 2541
imp 1094 2542
all 2543
all 2544
all 2545
spec 1129 1058 1130
spec 2546 1054 2547
spec 2536 1 2548
spec 2528 755 2549
spec 2521 8 2550
mp 1065 2551 1136
+ 1057 754
= 2553 754
+ 1068 770
= 2555 770
+ 1188 1187
= 2557 947
imp 2556 2558
imp 873 2559
+ 1081 790
= 2561 8
+ 1196 1195
= 2563 802
imp 2562 2564
imp 873 2565
all 2566
+ 1097 809
= 2568 8
+ 1205 1204
= 2570 372
imp 2569 2571
imp 892 2572
all 2573
all 2574
+ 2495 113
= 2576 8
+ 61 2495
+ 2578 906
= 2579 372
imp 2577 2580
imp 892 2581
all 2582
all 2583
all 2584
spec 922 1057 935
spec 2585 754 2586
spec 2575 57 2587
spec 2567 754 2588
spec 2560 20 2589
mp 873 2590 941
+ 1226 989
= 2592 989
imp 1065 2593
imp 768 2594
= 2592 802
imp 1231 2596
imp 768 2597
all 2598
= 2592 372
imp 1231 2600
imp 807 2601
all 2602
all 2603
+ 1226 833
= 2605 372
imp 1007 2606
imp 807 2607
all 2608
all 2609
all 2610
spec 849 1 862
spec 2611 1 2612
spec 2604 57 2613
spec 2599 1 2614
spec 2595 113 2615
mp 768 2616 868
mp 1065 2617 1136
mp 2554 2591 2618
mp 2515 2552 2619
mp 2473 2513 2620
= 113 1561
+ 1561 0
= 671 2623
imp 1260 2624
imp 2622 2625
= 128 8
= 237 0
= 695 11
imp 2628 2629
imp 2627 2630
all 2631
+ 237 20
= 2633 11
imp 281 2634
imp 1423 2635
all 2636
all 2637
spec 351 20 668
spec 2638 113 2639
spec 2632 1060 2640
spec 2626 1278 2641
mp 1250 2642 1610
mp 1416 2643 1496
subst 2470 2471 2375 2621 2644
mp 2447 2469 2645
mp 1786 2646 1882
subst 2374 2376 2240 2446 2647
mp 2351 2373 2648
mp 1415 2649 1557
subst 2225 2241 2089 2350 2650
mp 2224 2238 2651
subst 2088 2090 751 2223 2652
spec 353 682 668
subst 2085 2086 751 2653 2654
mp 2060 2084 2655
= 1 1617
= 1 1807
imp 2063 2658
spec 359 1 1810
spec 2659 1617 2660
= 1 1279
= 1 356
imp 2063 2663
spec 1819 1 1820
spec 2664 1279 2665
= 1 1057
= 1 1816
imp 2063 2668
spec 1829 1 1830
spec 2669 1057 2670
= 1 1
= 1 1826
imp 2063 2673
spec 1839 1 1840
spec 2674 1 2675
refl 1
law 2677
mp 2672 2676 2678
mp 2667 2671 2679
mp 2662 2666 2680
mp 2657 2661 2681
mp 2059 2656 2682
subst 744 1893 751 2058 2683
subst 744 751 735 1891 2684
mp 741 742 2685
intro 2686
mp 694 739 2687
+ 684 0
= 2689 672
imp 2690 95
all 2691
imp 2692 95
+ 701 0
= 2694 696
imp 2695 95
all 2696
imp 2697 95
+ 696 8
= 707 2699
imp 2700 95
all 2701
imp 2702 95
imp 178 2703
imp 2698 2704
+ 1041 0
= 2706 719
imp 2707 95
all 2708
imp 2709 95
+ 1043 0
+ 719 8
= 2711 2712
imp 2713 95
all 2714
imp 2715 95
imp 109 2716
imp 2710 2717
all 2718
+ 519 237
+ 2720 362
+ 2721 0
= 2722 113
imp 2723 95
all 2724
imp 2725 95
+ 2721 20
+ 2727 0
= 2728 136
imp 2729 95
all 2730
imp 2731 95
imp 109 2732
imp 2726 2733
all 2734
all 2735
spec 145 734 668
spec 2736 681 2737
spec 2719 185 2738
spec 2705 8 2739
= 135 671
imp 2741 95
all 2742
imp 2743 95
+ 700 0
= 2745 695
imp 2746 95
all 2747
imp 2748 95
= 129 8
imp 2750 95
all 2751
imp 2752 95
+ 695 8
= 2694 2754
imp 2755 95
all 2756
imp 2757 95
imp 2753 2758
imp 2749 2759
+ 1040 0
= 2761 718
imp 2762 95
all 2763
imp 2764 95
+ 1266 0
+ 718 8
= 2766 2767
imp 2768 95
all 2769
imp 2770 95
imp 109 2771
imp 2765 2772
all 2773
+ 2720 0
= 2775 113
imp 2776 95
all 2777
imp 2778 95
+ 2720 20
+ 2780 0
= 2781 136
imp 2782 95
all 2783
imp 2784 95
imp 109 2785
imp 2779 2786
all 2787
all 2788
spec 145 136 668
spec 2789 680 2790
spec 2774 20 2791
spec 2760 0 2792
= 557 128
imp 2794 95
all 2795
imp 2796 95
+ 128 8
= 2745 2798
imp 2799 95
all 2800
imp 2801 95
imp 122 2802
imp 2797 2803
+ 1429 0
+ 237 8
= 2805 2806
imp 2807 95
all 2808
imp 2809 95
imp 109 2810
imp 610 2811
all 2812
= 611 113
imp 2814 95
all 2815
imp 2816 95
+ 519 20
+ 2818 0
= 2819 136
imp 2820 95
all 2821
imp 2822 95
imp 109 2823
imp 2817 2824
all 2825
all 2826
spec 145 113 668
spec 2827 20 2828
spec 2813 8 2829
spec 2804 113 2830
mp 133 2831 668
mp 661 2832 668
mp 2744 2793 2833
imp 1254 2753
spec 111 20 668
spec 2835 0 2836
= 0 8
refl 0
law 2839
subst 2838 0 20 668 2840
mp 281 2837 2841
mp 122 2834 2842
mp 2693 2740 2843
mp 231 2844 668
mp 690 2688 2845
mp 679 683 2846
intro 2847
mp 667 670 2848
intro 2849
intro 2850
intro 2851
gen 2852
gen 2853
gen 2854
gen 2855
spec 666 237 2856
spec 657 128 2857
spec 642 113 2858
spec 627 20 2859
mp 610 2860 668
mp 582 2861 668
mp 605 2862 668
intro 2863
= 11 628
imp 2865 95
all 2866
imp 2867 95
+ 628 57
= 10 2869
imp 2870 95
all 2871
imp 2872 95
imp 2868 2873
+ 20 57
= 10 2875
imp 2876 95
all 2877
imp 2878 95
imp 196 2879
all 2880
+ 2875 0
= 2882 8
imp 2883 95
all 2884
imp 2885 95
imp 2886 95
+ 113 57
+ 2888 0
= 2889 8
imp 2890 95
all 2891
imp 2892 95
imp 2893 95
= 10 2888
imp 2895 95
all 2896
imp 2897 95
imp 2894 2898
+ 8 57
spec 233 2900 668
spec 2899 0 2901
s 21
+ 2903 0
= 2904 21
imp 2905 95
all 2906
imp 2907 95
spec 173 11 668
+ 8 2875
+ 2910 0
= 2911 21
imp 2912 95
all 2913
imp 2914 95
= 2904 2910
imp 2916 95
all 2917
imp 2918 95
s 345
+ 2920 0
+ 20 2888
= 2921 2922
imp 2923 95
all 2924
imp 2925 95
+ 2922 0
= 2927 8
imp 2928 95
all 2929
imp 2930 95
= 2921 8
imp 2932 95
all 2933
imp 2934 95
imp 2931 2935
imp 2926 2936
s 365
+ 2938 0
= 2939 20
imp 2940 95
all 2941
imp 2942 95
= 2939 8
imp 2944 95
all 2945
imp 2946 95
imp 109 2947
imp 2943 2948
all 2949
+ 0 2900
spec 126 12 668
spec 2950 2951 2952
spec 2937 11 2953
+ 12 1
= 2955 2951
spec 2917 1 668
+ 2903 1
= 2958 0
+ 745 57
+ 61 2960
= 0 2910
= 2910 0
+ 758 1
+ 61 2964
+ 54 2960
+ 2965 2966
+ 2964 2960
= 2968 2960
+ 355 1
+ 746 57
+ 2970 2971
= 2972 2971
+ 61 2970
+ 54 2971
+ 2974 2975
+ 61 2971
= 2976 2977
imp 2973 2978
imp 873 2979
+ 1057 748
= 2981 8
+ 61 1057
+ 54 748
+ 2983 2984
= 2985 802
imp 2982 2986
imp 873 2987
all 2988
+ 1068 778
= 2990 8
+ 54 778
+ 1188 2992
= 2993 372
imp 2991 2994
imp 892 2995
all 2996
all 2997
+ 1081 113
= 2999 8
+ 1196 906
= 3001 372
imp 3000 3002
imp 892 3003
all 3004
all 3005
all 3006
spec 922 2964 935
spec 3007 2960 3008
spec 2998 57 3009
spec 2989 2960 3010
spec 2980 0 3011
mp 873 3012 941
+ 1226 992
= 3014 992
imp 768 3015
imp 768 3016
= 3014 802
imp 996 3018
imp 768 3019
all 3020
= 3014 372
imp 996 3022
imp 807 3023
all 3024
all 3025
spec 2611 57 2612
spec 3026 57 3027
spec 3021 57 3028
spec 3017 8 3029
mp 768 3030 868
mp 768 3031 868
mp 2969 3013 3032
= 2900 2966
= 0 2965
+ 745 2970
= 8 3036
= 2875 0
+ 3036 0
= 2910 3039
imp 3038 3040
imp 3037 3041
= 2888 0
= 2922 11
imp 3043 3044
imp 40 3045
all 3046
spec 351 0 668
spec 350 2900 3048
spec 3047 2965 3049
spec 3042 2966 3050
= 0 3036
= 3036 0
+ 0 2964
+ 8 2970
= 3055 11
= 2970 0
= 2970 2
refl 2964
law 3059
subst 3058 758 1 1479 3060
subst 3057 1064 1 1515 3061
refl 3054
law 3063
subst 3056 2964 1 3062 3064
+ 0 2970
= 3036 3066
refl 2965
law 3068
subst 3067 61 0 1876 3069
subst 3053 3054 2 3065 3070
subst 3053 2 0 1854 3071
subst 3052 2965 0 3072 3069
mp 3035 3051 3073
+ 745 1
+ 54 3075
+ 758 57
+ 54 3077
+ 3076 3078
+ 3075 3077
= 3080 2960
+ 746 1
+ 355 57
+ 3082 3083
= 3084 2971
+ 54 3082
+ 54 3083
+ 3086 3087
= 3088 2975
imp 3085 3089
imp 1065 3090
= 943 8
+ 54 754
+ 54 760
+ 3093 3094
= 3095 1089
imp 3092 3096
imp 1065 3097
all 3098
= 945 8
+ 1187 948
= 3101 372
imp 3100 3102
imp 1094 3103
all 3104
all 3105
+ 790 113
= 3107 8
+ 1195 906
= 3109 372
imp 3108 3110
imp 1094 3111
all 3112
all 3113
all 3114
spec 1129 3075 1130
spec 3115 3077 3116
spec 3106 1 3117
spec 3099 2960 3118
spec 3091 0 3119
mp 1065 3120 1136
spec 995 8 1018
mp 873 3122 941
mp 768 3123 868
mp 3081 3121 3124
= 57 3078
= 8 3076
+ 758 3082
= 20 3128
+ 3128 0
= 2875 3130
imp 1806 3131
imp 3129 3132
= 2888 11
imp 1806 3134
imp 280 3135
all 3136
= 134 11
imp 281 3138
imp 2627 3139
all 3140
all 3141
spec 351 8 668
spec 3142 57 3143
spec 3137 3076 3144
spec 3133 3078 3145
= 0 3128
= 3128 0
+ 1 3075
+ 1 3082
= 3150 5
= 3082 0
= 3082 2
refl 3075
law 3154
subst 3153 745 8 1541 3155
subst 3152 1507 8 1509 3156
refl 3149
law 3158
subst 3151 3075 8 3157 3159
+ 0 3082
= 3128 3161
refl 3076
law 3163
subst 3162 54 1 1490 3164
subst 3148 3149 1501 3160 3165
subst 3148 1501 8 1502 3166
subst 3147 3076 8 3167 3164
mp 3127 3146 3168
= 57 3077
spec 1809 3077 1811
spec 1815 57 1821
mp 1833 3172 1844
mp 3170 3171 3173
mp 3126 3169 3174
subst 3038 3079 2966 3125 3175
mp 3034 3074 3176
subst 2963 2967 2961 3033 3177
refl 2951
law 3179
subst 2962 2951 2961 3178 3180
+ 54 2964
+ 2961 3182
+ 2960 2964
= 3184 2960
+ 2971 2970
= 3186 2971
+ 54 2970
+ 2977 3188
= 3189 2977
imp 3187 3190
imp 873 3191
= 1988 8
+ 61 748
+ 54 1057
+ 3194 3195
= 3196 802
imp 3193 3197
imp 873 3198
all 3199
= 1990 8
= 1992 372
imp 3201 3202
imp 892 3203
all 3204
all 3205
+ 1903 113
= 3207 8
+ 1998 906
= 3209 372
imp 3208 3210
imp 892 3211
all 3212
all 3213
all 3214
spec 922 2960 935
spec 3215 2964 3216
spec 3206 57 3217
spec 3200 2960 3218
spec 3192 0 3219
mp 873 3220 941
spec 2032 8 2052
mp 873 3222 941
mp 873 3223 941
mp 3185 3221 3224
= 1 3182
= 12 2961
+ 745 2971
= 2903 3228
+ 3228 0
= 2958 3230
imp 2063 3231
imp 3229 3232
= 2920 8
+ 2920 1
= 3235 11
imp 2063 3236
imp 3234 3237
all 3238
= 2938 8
+ 2938 20
= 3241 11
imp 281 3242
imp 3240 3243
all 3244
all 3245
spec 351 12 668
spec 3246 1 3247
spec 3239 2961 3248
spec 3233 3182 3249
= 2903 0
+ 57 11
+ 57 21
= 3253 0
+ 61 3075
+ 3078 3255
+ 3077 3075
= 3257 2960
+ 3083 3082
= 3259 2971
+ 61 3082
+ 3087 3261
= 3262 2977
imp 3260 3263
imp 768 3264
= 2158 8
+ 61 754
+ 3094 3267
= 3268 802
imp 3266 3269
imp 768 3270
all 3271
= 2160 8
= 2162 372
imp 3273 3274
imp 807 3275
all 3276
all 3277
+ 794 113
= 3279 8
+ 957 833
= 3281 372
imp 3280 3282
imp 807 3283
all 3284
all 3285
all 3286
spec 849 3077 862
spec 3287 3075 3288
spec 3278 57 3289
spec 3272 2960 3290
spec 3265 0 3291
mp 768 3292 868
spec 2197 8 2217
mp 768 3294 868
mp 873 3295 941
mp 3258 3293 3296
= 11 3255
+ 758 3083
= 57 3299
= 21 0
+ 3299 0
= 3253 3302
imp 3301 3303
imp 3300 3304
= 345 0
+ 57 345
= 3307 11
imp 3306 3308
imp 1794 3309
all 3310
spec 1800 11 1801
spec 3311 3078 3312
spec 3305 3255 3313
mp 3126 3314 3174
+ 3076 2965
+ 3075 2964
= 3317 3075
+ 3082 2970
= 3319 3082
+ 3086 2974
= 3321 3261
imp 3320 3322
imp 768 3323
= 1183 8
+ 3093 2983
= 3326 802
imp 3325 3327
imp 768 3328
all 3329
= 1185 8
= 1189 372
imp 3331 3332
imp 807 3333
all 3334
all 3335
+ 1195 833
= 3337 372
imp 3108 3338
imp 807 3339
all 3340
all 3341
all 3342
spec 849 3075 862
spec 3343 2964 3344
spec 3336 57 3345
spec 3330 3075 3346
spec 3324 0 3347
mp 768 3348 868
spec 1230 8 1243
mp 873 3350 941
mp 1065 3351 1136
mp 3318 3349 3352
= 21 3130
imp 105 3354
imp 3129 3355
spec 3142 0 3143
spec 349 3076 3357
spec 3356 2965 3358
mp 3127 3359 3168
mp 3035 3360 3073
subst 3301 3316 3255 3353 3361
mp 3298 3315 3362
subst 3254 3256 2961 3297 3363
spec 353 11 668
subst 3251 3252 2961 3364 3365
mp 3227 3250 3366
= 1 2964
spec 2659 2964 2660
spec 2664 1 2665
mp 2672 3370 2678
mp 3368 3369 3371
mp 3226 3367 3372
subst 2959 3183 2961 3225 3373
subst 2959 2961 2951 3181 3374
mp 2956 2957 3375
intro 3376
mp 2919 2954 3377
= 2927 136
imp 3379 95
all 3380
imp 3381 95
imp 2893 3382
imp 211 3383
= 114 128
imp 3385 95
all 3386
imp 3387 95
+ 345 0
= 3389 2798
imp 3390 95
all 3391
imp 3392 95
imp 109 3393
imp 3388 3394
all 3395
spec 145 0 668
spec 144 8 3397
spec 3396 2900 3398
spec 3384 0 3399
mp 196 3400 668
mp 2886 3401 668
mp 2915 3378 3402
mp 2908 2909 3403
intro 3404
mp 2887 2902 3405
intro 3406
gen 3407
gen 3408
spec 2881 362 3409
spec 2874 128 3410
mp 619 3411 668
mp 604 668 3412
mp 605 2864 3413
intro 3414
= 611 8
imp 3416 95
all 3417
imp 3418 95
s 519
+ 3420 0
= 3421 2869
imp 3422 95
all 3423
imp 3424 95
imp 3419 3425
imp 2868 3426
= 11 643
imp 3428 95
all 3429
imp 3430 95
+ 643 57
= 161 3432
imp 3433 95
all 3434
imp 3435 95
imp 109 3436
imp 3431 3437
all 3438
= 161 2888
imp 3440 95
all 3441
imp 3442 95
imp 109 3443
imp 510 3444
all 3445
all 3446
= 2889 20
imp 3448 95
all 3449
imp 3450 95
imp 3451 95
+ 128 57
+ 3453 0
= 3454 8
imp 3455 95
all 3456
imp 3457 95
imp 3458 95
= 10 3453
imp 3460 95
all 3461
imp 3462 95
imp 3459 3463
spec 233 2875 668
spec 3464 8 3465
s 734
+ 3467 0
= 3468 734
imp 3469 95
all 3470
imp 3471 95
spec 173 29 668
+ 8 20
+ 3474 2888
+ 3475 0
= 3476 734
imp 3477 95
all 3478
imp 3479 95
= 3468 3475
imp 3481 95
all 3482
imp 3483 95
s 684
+ 3485 0
+ 680 3453
= 3486 3487
imp 3488 95
all 3489
imp 3490 95
+ 3487 0
= 3492 8
imp 3493 95
all 3494
imp 3495 95
= 3486 8
imp 3497 95
all 3498
imp 3499 95
imp 3496 3500
imp 3491 3501
s 701
+ 3503 0
= 3504 20
imp 3505 95
all 3506
imp 3507 95
= 3504 8
imp 3509 95
all 3510
imp 3511 95
imp 109 3512
imp 3508 3513
all 3514
+ 16 2875
s 29
spec 126 3517 668
spec 3515 3516 3518
spec 3502 29 3519
+ 3517 1
= 3521 3516
spec 3482 1 668
+ 3467 1
= 3524 0
+ 61 3228
= 0 3475
= 3475 0
+ 61 3036
+ 758 2971
+ 54 3530
+ 3529 3531
+ 3036 3530
= 3533 3228
+ 355 748
+ 1058 3535
= 3536 749
+ 61 1058
+ 54 3535
+ 3538 3539
+ 61 749
= 3540 3541
imp 3537 3542
imp 873 3543
+ 759 778
+ 1069 3545
= 3546 8
+ 61 1069
+ 54 3545
+ 3548 3549
= 3550 802
imp 3547 3551
imp 873 3552
all 3553
+ 773 1903
+ 1082 3555
= 3556 8
+ 61 1082
+ 54 3555
+ 3558 3559
= 3560 372
imp 3557 3561
imp 892 3562
all 3563
all 3564
+ 1098 113
= 3566 8
+ 61 1098
+ 3568 906
= 3569 372
imp 3567 3570
imp 892 3571
all 3572
all 3573
all 3574
spec 922 3036 935
spec 3575 3530 3576
spec 3565 57 3577
spec 3554 3228 3578
spec 3544 0 3579
mp 873 3580 941
= 2981 748
= 2985 3194
imp 3582 3583
imp 873 3584
= 2993 802
imp 2991 3586
imp 873 3587
all 3588
+ 1081 1903
= 3590 8
+ 54 1903
+ 1196 3592
= 3593 372
imp 3591 3594
imp 892 3595
all 3596
all 3597
+ 1097 113
= 3599 8
+ 1205 906
= 3601 372
imp 3600 3602
imp 892 3603
all 3604
all 3605
all 3606
spec 922 2970 935
spec 3607 2971 3608
spec 3598 57 3609
spec 3589 2971 3610
spec 3585 8 3611
mp 873 3612 941
spec 3017 20 3029
mp 768 3614 868
mp 768 3615 868
mp 2973 3613 3616
mp 3534 3581 3617
= 2875 3531
= 16 3529
+ 745 1058
= 3474 3621
+ 3621 0
= 3475 3623
imp 3043 3624
imp 3622 3625
= 680 8
= 3453 0
= 3487 11
imp 3628 3629
imp 3627 3630
all 3631
= 671 8
+ 671 20
= 3634 11
imp 281 3635
imp 3633 3636
all 3637
all 3638
spec 351 16 668
spec 3639 2875 3640
spec 3632 3529 3641
spec 3626 3531 3642
= 3474 0
+ 758 2970
+ 61 3645
+ 54 3036
+ 3646 3647
+ 3645 3036
= 3649 3036
+ 1279 1058
= 3651 1058
+ 61 1279
+ 54 1058
+ 3653 3654
= 3655 3538
imp 3652 3656
imp 873 3657
+ 1286 1069
= 3659 8
+ 1343 1143
= 3661 802
imp 3660 3662
imp 873 3663
all 3664
+ 1297 1082
= 3666 8
+ 1351 1151
= 3668 372
imp 3667 3669
imp 892 3670
all 3671
all 3672
+ 1309 113
= 3674 8
+ 1360 906
= 3676 372
imp 3675 3677
imp 892 3678
all 3679
all 3680
all 3681
spec 922 3645 935
spec 3682 3036 3683
spec 3673 57 3684
spec 3665 3036 3685
spec 3658 0 3686
mp 873 3687 941
+ 2970 2970
= 3689 2970
+ 1057 1057
= 3691 1057
+ 3195 2983
= 3693 2983
imp 3692 3694
imp 768 3695
+ 1068 1068
= 3697 8
+ 1381 1188
= 3699 802
imp 3698 3700
imp 768 3701
all 3702
+ 1081 1081
= 3704 8
+ 1386 1196
= 3706 372
imp 3705 3707
imp 807 3708
all 3709
all 3710
+ 1392 833
= 3712 372
imp 3600 3713
imp 807 3714
all 3715
all 3716
all 3717
spec 849 2970 862
spec 3718 2970 3719
spec 3711 57 3720
spec 3703 2970 3721
spec 3696 8 3722
mp 768 3723 868
+ 1226 1226
= 3725 1226
imp 1065 3726
imp 1065 3727
= 3725 1089
imp 1231 3729
imp 1065 3730
all 3731
= 3725 372
imp 1231 3733
imp 1094 3734
all 3735
all 3736
+ 1226 906
= 3738 372
imp 1007 3739
imp 1094 3740
all 3741
all 3742
all 3743
spec 1129 1 1130
spec 3744 1 3745
spec 3737 1 3746
spec 3732 1 3747
spec 3728 20 3748
mp 1065 3749 1136
mp 1065 3750 1136
mp 3690 3724 3751
mp 3650 3688 3752
= 8 3647
= 0 3646
= 8 1280
+ 1280 0
= 3474 3757
imp 281 3758
imp 3756 3759
= 680 11
imp 1254 3761
imp 40 3762
all 3763
spec 350 8 3048
spec 3764 3646 3765
spec 3760 3647 3766
= 0 1280
= 1280 0
+ 0 3645
= 1510 11
= 1279 0
+ 1 2970
= 1516 5
= 1057 0
= 1057 2
refl 2970
law 3777
subst 3776 355 1 1468 3778
subst 3775 1064 1 1515 3779
refl 3773
law 3781
subst 3774 2970 1 3780 3782
+ 0 1057
= 1279 3784
refl 3645
law 3786
subst 3785 758 1 1479 3787
subst 3772 3773 1064 3783 3788
subst 3772 1064 1 1515 3789
refl 3770
law 3791
subst 3771 3645 1 3790 3792
+ 0 1279
= 1280 3794
refl 3646
law 3796
subst 3795 61 0 1876 3797
subst 3769 3770 2 3793 3798
subst 3769 2 0 1854 3799
subst 3768 3646 0 3800 3797
mp 3755 3767 3801
= 0 1059
= 1059 0
+ 1 3036
= 1570 5
= 1058 0
= 1577 28
refl 3055
law 3809
subst 3808 2970 1 3780 3810
= 1058 3784
refl 3036
law 3813
subst 3812 745 8 1541 3814
subst 3807 3055 1507 3811 3815
subst 3807 1507 8 1509 3816
refl 3805
law 3818
subst 3806 3036 8 3817 3819
+ 0 1058
= 1059 3821
refl 3647
law 3823
subst 3822 54 1 1490 3824
subst 3804 3805 1501 3820 3825
subst 3804 1501 8 1502 3826
subst 3803 3647 8 3827 3824
mp 3754 3802 3828
subst 3644 3648 3529 3753 3829
mp 3620 3643 3830
+ 54 3128
+ 54 3299
+ 3832 3833
+ 3128 3299
= 3835 3530
+ 1054 761
= 3837 3535
+ 54 1054
+ 54 761
+ 3839 3840
= 3841 3539
imp 3838 3842
imp 1065 3843
+ 1066 775
= 3845 8
+ 1342 877
= 3847 1089
imp 3846 3848
imp 1065 3849
all 3850
+ 1079 795
= 3852 8
+ 1350 886
= 3854 372
imp 3853 3855
imp 1094 3856
all 3857
all 3858
+ 1095 113
= 3860 8
+ 1359 906
= 3862 372
imp 3861 3863
imp 1094 3864
all 3865
all 3866
all 3867
spec 1129 3128 1130
spec 3868 3299 3869
spec 3859 1 3870
spec 3851 3530 3871
spec 3844 0 3872
mp 1065 3873 1136
= 3095 2984
imp 944 3875
imp 1065 3876
= 3101 1089
imp 3100 3878
imp 1065 3879
all 3880
+ 1195 957
= 3882 372
imp 955 3883
imp 1094 3884
all 3885
all 3886
+ 809 113
= 3888 8
+ 1204 906
= 3890 372
imp 3889 3891
imp 1094 3892
all 3893
all 3894
all 3895
spec 1129 3082 1130
spec 3896 3083 3897
spec 3887 1 3898
spec 3881 2971 3899
spec 3877 8 3900
mp 1065 3901 1136
spec 995 20 1018
mp 873 3903 941
mp 768 3904 868
mp 3085 3902 3905
mp 3836 3874 3906
= 57 3833
= 20 3832
= 113 1277
+ 1277 0
= 2888 3911
imp 1806 3912
imp 3910 3913
= 3453 11
imp 1806 3915
imp 2627 3916
all 3917
spec 2638 57 2639
spec 3918 3832 3919
spec 3914 3833 3920
= 0 1277
= 1277 0
+ 1 3128
= 1446 5
= 1054 0
= 1450 5
= 754 0
= 754 2
refl 3082
law 3930
subst 3929 746 20 1584 3931
subst 3928 1574 20 1576 3932
refl 3150
law 3934
subst 3927 3082 20 3933 3935
+ 0 754
= 1054 3937
refl 3128
law 3939
subst 3938 758 1 1479 3940
subst 3926 3150 1564 3936 3941
subst 3926 1564 20 1565 3942
refl 3924
law 3944
subst 3925 3128 20 3943 3945
+ 0 1054
= 1277 3947
refl 3832
law 3949
subst 3948 54 1 1490 3950
subst 3923 3924 1564 3946 3951
subst 3923 1564 20 1565 3952
subst 3922 3832 20 3953 3950
mp 3909 3921 3954
spec 1809 3299 1811
= 57 3083
spec 1815 3083 1821
spec 1825 57 1831
mp 1833 3959 1844
mp 3957 3958 3960
mp 3300 3956 3961
mp 3908 3955 3962
subst 3043 3834 3531 3907 3963
mp 3619 3831 3964
subst 3528 3532 3526 3618 3965
refl 3516
law 3967
subst 3527 3516 3526 3966 3968
+ 54 3645
+ 3526 3970
+ 3228 3645
= 3972 3228
+ 54 1279
+ 3541 3974
= 3975 3541
imp 1948 3976
imp 873 3977
= 1949 8
= 1951 802
imp 3979 3980
imp 873 3981
all 3982
= 1958 372
imp 1956 3984
imp 892 3985
all 3986
all 3987
+ 1916 113
= 3989 8
+ 1965 906
= 3991 372
imp 3990 3992
imp 892 3993
all 3994
all 3995
all 3996
spec 922 3228 935
spec 3997 3645 3998
spec 3988 57 3999
spec 3983 3228 4000
spec 3978 0 4001
mp 873 4002 941
= 3196 3194
imp 1989 4004
imp 873 4005
= 1992 802
imp 3201 4007
imp 873 4008
all 4009
= 1999 372
imp 1997 4011
imp 892 4012
all 4013
all 4014
+ 1915 113
= 4016 8
+ 2006 906
= 4018 372
imp 4017 4019
imp 892 4020
all 4021
all 4022
all 4023
spec 922 2971 935
spec 4024 2970 4025
spec 4015 57 4026
spec 4010 2971 4027
spec 4006 8 4028
mp 873 4029 941
spec 2032 20 2052
mp 873 4031 941
mp 873 4032 941
mp 3187 4030 4033
mp 3973 4003 4034
= 1 3970
= 3517 3526
= 3467 750
+ 750 0
= 3524 4039
imp 2063 4040
imp 4038 4041
= 3485 8
+ 3485 1
= 4044 11
imp 2063 4045
imp 4043 4046
all 4047
= 3503 8
+ 3503 20
= 4050 11
imp 281 4051
imp 4049 4052
all 4053
all 4054
spec 351 3517 668
spec 4055 1 4056
spec 4048 3526 4057
spec 4042 3970 4058
= 3467 0
+ 57 29
+ 57 734
= 4062 0
+ 745 3082
+ 61 4064
+ 3833 4065
+ 3299 4064
= 4067 3228
+ 61 755
+ 3840 4069
= 4070 3541
imp 2123 4071
imp 768 4072
= 2124 8
= 2126 802
imp 4074 4075
imp 768 4076
all 4077
= 2132 372
imp 2131 4079
imp 807 4080
all 4081
all 4082
+ 814 113
= 4084 8
+ 896 833
= 4086 372
imp 4085 4087
imp 807 4088
all 4089
all 4090
all 4091
spec 849 3299 862
spec 4092 4064 4093
spec 4083 57 4094
spec 4078 3228 4095
spec 4073 0 4096
mp 768 4097 868
= 3268 3194
imp 2159 4099
imp 768 4100
= 2162 802
imp 3273 4102
imp 768 4103
all 4104
= 2168 372
imp 2167 4106
imp 807 4107
all 4108
all 4109
+ 813 113
= 4111 8
+ 966 833
= 4113 372
imp 4112 4114
imp 807 4115
all 4116
all 4117
all 4118
spec 849 3083 862
spec 4119 3082 4120
spec 4110 57 4121
spec 4105 2971 4122
spec 4101 8 4123
mp 768 4124 868
spec 2197 20 2217
mp 768 4126 868
mp 873 4127 941
mp 3260 4125 4128
mp 4068 4098 4129
= 29 4065
= 734 0
+ 762 0
= 4062 4133
imp 4132 4134
imp 1805 4135
+ 57 684
= 4137 11
imp 1053 4138
imp 1794 4139
all 4140
spec 1800 29 1801
spec 4141 3833 4142
spec 4136 4065 4143
mp 3908 4144 3962
+ 61 3128
+ 4146 3647
+ 3128 3036
= 4148 4064
+ 61 1054
+ 4150 3654
= 4151 4069
imp 1139 4152
imp 873 4153
= 1140 8
= 1144 802
imp 4155 4156
imp 873 4157
all 4158
= 1152 372
imp 1149 4160
imp 892 4161
all 4162
all 4163
+ 1159 906
= 4165 372
imp 3861 4166
imp 892 4167
all 4168
all 4169
all 4170
spec 922 3128 935
spec 4171 3036 4172
spec 4164 57 4173
spec 4159 4064 4174
spec 4154 0 4175
mp 873 4176 941
= 3326 3267
imp 1184 4178
imp 768 4179
= 1189 802
imp 3331 4181
imp 768 4182
all 4183
= 1197 372
imp 1194 4185
imp 807 4186
all 4187
all 4188
+ 1204 833
= 4190 372
imp 3889 4191
imp 807 4192
all 4193
all 4194
all 4195
spec 849 3082 862
spec 4196 2970 4197
spec 4189 57 4198
spec 4184 3082 4199
spec 4180 8 4200
mp 768 4201 868
spec 1230 20 1243
mp 873 4203 941
mp 1065 4204 1136
mp 3320 4202 4205
mp 4149 4177 4206
= 28 4146
= 136 1055
+ 1055 0
= 734 4210
imp 281 4211
imp 4209 4212
= 134 8
= 684 11
imp 1254 4215
imp 4214 4216
all 4217
+ 700 20
= 4219 11
imp 281 4220
imp 1259 4221
all 4222
all 4223
spec 351 28 668
spec 4224 8 4225
spec 4218 4146 4226
spec 4213 3647 4227
= 136 0
+ 3832 3646
+ 3128 3645
= 4231 3128
+ 3839 3653
= 4233 4150
imp 1339 4234
imp 768 4235
= 1340 8
= 1344 802
imp 4237 4238
imp 768 4239
all 4240
= 1352 372
imp 1349 4242
imp 807 4243
all 4244
all 4245
+ 1359 833
= 4247 372
imp 3861 4248
imp 807 4249
all 4250
all 4251
all 4252
spec 849 3128 862
spec 4253 3645 4254
spec 4246 57 4255
spec 4241 3128 4256
spec 4236 0 4257
mp 768 4258 868
+ 3093 3195
= 4260 3093
imp 1184 4261
imp 1065 4262
= 1382 1089
imp 3331 4264
imp 1065 4265
all 4266
= 1387 372
imp 1194 4268
imp 1094 4269
all 4270
all 4271
spec 3896 2970 3897
spec 4272 1 4273
spec 4267 3082 4274
spec 4263 8 4275
mp 1065 4276 1136
mp 3320 4277 4205
mp 4232 4259 4278
= 136 3911
imp 105 4280
imp 3910 4281
spec 2638 0 2639
spec 3141 3832 4283
spec 4282 3646 4284
mp 3909 4285 3954
mp 3755 4286 3801
subst 4229 4230 4146 4279 4287
mp 4208 4228 4288
mp 3754 4289 3828
subst 4132 4147 4065 4207 4290
mp 4131 4145 4291
subst 4063 4066 3526 4130 4292
spec 353 29 668
subst 4060 4061 3526 4293 4294
mp 4037 4059 4295
= 1 3645
spec 2659 3645 2660
= 1 2970
spec 2664 2970 2665
spec 2669 1 2670
mp 2672 4301 2678
mp 4299 4300 4302
mp 4297 4298 4303
mp 4036 4296 4304
subst 3525 3971 3526 4035 4305
subst 3525 3526 3516 3969 4306
mp 3522 3523 4307
intro 4308
mp 3484 3520 4309
+ 3474 0
= 4311 136
imp 4312 95
all 4313
imp 4314 95
= 681 134
imp 4316 95
all 4317
imp 4318 95
+ 134 8
= 3492 4320
imp 4321 95
all 4322
imp 4323 95
imp 3458 4324
imp 4319 4325
+ 671 0
= 4327 700
imp 4328 95
all 4329
imp 4330 95
+ 3634 0
+ 700 8
= 4332 4333
imp 4334 95
all 4335
imp 4336 95
imp 109 4337
imp 4331 4338
all 4339
+ 695 0
= 4341 113
imp 4342 95
all 4343
imp 4344 95
+ 696 0
= 4346 136
imp 4347 95
all 4348
imp 4349 95
imp 109 4350
imp 4345 4351
all 4352
all 4353
spec 145 16 668
spec 4354 28 4355
spec 4340 2875 4356
spec 4326 8 4357
= 681 2798
imp 4359 95
all 4360
imp 4361 95
imp 122 4362
imp 661 4363
= 3389 2806
imp 4365 95
all 4366
imp 4367 95
imp 109 4368
imp 586 4369
all 4370
spec 144 20 3397
spec 4371 8 4372
spec 4364 0 4373
mp 510 4374 668
mp 109 4375 668
mp 4315 4358 4376
mp 3451 4377 668
mp 3480 4310 4378
mp 3472 3473 4379
intro 4380
mp 3452 3466 4381
intro 4382
intro 4383
gen 4384
gen 4385
gen 4386
spec 3447 362 4387
spec 3439 237 4388
spec 3427 128 4389
mp 619 4390 668
mp 610 4391 668
mp 598 668 4392
mp 599 3415 4393
intro 4394
= 11 2869
imp 4396 95
all 4397
imp 4398 95
imp 2868 4399
= 11 2875
imp 4401 95
all 4402
imp 4403 95
imp 196 4404
all 4405
s 2875
+ 4407 0
= 4408 8
imp 4409 95
all 4410
imp 4411 95
imp 4412 95
s 2888
+ 4414 0
= 4415 8
imp 4416 95
all 4417
imp 4418 95
imp 4419 95
= 11 2888
imp 4421 95
all 4422
imp 4423 95
imp 4420 4424
spec 343 2900 668
spec 4425 0 4426
+ 8 4407
+ 4428 0
= 4429 21
imp 4430 95
all 4431
imp 4432 95
= 2904 4428
imp 4434 95
all 4435
imp 4436 95
+ 20 4414
= 2921 4438
imp 4439 95
all 4440
imp 4441 95
+ 4438 0
= 4443 8
imp 4444 95
all 4445
imp 4446 95
imp 4447 2935
imp 4442 4448
s 2900
+ 0 4450
spec 2950 4451 2952
spec 4449 11 4452
+ 12 57
= 4454 4451
spec 4435 57 668
+ 2903 57
= 4457 0
s 57
+ 745 4459
+ 61 4460
= 0 4428
= 4428 0
+ 54 4460
+ 2965 4464
+ 2964 4460
= 4466 4460
+ 746 4459
+ 2970 4468
= 4469 4468
+ 54 4468
+ 2974 4471
+ 61 4468
= 4472 4473
imp 4470 4474
imp 873 4475
+ 747 4459
+ 1057 4477
= 4478 8
+ 54 4477
+ 2983 4480
= 4481 802
imp 4479 4482
imp 873 4483
all 4484
+ 769 4459
+ 1068 4486
= 4487 8
+ 54 4486
+ 1188 4489
= 4490 372
imp 4488 4491
imp 892 4492
all 4493
all 4494
spec 3007 4460 3008
spec 4495 57 4496
spec 4485 4460 4497
spec 4476 0 4498
mp 873 4499 941
+ 1 4459
= 4501 4459
+ 61 4459
+ 1226 4503
= 4504 4503
imp 4502 4505
imp 768 4506
= 4501 8
= 4504 802
imp 4508 4509
imp 768 4510
all 4511
= 4504 372
imp 4508 4513
imp 807 4514
all 4515
all 4516
spec 2611 4459 2612
spec 4517 57 4518
spec 4512 4459 4519
spec 4507 8 4520
mp 768 4521 868
spec 6 4459 668
mp 4502 4522 4523
mp 4467 4500 4524
= 4450 4464
= 4407 0
= 4428 3039
imp 4527 4528
imp 3037 4529
= 4414 0
= 4438 11
imp 4531 4532
imp 40 4533
all 4534
spec 350 4450 3048
spec 4535 2965 4536
spec 4530 4464 4537
mp 3035 4538 3073
+ 57 2900
+ 57 2875
= 4541 0
+ 3078 2966
+ 3077 2960
= 4544 4460
+ 3083 2971
= 4546 4468
+ 3087 2975
= 4548 4471
imp 4547 4549
imp 1065 4550
+ 760 748
= 4552 8
+ 3094 2984
= 4554 1089
imp 4553 4555
imp 1065 4556
all 4557
+ 774 778
= 4559 8
+ 948 2992
= 4561 372
imp 4560 4562
imp 1094 4563
all 4564
all 4565
+ 957 906
= 4567 372
imp 3280 4568
imp 1094 4569
all 4570
all 4571
all 4572
spec 1129 3077 1130
spec 4573 2960 4574
spec 4566 1 4575
spec 4558 4460 4576
spec 4551 0 4577
mp 1065 4578 1136
+ 57 57
= 4580 4459
+ 990 992
= 4582 4503
imp 4581 4583
imp 768 4584
= 4580 8
= 4582 802
imp 4586 4587
imp 768 4588
all 4589
= 4582 372
imp 4586 4591
imp 807 4592
all 4593
all 4594
spec 2213 57 2214
spec 4595 57 4596
spec 4590 4459 4597
spec 4585 8 4598
mp 768 4599 868
= 4580 0
s 872
= 4602 185
refl 4602
law 4604
subst 4603 872 57 941 4605
addS 57 1
law 4607
subst 4601 4602 4459 4606 4608
mp 4581 4600 4609
mp 4545 4579 4610
= 4541 3302
imp 3038 4612
imp 3300 4613
+ 57 2888
= 4615 11
imp 3043 4616
imp 1794 4617
all 4618
spec 1800 2900 1801
spec 4619 3078 4620
spec 4614 2966 4621
mp 3126 4622 3174
mp 3034 4623 3176
subst 4542 4543 4464 4611 4624
spec 353 2900 668
subst 4527 4540 4464 4625 4626
mp 4526 4539 4627
subst 4463 4465 4461 4525 4628
refl 4451
law 4630
subst 4462 4451 4461 4629 4631
+ 2961 3078
+ 2960 3077
= 4634 4460
+ 2971 3083
= 4636 4468
+ 2977 3087
= 4638 4473
imp 4637 4639
imp 873 4640
+ 748 760
= 4642 8
+ 3194 3094
= 4644 802
imp 4643 4645
imp 873 4646
all 4647
+ 778 774
= 4649 8
+ 950 948
= 4651 372
imp 4650 4652
imp 892 4653
all 4654
all 4655
spec 3215 3077 3216
spec 4656 57 4657
spec 4648 4460 4658
spec 4641 0 4659
mp 873 4660 941
+ 992 990
= 4662 4503
imp 4581 4663
imp 873 4664
= 4662 802
imp 4586 4666
imp 873 4667
all 4668
= 4662 372
imp 4586 4670
imp 892 4671
all 4672
all 4673
spec 2048 57 2049
spec 4674 57 4675
spec 4669 4459 4676
spec 4665 8 4677
mp 873 4678 941
mp 4581 4679 4609
mp 4635 4661 4680
= 4457 3230
imp 1806 4682
imp 3229 4683
+ 2920 57
= 4685 11
imp 1806 4686
imp 3234 4687
all 4688
spec 3246 57 3247
spec 4689 2961 4690
spec 4684 3078 4691
mp 3227 4692 3366
mp 3126 4693 3174
subst 4458 4633 4461 4681 4694
subst 4458 4461 4451 4632 4695
mp 4455 4456 4696
intro 4697
mp 4437 4453 4698
= 4443 136
imp 4700 95
all 4701
imp 4702 95
imp 4419 4703
imp 211 4704
spec 3396 4450 3398
spec 4705 0 4706
mp 196 4707 668
mp 4412 4708 668
mp 4433 4699 4709
mp 2908 2909 4710
intro 4711
mp 4413 4427 4712
intro 4713
gen 4714
gen 4715
spec 4406 362 4716
spec 4400 128 4717
mp 619 4718 668
mp 561 668 4719
mp 183 4395 4720
intro 4721
= 611 2869
imp 4723 95
all 4724
imp 4725 95
imp 3419 4726
imp 2868 4727
= 28 3432
imp 4729 95
all 4730
imp 4731 95
imp 109 4732
imp 3431 4733
all 4734
= 28 2888
imp 4736 95
all 4737
imp 4738 95
imp 109 4739
imp 510 4740
all 4741
all 4742
= 4415 20
imp 4744 95
all 4745
imp 4746 95
imp 4747 95
s 3453
+ 4749 0
= 4750 8
imp 4751 95
all 4752
imp 4753 95
imp 4754 95
= 11 3453
imp 4756 95
all 4757
imp 4758 95
imp 4755 4759
spec 343 2875 668
spec 4760 8 4761
+ 3474 4414
+ 4763 0
= 4764 734
imp 4765 95
all 4766
imp 4767 95
= 3468 4763
imp 4769 95
all 4770
imp 4771 95
+ 680 4749
= 3486 4773
imp 4774 95
all 4775
imp 4776 95
+ 4773 0
= 4778 8
imp 4779 95
all 4780
imp 4781 95
imp 4782 3500
imp 4777 4783
+ 16 4407
spec 3515 4785 3518
spec 4784 29 4786
+ 3517 57
= 4788 4785
spec 4770 57 668
+ 3467 57
= 4791 0
+ 745 4468
+ 61 4793
= 0 4763
= 4763 0
+ 758 4468
+ 54 4797
+ 3529 4798
+ 3036 4797
= 4800 4793
+ 355 4477
+ 1058 4802
+ 746 4477
= 4803 4804
+ 54 4802
+ 3538 4806
+ 61 4804
= 4807 4808
imp 4805 4809
imp 873 4810
+ 759 4486
+ 1069 4812
= 4813 8
+ 54 4812
+ 3548 4815
= 4816 802
imp 4814 4817
imp 873 4818
all 4819
+ 789 4459
+ 773 4821
+ 1082 4822
= 4823 8
+ 54 4822
+ 3558 4825
= 4826 372
imp 4824 4827
imp 892 4828
all 4829
all 4830
spec 3575 4797 3576
spec 4831 57 4832
spec 4820 4793 4833
spec 4811 0 4834
mp 873 4835 941
= 4478 4477
+ 61 4477
= 4481 4838
imp 4837 4839
imp 873 4840
= 4490 802
imp 4488 4842
imp 873 4843
all 4844
+ 1081 4821
= 4846 8
+ 54 4821
+ 1196 4848
= 4849 372
imp 4847 4850
imp 892 4851
all 4852
all 4853
spec 3607 4468 3608
spec 4854 57 4855
spec 4845 4468 4856
spec 4841 8 4857
mp 873 4858 941
spec 4507 20 4520
mp 768 4860 868
mp 4502 4861 4523
mp 4470 4859 4862
mp 4801 4836 4863
= 4407 4798
= 4763 3623
imp 4531 4866
imp 3622 4867
= 4749 0
= 4773 11
imp 4869 4870
imp 3627 4871
all 4872
spec 3639 4407 3640
spec 4873 3529 4874
spec 4868 4798 4875
mp 3620 4876 3830
= 4615 0
+ 3833 3531
+ 3299 3530
= 4880 4797
+ 761 3535
= 4882 4802
+ 3840 3539
= 4884 4806
imp 4883 4885
imp 1065 4886
+ 775 3545
= 4888 8
+ 877 3549
= 4890 1089
imp 4889 4891
imp 1065 4892
all 4893
+ 795 3555
= 4895 8
+ 886 3559
= 4897 372
imp 4896 4898
imp 1094 4899
all 4900
all 4901
+ 896 906
= 4903 372
imp 4085 4904
imp 1094 4905
all 4906
all 4907
all 4908
spec 1129 3299 1130
spec 4909 3530 4910
spec 4902 1 4911
spec 4894 4797 4912
spec 4887 0 4913
mp 1065 4914 1136
= 4552 4477
= 4554 4480
imp 4916 4917
imp 1065 4918
= 4561 1089
imp 4560 4920
imp 1065 4921
all 4922
+ 794 1903
= 4924 8
+ 957 3592
= 4926 372
imp 4925 4927
imp 1094 4928
all 4929
all 4930
+ 966 906
= 4932 372
imp 4112 4933
imp 1094 4934
all 4935
all 4936
all 4937
spec 1129 3083 1130
spec 4938 2971 4939
spec 4931 1 4940
spec 4923 4468 4941
spec 4919 8 4942
mp 1065 4943 1136
spec 4585 20 4598
mp 768 4945 868
mp 4581 4946 4609
mp 4547 4944 4947
mp 4881 4915 4948
= 4615 4133
imp 3043 4950
imp 1805 4951
+ 57 3453
= 4953 11
imp 3628 4954
imp 1794 4955
all 4956
spec 1800 2875 1801
spec 4957 3833 4958
spec 4952 3531 4959
mp 3908 4960 3962
mp 3619 4961 3964
subst 4878 4879 4798 4949 4962
spec 353 2875 668
subst 4531 4541 4798 4963 4964
mp 4865 4877 4965
subst 4796 4799 4794 4864 4966
refl 4785
law 4968
subst 4795 4785 4794 4967 4969
+ 3526 3833
+ 3228 3299
= 4972 4793
+ 749 761
= 4974 4804
+ 3541 3840
= 4976 4808
imp 4975 4977
imp 873 4978
+ 779 775
= 4980 8
+ 879 877
= 4982 802
imp 4981 4983
imp 873 4984
all 4985
+ 1904 795
= 4987 8
+ 1957 886
= 4989 372
imp 4988 4990
imp 892 4991
all 4992
all 4993
spec 3997 3299 3998
spec 4994 57 4995
spec 4986 4793 4996
spec 4979 0 4997
mp 873 4998 941
= 4642 4477
= 4644 4838
imp 5000 5001
imp 873 5002
= 4651 802
imp 4650 5004
imp 873 5005
all 5006
+ 1903 794
= 5008 8
+ 1998 957
= 5010 372
imp 5009 5011
imp 892 5012
all 5013
all 5014
spec 4024 3083 4025
spec 5015 57 5016
spec 5007 4468 5017
spec 5003 8 5018
mp 873 5019 941
spec 4665 20 4677
mp 873 5021 941
mp 4581 5022 4609
mp 4637 5020 5023
mp 4973 4999 5024
= 4791 4039
imp 1806 5026
imp 4038 5027
+ 3485 57
= 5029 11
imp 1806 5030
imp 4043 5031
all 5032
spec 4055 57 4056
spec 5033 3526 5034
spec 5028 3833 5035
mp 4037 5036 4295
mp 3908 5037 3962
subst 4792 4971 4794 5025 5038
subst 4792 4794 4785 4970 5039
mp 4789 4790 5040
intro 5041
mp 4772 4787 5042
= 4778 4320
imp 5044 95
all 5045
imp 5046 95
imp 4754 5047
imp 4319 5048
spec 4340 4407 4356
spec 5049 8 5050
mp 4315 5051 4376
mp 4747 5052 668
mp 4768 5043 5053
mp 3472 3473 5054
intro 5055
mp 4748 4762 5056
intro 5057
intro 5058
gen 5059
gen 5060
gen 5061
spec 4743 362 5062
spec 4735 237 5063
spec 4728 128 5064
mp 619 5065 668
mp 610 5066 668
mp 548 668 5067
mp 444 4722 5068
intro 5069
= 221 2869
imp 5071 95
all 5072
imp 5073 95
imp 2868 5074
= 221 2875
imp 5076 95
all 5077
imp 5078 95
imp 196 5079
all 5080
= 2882 1
imp 5082 95
all 5083
imp 5084 95
imp 5085 95
spec 2899 1 2901
= 221 1
imp 5088 95
all 5089
imp 5090 95
spec 173 1 668
= 221 2888
imp 5093 95
all 5094
imp 5095 95
imp 2893 225
imp 5096 5097
imp 109 225
imp 471 5099
all 5100
spec 126 57 668
spec 5101 2900 5102
spec 5098 1 5103
= 1614 2900
spec 5077 8 668
= 1795 0
= 0 2875
refl 2900
law 5109
subst 5108 2900 2966 3176 5110
+ 3078 3076
+ 3087 3086
= 5113 2975
imp 3260 5114
imp 1065 5115
+ 3094 3093
= 5117 1089
imp 3266 5118
imp 1065 5119
all 5120
+ 948 1187
= 5122 372
imp 3273 5123
imp 1094 5124
all 5125
all 5126
spec 4573 3075 4574
spec 5127 1 5128
spec 5121 2960 5129
spec 5116 0 5130
mp 1065 5131 1136
mp 3258 5132 3296
= 1795 3302
imp 281 5134
imp 3300 5135
= 1767 11
imp 1254 5137
imp 1794 5138
all 5139
spec 1800 8 1801
spec 5140 3078 5141
spec 5136 3076 5142
= 872 0
+ 3078 3182
+ 3077 2964
= 5146 3077
+ 3083 2970
= 5148 3083
+ 3087 3188
= 5150 3087
imp 5149 5151
imp 1065 5152
= 1714 8
+ 3094 3195
= 5155 1089
imp 5154 5156
imp 1065 5157
all 5158
= 1716 8
= 1718 372
imp 5160 5161
imp 1094 5162
all 5163
all 5164
spec 4573 2964 4574
spec 5165 1 5166
spec 5159 3077 5167
spec 5153 0 5168
mp 1065 5169 1136
spec 1756 8 1779
mp 1065 5171 1136
mp 873 5172 941
mp 5147 5170 5173
= 872 3302
imp 2063 5175
imp 3300 5176
= 872 11
imp 2063 5178
imp 1794 5179
all 5180
spec 1800 1 1801
spec 5181 3078 5182
spec 5177 3182 5183
mp 3126 5184 3174
mp 3226 5185 3372
subst 5144 5145 3078 5174 5186
spec 353 1 668
subst 1806 872 3078 5187 5188
mp 3126 5143 5189
mp 3127 5190 3168
subst 5107 5112 2966 5133 5191
subst 5107 2966 2900 5111 5192
mp 5105 5106 5193
intro 5194
mp 5079 5104 5195
mp 5085 5196 668
mp 5091 5092 5197
intro 5198
mp 5086 5087 5199
intro 5200
gen 5201
gen 5202
spec 5081 362 5203
spec 5075 128 5204
mp 619 5205 668
mp 524 668 5206
mp 533 5070 5207
intro 5208
mp 528 5209 5207
intro 5210
= 540 1
= 128 128
imp 5212 5213
* 520 0
+ 5215 237
= 5216 237
imp 5217 95
all 5218
imp 5219 95
imp 5220 95
imp 604 5221
imp 5222 95
imp 524 5223
imp 5224 95
imp 5214 5225
imp 5226 95
imp 5212 605
+ 5215 113
= 5229 237
imp 5230 95
all 5231
imp 5232 95
imp 5233 95
imp 533 5234
imp 5235 95
imp 524 5236
imp 5237 95
imp 5228 5238
imp 5239 95
= 520 1
imp 5241 599
= 236 2869
imp 5243 95
all 5244
imp 5245 95
* 2869 0
+ 5247 128
= 5248 362
imp 5249 95
all 5250
imp 5251 95
imp 5252 95
imp 5246 5253
imp 5254 95
imp 5074 5255
imp 5256 95
imp 5242 5257
imp 5258 95
imp 5241 620
+ 5247 8
= 5261 362
imp 5262 95
all 5263
imp 5264 95
imp 5265 95
imp 2873 5266
imp 5267 95
imp 5074 5268
imp 5269 95
imp 5260 5270
imp 5271 95
imp 5272 1254
imp 5259 5273
= 2869 1
= 8 362
imp 5275 5276
= 221 3432
imp 5278 95
all 5279
imp 5280 95
* 3432 0
+ 5282 20
= 5283 519
imp 5284 95
all 5285
imp 5286 95
imp 5287 95
imp 3436 5288
imp 5289 95
imp 5281 5290
imp 5291 95
imp 5277 5292
imp 5293 95
imp 5275 638
= 10 3432
imp 5296 95
all 5297
imp 5298 95
+ 5282 8
= 5300 519
imp 5301 95
all 5302
imp 5303 95
imp 5304 95
imp 5299 5305
imp 5306 95
imp 5281 5307
imp 5308 95
imp 5295 5309
imp 5310 95
imp 5311 105
imp 5294 5312
all 5313
= 8 519
imp 293 5315
= 305 628
imp 5317 95
all 5318
imp 5319 95
imp 5320 95
imp 303 5321
imp 5322 95
imp 299 5323
imp 5324 95
imp 5316 5325
imp 5326 95
= 0 519
imp 293 5328
= 323 628
imp 5330 95
all 5331
imp 5332 95
imp 5333 95
imp 322 5334
imp 5335 95
imp 299 5336
imp 5337 95
imp 5329 5338
imp 5339 95
imp 5340 105
imp 5327 5341
all 5342
all 5343
spec 339 128 668
spec 5344 540 5345
spec 5314 20 5346
spec 5274 128 5347
mp 5240 5348 668
refl 128
law 5350
intro 5351
mp 5214 668 5352
mp 604 668 668
* 540 1
+ 5355 128
= 5356 128
spec 5218 1 668
* 520 1
+ 5359 237
= 5360 0
+ 1 128
spec 6 128 668
+ 0 237
= 5360 5364
= 5359 0
+ 57 362
* 5367 1
mul0 5367
law 5369
= 5359 51
+ 0 519
= 611 5372
spec 18 362 668
spec 5373 57 5374
refl 5355
law 5376
subst 5371 540 5367 5375 5377
subst 5366 5368 1 5370 5378
refl 5356
law 5380
subst 5365 5355 1 5379 5381
subst 5361 5362 128 5363 5382
mp 5357 5358 5383
intro 5384
mp 5220 5354 5385
intro 5386
intro 5387
mp 5224 5353 5388
intro 5389
mp 5227 5349 5390
intro 5391
mp 606 5211 5392
intro 5393
= 237 237
imp 5212 5395
+ 5215 362
= 5397 362
imp 5398 95
all 5399
imp 5400 95
imp 5401 95
imp 598 5402
imp 5403 95
imp 524 5404
imp 5405 95
imp 5396 5406
imp 5407 95
imp 5212 599
+ 5215 128
= 5410 362
imp 5411 95
all 5412
imp 5413 95
imp 5414 95
imp 528 5415
imp 5416 95
imp 524 5417
imp 5418 95
imp 5409 5419
imp 5420 95
= 128 362
imp 5241 5422
= 572 2869
imp 5424 95
all 5425
imp 5426 95
+ 5247 237
= 5428 519
imp 5429 95
all 5430
imp 5431 95
imp 5432 95
imp 5427 5433
imp 5434 95
imp 5074 5435
imp 5436 95
imp 5423 5437
imp 5438 95
imp 5241 638
= 5261 519
imp 5441 95
all 5442
imp 5443 95
imp 5444 95
imp 2873 5445
imp 5446 95
imp 5074 5447
imp 5448 95
imp 5440 5449
imp 5450 95
imp 5451 1260
imp 5439 5452
imp 5275 5315
= 5283 628
imp 5455 95
all 5456
imp 5457 95
imp 5458 95
imp 3436 5459
imp 5460 95
imp 5281 5461
imp 5462 95
imp 5454 5463
imp 5464 95
imp 5275 5328
= 5300 628
imp 5467 95
all 5468
imp 5469 95
imp 5470 95
imp 5299 5471
imp 5472 95
imp 5281 5473
imp 5474 95
imp 5466 5475
imp 5476 95
imp 5477 105
imp 5465 5478
all 5479
= 8 628
imp 293 5481
= 305 643
imp 5483 95
all 5484
imp 5485 95
imp 5486 95
imp 303 5487
imp 5488 95
imp 299 5489
imp 5490 95
imp 5482 5491
imp 5492 95
= 0 628
imp 293 5494
= 323 643
imp 5496 95
all 5497
imp 5498 95
imp 5499 95
imp 322 5500
imp 5501 95
imp 299 5502
imp 5503 95
imp 5495 5504
imp 5505 95
imp 5506 105
imp 5493 5507
all 5508
all 5509
spec 339 237 668
spec 5510 540 5511
spec 5480 113 5512
spec 5453 237 5513
mp 5421 5514 668
refl 237
law 5516
intro 5517
mp 5396 668 5518
mp 598 668 668
+ 5355 237
= 5521 237
spec 5399 1 668
+ 5359 362
= 5524 0
spec 6 237 668
+ 0 362
= 5524 5527
refl 5521
law 5529
subst 5528 5355 1 5379 5530
subst 5525 850 237 5526 5531
mp 5522 5523 5532
intro 5533
mp 5401 5520 5534
intro 5535
intro 5536
mp 5405 5519 5537
intro 5538
mp 5408 5515 5539
intro 5540
mp 600 5394 5541
intro 5542
imp 562 95
imp 556 5544
imp 5545 95
+ 2869 0
= 5547 362
imp 5548 95
all 5549
imp 5550 95
imp 5551 550
= 544 2869
imp 5553 95
all 5554
imp 5555 95
imp 5556 183
imp 5557 95
imp 5552 5558
imp 5559 95
= 11 362
imp 5561 95
all 5562
imp 5563 95
imp 5560 5564
= 28 519
imp 5566 95
all 5567
imp 5568 95
imp 5569 5561
= 611 20
imp 5571 95
all 5572
imp 5573 95
imp 5574 183
imp 5575 95
imp 5570 5576
imp 5577 95
= 11 519
imp 5579 95
all 5580
imp 5581 95
imp 5578 5582
all 5583
spec 517 128 668
spec 5584 540 5585
spec 5565 0 5586
mp 5546 5587 668
mp 594 5543 5588
intro 5589
imp 549 95
imp 543 5591
imp 5592 95
= 5547 519
imp 5594 95
all 5595
imp 5596 95
imp 5597 536
imp 4726 183
imp 5599 95
imp 5598 5600
imp 5601 95
imp 5602 5582
imp 637 5579
= 629 20
imp 5605 95
all 5606
imp 5607 95
imp 5608 183
imp 5609 95
imp 5604 5610
imp 5611 95
imp 5612 2868
all 5613
spec 517 237 668
spec 5614 540 5615
spec 5603 8 5616
mp 5593 5617 668
mp 590 5590 5618
intro 5619
imp 5272 5564
imp 444 638
= 372 519
imp 5623 95
all 5624
imp 5625 95
imp 5626 95
imp 231 5627
imp 5628 95
imp 471 5629
imp 5630 95
imp 5622 5631
imp 5632 95
imp 5633 5582
all 5634
spec 513 128 668
spec 5635 540 5636
spec 5621 20 5637
mp 5240 5638 668
mp 586 5620 5639
intro 5640
imp 5451 5582
imp 444 5328
= 372 628
imp 5644 95
all 5645
imp 5646 95
imp 5647 95
imp 231 5648
imp 5649 95
imp 471 5650
imp 5651 95
imp 5643 5652
imp 5653 95
imp 5654 2868
all 5655
spec 513 237 668
spec 5656 540 5657
spec 5642 113 5658
mp 5421 5659 668
mp 582 5641 5660
intro 5661
= 0 128
imp 5212 5663
= 10 520
imp 5665 95
all 5666
imp 5667 95
+ 5215 8
= 5669 237
imp 5670 95
all 5671
imp 5672 95
imp 5673 95
imp 5668 5674
imp 5675 95
imp 524 5676
imp 5677 95
imp 5664 5678
imp 5679 95
spec 5274 0 5347
mp 5240 5681 668
imp 5275 2838
all 5683
= 2875 1
imp 5685 2838
all 5686
all 5687
spec 206 0 668
spec 205 8 5689
= 259 8
imp 5691 95
all 5692
imp 5693 95
imp 5694 95
imp 5695 510
spec 343 8 668
spec 5696 0 5697
= 2889 1
imp 5699 95
all 5700
imp 5701 95
= 221 3453
imp 5703 95
all 5704
imp 5705 95
imp 3458 225
imp 5706 5707
spec 5101 2875 5102
spec 5708 1 5709
= 1795 2875
spec 5094 20 668
= 1767 0
= 0 2888
refl 2875
law 5715
subst 5714 2875 3531 3964 5716
+ 3833 3832
+ 3299 3128
= 5719 3530
+ 761 1054
= 5721 3535
+ 3840 3839
= 5723 3539
imp 5722 5724
imp 1065 5725
+ 775 1066
= 5727 8
+ 877 1342
= 5729 1089
imp 5728 5730
imp 1065 5731
all 5732
+ 795 1079
= 5734 8
+ 886 1350
= 5736 372
imp 5735 5737
imp 1094 5738
all 5739
all 5740
spec 4909 3128 4910
spec 5741 1 5742
spec 5733 3530 5743
spec 5726 0 5744
mp 1065 5745 1136
= 5117 2984
imp 2159 5747
imp 1065 5748
= 5122 1089
imp 3273 5750
imp 1065 5751
all 5752
+ 957 1195
= 5754 372
imp 2167 5755
imp 1094 5756
all 5757
all 5758
spec 4938 3082 4939
spec 5759 1 5760
spec 5753 2971 5761
spec 5749 8 5762
mp 1065 5763 1136
mp 3260 5764 4128
mp 5720 5746 5765
= 1767 4133
imp 1254 5767
imp 1805 5768
+ 57 128
= 5770 11
imp 1260 5771
imp 1794 5772
all 5773
spec 1800 20 1801
spec 5774 3833 5775
spec 5769 3832 5776
+ 3833 3970
+ 3299 3645
= 5779 3299
+ 3840 3974
= 5781 3840
imp 1673 5782
imp 1065 5783
= 1674 8
= 1677 1089
imp 5785 5786
imp 1065 5787
all 5788
= 1684 372
imp 1682 5790
imp 1094 5791
all 5792
all 5793
spec 4909 3645 4910
spec 5794 1 5795
spec 5789 3299 5796
spec 5784 0 5797
mp 1065 5798 1136
= 5155 3094
imp 1715 5800
imp 1065 5801
= 1718 1089
imp 5160 5803
imp 1065 5804
all 5805
= 1724 372
imp 1723 5807
imp 1094 5808
all 5809
all 5810
spec 4938 2970 4939
spec 5811 1 5812
spec 5806 3083 5813
spec 5802 8 5814
mp 1065 5815 1136
spec 1756 20 1779
mp 1065 5817 1136
mp 873 5818 941
mp 5149 5816 5819
mp 5780 5799 5820
= 872 4133
imp 2063 5822
imp 1805 5823
spec 5181 3833 5182
spec 5824 3970 5825
mp 3908 5826 3962
mp 4036 5827 4304
subst 5144 5778 3833 5821 5828
subst 1806 872 3833 5829 5188
mp 3908 5777 5830
mp 3909 5831 3954
subst 5713 5718 3531 5766 5832
subst 5713 3531 2875 5717 5833
mp 5711 5712 5834
intro 5835
mp 5096 5710 5836
imp 3043 3458
spec 111 2875 668
spec 5838 1 5839
mp 5685 5840 668
mp 5702 5837 5841
mp 5091 5092 5842
intro 5843
mp 341 5698 5844
mp 196 5690 5845
mp 667 670 5844
mp 109 5846 5847
intro 5848
gen 5849
gen 5850
gen 5851
spec 5688 362 5852
spec 5684 128 5853
spec 5260 0 5854
mp 5212 5855 668
intro 5856
mp 5664 668 5857
+ 2869 2869
= 564 5859
imp 5860 95
all 5861
imp 5862 95
imp 5863 2873
imp 550 5864
= 5547 8
+ 3432 3432
= 161 5867
imp 5868 95
all 5869
imp 5870 95
imp 5871 5299
imp 5866 5872
all 5873
+ 2888 2888
= 161 5875
imp 5876 95
all 5877
imp 5878 95
imp 5879 2898
imp 2883 5880
all 5881
all 5882
spec 3464 0 3465
+ 20 5875
+ 5885 8
s 5886
+ 5887 0
= 5888 5886
imp 5889 95
all 5890
imp 5891 95
+ 2875 2875
+ 8 5893
+ 5894 0
spec 173 5895 668
+ 2888 8
+ 5897 160
+ 5898 2888
+ 5899 0
= 5900 5886
imp 5901 95
all 5902
imp 5903 95
= 5888 5899
imp 5905 95
all 5906
imp 5907 95
+ 3453 3453
+ 113 5909
+ 5910 20
s 5911
+ 5912 0
+ 3453 20
+ 5914 258
+ 5915 3453
= 5913 5916
imp 5917 95
all 5918
imp 5919 95
+ 5916 0
= 5921 8
imp 5922 95
all 5923
imp 5924 95
= 5913 8
imp 5926 95
all 5927
imp 5928 95
imp 5925 5929
imp 5920 5930
+ 237 57
+ 5932 5932
+ 128 5933
+ 5934 113
s 5935
+ 5936 0
= 5937 20
imp 5938 95
all 5939
imp 5940 95
= 5937 8
imp 5942 95
all 5943
imp 5944 95
imp 109 5945
imp 5941 5946
all 5947
+ 2882 9
+ 5949 2875
s 5895
spec 126 5951 668
spec 5948 5950 5952
spec 5931 5895 5953
+ 5951 1
= 5955 5950
spec 5906 1 668
+ 5887 1
= 5958 0
* 4459 20
s 4459
+ 5960 5961
+ 745 5962
+ 61 5963
= 0 5899
= 5899 0
+ 4794 3531
+ 4793 3530
= 5968 5963
+ 4804 3535
* 4459 113
+ 5971 5961
+ 746 5972
= 5970 5973
+ 4808 3539
+ 61 5973
= 5975 5976
imp 5974 5977
imp 873 5978
+ 747 4486
+ 5980 3545
= 5981 8
+ 61 5980
+ 5983 3549
= 5984 802
imp 5982 5985
imp 873 5986
all 5987
+ 769 4821
+ 5989 3555
= 5990 8
+ 61 5989
+ 5992 3559
= 5993 372
imp 5991 5994
imp 892 5995
all 5996
all 5997
+ 808 4459
+ 789 5999
+ 6000 113
= 6001 8
+ 61 6000
+ 6003 906
= 6004 372
imp 6002 6005
imp 892 6006
all 6007
all 6008
all 6009
spec 922 4793 935
spec 6010 3530 6011
spec 5998 57 6012
spec 5988 5963 6013
spec 5979 0 6014
mp 873 6015 941
+ 4468 2971
= 6017 5962
+ 4477 748
= 6019 5972
+ 4838 2984
+ 61 5972
= 6021 6022
imp 6020 6023
imp 873 6024
+ 4486 778
= 6026 8
+ 61 4486
+ 6028 2992
= 6029 802
imp 6027 6030
imp 873 6031
all 6032
+ 4821 1903
= 6034 8
+ 61 4821
+ 6036 3592
= 6037 372
imp 6035 6038
imp 892 6039
all 6040
all 6041
+ 5999 113
= 6043 8
+ 61 5999
+ 6045 906
= 6046 372
imp 6044 6047
imp 892 6048
all 6049
all 6050
all 6051
spec 922 4468 935
spec 6052 2971 6053
spec 6042 57 6054
spec 6033 5962 6055
spec 6025 8 6056
mp 873 6057 941
+ 4459 57
= 6059 5961
+ 4503 992
* 4459 0
+ 6062 5961
= 6061 6063
imp 6060 6064
imp 4581 6065
= 6059 8
+ 6062 8
= 6061 6068
imp 6067 6069
imp 4581 6070
all 6071
= 4580 20
= 6061 372
imp 6067 6074
imp 6073 6075
all 6076
all 6077
+ 4459 113
= 6079 8
+ 4503 833
= 6081 372
imp 6080 6082
imp 6073 6083
all 6084
all 6085
all 6086
+ 914 833
= 6088 372
imp 366 6089
imp 6073 6090
all 6091
all 6092
all 6093
all 6094
spec 933 57 934
spec 6095 4459 6096
spec 6087 57 6097
spec 6078 4459 6098
spec 6072 5961 6099
spec 6066 20 6100
mp 4581 6101 4609
= 6059 0
+ 4459 1
s 6104
= 6105 185
spec 3 4459 668
refl 6105
law 6108
subst 6106 6104 4459 6107 6109
addS 4459 1
law 6111
subst 6103 6105 5961 6110 6112
mp 6060 6102 6113
mp 6018 6058 6114
mp 5969 6016 6115
= 5949 4794
+ 745 4804
= 5898 6118
+ 6118 0
= 5899 6120
imp 3043 6121
imp 6119 6122
= 5915 8
= 5916 11
imp 3628 6125
imp 6124 6126
all 6127
+ 5932 113
+ 6129 235
= 6130 8
+ 6130 20
= 6132 11
imp 281 6133
imp 6131 6134
all 6135
all 6136
spec 351 5949 668
spec 6137 2875 6138
spec 6128 4794 6139
spec 6123 3531 6140
= 5898 0
+ 61 3530
+ 745 3083
+ 54 6144
+ 6143 6145
+ 3530 6144
= 6147 4793
+ 746 760
+ 3535 6149
= 6150 4804
+ 61 3535
+ 54 6149
+ 6152 6153
= 6154 4808
imp 6151 6155
imp 873 6156
+ 747 774
+ 3545 6158
= 6159 8
+ 61 3545
+ 54 6158
+ 6161 6162
= 6163 802
imp 6160 6164
imp 873 6165
all 6166
+ 769 794
+ 3555 6168
= 6169 8
+ 61 3555
+ 54 6168
+ 6171 6172
= 6173 372
imp 6170 6174
imp 892 6175
all 6176
all 6177
+ 793 1915
+ 6179 113
= 6180 8
+ 61 6179
+ 6182 906
= 6183 372
imp 6181 6184
imp 892 6185
all 6186
all 6187
all 6188
spec 922 3530 935
spec 6189 6144 6190
spec 6178 57 6191
spec 6167 4793 6192
spec 6157 0 6193
mp 873 6194 941
+ 61 760
+ 2984 6196
= 6197 4838
imp 5000 6198
imp 768 6199
+ 61 774
+ 2992 6201
= 6202 802
imp 4650 6203
imp 768 6204
all 6205
+ 61 794
+ 3592 6207
= 6208 372
imp 5009 6209
imp 807 6210
all 6211
all 6212
+ 54 1915
+ 6214 833
= 6215 372
imp 4017 6216
imp 807 6217
all 6218
all 6219
all 6220
spec 849 2971 862
spec 6221 3083 6222
spec 6213 57 6223
spec 6206 4468 6224
spec 6200 8 6225
mp 768 6226 868
mp 4637 6227 5023
mp 6148 6195 6228
= 9 6145
= 2882 6143
+ 745 3535
= 5897 6232
+ 6232 0
= 5898 6234
imp 1035 6235
imp 6233 6236
= 5914 8
= 258 0
= 5915 11
imp 6239 6240
imp 6238 6241
all 6242
= 6129 8
+ 6129 20
= 6245 11
imp 281 6246
imp 6244 6247
all 6248
all 6249
spec 351 2882 668
spec 6250 9 6251
spec 6243 6143 6252
spec 6237 6145 6253
= 5897 0
+ 3531 3646
+ 3530 3645
= 6257 3530
+ 3535 1279
= 6259 3535
+ 3539 3653
= 6261 6152
imp 6260 6262
imp 768 6263
+ 3545 1286
= 6265 8
+ 3549 1343
= 6267 802
imp 6266 6268
imp 768 6269
all 6270
+ 3555 1297
= 6272 8
+ 3559 1351
= 6274 372
imp 6273 6275
imp 807 6276
all 6277
all 6278
+ 54 6179
+ 6280 833
= 6281 372
imp 6181 6282
imp 807 6283
all 6284
all 6285
all 6286
spec 849 3530 862
spec 6287 3645 6288
spec 6279 57 6289
spec 6271 3530 6290
spec 6264 0 6291
mp 768 6292 868
+ 2984 3195
= 6294 2984
imp 1989 6295
imp 1065 6296
+ 2992 1381
= 6298 1089
imp 3201 6299
imp 1065 6300
all 6301
+ 3592 1386
= 6303 372
imp 1997 6304
imp 1094 6305
all 6306
all 6307
+ 6214 906
= 6309 372
imp 4017 6310
imp 1094 6311
all 6312
all 6313
all 6314
spec 1129 2971 1130
spec 6315 2970 6316
spec 6308 1 6317
spec 6302 2971 6318
spec 6297 8 6319
mp 1065 6320 1136
mp 3187 6321 4033
mp 6258 6293 6322
+ 758 3535
= 2888 6324
+ 6324 0
= 5897 6326
imp 105 6327
imp 6325 6328
= 3453 8
= 5914 11
imp 281 6331
imp 6330 6332
all 6333
= 5932 8
+ 5932 20
= 6336 11
imp 281 6337
imp 6335 6338
all 6339
all 6340
spec 351 2875 668
spec 6341 0 6342
spec 6334 3531 6343
spec 6329 3646 6344
mp 3619 6345 3964
mp 3755 6346 3801
subst 6255 6256 6143 6323 6347
mp 6231 6254 6348
+ 3833 3647
+ 3299 3036
= 6351 6144
+ 761 1058
= 6353 6149
+ 3840 3654
= 6355 6153
imp 6354 6356
imp 1065 6357
+ 775 1069
= 6359 8
+ 877 1143
= 6361 1089
imp 6360 6362
imp 1065 6363
all 6364
+ 795 1082
= 6366 8
+ 886 1151
= 6368 372
imp 6367 6369
imp 1094 6370
all 6371
all 6372
spec 4909 3036 4910
spec 6373 1 6374
spec 6365 6144 6375
spec 6358 0 6376
mp 1065 6377 1136
+ 3094 2983
= 6379 6196
imp 1715 6380
imp 768 6381
+ 948 1188
= 6383 802
imp 5160 6384
imp 768 6385
all 6386
+ 957 1196
= 6388 372
imp 1723 6389
imp 807 6390
all 6391
all 6392
spec 4119 2970 4120
spec 6393 57 6394
spec 6387 3083 6395
spec 6382 8 6396
mp 768 6397 868
mp 5149 6398 5819
mp 6352 6378 6399
= 1795 4133
imp 281 6401
imp 1805 6402
spec 5140 3833 5141
spec 6403 3647 6404
mp 3908 6405 3962
mp 3754 6406 3828
subst 5107 6350 6145 6400 6407
spec 353 8 668
subst 1035 1614 6145 6408 6409
mp 6230 6349 6410
subst 6142 6146 4794 6229 6411
mp 6117 6141 6412
mp 3619 6413 3964
subst 5966 5967 5964 6116 6414
refl 5950
law 6416
subst 5965 5950 5964 6415 6417
+ 5964 3970
+ 5963 3645
= 6420 5963
+ 5973 1279
= 6422 5973
+ 5976 3974
= 6424 5976
imp 6423 6425
imp 873 6426
* 4459 128
+ 6428 5961
+ 747 6429
+ 6430 1286
= 6431 8
+ 61 6430
+ 6433 1676
= 6434 802
imp 6432 6435
imp 873 6436
all 6437
* 4459 237
+ 6439 5961
+ 769 6440
+ 6441 1297
= 6442 8
+ 61 6441
+ 6444 1683
= 6445 372
imp 6443 6446
imp 892 6447
all 6448
all 6449
* 4459 362
+ 6451 5961
+ 789 6452
+ 6453 113
= 6454 8
+ 61 6453
+ 6456 906
= 6457 372
imp 6455 6458
imp 892 6459
all 6460
all 6461
all 6462
spec 922 5963 935
spec 6463 3645 6464
spec 6450 57 6465
spec 6438 5963 6466
spec 6427 0 6467
mp 873 6468 941
+ 5962 2970
= 6470 5962
+ 5972 1057
= 6472 5972
+ 6022 3195
= 6474 6022
imp 6473 6475
imp 873 6476
+ 6429 1068
= 6478 8
+ 61 6429
+ 6480 1381
= 6481 802
imp 6479 6482
imp 873 6483
all 6484
+ 6440 1081
= 6486 8
+ 61 6440
+ 6488 1386
= 6489 372
imp 6487 6490
imp 892 6491
all 6492
all 6493
+ 6452 113
= 6495 8
+ 61 6452
+ 6497 906
= 6498 372
imp 6496 6499
imp 892 6500
all 6501
all 6502
all 6503
spec 922 5962 935
spec 6504 2970 6505
spec 6494 57 6506
spec 6485 5962 6507
spec 6477 8 6508
mp 873 6509 941
+ 5961 1
= 6511 5961
= 6104 4459
+ 6063 1226
= 6514 6063
imp 6512 6515
imp 6513 6516
= 6511 8
= 6514 6068
imp 6518 6519
imp 6513 6520
all 6521
= 6104 20
= 6514 372
imp 6518 6524
imp 6523 6525
all 6526
all 6527
+ 5961 113
= 6529 8
+ 6063 906
= 6531 372
imp 6530 6532
imp 6523 6533
all 6534
all 6535
all 6536
+ 6062 128
+ 6538 906
= 6539 372
imp 366 6540
imp 6523 6541
all 6542
all 6543
all 6544
all 6545
+ 4459 237
= 6547 20
+ 6538 370
= 6549 372
imp 366 6550
imp 6548 6551
all 6552
all 6553
all 6554
all 6555
all 6556
spec 381 4459 668
spec 6557 1 6558
spec 6546 5961 6559
spec 6537 1 6560
spec 6528 4459 6561
spec 6522 5961 6562
spec 6517 20 6563
mp 6513 6564 6107
spec 3 5961 668
mp 6512 6565 6566
mp 6471 6510 6567
mp 6421 6469 6568
= 5951 5964
+ 745 5973
= 5887 6571
+ 6571 0
= 5958 6573
imp 2063 6574
imp 6572 6575
= 5912 8
+ 5912 1
= 6578 11
imp 2063 6579
imp 6577 6580
all 6581
= 5936 8
+ 5936 20
= 6584 11
imp 281 6585
imp 6583 6586
all 6587
all 6588
spec 351 5951 668
spec 6589 1 6590
spec 6582 5964 6591
spec 6576 3970 6592
= 5887 0
+ 57 5895
+ 57 5886
= 6596 0
+ 5960 4459
+ 745 6598
+ 61 6599
+ 3833 6600
+ 3299 6599
= 6602 5963
+ 5971 4459
+ 746 6604
+ 761 6605
= 6606 5973
+ 61 6605
+ 3840 6608
= 6609 5976
imp 6607 6610
imp 768 6611
+ 6428 4459
+ 747 6613
+ 775 6614
= 6615 8
+ 61 6614
+ 877 6617
= 6618 802
imp 6616 6619
imp 768 6620
all 6621
+ 6439 4459
+ 769 6623
+ 795 6624
= 6625 8
+ 61 6624
+ 886 6627
= 6628 372
imp 6626 6629
imp 807 6630
all 6631
all 6632
spec 4092 6599 4093
spec 6633 57 6634
spec 6622 5963 6635
spec 6612 0 6636
mp 768 6637 868
+ 3083 6598
= 6639 5962
+ 760 6604
= 6641 5972
+ 61 6604
+ 3094 6643
= 6644 6022
imp 6642 6645
imp 768 6646
+ 774 6613
= 6648 8
+ 61 6613
+ 948 6650
= 6651 802
imp 6649 6652
imp 768 6653
all 6654
+ 794 6623
= 6656 8
+ 61 6623
+ 957 6658
= 6659 372
imp 6657 6660
imp 807 6661
all 6662
all 6663
spec 4119 6598 4120
spec 6664 57 6665
spec 6655 5962 6666
spec 6647 8 6667
mp 768 6668 868
+ 57 4459
= 6670 5961
+ 6062 4459
+ 990 6672
= 6673 6063
imp 6671 6674
imp 4502 6675
= 6670 8
= 6673 6068
imp 6677 6678
imp 4502 6679
all 6680
= 4501 20
= 6673 372
imp 6677 6683
imp 6682 6684
all 6685
all 6686
+ 6062 113
+ 990 6688
= 6689 372
imp 1768 6690
imp 6682 6691
all 6692
all 6693
all 6694
+ 841 6688
= 6696 372
imp 366 6697
imp 6682 6698
all 6699
all 6700
all 6701
all 6702
spec 860 4459 861
spec 6703 57 6704
spec 6695 4459 6705
spec 6687 4459 6706
spec 6681 5961 6707
spec 6676 20 6708
mp 4502 6709 4523
= 6670 0
+ 0 57
= 221 6712
spec 18 57 668
spec 6713 4459 6714
subst 6711 6059 5961 6113 6715
mp 6671 6710 6716
mp 6640 6669 6717
mp 6603 6638 6718
= 5895 6600
= 5886 0
= 6596 4133
imp 6721 6722
imp 1805 6723
= 5911 0
+ 57 5911
= 6726 11
imp 6725 6727
imp 1794 6728
all 6729
spec 1800 5895 1801
spec 6730 3833 6731
spec 6724 6600 6732
mp 3908 6733 3962
+ 54 6599
+ 6735 3646
+ 6599 3645
= 6737 6599
+ 6605 1279
= 6739 6605
+ 54 6605
+ 6741 3653
= 6742 6608
imp 6740 6743
imp 768 6744
+ 6614 1286
= 6746 8
+ 54 6614
+ 6748 1343
= 6749 802
imp 6747 6750
imp 768 6751
all 6752
+ 6624 1297
= 6754 8
+ 54 6624
+ 6756 1351
= 6757 372
imp 6755 6758
imp 807 6759
all 6760
all 6761
+ 6451 4459
+ 789 6763
+ 6764 113
= 6765 8
+ 54 6764
+ 6767 833
= 6768 372
imp 6766 6769
imp 807 6770
all 6771
all 6772
all 6773
spec 849 6599 862
spec 6774 3645 6775
spec 6762 57 6776
spec 6753 6599 6777
spec 6745 0 6778
mp 768 6779 868
+ 6598 2970
= 6781 6598
+ 6604 1057
= 6783 6604
+ 6643 3195
= 6785 6643
imp 6784 6786
imp 873 6787
+ 6613 1068
= 6789 8
+ 6650 1381
= 6791 802
imp 6790 6792
imp 873 6793
all 6794
+ 6623 1081
= 6796 8
+ 6658 1386
= 6798 372
imp 6797 6799
imp 892 6800
all 6801
all 6802
+ 6763 113
= 6804 8
+ 61 6763
+ 6806 906
= 6807 372
imp 6805 6808
imp 892 6809
all 6810
all 6811
all 6812
spec 922 6598 935
spec 6813 2970 6814
spec 6803 57 6815
spec 6795 6598 6816
spec 6788 8 6817
mp 873 6818 941
+ 6672 1226
= 6820 6672
imp 6513 6821
imp 6513 6822
= 6104 8
= 6820 6068
imp 6824 6825
imp 6513 6826
all 6827
= 6820 372
imp 6824 6829
imp 6523 6830
all 6831
all 6832
+ 6672 906
= 6834 372
imp 6080 6835
imp 6523 6836
all 6837
all 6838
all 6839
spec 6546 4459 6559
spec 6840 1 6841
spec 6833 4459 6842
spec 6828 4459 6843
spec 6823 20 6844
mp 6513 6845 6107
mp 6513 6846 6107
mp 6782 6819 6847
mp 6738 6780 6848
= 5894 6735
+ 758 6605
= 5885 6851
+ 6851 0
= 5886 6853
imp 105 6854
imp 6852 6855
= 5910 8
= 5911 11
imp 281 6858
imp 6857 6859
all 6860
= 5934 8
+ 5934 20
= 6863 11
imp 281 6864
imp 6862 6865
all 6866
all 6867
spec 351 5894 668
spec 6868 0 6869
spec 6861 6735 6870
spec 6856 3646 6871
= 5885 0
+ 758 6598
+ 54 6874
+ 3647 6875
+ 3036 6874
= 6877 6599
+ 355 6604
+ 1058 6879
= 6880 6605
+ 54 6879
+ 3654 6882
= 6883 6741
imp 6881 6884
imp 1065 6885
+ 759 6613
+ 1069 6887
= 6888 8
+ 54 6887
+ 1143 6890
= 6891 1089
imp 6889 6892
imp 1065 6893
all 6894
+ 773 6623
+ 1082 6896
= 6897 8
+ 54 6896
+ 1151 6899
= 6900 372
imp 6898 6901
imp 1094 6902
all 6903
all 6904
+ 1160 906
= 6906 372
imp 3567 6907
imp 1094 6908
all 6909
all 6910
all 6911
spec 1129 3036 1130
spec 6912 6874 6913
spec 6905 1 6914
spec 6895 6599 6915
spec 6886 0 6916
mp 1065 6917 1136
+ 2970 6598
= 6919 6598
+ 1057 6604
= 6921 6604
+ 54 6604
+ 2983 6923
= 6924 6643
imp 6922 6925
imp 873 6926
+ 1068 6613
= 6928 8
+ 54 6613
+ 1188 6930
= 6931 802
imp 6929 6932
imp 873 6933
all 6934
+ 1081 6623
= 6936 8
+ 54 6623
+ 1196 6938
= 6939 372
imp 6937 6940
imp 892 6941
all 6942
all 6943
spec 3607 6598 3608
spec 6944 57 6945
spec 6935 6598 6946
spec 6927 8 6947
mp 873 6948 941
+ 1226 6672
= 6950 6672
imp 4502 6951
imp 4502 6952
= 6950 6068
imp 4508 6954
imp 4502 6955
all 6956
= 6950 372
imp 4508 6958
imp 6682 6959
all 6960
all 6961
+ 1226 6688
= 6963 372
imp 1007 6964
imp 6682 6965
all 6966
all 6967
all 6968
spec 6703 1 6704
spec 6969 4459 6970
spec 6962 4459 6971
spec 6957 4459 6972
spec 6953 20 6973
mp 4502 6974 4523
mp 4502 6975 4523
mp 6920 6949 6976
mp 6878 6918 6977
= 5893 6875
= 20 1059
= 5875 0
+ 1059 0
= 5885 6982
imp 6981 6983
imp 6980 6984
= 5909 0
= 5910 11
imp 6986 6987
imp 280 6988
all 6989
spec 3142 5893 3143
spec 6990 3647 6991
spec 6985 6875 6992
mp 3754 6993 3828
+ 3531 3531
+ 3530 3530
= 6996 6874
+ 3535 3535
= 6998 6879
+ 3539 3539
= 7000 6882
imp 6999 7001
imp 1065 7002
+ 3545 3545
= 7004 8
+ 3549 3549
= 7006 1089
imp 7005 7007
imp 1065 7008
all 7009
+ 3555 3555
= 7011 8
+ 3559 3559
= 7013 372
imp 7012 7014
imp 1094 7015
all 7016
all 7017
+ 6280 906
= 7019 372
imp 6181 7020
imp 1094 7021
all 7022
all 7023
all 7024
spec 1129 3530 1130
spec 7025 3530 7026
spec 7018 1 7027
spec 7010 6874 7028
spec 7003 0 7029
mp 1065 7030 1136
+ 2971 2971
= 7032 6598
+ 748 748
= 7034 6604
+ 2984 2984
= 7036 6923
imp 7035 7037
imp 1065 7038
+ 778 778
= 7040 8
+ 2992 2992
= 7042 1089
imp 7041 7043
imp 1065 7044
all 7045
+ 1903 1903
= 7047 8
+ 3592 3592
= 7049 372
imp 7048 7050
imp 1094 7051
all 7052
all 7053
spec 6315 2971 6316
spec 7054 1 7055
spec 7046 6598 7056
spec 7039 8 7057
mp 1065 7058 1136
+ 992 992
= 7060 6672
imp 4581 7061
imp 4581 7062
= 7060 6068
imp 4586 7064
imp 4581 7065
all 7066
= 7060 372
imp 4586 7068
imp 6073 7069
all 7070
all 7071
+ 992 833
= 7073 372
imp 1768 7074
imp 6073 7075
all 7076
all 7077
all 7078
spec 6095 57 6096
spec 7079 57 7080
spec 7072 4459 7081
spec 7067 4459 7082
spec 7063 20 7083
mp 4581 7084 4609
mp 4581 7085 4609
mp 7033 7059 7086
mp 6997 7031 7087
= 5875 6326
imp 3043 7089
imp 6325 7090
= 5909 11
imp 3628 7092
imp 6330 7093
all 7094
spec 6341 2875 6342
spec 7095 3531 7096
spec 7091 3531 7097
mp 3619 7098 3964
mp 3619 7099 3964
subst 6981 6995 6875 7088 7100
mp 6979 6994 7101
subst 6873 6876 6735 6978 7102
mp 6850 6872 7103
mp 3755 7104 3801
subst 6721 6736 6600 6849 7105
mp 6720 6734 7106
subst 6597 6601 5964 6719 7107
spec 353 5895 668
subst 6594 6595 5964 7108 7109
mp 6570 6593 7110
mp 4036 7111 4304
subst 5959 6419 5964 6569 7112
subst 5959 5964 5950 6418 7113
mp 5956 5957 7114
intro 7115
mp 5908 5954 7116
+ 5898 0
= 7118 5885
imp 7119 95
all 7120
imp 7121 95
+ 5915 0
= 7123 5910
imp 7124 95
all 7125
imp 7126 95
+ 5910 8
= 5921 7128
imp 7129 95
all 7130
imp 7131 95
imp 3458 7132
imp 7127 7133
+ 6130 0
= 7135 5934
imp 7136 95
all 7137
imp 7138 95
+ 6132 0
+ 5934 8
= 7140 7141
imp 7142 95
all 7143
imp 7144 95
imp 109 7145
imp 7139 7146
all 7147
+ 540 128
+ 7149 238
+ 7150 0
= 7151 113
imp 7152 95
all 7153
imp 7154 95
+ 7150 20
+ 7156 0
= 7157 136
imp 7158 95
all 7159
imp 7160 95
imp 109 7161
imp 7155 7162
all 7163
all 7164
spec 145 5949 668
spec 7165 5894 7166
spec 7148 2875 7167
spec 7134 0 7168
+ 5897 0
= 7170 20
imp 7171 95
all 7172
imp 7173 95
+ 5914 0
= 7175 113
imp 7176 95
all 7177
imp 7178 95
= 7123 136
imp 7180 95
all 7181
imp 7182 95
imp 5694 7183
imp 7179 7184
+ 6129 0
= 7186 128
imp 7187 95
all 7188
imp 7189 95
+ 6245 0
= 7191 2798
imp 7192 95
all 7193
imp 7194 95
imp 109 7195
imp 7190 7196
all 7197
+ 7149 0
= 7199 113
imp 7200 95
all 7201
imp 7202 95
+ 7149 20
+ 7204 0
= 7205 136
imp 7206 95
all 7207
imp 7208 95
imp 109 7209
imp 7203 7210
all 7211
all 7212
spec 145 2882 668
spec 7213 8 7214
spec 7198 9 7215
spec 7185 5893 7216
= 7175 8
imp 7218 95
all 7219
imp 7220 95
imp 6255 7221
spec 111 2882 668
spec 7222 8 7223
mp 2883 7224 668
mp 7174 7217 7225
mp 5879 7226 668
mp 7122 7169 7227
mp 2893 7228 668
mp 5904 7117 7229
mp 5892 5896 7230
intro 7231
mp 2894 5884 7232
intro 7233
intro 7234
gen 7235
gen 7236
gen 7237
spec 5883 362 7238
spec 5874 128 7239
spec 5865 0 7240
mp 555 7241 668
mp 576 7242 668
mp 5668 668 7243
* 540 57
+ 7245 0
= 7246 128
spec 5671 57 668
* 520 57
+ 7249 0
= 7250 237
imp 550 7251
* 2869 57
+ 7253 0
= 7254 8
imp 5866 7255
all 7256
* 2875 57
+ 7258 0
= 7259 8
imp 2883 7260
all 7261
all 7262
* 2888 57
+ 7264 8
= 28 7265
imp 7266 95
all 7267
imp 7268 95
+ 7265 0
= 7270 20
imp 7271 95
all 7272
imp 7273 95
* 3453 57
+ 7275 20
+ 7276 0
= 7277 8
imp 7278 95
all 7279
imp 7280 95
= 11 7276
imp 7282 95
all 7283
imp 7284 95
= 7265 0
imp 7285 7286
imp 7281 7287
spec 206 7259 668
spec 7288 8 7289
= 161 7265
imp 7291 95
all 7292
imp 7293 95
imp 7294 95
spec 5696 7259 5697
+ 20 7265
s 7297
+ 7298 0
= 7299 7297
imp 7300 95
all 7301
imp 7302 95
+ 8 7259
spec 173 7304 668
= 7118 7297
imp 7306 95
all 7307
imp 7308 95
= 7299 5898
imp 7310 95
all 7311
imp 7312 95
+ 113 7276
s 7314
+ 7315 0
= 7316 5915
imp 7317 95
all 7318
imp 7319 95
= 7123 8
imp 7321 95
all 7322
imp 7323 95
= 7316 8
imp 7325 95
all 7326
imp 7327 95
imp 7324 7328
imp 7320 7329
* 5932 57
+ 7331 113
+ 128 7332
s 7333
+ 7334 0
= 7335 20
imp 7336 95
all 7337
imp 7338 95
= 7335 8
imp 7340 95
all 7341
imp 7342 95
imp 109 7343
imp 7339 7344
all 7345
s 7304
spec 126 7347 668
spec 7346 5949 7348
spec 7330 7304 7349
+ 7347 1
= 7351 5949
spec 7311 1 668
+ 7298 1
= 7354 0
= 0 5898
refl 5949
law 7357
subst 7356 5949 4794 6412 7358
+ 4794 3970
+ 4793 3645
= 7361 4793
+ 4804 1279
= 7363 4804
+ 4808 3974
= 7365 4808
imp 7364 7366
imp 873 7367
+ 5980 1286
= 7369 8
+ 5983 1676
= 7371 802
imp 7370 7372
imp 873 7373
all 7374
+ 5989 1297
= 7376 8
+ 5992 1683
= 7378 372
imp 7377 7379
imp 892 7380
all 7381
all 7382
spec 6010 3645 6011
spec 7383 57 7384
spec 7375 4793 7385
spec 7368 0 7386
mp 873 7387 941
+ 4468 2970
= 7389 4468
+ 4477 1057
= 7391 4477
+ 4838 3195
= 7393 4838
imp 7392 7394
imp 873 7395
+ 4486 1068
= 7397 8
+ 6028 1381
= 7399 802
imp 7398 7400
imp 873 7401
all 7402
+ 4821 1081
= 7404 8
+ 6036 1386
= 7406 372
imp 7405 7407
imp 892 7408
all 7409
all 7410
spec 6052 2970 6053
spec 7411 57 7412
spec 7403 4468 7413
spec 7396 8 7414
mp 873 7415 941
+ 4503 1226
= 7417 4503
imp 6513 7418
imp 873 7419
= 7417 802
imp 6824 7421
imp 873 7422
all 7423
= 7417 372
imp 6824 7425
imp 892 7426
all 7427
all 7428
+ 4503 906
= 7430 372
imp 6080 7431
imp 892 7432
all 7433
all 7434
all 7435
spec 922 4459 935
spec 7436 1 7437
spec 7429 57 7438
spec 7424 4459 7439
spec 7420 20 7440
mp 873 7441 941
mp 6513 7442 6107
mp 7390 7416 7443
mp 7362 7388 7444
= 7347 4794
= 7298 6118
= 7354 6120
imp 2063 7448
imp 7447 7449
= 7315 8
+ 7315 1
= 7452 11
imp 2063 7453
imp 7451 7454
all 7455
= 7334 8
+ 7334 20
= 7458 11
imp 281 7459
imp 7457 7460
all 7461
all 7462
spec 351 7347 668
spec 7463 1 7464
spec 7456 4794 7465
spec 7450 3970 7466
= 7298 0
+ 57 7304
+ 57 7297
= 7470 0
+ 3833 3526
+ 3299 3228
= 7473 4793
+ 761 749
= 7475 4804
+ 3840 3541
= 7477 4808
imp 7476 7478
imp 768 7479
+ 775 779
= 7481 8
+ 877 879
= 7483 802
imp 7482 7484
imp 768 7485
all 7486
+ 795 1904
= 7488 8
+ 886 1957
= 7490 372
imp 7489 7491
imp 807 7492
all 7493
all 7494
spec 4092 3228 4093
spec 7495 57 7496
spec 7487 4793 7497
spec 7480 0 7498
mp 768 7499 868
+ 3094 3194
= 7501 4838
imp 4916 7502
imp 768 7503
+ 948 950
= 7505 802
imp 4560 7506
imp 768 7507
all 7508
+ 957 1998
= 7510 372
imp 4925 7511
imp 807 7512
all 7513
all 7514
spec 4119 2971 4120
spec 7515 57 7516
spec 7509 4468 7517
spec 7504 8 7518
mp 768 7519 868
mp 4547 7520 4947
mp 7474 7500 7521
= 7304 3526
= 7297 0
= 7470 4133
imp 7524 7525
imp 1805 7526
= 7314 0
+ 57 7314
= 7529 11
imp 7528 7530
imp 1794 7531
all 7532
spec 1800 7304 1801
spec 7533 3833 7534
spec 7527 3526 7535
mp 3908 7536 3962
+ 3647 6143
+ 3654 6152
= 7539 3541
imp 3537 7540
imp 768 7541
+ 1143 6161
= 7543 802
imp 3547 7544
imp 768 7545
all 7546
+ 1151 6171
= 7548 372
imp 3557 7549
imp 807 7550
all 7551
all 7552
+ 1160 833
= 7554 372
imp 3567 7555
imp 807 7556
all 7557
all 7558
all 7559
spec 849 3036 862
spec 7560 3530 7561
spec 7553 57 7562
spec 7547 3228 7563
spec 7542 0 7564
mp 768 7565 868
mp 3534 7566 3617
= 7259 6143
= 7297 6982
imp 7286 7569
imp 6980 7570
= 7276 0
= 7314 11
imp 7572 7573
imp 280 7574
all 7575
spec 3142 7259 3143
spec 7576 3647 7577
spec 7571 6143 7578
mp 3754 7579 3828
= 7258 3531
= 7264 6324
= 7265 6326
imp 105 7583
imp 7582 7584
= 7275 8
= 7276 11
imp 281 7587
imp 7586 7588
all 7589
= 7331 8
+ 7331 20
= 7592 11
imp 281 7593
imp 7591 7594
all 7595
all 7596
spec 351 7258 668
spec 7597 0 7598
spec 7590 3531 7599
spec 7585 3646 7600
= 7264 0
* 57 2875
* 57 2888
= 7604 0
* 57 3531
* 57 3530
= 7607 3530
* 57 1
= 7609 1
* 57 3535
= 7611 3535
* 57 3539
= 7613 3539
imp 7612 7614
imp 7610 7615
* 57 3545
= 7617 8
* 57 3549
= 7619 1089
imp 7618 7620
imp 7610 7621
all 7622
= 7609 20
* 57 3555
= 7625 8
* 57 3559
= 7627 372
imp 7626 7628
imp 7624 7629
all 7630
all 7631
= 747 8
* 57 906
= 7634 372
imp 7633 7635
imp 7624 7636
all 7637
all 7638
all 7639
= 769 20
* 57 396
= 7642 372
imp 7633 7643
imp 7641 7644
all 7645
all 7646
all 7647
all 7648
spec 405 57 668
spec 7649 1 7650
spec 7640 3530 7651
spec 7632 1 7652
spec 7623 3530 7653
spec 7616 0 7654
spec 52 57 668
mp 7610 7655 7656
* 57 2971
= 7658 2971
* 57 748
= 7660 748
* 57 2984
= 7662 2984
imp 7661 7663
imp 7610 7664
* 57 778
= 7666 8
* 57 2992
= 7668 1089
imp 7667 7669
imp 7610 7670
all 7671
* 57 1903
= 7673 8
* 57 3592
= 7675 372
imp 7674 7676
imp 7624 7677
all 7678
all 7679
spec 7640 2971 7651
spec 7680 1 7681
spec 7672 2971 7682
spec 7665 8 7683
mp 7610 7684 7656
* 57 57
= 7686 57
* 57 992
= 7688 992
imp 7687 7689
imp 7687 7690
= 7686 8
= 7688 802
imp 7692 7693
imp 7687 7694
all 7695
= 7686 20
= 7688 372
imp 7692 7698
imp 7697 7699
all 7700
all 7701
* 57 833
= 7703 372
imp 7633 7704
imp 7697 7705
all 7706
all 7707
all 7708
spec 7649 57 7650
spec 7709 57 7710
spec 7702 57 7711
spec 7696 57 7712
spec 7691 20 7713
spec 59 57 668
mp 7687 7714 7715
mp 7687 7716 7715
mp 7659 7685 7717
mp 7608 7657 7718
= 7604 61
imp 3043 7720
imp 1833 7721
* 57 3453
= 7723 65
imp 3628 7724
imp 1794 7725
all 7726
= 746 65
imp 281 7728
imp 1794 7729
all 7730
all 7731
spec 389 57 668
spec 7732 2875 7733
spec 7727 57 7734
spec 7722 3531 7735
mp 1833 7736 1844
mp 3619 7737 3964
subst 7605 7606 3531 7719 7738
* 2888 0
* 0 2888
= 7740 7741
spec 72 2875 668
spec 7742 57 7743
subst 7602 7603 3531 7739 7744
mp 7581 7601 7745
mp 3755 7746 3801
subst 7286 6256 6143 6323 7747
mp 7568 7580 7748
subst 7524 7538 3526 7567 7749
mp 7523 7537 7750
subst 7471 7472 4794 7522 7751
spec 353 7304 668
subst 7468 7469 4794 7752 7753
mp 7446 7467 7754
mp 4036 7755 4304
subst 7355 7360 4794 7445 7756
subst 7355 4794 5949 7359 7757
mp 7352 7353 7758
intro 7759
mp 7313 7350 7760
spec 7185 7259 7216
mp 7174 7762 7225
mp 7294 7763 668
mp 7309 7761 7764
mp 7303 7305 7765
intro 7766
mp 7295 7296 7767
mp 7274 7290 7768
s 7265
+ 7770 0
= 7771 20
imp 7772 95
all 7773
imp 7774 95
imp 7775 95
s 7276
+ 7777 0
= 7778 8
imp 7779 95
all 7780
imp 7781 95
imp 7782 95
imp 7783 7285
spec 343 7259 668
spec 7784 8 7785
+ 5897 20
s 7787
+ 7788 0
= 7789 7787
imp 7790 95
all 7791
imp 7792 95
+ 2882 8
spec 173 7794 668
+ 20 7770
+ 7796 0
= 7797 7787
imp 7798 95
all 7799
imp 7800 95
= 7789 7796
imp 7802 95
all 7803
imp 7804 95
+ 5914 113
s 7806
+ 7807 0
+ 113 7777
= 7808 7809
imp 7810 95
all 7811
imp 7812 95
+ 7809 0
= 7814 8
imp 7815 95
all 7816
imp 7817 95
= 7808 8
imp 7819 95
all 7820
imp 7821 95
imp 7818 7822
imp 7813 7823
+ 6129 128
s 7825
+ 7826 0
= 7827 20
imp 7828 95
all 7829
imp 7830 95
= 7827 8
imp 7832 95
all 7833
imp 7834 95
imp 109 7835
imp 7831 7836
all 7837
s 7259
+ 8 7839
s 7794
spec 126 7841 668
spec 7838 7840 7842
spec 7824 7794 7843
+ 7841 1
= 7845 7840
spec 7803 1 668
+ 7788 1
= 7848 0
= 0 7796
= 7796 0
+ 61 4797
+ 3647 7852
+ 61 4802
+ 3654 7854
= 7855 4808
imp 4805 7856
imp 768 7857
+ 61 4812
+ 1143 7859
= 7860 802
imp 4814 7861
imp 768 7862
all 7863
+ 61 4822
+ 1151 7865
= 7866 372
imp 4824 7867
imp 807 7868
all 7869
all 7870
spec 7560 4797 7561
spec 7871 57 7872
spec 7864 4793 7873
spec 7858 0 7874
mp 768 7875 868
mp 4801 7876 4863
= 7839 7852
= 7770 0
= 7796 6982
imp 7879 7880
imp 6980 7881
= 7777 0
= 7809 11
imp 7883 7884
imp 280 7885
all 7886
spec 3142 7839 3143
spec 7887 3647 7888
spec 7882 7852 7889
mp 3754 7890 3828
+ 57 7259
+ 57 7265
= 7893 0
+ 3833 6143
+ 3840 6152
= 7896 7854
imp 4883 7897
imp 768 7898
+ 877 6161
= 7900 802
imp 4889 7901
imp 768 7902
all 7903
+ 886 6171
= 7905 372
imp 4896 7906
imp 807 7907
all 7908
all 7909
spec 4092 3530 4093
spec 7910 57 7911
spec 7904 4797 7912
spec 7899 0 7913
mp 768 7914 868
mp 4881 7915 4948
= 7893 4133
imp 7286 7917
imp 1805 7918
+ 57 7276
= 7920 11
imp 7572 7921
imp 1794 7922
all 7923
spec 1800 7259 1801
spec 7924 3833 7925
spec 7919 6143 7926
mp 3908 7927 3962
mp 7568 7928 7748
subst 7894 7895 7852 7916 7929
spec 353 7259 668
subst 7879 7892 7852 7930 7931
mp 7878 7891 7932
subst 7851 7853 4794 7877 7933
refl 7840
law 7935
subst 7850 7840 4794 7934 7936
= 7841 4794
= 7788 6118
= 7848 6120
imp 2063 7940
imp 7939 7941
= 7807 8
+ 7807 1
= 7944 11
imp 2063 7945
imp 7943 7946
all 7947
= 7826 8
+ 7826 20
= 7950 11
imp 281 7951
imp 7949 7952
all 7953
all 7954
spec 351 7841 668
spec 7955 1 7956
spec 7948 4794 7957
spec 7942 3970 7958
= 7788 0
+ 57 7794
+ 57 7787
= 7962 0
= 7794 3526
= 7787 0
= 7962 4133
imp 7965 7966
imp 1805 7967
= 7806 0
+ 57 7806
= 7970 11
imp 7969 7971
imp 1794 7972
all 7973
spec 1800 7794 1801
spec 7974 3833 7975
spec 7968 3526 7976
mp 3908 7977 3962
+ 6143 3647
+ 3530 3036
= 7980 3228
+ 3535 1058
= 7982 749
+ 6152 3654
= 7984 3541
imp 7983 7985
imp 873 7986
+ 3545 1069
= 7988 8
+ 6161 1143
= 7990 802
imp 7989 7991
imp 873 7992
all 7993
+ 3555 1082
= 7995 8
+ 6171 1151
= 7997 372
imp 7996 7998
imp 892 7999
all 8000
all 8001
spec 6189 3036 6190
spec 8002 57 8003
spec 7994 3228 8004
spec 7987 0 8005
mp 873 8006 941
+ 2984 2983
= 8008 3194
imp 1989 8009
imp 768 8010
+ 2992 1188
= 8012 802
imp 3201 8013
imp 768 8014
all 8015
+ 3592 1196
= 8017 372
imp 1997 8018
imp 807 8019
all 8020
all 8021
spec 6221 2970 6222
spec 8022 57 8023
spec 8016 2971 8024
spec 8011 8 8025
mp 768 8026 868
mp 3187 8027 4033
mp 7981 8007 8028
= 7787 6234
imp 281 8030
imp 6233 8031
= 7806 11
imp 1254 8033
imp 6238 8034
all 8035
spec 6250 8 6251
spec 8036 6143 8037
spec 8032 3647 8038
mp 6231 8039 6348
mp 3754 8040 3828
subst 7965 7979 3526 8029 8041
mp 7964 7978 8042
subst 7963 7472 4794 7522 8043
spec 353 7794 668
subst 7960 7961 4794 8044 8045
mp 7938 7959 8046
mp 4036 8047 4304
subst 7849 7360 4794 7445 8048
subst 7849 4794 7840 7937 8049
mp 7846 7847 8050
intro 8051
mp 7805 7844 8052
= 28 5897
imp 8054 95
all 8055
imp 8056 95
= 114 5914
imp 8058 95
all 8059
imp 8060 95
+ 5914 8
= 7814 8062
imp 8063 95
all 8064
imp 8065 95
imp 7782 8066
imp 8061 8067
= 129 6129
imp 8069 95
all 8070
imp 8071 95
+ 6129 8
= 135 8073
imp 8074 95
all 8075
imp 8076 95
imp 109 8077
imp 8072 8078
all 8079
= 557 113
imp 8081 95
all 8082
imp 8083 95
+ 2633 0
= 8085 136
imp 8086 95
all 8087
imp 8088 95
imp 109 8089
imp 8084 8090
all 8091
all 8092
spec 145 8 668
spec 8093 2882 8094
spec 8080 7839 8095
spec 8068 8 8096
= 8 2882
imp 281 122
spec 111 8 668
spec 8099 2882 8100
= 0 5897
refl 2882
law 8103
subst 8102 2882 8 668 8104
mp 8098 8101 8105
mp 8057 8097 8106
mp 7775 8107 668
mp 7801 8053 8108
mp 7793 7795 8109
intro 8110
mp 7776 7786 8111
mp 7269 7769 8112
intro 8113
gen 8114
gen 8115
gen 8116
spec 7263 362 8117
spec 7257 128 8118
spec 7252 0 8119
mp 555 8120 668
mp 7247 7248 8121
intro 8122
mp 5673 7244 8123
intro 8124
intro 8125
mp 5677 5858 8126
intro 8127
mp 5680 5682 8128
intro 8129
imp 5560 5552
imp 5578 5570
all 8132
spec 219 128 668
spec 8133 540 8134
spec 8131 0 8135
mp 5546 8136 668
mp 553 8137 668
mp 555 8130 8138
intro 8139
intro 8140
mp 578 5662 8141
intro 8142
= 8 237
imp 5212 8144
= 161 520
imp 8146 95
all 8147
imp 8148 95
+ 5215 20
= 8150 362
imp 8151 95
all 8152
imp 8153 95
imp 8154 95
imp 8149 8155
imp 8156 95
imp 524 8157
imp 8158 95
imp 8145 8159
imp 8160 95
spec 5453 8 5513
mp 5421 8162 668
spec 5684 237 5853
spec 5440 8 8164
mp 5212 8165 668
intro 8166
mp 8145 668 8167
= 3421 5859
imp 8169 95
all 8170
imp 8171 95
imp 8172 2873
imp 536 8173
spec 5874 237 7239
spec 8174 8 8175
mp 542 8176 668
mp 569 8177 668
mp 8149 668 8178
+ 7245 8
= 8180 237
spec 8152 57 668
= 7250 362
imp 536 8183
spec 7257 237 8118
spec 8184 8 8185
mp 542 8186 668
mp 8181 8182 8187
intro 8188
mp 8154 8179 8189
intro 8190
intro 8191
mp 8158 8168 8192
intro 8193
mp 8161 8163 8194
intro 8195
imp 5602 5598
imp 5612 5604
all 8198
spec 219 237 668
spec 8199 540 8200
spec 8197 8 8201
mp 5593 8202 668
mp 539 8203 668
mp 542 8196 8204
intro 8205
intro 8206
mp 571 8143 8207
intro 8208
mp 562 668 668
intro 8210
intro 8211
mp 5545 668 8212
intro 8213
dne 8214
mp 562 8209 8215
intro 8216
mp 556 668 668
intro 8218
intro 8219
mp 5545 668 8220
intro 8221
dne 8222
mp 556 8217 8223
intro 8224
mp 549 668 668
intro 8226
intro 8227
mp 5592 668 8228
intro 8229
dne 8230
mp 549 8225 8231
intro 8232
mp 543 668 668
intro 8234
intro 8235
mp 5592 668 8236
intro 8237
dne 8238
mp 543 8233 8239
intro 8240
mp 5237 668 668
intro 8242
intro 8243
mp 5239 668 8244
intro 8245
dne 8246
mp 524 8247 668
mp 533 668 668
intro 8249
intro 8250
mp 5235 8248 8251
intro 8252
dne 8253
intro 8254
mp 534 8241 8255
intro 8256
mp 5418 668 668
intro 8258
intro 8259
mp 5420 668 8260
intro 8261
dne 8262
mp 524 8263 668
mp 528 668 668
intro 8265
intro 8266
mp 5416 8264 8267
intro 8268
dne 8269
intro 8270
mp 529 8257 8271
intro 8272
intro 8273
intro 8274
intro 8275
intro 8276
intro 8277
gen 8278
gen 8279
gen 8280
gen 8281
gen 8282
gen 8283
gen 8284
intro 8285
imp 118 95
= 16 20
spec 508 8 668
mp 212 668 668
intro 8290
intro 8291
mp 215 668 8292
intro 8293
dne 8294
imp 2753 95
= 11 128
imp 8297 95
all 8298
imp 8299 95
imp 8296 8300
spec 198 20 668
spec 8301 8 8302
mp 8287 8303 668
mp 211 8295 8304
spec 18 0 668
spec 17 8 8306
subst 3644 11 20 8305 8307
mp 8288 8289 8308
intro 8309
mp 510 668 8310
intro 8311
mp 213 668 668
intro 8313
intro 8314
mp 215 668 8315
intro 8316
dne 8317
mp 118 8318 668
subst 2838 0 1 8319 2840
spec 103 20 668
subst 8300 1 0 8320 8321
mp 510 668 8322
intro 8323
mp 8287 8312 8324
intro 8325
dne 8326
intro 8327
gen 8328
gen 8329
gen 8330
mp 518 8286 8331
intro 8332
imp 293 183
+ 149 0
= 8335 128
imp 8336 95
imp 449 8337
imp 8338 95
imp 8339 95
all 8340
imp 8341 95
imp 299 8342
imp 8343 95
imp 8334 8344
imp 8345 95
imp 8346 95
all 8347
= 430 237
imp 8349 95
imp 322 8350
imp 8351 95
imp 8352 95
all 8353
imp 8354 95
imp 471 8355
imp 8356 95
imp 467 8357
imp 8358 95
imp 8359 95
all 8360
imp 8361 95
spec 479 20 668
spec 8362 8 8363
+ 8 76
= 8365 113
spec 659 76 668
+ 20 149
= 8368 0
= 113 1
imp 8370 444
= 221 128
imp 8372 95
all 8373
imp 8374 95
= 148 237
imp 8376 95
imp 273 8377
imp 8378 95
imp 8379 95
all 8380
imp 8381 95
imp 8375 8382
imp 8383 95
imp 8371 8384
imp 8385 95
imp 8370 5663
+ 395 8
= 8388 237
imp 8389 95
all 8390
imp 8391 95
imp 8392 95
imp 449 8393
imp 8394 95
imp 8375 8395
imp 8396 95
imp 8387 8397
imp 8398 95
imp 8399 8336
imp 8386 8400
= 128 1
imp 8402 444
= 221 237
imp 8404 95
all 8405
imp 8406 95
= 10 362
imp 8408 95
all 8409
imp 8410 95
* 237 20
+ 8412 0
= 8413 362
imp 8414 95
imp 8411 8415
imp 8416 95
imp 8417 95
all 8418
imp 8419 95
imp 8407 8420
imp 8421 95
imp 8403 8422
imp 8423 95
imp 8402 620
+ 369 8
= 8426 362
imp 8427 95
all 8428
imp 8429 95
imp 8430 95
imp 273 8431
imp 8432 95
imp 8407 8433
imp 8434 95
imp 8425 8435
imp 8436 95
imp 8437 276
imp 8424 8438
all 8439
= 450 519
imp 8441 95
imp 449 8442
imp 8443 95
imp 8444 95
all 8445
imp 8446 95
imp 299 8447
imp 8448 95
imp 445 8449
imp 8450 95
imp 293 638
= 323 519
imp 8453 95
all 8454
imp 8455 95
imp 8456 95
imp 322 8457
imp 8458 95
imp 299 8459
imp 8460 95
imp 8452 8461
imp 8462 95
= 430 362
imp 8463 8464
imp 8451 8465
all 8466
all 8467
spec 492 113 668
spec 8468 20 8469
spec 8440 0 8470
spec 8401 8 8471
mp 8346 8472 668
mp 316 8473 668
* 0 20
+ 8475 8
+ 149 20
= 0 8477
= 8477 45
* 0 113
= 304 8480
spec 72 20 668
spec 8481 0 8482
refl 372
law 8484
subst 8479 76 8475 8483 8485
subst 8478 372 8476 8486 8485
+ 8 8475
= 28 45
spec 18 8 668
spec 8489 8475 8490
= 8368 28
refl 8365
law 8493
subst 8492 76 8475 8483 8494
subst 8369 8488 8476 8491 8495
subst 8369 8476 372 8487 8496
subst 8369 372 113 8474 8497
mp 8366 8367 8498
intro 8499
mp 661 668 8500
intro 8501
gen 8502
mp 8348 8364 8503
intro 8504
dne 8505
intro 8506
gen 8507
gen 8508
gen 8509
mp 514 8333 8510
intro 8511
imp 293 95
imp 8370 293
+ 264 0
= 8515 237
imp 8516 95
imp 273 8517
imp 8518 95
imp 8519 95
all 8520
imp 8521 95
imp 8375 8522
imp 8523 95
imp 8514 8524
imp 8525 95
imp 8399 454
imp 8526 8527
imp 8375 8528
imp 8437 279
imp 8424 8530
imp 8407 8531
all 8532
imp 8464 95
imp 322 8534
imp 8535 95
imp 8463 8536
imp 8451 8537
imp 299 8538
all 8539
all 8540
spec 486 113 668
spec 8541 20 8542
spec 8533 8 8543
spec 8529 0 8544
= 1 20
imp 8546 95
= 5 113
imp 8548 95
all 8549
imp 8550 95
imp 2063 95
imp 8552 225
imp 103 8553
spec 202 1 668
spec 8554 20 8555
mp 8551 8556 8321
subst 183 1 20 668 2678
mp 293 668 8558
intro 8559
mp 8547 8557 8560
mp 299 8545 8561
mp 461 8562 668
mp 334 8563 668
mp 431 668 668
intro 8565
intro 8566
mp 433 8564 8567
intro 8568
dne 8569
mp 431 668 8570
intro 8571
+ 383 8
= 8573 0
mp 318 668 668
intro 8575
intro 8576
mp 333 668 8577
intro 8578
dne 8579
mp 293 8580 668
spec 6 0 668
= 8573 16
= 383 0
= 383 8475
refl 75
law 8586
subst 8585 20 1 668 8587
subst 8584 758 1 1479 8588
refl 430
law 8590
subst 8583 75 1 8589 8591
subst 8574 5 0 8582 8592
subst 8574 0 113 8581 8593
mp 431 668 8594
intro 8595
mp 8513 8572 8596
intro 8597
dne 8598
intro 8599
intro 8600
gen 8601
gen 8602
gen 8603
gen 8604
mp 493 8512 8605
intro 8606
mp 458 668 668
intro 8608
intro 8609
mp 460 668 8610
intro 8611
dne 8612
mp 299 8613 668
= 161 128
imp 8615 95
all 8616
imp 8617 95
= 8573 128
imp 8619 95
imp 8618 8620
imp 8621 95
+ 395 20
= 8623 237
imp 8624 95
all 8625
imp 8626 95
imp 8627 95
imp 8618 8628
imp 8629 95
imp 263 8625
imp 8631 95
+ 391 0
= 8633 362
imp 8634 95
imp 8411 8635
imp 8636 95
= 8 20
imp 8638 95
imp 1254 8639
= 161 237
imp 8641 95
all 8642
imp 8643 95
+ 264 8
= 8645 237
imp 8646 95
imp 8644 8647
imp 8648 95
= 259 362
imp 8650 95
all 8651
imp 8652 95
+ 391 20
= 8654 362
imp 8655 95
imp 8653 8656
imp 8657 95
* 237 8
+ 8659 0
= 8660 362
imp 8661 95
imp 8411 8662
imp 8663 95
imp 2627 282
imp 8665 95
imp 8664 8666
imp 8658 8667
= 236 519
imp 8669 95
all 8670
imp 8671 95
* 362 237
+ 8673 113
= 8674 519
imp 8675 95
imp 8672 8676
imp 8677 95
= 10 519
imp 8679 95
all 8680
imp 8681 95
* 362 8
+ 8683 0
= 8684 519
imp 8685 95
imp 8682 8686
imp 8687 95
imp 1254 95
imp 1423 8689
imp 8690 95
imp 8688 8691
imp 8678 8692
all 8693
= 259 628
imp 8695 95
all 8696
imp 8697 95
* 519 362
+ 8699 20
= 8700 628
imp 8701 95
imp 8698 8702
imp 8703 95
= 10 628
imp 8705 95
all 8706
imp 8707 95
* 519 8
+ 8709 0
= 8710 628
imp 8711 95
imp 8708 8712
imp 8713 95
imp 1428 282
imp 8715 95
imp 8714 8716
imp 8704 8717
all 8718
all 8719
= 259 643
imp 8721 95
all 8722
imp 8723 95
* 628 113
+ 8725 20
= 8726 643
imp 8727 95
imp 8724 8728
imp 8729 95
= 10 643
imp 8731 95
all 8732
imp 8733 95
* 628 8
+ 8735 0
= 8736 643
imp 8737 95
imp 8734 8738
imp 8739 95
imp 8740 284
imp 8730 8741
all 8742
all 8743
all 8744
v n10
= 265 8746
imp 8747 95
imp 263 8748
imp 8749 95
= 275 8746
imp 8751 95
imp 273 8752
imp 8753 95
imp 8754 284
imp 8750 8755
all 8756
all 8757
all 8758
all 8759
spec 291 237 668
spec 8760 128 8761
spec 8745 113 8762
spec 8720 8 8763
spec 8694 0 8764
spec 8668 20 8765
mp 8649 8766 668
mp 8632 8767 668
mp 8638 668 668
intro 8769
intro 8770
mp 8640 8768 8771
intro 8772
dne 8773
subst 8637 8 20 8774 668
intro 8775
mp 263 668 668
mp 8624 8777 668
intro 8778
mp 8632 8776 8779
mp 269 668 8780
intro 8781
gen 8782
mp 8626 668 8783
intro 8784
dne 8785
intro 8786
mp 8627 668 668
intro 8788
intro 8789
mp 8629 668 8790
intro 8791
dne 8792
mp 8627 8787 8793
intro 8794
mp 8618 668 668
intro 8796
intro 8797
mp 8629 668 8798
intro 8799
dne 8800
mp 8618 8795 8801
intro 8802
= 8 128
imp 8370 8804
imp 8375 8630
imp 8806 95
imp 8805 8807
mp 8806 668 668
intro 8809
intro 8810
mp 8808 668 8811
intro 8812
dne 8813
mp 8375 8814 668
mp 8630 8803 8815
intro 8816
mp 451 668 668
intro 8818
intro 8819
mp 453 668 8820
intro 8821
dne 8822
mp 451 8817 8823
intro 8824
mp 449 668 668
intro 8826
intro 8827
mp 453 668 8828
intro 8829
dne 8830
mp 449 8825 8831
intro 8832
mp 454 8833 668
mp 8622 668 8834
intro 8835
gen 8836
mp 456 8614 8837
intro 8838
dne 8839
intro 8840
intro 8841
intro 8842
gen 8843
gen 8844
gen 8845
gen 8846
mp 487 8607 8847
intro 8848
= 430 128
imp 8850 95
imp 322 8851
imp 8852 95
imp 8853 95
all 8854
imp 8855 95
imp 8856 95
all 8857
imp 8858 95
imp 225 8859
spec 442 8 668
spec 8860 0 8861
spec 8554 0 8555
spec 103 0 668
mp 103 8863 8864
subst 183 1 0 668 2678
mp 183 668 8866
intro 8867
mp 8552 8865 8868
mp 225 8862 8869
imp 8348 95
imp 8370 183
imp 279 95
all 8873
imp 8874 95
imp 8375 8875
imp 8876 95
imp 8872 8877
imp 8878 95
imp 8879 95
all 8880
imp 8881 95
spec 8880 8 668
imp 454 8526
imp 279 8424
all 8885
imp 8536 8451
all 8887
all 8888
spec 465 113 668
spec 8889 20 8890
spec 8886 8 8891
spec 8884 0 8892
mp 434 8893 668
mp 461 8883 8894
intro 8895
mp 8882 668 8896
intro 8897
gen 8898
mp 436 668 8899
intro 8900
dne 8901
mp 8871 668 8902
intro 8903
gen 8904
mp 439 8870 8905
intro 8906
dne 8907
mp 478 668 8908
intro 8909
imp 183 2672
* 8 1
+ 8912 0
= 8913 20
imp 8914 95
imp 231 8915
imp 8916 95
imp 8917 95
all 8918
imp 8919 95
imp 225 8920
imp 8921 95
imp 8911 8922
imp 8923 95
spec 476 1 668
intro 2678
mp 8911 668 8926
imp 225 8552
spec 181 1 668
spec 8928 0 8929
mp 225 8930 668
subst 2838 0 1 668 2840
mp 2063 8931 8932
intro 8933
dne 8934
intro 8935
mp 8921 8927 8936
intro 8937
mp 8924 8925 8938
intro 8939
mp 478 668 8940
intro 8941
mp 184 8910 8942
intro 8943
dne 8944
gen 8945
gen 8946
mp 480 8849 8947
intro 8948
spec 8928 20 8929
= 221 160
imp 8951 95
all 8952
imp 8953 95
imp 178 225
imp 8954 8955
spec 5101 185 5102
spec 8956 20 8957
imp 103 410
spec 167 1 668
spec 8959 0 8960
mp 103 8961 8864
mp 410 8958 8962
mp 322 668 668
intro 8964
intro 8965
mp 433 668 8966
intro 8967
dne 8968
mp 322 8963 8969
mp 299 8950 8970
refl 20
law 8972
subst 317 20 1 668 8973
mp 8546 8971 8974
intro 8975
dne 8976
intro 8977
mp 445 668 8978
spec 455 0 668
mp 434 8980 668
intro 8981
intro 8982
mp 458 8979 8983
intro 8984
intro 8985
gen 8986
gen 8987
gen 8988
gen 8989
mp 466 8949 8990
intro 8991
spec 226 0 668
mp 225 8993 668
imp 8342 95
all 8995
imp 8996 95
imp 8355 95
all 8998
imp 8999 95
refl 8
law 9001
subst 494 8 185 668 9002
= 10 160
imp 9004 95
all 9005
imp 9006 95
* 160 0
+ 9008 8
= 9009 128
imp 9010 95
all 9011
imp 9012 95
imp 9013 95
imp 9007 9014
imp 9015 95
imp 9016 95
all 9017
spec 428 0 668
spec 427 20 9019
= 10 235
imp 9021 95
all 9022
imp 9023 95
* 258 8
+ 9025 0
= 9026 237
imp 9027 95
imp 9024 9028
imp 9029 95
imp 9030 95
all 9031
imp 9032 95
imp 9033 95
all 9034
imp 9035 95
= 10 238
imp 9037 95
all 9038
imp 9039 95
+ 243 0
= 9041 362
imp 9042 95
imp 9040 9043
imp 9044 95
imp 9045 95
all 9046
imp 9047 95
imp 9048 95
all 9049
imp 9050 95
spec 9049 0 668
= 161 258
imp 9053 95
all 9054
imp 9055 95
imp 9056 9011
imp 9057 95
spec 9031 8 668
mp 9056 668 668
mp 9010 9060 668
intro 9061
mp 9058 9059 9062
intro 9063
mp 9033 9052 9064
intro 9065
mp 9051 668 9066
intro 9067
gen 9068
mp 9012 668 9069
intro 9070
dne 9071
intro 9072
mp 9013 668 668
intro 9074
intro 9075
mp 9015 668 9076
intro 9077
dne 9078
mp 9013 9073 9079
intro 9080
mp 9007 668 668
intro 9082
intro 9083
mp 9015 668 9084
intro 9085
dne 9086
mp 9007 9081 9087
intro 9088
mp 9016 9089 668
mp 9036 668 9090
intro 9091
gen 9092
mp 9018 9020 9093
intro 9094
dne 9095
subst 9000 185 8 9003 9096
mp 8997 668 9097
intro 9098
gen 9099
mp 188 8994 9100
intro 9101
dne 9102
intro 9103
gen 9104
gen 9105
mp 443 8992 9106
intro 9107
= 417 160
imp 9109 95
all 9110
imp 9111 95
imp 9112 95
imp 415 9113
imp 9114 95
imp 9115 95
all 9116
imp 9117 95
imp 427 9118
all 9119
= 9009 1
imp 9121 95
all 9122
imp 9123 95
imp 9124 95
imp 9007 9125
imp 9126 95
imp 9127 95
all 9128
imp 9129 95
ind 427
+ 64 1
= 9132 1
imp 9133 95
all 9134
imp 9135 95
imp 9136 95
imp 410 9137
imp 9138 95
spec 9128 1 668
spec 410 0 668
mp 410 668 9141
* 185 1
+ 9143 1
= 9144 1
spec 9134 1 668
* 9 1
+ 9147 1
= 9148 0
mul0 185
law 9150
add0 9143
law 9152
subst 9149 9143 1 9151 9153
mp 9145 9146 9154
intro 9155
mp 9136 9142 9156
intro 9157
mp 9139 9140 9158
intro 9159
mp 9130 9131 9160
+ 246 8
= 9162 258
imp 9163 95
all 9164
imp 9165 95
imp 9166 95
imp 9024 9167
imp 9168 95
imp 9169 95
all 9170
imp 9171 95
mp 421 668 668
intro 9173
intro 9174
mp 423 668 9175
intro 9176
dne 9177
* 238 0
+ 9179 8
= 9180 235
imp 9181 95
all 9182
imp 9183 95
imp 9184 95
imp 9040 9185
imp 9186 95
imp 9187 95
all 9188
imp 9189 95
= 9 258
imp 9191 95
s 160
+ 9193 0
= 9194 235
imp 9195 95
all 9196
imp 9197 95
+ 246 160
= 9199 258
imp 9200 95
all 9201
imp 9202 95
imp 9203 95
imp 9198 9204
imp 9205 95
spec 9188 9 668
= 161 235
imp 9208 95
all 9209
imp 9210 95
imp 1035 95
s 258
+ 9213 0
= 9214 8
imp 9215 95
all 9216
imp 9217 95
imp 9212 9218
imp 5694 9219
spec 202 9 668
spec 9220 258 9221
mp 9211 9222 668
mp 9192 9223 668
mp 9198 668 9224
+ 416 9
= 9226 160
spec 9201 0 668
+ 243 160
= 9229 0
s 417
+ 243 20
s 9232
= 9233 185
refl 9231
law 9235
subst 9234 417 20 668 9236
addS 416 8
law 9238
subst 9230 9231 160 9237 9239
mp 9227 9228 9240
intro 9241
mp 9203 9225 9242
intro 9243
mp 9206 9207 9244
intro 9245
mp 9190 668 9246
intro 9247
= 221 235
imp 9249 95
all 9250
imp 9251 95
+ 246 1
= 9253 258
imp 9254 95
all 9255
imp 9256 95
imp 9257 95
imp 9252 9258
imp 9259 95
spec 9188 1 668
spec 410 113 668
mp 9252 668 9262
* 258 185
+ 9264 1
= 9265 160
spec 9255 185 668
* 235 9
+ 9268 1
= 9269 0
+ 416 258
+ 243 235
= 9272 0
+ 70 0
+ 70 160
= 9274 9275
= 0 235
= 0 160
refl 9
law 9279
subst 9278 9 258 668 9280
refl 258
law 9282
subst 9277 258 9 9281 9283
+ 64 9
refl 9285
law 9286
subst 9276 9 258 9284 9287
subst 9273 9226 160 9240 9288
mulS 258 0
law 9290
add0 9264
law 9292
subst 9270 9264 9271 9291 9293
subst 9270 9271 160 9289 9294
mp 9266 9267 9295
intro 9296
mp 9257 9263 9297
intro 9298
mp 9260 9261 9299
intro 9300
mp 9190 668 9301
intro 9302
mp 9192 9248 9303
intro 9304
dne 9305
mp 9190 668 9306
intro 9307
gen 9308
mp 420 9178 9309
intro 9310
dne 9311
intro 9312
mp 415 668 668
intro 9314
intro 9315
mp 423 668 9316
intro 9317
dne 9318
mp 415 9313 9319
mp 9172 668 9320
intro 9321
gen 9322
mp 426 668 9323
intro 9324
dne 9325
intro 9326
gen 9327
mp 9120 9161 9328
gen 9329
mp 429 9108 9330
intro 9331
gen 8962
mp 411 9332 9333
intro 9334
+ 8659 128
* 362 9336
= 9337 0
* 391 0
+ 9339 393
* 8673 8
* 362 128
+ 9341 9342
= 9343 0
+ 76 393
+ 149 9342
= 9346 8335
refl 9345
law 9348
subst 9347 393 8 668 9349
+ 70 9342
= 9343 9351
refl 9340
law 9353
subst 9352 391 20 668 9354
subst 9344 9345 372 9350 9355
* 128 237
* 0 9357
* 113 237
+ 9358 9359
= 0 9343
+ 9358 393
* 237 362
* 8 9363
+ 9364 9342
+ 9364 0
= 9365 9366
* 0 362
= 367 9368
spec 72 237 668
spec 9369 113 9370
refl 9362
law 9372
subst 9367 393 9359 9371 9373
+ 0 9342
= 9343 9375
= 9341 0
* 9357 0
* 9363 8
= 9379 0
* 0 237
* 128 9381
* 8 362
* 237 9383
= 9384 0
* 0 128
* 9386 237
* 8 237
* 9388 0
* 8 369
= 9389 9390
spec 92 0 668
spec 91 128 9392
spec 9391 237 9393
* 395 237
* 8659 362
= 9396 9368
= 369 9381
spec 72 128 668
spec 9398 0 9399
refl 9395
law 9401
subst 9397 395 9386 9400 9402
= 0 9396
* 8659 0
* 237 65
= 9405 9406
* 8683 0
* 362 65
= 9408 9409
all 9410
spec 92 128 668
spec 9411 0 9412
spec 9407 237 9413
subst 9404 9395 9382 9414 9402
subst 9385 9395 9387 9403 9415
subst 9385 9387 9358 9394 9416
* 128 369
* 237 8683
= 9419 369
spec 9369 0 9370
refl 9418
law 9422
subst 9420 369 9381 9421 9423
* 9363 0
* 237 367
= 9425 9426
spec 9411 237 9412
spec 9427 0 9428
subst 9380 9418 9382 9424 9429
subst 9380 9382 9358 9417 9430
= 9341 70
spec 9369 128 9370
refl 9339
law 9434
subst 9432 391 9357 9433 9435
subst 9377 9378 9358 9431 9436
subst 9376 9339 9358 9437 9354
subst 9344 9362 9360 9374 9438
subst 9361 9340 9360 9439 9354
+ 9386 113
* 237 9441
+ 9388 128
* 362 9443
= 9444 0
* 237 9386
+ 9446 393
* 362 9388
+ 9448 9342
= 9449 0
= 9449 9375
= 9448 0
* 0 391
* 8 8673
= 9454 65
refl 9453
law 9456
subst 9455 391 9357 9433 9457
* 9381 128
* 9383 0
* 8 367
= 9460 9461
spec 91 237 9392
spec 9462 128 9463
* 369 128
* 8683 237
= 9466 9381
refl 9465
law 9468
subst 9467 369 9381 9421 9469
= 0 9466
* 8709 0
* 519 65
= 9472 9473
all 9474
spec 92 237 668
spec 9475 0 9476
spec 9410 128 9477
subst 9471 9465 9446 9478 9469
subst 9452 9465 9459 9470 9479
subst 9452 9459 9453 9464 9480
subst 9452 9453 9358 9458 9481
refl 9447
law 9483
subst 9451 9446 9358 9482 9484
subst 9450 9362 9360 9374 9485
+ 9388 0
* 362 9487
+ 9448 367
= 9488 9489
* 519 11
* 519 0
+ 8709 9492
= 9491 9493
all 9494
spec 80 237 668
spec 9495 9386 9496
spec 9490 113 9497
subst 9445 9447 9360 9486 9498
= 9337 367
+ 0 128
= 9336 9501
refl 396
law 9503
subst 9502 395 9386 9400 9504
refl 397
law 9506
subst 9500 396 9441 9505 9507
subst 9338 9442 9360 9499 9508
subst 9338 9360 9340 9440 9509
subst 9338 9340 372 9356 9510
intro 9511
intro 9512
gen 9513
gen 9514
gen 9515
gen 9516
gen 9517
gen 9518
mp 406 9335 9519
intro 9520
= 264 0
* 8 20
* 20 113
= 9524 76
refl 9523
law 9526
subst 9525 20 0 668 9527
= 264 8480
refl 383
law 9530
subst 9529 113 8 668 9531
subst 9522 9523 65 9528 9532
intro 9533
intro 9534
gen 9535
gen 9536
gen 9537
gen 9538
mp 390 9521 9539
intro 9540
+ 8709 237
+ 8683 128
+ 9542 9543
= 9544 0
* 363 0
+ 9546 365
+ 519 362
* 9548 8
+ 237 128
+ 9549 9550
= 9551 0
+ 76 365
+ 149 9550
= 9554 8335
refl 9553
law 9556
subst 9555 365 8 668 9557
+ 70 9550
= 9551 9559
refl 9547
law 9561
subst 9560 363 20 668 9562
subst 9552 9553 372 9558 9563
+ 9368 671
+ 9381 9565
= 0 9551
+ 9381 9368
+ 9568 671
* 8 519
+ 9383 9570
+ 9571 0
+ 9570 0
+ 9383 9573
= 9572 9574
* 20 519
+ 9576 8
+ 9577 0
+ 9576 11
= 9578 9579
all 9580
spec 26 9381 668
spec 9581 9368 9582
spec 9575 671 9583
+ 9568 365
+ 9571 9550
= 9586 9572
= 557 5364
spec 18 128 668
spec 9588 113 9589
refl 9585
law 9591
subst 9587 365 671 9590 9592
+ 0 9550
= 9551 9594
= 9549 0
* 718 0
+ 362 519
* 9598 8
= 9599 0
+ 369 367
+ 8683 8709
= 9602 0
+ 9381 367
+ 9383 8709
+ 9383 0
= 9605 9606
* 0 519
= 9492 9608
spec 72 362 668
spec 9609 0 9610
refl 9604
law 9612
subst 9607 367 9368 9611 9613
+ 0 8709
= 9602 9615
refl 9601
law 9617
subst 9616 369 9381 9421 9618
subst 9603 9604 9568 9614 9619
* 9598 0
+ 367 9492
= 9621 9622
+ 519 8
* 9624 0
+ 9492 65
= 9625 9626
all 9627
spec 86 237 668
spec 9628 362 9629
spec 9623 0 9630
subst 9600 9601 9568 9620 9631
= 9549 70
spec 5373 237 5374
refl 9546
law 9635
subst 9633 363 718 9634 9636
subst 9596 9597 9568 9632 9637
subst 9595 9546 9568 9638 9562
subst 9552 9585 9569 9593 9639
subst 9552 9569 9566 9584 9640
subst 9567 9547 9566 9641 9562
+ 9368 128
+ 9381 113
+ 9643 9644
+ 9570 237
+ 9383 128
+ 9646 9647
= 9648 0
+ 9381 671
+ 9368 9650
+ 9570 9606
= 9652 9574
* 20 628
+ 9654 11
+ 9654 0
+ 8 9656
= 9655 9657
all 9658
spec 37 9368 668
spec 9659 9381 9660
spec 9653 671 9661
+ 128 9644
+ 9368 9663
+ 237 9647
+ 9570 9665
= 9666 9573
= 9665 0
+ 9381 365
+ 9383 9550
= 9670 9606
refl 9669
law 9672
subst 9671 365 671 9590 9673
+ 237 9606
+ 9383 557
= 9675 9676
+ 362 11
+ 8 544
= 9678 9679
all 9680
spec 37 128 668
spec 9681 9381 9682
spec 9677 113 9683
subst 9668 9669 9650 9674 9684
refl 9664
law 9686
subst 9667 9663 9650 9685 9687
+ 9646 0
+ 9570 557
= 9689 9690
+ 9654 8
+ 9692 0
= 9693 9655
all 9694
spec 26 9368 668
spec 9695 128 9696
spec 9691 9644 9697
subst 9649 9664 9651 9688 9698
subst 9649 9651 9566 9662 9699
+ 9643 370
+ 9646 9543
= 9702 9689
= 9543 9501
refl 370
law 9705
subst 9704 369 9381 9421 9706
refl 9701
law 9708
subst 9703 370 9644 9707 9709
+ 0 9543
= 9544 9711
= 9542 5364
refl 368
law 9714
subst 9713 367 9368 9611 9715
refl 371
law 9717
subst 9712 368 9643 9716 9718
subst 9545 9701 9645 9710 9719
subst 9545 9645 9566 9700 9720
subst 9545 9566 9547 9642 9721
subst 9545 9547 372 9564 9722
intro 9723
intro 9724
gen 9725
gen 9726
gen 9727
gen 9728
gen 9729
gen 9730
gen 9731
mp 382 9541 9732
intro 9733
+ 759 8
= 0 9735
= 9735 0
= 9735 16
refl 356
law 9739
subst 9738 355 1 1468 9740
subst 9737 5 0 8582 9741
subst 9736 356 0 9742 9740
subst 281 0 356 9743 668
intro 9744
gen 9745
gen 9746
gen 9747
mp 361 9734 9748
intro 9749
spec 17 57 8306
= 0 2900
= 2900 0
s 2
s 1507
= 9755 185
refl 9754
law 9757
subst 9756 2 0 1854 9758
addS 0 1
law 9760
subst 9753 9754 185 9759 9761
refl 6712
law 9763
subst 9752 6712 185 9762 9764
subst 1029 6712 221 9751 9765
gen 9766
mp 354 9750 9767
intro 9768
= 365 0
= 680 28
refl 3474
law 9772
subst 9771 20 0 668 9773
+ 0 113
= 365 9775
refl 345
law 9777
subst 9776 113 8 668 9778
subst 9770 3474 11 9774 9779
intro 9780
intro 9781
gen 9782
gen 9783
gen 9784
gen 9785
mp 352 9769 9786
intro 9787
imp 196 95
spec 233 0 668
spec 232 8 9790
mp 9789 9791 668
mp 178 668 9792
intro 9793
dne 9794
intro 9795
gen 9796
gen 9797
mp 344 9788 9798
intro 9799
= 259 128
imp 9801 95
all 9802
imp 9803 95
imp 9804 307
imp 9805 95
= 113 20
imp 9807 95
imp 105 9808
= 236 237
imp 9810 95
all 9811
imp 9812 95
+ 274 113
= 9814 237
imp 9815 95
imp 9813 9816
imp 9817 95
= 572 362
imp 9819 95
all 9820
imp 9821 95
+ 8412 128
= 9823 362
imp 9824 95
imp 9822 9825
imp 9826 95
imp 1260 95
imp 40 9828
imp 9829 95
imp 8664 9830
imp 9827 9831
= 564 519
imp 9833 95
all 9834
imp 9835 95
* 362 113
+ 9837 237
= 9838 519
imp 9839 95
imp 9836 9840
imp 9841 95
imp 2628 95
imp 280 9843
imp 9844 95
imp 8688 9845
imp 9842 9846
all 9847
* 519 128
+ 9849 20
= 9850 628
imp 9851 95
imp 8698 9852
imp 9853 95
imp 8714 8666
imp 9854 9855
all 9856
all 9857
spec 8745 8 8762
spec 9858 113 9859
spec 9848 0 9860
spec 9832 20 9861
mp 9818 9862 668
mp 8632 9863 668
mp 9807 668 668
intro 9865
intro 9866
mp 9809 9864 9867
intro 9868
dne 9869
intro 9870
mp 8632 9871 8779
mp 9807 668 9872
intro 9873
gen 9874
mp 8626 668 9875
intro 9876
dne 9877
intro 9878
mp 8627 9879 8793
intro 9880
mp 8618 9881 8801
intro 9882
= 1 113
imp 9884 95
= 5 128
imp 9886 95
all 9887
imp 9888 95
spec 8554 113 8555
spec 103 113 668
mp 9889 9890 9891
subst 183 1 113 668 2678
mp 8370 668 9893
intro 9894
mp 9885 9892 9895
mp 8375 8814 9896
mp 8630 9883 9897
intro 9898
mp 9804 668 668
mp 306 9900 668
intro 9901
mp 9806 9899 9902
mp 40 668 9903
intro 9904
gen 9905
mp 308 668 9906
intro 9907
dne 9908
intro 9909
mp 309 668 668
intro 9911
intro 9912
mp 311 668 9913
intro 9914
dne 9915
mp 309 9910 9916
intro 9917
mp 303 668 668
intro 9919
intro 9920
mp 311 668 9921
intro 9922
dne 9923
mp 303 9918 9924
intro 9925
mp 313 668 668
intro 9927
intro 9928
mp 315 668 9929
intro 9930
dne 9931
mp 299 9932 8561
mp 312 9926 9933
mp 105 668 9934
intro 9935
subst 2838 0 113 8581 2840
mp 295 668 668
intro 9938
intro 9939
mp 315 668 9940
intro 9941
dne 9942
mp 293 9943 668
subst 281 113 0 9937 9944
mp 105 668 9945
intro 9946
mp 8513 9936 9947
intro 9948
dne 9949
intro 9950
intro 9951
gen 9952
gen 9953
gen 9954
gen 9955
mp 340 9800 9956
intro 9957
= 237 185
imp 9959 95
all 9960
spec 226 128 668
= 221 258
imp 9963 95
all 9964
imp 9965 95
= 236 8
imp 9967 95
all 9968
imp 9969 95
imp 9970 225
imp 9252 9971
spec 5101 160 5102
spec 9972 128 9973
spec 8959 20 8960
mp 8551 9975 8321
mp 9966 9974 9976
intro 8777
intro 9978
mp 268 668 9979
intro 9980
dne 9981
mp 263 9977 9982
mp 8407 9962 9983
= 128 20
imp 280 95
imp 9985 9986
imp 9987 95
= 236 9
imp 9989 95
all 9990
imp 9991 95
* 185 128
+ 9993 113
= 9994 362
imp 9995 95
imp 9992 9996
imp 9997 95
* 185 20
+ 9999 8
= 10000 362
imp 10001 95
imp 165 10002
imp 10003 95
= 544 8
imp 10005 95
all 10006
imp 10007 95
imp 5564 2628
imp 10008 10009
spec 206 128 668
spec 10010 20 10011
= 259 160
imp 10013 95
all 10014
imp 10015 95
* 9 113
+ 10017 20
= 10018 519
+ 64 128
= 10020 519
imp 10021 8300
imp 10019 10022
imp 10016 10023
= 236 258
imp 10025 95
all 10026
imp 10027 95
* 160 8
+ 10029 113
= 10030 628
+ 9008 237
= 10032 628
imp 10033 196
imp 10031 10034
imp 10028 10035
all 10036
= 572 235
imp 10038 95
all 10039
imp 10040 95
+ 9025 128
= 10042 643
+ 416 20
= 10044 643
imp 10045 196
imp 10043 10046
imp 10041 10047
all 10048
all 10049
= 244 8746
= 247 8746
imp 10052 196
imp 10051 10053
imp 242 10054
all 10055
all 10056
all 10057
v n11
= 244 10059
= 247 10059
imp 10061 196
imp 10060 10062
imp 242 10063
all 10064
all 10065
all 10066
all 10067
spec 256 362 668
spec 10068 0 10069
spec 10058 8 10070
spec 10050 113 10071
spec 10037 20 10072
spec 10024 128 10073
mp 165 10074 668
mp 10001 10075 668
mp 9995 10076 668
mp 8084 10012 10077
= 572 160
imp 10079 95
all 10080
imp 10081 95
* 9 237
+ 10083 128
= 10084 519
+ 64 20
= 10086 519
imp 10087 5564
imp 10085 10088
imp 10082 10089
= 564 258
imp 10091 95
all 10092
imp 10093 95
+ 10029 237
= 10095 628
+ 9008 113
= 10097 628
imp 10098 196
imp 10096 10099
imp 10094 10100
all 10101
= 3421 235
imp 10103 95
all 10104
imp 10105 95
+ 9025 362
= 10107 643
imp 10108 10046
imp 10106 10109
all 10110
all 10111
spec 10058 113 10070
spec 10112 8 10113
spec 10102 128 10114
spec 10090 20 10115
mp 9992 10116 668
mp 9995 10117 668
mp 10001 10118 668
mp 586 10078 10119
mp 9985 668 10120
+ 9993 8
= 9994 10122
= 9501 45
imp 10124 9985
= 5364 16
imp 10126 1423
all 10127
spec 49 113 668
spec 10128 8 10129
spec 10125 9993 10130
= 10084 0
= 519 0
= 10018 10086
subst 620 128 20 10120 5351
refl 10000
law 10136
subst 10134 20 128 10135 10137
= 0 10018
subst 10139 10000 362 668 10137
subst 10133 10000 10122 10138 10140
subst 10132 362 10122 10141 668
mp 10123 10131 10142
mp 280 10121 10143
intro 10144
intro 10145
mp 10001 668 668
intro 10147
intro 10148
mp 10003 668 10149
intro 10150
dne 10151
mp 10001 10146 10152
intro 10153
mp 165 668 668
intro 10155
intro 10156
mp 10003 668 10157
intro 10158
dne 10159
mp 165 10154 10160
intro 10161
+ 8480 20
= 10163 519
imp 10164 95
imp 5694 10165
imp 10166 95
subst 10167 237 185 668 668
mp 10004 10162 10168
intro 10169
mp 9995 668 668
intro 10171
intro 10172
mp 9997 668 10173
intro 10174
dne 10175
mp 9995 10170 10176
intro 10177
mp 9992 668 668
intro 10179
intro 10180
mp 9997 668 10181
intro 10182
dne 10183
mp 9992 10178 10184
intro 10185
= 572 8
imp 10187 95
all 10188
imp 10189 95
+ 9381 128
= 10191 519
imp 10192 95
imp 10190 10193
imp 10194 95
subst 10195 237 185 668 668
mp 9998 10186 10196
mp 9988 668 10197
intro 10198
gen 10199
mp 9961 9984 10200
intro 10201
dne 10202
intro 10203
intro 10204
gen 10205
gen 10206
gen 10207
gen 10208
gen 10209
gen 10210
mp 292 9958 10211
intro 10212
* 238 20
+ 10214 128
s 10215
+ 10216 0
= 10217 10215
imp 10218 95
all 10219
imp 10220 95
spec 173 244 668
* 238 8
+ 10223 113
+ 10224 0
= 10225 10215
imp 10226 95
all 10227
imp 10228 95
= 10217 10224
imp 10230 95
all 10231
imp 10232 95
* 563 113
+ 10234 237
s 10235
+ 10236 0
* 563 20
+ 10238 128
= 10237 10239
imp 10240 95
all 10241
imp 10242 95
+ 10239 0
= 10244 8
imp 10245 95
all 10246
imp 10247 95
= 10237 8
imp 10249 95
all 10250
imp 10251 95
imp 10248 10252
imp 10243 10253
* 3420 128
+ 10255 362
s 10256
+ 10257 0
= 10258 20
imp 10259 95
all 10260
imp 10261 95
= 10258 8
imp 10263 95
all 10264
imp 10265 95
imp 109 10266
imp 10262 10267
all 10268
s 244
spec 126 10270 668
spec 10269 247 10271
spec 10254 244 10272
+ 10214 238
+ 10274 0
= 10275 10224
imp 10276 95
all 10277
imp 10278 95
= 10217 10274
imp 10280 95
all 10281
imp 10282 95
+ 10234 563
= 10237 10284
imp 10285 95
all 10286
imp 10287 95
+ 10284 0
= 10289 8
imp 10290 95
all 10291
imp 10292 95
imp 10293 10252
imp 10288 10294
spec 10269 9272 10271
spec 10295 247 10296
+ 10214 235
+ 10298 0
= 10299 10274
imp 10300 95
all 10301
imp 10302 95
= 10217 10298
imp 10304 95
all 10305
imp 10306 95
+ 10234 238
= 10237 10308
imp 10309 95
all 10310
imp 10311 95
+ 10308 0
= 10313 8
imp 10314 95
all 10315
imp 10316 95
imp 10317 10252
imp 10312 10318
+ 243 258
spec 10269 10320 10271
spec 10319 9272 10321
= 10270 10320
= 10216 0
imp 10324 10252
spec 111 10270 668
spec 10325 10320 10326
= 0 10298
addS 243 113
law 10329
refl 10320
law 10331
subst 10328 10320 10270 10330 10332
mp 10323 10327 10333
mp 10307 10322 10334
+ 10214 0
= 10336 10214
imp 10337 95
all 10338
imp 10339 95
+ 10234 0
= 10341 10234
imp 10342 95
all 10343
imp 10344 95
+ 10234 8
= 10313 10346
imp 10347 95
all 10348
imp 10349 95
imp 10190 10350
imp 10345 10351
+ 10255 0
= 10353 10255
imp 10354 95
all 10355
imp 10356 95
+ 10255 20
+ 10358 0
+ 10255 8
= 10359 10360
imp 10361 95
all 10362
imp 10363 95
imp 109 10364
imp 10357 10365
all 10366
s 628
* 10368 237
+ 10369 0
= 10370 113
imp 10371 95
all 10372
imp 10373 95
+ 10369 20
+ 10375 0
= 10376 136
imp 10377 95
all 10378
imp 10379 95
imp 109 10380
imp 10374 10381
all 10382
all 10383
spec 145 243 668
spec 10384 243 10385
spec 10367 258 10386
spec 10352 235 10387
spec 98 243 668
mp 10340 10388 10389
mp 242 10390 668
mp 10303 10335 10391
mp 10283 10297 10392
+ 10223 0
= 10394 10224
imp 10395 95
all 10396
imp 10397 95
= 10275 10223
imp 10399 95
all 10400
imp 10401 95
= 10289 10238
imp 10403 95
all 10404
imp 10405 95
+ 10238 0
= 10407 8
imp 10408 95
all 10409
imp 10410 95
imp 10411 10293
imp 10406 10412
+ 10255 3420
+ 10414 0
= 10415 20
imp 10416 95
all 10417
imp 10418 95
= 10415 8
imp 10420 95
all 10421
imp 10422 95
imp 109 10423
imp 10419 10424
all 10425
spec 126 9272 668
spec 10426 246 10427
spec 10413 247 10428
* 238 160
+ 10430 0
= 10431 10223
imp 10432 95
all 10433
imp 10434 95
= 10275 10430
imp 10436 95
all 10437
imp 10438 95
* 563 258
= 10289 10440
imp 10441 95
all 10442
imp 10443 95
+ 10440 0
= 10445 8
imp 10446 95
all 10447
imp 10448 95
imp 10449 10293
imp 10444 10450
spec 10426 9268 10427
spec 10451 246 10452
= 9272 9268
= 10274 0
imp 10455 10293
spec 111 9272 668
spec 10456 9268 10457
= 0 10430
mulS 235 8
law 10460
refl 9268
law 10462
subst 10459 9268 9272 10461 10463
mp 10454 10458 10464
mp 10439 10453 10465
= 572 238
imp 10467 95
all 10468
imp 10469 95
= 564 563
imp 10471 95
all 10472
imp 10473 95
* 563 8
= 10445 10475
imp 10476 95
all 10477
imp 10478 95
imp 5694 10479
imp 10474 10480
= 3421 3420
imp 10482 95
all 10483
imp 10484 95
* 3420 20
+ 10486 0
* 3420 8
= 10487 10488
imp 10489 95
all 10490
imp 10491 95
imp 109 10492
imp 10485 10493
all 10494
+ 10368 0
= 10496 113
imp 10497 95
all 10498
imp 10499 95
* 10368 20
+ 10501 0
= 10502 149
imp 10503 95
all 10504
imp 10505 95
imp 109 10506
imp 10500 10507
all 10508
all 10509
spec 158 235 668
spec 10510 235 10511
spec 10495 9 10512
spec 10481 0 10513
spec 98 235 668
mp 10470 10514 10515
mp 178 10516 668
mp 10435 10466 10517
mp 10402 10429 10518
= 247 247
spec 10396 20 668
refl 247
law 10522
mp 10520 10521 10523
intro 10524
mp 10398 10519 10525
mp 10279 10393 10526
mp 10233 10273 10527
= 247 244
= 10224 0
imp 10530 10248
spec 111 247 668
spec 10531 244 10532
= 0 10215
refl 244
law 10535
subst 10534 244 237 668 10536
subst 10530 237 244 10537 668
mp 10529 10533 10538
mp 10229 10528 10539
mp 10221 10222 10540
intro 10541
mp 178 10542 9792
intro 10543
dne 10544
intro 10545
intro 10546
intro 10547
gen 10548
gen 10549
gen 10550
gen 10551
gen 10552
gen 10553
mp 257 10213 10554
intro 10555
imp 2838 95
spec 202 0 668
spec 201 8 10558
imp 122 95
imp 10560 510
spec 198 8 668
spec 10561 0 10562
mp 192 10563 668
mp 196 10559 10564
spec 8099 0 8100
subst 2838 0 8 668 2840
mp 105 10566 10567
mp 109 668 10568
intro 10569
mp 10557 10565 10570
intro 10571
gen 10572
gen 10573
mp 234 10556 10574
intro 10575
spec 190 0 668
mp 184 10577 8934
intro 10578
gen 10579
mp 227 10576 10580
intro 10581
mp 211 8295 668
intro 10583
intro 10584
gen 10585
gen 10586
gen 10587
mp 220 10582 10588
intro 10589
= 161 20
imp 10591 95
all 10592
imp 10593 95
spec 173 8 668
= 259 20
imp 10596 95
all 10597
imp 10598 95
imp 109 5694
imp 10599 10600
= 236 20
imp 10602 95
all 10603
imp 10604 95
imp 109 9970
imp 10605 10606
all 10607
spec 126 9 668
spec 10608 0 10609
spec 10601 8 10610
imp 282 5694
imp 122 10612
spec 202 8 668
spec 10613 0 10614
mp 109 10615 668
mp 179 10616 668
mp 178 10611 10617
mp 196 10618 668
mp 10594 10595 10619
intro 10620
dne 10621
intro 10622
intro 10623
gen 10624
gen 10625
mp 207 10590 10626
intro 10627
mp 184 10577 668
= 236 113
imp 10630 95
all 10631
imp 10632 95
spec 10631 0 668
+ 235 8
= 10635 0
= 0 134
refl 136
law 10638
subst 10637 136 20 668 10639
subst 317 20 136 10640 8973
= 10635 129
+ 57 9775
+ 113 185
+ 128 9
= 0 10645
= 10645 0
+ 113 221
+ 128 1614
= 10649 0
+ 57 114
+ 57 2798
= 10652 221
= 129 9501
spec 18 113 668
spec 10654 0 10655
refl 10651
law 10657
subst 10653 114 9775 10656 10658
+ 128 221
+ 57 129
= 10660 10661
+ 237 11
+ 8 557
= 10663 10664
all 10665
spec 37 113 668
spec 10666 57 10667
spec 10662 0 10668
subst 10650 10651 10643 10659 10669
= 10645 129
refl 10644
law 10672
subst 10671 185 221 9766 10673
subst 10647 10648 10643 10670 10674
subst 10646 10644 10643 10675 10673
+ 1767 0
+ 5770 8
= 10678 0
+ 5770 0
= 10680 10661
+ 1614 0
= 10682 3252
all 10683
spec 26 57 668
spec 10684 113 10685
spec 10681 0 10686
subst 10679 10651 10643 10659 10687
= 10635 16
= 235 0
spec 10654 57 10655
= 0 3453
s 1454
+ 128 1
s 10694
= 10695 185
refl 10693
law 10697
subst 10696 1454 113 1456 10698
addS 113 1
law 10700
subst 3628 10693 258 10699 10701
refl 2888
law 10703
subst 10692 2888 258 10702 10704
subst 10690 2888 1767 10691 10705
refl 259
law 10707
subst 10689 258 1767 10706 10708
subst 10636 10677 10643 10688 10709
subst 10636 10643 10644 10676 10710
subst 10642 185 8 9003 10711
subst 10636 136 20 10641 10712
mp 10596 10634 10713
intro 10714
mp 10633 668 10715
intro 10716
gen 10717
mp 188 10629 10718
intro 10719
dne 10720
mp 10599 668 10721
intro 10722
= 113 114
= 0 1454
refl 1574
law 10726
subst 10725 1574 20 1576 10727
subst 10724 1 0 8932 10728
subst 1254 28 8 668 10729
mp 40 668 10730
intro 10731
dne 10732
mp 10599 668 10733
intro 10734
mp 184 10723 10735
intro 10736
dne 10737
mp 10599 668 10738
intro 10739
gen 10740
mp 108 668 10741
intro 10742
dne 10743
intro 10744
intro 10745
gen 10746
gen 10747
mp 203 10628 10748
intro 10749
= 11 160
imp 10751 95
all 10752
imp 10753 95
imp 341 10754
all 10755
imp 198 10756
all 10757
imp 103 95
= 11 1
imp 10760 95
all 10761
imp 10762 95
imp 10759 10763
all 10764
ind 198
mp 103 668 8864
intro 10767
dne 10768
intro 10769
gen 10770
mp 10765 10766 10771
= 28 258
imp 10773 95
all 10774
imp 10775 95
= 11 235
imp 10777 95
all 10778
imp 10779 95
spec 167 0 668
spec 166 20 10781
spec 8301 0 668
imp 2753 9992
spec 167 20 668
spec 10784 0 10785
mp 122 10786 668
subst 9970 185 8 9003 10787
mp 10599 668 10788
intro 10789
mp 10560 10783 10790
mp 510 10782 10791
subst 10780 185 8 9003 10792
mp 10776 668 10793
intro 10794
gen 10795
mp 188 10629 10796
intro 10797
dne 10798
mp 10754 668 10799
intro 10800
= 11 258
imp 10802 95
all 10803
imp 10804 95
spec 103 9 668
subst 10805 1 0 8932 10806
mp 10754 668 10807
intro 10808
mp 184 10801 10809
intro 10810
dne 10811
intro 10812
gen 10813
intro 10814
gen 10815
mp 10758 10772 10816
mp 199 10750 10817
intro 10818
= 185 1
imp 10820 95
= 9 185
imp 10822 95
all 10823
imp 10824 95
imp 10821 10825
imp 190 10826
all 10827
imp 2672 95
= 1 185
imp 10830 95
all 10831
imp 10832 95
imp 10829 10833
ind 190
mp 2672 668 2678
intro 10836
dne 10837
intro 10838
mp 10834 10835 10839
= 185 185
spec 10823 0 668
refl 185
law 10843
mp 10841 10842 10844
intro 10845
intro 10846
intro 10847
gen 10848
mp 10828 10840 10849
mp 191 10819 10850
intro 10851
mp 178 10611 668
spec 111 0 668
spec 110 8 10854
subst 494 8 0 668 9002
mp 2838 10855 10856
mp 196 10853 10857
mp 10594 10595 10858
intro 10859
intro 10860
gen 10861
gen 10862
mp 182 10852 10863
intro 10864
nz 0
law 10866
+ 8 185
= 10868 1507
+ 0 9
= 10870 2
= 9 1
imp 10871 10872
+ 0 160
= 10874 16
= 160 8
imp 10875 10876
all 10877
spec 49 185 668
spec 10878 1 10879
spec 10873 8 10880
+ 20 9
= 10882 0
+ 160 8
= 10884 0
= 0 1574
refl 1507
law 10887
subst 10886 1507 8 1509 10888
subst 10885 8 1507 10889 668
+ 57 16
= 0 10884
+ 1795 8
= 10893 0
= 3253 221
spec 8489 0 8490
refl 3252
law 10897
subst 10895 11 16 10896 10898
+ 1795 0
+ 57 28
= 10900 10901
spec 10684 8 10685
spec 10902 0 10903
subst 10894 3252 10891 10899 10904
= 10884 16
spec 8489 57 8490
s 1574
= 10908 185
refl 9755
law 10910
subst 10909 1507 8 1509 10911
addS 8 1
law 10913
subst 3038 9755 9 10912 10914
subst 5108 2900 9 10915 5110
subst 1035 2900 1614 10907 10916
refl 10
law 10918
subst 10906 9 1614 10917 10919
subst 10885 10682 10891 10905 10920
subst 10892 10 10891 10921 10919
+ 8 221
+ 20 1614
= 10924 0
+ 20 221
= 10926 10901
+ 113 11
+ 8 114
= 10928 10929
all 10930
spec 37 8 668
spec 10931 57 10932
spec 10927 0 10933
subst 10925 3252 10891 10899 10934
= 10882 28
refl 10868
law 10937
subst 10936 185 221 9766 10938
subst 10883 10923 10891 10935 10939
subst 10883 10891 10 10922 10940
subst 10883 10 1507 10890 10941
mp 10869 10881 10942
mp 10820 10867 10943
mp 95 668 10944
intro 10945
gen 10946
mp 171 668 10947
intro 10948
dne 10949
intro 10950
gen 10951
mp 174 10865 10952
intro 10953
spec 10014 0 668
+ 258 8
= 10956 185
= 0 136
refl 28
law 10959
subst 10958 28 8 668 10960
subst 494 8 28 10961 9002
= 10956 0
+ 57 45
s 28
s 136
= 0 10966
= 10966 0
+ 45 57
+ 8 113
+ 10970 57
= 10971 0
+ 0 1795
= 10923 3252
spec 37 0 668
spec 36 57 10975
spec 10974 20 10976
+ 0 2875
+ 8 2888
= 10979 11
= 114 9775
spec 18 20 668
spec 10981 57 10982
refl 10978
law 10984
subst 10980 2875 1795 10983 10985
+ 10970 0
= 10987 10929
spec 26 0 668
spec 25 20 10989
spec 10988 57 10990
subst 10972 10978 10973 10986 10991
subst 10972 10973 10964 10977 10992
s 45
= 0 10971
+ 45 1
s 10996
+ 10970 1
s 10998
= 10999 185
add0 45
law 11001
refl 10997
law 11003
subst 11000 10996 45 11002 11004
addS 45 1
law 11006
subst 10972 10997 10994 11005 11007
refl 10969
law 11009
subst 10995 10969 10994 11008 11010
= 10966 185
spec 10981 0 10982
refl 10965
law 11014
subst 11012 28 45 11013 11015
subst 10968 10994 10969 11011 11016
subst 10968 10969 10964 10993 11017
subst 10967 10965 10964 11018 11015
+ 1767 8
= 11020 0
+ 57 136
= 11022 221
refl 10901
law 11024
subst 11023 28 45 11013 11025
= 10677 10651
spec 10684 20 10685
spec 11027 0 11028
subst 11021 10901 10964 11026 11029
= 10956 16
= 10693 185
refl 10908
law 11033
subst 11032 1574 20 1576 11034
addS 20 1
law 11036
subst 3043 10908 160 11035 11037
subst 5714 2875 160 11038 5716
subst 6239 2875 1795 10983 11039
refl 161
law 11041
subst 11031 160 1795 11040 11042
subst 10963 10900 10964 11030 11043
subst 10963 10964 10965 11019 11044
subst 10957 28 8 10962 11045
mp 162 10955 11046
intro 11047
mp 10016 668 11048
intro 11049
gen 11050
mp 108 668 11051
intro 11052
dne 11053
intro 11054
gen 11055
gen 11056
mp 168 10954 11057
intro 11058
+ 393 0
= 11060 147
imp 11061 95
all 11062
imp 11063 95
+ 9342 0
= 11065 393
imp 11066 95
all 11067
imp 11068 95
* 8 113
+ 11070 395
+ 393 11071
= 11072 147
spec 11067 11071 668
* 20 128
+ 11075 70
+ 9342 11076
= 11077 8480
= 0 1429
refl 2806
law 11080
subst 11079 2806 128 668 11081
subst 620 128 2806 11082 5351
* 1429 8
+ 11075 11084
+ 9342 11085
* 1429 0
= 11086 11087
= 0 2798
refl 114
law 11090
subst 11089 114 20 668 11091
subst 317 20 114 11092 8973
= 11086 0
+ 11070 9359
+ 9381 11095
+ 70 11096
* 2806 114
* 1429 2798
= 0 11099
= 11099 0
+ 8 237
* 11102 9775
+ 20 362
+ 8 128
* 11104 11105
= 11106 0
+ 70 11070
+ 9381 9359
+ 11108 11109
+ 9523 11075
* 128 362
+ 9383 11112
+ 11111 11113
= 11114 0
+ 11070 11109
+ 70 11116
+ 11075 11113
+ 9523 11118
+ 9523 0
= 11119 11120
+ 11075 9606
+ 11075 0
+ 9383 11123
= 11122 11124
+ 9359 11
+ 9359 0
+ 8 11127
= 11126 11128
all 11129
spec 37 11070 668
spec 11130 9381 11131
spec 11125 9359 11132
refl 11117
law 11134
subst 11121 11116 11096 11133 11135
+ 11111 0
+ 9523 11123
= 11137 11138
+ 9524 8
+ 11140 0
+ 9524 11
= 11141 11142
all 11143
spec 26 70 668
spec 11144 11070 11145
spec 11139 11109 11146
subst 11115 11117 11097 11136 11147
* 8 9775
* 237 9775
+ 11149 11150
* 20 11105
* 362 11105
+ 11152 11153
= 11154 0
+ 11108 11150
+ 11111 11153
= 11157 11137
= 11153 0
+ 369 393
+ 8683 9342
= 11161 0
+ 9381 393
+ 9383 9342
= 11164 9606
refl 11163
law 11166
subst 11165 393 9359 9371 11167
= 11161 9375
refl 11160
law 11170
subst 11169 369 9381 9421 11171
subst 11162 11163 11109 11168 11172
* 362 11
+ 8683 367
= 11174 11175
spec 9495 0 9496
spec 11176 113 11177
subst 11159 11160 11109 11173 11178
refl 11156
law 11180
subst 11158 11150 11109 11179 11181
+ 0 11153
= 11154 11183
= 11152 0
+ 65 11070
+ 75 11075
+ 0 11075
= 11187 11188
= 76 8475
spec 72 8 668
spec 11190 0 11191
refl 11186
law 11193
subst 11189 65 70 11192 11194
* 113 11
+ 149 304
= 11196 11197
all 11198
spec 80 8 668
spec 11199 0 11200
spec 78 113 11201
subst 11185 11186 11108 11195 11202
refl 11151
law 11204
subst 11184 11149 11108 11203 11205
subst 11155 11156 11110 11182 11206
* 11104 0
+ 76 367
= 11208 11209
* 136 0
+ 304 65
= 11211 11212
all 11213
spec 86 8 668
spec 11214 237 11215
spec 11210 9775 11216
subst 11107 11151 11110 11207 11217
subst 11107 11110 11097 11148 11218
* 11102 114
* 11104 2798
= 11221 11208
refl 11220
law 11223
subst 11222 114 9775 10656 11224
* 0 2798
= 11099 11226
= 544 5527
spec 18 237 668
spec 11228 8 11229
refl 11098
law 11231
subst 11227 2806 11102 11230 11232
subst 11101 11220 11103 11225 11233
subst 11101 11103 11097 11219 11234
subst 11100 11098 11097 11235 11232
+ 9381 11070
+ 70 11237
+ 9359 11238
+ 9383 11075
+ 9523 11240
+ 11112 11241
= 11242 0
+ 9359 11237
+ 70 11244
+ 11112 11240
+ 9523 11246
= 11247 11120
= 11246 0
+ 9359 11070
+ 9381 11250
+ 11112 11075
+ 9383 11252
= 11253 9606
+ 11112 0
+ 0 11112
= 11255 11256
spec 18 9359 668
spec 11257 11070 11258
refl 11251
law 11260
subst 11254 11250 11095 11259 11261
+ 11112 9606
+ 9383 11255
= 11263 11264
* 237 519
+ 11266 11
+ 11266 0
+ 8 11268
= 11267 11269
all 11270
spec 37 9359 668
spec 11271 9381 11272
spec 11265 11070 11273
subst 11249 11251 11096 11262 11274
refl 11245
law 11276
subst 11248 11244 11096 11275 11277
+ 11112 11120
+ 9523 11255
= 11279 11280
spec 11271 70 11272
spec 11281 11237 11282
subst 11243 11245 11097 11278 11283
* 2806 0
+ 11070 11285
+ 9359 11286
+ 11112 11085
= 11288 11255
= 11085 0
+ 70 9381
+ 11070 11291
+ 9523 9383
+ 11075 11293
= 11294 0
+ 11070 9381
+ 70 11296
+ 11075 9383
+ 9523 11298
= 11299 11120
= 11123 11188
spec 18 11070 668
spec 11301 9381 11302
refl 11297
law 11304
subst 11300 11296 11237 11303 11305
+ 11075 11120
= 11307 11138
spec 11130 70 11131
spec 11308 9381 11309
subst 11295 11297 11238 11306 11310
= 11085 11123
= 11084 0
* 11102 0
* 11104 8
= 11315 0
+ 65 369
+ 75 8683
= 11318 0
+ 70 369
+ 9523 8683
= 11321 11120
refl 11320
law 11323
subst 11322 369 9381 9421 11324
+ 0 8683
= 11318 11326
refl 11317
law 11328
subst 11327 65 70 11192 11329
subst 11319 11320 11291 11325 11330
spec 11210 0 11216
subst 11316 11317 11291 11331 11332
= 11084 70
refl 11285
law 11335
subst 11334 2806 11102 11230 11336
subst 11313 11314 11291 11333 11337
refl 11286
law 11339
subst 11312 11285 11291 11338 11340
subst 11290 11292 11238 11311 11341
refl 11287
law 11343
subst 11289 11286 11238 11342 11344
+ 0 11085
= 11086 11346
+ 393 11286
refl 11348
law 11349
subst 11347 393 9359 9371 11350
subst 11094 11287 11239 11345 11351
subst 11094 11239 11097 11284 11352
subst 11094 11097 11098 11236 11353
subst 11088 114 20 11093 11354
subst 11078 2806 128 11083 11355
mp 11073 11074 11356
intro 11357
mp 11069 668 11358
intro 11359
gen 11360
mp 117 668 11361
intro 11362
dne 11363
mp 11064 668 11364
intro 11365
gen 11366
mp 132 668 11367
intro 11368
dne 11369
intro 11370
intro 11371
gen 11372
gen 11373
gen 11374
gen 11375
mp 159 11059 11376
intro 11377
= 2745 134
imp 11379 95
all 11380
imp 11381 95
= 2761 700
imp 11383 95
all 11384
imp 11385 95
+ 700 11
= 11387 134
spec 11384 11 668
+ 1040 21
= 11390 9775
= 11390 2805
= 11390 0
+ 113 237
+ 8 11394
+ 0 11395
+ 2806 114
+ 1429 2798
= 0 11398
= 11398 0
+ 11102 9775
+ 11104 11105
= 11402 0
+ 0 11394
+ 8 11404
spec 10931 0 10932
spec 35 11394 11406
+ 237 9775
+ 8 11408
+ 362 11105
+ 20 11410
= 11411 28
= 11410 0
+ 0 700
+ 8 1040
= 11415 11
spec 11228 113 11229
refl 11414
law 11418
subst 11416 700 11394 11417 11419
+ 519 11
+ 8 611
= 11421 11422
all 11423
spec 37 237 668
spec 11424 0 11425
spec 9680 113 11426
subst 11413 11414 11404 11420 11427
refl 11409
law 11429
subst 11412 11408 11404 11428 11430
+ 11104 0
+ 20 544
= 11432 11433
+ 136 0
= 11435 10928
all 11436
spec 26 8 668
spec 11437 237 11438
spec 11434 9775 11439
subst 11403 11409 11405 11431 11440
subst 11403 11405 11396 11407 11441
+ 11102 114
+ 11104 2798
= 11444 11432
refl 11443
law 11446
subst 11445 114 9775 10656 11447
+ 0 2798
= 11398 11449
refl 11397
law 11451
subst 11450 2806 11102 11230 11452
subst 11400 11443 11401 11448 11453
subst 11400 11401 11396 11442 11454
subst 11399 11397 11396 11455 11452
+ 11394 16
+ 128 362
+ 11458 3474
= 11459 0
+ 0 11102
+ 113 11461
+ 8 11104
+ 128 11463
= 11464 0
+ 113 11102
+ 0 11466
+ 128 11104
+ 8 11468
= 11469 11
+ 128 28
+ 20 129
= 11471 11472
spec 10666 8 10667
spec 11473 237 11474
refl 11467
law 11476
subst 11470 11466 11395 11475 11477
+ 128 11
+ 8 129
= 11479 11480
spec 10666 0 10667
spec 11481 11102 11482
subst 11465 11467 11396 11478 11483
+ 237 16
+ 113 11485
+ 362 3474
+ 128 11487
= 11488 129
= 11487 0
+ 0 2806
+ 8 1429
= 11492 11
refl 11491
law 11494
subst 11493 2806 11102 11230 11495
spec 9680 8 11426
subst 11490 11491 11461 11496 11497
refl 11486
law 11499
subst 11489 11485 11461 11498 11500
+ 11458 0
+ 128 544
= 11502 11503
+ 2806 0
= 11505 10663
all 11506
spec 26 113 668
spec 11507 237 11508
spec 11504 16 11509
subst 11460 11486 11462 11501 11510
subst 11460 11462 11396 11484 11511
+ 11394 11
+ 11458 21
= 11514 11502
refl 11513
law 11516
subst 11515 11 16 10896 11517
+ 0 21
= 11390 11519
refl 11387
law 11521
subst 11520 700 11394 11417 11522
subst 11393 11513 11457 11518 11523
subst 11393 11457 11396 11512 11524
subst 11393 11396 11397 11456 11525
subst 11392 114 20 11093 11526
subst 11391 2806 128 11083 11527
mp 11388 11389 11528
intro 11529
mp 11386 668 11530
intro 11531
gen 11532
mp 117 668 11533
intro 11534
dne 11535
mp 11382 668 11536
intro 11537
gen 11538
mp 132 668 11539
intro 11540
dne 11541
intro 11542
intro 11543
gen 11544
gen 11545
gen 11546
gen 11547
mp 146 11378 11548
intro 11549
= 129 20
imp 11551 95
all 11552
imp 11553 95
= 11479 20
spec 8082 11 668
+ 237 21
= 11557 0
= 11557 16
= 0 2633
refl 2798
law 11561
subst 11560 2798 113 668 11562
refl 113
law 11564
subst 5663 113 2798 11563 11565
+ 0 11105
+ 2798 0
+ 2633 8
= 0 11569
= 11569 0
+ 11105 0
+ 20 237
+ 11573 8
= 11574 0
+ 8 9501
spec 35 128 11406
+ 20 2806
= 11578 28
spec 9588 0 9589
refl 11480
law 11581
subst 11579 129 9501 11580 11582
+ 11573 0
+ 20 557
= 11584 11585
spec 11437 128 11438
spec 11586 0 11587
subst 11575 11480 11576 11583 11588
subst 11575 11576 11567 11577 11589
= 11569 16
spec 9588 8 9589
refl 11568
law 11593
subst 11591 2798 11105 11592 11594
subst 11571 11572 11567 11590 11595
subst 11570 11568 11567 11596 11594
+ 128 16
+ 237 3474
= 11599 0
+ 8 2633
= 11601 11
refl 11449
law 11603
subst 11602 2798 11105 11592 11604
spec 9681 0 9682
spec 10665 8 11606
subst 11600 11449 11567 11605 11607
= 11557 557
refl 11479
law 11610
subst 11609 11 16 10896 11611
subst 11558 11598 11567 11608 11612
subst 11558 11567 11568 11597 11613
subst 11559 2798 113 11566 11614
subst 11558 114 20 11093 11615
mp 11555 11556 11616
intro 11617
mp 8084 668 11618
intro 11619
gen 11620
mp 117 668 11621
intro 11622
dne 11623
mp 11554 668 11624
intro 11625
gen 11626
mp 117 668 11627
intro 11628
dne 11629
intro 11630
intro 11631
gen 11632
gen 11633
gen 11634
mp 127 11550 11635
intro 11636
= 1507 0
spec 107 1 668
= 1574 0
subst 11640 8 0 668 1509
mp 11638 11639 11641
intro 11642
intro 11643
gen 11644
gen 11645
mp 112 11637 11646
intro 11647
spec 101 0 668
mp 6 11649 8582
intro 11650
gen 11651
mp 104 11648 11652
intro 11653
spec 96 1 668
mp 3 11655 1854
intro 11656
gen 11657
mp 99 11654 11658
intro 11659
* 75 185
* 8 185
* 20 11662
= 11661 11663
imp 90 11664
all 11665
* 65 1
* 8 51
= 11667 11668
ind 90
* 75 1
= 11671 0
* 20 1
= 11673 76
= 0 8912
mul0 0
law 11676
refl 51
law 11678
subst 11675 51 1 11677 11679
refl 8912
law 11681
subst 11674 1 51 11680 11682
= 0 11673
mul0 8
law 11685
subst 11684 8912 1 11686 11682
subst 2063 8912 11668 11683 11687
mul0 65
law 11689
subst 11672 1 11668 11688 11690
mp 11669 11670 11691
* 383 9
= 11693 0
+ 88 75
* 383 8
+ 11696 383
= 11697 0
+ 89 75
* 113 75
+ 11700 383
= 11701 0
+ 65 8
* 20 11703
+ 75 20
* 113 11705
= 11706 304
* 20 9
= 0 11708
mulS 8 0
law 11710
refl 11662
law 11712
subst 11709 11662 11703 11711 11713
refl 11704
law 11715
subst 11707 11703 11662 11714 11716
= 0 11706
* 113 430
+ 11700 304
= 11719 11720
* 128 11
+ 274 395
= 11722 11723
all 11724
spec 80 20 668
spec 11725 65 11726
spec 11721 8 11727
subst 11718 11704 11699 11728 11716
subst 11702 11704 11663 11717 11729
+ 0 383
= 11697 11731
refl 11695
law 11733
subst 11732 88 89 668 11734
subst 11698 11699 11663 11730 11735
mulS 75 0
law 11737
subst 11694 11695 11663 11736 11738
intro 11739
gen 11740
mp 11666 11692 11741
gen 11742
gen 11743
mp 93 11660 11744
intro 11745
* 345 8
= 11747 0
* 0 21
* 8 345
= 11750 0
+ 8475 70
+ 11070 9523
= 11753 0
+ 76 70
+ 149 9523
= 11756 8335
spec 72 0 668
spec 71 8 11758
refl 11755
law 11760
subst 11757 70 65 11759 11761
+ 0 9523
= 11753 11763
spec 71 20 11758
refl 11752
law 11766
subst 11764 8475 76 11765 11767
subst 11754 11755 83 11762 11768
* 8 114
+ 11070 65
= 11770 11771
spec 80 0 668
spec 79 20 11773
spec 11772 8 11774
subst 11751 11752 83 11769 11775
* 345 0
* 0 345
= 11777 11778
spec 72 21 668
spec 11779 0 11780
subst 11748 11749 83 11776 11781
gen 11782
gen 11783
gen 11784
mp 87 11746 11785
intro 11786
* 20 10868
* 20 185
+ 75 11789
= 11788 11790
imp 78 11791
all 11792
* 8 2
+ 65 8912
= 11794 11795
ind 78
* 20 1507
= 11798 0
= 75 0
+ 65 1
+ 75 1
= 11802 430
refl 11801
law 11804
subst 11803 1 8912 11687 11805
= 0 11802
add0 65
law 11808
subst 11807 11801 65 11809 11805
subst 11800 11801 11795 11806 11810
= 11798 76
refl 11794
law 11813
subst 11812 2 0 1854 11814
subst 11799 65 11795 11811 11815
mp 11796 11797 11816
* 113 10882
= 11818 0
* 20 12
* 113 2903
= 11821 0
+ 74 20
* 113 21
+ 11824 113
= 11825 0
+ 77 20
+ 383 149
+ 11828 113
= 11829 0
+ 76 20
+ 75 11831
+ 149 113
+ 383 11833
= 11834 450
* 113 9
= 0 11836
mulS 20 0
law 11838
refl 11789
law 11840
subst 11837 11789 11831 11839 11841
refl 11832
law 11843
subst 11835 11831 11789 11842 11844
+ 11828 0
+ 383 8335
= 11846 11847
+ 8645 0
+ 264 11
= 11849 11850
all 11851
spec 26 75 668
spec 11852 76 11853
spec 11848 20 11854
subst 11830 11832 11790 11845 11855
= 11825 9775
refl 11823
law 11858
subst 11857 74 77 668 11859
subst 11826 11827 11790 11856 11860
mulS 20 11
law 11862
subst 11822 11823 11790 11861 11863
= 11818 304
addS 8 0
law 11866
refl 11788
law 11868
subst 11865 10868 12 11867 11869
subst 11819 11820 11790 11864 11870
intro 11871
gen 11872
mp 11793 11817 11873
gen 11874
gen 11875
mp 81 11787 11876
intro 11877
* 185 8
= 11662 11879
imp 71 11880
all 11881
= 51 54
ind 71
= 8912 0
= 0 758
refl 54
law 11887
subst 11886 54 1 1490 11888
subst 11885 1 54 11889 11677
mp 11883 11884 11890
= 11708 0
= 11705 0
+ 70 8
* 9 20
= 0 11895
spec 68 0 668
spec 67 8 11897
refl 11879
law 11899
subst 11896 11879 11894 11898 11900
= 11705 45
refl 11703
law 11903
subst 11902 65 70 668 11904
subst 11893 11894 11879 11901 11905
subst 11892 11703 11879 11906 11711
intro 11907
gen 11908
mp 11882 11891 11909
gen 11910
mp 73 11878 11911
intro 11912
* 9 185
+ 11662 185
= 11914 11915
imp 67 11916
all 11917
+ 51 1
= 9143 11919
ind 67
= 9147 0
+ 8912 1
= 0 11923
add0 51
law 11925
refl 11919
law 11927
subst 11924 11919 51 11926 11928
subst 2063 51 11919 11929 11680
subst 11922 1 11919 11930 9151
mp 11920 11921 11931
* 160 9
= 11933 0
+ 10029 160
= 11935 0
+ 66 9
+ 75 8
+ 11938 160
= 11939 0
+ 66 8
s 11941
+ 11938 20
s 11943
= 11944 0
+ 11703 0
s 11946
+ 11705 8
s 11948
= 11949 0
+ 11703 185
+ 11705 9
= 11952 10870
refl 11951
law 11954
subst 11953 11703 11662 11714 11955
= 0 11952
addS 11703 0
law 11958
subst 11957 11951 11947 11959 11955
subst 11950 11951 11915 11956 11960
= 11944 185
+ 11938 0
+ 430 8
= 11963 11964
+ 8573 0
+ 450 8
= 11966 11967
all 11968
spec 32 65 668
spec 11969 0 11970
spec 11965 8 11971
refl 11942
law 11973
subst 11962 11941 11946 11972 11974
subst 11945 11947 11915 11961 11975
addS 66 8
law 11977
subst 11940 11942 11915 11976 11978
= 11935 10874
subst 11980 64 66 668 9287
subst 11936 11937 11915 11979 11981
mulS 9 0
law 11983
subst 11934 9285 11915 11982 11984
intro 11985
gen 11986
mp 11918 11932 11987
gen 11988
mp 69 11913 11989
intro 11990
* 57 185
= 11992 185
imp 62 11993
all 11994
ind 62
mul0 57
law 11997
mp 7610 11996 11998
* 57 9
= 12000 0
= 2960 0
s 989
s 3075
= 12004 0
s 61
s 745
= 12007 185
refl 12006
law 12009
subst 12008 61 0 668 12010
= 12004 185
add0 61
law 12013
refl 12003
law 12015
subst 12012 989 61 12014 12016
subst 12005 12006 185 12011 12017
addS 61 1
law 12019
subst 12002 12003 185 12018 12020
mulS 57 0
law 12022
subst 12001 992 185 12021 12023
intro 12024
gen 12025
mp 11995 11999 12026
mp 63 11991 12027
intro 12028
* 8 57
= 12030 0
+ 51 0
+ 8912 8
= 12033 0
= 12033 16
refl 12032
law 12036
subst 12035 51 1 11677 12037
subst 12034 5 0 8582 12038
mulS 0 1
law 12040
subst 12031 12032 0 12039 12041
gen 12042
mp 60 12029 12043
intro 12044
* 1 185
= 12046 1
imp 55 12047
all 12048
* 1 1
= 12050 1
ind 55
mul0 1
law 12053
mp 12051 12052 12054
* 1 9
= 12056 0
= 2964 0
add0 54
law 12059
subst 12058 54 1 668 12060
mulS 1 0
law 12062
subst 12057 1226 1 12061 12063
intro 12064
gen 12065
mp 12049 12055 12066
mp 56 12045 12067
intro 12068
gen 11677
mp 53 12069 12070
intro 12071
= 114 28
imp 12073 9807
= 129 11
imp 12075 2627
all 12076
spec 43 20 668
spec 12077 8 12078
spec 12074 0 12079
= 10970 0
subst 12081 16 11 8307 668
subst 4229 45 11 12082 11013
mp 39 12080 12083
intro 12084
gen 12085
gen 12086
gen 12087
mp 50 12072 12088
intro 12089
+ 20 185
= 12091 10868
imp 12092 40
imp 41 12093
all 12094
= 1507 2
imp 12096 105
ind 41
subst 11640 2 0 1854 668
subst 281 1507 0 12099 10889
intro 12100
mp 12097 12098 12101
= 10965 12
inj 28 11
law 12104
+ 113 9
= 12106 0
subst 12107 10868 12 11867 668
= 0 12106
addS 20 0
law 12110
refl 12091
law 12112
subst 12109 12091 10965 12111 12113
subst 10968 12091 12 12108 12114
mp 12103 12105 12115
mp 39 668 12116
intro 12117
intro 12118
gen 12119
mp 12095 12102 12120
gen 12121
gen 12122
mp 44 12090 12123
intro 12124
+ 113 21
= 12126 0
+ 345 8
= 12128 0
+ 20 114
= 681 12130
spec 11437 20 11438
spec 12131 0 12132
= 12128 16
spec 10981 8 10982
refl 22
law 12136
subst 12134 21 3474 12135 12137
subst 12129 4311 34 12133 12138
= 0 12128
+ 113 28
= 3389 12141
= 11568 11479
all 12143
spec 26 20 668
spec 12144 8 12145
spec 12142 0 12146
subst 12140 22 23 12147 12137
subst 12127 22 34 12139 12148
gen 12149
gen 12150
gen 12151
mp 38 12125 12152
intro 12153
+ 20 16
= 0 734
spec 12144 0 12145
spec 11436 8 12157
refl 29
law 12159
subst 12156 29 12155 12158 12160
= 12126 114
refl 23
law 12163
subst 12162 11 16 10896 12164
subst 12127 12155 29 12161 12165
subst 12129 23 29 12166 12147
gen 12167
gen 12168
gen 12169
mp 33 12154 12170
intro 12171
+ 21 185
+ 20 10868
= 12173 12174
imp 24 12175
all 12176
+ 11 1
+ 8 2
= 12178 12179
ind 24
+ 21 1
= 12182 0
= 21 28
= 0 1507
refl 2
law 12186
subst 12185 2 0 1854 12187
refl 11
law 12189
subst 12184 0 2 12188 12190
add0 11
law 12192
subst 12183 11 12179 12191 12193
mp 12180 12181 12194
+ 345 9
= 12196 0
s 22
s 12128
= 12199 0
s 23
s 12126
= 12202 0
+ 20 12
+ 113 2903
= 12205 114
= 0 10882
subst 12207 10868 12 11867 10938
refl 12204
law 12209
subst 12206 12 10868 12208 12210
= 0 12205
addS 20 11
law 12213
subst 12212 12204 12201 12214 12210
subst 12203 12204 12174 12211 12215
= 12199 185
refl 12198
law 12218
subst 12217 22 23 668 12219
subst 12200 12201 12174 12216 12220
addS 21 0
law 12222
subst 12197 12198 12174 12221 12223
intro 12224
gen 12225
mp 12177 12195 12226
gen 12227
gen 12228
mp 27 12172 12229
intro 12230
+ 185 8
= 10868 12232
imp 17 12233
all 12234
= 2 5
ind 17
= 0 1501
refl 5
law 12239
subst 12238 5 0 8582 12240
subst 11638 0 5 12241 1854
mp 12236 12237 12242
s 16
+ 9 20
= 0 12245
spec 14 0 668
spec 13 8 12247
refl 12232
law 12249
subst 12246 12232 12244 12248 12250
= 2903 185
refl 12
law 12253
subst 12252 11 16 668 12254
subst 3251 12244 12232 12251 12255
subst 10883 12 12232 12256 11867
intro 12257
gen 12258
mp 12235 12243 12259
gen 12260
mp 19 12231 12261
intro 12262
+ 9 185
s 10868
= 12264 12265
imp 13 12266
all 12267
+ 185 1
= 12269 9754
ind 13
+ 9 1
= 12272 0
subst 10822 0 2 12188 10844
add0 185
law 12275
subst 12273 185 9754 12274 12276
mp 12270 12271 12277
+ 160 9
= 12279 0
s 10
s 10884
= 12282 0
s 12
s 2903
= 12285 185
refl 12284
law 12287
subst 12286 12 10868 12208 12288
= 12282 185
refl 12281
law 12291
subst 12290 10 12 668 12292
subst 12283 12284 12265 12289 12293
addS 9 0
law 12295
subst 12280 12281 12265 12294 12296
intro 12297
gen 12298
mp 12268 12278 12299
gen 12300
mp 15 12263 12301
intro 12302
+ 1 185
= 12304 185
imp 6 12305
all 12306
ind 6
mp 1065 12308 1515
+ 1 9
= 12310 0
s 5
s 1501
= 12313 185
refl 12312
law 12315
subst 12314 5 0 668 12316
addS 1 0
law 12318
subst 12311 12312 185 12317 12319
intro 12320
gen 12321
mp 12307 12309 12322
mp 7 12303 12323
intro 12324
gen 1854
mp 4 12325 12326"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) * n7) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) → ((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n7 : Nat, (((((n0 + (Nat.succ 0)) * n7) + n4) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, ((((n0 + (Nat.succ 0)) + n7) = n1) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = n1)) → ((((∀ n7 : Nat, (((n1 + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((n0 + (Nat.succ 0)) + n7) = n2) → False)) → False) → (((n0 + (Nat.succ 0)) + n6) = n2)) → ((((∀ n7 : Nat, (((n2 + n7) = (n0 + (Nat.succ 0))) → False)) → False) → (n6 = 0)) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = n0) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((n3 + n7) = n4) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = n1)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + (Nat.succ 0)))) → ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (n0 + (Nat.succ 0)))) ∧ (∃ n7 : Nat, ((((n0 + (Nat.succ 0)) * n7) + n3) = n1))))) → (((((n0 + (Nat.succ 0)) = 0) → (n4 = n2)) ∧ ((∃ n7 : Nat, (((Nat.succ 0) + n7) = (n0 + (Nat.succ 0)))) → ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (n0 + (Nat.succ 0)))) ∧ (∃ n7 : Nat, ((((n0 + (Nat.succ 0)) * n7) + n4) = n2))))) → ((((∃ n7 : Nat, (((n0 + (Nat.succ 0)) + n7) = n1)) → (((n0 + (Nat.succ 0)) + n5) = n1)) ∧ ((∃ n7 : Nat, ((n1 + n7) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((((∃ n7 : Nat, (((n0 + (Nat.succ 0)) + n7) = n2)) → (((n0 + (Nat.succ 0)) + n6) = n2)) ∧ ((∃ n7 : Nat, ((n2 + n7) = (n0 + (Nat.succ 0)))) → (n6 = 0))) → ((∃ n7 : Nat, ((n2 + n7) = n0)) → ((∃ n7 : Nat, ((n1 + n7) = n2)) → (∃ n7 : Nat, ((n3 + n7) = n4))))))))))))))) :=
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
