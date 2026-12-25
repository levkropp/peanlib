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
= 17 0
imp 88 13
s 5
+ 90 8
= 91 43
imp 92 13
all 93
imp 94 13
= 46 43
imp 96 13
all 97
imp 98 13
imp 95 99
imp 99 95
imp 101 13
imp 100 102
imp 103 13
imp 89 104
imp 87 105
imp 85 106
imp 79 107
imp 73 108
imp 55 109
imp 36 110
all 111
all 112
all 113
all 114
all 115
all 116"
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
intro 4825
gen 4826
gen 4827
gen 4828
gen 4829
gen 4830
gen 4831
intro 4832
imp 408 2518
+ 70 1
= 4835 1
imp 4836 83
all 4837
imp 4838 83
imp 4839 83
imp 436 4840
imp 4841 83
imp 436 4842
imp 4843 83
imp 4834 4844
imp 4845 83
imp 4204 408
= 209 116
imp 4848 83
all 4849
imp 4850 83
* 116 0
+ 4852 20
= 4853 1
imp 4854 83
all 4855
imp 4856 83
imp 4857 83
imp 562 4858
imp 4859 83
imp 4851 4860
imp 4861 83
imp 4847 4862
imp 4863 83
imp 4204 171
+ 4852 8
= 4866 1
imp 4867 83
all 4868
imp 4869 83
imp 4870 83
imp 413 4871
imp 4872 83
imp 4851 4873
imp 4874 83
imp 4865 4875
imp 4876 83
imp 4877 93
imp 4864 4878
all 4879
spec 4309 8 4310
spec 4880 0 4881
spec 4307 1 4882
mp 494 4883 565
mp 4834 565 4315
mp 436 565 565
* 8 1
+ 4887 1
= 4888 1
spec 4837 1 565
* 20 1
+ 4891 1
= 4892 0
= 4892 2
mul0 8
law 4895
refl 4888
law 4897
subst 4894 4887 1 4896 4898
subst 4893 858 1 1124 4899
mp 4889 4890 4900
intro 4901
mp 4839 4886 4902
intro 4903
intro 4904
mp 4843 4885 4905
intro 4906
mp 4846 4884 4907
intro 4908
gen 4909
gen 4910
mp 497 4833 4911
intro 4912
imp 106 83
= 16 20
spec 473 8 565
mp 200 565 565
intro 4917
intro 4918
mp 203 565 4919
intro 4920
dne 4921
imp 2592 83
= 11 116
imp 4924 83
all 4925
imp 4926 83
imp 4923 4927
spec 186 20 565
spec 4928 8 4929
mp 4914 4930 565
mp 199 4922 4931
spec 18 0 565
spec 17 8 4933
subst 4578 11 20 4932 4934
mp 4915 4916 4935
intro 4936
mp 475 565 4937
intro 4938
= 0 8
mp 201 565 565
intro 4941
intro 4942
mp 203 565 4943
intro 4944
dne 4945
mp 106 4946 565
refl 0
law 4948
subst 4940 0 1 4947 4949
spec 91 20 565
subst 4927 1 0 4950 4951
mp 475 565 4952
intro 4953
mp 4914 4939 4954
intro 4955
dne 4956
intro 4957
gen 4958
gen 4959
gen 4960
mp 483 4913 4961
intro 4962
+ 137 0
= 4964 116
imp 4965 83
imp 413 4966
imp 4967 83
imp 4968 83
all 4969
imp 4970 83
imp 287 4971
imp 4972 83
imp 4294 4973
imp 4974 83
imp 4975 83
all 4976
= 394 225
imp 4978 83
imp 310 4979
imp 4980 83
imp 4981 83
all 4982
imp 4983 83
imp 436 4984
imp 4985 83
imp 432 4986
imp 4987 83
imp 4988 83
all 4989
imp 4990 83
spec 444 20 565
spec 4991 8 4992
= 28 116
imp 4994 83
all 4995
imp 4996 83
+ 8 70
= 4998 101
spec 4995 70 565
+ 20 137
= 5001 0
= 136 225
imp 5003 83
imp 261 5004
imp 5005 83
imp 5006 83
all 5007
imp 5008 83
imp 4851 5009
imp 5010 83
imp 4847 5011
imp 5012 83
= 0 116
imp 4204 5014
= 4866 225
imp 5016 83
all 5017
imp 5018 83
imp 5019 83
imp 413 5020
imp 5021 83
imp 4851 5022
imp 5023 83
imp 5015 5024
imp 5025 83
imp 5026 4965
imp 5013 5027
= 116 1
imp 5029 408
= 10 350
imp 5031 83
all 5032
imp 5033 83
* 225 20
+ 5035 0
= 5036 350
imp 5037 83
imp 5034 5038
imp 5039 83
imp 5040 83
all 5041
imp 5042 83
imp 511 5043
imp 5044 83
imp 5030 5045
imp 5046 83
= 0 225
imp 5029 5048
+ 357 8
= 5050 350
imp 5051 83
all 5052
imp 5053 83
imp 5054 83
imp 261 5055
imp 5056 83
imp 511 5057
imp 5058 83
imp 5049 5059
imp 5060 83
imp 5061 264
imp 5047 5062
all 5063
= 415 1407
imp 5065 83
imp 413 5066
imp 5067 83
imp 5068 83
all 5069
imp 5070 83
imp 287 5071
imp 5072 83
imp 409 5073
imp 5074 83
= 0 350
imp 281 5076
= 311 1407
imp 5078 83
all 5079
imp 5080 83
imp 5081 83
imp 310 5082
imp 5083 83
imp 287 5084
imp 5085 83
imp 5077 5086
imp 5087 83
= 394 350
imp 5088 5089
imp 5075 5090
all 5091
all 5092
spec 457 101 565
spec 5093 20 5094
spec 5064 0 5095
spec 5028 8 5096
mp 4975 5097 565
mp 304 5098 565
* 0 20
+ 5100 8
+ 137 20
= 0 5102
= 5102 45
* 0 101
= 292 5105
spec 66 20 565
spec 5106 0 5107
refl 360
law 5109
subst 5104 70 5100 5108 5110
subst 5103 360 5101 5111 5110
+ 8 5100
= 28 45
spec 18 8 565
spec 5114 5100 5115
= 5001 28
refl 4998
law 5118
subst 5117 70 5100 5108 5119
subst 5002 5113 5101 5116 5120
subst 5002 5101 360 5112 5121
subst 5002 360 101 5099 5122
mp 4999 5000 5123
intro 5124
mp 4997 565 5125
intro 5126
gen 5127
mp 4977 4993 5128
intro 5129
dne 5130
intro 5131
gen 5132
gen 5133
gen 5134
mp 479 4963 5135
intro 5136
imp 281 83
imp 4204 281
+ 252 0
= 5140 225
imp 5141 83
imp 261 5142
imp 5143 83
imp 5144 83
all 5145
imp 5146 83
imp 4851 5147
imp 5148 83
imp 5139 5149
imp 5150 83
imp 5026 419
imp 5151 5152
imp 4851 5153
imp 5061 267
imp 5047 5155
imp 511 5156
all 5157
imp 5089 83
imp 310 5159
imp 5160 83
imp 5088 5161
imp 5075 5162
imp 287 5163
all 5164
all 5165
spec 451 101 565
spec 5166 20 5167
spec 5158 8 5168
spec 5154 0 5169
= 1 20
imp 5171 83
= 5 101
imp 5173 83
all 5174
imp 5175 83
imp 2155 83
imp 5177 213
imp 91 5178
spec 190 1 565
spec 5179 20 5180
mp 5176 5181 4951
subst 171 1 20 565 2524
mp 281 565 5183
intro 5184
mp 5172 5182 5185
mp 287 5170 5186
mp 426 5187 565
mp 322 5188 565
mp 395 565 565
intro 5190
intro 5191
mp 397 5189 5192
intro 5193
dne 5194
mp 395 565 5195
intro 5196
+ 414 8
= 5198 0
mp 306 565 565
intro 5200
intro 5201
mp 321 565 5202
intro 5203
dne 5204
mp 281 5205 565
spec 6 0 565
= 5198 16
= 414 0
= 414 5100
refl 69
law 5211
subst 5210 20 1 565 5212
subst 5209 662 1 1126 5213
refl 394
law 5215
subst 5208 69 1 5214 5216
subst 5199 5 0 5207 5217
subst 5199 0 101 5206 5218
mp 395 565 5219
intro 5220
mp 5138 5197 5221
intro 5222
dne 5223
intro 5224
intro 5225
gen 5226
gen 5227
gen 5228
gen 5229
mp 458 5137 5230
intro 5231
mp 423 565 565
intro 5233
intro 5234
mp 425 565 5235
intro 5236
dne 5237
mp 287 5238 565
= 5198 116
imp 5240 83
imp 562 5241
imp 5242 83
= 4853 225
imp 5244 83
all 5245
imp 5246 83
imp 5247 83
imp 562 5248
imp 5249 83
imp 251 5245
imp 5251 83
* 225 116
+ 5253 0
= 5254 350
imp 5255 83
imp 5034 5256
imp 5257 83
= 8 20
imp 5259 83
imp 959 5260
= 149 225
imp 5262 83
all 5263
imp 5264 83
+ 252 8
= 5266 225
imp 5267 83
imp 5265 5268
imp 5269 83
= 247 350
imp 5271 83
all 5272
imp 5273 83
+ 5253 20
= 5275 350
imp 5276 83
imp 5274 5277
imp 5278 83
* 225 8
+ 5280 0
= 5281 350
imp 5282 83
imp 5034 5283
imp 5284 83
imp 2487 270
imp 5286 83
imp 5285 5287
imp 5279 5288
= 224 1407
imp 5290 83
all 5291
imp 5292 83
* 350 225
+ 5294 101
= 5295 1407
imp 5296 83
imp 5293 5297
imp 5298 83
= 10 1407
imp 5300 83
all 5301
imp 5302 83
* 350 8
+ 5304 0
= 5305 1407
imp 5306 83
imp 5303 5307
imp 5308 83
imp 959 83
imp 3608 5310
imp 5311 83
imp 5309 5312
imp 5299 5313
all 5314
= 247 4240
imp 5316 83
all 5317
imp 5318 83
* 1407 350
+ 5320 20
= 5321 4240
imp 5322 83
imp 5319 5323
imp 5324 83
= 10 4240
imp 5326 83
all 5327
imp 5328 83
* 1407 8
+ 5330 0
= 5331 4240
imp 5332 83
imp 5329 5333
imp 5334 83
= 350 8
imp 5336 270
imp 5337 83
imp 5335 5338
imp 5325 5339
all 5340
all 5341
v n9
= 247 5343
imp 5344 83
all 5345
imp 5346 83
* 4240 101
+ 5348 20
= 5349 5343
imp 5350 83
imp 5347 5351
imp 5352 83
= 10 5343
imp 5354 83
all 5355
imp 5356 83
* 4240 8
+ 5358 0
= 5359 5343
imp 5360 83
imp 5357 5361
imp 5362 83
imp 5363 272
imp 5353 5364
all 5365
all 5366
all 5367
v n10
= 253 5369
imp 5370 83
imp 251 5371
imp 5372 83
= 263 5369
imp 5374 83
imp 261 5375
imp 5376 83
imp 5377 272
imp 5373 5378
all 5379
all 5380
all 5381
all 5382
spec 279 225 565
spec 5383 116 5384
spec 5368 101 5385
spec 5342 8 5386
spec 5315 0 5387
spec 5289 20 5388
mp 5270 5389 565
mp 5252 5390 565
mp 5259 565 565
intro 5392
intro 5393
mp 5261 5391 5394
intro 5395
dne 5396
subst 5258 8 20 5397 565
intro 5398
mp 251 565 565
mp 5244 5400 565
intro 5401
mp 5252 5399 5402
mp 257 565 5403
intro 5404
gen 5405
mp 5246 565 5406
intro 5407
dne 5408
intro 5409
mp 5247 565 565
intro 5411
intro 5412
mp 5249 565 5413
intro 5414
dne 5415
mp 5247 5410 5416
intro 5417
mp 562 565 565
intro 5419
intro 5420
mp 5249 565 5421
intro 5422
dne 5423
mp 562 5418 5424
intro 5425
= 8 116
imp 4204 5427
imp 4851 5250
imp 5429 83
imp 5428 5430
mp 5429 565 565
intro 5432
intro 5433
mp 5431 565 5434
intro 5435
dne 5436
mp 4851 5437 565
mp 5250 5426 5438
intro 5439
mp 416 565 565
intro 5441
intro 5442
mp 418 565 5443
intro 5444
dne 5445
mp 416 5440 5446
intro 5447
mp 413 565 565
intro 5449
intro 5450
mp 418 565 5451
intro 5452
dne 5453
mp 413 5448 5454
intro 5455
mp 419 5456 565
mp 5243 565 5457
intro 5458
gen 5459
mp 421 5239 5460
intro 5461
dne 5462
intro 5463
intro 5464
intro 5465
gen 5466
gen 5467
gen 5468
gen 5469
mp 452 5232 5470
intro 5471
= 394 116
imp 5473 83
imp 310 5474
imp 5475 83
imp 5476 83
all 5477
imp 5478 83
imp 5479 83
all 5480
imp 5481 83
imp 213 5482
spec 406 8 565
spec 5483 0 5484
spec 5179 0 5180
spec 91 0 565
mp 91 5486 5487
subst 171 1 0 565 2524
mp 171 565 5489
intro 5490
mp 5177 5488 5491
mp 213 5485 5492
imp 4977 83
imp 267 83
all 5495
imp 5496 83
imp 4851 5497
imp 5498 83
imp 4865 5499
imp 5500 83
imp 5501 83
all 5502
imp 5503 83
spec 5502 8 565
imp 419 5151
imp 267 5047
all 5507
imp 5161 5075
all 5509
all 5510
spec 430 101 565
spec 5511 20 5512
spec 5508 8 5513
spec 5506 0 5514
mp 398 5515 565
mp 426 5505 5516
intro 5517
mp 5504 565 5518
intro 5519
gen 5520
mp 400 565 5521
intro 5522
dne 5523
mp 5494 565 5524
intro 5525
gen 5526
mp 403 5493 5527
intro 5528
dne 5529
mp 443 565 5530
intro 5531
imp 171 2518
+ 4887 0
= 5534 20
imp 5535 83
imp 219 5536
imp 5537 83
imp 5538 83
all 5539
imp 5540 83
imp 213 5541
imp 5542 83
imp 5533 5543
imp 5544 83
spec 441 1 565
mp 5533 565 4315
imp 213 5177
spec 169 1 565
spec 5548 0 5549
mp 213 5550 565
subst 4940 0 1 565 4949
mp 2155 5551 5552
intro 5553
dne 5554
intro 5555
mp 5542 5547 5556
intro 5557
mp 5545 5546 5558
intro 5559
mp 443 565 5560
intro 5561
mp 172 5532 5562
intro 5563
dne 5564
gen 5565
gen 5566
mp 445 5472 5567
intro 5568
spec 5548 20 5549
= 209 148
imp 5571 83
all 5572
imp 5573 83
imp 166 213
imp 5574 5575
spec 2729 173 2731
spec 5576 20 5577
imp 91 374
spec 155 1 565
spec 5579 0 5580
mp 91 5581 5487
mp 374 5578 5582
mp 310 565 565
intro 5584
intro 5585
mp 397 565 5586
intro 5587
dne 5588
mp 310 5583 5589
mp 287 5570 5590
refl 20
law 5592
subst 305 20 1 565 5593
mp 5171 5591 5594
intro 5595
dne 5596
intro 5597
mp 409 565 5598
spec 420 0 565
mp 398 5600 565
intro 5601
intro 5602
mp 423 5599 5603
intro 5604
intro 5605
gen 5606
gen 5607
gen 5608
gen 5609
mp 431 5569 5610
intro 5611
spec 214 0 565
mp 213 5613 565
imp 4971 83
all 5615
imp 5616 83
imp 4984 83
all 5618
imp 5619 83
refl 8
law 5621
subst 459 8 173 565 5622
= 10 148
imp 5624 83
all 5625
imp 5626 83
* 148 0
+ 5628 8
= 5629 116
imp 5630 83
all 5631
imp 5632 83
imp 5633 83
imp 5627 5634
imp 5635 83
imp 5636 83
all 5637
spec 392 0 565
spec 391 20 5639
= 10 223
imp 5641 83
all 5642
imp 5643 83
* 246 8
+ 5645 0
= 5646 225
imp 5647 83
imp 5644 5648
imp 5649 83
imp 5650 83
all 5651
imp 5652 83
imp 5653 83
all 5654
imp 5655 83
= 10 226
imp 5657 83
all 5658
imp 5659 83
+ 231 0
= 5661 350
imp 5662 83
imp 5660 5663
imp 5664 83
imp 5665 83
all 5666
imp 5667 83
imp 5668 83
all 5669
imp 5670 83
spec 5669 0 565
= 149 246
imp 5673 83
all 5674
imp 5675 83
imp 5676 5631
imp 5677 83
spec 5651 8 565
mp 5676 565 565
mp 5630 5680 565
intro 5681
mp 5678 5679 5682
intro 5683
mp 5653 5672 5684
intro 5685
mp 5671 565 5686
intro 5687
gen 5688
mp 5632 565 5689
intro 5690
dne 5691
intro 5692
mp 5633 565 565
intro 5694
intro 5695
mp 5635 565 5696
intro 5697
dne 5698
mp 5633 5693 5699
intro 5700
mp 5627 565 565
intro 5702
intro 5703
mp 5635 565 5704
intro 5705
dne 5706
mp 5627 5701 5707
intro 5708
mp 5636 5709 565
mp 5656 565 5710
intro 5711
gen 5712
mp 5638 5640 5713
intro 5714
dne 5715
subst 5620 173 8 5623 5716
mp 5617 565 5717
intro 5718
gen 5719
mp 176 5614 5720
intro 5721
dne 5722
intro 5723
gen 5724
gen 5725
mp 407 5612 5726
intro 5727
= 381 148
imp 5729 83
all 5730
imp 5731 83
imp 5732 83
imp 379 5733
imp 5734 83
imp 5735 83
all 5736
imp 5737 83
imp 391 5738
all 5739
= 5629 1
imp 5741 83
all 5742
imp 5743 83
imp 5744 83
imp 5627 5745
imp 5746 83
imp 5747 83
all 5748
imp 5749 83
ind 391
+ 58 1
= 5752 1
imp 5753 83
all 5754
imp 5755 83
imp 5756 83
imp 374 5757
imp 5758 83
spec 5748 1 565
spec 374 0 565
mp 374 565 5761
* 173 1
+ 5763 1
= 5764 1
spec 5754 1 565
* 9 1
+ 5767 1
= 5768 0
mul0 173
law 5770
add0 5763
law 5772
subst 5769 5763 1 5771 5773
mp 5765 5766 5774
intro 5775
mp 5756 5762 5776
intro 5777
mp 5759 5760 5778
intro 5779
mp 5750 5751 5780
+ 234 8
= 5782 246
imp 5783 83
all 5784
imp 5785 83
imp 5786 83
imp 5644 5787
imp 5788 83
imp 5789 83
all 5790
imp 5791 83
mp 385 565 565
intro 5793
intro 5794
mp 387 565 5795
intro 5796
dne 5797
* 226 0
+ 5799 8
= 5800 223
imp 5801 83
all 5802
imp 5803 83
imp 5804 83
imp 5660 5805
imp 5806 83
imp 5807 83
all 5808
imp 5809 83
= 9 246
imp 5811 83
s 148
+ 5813 0
= 5814 223
imp 5815 83
all 5816
imp 5817 83
+ 234 148
= 5819 246
imp 5820 83
all 5821
imp 5822 83
imp 5823 83
imp 5818 5824
imp 5825 83
spec 5808 9 565
= 149 223
imp 5828 83
all 5829
imp 5830 83
imp 835 83
s 246
+ 5833 0
= 5834 8
imp 5835 83
all 5836
imp 5837 83
imp 5832 5838
imp 1424 5839
spec 190 9 565
spec 5840 246 5841
mp 5831 5842 565
mp 5812 5843 565
mp 5818 565 5844
+ 380 9
= 5846 148
spec 5821 0 565
+ 231 148
= 5849 0
s 381
+ 231 20
s 5852
= 5853 173
refl 5851
law 5855
subst 5854 381 20 565 5856
addS 380 8
law 5858
subst 5850 5851 148 5857 5859
mp 5847 5848 5860
intro 5861
mp 5823 5845 5862
intro 5863
mp 5826 5827 5864
intro 5865
mp 5810 565 5866
intro 5867
= 209 223
imp 5869 83
all 5870
imp 5871 83
+ 234 1
= 5873 246
imp 5874 83
all 5875
imp 5876 83
imp 5877 83
imp 5872 5878
imp 5879 83
spec 5808 1 565
spec 374 101 565
mp 5872 565 5882
* 246 173
+ 5884 1
= 5885 148
spec 5875 173 565
* 223 9
+ 5888 1
= 5889 0
+ 380 246
+ 231 223
= 5892 0
+ 64 0
+ 64 148
= 5894 5895
= 0 223
= 0 148
refl 9
law 5899
subst 5898 9 246 565 5900
refl 246
law 5902
subst 5897 246 9 5901 5903
+ 58 9
refl 5905
law 5906
subst 5896 9 246 5904 5907
subst 5893 5846 148 5860 5908
mulS 246 0
law 5910
add0 5884
law 5912
subst 5890 5884 5891 5911 5913
subst 5890 5891 148 5909 5914
mp 5886 5887 5915
intro 5916
mp 5877 5883 5917
intro 5918
mp 5880 5881 5919
intro 5920
mp 5810 565 5921
intro 5922
mp 5812 5868 5923
intro 5924
dne 5925
mp 5810 565 5926
intro 5927
gen 5928
mp 384 5798 5929
intro 5930
dne 5931
intro 5932
mp 379 565 565
intro 5934
intro 5935
mp 387 565 5936
intro 5937
dne 5938
mp 379 5933 5939
mp 5792 565 5940
intro 5941
gen 5942
mp 390 565 5943
intro 5944
dne 5945
intro 5946
gen 5947
mp 5740 5781 5948
gen 5949
mp 393 5728 5950
intro 5951
gen 5582
mp 375 5952 5953
intro 5954
+ 5330 225
+ 5304 116
+ 5956 5957
= 5958 0
* 351 0
+ 5960 353
+ 1407 350
* 5962 8
+ 225 116
+ 5963 5964
= 5965 0
+ 70 353
+ 137 5964
= 5968 4964
refl 5967
law 5970
subst 5969 353 8 565 5971
+ 64 5964
= 5965 5973
refl 5961
law 5975
subst 5974 351 20 565 5976
subst 5966 5967 360 5972 5977
* 0 225
* 0 350
+ 5980 3370
+ 5979 5981
= 0 5965
+ 5979 5980
+ 5984 3370
* 8 350
* 8 1407
+ 5986 5987
+ 5988 0
+ 5987 0
+ 5986 5990
= 5989 5991
* 20 1407
+ 5993 8
+ 5994 0
+ 5993 11
= 5995 5996
all 5997
spec 26 5979 565
spec 5998 5980 5999
spec 5992 3370 6000
+ 5984 353
+ 5988 5964
= 6003 5989
+ 0 225
= 515 6005
spec 18 116 565
spec 6006 101 6007
refl 6002
law 6009
subst 6004 353 3370 6008 6010
+ 0 5964
= 5965 6012
= 5963 0
+ 225 350
* 6015 0
+ 350 1407
* 6017 8
= 6018 0
+ 357 355
+ 5304 5330
= 6021 0
+ 5979 355
+ 5986 5330
+ 5986 0
= 6024 6025
* 1407 0
* 0 1407
= 6027 6028
spec 66 350 565
spec 6029 0 6030
refl 6023
law 6032
subst 6026 355 5980 6031 6033
+ 0 5330
= 6021 6035
= 355 5980
spec 66 225 565
spec 6037 0 6038
refl 6020
law 6040
subst 6036 357 5979 6039 6041
subst 6022 6023 5984 6034 6042
* 6017 0
+ 355 6027
= 6044 6045
+ 1407 8
* 6047 0
+ 6027 59
= 6048 6049
all 6050
spec 80 225 565
spec 6051 350 6052
spec 6046 0 6053
subst 6019 6020 5984 6043 6054
= 5963 64
+ 0 1407
= 1408 6057
spec 18 350 565
spec 6058 225 6059
refl 5960
law 6061
subst 6056 351 6015 6060 6062
subst 6014 6016 5984 6055 6063
subst 6013 5960 5984 6064 5976
subst 5966 6002 5985 6011 6065
subst 5966 5985 5982 6001 6066
subst 5983 5961 5982 6067 5976
+ 5980 116
+ 5979 101
+ 6069 6070
+ 5987 225
+ 5986 116
+ 6072 6073
= 6074 0
+ 5979 3370
+ 5980 6076
+ 5987 6025
= 6078 5991
* 20 4240
+ 6080 11
+ 6080 0
+ 8 6082
= 6081 6083
all 6084
spec 37 5980 565
spec 6085 5979 6086
spec 6079 3370 6087
+ 116 6070
+ 5980 6089
+ 225 6073
+ 5987 6091
= 6092 5990
= 6091 0
+ 5979 353
+ 5986 5964
= 6096 6025
refl 6095
law 6098
subst 6097 353 3370 6008 6099
+ 225 6025
+ 5986 515
= 6101 6102
+ 350 11
+ 8 578
= 6104 6105
all 6106
spec 37 116 565
spec 6107 5979 6108
spec 6103 101 6109
subst 6094 6095 6076 6100 6110
refl 6090
law 6112
subst 6093 6089 6076 6111 6113
+ 6072 0
+ 5987 515
= 6115 6116
+ 6080 8
+ 6118 0
= 6119 6081
all 6120
spec 26 5980 565
spec 6121 116 6122
spec 6117 6070 6123
subst 6075 6090 6077 6114 6124
subst 6075 6077 5982 6088 6125
+ 6069 358
+ 6072 5957
= 6128 6115
+ 0 116
= 5957 6130
refl 358
law 6132
subst 6131 357 5979 6039 6133
refl 6127
law 6135
subst 6129 358 6070 6134 6136
+ 0 5957
= 5958 6138
= 5956 6005
refl 356
law 6141
subst 6140 355 5980 6031 6142
refl 359
law 6144
subst 6139 356 6069 6143 6145
subst 5959 6127 6071 6137 6146
subst 5959 6071 5982 6126 6147
subst 5959 5982 5961 6068 6148
subst 5959 5961 360 5978 6149
intro 6150
intro 6151
gen 6152
gen 6153
gen 6154
gen 6155
gen 6156
gen 6157
gen 6158
mp 370 5955 6159
intro 6160
+ 685 8
= 0 6162
= 6162 0
= 6162 16
refl 344
law 6166
subst 6165 343 1 1868 6167
subst 6164 5 0 5207 6168
subst 6163 344 0 6169 6167
subst 269 0 344 6170 565
intro 6171
gen 6172
gen 6173
gen 6174
mp 349 6161 6175
intro 6176
+ 0 54
spec 17 54 4933
= 0 2709
= 2709 0
s 2
s 1005
= 6183 173
refl 6182
law 6185
subst 6184 2 0 1118 6186
addS 0 1
law 6188
subst 6181 6182 173 6187 6189
refl 6178
law 6191
subst 6180 6178 173 6190 6192
subst 829 6178 209 6179 6193
gen 6194
mp 342 6177 6195
intro 6196
= 353 0
= 3348 28
refl 3356
law 6200
subst 6199 20 0 565 6201
+ 0 101
= 353 6203
refl 333
law 6205
subst 6204 101 8 565 6206
subst 6198 3356 11 6202 6207
intro 6208
intro 6209
gen 6210
gen 6211
gen 6212
gen 6213
mp 340 6197 6214
intro 6215
imp 184 83
spec 221 0 565
spec 220 8 6218
mp 6217 6219 565
mp 166 565 6220
intro 6221
dne 6222
intro 6223
gen 6224
gen 6225
mp 332 6216 6226
intro 6227
imp 2602 295
imp 6229 83
= 101 20
imp 6231 83
imp 93 6232
= 224 225
imp 6234 83
all 6235
imp 6236 83
+ 262 101
= 6238 225
imp 6239 83
imp 6237 6240
imp 6241 83
= 567 350
imp 6243 83
all 6244
imp 6245 83
+ 5035 116
= 6247 350
imp 6248 83
imp 6246 6249
imp 6250 83
imp 1733 83
imp 40 6252
imp 6253 83
imp 5285 6254
imp 6251 6255
= 573 1407
imp 6257 83
all 6258
imp 6259 83
* 350 101
+ 6261 225
= 6262 1407
imp 6263 83
imp 6260 6264
imp 6265 83
imp 2975 83
imp 268 6267
imp 6268 83
imp 5309 6269
imp 6266 6270
all 6271
* 1407 116
+ 6273 20
= 6274 4240
imp 6275 83
imp 5319 6276
imp 6277 83
imp 5335 5287
imp 6278 6279
all 6280
all 6281
spec 5368 8 5385
spec 6282 101 6283
spec 6272 0 6284
spec 6256 20 6285
mp 6242 6286 565
mp 5252 6287 565
mp 6231 565 565
intro 6289
intro 6290
mp 6233 6288 6291
intro 6292
dne 6293
intro 6294
mp 5252 6295 5402
mp 6231 565 6296
intro 6297
gen 6298
mp 5246 565 6299
intro 6300
dne 6301
intro 6302
mp 5247 6303 5416
intro 6304
mp 562 6305 5424
intro 6306
= 1 101
imp 6308 83
= 5 116
imp 6310 83
all 6311
imp 6312 83
spec 5179 101 5180
spec 91 101 565
mp 6313 6314 6315
subst 171 1 101 565 2524
mp 4204 565 6317
intro 6318
mp 6309 6316 6319
mp 4851 5437 6320
mp 5250 6307 6321
intro 6322
mp 2602 565 565
mp 294 6324 565
intro 6325
mp 6230 6323 6326
mp 40 565 6327
intro 6328
gen 6329
mp 296 565 6330
intro 6331
dne 6332
intro 6333
mp 297 565 565
intro 6335
intro 6336
mp 299 565 6337
intro 6338
dne 6339
mp 297 6334 6340
intro 6341
mp 291 565 565
intro 6343
intro 6344
mp 299 565 6345
intro 6346
dne 6347
mp 291 6342 6348
intro 6349
mp 301 565 565
intro 6351
intro 6352
mp 303 565 6353
intro 6354
dne 6355
mp 287 6356 5186
mp 300 6350 6357
mp 93 565 6358
intro 6359
subst 4940 0 101 5206 4949
mp 283 565 565
intro 6362
intro 6363
mp 303 565 6364
intro 6365
dne 6366
mp 281 6367 565
subst 269 101 0 6361 6368
mp 93 565 6369
intro 6370
mp 5138 6360 6371
intro 6372
dne 6373
intro 6374
intro 6375
gen 6376
gen 6377
gen 6378
gen 6379
mp 328 6228 6380
intro 6381
= 225 173
imp 6383 83
all 6384
spec 214 116 565
= 209 246
imp 6387 83
all 6388
imp 6389 83
= 224 8
imp 6391 83
all 6392
imp 6393 83
imp 6394 213
imp 5872 6395
spec 2729 148 2731
spec 6396 116 6397
spec 5579 20 5580
mp 5176 6399 4951
mp 6390 6398 6400
intro 5400
intro 6402
mp 256 565 6403
intro 6404
dne 6405
mp 251 6401 6406
mp 511 6386 6407
imp 268 83
imp 2974 6409
imp 6410 83
= 224 9
imp 6412 83
all 6413
imp 6414 83
* 173 116
+ 6416 101
= 6417 350
imp 6418 83
imp 6415 6419
imp 6420 83
* 173 20
+ 6422 8
= 6423 350
imp 6424 83
imp 153 6425
imp 6426 83
= 102 225
imp 6428 83
all 6429
imp 6430 83
= 515 101
imp 6432 83
all 6433
imp 6434 83
imp 4410 2975
imp 582 6436
spec 194 116 565
spec 6437 20 6438
= 247 148
imp 6440 83
all 6441
imp 6442 83
* 9 101
+ 6444 20
= 6445 1407
+ 58 116
= 6447 1407
imp 6448 4927
imp 6446 6449
imp 6443 6450
= 224 246
imp 6452 83
all 6453
imp 6454 83
* 148 8
+ 6456 101
= 6457 4240
+ 5628 225
= 6459 4240
imp 6460 184
imp 6458 6461
imp 6455 6462
all 6463
= 567 223
imp 6465 83
all 6466
imp 6467 83
+ 5645 116
= 6469 5343
+ 380 20
= 6471 5343
imp 6472 184
imp 6470 6473
imp 6468 6474
all 6475
all 6476
= 232 5369
= 235 5369
imp 6479 184
imp 6478 6480
imp 230 6481
all 6482
all 6483
all 6484
v n11
= 232 6486
= 235 6486
imp 6488 184
imp 6487 6489
imp 230 6490
all 6491
all 6492
all 6493
all 6494
spec 244 350 565
spec 6495 0 6496
spec 6485 8 6497
spec 6477 101 6498
spec 6464 20 6499
spec 6451 116 6500
mp 153 6501 565
mp 6424 6502 565
mp 6418 6503 565
mp 6435 6439 6504
= 567 148
imp 6506 83
all 6507
imp 6508 83
* 9 225
+ 6510 116
= 6511 1407
+ 58 20
= 6513 1407
imp 6514 4410
imp 6512 6515
imp 6509 6516
= 573 246
imp 6518 83
all 6519
imp 6520 83
+ 6456 225
= 6522 4240
+ 5628 101
= 6524 4240
imp 6525 184
imp 6523 6526
imp 6521 6527
all 6528
s 1407
+ 6530 0
= 6531 223
imp 6532 83
all 6533
imp 6534 83
+ 5645 350
= 6536 5343
imp 6537 6473
imp 6535 6538
all 6539
all 6540
spec 6485 101 6497
spec 6541 8 6542
spec 6529 116 6543
spec 6517 20 6544
mp 6415 6545 565
mp 6418 6546 565
mp 6424 6547 565
mp 6431 6505 6548
mp 2974 565 6549
+ 6416 8
= 6417 6551
= 6130 45
imp 6553 2974
= 6005 16
imp 6555 3608
all 6556
spec 49 101 565
spec 6557 8 6558
spec 6554 6416 6559
= 6511 0
= 1407 0
= 6445 6513
refl 116
law 6564
subst 5048 116 20 6549 6565
refl 6423
law 6567
subst 6563 20 116 6566 6568
= 0 6445
subst 6570 6423 350 565 6568
subst 6562 6423 6551 6569 6571
subst 6561 350 6551 6572 565
mp 6552 6560 6573
mp 268 6550 6574
intro 6575
intro 6576
mp 6424 565 565
intro 6578
intro 6579
mp 6426 565 6580
intro 6581
dne 6582
mp 6424 6577 6583
intro 6584
mp 153 565 565
intro 6586
intro 6587
mp 6426 565 6588
intro 6589
dne 6590
mp 153 6585 6591
intro 6592
+ 5105 20
= 6594 1407
imp 6595 83
imp 1424 6596
imp 6597 83
subst 6598 225 173 565 565
mp 6427 6593 6599
intro 6600
mp 6418 565 565
intro 6602
intro 6603
mp 6420 565 6604
intro 6605
dne 6606
mp 6418 6601 6607
intro 6608
mp 6415 565 565
intro 6610
intro 6611
mp 6420 565 6612
intro 6613
dne 6614
mp 6415 6609 6615
intro 6616
= 567 8
imp 6618 83
all 6619
imp 6620 83
+ 5979 116
= 6622 1407
imp 6623 83
imp 6621 6624
imp 6625 83
subst 6626 225 173 565 565
mp 6421 6617 6627
mp 6411 565 6628
intro 6629
gen 6630
mp 6385 6408 6631
intro 6632
dne 6633
intro 6634
intro 6635
gen 6636
gen 6637
gen 6638
gen 6639
gen 6640
gen 6641
mp 280 6382 6642
intro 6643
* 226 20
+ 6645 116
s 6646
+ 6647 0
= 6648 6646
imp 6649 83
all 6650
imp 6651 83
spec 161 232 565
* 226 8
+ 6654 101
+ 6655 0
= 6656 6646
imp 6657 83
all 6658
imp 6659 83
= 6648 6655
imp 6661 83
all 6662
imp 6663 83
* 572 101
+ 6665 225
s 6666
+ 6667 0
* 572 20
+ 6669 116
= 6668 6670
imp 6671 83
all 6672
imp 6673 83
+ 6670 0
= 6675 8
imp 6676 83
all 6677
imp 6678 83
= 6668 8
imp 6680 83
all 6681
imp 6682 83
imp 6679 6683
imp 6674 6684
* 6530 116
+ 6686 350
s 6687
+ 6688 0
= 6689 20
imp 6690 83
all 6691
imp 6692 83
= 6689 8
imp 6694 83
all 6695
imp 6696 83
imp 97 6697
imp 6693 6698
all 6699
s 232
spec 114 6701 565
spec 6700 235 6702
spec 6685 232 6703
+ 6645 226
+ 6705 0
= 6706 6655
imp 6707 83
all 6708
imp 6709 83
= 6648 6705
imp 6711 83
all 6712
imp 6713 83
+ 6665 572
= 6668 6715
imp 6716 83
all 6717
imp 6718 83
+ 6715 0
= 6720 8
imp 6721 83
all 6722
imp 6723 83
imp 6724 6683
imp 6719 6725
spec 6700 5892 6702
spec 6726 235 6727
+ 6645 223
+ 6729 0
= 6730 6705
imp 6731 83
all 6732
imp 6733 83
= 6648 6729
imp 6735 83
all 6736
imp 6737 83
+ 6665 226
= 6668 6739
imp 6740 83
all 6741
imp 6742 83
+ 6739 0
= 6744 8
imp 6745 83
all 6746
imp 6747 83
imp 6748 6683
imp 6743 6749
+ 231 246
spec 6700 6751 6702
spec 6750 5892 6752
= 6701 6751
= 6647 0
imp 6755 6683
spec 99 6701 565
spec 6756 6751 6757
= 0 6729
addS 231 101
law 6760
refl 6751
law 6762
subst 6759 6751 6701 6761 6763
mp 6754 6758 6764
mp 6738 6753 6765
+ 6645 0
= 6767 6645
imp 6768 83
all 6769
imp 6770 83
+ 6665 0
= 6772 6665
imp 6773 83
all 6774
imp 6775 83
+ 6665 8
= 6744 6777
imp 6778 83
all 6779
imp 6780 83
imp 6621 6781
imp 6776 6782
+ 6686 0
= 6784 6686
imp 6785 83
all 6786
imp 6787 83
+ 6686 20
+ 6789 0
+ 6686 8
= 6790 6791
imp 6792 83
all 6793
imp 6794 83
imp 97 6795
imp 6788 6796
all 6797
s 4240
* 6799 225
+ 6800 0
= 6801 101
imp 6802 83
all 6803
imp 6804 83
+ 6800 20
+ 6806 0
= 6807 124
imp 6808 83
all 6809
imp 6810 83
imp 97 6811
imp 6805 6812
all 6813
all 6814
spec 133 231 565
spec 6815 231 6816
spec 6798 246 6817
spec 6783 223 6818
spec 86 231 565
mp 6771 6819 6820
mp 230 6821 565
mp 6734 6766 6822
mp 6714 6728 6823
+ 6654 0
= 6825 6655
imp 6826 83
all 6827
imp 6828 83
= 6706 6654
imp 6830 83
all 6831
imp 6832 83
= 6720 6669
imp 6834 83
all 6835
imp 6836 83
+ 6669 0
= 6838 8
imp 6839 83
all 6840
imp 6841 83
imp 6842 6724
imp 6837 6843
+ 6686 6530
+ 6845 0
= 6846 20
imp 6847 83
all 6848
imp 6849 83
= 6846 8
imp 6851 83
all 6852
imp 6853 83
imp 97 6854
imp 6850 6855
all 6856
spec 114 5892 565
spec 6857 234 6858
spec 6844 235 6859
* 226 148
+ 6861 0
= 6862 6654
imp 6863 83
all 6864
imp 6865 83
= 6706 6861
imp 6867 83
all 6868
imp 6869 83
* 572 246
= 6720 6871
imp 6872 83
all 6873
imp 6874 83
+ 6871 0
= 6876 8
imp 6877 83
all 6878
imp 6879 83
imp 6880 6724
imp 6875 6881
spec 6857 5888 6858
spec 6882 234 6883
= 5892 5888
= 6705 0
imp 6886 6724
spec 99 5892 565
spec 6887 5888 6888
= 0 6861
mulS 223 8
law 6891
refl 5888
law 6893
subst 6890 5888 5892 6892 6894
mp 6885 6889 6895
mp 6870 6884 6896
= 567 226
imp 6898 83
all 6899
imp 6900 83
= 573 572
imp 6902 83
all 6903
imp 6904 83
* 572 8
= 6876 6906
imp 6907 83
all 6908
imp 6909 83
imp 1424 6910
imp 6905 6911
= 6531 6530
imp 6913 83
all 6914
imp 6915 83
* 6530 20
+ 6917 0
* 6530 8
= 6918 6919
imp 6920 83
all 6921
imp 6922 83
imp 97 6923
imp 6916 6924
all 6925
+ 6799 0
= 6927 101
imp 6928 83
all 6929
imp 6930 83
* 6799 20
+ 6932 0
= 6933 137
imp 6934 83
all 6935
imp 6936 83
imp 97 6937
imp 6931 6938
all 6939
all 6940
spec 146 223 565
spec 6941 223 6942
spec 6926 9 6943
spec 6912 0 6944
spec 86 223 565
mp 6901 6945 6946
mp 166 6947 565
mp 6866 6897 6948
mp 6833 6860 6949
= 235 235
spec 6827 20 565
refl 235
law 6953
mp 6951 6952 6954
intro 6955
mp 6829 6950 6956
mp 6710 6824 6957
mp 6664 6704 6958
= 235 232
= 6655 0
imp 6961 6679
spec 99 235 565
spec 6962 232 6963
= 0 6646
refl 232
law 6966
subst 6965 232 225 565 6967
subst 6961 225 232 6968 565
mp 6960 6964 6969
mp 6660 6959 6970
mp 6652 6653 6971
intro 6972
mp 166 6973 6220
intro 6974
dne 6975
intro 6976
intro 6977
intro 6978
gen 6979
gen 6980
gen 6981
gen 6982
gen 6983
gen 6984
mp 245 6644 6985
intro 6986
imp 4940 83
spec 190 0 565
spec 189 8 6989
imp 3344 475
spec 186 8 565
spec 6991 0 6992
mp 180 6993 565
mp 184 6990 6994
imp 269 110
spec 99 8 565
spec 6996 0 6997
subst 4940 0 8 565 4949
mp 93 6998 6999
mp 97 565 7000
intro 7001
mp 6988 6995 7002
intro 7003
gen 7004
gen 7005
mp 222 6987 7006
intro 7007
spec 178 0 565
mp 172 7009 5554
intro 7010
gen 7011
mp 215 7008 7012
intro 7013
mp 199 4922 565
intro 7015
intro 7016
gen 7017
gen 7018
gen 7019
mp 208 7014 7020
intro 7021
= 149 20
imp 7023 83
all 7024
imp 7025 83
spec 161 8 565
= 247 20
imp 7028 83
all 7029
imp 7030 83
imp 97 1424
imp 7031 7032
= 224 20
imp 7034 83
all 7035
imp 7036 83
imp 97 6394
imp 7037 7038
all 7039
spec 114 9 565
spec 7040 0 7041
spec 7033 8 7042
imp 270 1424
imp 110 7044
spec 190 8 565
spec 7045 0 7046
mp 97 7047 565
mp 167 7048 565
mp 166 7043 7049
mp 184 7050 565
mp 7026 7027 7051
intro 7052
dne 7053
intro 7054
intro 7055
gen 7056
gen 7057
mp 195 7022 7058
intro 7059
mp 172 7009 565
spec 2613 0 565
+ 223 8
= 7063 0
= 0 122
refl 124
law 7066
subst 7065 124 20 565 7067
subst 305 20 124 7068 5593
= 7063 117
+ 54 6203
+ 101 173
+ 116 9
= 0 7073
= 7073 0
+ 101 209
+ 116 512
= 7077 0
+ 54 102
+ 54 2604
= 7080 209
= 117 6130
spec 18 101 565
spec 7082 0 7083
refl 7079
law 7085
subst 7081 102 6203 7084 7086
+ 116 209
+ 54 117
= 7088 7089
+ 225 11
+ 8 515
= 7091 7092
all 7093
spec 37 101 565
spec 7094 54 7095
spec 7090 0 7096
subst 7078 7079 7071 7087 7097
= 7073 117
refl 7072
law 7100
subst 7099 173 209 6194 7101
subst 7075 7076 7071 7098 7102
subst 7074 7072 7071 7103 7101
+ 611 0
+ 630 8
= 7106 0
+ 630 0
= 7108 7089
+ 54 11
= 4096 7110
all 7111
spec 26 54 565
spec 7112 101 7113
spec 7109 0 7114
subst 7107 7079 7071 7087 7115
= 7063 16
= 223 0
spec 7082 54 7083
= 0 4537
= 4537 0
+ 101 1
s 7122
+ 116 1
s 7124
= 7125 173
add0 101
law 7127
refl 7123
law 7129
subst 7126 7122 101 7128 7130
addS 101 1
law 7132
subst 7121 7123 246 7131 7133
refl 2696
law 7135
subst 7120 2696 246 7134 7136
subst 7118 2696 611 7119 7137
refl 247
law 7139
subst 7117 246 611 7138 7140
subst 7064 7105 7071 7116 7141
subst 7064 7071 7072 7104 7142
subst 7070 173 8 5623 7143
subst 7064 124 20 7069 7144
mp 7028 7062 7145
intro 7146
mp 2615 565 7147
intro 7148
gen 7149
mp 176 7061 7150
intro 7151
dne 7152
mp 7031 565 7153
intro 7154
= 101 102
= 0 7122
refl 1910
law 7158
subst 7157 1910 20 1912 7159
subst 7156 1 0 5552 7160
subst 959 28 8 565 7161
mp 40 565 7162
intro 7163
dne 7164
mp 7031 565 7165
intro 7166
mp 172 7155 7167
intro 7168
dne 7169
mp 7031 565 7170
intro 7171
gen 7172
mp 96 565 7173
intro 7174
dne 7175
intro 7176
intro 7177
gen 7178
gen 7179
mp 191 7060 7180
intro 7181
= 11 148
imp 7183 83
all 7184
imp 7185 83
imp 329 7186
all 7187
imp 186 7188
all 7189
imp 91 83
imp 7191 553
all 7192
ind 186
mp 91 565 5487
intro 7195
dne 7196
intro 7197
gen 7198
mp 7193 7194 7199
= 28 246
imp 7201 83
all 7202
imp 7203 83
= 11 223
imp 7205 83
all 7206
imp 7207 83
spec 155 0 565
spec 154 20 7209
spec 4928 0 565
imp 2592 6415
spec 155 20 565
spec 7212 0 7213
mp 110 7214 565
subst 6394 173 8 5623 7215
mp 7031 565 7216
intro 7217
mp 3344 7211 7218
mp 475 7210 7219
subst 7208 173 8 5623 7220
mp 7204 565 7221
intro 7222
gen 7223
mp 176 7061 7224
intro 7225
dne 7226
mp 7186 565 7227
intro 7228
= 11 246
imp 7230 83
all 7231
imp 7232 83
spec 91 9 565
subst 7233 1 0 5552 7234
mp 7186 565 7235
intro 7236
mp 172 7229 7237
intro 7238
dne 7239
intro 7240
gen 7241
intro 7242
gen 7243
mp 7190 7200 7244
mp 187 7182 7245
intro 7246
= 173 1
imp 7248 83
= 9 173
imp 7250 83
all 7251
imp 7252 83
imp 7249 7253
imp 178 7254
all 7255
imp 2518 83
= 1 173
imp 7258 83
all 7259
imp 7260 83
imp 7257 7261
ind 178
mp 2518 565 2524
intro 7264
dne 7265
intro 7266
mp 7262 7263 7267
= 173 173
spec 7251 0 565
refl 173
law 7271
mp 7269 7270 7272
intro 7273
intro 7274
intro 7275
gen 7276
mp 7256 7268 7277
mp 179 7247 7278
intro 7279
mp 166 7043 565
spec 99 0 565
spec 98 8 7282
subst 459 8 0 565 5622
mp 4940 7283 7284
mp 184 7281 7285
mp 7026 7027 7286
intro 7287
intro 7288
gen 7289
gen 7290
mp 170 7280 7291
intro 7292
nz 0
law 7294
+ 8 173
= 7296 1005
= 3035 2
= 9 1
imp 7298 7299
+ 0 148
= 7301 16
imp 7302 1732
all 7303
spec 49 173 565
spec 7304 1 7305
spec 7300 8 7306
+ 20 9
= 7308 0
+ 148 8
= 7310 0
= 0 1910
refl 1005
law 7313
subst 7312 1005 8 1007 7314
subst 7311 8 1005 7315 565
= 0 7310
+ 593 8
= 7318 0
+ 54 21
= 7320 209
spec 5114 0 5115
refl 7110
law 7323
subst 7321 11 16 7322 7324
+ 54 28
= 4101 7326
spec 7112 8 7113
spec 7327 0 7328
subst 7319 7110 4495 7325 7329
= 7310 16
spec 5114 54 5115
s 1910
= 7333 173
refl 6183
law 7335
subst 7334 1005 8 1007 7336
addS 8 1
law 7338
subst 2742 6183 9 7337 7339
subst 2949 2709 9 7340 2951
subst 835 2709 512 7332 7341
refl 10
law 7343
subst 7331 9 512 7342 7344
subst 7311 4096 4495 7330 7345
subst 7317 10 4495 7346 7344
= 3406 7326
+ 101 11
+ 8 102
= 7349 7350
all 7351
spec 37 8 565
spec 7352 54 7353
spec 7348 0 7354
subst 2363 7110 4495 7325 7355
= 7308 28
refl 7296
law 7358
subst 7357 173 209 6194 7359
subst 7309 1437 4495 7356 7360
subst 7309 4495 10 7347 7361
subst 7309 10 1005 7316 7362
mp 7297 7307 7363
mp 7248 7295 7364
mp 83 565 7365
intro 7366
gen 7367
mp 159 565 7368
intro 7369
dne 7370
intro 7371
gen 7372
mp 162 7293 7373
intro 7374
spec 6441 0 565
+ 246 8
= 7377 173
= 0 124
refl 28
law 7380
subst 7379 28 8 565 7381
subst 459 8 28 7382 5622
= 7377 0
+ 54 45
s 28
s 124
= 0 7387
= 7387 0
+ 45 54
+ 8 101
+ 7391 54
= 7392 0
+ 0 593
= 1437 7110
spec 37 0 565
spec 36 54 7396
spec 7395 20 7397
+ 0 2678
+ 8 2696
= 7400 11
= 102 6203
spec 18 20 565
spec 7402 54 7403
refl 7399
law 7405
subst 7401 2678 593 7404 7406
+ 7391 0
= 7408 7350
spec 26 0 565
spec 25 20 7410
spec 7409 54 7411
subst 7393 7399 7394 7407 7412
subst 7393 7394 7385 7398 7413
s 45
= 0 7392
+ 45 1
s 7417
+ 7391 1
s 7419
= 7420 173
add0 45
law 7422
refl 7418
law 7424
subst 7421 7417 45 7423 7425
addS 45 1
law 7427
subst 7393 7418 7415 7426 7428
refl 7390
law 7430
subst 7416 7390 7415 7429 7431
= 7387 173
spec 7402 0 7403
refl 7386
law 7435
subst 7433 28 45 7434 7436
subst 7389 7415 7390 7432 7437
subst 7389 7390 7385 7414 7438
subst 7388 7386 7385 7439 7436
+ 611 8
= 7441 0
+ 54 124
= 7443 209
refl 7326
law 7445
subst 7444 28 45 7434 7446
= 7105 7079
spec 7112 20 7113
spec 7448 0 7449
subst 7442 7326 7385 7447 7450
= 7377 16
= 0 2696
= 7123 173
refl 7333
law 7455
subst 7454 1910 20 1912 7456
addS 20 1
law 7458
subst 2746 7333 148 7457 7459
refl 2678
law 7461
subst 7453 2678 148 7460 7462
subst 1610 2678 593 7404 7463
refl 149
law 7465
subst 7452 148 593 7464 7466
subst 7384 4101 7385 7451 7467
subst 7384 7385 7386 7440 7468
subst 7378 28 8 7383 7469
mp 150 7376 7470
intro 7471
mp 6443 565 7472
intro 7473
gen 7474
mp 96 565 7475
intro 7476
dne 7477
intro 7478
gen 7479
gen 7480
mp 156 7375 7481
intro 7482
* 225 101
+ 7484 0
= 7485 135
imp 7486 83
all 7487
imp 7488 83
* 350 116
+ 7490 0
= 7491 7484
imp 7492 83
all 7493
imp 7494 83
* 8 101
+ 7496 4852
+ 7484 7497
= 7498 135
spec 7493 7497 565
* 20 116
+ 7501 64
+ 7490 7502
= 7503 5105
+ 225 8
= 0 4124
refl 7505
law 7507
subst 7506 7505 116 565 7508
subst 5048 116 7505 7509 6565
* 4124 8
+ 7501 7511
+ 7490 7512
* 4124 0
= 7513 7514
= 0 2604
refl 102
law 7517
subst 7516 102 20 565 7518
subst 305 20 102 7519 5593
= 7513 0
* 101 225
+ 7496 7522
+ 5979 7523
+ 64 7524
* 7505 102
* 4124 2604
= 0 7527
= 7527 0
+ 8 225
* 7530 6203
+ 20 350
+ 8 116
* 7532 7533
= 7534 0
+ 64 7496
+ 5979 7522
+ 7536 7537
* 8 20
+ 7539 7501
* 116 350
+ 5986 7541
+ 7540 7542
= 7543 0
+ 7496 7537
+ 64 7545
+ 7501 7542
+ 7539 7547
+ 7539 0
= 7548 7549
+ 7501 6025
+ 7501 0
+ 5986 7552
= 7551 7553
+ 7522 11
+ 7522 0
+ 8 7556
= 7555 7557
all 7558
spec 37 7496 565
spec 7559 5979 7560
spec 7554 7522 7561
refl 7546
law 7563
subst 7550 7545 7524 7562 7564
+ 7540 0
+ 7539 7552
= 7566 7567
* 20 101
+ 7569 8
+ 7570 0
+ 7569 11
= 7571 7572
all 7573
spec 26 64 565
spec 7574 7496 7575
spec 7568 7537 7576
subst 7544 7546 7525 7565 7577
* 8 6203
* 225 6203
+ 7579 7580
* 20 7533
* 350 7533
+ 7582 7583
= 7584 0
+ 7536 7580
+ 7540 7583
= 7587 7566
= 7583 0
+ 357 7484
+ 5304 7490
= 7591 0
+ 5979 7484
+ 5986 7490
= 7594 6025
spec 6037 101 6038
refl 7593
law 7597
subst 7595 7484 7522 7596 7598
+ 0 7490
= 7591 7600
refl 7590
law 7602
subst 7601 357 5979 6039 7603
subst 7592 7593 7537 7599 7604
* 350 11
+ 5304 355
= 7606 7607
* 1407 11
+ 5330 6027
= 7609 7610
all 7611
spec 74 225 565
spec 7612 0 7613
spec 7608 101 7614
subst 7589 7590 7537 7605 7615
refl 7586
law 7617
subst 7588 7580 7537 7616 7618
+ 0 7583
= 7584 7620
= 7582 0
+ 59 7496
+ 69 7501
+ 0 7501
= 7624 7625
= 70 5100
spec 66 8 565
spec 7627 0 7628
refl 7623
law 7630
subst 7626 59 64 7629 7631
* 101 11
+ 137 292
= 7633 7634
all 7635
spec 74 8 565
spec 7636 0 7637
spec 72 101 7638
subst 7622 7623 7536 7632 7639
refl 7581
law 7641
subst 7621 7579 7536 7640 7642
subst 7585 7586 7538 7619 7643
* 7532 0
+ 70 355
= 7645 7646
* 124 0
+ 292 59
= 7648 7649
all 7650
spec 80 8 565
spec 7651 225 7652
spec 7647 6203 7653
subst 7535 7581 7538 7644 7654
subst 7535 7538 7525 7578 7655
* 7530 102
* 7532 2604
= 7658 7645
refl 7657
law 7660
subst 7659 102 6203 7084 7661
* 0 2604
= 7527 7663
spec 4333 8 4334
refl 7526
law 7666
subst 7664 7505 7530 7665 7667
subst 7529 7657 7531 7662 7668
subst 7529 7531 7525 7656 7669
subst 7528 7526 7525 7670 7667
+ 5979 7496
+ 64 7672
+ 7522 7673
+ 5986 7501
+ 7539 7675
+ 7541 7676
= 7677 0
+ 7522 7672
+ 64 7679
+ 7541 7675
+ 7539 7681
= 7682 7549
= 7681 0
+ 7522 7496
+ 5979 7685
+ 7541 7501
+ 5986 7687
= 7688 6025
+ 7541 0
+ 0 7541
= 7690 7691
spec 18 7522 565
spec 7692 7496 7693
refl 7686
law 7695
subst 7689 7685 7523 7694 7696
+ 7541 6025
+ 5986 7690
= 7698 7699
* 225 1407
+ 7701 11
+ 7701 0
+ 8 7703
= 7702 7704
all 7705
spec 37 7522 565
spec 7706 5979 7707
spec 7700 7496 7708
subst 7684 7686 7524 7697 7709
refl 7680
law 7711
subst 7683 7679 7524 7710 7712
+ 7541 7549
+ 7539 7690
= 7714 7715
spec 7706 64 7707
spec 7716 7672 7717
subst 7678 7680 7525 7713 7718
* 7505 0
+ 7496 7720
+ 7522 7721
+ 7541 7512
= 7723 7690
= 7512 0
+ 64 5979
+ 7496 7726
+ 7539 5986
+ 7501 7728
= 7729 0
+ 7496 5979
+ 64 7731
+ 7501 5986
+ 7539 7733
= 7734 7549
= 7552 7625
spec 18 7496 565
spec 7736 5979 7737
refl 7732
law 7739
subst 7735 7731 7672 7738 7740
+ 7501 7549
= 7742 7567
spec 7559 64 7560
spec 7743 5979 7744
subst 7730 7732 7673 7741 7745
= 7512 7552
= 7511 0
* 7530 0
* 7532 8
= 7750 0
+ 59 357
+ 69 5304
= 7753 0
+ 64 357
+ 7539 5304
= 7756 7549
refl 7755
law 7758
subst 7757 357 5979 6039 7759
+ 0 5304
= 7753 7761
refl 7752
law 7763
subst 7762 59 64 7629 7764
subst 7754 7755 7726 7760 7765
spec 7647 0 7653
subst 7751 7752 7726 7766 7767
= 7511 64
refl 7720
law 7770
subst 7769 7505 7530 7665 7771
subst 7748 7749 7726 7768 7772
refl 7721
law 7774
subst 7747 7720 7726 7773 7775
subst 7725 7727 7673 7746 7776
refl 7722
law 7778
subst 7724 7721 7673 7777 7779
+ 0 7512
= 7513 7781
+ 7484 7721
refl 7783
law 7784
subst 7782 7484 7522 7596 7785
subst 7521 7722 7674 7780 7786
subst 7521 7674 7525 7719 7787
subst 7521 7525 7526 7671 7788
subst 7515 102 20 7520 7789
subst 7504 7505 116 7510 7790
mp 7499 7500 7791
intro 7792
mp 7495 565 7793
intro 7794
gen 7795
mp 105 565 7796
intro 7797
dne 7798
mp 7489 565 7799
intro 7800
gen 7801
mp 120 565 7802
intro 7803
dne 7804
intro 7805
intro 7806
gen 7807
gen 7808
gen 7809
gen 7810
mp 147 7483 7811
intro 7812
+ 225 101
+ 7814 0
= 7815 122
imp 7816 83
all 7817
imp 7818 83
+ 350 116
+ 7820 0
= 7821 7814
imp 7822 83
all 7823
imp 7824 83
+ 7814 11
= 7826 122
spec 7823 11 565
+ 7820 21
= 7829 6203
= 7829 4125
= 7829 0
+ 101 225
+ 8 7833
+ 0 7834
+ 7505 102
+ 4124 2604
= 0 7837
= 7837 0
+ 7530 6203
+ 7532 7533
= 7841 0
+ 0 7833
+ 8 7843
spec 7352 0 7353
spec 35 7833 7845
+ 225 6203
+ 8 7847
+ 350 7533
+ 20 7849
= 7850 28
= 7849 0
+ 0 7814
+ 8 7820
= 7854 11
spec 4333 101 4334
refl 7853
law 7857
subst 7855 7814 7833 7856 7858
+ 1407 11
+ 8 1408
= 7860 7861
all 7862
spec 37 225 565
spec 7863 0 7864
spec 6106 101 7865
subst 7852 7853 7843 7859 7866
refl 7848
law 7868
subst 7851 7847 7843 7867 7869
+ 7532 0
+ 20 578
= 7871 7872
+ 124 0
= 7874 7349
all 7875
spec 26 8 565
spec 7876 225 7877
spec 7873 6203 7878
subst 7842 7848 7844 7870 7879
subst 7842 7844 7835 7846 7880
+ 7530 102
+ 7532 2604
= 7883 7871
refl 7882
law 7885
subst 7884 102 6203 7084 7886
+ 0 2604
= 7837 7888
refl 7836
law 7890
subst 7889 7505 7530 7665 7891
subst 7839 7882 7840 7887 7892
subst 7839 7840 7835 7881 7893
subst 7838 7836 7835 7894 7891
+ 7833 16
+ 116 350
+ 7897 3356
= 7898 0
+ 0 7530
+ 101 7900
+ 8 7532
+ 116 7902
= 7903 0
+ 101 7530
+ 0 7905
+ 116 7532
+ 8 7907
= 7908 11
+ 116 28
+ 20 117
= 7910 7911
spec 7094 8 7095
spec 7912 225 7913
refl 7906
law 7915
subst 7909 7905 7834 7914 7916
+ 116 11
+ 8 117
= 7918 7919
spec 7094 0 7095
spec 7920 7530 7921
subst 7904 7906 7835 7917 7922
+ 225 16
+ 101 7924
+ 350 3356
+ 116 7926
= 7927 117
= 7926 0
+ 0 7505
+ 8 4124
= 7931 11
refl 7930
law 7933
subst 7932 7505 7530 7665 7934
spec 6106 8 7865
subst 7929 7930 7900 7935 7936
refl 7925
law 7938
subst 7928 7924 7900 7937 7939
+ 7897 0
+ 116 578
= 7941 7942
+ 7505 0
= 7944 7091
all 7945
spec 26 101 565
spec 7946 225 7947
spec 7943 16 7948
subst 7899 7925 7901 7940 7949
subst 7899 7901 7835 7923 7950
+ 7833 11
+ 7897 21
= 7953 7941
refl 7952
law 7955
subst 7954 11 16 7322 7956
+ 0 21
= 7829 7958
refl 7826
law 7960
subst 7959 7814 7833 7856 7961
subst 7832 7952 7896 7957 7962
subst 7832 7896 7835 7951 7963
subst 7832 7835 7836 7895 7964
subst 7831 102 20 7520 7965
subst 7830 7505 116 7510 7966
mp 7827 7828 7967
intro 7968
mp 7825 565 7969
intro 7970
gen 7971
mp 105 565 7972
intro 7973
dne 7974
mp 7819 565 7975
intro 7976
gen 7977
mp 120 565 7978
intro 7979
dne 7980
intro 7981
intro 7982
gen 7983
gen 7984
gen 7985
gen 7986
mp 134 7813 7987
intro 7988
= 117 20
imp 7990 83
all 7991
imp 7992 83
= 7918 20
spec 6433 11 565
+ 225 21
= 7996 0
= 7996 16
= 0 3609
refl 2604
law 8000
subst 7999 2604 101 565 8001
refl 101
law 8003
subst 5014 101 2604 8002 8004
+ 0 7533
+ 2604 0
+ 3609 8
= 0 8008
= 8008 0
+ 7533 0
+ 20 225
+ 8012 8
= 8013 0
+ 8 6130
spec 35 116 7845
+ 20 7505
= 8017 28
spec 6006 0 6007
refl 7919
law 8020
subst 8018 117 6130 8019 8021
+ 8012 0
+ 20 515
= 8023 8024
spec 7876 116 7877
spec 8025 0 8026
subst 8014 7919 8015 8022 8027
subst 8014 8015 8006 8016 8028
= 8008 16
spec 6006 8 6007
refl 8007
law 8032
subst 8030 2604 7533 8031 8033
subst 8010 8011 8006 8029 8034
subst 8009 8007 8006 8035 8033
+ 116 16
+ 225 3356
= 8038 0
+ 8 3609
= 8040 11
refl 7888
law 8042
subst 8041 2604 7533 8031 8043
spec 6107 0 6108
spec 7093 8 8045
subst 8039 7888 8006 8044 8046
= 7996 515
refl 7918
law 8049
subst 8048 11 16 7322 8050
subst 7997 8037 8006 8047 8051
subst 7997 8006 8007 8036 8052
subst 7998 2604 101 8005 8053
subst 7997 102 20 7520 8054
mp 7994 7995 8055
intro 8056
mp 6435 565 8057
intro 8058
gen 8059
mp 105 565 8060
intro 8061
dne 8062
mp 7993 565 8063
intro 8064
gen 8065
mp 105 565 8066
intro 8067
dne 8068
intro 8069
intro 8070
gen 8071
gen 8072
gen 8073
mp 115 7989 8074
intro 8075
= 1005 0
spec 95 1 565
= 1910 0
subst 8079 8 0 565 1007
mp 8077 8078 8080
intro 8081
intro 8082
gen 8083
gen 8084
mp 100 8076 8085
intro 8086
spec 89 0 565
mp 6 8088 5207
intro 8089
gen 8090
mp 92 8087 8091
intro 8092
spec 84 1 565
mp 3 8094 1118
intro 8095
gen 8096
mp 87 8093 8097
intro 8098
* 333 8
= 8100 0
* 0 21
* 8 333
= 8103 0
+ 5100 64
+ 7496 7539
= 8106 0
+ 70 64
+ 137 7539
= 8109 4964
spec 66 0 565
spec 65 8 8111
refl 8108
law 8113
subst 8110 64 59 8112 8114
+ 0 7539
= 8106 8116
spec 65 20 8111
refl 8105
law 8119
subst 8117 5100 70 8118 8120
subst 8107 8108 77 8115 8121
* 8 102
+ 7496 59
= 8123 8124
spec 74 0 565
spec 73 20 8126
spec 8125 8 8127
subst 8104 8105 77 8122 8128
* 333 0
* 0 333
= 8130 8131
spec 66 21 565
spec 8132 0 8133
subst 8101 8102 77 8129 8134
gen 8135
gen 8136
gen 8137
mp 81 8099 8138
intro 8139
* 20 7296
* 20 173
+ 69 8142
= 8141 8143
imp 72 8144
all 8145
* 8 2
+ 59 4887
= 8147 8148
ind 72
* 20 1005
= 8151 0
= 69 0
+ 59 1
+ 69 1
= 8155 394
= 0 4891
refl 4887
law 8158
subst 8157 4887 1 4896 8159
refl 8154
law 8161
subst 8156 1 4887 8160 8162
= 0 8155
add0 59
law 8165
subst 8164 8154 59 8166 8162
subst 8153 8154 8148 8163 8167
= 8151 70
refl 8147
law 8170
subst 8169 2 0 1118 8171
subst 8152 59 8148 8168 8172
mp 8149 8150 8173
* 101 7308
= 8175 0
* 20 12
s 21
* 101 8178
= 8179 0
+ 68 20
* 101 21
+ 8182 101
= 8183 0
+ 71 20
+ 414 137
+ 8186 101
= 8187 0
+ 70 20
+ 69 8189
+ 137 101
+ 414 8191
= 8192 415
* 101 9
= 0 8194
mulS 20 0
law 8196
refl 8142
law 8198
subst 8195 8142 8189 8197 8199
refl 8190
law 8201
subst 8193 8189 8142 8200 8202
+ 8186 0
+ 414 4964
= 8204 8205
+ 5266 0
+ 252 11
= 8207 8208
all 8209
spec 26 69 565
spec 8210 70 8211
spec 8206 20 8212
subst 8188 8190 8143 8203 8213
= 8183 6203
refl 8181
law 8216
subst 8215 68 71 565 8217
subst 8184 8185 8143 8214 8218
mulS 20 11
law 8220
subst 8180 8181 8143 8219 8221
= 8175 292
addS 8 0
law 8224
refl 8141
law 8226
subst 8223 7296 12 8225 8227
subst 8176 8177 8143 8222 8228
intro 8229
gen 8230
mp 8146 8174 8231
gen 8232
gen 8233
mp 75 8140 8234
intro 8235
* 8 173
* 173 8
= 8237 8238
imp 65 8239
all 8240
= 4330 51
ind 65
= 4887 0
= 0 662
refl 51
law 8246
subst 8245 51 1 1019 8247
mul0 0
law 8249
subst 8244 1 51 8248 8250
mp 8242 8243 8251
* 20 9
= 8253 0
+ 59 8
+ 69 20
= 8256 0
+ 64 8
* 9 20
= 0 8259
spec 62 0 565
spec 61 8 8261
refl 8238
law 8263
subst 8260 8238 8258 8262 8264
= 8256 45
refl 8255
law 8267
subst 8266 59 64 565 8268
subst 8257 8258 8238 8265 8269
mulS 8 0
law 8271
subst 8254 8255 8238 8270 8272
intro 8273
gen 8274
mp 8241 8252 8275
gen 8276
mp 67 8236 8277
intro 8278
* 9 173
+ 8237 173
= 8280 8281
imp 61 8282
all 8283
+ 4330 1
= 5763 8285
ind 61
= 5767 0
= 0 4888
add0 4330
law 8290
refl 8285
law 8292
subst 8289 8285 4330 8291 8293
= 0 4887
refl 4330
law 8296
subst 8295 4330 1 8250 8297
subst 2155 4330 8285 8294 8298
subst 8288 1 8285 8299 5771
mp 8286 8287 8300
* 148 9
= 8302 0
+ 6456 148
= 8304 0
+ 60 9
+ 69 8
+ 8307 148
= 8308 0
+ 60 8
s 8310
+ 8307 20
s 8312
= 8313 0
+ 8255 0
s 8315
+ 8256 8
s 8317
= 8318 0
+ 8255 173
+ 8256 9
= 8321 3035
= 0 8253
refl 8237
law 8324
subst 8323 8237 8255 8272 8325
refl 8320
law 8327
subst 8322 8255 8237 8326 8328
= 0 8321
addS 8255 0
law 8331
subst 8330 8320 8316 8332 8328
subst 8319 8320 8281 8329 8333
= 8313 173
+ 8307 0
+ 394 8
= 8336 8337
+ 5198 0
+ 415 8
= 8339 8340
all 8341
spec 32 59 565
spec 8342 0 8343
spec 8338 8 8344
refl 8311
law 8346
subst 8335 8310 8315 8345 8347
subst 8314 8316 8281 8334 8348
addS 60 8
law 8350
subst 8309 8311 8281 8349 8351
= 8304 7301
subst 8353 58 60 565 5907
subst 8305 8306 8281 8352 8354
mulS 9 0
law 8356
subst 8303 5905 8281 8355 8357
intro 8358
gen 8359
mp 8284 8301 8360
gen 8361
mp 63 8279 8362
intro 8363
* 54 173
= 8365 173
imp 56 8366
all 8367
* 54 1
= 8369 1
ind 56
mul0 54
law 8372
mp 8370 8371 8373
* 54 9
= 8375 0
= 660 0
s 920
s 853
= 8379 0
s 55
s 654
= 8382 173
refl 8381
law 8384
subst 8383 55 0 565 8385
= 8379 173
add0 55
law 8388
refl 8378
law 8390
subst 8387 920 55 8389 8391
subst 8380 8381 173 8386 8392
addS 55 1
law 8394
subst 8377 8378 173 8393 8395
mulS 54 0
law 8397
subst 8376 758 173 8396 8398
intro 8399
gen 8400
mp 8368 8374 8401
mp 57 8364 8402
intro 8403
* 1 173
= 8405 1
imp 52 8406
all 8407
* 1 1
= 8409 1
ind 52
mul0 1
law 8412
mp 8410 8411 8413
* 1 9
= 8415 0
= 1032 0
add0 51
law 8418
subst 8417 51 1 565 8419
mulS 1 0
law 8421
subst 8416 1077 1 8420 8422
intro 8423
gen 8424
mp 8408 8414 8425
mp 53 8404 8426
intro 8427
= 102 28
imp 8429 6231
= 117 11
imp 8431 2487
all 8432
spec 43 20 565
spec 8433 8 8434
spec 8430 0 8435
= 124 0
= 7391 0
subst 8438 16 11 4934 565
subst 8437 45 11 8439 7434
mp 39 8436 8440
intro 8441
gen 8442
gen 8443
gen 8444
mp 50 8428 8445
intro 8446
+ 20 173
= 8448 7296
imp 8449 40
imp 41 8450
all 8451
= 1005 2
imp 8453 93
ind 41
subst 8079 2 0 1118 565
subst 269 1005 0 8456 7315
intro 8457
mp 8454 8455 8458
= 7386 12
inj 28 11
law 8461
+ 101 9
= 8463 0
subst 8464 7296 12 8225 565
= 0 8463
addS 20 0
law 8467
refl 8448
law 8469
subst 8466 8448 7386 8468 8470
subst 7389 8448 12 8465 8471
mp 8460 8462 8472
mp 39 565 8473
intro 8474
intro 8475
gen 8476
mp 8452 8459 8477
gen 8478
gen 8479
mp 44 8447 8480
intro 8481
+ 101 21
= 8483 0
+ 333 8
= 8485 0
+ 3348 0
+ 20 102
= 8487 8488
spec 7876 20 7877
spec 8489 0 8490
= 8485 16
spec 7402 8 7403
refl 22
law 8494
subst 8492 21 3356 8493 8495
subst 8486 3357 34 8491 8496
= 0 8485
+ 101 28
= 3301 8499
= 8007 7918
all 8501
spec 26 20 565
spec 8502 8 8503
spec 8500 0 8504
subst 8498 22 23 8505 8495
subst 8484 22 34 8497 8506
gen 8507
gen 8508
gen 8509
mp 38 8482 8510
intro 8511
+ 20 16
+ 124 20
= 0 8514
spec 8502 0 8503
spec 7875 8 8516
refl 29
law 8518
subst 8515 29 8513 8517 8519
= 8483 102
refl 23
law 8522
subst 8521 11 16 7322 8523
subst 8484 8513 29 8520 8524
subst 8486 23 29 8525 8505
gen 8526
gen 8527
gen 8528
mp 33 8512 8529
intro 8530
+ 21 173
+ 20 7296
= 8532 8533
imp 24 8534
all 8535
+ 11 1
+ 8 2
= 8537 8538
ind 24
+ 21 1
= 8541 0
= 21 28
= 0 1005
refl 2
law 8545
subst 8544 2 0 1118 8546
refl 11
law 8548
subst 8543 0 2 8547 8549
add0 11
law 8551
subst 8542 11 8538 8550 8552
mp 8539 8540 8553
+ 333 9
= 8555 0
s 22
s 8485
= 8558 0
s 23
s 8483
= 8561 0
+ 20 12
+ 101 8178
= 8564 102
= 0 7308
subst 8566 7296 12 8225 7359
refl 8563
law 8568
subst 8565 12 7296 8567 8569
= 0 8564
addS 20 11
law 8572
subst 8571 8563 8560 8573 8569
subst 8562 8563 8533 8570 8574
= 8558 173
refl 8557
law 8577
subst 8576 22 23 565 8578
subst 8559 8560 8533 8575 8579
addS 21 0
law 8581
subst 8556 8557 8533 8580 8582
intro 8583
gen 8584
mp 8536 8554 8585
gen 8586
gen 8587
mp 27 8531 8588
intro 8589
+ 173 8
= 7296 8591
imp 17 8592
all 8593
= 2 5
ind 17
= 0 999
refl 5
law 8598
subst 8597 5 0 5207 8599
subst 8077 0 5 8600 1118
mp 8595 8596 8601
= 8178 0
s 16
+ 9 20
= 0 8605
spec 14 0 565
spec 13 8 8607
refl 8591
law 8609
subst 8606 8591 8604 8608 8610
= 8178 173
refl 12
law 8613
subst 8612 11 16 565 8614
subst 8603 8604 8591 8611 8615
subst 7309 12 8591 8616 8225
intro 8617
gen 8618
mp 8594 8602 8619
gen 8620
mp 19 8590 8621
intro 8622
s 7296
= 644 8624
imp 13 8625
all 8626
+ 173 1
= 8628 6182
ind 13
+ 9 1
= 8631 0
subst 7250 0 2 8547 7272
add0 173
law 8634
subst 8632 173 6182 8633 8635
mp 8629 8630 8636
s 10
s 7310
= 8639 0
s 12
s 8178
= 8642 173
refl 8641
law 8644
subst 8643 12 7296 8567 8645
= 8639 173
refl 8638
law 8648
subst 8647 10 12 565 8649
subst 8640 8641 8624 8646 8650
addS 9 0
law 8652
subst 659 8638 8624 8651 8653
intro 8654
gen 8655
mp 8627 8637 8656
gen 8657
mp 15 8623 8658
intro 8659
+ 1 173
= 8661 173
imp 6 8662
all 8663
ind 6
mp 859 8665 1124
+ 1 9
= 8667 0
= 2987 173
refl 3036
law 8670
subst 8669 5 0 565 8671
addS 1 0
law 8673
subst 8668 3036 173 8672 8674
intro 8675
gen 8676
mp 8664 8666 8677
mp 7 8660 8678
intro 8679
gen 1118
mp 4 8680 8681"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) * n6) + n3) = 0) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = 0) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = 0)) → ((((∀ n6 : Nat, (((0 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 = n3) → False) → (((n2 = n0) → False) → (((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False)) → ((((∀ n6 : Nat, (((n1 + n6) = n2) → False)) → False) → ((∀ n6 : Nat, ((((Nat.succ n4) + n6) = n2) → False)) → False)) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((n0 + (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (n0 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) * n6) + n3) = 0))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = 0)) → (((n0 + (Nat.succ 0)) + n5) = 0)) ∧ ((∃ n6 : Nat, ((0 + n6) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (n0 + (Nat.succ 0)))) → (((n1 = n3) → False) → (((n2 = n0) → False) → (((∃ n6 : Nat, (((Nat.succ n4) + n6) = n2)) → (∃ n6 : Nat, ((n1 + n6) = n2))) ∧ ((∃ n6 : Nat, ((n1 + n6) = n2)) → (∃ n6 : Nat, (((Nat.succ n4) + n6) = n2))))))))))))))))) :=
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
