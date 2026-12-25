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
v n0
+ 0 1
v n6
z
s 4
+ 3 5
= 2 6
bot
imp 7 8
all 9
imp 10 8
v n4
v n3
+ 12 13
+ 0 5
= 14 15
imp 11 16
+ 6 1
= 18 0
imp 19 8
all 20
imp 21 8
= 13 4
imp 22 23
imp 24 8
imp 17 25
imp 26 8
= 15 4
v n2
+ 13 0
= 29 30
imp 28 31
+ 5 1
= 33 6
imp 34 8
all 35
imp 36 8
s 13
+ 38 1
= 39 6
imp 40 8
all 41
imp 42 8
* 6 1
+ 44 13
+ 12 3
= 45 46
imp 47 8
all 48
imp 49 8
imp 50 8
imp 43 51
imp 52 8
imp 37 53
imp 54 8
imp 32 55
imp 56 8
+ 15 1
= 58 6
imp 59 8
all 60
imp 61 8
+ 12 5
v n1
+ 63 64
= 65 15
imp 62 66
= 18 15
imp 68 8
all 69
imp 70 8
= 64 4
imp 71 72
imp 73 8
imp 67 74
imp 75 8
= 18 46
imp 77 8
all 78
imp 79 8
= 58 30
imp 80 81
+ 46 1
= 83 6
imp 84 8
all 85
imp 86 8
= 1 4
imp 87 88
imp 89 8
imp 82 90
imp 91 8
s 0
+ 93 1
= 94 6
imp 95 8
all 96
imp 97 8
= 29 64
imp 98 99
imp 92 100
imp 76 101
imp 57 102
imp 27 103
all 104
all 105
all 106
all 107
all 108
all 109"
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
= 11 113
imp 407 95
all 408
imp 409 95
imp 216 410
all 411
all 412
all 413
= 221 9
imp 415 95
all 416
imp 417 95
all 418
= 10 258
imp 420 95
all 421
imp 422 95
* 258 0
+ 424 8
= 425 20
imp 426 95
all 427
imp 428 95
imp 429 95
imp 423 430
imp 431 95
imp 432 95
all 433
imp 434 95
all 435
all 436
+ 75 0
= 438 113
imp 439 95
imp 322 440
imp 441 95
imp 442 95
all 443
imp 444 95
imp 445 95
all 446
imp 447 95
imp 225 448
all 449
all 450
= 8 1
imp 293 452
= 10 128
imp 454 95
all 455
imp 456 95
+ 383 0
= 458 128
imp 459 95
imp 457 460
imp 461 95
imp 462 95
all 463
imp 464 95
imp 299 465
imp 466 95
imp 453 467
imp 468 95
imp 442 469
all 470
all 471
all 472
all 473
imp 452 183
= 221 20
imp 476 95
all 477
imp 478 95
imp 479 445
imp 480 95
imp 475 481
imp 482 95
imp 483 95
all 484
imp 485 95
all 486
all 487
imp 334 442
imp 469 489
imp 299 490
all 491
all 492
all 493
all 494
imp 334 439
imp 469 496
all 497
all 498
all 499
all 500
= 0 20
imp 452 502
= 372 113
imp 504 95
all 505
imp 506 95
imp 507 95
imp 231 508
imp 509 95
imp 479 510
imp 511 95
imp 503 512
imp 513 95
imp 514 410
all 515
all 516
all 517
+ 362 57
= 221 519
imp 520 95
all 521
imp 522 95
= 259 519
imp 524 95
all 525
imp 526 95
imp 523 527
+ 237 0
= 529 519
imp 530 95
all 531
imp 532 95
+ 237 57
= 365 534
imp 533 535
+ 519 0
= 537 237
imp 538 95
all 539
imp 540 95
= 113 1
imp 541 542
+ 534 0
= 544 519
imp 545 95
all 546
imp 547 95
+ 128 57
+ 549 8
= 550 534
imp 548 551
= 537 534
imp 553 95
all 554
imp 555 95
imp 556 452
+ 128 362
= 537 558
imp 559 95
all 560
imp 561 95
+ 113 237
= 544 563
imp 562 564
+ 558 0
= 566 519
imp 567 95
all 568
imp 569 95
imp 570 183
s 558
+ 572 0
+ 519 519
= 573 574
imp 575 95
all 576
imp 577 95
imp 578 281
imp 562 579
= 129 519
imp 581 95
all 582
imp 583 95
= 114 558
imp 585 95
all 586
imp 587 95
= 28 519
imp 589 95
all 590
imp 591 95
= 11 558
imp 593 95
all 594
imp 595 95
= 573 519
imp 597 95
all 598
imp 599 95
= 20 563
imp 600 601
+ 237 128
= 603 519
+ 534 20
= 605 519
= 113 0
= 113 20
imp 607 608
imp 559 609
imp 606 610
imp 604 611
v n7
+ 613 57
= 363 614
+ 519 8
= 616 614
+ 614 0
+ 237 613
= 618 619
= 128 0
= 128 8
imp 621 622
imp 620 623
imp 617 624
imp 615 625
all 626
+ 613 362
v n8
+ 629 57
= 628 630
+ 614 8
= 632 630
+ 630 0
+ 362 629
= 634 635
imp 281 40
imp 636 637
imp 633 638
imp 631 639
all 640
all 641
+ 629 113
v n9
+ 644 57
= 643 645
+ 630 8
= 647 645
+ 645 0
+ 113 644
= 649 650
imp 651 637
imp 648 652
imp 646 653
all 654
all 655
all 656
v n10
+ 658 57
= 365 659
= 550 659
+ 659 0
+ 113 658
= 662 663
imp 664 637
imp 661 665
imp 660 666
all 667
all 668
all 669
all 670
imp 564 637
imp 551 672
imp 535 673
all 674
all 675
all 676
all 677
all 678
= 129 8
imp 680 95
all 681
imp 682 95
= 11 128
imp 684 95
all 685
imp 686 95
imp 687 607
imp 683 688
hyp
spec 206 20 690
spec 689 8 691
imp 303 95
= 259 8
imp 694 95
all 695
imp 696 95
imp 697 95
imp 698 410
spec 343 8 690
spec 699 20 700
+ 519 605
+ 702 558
+ 703 8
+ 704 113
s 705
+ 706 0
= 707 705
imp 708 95
all 709
imp 710 95
+ 534 550
+ 712 563
+ 713 0
+ 714 20
spec 173 715 690
+ 603 519
+ 717 616
+ 718 113
+ 719 160
+ 720 0
= 721 705
imp 722 95
all 723
imp 724 95
= 707 720
imp 726 95
all 727
imp 728 95
+ 519 113
+ 614 730
+ 731 619
+ 732 20
+ 733 128
s 734
+ 735 0
+ 363 614
+ 614 20
+ 737 738
+ 739 128
+ 740 258
= 736 741
imp 742 95
all 743
imp 744 95
+ 741 0
= 746 8
imp 747 95
all 748
imp 749 95
= 736 8
imp 751 95
all 752
imp 753 95
imp 750 754
imp 745 755
+ 614 128
+ 630 757
+ 758 635
+ 759 113
+ 760 237
s 761
+ 762 0
= 763 20
imp 764 95
all 765
imp 766 95
= 763 8
imp 768 95
all 769
imp 770 95
imp 109 771
imp 767 772
all 773
+ 365 534
+ 775 544
+ 776 20
+ 777 9
s 715
spec 126 779 690
spec 774 778 780
spec 756 715 781
+ 779 1
= 783 778
spec 727 1 690
+ 706 1
= 786 0
* 57 8
* 57 20
* 57 113
* 57 128
s 57
* 792 237
s 792
+ 793 794
+ 791 795
+ 790 796
+ 789 797
+ 788 798
+ 61 799
= 0 720
= 720 0
* 1 8
+ 793 792
+ 791 804
+ 790 805
+ 789 806
+ 803 807
+ 61 808
* 1 113
* 1 128
* 1 237
+ 812 57
+ 811 813
+ 810 814
+ 355 815
+ 788 816
+ 54 817
+ 809 818
+ 808 817
= 820 799
+ 57 1
= 822 57
* 57 237
* 792 362
+ 825 792
+ 824 826
+ 791 827
+ 790 828
+ 355 829
* 1 362
+ 831 57
+ 812 832
+ 811 833
+ 810 834
+ 789 835
+ 830 836
+ 825 794
+ 824 838
+ 791 839
+ 790 840
+ 789 841
= 837 842
+ 61 830
+ 54 836
+ 844 845
+ 61 842
= 846 847
imp 843 848
imp 823 849
* 57 362
* 792 613
+ 852 792
+ 851 853
+ 824 854
+ 791 855
+ 810 856
* 1 613
+ 858 57
+ 831 859
+ 812 860
+ 811 861
+ 790 862
+ 857 863
= 864 8
+ 61 857
+ 54 863
+ 866 867
+ 61 8
= 868 869
imp 865 870
imp 823 871
all 872
= 822 20
* 57 613
* 792 629
+ 876 792
+ 875 877
+ 851 878
+ 824 879
+ 811 880
* 1 629
+ 882 57
+ 858 883
+ 831 884
+ 812 885
+ 791 886
+ 881 887
= 888 8
+ 61 881
+ 54 887
+ 890 891
= 892 372
imp 889 893
imp 874 894
all 895
all 896
* 57 629
* 792 644
+ 899 792
+ 898 900
+ 875 901
+ 851 902
+ 812 903
+ 904 113
= 905 8
+ 61 904
+ 54 113
+ 907 908
= 909 372
imp 906 910
imp 874 911
all 912
all 913
all 914
+ 61 128
+ 916 908
= 917 372
imp 366 918
imp 874 919
all 920
all 921
all 922
all 923
+ 57 237
= 925 20
+ 916 370
= 927 372
imp 366 928
imp 926 929
all 930
all 931
all 932
all 933
all 934
spec 381 57 690
spec 935 1 936
spec 924 808 937
spec 915 817 938
spec 897 57 939
spec 873 799 940
spec 850 0 941
spec 3 57 690
mp 823 942 943
+ 807 816
= 945 798
+ 1 57
= 947 57
+ 829 835
= 949 841
+ 54 829
+ 61 835
+ 951 952
+ 61 841
= 953 954
imp 950 955
imp 948 956
+ 856 862
= 958 8
+ 54 856
+ 61 862
+ 960 961
= 962 869
imp 959 963
imp 948 964
all 965
= 947 20
+ 880 886
= 968 8
+ 54 880
+ 61 886
+ 970 971
= 972 372
imp 969 973
imp 967 974
all 975
all 976
+ 903 113
= 978 8
+ 54 903
+ 61 113
+ 980 981
= 982 372
imp 979 983
imp 967 984
all 985
all 986
all 987
+ 54 128
+ 989 981
= 990 372
imp 366 991
imp 967 992
all 993
all 994
all 995
all 996
+ 1 237
= 998 20
+ 989 370
= 1000 372
imp 366 1001
imp 999 1002
all 1003
all 1004
all 1005
all 1006
all 1007
spec 381 1 690
spec 1008 57 1009
spec 997 807 1010
spec 988 816 1011
spec 977 57 1012
spec 966 798 1013
spec 957 8 1014
spec 6 57 690
mp 948 1015 1016
+ 806 815
= 1018 797
+ 828 834
= 1020 840
+ 61 828
+ 54 834
+ 1022 1023
+ 61 840
= 1024 1025
imp 1021 1026
imp 823 1027
+ 855 861
= 1029 8
+ 61 855
+ 54 861
+ 1031 1032
= 1033 869
imp 1030 1034
imp 823 1035
all 1036
+ 879 885
= 1038 8
+ 61 879
+ 54 885
+ 1040 1041
= 1042 372
imp 1039 1043
imp 874 1044
all 1045
all 1046
+ 902 113
= 1048 8
+ 61 902
+ 1050 908
= 1051 372
imp 1049 1052
imp 874 1053
all 1054
all 1055
all 1056
spec 924 806 937
spec 1057 815 1058
spec 1047 57 1059
spec 1037 797 1060
spec 1028 20 1061
mp 823 1062 943
+ 805 814
= 1064 796
+ 827 833
= 1066 839
+ 61 827
+ 54 833
+ 1068 1069
+ 61 839
= 1070 1071
imp 1067 1072
imp 823 1073
+ 854 860
= 1075 8
+ 61 854
+ 54 860
+ 1077 1078
= 1079 869
imp 1076 1080
imp 823 1081
all 1082
+ 878 884
= 1084 8
+ 61 878
+ 54 884
+ 1086 1087
= 1088 372
imp 1085 1089
imp 874 1090
all 1091
all 1092
+ 901 113
= 1094 8
+ 61 901
+ 1096 908
= 1097 372
imp 1095 1098
imp 874 1099
all 1100
all 1101
all 1102
spec 924 805 937
spec 1103 814 1104
spec 1093 57 1105
spec 1083 796 1106
spec 1074 113 1107
mp 823 1108 943
+ 804 813
= 1110 795
+ 826 832
= 1112 838
+ 61 826
+ 54 832
+ 1114 1115
+ 61 838
= 1116 1117
imp 1113 1118
imp 823 1119
+ 853 859
= 1121 8
+ 61 853
+ 54 859
+ 1123 1124
= 1125 869
imp 1122 1126
imp 823 1127
all 1128
+ 877 883
= 1130 8
+ 61 877
+ 54 883
+ 1132 1133
= 1134 372
imp 1131 1135
imp 874 1136
all 1137
all 1138
+ 900 113
= 1140 8
+ 61 900
+ 1142 908
= 1143 372
imp 1141 1144
imp 874 1145
all 1146
all 1147
all 1148
spec 924 804 937
spec 1149 813 1150
spec 1139 57 1151
spec 1129 795 1152
spec 1120 128 1153
mp 823 1154 943
+ 792 57
= 1156 794
+ 792 1
= 1158 792
* 792 0
+ 1160 792
+ 54 57
+ 1161 1162
+ 1160 794
= 1163 1164
imp 1157 1165
imp 1159 1166
= 1156 8
+ 1160 8
= 1163 1169
imp 1168 1170
imp 1159 1171
all 1172
= 1158 20
= 1163 372
imp 1168 1175
imp 1174 1176
all 1177
all 1178
+ 792 113
= 1180 8
+ 1161 908
= 1182 372
imp 1181 1183
imp 1174 1184
all 1185
all 1186
all 1187
+ 1160 128
+ 1189 908
= 1190 372
imp 366 1191
imp 1174 1192
all 1193
all 1194
all 1195
all 1196
+ 792 237
= 1198 20
+ 1189 370
= 1200 372
imp 366 1201
imp 1199 1202
all 1203
all 1204
all 1205
all 1206
all 1207
spec 381 792 690
spec 1208 1 1209
spec 1197 792 1210
spec 1188 57 1211
spec 1179 792 1212
spec 1173 794 1213
spec 1167 237 1214
spec 3 792 690
mp 1159 1215 1216
= 1156 0
s 1158
= 1219 185
refl 1219
law 1221
subst 1220 1158 792 1216 1222
addS 792 1
law 1224
subst 1218 1219 794 1223 1225
mp 1157 1217 1226
mp 1111 1155 1227
mp 1065 1109 1228
mp 1019 1063 1229
mp 946 1017 1230
mp 821 944 1231
= 9 818
= 777 809
+ 788 830
= 719 1235
= 160 0
+ 1235 0
= 720 1238
imp 1237 1239
imp 1236 1240
= 740 8
= 258 0
= 741 11
imp 1243 1244
imp 1242 1245
all 1246
+ 628 630
+ 630 113
+ 1248 1249
+ 1250 237
= 1251 8
+ 1251 20
= 1253 11
imp 281 1254
imp 1252 1255
all 1256
all 1257
spec 351 777 690
spec 1258 9 1259
spec 1247 809 1260
spec 1241 818 1261
= 719 0
+ 355 806
+ 803 1264
+ 61 1265
+ 812 1
+ 811 1267
+ 810 1268
+ 789 1269
+ 803 1270
+ 54 1271
+ 1266 1272
+ 1265 1271
= 1274 808
+ 810 828
+ 355 1276
+ 831 1
+ 812 1278
+ 811 1279
+ 790 1280
+ 355 1281
+ 1277 1282
= 1283 830
+ 61 1277
+ 54 1282
+ 1285 1286
= 1287 844
imp 1284 1288
imp 823 1289
+ 811 855
+ 810 1291
+ 858 1
+ 831 1293
+ 812 1294
+ 791 1295
+ 810 1296
+ 1292 1297
= 1298 8
+ 61 1292
+ 54 1297
+ 1300 1301
= 1302 869
imp 1299 1303
imp 823 1304
all 1305
+ 812 879
+ 811 1307
+ 882 1
+ 858 1309
+ 831 1310
+ 824 1311
+ 811 1312
+ 1308 1313
= 1314 8
+ 61 1308
+ 54 1313
+ 1316 1317
= 1318 372
imp 1315 1319
imp 874 1320
all 1321
all 1322
+ 831 902
+ 812 1324
+ 1325 113
= 1326 8
+ 61 1325
+ 1328 908
= 1329 372
imp 1327 1330
imp 874 1331
all 1332
all 1333
all 1334
spec 924 1265 937
spec 1335 1271 1336
spec 1323 57 1337
spec 1306 808 1338
spec 1290 0 1339
mp 823 1340 943
+ 1264 1270
= 1342 807
+ 1 1
= 1344 1
+ 1276 1281
= 1346 829
+ 54 1276
+ 54 1281
+ 1348 1349
= 1350 951
imp 1347 1351
imp 1345 1352
+ 1291 1296
= 1354 8
+ 54 1291
+ 54 1296
+ 1356 1357
+ 54 8
= 1358 1359
imp 1355 1360
imp 1345 1361
all 1362
= 1344 20
+ 1307 1312
= 1365 8
+ 54 1307
+ 54 1312
+ 1367 1368
= 1369 372
imp 1366 1370
imp 1364 1371
all 1372
all 1373
+ 1324 113
= 1375 8
+ 54 1324
+ 1377 908
= 1378 372
imp 1376 1379
imp 1364 1380
all 1381
all 1382
all 1383
+ 989 908
= 1385 372
imp 366 1386
imp 1364 1387
all 1388
all 1389
all 1390
all 1391
spec 1008 1 1009
spec 1392 1264 1393
spec 1384 1270 1394
spec 1374 1 1395
spec 1363 807 1396
spec 1353 8 1397
spec 3 1 690
mp 1345 1398 1399
+ 806 1269
= 1401 806
+ 828 1280
= 1403 828
+ 54 828
+ 61 1280
+ 1405 1406
= 1407 1022
imp 1404 1408
imp 948 1409
+ 855 1295
= 1411 8
+ 54 855
+ 61 1295
+ 1413 1414
= 1415 869
imp 1412 1416
imp 948 1417
all 1418
+ 879 1311
= 1420 8
+ 54 879
+ 61 1311
+ 1422 1423
= 1424 372
imp 1421 1425
imp 967 1426
all 1427
all 1428
+ 54 902
+ 1430 981
= 1431 372
imp 1049 1432
imp 967 1433
all 1434
all 1435
all 1436
spec 997 806 1010
spec 1437 1269 1438
spec 1429 57 1439
spec 1419 806 1440
spec 1410 20 1441
mp 948 1442 1016
+ 805 1268
= 1444 805
+ 827 1279
= 1446 827
+ 54 1279
+ 1068 1448
= 1449 1068
imp 1447 1450
imp 823 1451
+ 854 1294
= 1453 8
+ 54 1294
+ 1077 1455
= 1456 869
imp 1454 1457
imp 823 1458
all 1459
+ 878 1310
= 1461 8
+ 54 1310
+ 1086 1463
= 1464 372
imp 1462 1465
imp 874 1466
all 1467
all 1468
spec 1103 1268 1104
spec 1469 57 1470
spec 1460 805 1471
spec 1452 113 1472
mp 823 1473 943
+ 804 1267
= 1475 804
+ 826 1278
= 1477 826
+ 54 1278
+ 1114 1479
= 1480 1114
imp 1478 1481
imp 823 1482
+ 853 1293
= 1484 8
+ 54 1293
+ 1123 1486
= 1487 869
imp 1485 1488
imp 823 1489
all 1490
+ 877 1309
= 1492 8
+ 54 1309
+ 1132 1494
= 1495 372
imp 1493 1496
imp 874 1497
all 1498
all 1499
spec 1149 1267 1150
spec 1500 57 1501
spec 1491 804 1502
spec 1483 128 1503
mp 823 1504 943
+ 54 1
+ 1161 1506
= 1507 1161
imp 1159 1508
imp 1159 1509
= 1158 8
= 1507 1169
imp 1511 1512
imp 1159 1513
all 1514
= 1507 372
imp 1511 1516
imp 1174 1517
all 1518
all 1519
spec 1188 1 1211
spec 1520 792 1521
spec 1515 792 1522
spec 1510 237 1523
mp 1159 1524 1216
mp 1159 1525 1216
mp 1476 1505 1526
mp 1445 1474 1527
mp 1402 1443 1528
mp 1343 1400 1529
mp 1275 1341 1530
= 20 1272
= 776 1266
+ 788 1277
= 718 1534
+ 1534 0
= 719 1536
imp 607 1537
imp 1535 1538
= 739 8
= 740 11
imp 621 1541
imp 1540 1542
all 1543
= 1250 8
+ 1250 20
= 1546 11
imp 281 1547
imp 1545 1548
all 1549
all 1550
spec 351 776 690
spec 1551 20 1552
spec 1544 1266 1553
spec 1539 1272 1554
= 718 0
+ 824 57
+ 791 1557
+ 790 1558
+ 355 1559
+ 803 1560
+ 54 1561
+ 811 1557
+ 810 1563
+ 355 1564
+ 803 1565
+ 61 1566
+ 1562 1567
+ 1561 1566
= 1569 1265
+ 851 57
+ 824 1571
+ 791 1572
+ 810 1573
+ 355 1574
+ 812 1571
+ 811 1576
+ 810 1577
+ 355 1578
+ 1575 1579
= 1580 1277
+ 54 1575
+ 61 1579
+ 1582 1583
= 1584 1285
imp 1581 1585
imp 948 1586
+ 875 57
+ 851 1588
+ 824 1589
+ 811 1590
+ 810 1591
+ 831 1588
+ 812 1593
+ 811 1594
+ 810 1595
+ 1592 1596
= 1597 8
+ 54 1592
+ 61 1596
+ 1599 1600
= 1601 869
imp 1598 1602
imp 948 1603
all 1604
+ 898 57
+ 875 1606
+ 851 1607
+ 812 1608
+ 811 1609
+ 858 1606
+ 831 1611
+ 812 1612
+ 811 1613
+ 1610 1614
= 1615 8
+ 54 1610
+ 61 1614
+ 1617 1618
= 1619 372
imp 1616 1620
imp 967 1621
all 1622
all 1623
* 57 644
+ 1625 57
+ 898 1626
+ 875 1627
+ 831 1628
+ 812 1629
+ 1630 113
= 1631 8
+ 54 1630
+ 1633 981
= 1634 372
imp 1632 1635
imp 967 1636
all 1637
all 1638
all 1639
spec 997 1561 1010
spec 1640 1566 1641
spec 1624 57 1642
spec 1605 1265 1643
spec 1587 0 1644
mp 948 1645 1016
+ 1560 1565
= 1647 1264
+ 1574 1578
= 1649 1276
+ 54 1574
+ 54 1578
+ 1651 1652
= 1653 1348
imp 1650 1654
imp 1345 1655
+ 1591 1595
= 1657 8
+ 54 1591
+ 54 1595
+ 1659 1660
= 1661 1359
imp 1658 1662
imp 1345 1663
all 1664
+ 1609 1613
= 1666 8
+ 54 1609
+ 54 1613
+ 1668 1669
= 1670 372
imp 1667 1671
imp 1364 1672
all 1673
all 1674
+ 1629 113
= 1676 8
+ 54 1629
+ 1678 908
= 1679 372
imp 1677 1680
imp 1364 1681
all 1682
all 1683
all 1684
spec 1392 1560 1393
spec 1685 1565 1686
spec 1675 1 1687
spec 1665 1264 1688
spec 1656 8 1689
mp 1345 1690 1399
+ 1559 1564
= 1692 806
+ 1573 1577
= 1694 828
+ 54 1573
+ 54 1577
+ 1696 1697
= 1698 1405
imp 1695 1699
imp 1345 1700
+ 1590 1594
= 1702 8
+ 54 1590
+ 54 1594
+ 1704 1705
= 1706 1359
imp 1703 1707
imp 1345 1708
all 1709
+ 1608 1612
= 1711 8
+ 54 1608
+ 54 1612
+ 1713 1714
= 1715 372
imp 1712 1716
imp 1364 1717
all 1718
all 1719
+ 1628 113
= 1721 8
+ 54 1628
+ 1723 908
= 1724 372
imp 1722 1725
imp 1364 1726
all 1727
all 1728
all 1729
spec 1392 1559 1393
spec 1730 1564 1731
spec 1720 1 1732
spec 1710 806 1733
spec 1701 20 1734
mp 1345 1735 1399
+ 1558 1563
= 1737 805
+ 1572 1576
= 1739 827
+ 61 1572
+ 54 1576
+ 1741 1742
= 1743 1068
imp 1740 1744
imp 823 1745
+ 1589 1593
= 1747 8
+ 61 1589
+ 54 1593
+ 1749 1750
= 1751 869
imp 1748 1752
imp 823 1753
all 1754
+ 1607 1611
= 1756 8
+ 61 1607
+ 54 1611
+ 1758 1759
= 1760 372
imp 1757 1761
imp 874 1762
all 1763
all 1764
+ 1627 113
= 1766 8
+ 61 1627
+ 1768 908
= 1769 372
imp 1767 1770
imp 874 1771
all 1772
all 1773
all 1774
spec 924 1558 937
spec 1775 1563 1776
spec 1765 57 1777
spec 1755 805 1778
spec 1746 113 1779
mp 823 1780 943
+ 1557 1557
= 1782 804
+ 1571 1571
= 1784 826
+ 61 1571
+ 54 1571
+ 1786 1787
= 1788 1114
imp 1785 1789
imp 823 1790
+ 1588 1588
= 1792 8
+ 61 1588
+ 54 1588
+ 1794 1795
= 1796 869
imp 1793 1797
imp 823 1798
all 1799
+ 1606 1606
= 1801 8
+ 61 1606
+ 54 1606
+ 1803 1804
= 1805 372
imp 1802 1806
imp 874 1807
all 1808
all 1809
+ 1626 113
= 1811 8
+ 61 1626
+ 1813 908
= 1814 372
imp 1812 1815
imp 874 1816
all 1817
all 1818
all 1819
spec 924 1557 937
spec 1820 1557 1821
spec 1810 57 1822
spec 1800 804 1823
spec 1791 128 1824
mp 823 1825 943
+ 57 57
= 1827 792
+ 61 57
+ 1829 1829
= 1830 1161
imp 1828 1831
imp 1828 1832
= 1827 8
= 1830 1169
imp 1834 1835
imp 1828 1836
all 1837
= 1827 20
= 1830 372
imp 1834 1840
imp 1839 1841
all 1842
all 1843
+ 57 113
= 1845 8
+ 1829 981
= 1847 372
imp 1846 1848
imp 1839 1849
all 1850
all 1851
all 1852
+ 916 981
= 1854 372
imp 366 1855
imp 1839 1856
all 1857
all 1858
all 1859
all 1860
spec 935 57 936
spec 1861 57 1862
spec 1853 57 1863
spec 1844 792 1864
spec 1838 792 1865
spec 1833 237 1866
= 1827 0
s 822
= 1869 185
refl 1869
law 1871
subst 1870 822 57 943 1872
addS 57 1
law 1874
subst 1868 1869 792 1873 1875
mp 1828 1867 1876
mp 1828 1877 1876
mp 1783 1826 1878
mp 1738 1781 1879
mp 1693 1736 1880
mp 1648 1691 1881
mp 1570 1646 1882
= 544 1567
= 775 1562
+ 803 1575
= 717 1886
= 616 0
+ 1886 0
= 718 1889
imp 1888 1890
imp 1887 1891
= 737 8
= 738 0
= 739 11
imp 1894 1895
imp 1893 1896
all 1897
= 1248 8
+ 1248 20
= 1900 11
imp 281 1901
imp 1899 1902
all 1903
all 1904
spec 351 775 690
spec 1905 544 1906
spec 1898 1562 1907
spec 1892 1567 1908
= 717 0
+ 791 1267
+ 790 1911
+ 355 1912
+ 803 1913
+ 54 1914
+ 54 1566
+ 1915 1916
+ 1914 1566
= 1918 1561
+ 824 1278
+ 791 1920
+ 810 1921
+ 355 1922
+ 1923 1579
= 1924 1575
+ 54 1923
+ 54 1579
+ 1926 1927
= 1928 1582
imp 1925 1929
imp 1345 1930
+ 851 1293
+ 824 1932
+ 811 1933
+ 810 1934
+ 1935 1596
= 1936 8
+ 54 1935
+ 54 1596
+ 1938 1939
= 1940 1359
imp 1937 1941
imp 1345 1942
all 1943
+ 875 1309
+ 851 1945
+ 812 1946
+ 811 1947
+ 1948 1614
= 1949 8
+ 54 1948
+ 54 1614
+ 1951 1952
= 1953 372
imp 1950 1954
imp 1364 1955
all 1956
all 1957
* 1 644
+ 1959 1
+ 898 1960
+ 875 1961
+ 831 1962
+ 812 1963
+ 1964 113
= 1965 8
+ 54 1964
+ 1967 908
= 1968 372
imp 1966 1969
imp 1364 1970
all 1971
all 1972
all 1973
spec 1392 1914 1393
spec 1974 1566 1975
spec 1958 1 1976
spec 1944 1561 1977
spec 1931 0 1978
mp 1345 1979 1399
+ 1913 1565
= 1981 1560
+ 1922 1578
= 1983 1574
+ 54 1922
+ 1985 1652
= 1986 1651
imp 1984 1987
imp 1345 1988
+ 1934 1595
= 1990 8
+ 54 1934
+ 1992 1660
= 1993 1359
imp 1991 1994
imp 1345 1995
all 1996
+ 1947 1613
= 1998 8
+ 54 1947
+ 2000 1669
= 2001 372
imp 1999 2002
imp 1364 2003
all 2004
all 2005
+ 1963 113
= 2007 8
+ 54 1963
+ 2009 908
= 2010 372
imp 2008 2011
imp 1364 2012
all 2013
all 2014
all 2015
spec 1392 1913 1393
spec 2016 1565 2017
spec 2006 1 2018
spec 1997 1560 2019
spec 1989 8 2020
mp 1345 2021 1399
+ 1912 1564
= 2023 1559
+ 1921 1577
= 2025 1573
+ 54 1921
+ 2027 1697
= 2028 1696
imp 2026 2029
imp 1345 2030
+ 1933 1594
= 2032 8
+ 54 1933
+ 2034 1705
= 2035 1359
imp 2033 2036
imp 1345 2037
all 2038
+ 1946 1612
= 2040 8
+ 54 1946
+ 2042 1714
= 2043 372
imp 2041 2044
imp 1364 2045
all 2046
all 2047
+ 1962 113
= 2049 8
+ 54 1962
+ 2051 908
= 2052 372
imp 2050 2053
imp 1364 2054
all 2055
all 2056
all 2057
spec 1392 1912 1393
spec 2058 1564 2059
spec 2048 1 2060
spec 2039 1559 2061
spec 2031 20 2062
mp 1345 2063 1399
+ 1911 1563
= 2065 1558
+ 1920 1576
= 2067 1572
+ 61 1920
+ 2069 1742
= 2070 1741
imp 2068 2071
imp 823 2072
+ 1932 1593
= 2074 8
+ 61 1932
+ 2076 1750
= 2077 869
imp 2075 2078
imp 823 2079
all 2080
+ 1945 1611
= 2082 8
+ 61 1945
+ 2084 1759
= 2085 372
imp 2083 2086
imp 874 2087
all 2088
all 2089
+ 1961 113
= 2091 8
+ 61 1961
+ 2093 908
= 2094 372
imp 2092 2095
imp 874 2096
all 2097
all 2098
all 2099
spec 924 1911 937
spec 2100 1563 2101
spec 2090 57 2102
spec 2081 1558 2103
spec 2073 113 2104
mp 823 2105 943
+ 1267 1557
= 2107 1557
+ 1278 1571
= 2109 1571
+ 61 1278
+ 2111 1787
= 2112 1786
imp 2110 2113
imp 823 2114
+ 1293 1588
= 2116 8
+ 61 1293
+ 2118 1795
= 2119 869
imp 2117 2120
imp 823 2121
all 2122
+ 1309 1606
= 2124 8
+ 61 1309
+ 2126 1804
= 2127 372
imp 2125 2128
imp 874 2129
all 2130
all 2131
+ 1960 113
= 2133 8
+ 61 1960
+ 2135 908
= 2136 372
imp 2134 2137
imp 874 2138
all 2139
all 2140
all 2141
spec 924 1267 937
spec 2142 1557 2143
spec 2132 57 2144
spec 2123 1557 2145
spec 2115 128 2146
mp 823 2147 943
+ 1506 1829
= 2149 1829
imp 948 2150
imp 948 2151
= 947 8
= 2149 869
imp 2153 2154
imp 948 2155
all 2156
= 2149 372
imp 2153 2158
imp 967 2159
all 2160
all 2161
+ 1 113
= 2163 8
+ 1506 981
= 2165 372
imp 2164 2166
imp 967 2167
all 2168
all 2169
all 2170
spec 997 1 1010
spec 2171 57 2172
spec 2162 57 2173
spec 2157 57 2174
spec 2152 237 2175
mp 948 2176 1016
mp 948 2177 1016
mp 2108 2148 2178
mp 2066 2106 2179
mp 2024 2064 2180
mp 1982 2022 2181
mp 1919 1980 2182
= 534 1916
= 365 1915
+ 803 1923
= 603 2186
= 519 0
+ 2186 0
= 717 2189
imp 2188 2190
imp 2187 2191
= 363 8
= 614 0
= 737 11
imp 2194 2195
imp 2193 2196
all 2197
= 628 8
+ 628 20
= 2200 11
imp 281 2201
imp 2199 2202
all 2203
all 2204
spec 351 365 690
spec 2205 534 2206
spec 2198 1915 2207
spec 2192 1916 2208
= 603 0
+ 810 1911
+ 355 2211
+ 803 2212
+ 54 2213
+ 790 1268
+ 355 2215
+ 803 2216
+ 54 2217
+ 2214 2218
+ 2213 2217
= 2220 1914
+ 811 1920
+ 810 2222
+ 355 2223
+ 791 1279
+ 810 2225
+ 355 2226
+ 2224 2227
= 2228 1923
+ 54 2224
+ 54 2227
+ 2230 2231
= 2232 1926
imp 2229 2233
imp 1345 2234
+ 812 1932
+ 811 2236
+ 810 2237
+ 824 1294
+ 811 2239
+ 810 2240
+ 2238 2241
= 2242 8
+ 54 2238
+ 54 2241
+ 2244 2245
= 2246 1359
imp 2243 2247
imp 1345 2248
all 2249
+ 831 1945
+ 812 2251
+ 811 2252
+ 851 1310
+ 812 2254
+ 811 2255
+ 2253 2256
= 2257 8
+ 54 2253
+ 54 2256
+ 2259 2260
= 2261 372
imp 2258 2262
imp 1364 2263
all 2264
all 2265
+ 858 1961
+ 831 2267
+ 812 2268
+ 2269 113
= 2270 8
+ 54 2269
+ 2272 908
= 2273 372
imp 2271 2274
imp 1364 2275
all 2276
all 2277
all 2278
spec 1392 2213 1393
spec 2279 2217 2280
spec 2266 1 2281
spec 2250 1914 2282
spec 2235 0 2283
mp 1345 2284 1399
+ 2212 2216
= 2286 1913
+ 2223 2226
= 2288 1922
+ 54 2223
+ 54 2226
+ 2290 2291
= 2292 1985
imp 2289 2293
imp 1345 2294
+ 2237 2240
= 2296 8
+ 54 2237
+ 54 2240
+ 2298 2299
= 2300 1359
imp 2297 2301
imp 1345 2302
all 2303
+ 2252 2255
= 2305 8
+ 54 2252
+ 54 2255
+ 2307 2308
= 2309 372
imp 2306 2310
imp 1364 2311
all 2312
all 2313
+ 2268 113
= 2315 8
+ 54 2268
+ 2317 908
= 2318 372
imp 2316 2319
imp 1364 2320
all 2321
all 2322
all 2323
spec 1392 2212 1393
spec 2324 2216 2325
spec 2314 1 2326
spec 2304 1913 2327
spec 2295 8 2328
mp 1345 2329 1399
+ 2211 2215
= 2331 1912
+ 2222 2225
= 2333 1921
+ 54 2222
+ 54 2225
+ 2335 2336
= 2337 2027
imp 2334 2338
imp 1345 2339
+ 2236 2239
= 2341 8
+ 54 2236
+ 54 2239
+ 2343 2344
= 2345 1359
imp 2342 2346
imp 1345 2347
all 2348
+ 2251 2254
= 2350 8
+ 54 2251
+ 54 2254
+ 2352 2353
= 2354 372
imp 2351 2355
imp 1364 2356
all 2357
all 2358
+ 2267 113
= 2360 8
+ 54 2267
+ 2362 908
= 2363 372
imp 2361 2364
imp 1364 2365
all 2366
all 2367
all 2368
spec 1392 2211 1393
spec 2369 2215 2370
spec 2359 1 2371
spec 2349 1912 2372
spec 2340 20 2373
mp 1345 2374 1399
+ 1911 1268
= 2376 1911
+ 1920 1279
= 2378 1920
+ 54 1920
+ 61 1279
+ 2380 2381
= 2382 2069
imp 2379 2383
imp 948 2384
+ 1932 1294
= 2386 8
+ 54 1932
+ 61 1294
+ 2388 2389
= 2390 869
imp 2387 2391
imp 948 2392
all 2393
+ 1945 1310
= 2395 8
+ 54 1945
+ 61 1310
+ 2397 2398
= 2399 372
imp 2396 2400
imp 967 2401
all 2402
all 2403
+ 54 1961
+ 2405 981
= 2406 372
imp 2092 2407
imp 967 2408
all 2409
all 2410
all 2411
spec 997 1911 1010
spec 2412 1268 2413
spec 2404 57 2414
spec 2394 1911 2415
spec 2385 113 2416
mp 948 2417 1016
+ 1267 1267
= 2419 1267
+ 1278 1278
= 2421 1278
+ 2111 1479
= 2423 2111
imp 2422 2424
imp 823 2425
+ 1293 1293
= 2427 8
+ 2118 1486
= 2429 869
imp 2428 2430
imp 823 2431
all 2432
+ 1309 1309
= 2434 8
+ 2126 1494
= 2436 372
imp 2435 2437
imp 874 2438
all 2439
all 2440
spec 2142 1267 2143
spec 2441 57 2442
spec 2433 1267 2443
spec 2426 128 2444
mp 823 2445 943
+ 1506 1506
= 2447 1506
imp 1345 2448
imp 1345 2449
= 1344 8
= 2447 1359
imp 2451 2452
imp 1345 2453
all 2454
= 2447 372
imp 2451 2456
imp 1364 2457
all 2458
all 2459
+ 1506 908
= 2461 372
imp 2164 2462
imp 1364 2463
all 2464
all 2465
all 2466
spec 1392 1 1393
spec 2467 1 2468
spec 2460 1 2469
spec 2455 1 2470
spec 2450 237 2471
mp 1345 2472 1399
mp 1345 2473 1399
mp 2420 2446 2474
mp 2377 2418 2475
mp 2332 2375 2476
mp 2287 2330 2477
mp 2221 2285 2478
= 113 2218
= 128 2214
+ 803 2224
= 237 2482
+ 2482 0
= 603 2484
imp 621 2485
imp 2483 2486
= 362 8
= 237 0
= 363 11
imp 2489 2490
imp 2488 2491
all 2492
= 613 8
+ 613 20
= 2495 11
imp 281 2496
imp 2494 2497
all 2498
all 2499
spec 351 128 690
spec 2500 113 2501
spec 2493 2214 2502
spec 2487 2218 2503
= 0 2482
= 2482 0
+ 1 128
spec 6 128 690
+ 1 2213
+ 1 2224
= 2510 5
= 2224 0
+ 1 2212
+ 1 2223
= 2514 5
= 2223 0
+ 1 2211
+ 1 2222
= 2518 5
= 2222 0
+ 1 1911
+ 1 1920
= 2522 5
= 1920 0
+ 128 1
add0 128
law 2526
+ 128 1267
+ 237 1278
= 2529 529
= 1278 0
add0 1
law 2532
= 1278 2
spec 55 237 690
refl 1267
law 2536
subst 2534 812 1 2535 2537
subst 2531 1344 1 2533 2538
refl 2528
law 2540
subst 2530 1267 1 2539 2541
+ 0 1278
= 1920 2543
spec 62 128 690
refl 1911
law 2546
subst 2544 791 128 2545 2547
subst 2524 2528 2525 2542 2548
subst 2524 2525 128 2527 2549
refl 2521
law 2551
subst 2523 1911 128 2550 2552
+ 0 1920
= 2222 2554
spec 55 113 690
refl 2211
law 2557
subst 2555 810 1 2556 2558
subst 2520 2521 2507 2553 2559
subst 2520 2507 128 2508 2560
refl 2517
law 2562
subst 2519 2211 128 2561 2563
+ 0 2222
= 2223 2565
spec 55 20 690
refl 2212
law 2568
subst 2566 355 1 2567 2569
subst 2516 2517 2507 2564 2570
subst 2516 2507 128 2508 2571
refl 2513
law 2573
subst 2515 2212 128 2572 2574
+ 0 2223
= 2224 2576
spec 55 8 690
refl 2213
law 2579
subst 2577 803 1 2578 2580
subst 2512 2513 2507 2575 2581
subst 2512 2507 128 2508 2582
refl 2509
law 2584
subst 2511 2213 128 2583 2585
+ 0 2224
= 2482 2587
spec 55 0 690
refl 2214
law 2590
subst 2588 54 1 2589 2591
subst 2506 2509 2507 2586 2592
subst 2506 2507 128 2508 2593
subst 2505 2214 128 2594 2591
mp 2481 2504 2595
+ 803 2227
= 0 2597
= 2597 0
spec 6 113 690
+ 1 2217
+ 1 2227
= 2602 5
= 2227 0
+ 1 2216
+ 1 2226
= 2606 5
= 2226 0
+ 1 2215
+ 1 2225
= 2610 5
= 2225 0
+ 113 1
add0 113
law 2614
+ 113 1268
+ 128 1279
= 2617 129
= 1279 0
+ 1 1267
+ 1 1278
= 2621 5
refl 2620
law 2623
subst 2622 1267 1 2539 2624
= 1279 2543
spec 55 128 690
refl 1268
law 2628
subst 2626 811 1 2627 2629
subst 2619 2620 1344 2625 2630
subst 2619 1344 1 2533 2631
refl 2616
law 2633
subst 2618 1268 1 2632 2634
+ 0 1279
= 2225 2636
spec 62 113 690
refl 2215
law 2639
subst 2637 790 113 2638 2640
subst 2612 2616 2613 2635 2641
subst 2612 2613 113 2615 2642
refl 2609
law 2644
subst 2611 2215 113 2643 2645
+ 0 2225
= 2226 2647
refl 2216
law 2649
subst 2648 355 1 2567 2650
subst 2608 2609 2163 2646 2651
subst 2608 2163 113 2600 2652
refl 2605
law 2654
subst 2607 2216 113 2653 2655
+ 0 2226
= 2227 2657
refl 2217
law 2659
subst 2658 803 1 2578 2660
subst 2604 2605 2163 2656 2661
subst 2604 2163 113 2600 2662
refl 2601
law 2664
subst 2603 2217 113 2663 2665
+ 0 2227
= 2597 2667
refl 2218
law 2669
subst 2668 54 1 2589 2670
subst 2599 2601 2163 2666 2671
subst 2599 2163 113 2600 2672
subst 2598 2218 113 2673 2670
mp 2480 2596 2674
subst 2210 2219 1915 2479 2675
mp 2185 2209 2676
+ 824 1
+ 811 2678
+ 810 2679
+ 355 2680
+ 803 2681
+ 54 2682
+ 803 816
+ 54 2684
+ 2683 2685
+ 2682 2684
= 2687 1566
+ 851 1
+ 812 2689
+ 811 2690
+ 810 2691
+ 355 2692
+ 355 835
+ 2693 2694
= 2695 1579
+ 54 2693
+ 54 2694
+ 2697 2698
= 2699 1927
imp 2696 2700
imp 1345 2701
+ 875 1
+ 831 2703
+ 812 2704
+ 811 2705
+ 810 2706
+ 810 862
+ 2707 2708
= 2709 8
+ 54 2707
+ 54 2708
+ 2711 2712
= 2713 1359
imp 2710 2714
imp 1345 2715
all 2716
+ 898 1
+ 858 2718
+ 831 2719
+ 812 2720
+ 811 2721
+ 811 886
+ 2722 2723
= 2724 8
+ 54 2722
+ 54 2723
+ 2726 2727
= 2728 372
imp 2725 2729
imp 1364 2730
all 2731
all 2732
+ 1625 1
+ 882 2734
+ 858 2735
+ 831 2736
+ 812 2737
+ 2738 113
= 2739 8
+ 54 2738
+ 2741 908
= 2742 372
imp 2740 2743
imp 1364 2744
all 2745
all 2746
all 2747
spec 1392 2682 1393
spec 2748 2684 2749
spec 2733 1 2750
spec 2717 1566 2751
spec 2702 0 2752
mp 1345 2753 1399
+ 2681 816
= 2755 1565
+ 2692 835
= 2757 1578
+ 54 2692
+ 54 835
+ 2759 2760
= 2761 1652
imp 2758 2762
imp 1345 2763
+ 2706 862
= 2765 8
+ 54 2706
+ 54 862
+ 2767 2768
= 2769 1359
imp 2766 2770
imp 1345 2771
all 2772
+ 2721 886
= 2774 8
+ 54 2721
+ 54 886
+ 2776 2777
= 2778 372
imp 2775 2779
imp 1364 2780
all 2781
all 2782
+ 2737 113
= 2784 8
+ 54 2737
+ 2786 908
= 2787 372
imp 2785 2788
imp 1364 2789
all 2790
all 2791
all 2792
spec 1392 2681 1393
spec 2793 816 2794
spec 2783 1 2795
spec 2773 1565 2796
spec 2764 8 2797
mp 1345 2798 1399
+ 2680 815
= 2800 1564
+ 2691 834
= 2802 1577
+ 54 2691
+ 2804 1023
= 2805 1697
imp 2803 2806
imp 1345 2807
+ 2705 861
= 2809 8
+ 54 2705
+ 2811 1032
= 2812 1359
imp 2810 2813
imp 1345 2814
all 2815
+ 2720 885
= 2817 8
+ 54 2720
+ 2819 1041
= 2820 372
imp 2818 2821
imp 1364 2822
all 2823
all 2824
+ 2736 113
= 2826 8
+ 54 2736
+ 2828 908
= 2829 372
imp 2827 2830
imp 1364 2831
all 2832
all 2833
all 2834
spec 1392 2680 1393
spec 2835 815 2836
spec 2825 1 2837
spec 2816 1564 2838
spec 2808 20 2839
mp 1345 2840 1399
+ 2679 814
= 2842 1563
+ 2690 833
= 2844 1576
+ 54 2690
+ 2846 1069
= 2847 1742
imp 2845 2848
imp 1345 2849
+ 2704 860
= 2851 8
+ 54 2704
+ 2853 1078
= 2854 1359
imp 2852 2855
imp 1345 2856
all 2857
+ 2719 884
= 2859 8
+ 54 2719
+ 2861 1087
= 2862 372
imp 2860 2863
imp 1364 2864
all 2865
all 2866
+ 2735 113
= 2868 8
+ 54 2735
+ 2870 908
= 2871 372
imp 2869 2872
imp 1364 2873
all 2874
all 2875
all 2876
spec 1392 2679 1393
spec 2877 814 2878
spec 2867 1 2879
spec 2858 1563 2880
spec 2850 113 2881
mp 1345 2882 1399
+ 2678 813
= 2884 1557
+ 2689 832
= 2886 1571
+ 54 2689
+ 2888 1115
= 2889 1787
imp 2887 2890
imp 1345 2891
+ 2703 859
= 2893 8
+ 54 2703
+ 2895 1124
= 2896 1359
imp 2894 2897
imp 1345 2898
all 2899
+ 2718 883
= 2901 8
+ 54 2718
+ 2903 1133
= 2904 372
imp 2902 2905
imp 1364 2906
all 2907
all 2908
+ 2734 113
= 2910 8
+ 54 2734
+ 2912 908
= 2913 372
imp 2911 2914
imp 1364 2915
all 2916
all 2917
all 2918
spec 1392 2678 1393
spec 2919 813 2920
spec 2909 1 2921
spec 2900 1557 2922
spec 2892 128 2923
mp 1345 2924 1399
+ 61 1
+ 2926 1162
= 2927 1829
imp 948 2928
imp 823 2929
= 2927 869
imp 2153 2931
imp 823 2932
all 2933
= 2927 372
imp 2153 2935
imp 874 2936
all 2937
all 2938
+ 2926 908
= 2940 372
imp 2164 2941
imp 874 2942
all 2943
all 2944
all 2945
spec 924 1 937
spec 2946 57 2947
spec 2939 57 2948
spec 2934 57 2949
spec 2930 237 2950
mp 823 2951 943
mp 948 2952 1016
mp 2885 2925 2953
mp 2843 2883 2954
mp 2801 2841 2955
mp 2756 2799 2956
mp 2688 2754 2957
= 57 2685
= 237 2683
+ 803 2693
= 362 2961
= 57 0
+ 2961 0
= 519 2964
imp 2963 2965
imp 2962 2966
= 614 11
imp 2963 2968
imp 2494 2969
all 2970
= 629 8
+ 629 20
= 2973 11
imp 281 2974
imp 2972 2975
all 2976
all 2977
spec 351 237 690
spec 2978 57 2979
spec 2971 2683 2980
spec 2967 2685 2981
= 0 2961
= 2961 0
spec 6 237 690
+ 1 2682
+ 1 2693
= 2987 5
= 2693 0
+ 1 2681
+ 1 2692
= 2991 5
= 2692 0
+ 1 2680
+ 1 2691
= 2995 5
= 2691 0
+ 1 2679
+ 1 2690
= 2999 5
= 2690 0
+ 1 2678
+ 1 2689
= 3003 5
= 2689 0
+ 237 1
add0 237
law 3007
= 2689 2
spec 62 237 690
refl 2678
law 3011
subst 3009 824 237 3010 3012
subst 3005 3006 237 3008 3013
refl 3002
law 3015
subst 3004 2678 237 3014 3016
+ 0 2689
= 2690 3018
refl 2679
law 3020
subst 3019 811 1 2627 3021
subst 3001 3002 998 3017 3022
subst 3001 998 237 2985 3023
refl 2998
law 3025
subst 3000 2679 237 3024 3026
+ 0 2690
= 2691 3028
refl 2680
law 3030
subst 3029 810 1 2556 3031
subst 2997 2998 998 3027 3032
subst 2997 998 237 2985 3033
refl 2994
law 3035
subst 2996 2680 237 3034 3036
+ 0 2691
= 2692 3038
refl 2681
law 3040
subst 3039 355 1 2567 3041
subst 2993 2994 998 3037 3042
subst 2993 998 237 2985 3043
refl 2990
law 3045
subst 2992 2681 237 3044 3046
+ 0 2692
= 2693 3048
refl 2682
law 3050
subst 3049 803 1 2578 3051
subst 2989 2990 998 3047 3052
subst 2989 998 237 2985 3053
refl 2986
law 3055
subst 2988 2682 237 3054 3056
+ 0 2693
= 2961 3058
refl 2683
law 3060
subst 3059 54 1 2589 3061
subst 2984 2986 998 3057 3062
subst 2984 998 237 2985 3063
subst 2983 2683 237 3064 3061
mp 2960 2982 3065
= 57 2684
+ 803 0
= 57 3068
imp 2963 3069
spec 360 0 690
spec 359 57 3071
spec 3070 2684 3072
= 57 816
= 57 356
imp 2963 3075
+ 810 0
= 8 3077
imp 105 3078
all 3079
spec 360 8 690
spec 3080 57 3081
spec 3076 816 3082
= 57 815
= 57 3077
imp 2963 3085
+ 811 0
= 8 3087
imp 105 3088
all 3089
spec 360 20 690
spec 3090 57 3091
spec 3086 815 3092
= 57 814
= 57 3087
imp 2963 3095
+ 812 0
= 8 3097
imp 105 3098
all 3099
spec 360 113 690
spec 3100 57 3101
spec 3096 814 3102
= 57 813
= 57 3097
imp 2963 3105
+ 831 0
= 8 3107
imp 105 3108
all 3109
spec 360 128 690
spec 3110 57 3111
spec 3106 813 3112
= 57 57
= 57 3107
imp 2963 3115
+ 858 0
= 8 3117
imp 105 3118
all 3119
spec 360 237 690
spec 3120 57 3121
spec 3116 57 3122
refl 57
law 3124
mp 3114 3123 3125
mp 3104 3113 3126
mp 3094 3103 3127
mp 3084 3093 3128
mp 3074 3083 3129
mp 3067 3073 3130
mp 2959 3066 3131
subst 2188 2686 1916 2958 3132
mp 2184 2677 3133
subst 1910 1917 1562 2183 3134
mp 1885 1909 3135
+ 355 1269
+ 803 3137
+ 61 3138
+ 1916 3139
+ 1566 3138
= 3141 1566
+ 810 1280
+ 355 3143
+ 1579 3144
= 3145 1579
+ 61 3144
+ 1927 3147
= 3148 1583
imp 3146 3149
imp 948 3150
+ 811 1295
+ 810 3152
+ 1596 3153
= 3154 8
+ 61 3153
+ 1939 3156
= 3157 869
imp 3155 3158
imp 948 3159
all 3160
+ 812 1311
+ 811 3162
+ 1614 3163
= 3164 8
+ 61 3163
+ 1952 3166
= 3167 372
imp 3165 3168
imp 967 3169
all 3170
all 3171
+ 882 1626
+ 858 3173
+ 831 3174
+ 812 3175
+ 3176 113
= 3177 8
+ 54 3176
+ 3179 981
= 3180 372
imp 3178 3181
imp 967 3182
all 3183
all 3184
all 3185
spec 997 1566 1010
spec 3186 3138 3187
spec 3172 57 3188
spec 3161 1566 3189
spec 3151 0 3190
mp 948 3191 1016
+ 1565 3137
= 3193 1565
+ 1578 3143
= 3195 1578
+ 54 3143
+ 1652 3197
= 3198 1652
imp 3196 3199
imp 1345 3200
+ 1595 3152
= 3202 8
+ 54 3152
+ 1660 3204
= 3205 1359
imp 3203 3206
imp 1345 3207
all 3208
+ 1613 3162
= 3210 8
+ 54 3162
+ 1669 3212
= 3213 372
imp 3211 3214
imp 1364 3215
all 3216
all 3217
+ 3175 113
= 3219 8
+ 54 3175
+ 3221 908
= 3222 372
imp 3220 3223
imp 1364 3224
all 3225
all 3226
all 3227
spec 1392 1565 1393
spec 3228 3137 3229
spec 3218 1 3230
spec 3209 1565 3231
spec 3201 8 3232
mp 1345 3233 1399
+ 1564 1269
= 3235 1564
+ 1577 1280
= 3237 1577
+ 54 1280
+ 1697 3239
= 3240 1697
imp 3238 3241
imp 1345 3242
+ 1594 1295
= 3244 8
+ 54 1295
+ 1705 3246
= 3247 1359
imp 3245 3248
imp 1345 3249
all 3250
+ 1612 1311
= 3252 8
+ 54 1311
+ 1714 3254
= 3255 372
imp 3253 3256
imp 1364 3257
all 3258
all 3259
+ 3174 113
= 3261 8
+ 54 3174
+ 3263 908
= 3264 372
imp 3262 3265
imp 1364 3266
all 3267
all 3268
all 3269
spec 1392 1564 1393
spec 3270 1269 3271
spec 3260 1 3272
spec 3251 1564 3273
spec 3243 20 3274
mp 1345 3275 1399
+ 1563 1268
= 3277 1563
+ 1576 1279
= 3279 1576
+ 1742 1448
= 3281 1742
imp 3280 3282
imp 1345 3283
+ 1593 1294
= 3285 8
+ 1750 1455
= 3287 1359
imp 3286 3288
imp 1345 3289
all 3290
+ 1611 1310
= 3292 8
+ 1759 1463
= 3294 372
imp 3293 3295
imp 1364 3296
all 3297
all 3298
+ 3173 113
= 3300 8
+ 54 3173
+ 3302 908
= 3303 372
imp 3301 3304
imp 1364 3305
all 3306
all 3307
all 3308
spec 1392 1563 1393
spec 3309 1268 3310
spec 3299 1 3311
spec 3291 1563 3312
spec 3284 113 3313
mp 1345 3314 1399
+ 1557 1267
= 3316 1557
+ 1571 1278
= 3318 1571
+ 1787 1479
= 3320 1787
imp 3319 3321
imp 1345 3322
+ 1588 1293
= 3324 8
+ 1795 1486
= 3326 1359
imp 3325 3327
imp 1345 3328
all 3329
+ 1606 1309
= 3331 8
+ 1804 1494
= 3333 372
imp 3332 3334
imp 1364 3335
all 3336
all 3337
+ 54 1626
+ 3339 908
= 3340 372
imp 1812 3341
imp 1364 3342
all 3343
all 3344
all 3345
spec 1392 1557 1393
spec 3346 1267 3347
spec 3338 1 3348
spec 3330 1557 3349
spec 3323 128 3350
mp 1345 3351 1399
+ 1829 1506
= 3353 1829
imp 823 3354
imp 823 3355
= 822 8
= 3353 869
imp 3357 3358
imp 823 3359
all 3360
= 3353 372
imp 3357 3362
imp 874 3363
all 3364
all 3365
+ 1829 908
= 3367 372
imp 1846 3368
imp 874 3369
all 3370
all 3371
all 3372
spec 924 57 937
spec 3373 1 3374
spec 3366 57 3375
spec 3361 57 3376
spec 3356 237 3377
mp 823 3378 943
mp 823 3379 943
mp 3317 3352 3380
mp 3278 3315 3381
mp 3236 3276 3382
mp 3194 3234 3383
mp 3142 3192 3384
= 0 3139
+ 803 1579
= 519 3387
+ 3387 0
= 616 3389
imp 105 3390
imp 3388 3391
= 614 8
= 738 11
imp 281 3394
imp 3393 3395
all 3396
= 630 8
+ 630 20
= 3399 11
imp 281 3400
imp 3398 3401
all 3402
all 3403
spec 351 534 690
spec 3404 0 3405
spec 3397 1916 3406
spec 3392 3139 3407
mp 2184 3408 3133
+ 788 3144
= 0 3410
= 3410 0
add0 0
law 3413
+ 0 3138
+ 8 3144
= 3416 11
= 3144 0
+ 1 3137
+ 1 3143
= 3420 5
= 3143 0
+ 1 1269
+ 1 1280
= 3424 5
= 1280 0
+ 1 1268
+ 1 1279
= 3428 5
refl 3427
law 3430
subst 3429 1268 1 2632 3431
= 1280 2636
refl 1269
law 3434
subst 3433 810 1 2556 3435
subst 3426 3427 1344 3432 3436
subst 3426 1344 1 2533 3437
refl 3423
law 3439
subst 3425 1269 1 3438 3440
+ 0 1280
= 3143 3442
refl 3137
law 3444
subst 3443 355 1 2567 3445
subst 3422 3423 1344 3441 3446
subst 3422 1344 1 2533 3447
refl 3419
law 3449
subst 3421 3137 1 3448 3450
+ 0 3143
= 3144 3452
refl 3138
law 3454
subst 3453 803 1 2578 3455
subst 3418 3419 1344 3451 3456
subst 3418 1344 1 2533 3457
refl 3415
law 3459
subst 3417 3138 1 3458 3460
+ 0 3144
= 3410 3462
spec 62 0 690
refl 3139
law 3465
subst 3463 61 0 3464 3466
subst 3412 3415 2 3461 3467
subst 3412 2 0 3414 3468
subst 3411 3139 0 3469 3466
mp 3386 3409 3470
subst 1888 3140 1567 3385 3471
mp 1884 3136 3472
subst 1556 1568 1266 1883 3473
mp 1533 1555 3474
+ 803 1282
= 0 3476
= 3476 0
+ 1 20
spec 6 20 690
+ 1 1271
+ 1 1282
= 3482 5
= 1282 0
+ 1 1270
+ 1 1281
= 3486 5
= 1281 0
+ 20 1
add0 20
law 3490
+ 20 1269
+ 113 1280
= 3493 114
refl 3492
law 3495
subst 3494 1269 1 3438 3496
= 1281 3442
spec 62 20 690
refl 1270
law 3500
subst 3498 789 20 3499 3501
subst 3488 3492 3489 3497 3502
subst 3488 3489 20 3491 3503
refl 3485
law 3505
subst 3487 1270 20 3504 3506
+ 0 1281
= 1282 3508
refl 1271
law 3510
subst 3509 803 1 2578 3511
subst 3484 3485 3479 3507 3512
subst 3484 3479 20 3480 3513
refl 3481
law 3515
subst 3483 1271 20 3514 3516
+ 0 1282
= 3476 3518
refl 1272
law 3520
subst 3519 54 1 2589 3521
subst 3478 3481 3479 3517 3522
subst 3478 3479 20 3480 3523
subst 3477 1272 20 3524 3521
mp 1532 3475 3525
subst 1263 1273 809 1531 3526
mp 1234 1262 3527
+ 57 8
+ 57 20
= 3530 0
+ 788 3137
+ 54 3532
+ 2685 3533
+ 2684 3532
= 3535 817
+ 789 3143
+ 2694 3537
= 3538 836
+ 54 3537
+ 2698 3540
= 3541 845
imp 3539 3542
imp 1345 3543
+ 790 3152
+ 2708 3545
= 3546 8
+ 54 3545
+ 2712 3548
= 3549 1359
imp 3547 3550
imp 1345 3551
all 3552
+ 791 3162
+ 2723 3554
= 3555 8
+ 54 3554
+ 2727 3557
= 3558 372
imp 3556 3559
imp 1364 3560
all 3561
all 3562
+ 1959 57
+ 882 3564
+ 858 3565
+ 831 3566
+ 812 3567
+ 3568 113
= 3569 8
+ 54 3568
+ 3571 908
= 3572 372
imp 3570 3573
imp 1364 3574
all 3575
all 3576
all 3577
spec 1392 2684 1393
spec 3578 3532 3579
spec 3563 1 3580
spec 3553 817 3581
spec 3544 0 3582
mp 1345 3583 1399
+ 816 3137
= 3585 816
+ 835 3143
= 3587 835
+ 61 3143
+ 2760 3589
= 3590 952
imp 3588 3591
imp 948 3592
+ 862 3152
= 3594 8
+ 61 3152
+ 2768 3596
= 3597 869
imp 3595 3598
imp 948 3599
all 3600
+ 886 3162
= 3602 8
+ 61 3162
+ 2777 3604
= 3605 372
imp 3603 3606
imp 967 3607
all 3608
all 3609
+ 3567 113
= 3611 8
+ 54 3567
+ 3613 981
= 3614 372
imp 3612 3615
imp 967 3616
all 3617
all 3618
all 3619
spec 997 816 1010
spec 3620 3137 3621
spec 3610 57 3622
spec 3601 816 3623
spec 3593 8 3624
mp 948 3625 1016
+ 815 1269
= 3627 815
+ 834 1280
= 3629 834
+ 1023 3239
= 3631 1023
imp 3630 3632
imp 1345 3633
+ 861 1295
= 3635 8
+ 1032 3246
= 3637 1359
imp 3636 3638
imp 1345 3639
all 3640
+ 885 1311
= 3642 8
+ 1041 3254
= 3644 372
imp 3643 3645
imp 1364 3646
all 3647
all 3648
+ 3566 113
= 3650 8
+ 54 3566
+ 3652 908
= 3653 372
imp 3651 3654
imp 1364 3655
all 3656
all 3657
all 3658
spec 1392 815 1393
spec 3659 1269 3660
spec 3649 1 3661
spec 3641 815 3662
spec 3634 20 3663
mp 1345 3664 1399
+ 814 1268
= 3666 814
+ 833 1279
= 3668 833
+ 1069 1448
= 3670 1069
imp 3669 3671
imp 1345 3672
+ 860 1294
= 3674 8
+ 1078 1455
= 3676 1359
imp 3675 3677
imp 1345 3678
all 3679
+ 884 1310
= 3681 8
+ 1087 1463
= 3683 372
imp 3682 3684
imp 1364 3685
all 3686
all 3687
+ 3565 113
= 3689 8
+ 54 3565
+ 3691 908
= 3692 372
imp 3690 3693
imp 1364 3694
all 3695
all 3696
all 3697
spec 1392 814 1393
spec 3698 1268 3699
spec 3688 1 3700
spec 3680 814 3701
spec 3673 113 3702
mp 1345 3703 1399
+ 813 1267
= 3705 813
+ 832 1278
= 3707 832
+ 1115 1479
= 3709 1115
imp 3708 3710
imp 1345 3711
+ 859 1293
= 3713 8
+ 1124 1486
= 3715 1359
imp 3714 3716
imp 1345 3717
all 3718
+ 883 1309
= 3720 8
+ 1133 1494
= 3722 372
imp 3721 3723
imp 1364 3724
all 3725
all 3726
+ 3564 113
= 3728 8
+ 54 3564
+ 3730 908
= 3731 372
imp 3729 3732
imp 1364 3733
all 3734
all 3735
all 3736
spec 1392 813 1393
spec 3737 1267 3738
spec 3727 1 3739
spec 3719 813 3740
spec 3712 128 3741
mp 1345 3742 1399
+ 1162 1506
= 3744 1162
imp 823 3745
imp 1345 3746
= 3744 1359
imp 3357 3748
imp 1345 3749
all 3750
= 3744 372
imp 3357 3752
imp 1364 3753
all 3754
all 3755
+ 1162 908
= 3757 372
imp 1846 3758
imp 1364 3759
all 3760
all 3761
all 3762
spec 1392 57 1393
spec 3763 1 3764
spec 3756 1 3765
spec 3751 57 3766
spec 3747 237 3767
mp 1345 3768 1399
mp 823 3769 943
mp 3706 3743 3770
mp 3667 3704 3771
mp 3628 3665 3772
mp 3586 3626 3773
mp 3536 3584 3774
= 8 3533
+ 803 2694
= 57 3777
+ 3777 0
= 3530 3779
imp 281 3780
imp 3778 3781
= 57 8
= 1845 11
imp 607 3784
imp 3783 3785
all 3786
= 3530 11
imp 281 3788
imp 3783 3789
all 3790
all 3791
spec 351 57 690
spec 3792 8 3793
spec 3787 2685 3794
spec 3782 3533 3795
mp 2959 3796 3131
+ 803 3537
= 0 3798
= 3798 0
+ 1 8
spec 6 8 690
+ 1 3532
+ 1 3537
= 3804 5
= 3537 0
+ 8 1
add0 8
law 3808
+ 8 3137
+ 20 3143
= 3811 28
refl 3810
law 3813
subst 3812 3137 1 3448 3814
= 3537 3452
spec 62 8 690
refl 3532
law 3818
subst 3816 788 8 3817 3819
subst 3806 3810 3807 3815 3820
subst 3806 3807 8 3809 3821
refl 3803
law 3823
subst 3805 3532 8 3822 3824
+ 0 3537
= 3798 3826
refl 3533
law 3828
subst 3827 54 1 2589 3829
subst 3800 3803 3801 3825 3830
subst 3800 3801 8 3802 3831
subst 3799 3533 8 3832 3829
mp 3776 3797 3833
subst 3531 3534 818 3775 3834
spec 353 8 690
subst 1237 3529 818 3835 3836
mp 1233 3528 3837
subst 802 819 800 1232 3838
refl 778
law 3840
subst 801 778 800 3839 3841
+ 54 3138
+ 800 3843
+ 799 3138
= 3845 799
+ 842 3144
= 3847 842
+ 54 3144
+ 847 3849
= 3850 847
imp 3848 3851
imp 823 3852
+ 852 794
+ 851 3854
+ 824 3855
+ 791 3856
+ 790 3857
+ 3858 3153
= 3859 8
+ 61 3858
+ 54 3153
+ 3861 3862
= 3863 869
imp 3860 3864
imp 823 3865
all 3866
+ 876 794
+ 875 3868
+ 851 3869
+ 824 3870
+ 791 3871
+ 3872 3163
= 3873 8
+ 61 3872
+ 54 3163
+ 3875 3876
= 3877 372
imp 3874 3878
imp 874 3879
all 3880
all 3881
+ 899 794
+ 898 3883
+ 875 3884
+ 851 3885
+ 824 3886
+ 3887 113
= 3888 8
+ 61 3887
+ 3890 908
= 3891 372
imp 3889 3892
imp 874 3893
all 3894
all 3895
all 3896
spec 924 799 937
spec 3897 3138 3898
spec 3882 57 3899
spec 3867 799 3900
spec 3853 0 3901
mp 823 3902 943
+ 798 3137
= 3904 798
+ 841 3143
= 3906 841
+ 954 3197
= 3908 954
imp 3907 3909
imp 823 3910
+ 3857 3152
= 3912 8
+ 61 3857
+ 3914 3204
= 3915 869
imp 3913 3916
imp 823 3917
all 3918
+ 3871 3162
= 3920 8
+ 61 3871
+ 3922 3212
= 3923 372
imp 3921 3924
imp 874 3925
all 3926
all 3927
+ 3886 113
= 3929 8
+ 61 3886
+ 3931 908
= 3932 372
imp 3930 3933
imp 874 3934
all 3935
all 3936
all 3937
spec 924 798 937
spec 3938 3137 3939
spec 3928 57 3940
spec 3919 798 3941
spec 3911 8 3942
mp 823 3943 943
+ 797 1269
= 3945 797
+ 840 1280
= 3947 840
+ 1025 3239
= 3949 1025
imp 3948 3950
imp 823 3951
+ 3856 1295
= 3953 8
+ 61 3856
+ 3955 3246
= 3956 869
imp 3954 3957
imp 823 3958
all 3959
+ 3870 1311
= 3961 8
+ 61 3870
+ 3963 3254
= 3964 372
imp 3962 3965
imp 874 3966
all 3967
all 3968
+ 3885 113
= 3970 8
+ 61 3885
+ 3972 908
= 3973 372
imp 3971 3974
imp 874 3975
all 3976
all 3977
all 3978
spec 924 797 937
spec 3979 1269 3980
spec 3969 57 3981
spec 3960 797 3982
spec 3952 20 3983
mp 823 3984 943
+ 796 1268
= 3986 796
+ 839 1279
= 3988 839
+ 1071 1448
= 3990 1071
imp 3989 3991
imp 823 3992
+ 3855 1294
= 3994 8
+ 61 3855
+ 3996 1455
= 3997 869
imp 3995 3998
imp 823 3999
all 4000
+ 3869 1310
= 4002 8
+ 61 3869
+ 4004 1463
= 4005 372
imp 4003 4006
imp 874 4007
all 4008
all 4009
+ 3884 113
= 4011 8
+ 61 3884
+ 4013 908
= 4014 372
imp 4012 4015
imp 874 4016
all 4017
all 4018
all 4019
spec 924 796 937
spec 4020 1268 4021
spec 4010 57 4022
spec 4001 796 4023
spec 3993 113 4024
mp 823 4025 943
+ 795 1267
= 4027 795
+ 838 1278
= 4029 838
+ 1117 1479
= 4031 1117
imp 4030 4032
imp 823 4033
+ 3854 1293
= 4035 8
+ 61 3854
+ 4037 1486
= 4038 869
imp 4036 4039
imp 823 4040
all 4041
+ 3868 1309
= 4043 8
+ 61 3868
+ 4045 1494
= 4046 372
imp 4044 4047
imp 874 4048
all 4049
all 4050
+ 3883 113
= 4052 8
+ 61 3883
+ 4054 908
= 4055 372
imp 4053 4056
imp 874 4057
all 4058
all 4059
all 4060
spec 924 795 937
spec 4061 1267 4062
spec 4051 57 4063
spec 4042 795 4064
spec 4034 128 4065
mp 823 4066 943
+ 794 1
= 4068 794
+ 1164 1506
= 4070 1164
imp 4069 4071
imp 1159 4072
= 4068 8
= 4070 1169
imp 4074 4075
imp 1159 4076
all 4077
= 4070 372
imp 4074 4079
imp 1174 4080
all 4081
all 4082
+ 794 113
= 4084 8
+ 1164 908
= 4086 372
imp 4085 4087
imp 1174 4088
all 4089
all 4090
all 4091
spec 1197 794 1210
spec 4092 1 4093
spec 4083 792 4094
spec 4078 794 4095
spec 4073 237 4096
mp 1159 4097 1216
spec 3 794 690
mp 4069 4098 4099
mp 4028 4067 4100
mp 3987 4026 4101
mp 3946 3985 4102
mp 3905 3944 4103
mp 3846 3903 4104
= 1 3843
= 779 800
+ 788 842
= 706 4108
= 1 0
+ 4108 0
= 786 4111
imp 4110 4112
imp 4109 4113
= 735 8
+ 735 1
= 4116 11
imp 4110 4117
imp 4115 4118
all 4119
= 762 8
+ 762 20
= 4122 11
imp 281 4123
imp 4121 4124
all 4125
all 4126
spec 351 779 690
spec 4127 1 4128
spec 4120 800 4129
spec 4114 3843 4130
= 706 0
+ 57 715
+ 57 705
= 4134 0
+ 788 807
+ 61 4136
+ 2685 4137
+ 2684 4136
= 4139 799
+ 789 829
+ 2694 4141
= 4142 842
+ 61 4141
+ 2698 4144
= 4145 847
imp 4143 4146
imp 948 4147
+ 790 856
+ 2708 4149
= 4150 8
+ 61 4149
+ 2712 4152
= 4153 869
imp 4151 4154
imp 948 4155
all 4156
+ 791 880
+ 2723 4158
= 4159 8
+ 61 4158
+ 2727 4161
= 4162 372
imp 4160 4163
imp 967 4164
all 4165
all 4166
+ 3571 981
= 4168 372
imp 3570 4169
imp 967 4170
all 4171
all 4172
all 4173
spec 997 2684 1010
spec 4174 4136 4175
spec 4167 57 4176
spec 4157 799 4177
spec 4148 0 4178
mp 948 4179 1016
+ 816 807
= 4181 798
+ 835 829
= 4183 841
+ 61 829
+ 2760 4185
= 4186 954
imp 4184 4187
imp 948 4188
+ 862 856
= 4190 8
+ 61 856
+ 2768 4192
= 4193 869
imp 4191 4194
imp 948 4195
all 4196
+ 886 880
= 4198 8
+ 61 880
+ 2777 4200
= 4201 372
imp 4199 4202
imp 967 4203
all 4204
all 4205
spec 3620 807 3621
spec 4206 57 4207
spec 4197 798 4208
spec 4189 8 4209
mp 948 4210 1016
+ 815 806
= 4212 797
+ 834 828
= 4214 840
+ 1023 1022
= 4216 1025
imp 4215 4217
imp 948 4218
+ 861 855
= 4220 8
+ 1032 1031
= 4222 869
imp 4221 4223
imp 948 4224
all 4225
+ 885 879
= 4227 8
+ 1041 1040
= 4229 372
imp 4228 4230
imp 967 4231
all 4232
all 4233
+ 3652 981
= 4235 372
imp 3651 4236
imp 967 4237
all 4238
all 4239
all 4240
spec 997 815 1010
spec 4241 806 4242
spec 4234 57 4243
spec 4226 797 4244
spec 4219 20 4245
mp 948 4246 1016
+ 814 805
= 4248 796
+ 833 827
= 4250 839
+ 1069 1068
= 4252 1071
imp 4251 4253
imp 948 4254
+ 860 854
= 4256 8
+ 1078 1077
= 4258 869
imp 4257 4259
imp 948 4260
all 4261
+ 884 878
= 4263 8
+ 1087 1086
= 4265 372
imp 4264 4266
imp 967 4267
all 4268
all 4269
+ 3691 981
= 4271 372
imp 3690 4272
imp 967 4273
all 4274
all 4275
all 4276
spec 997 814 1010
spec 4277 805 4278
spec 4270 57 4279
spec 4262 796 4280
spec 4255 113 4281
mp 948 4282 1016
+ 813 804
= 4284 795
+ 832 826
= 4286 838
+ 1115 1114
= 4288 1117
imp 4287 4289
imp 948 4290
+ 859 853
= 4292 8
+ 1124 1123
= 4294 869
imp 4293 4295
imp 948 4296
all 4297
+ 883 877
= 4299 8
+ 1133 1132
= 4301 372
imp 4300 4302
imp 967 4303
all 4304
all 4305
+ 3730 981
= 4307 372
imp 3729 4308
imp 967 4309
all 4310
all 4311
all 4312
spec 997 813 1010
spec 4313 804 4314
spec 4306 57 4315
spec 4298 795 4316
spec 4291 128 4317
mp 948 4318 1016
+ 57 792
= 4320 794
+ 1 792
= 4322 792
+ 1162 1161
= 4324 1164
imp 4321 4325
imp 4323 4326
= 4320 8
= 4324 1169
imp 4328 4329
imp 4323 4330
all 4331
= 4322 20
= 4324 372
imp 4328 4334
imp 4333 4335
all 4336
all 4337
+ 1160 113
+ 1162 4339
= 4340 372
imp 1846 4341
imp 4333 4342
all 4343
all 4344
all 4345
+ 989 4339
= 4347 372
imp 366 4348
imp 4333 4349
all 4350
all 4351
all 4352
all 4353
spec 1008 792 1009
spec 4354 57 4355
spec 4346 792 4356
spec 4338 792 4357
spec 4332 794 4358
spec 4327 237 4359
spec 6 792 690
mp 4323 4360 4361
= 4320 0
+ 0 57
= 221 4364
spec 18 57 690
spec 4365 792 4366
subst 4363 1156 794 1226 4367
mp 4321 4362 4368
mp 4285 4319 4369
mp 4249 4283 4370
mp 4213 4247 4371
mp 4182 4211 4372
mp 4140 4180 4373
= 715 4137
= 705 0
= 4134 3779
imp 4376 4377
imp 3778 4378
= 734 0
+ 57 734
= 4381 11
imp 4380 4382
imp 3783 4383
all 4384
spec 3792 715 3793
spec 4385 2685 4386
spec 4379 4137 4387
mp 2959 4388 3131
+ 788 1264
+ 61 4390
+ 4391 1272
+ 4390 1271
= 4393 4136
+ 789 1276
+ 4395 1282
= 4396 4141
+ 61 4395
+ 4398 1286
= 4399 4144
imp 4397 4400
imp 823 4401
+ 790 1291
+ 4403 1297
= 4404 8
+ 61 4403
+ 4406 1301
= 4407 869
imp 4405 4408
imp 823 4409
all 4410
+ 791 1307
+ 4412 1313
= 4413 8
+ 61 4412
+ 4415 1317
= 4416 372
imp 4414 4417
imp 874 4418
all 4419
all 4420
+ 824 1324
+ 4422 113
= 4423 8
+ 61 4422
+ 4425 908
= 4426 372
imp 4424 4427
imp 874 4428
all 4429
all 4430
all 4431
spec 924 4390 937
spec 4432 1271 4433
spec 4421 57 4434
spec 4411 4136 4435
spec 4402 0 4436
mp 823 4437 943
+ 61 1276
+ 4439 1349
= 4440 4185
imp 1347 4441
imp 823 4442
+ 61 1291
+ 4444 1357
= 4445 869
imp 1355 4446
imp 823 4447
all 4448
+ 61 1307
+ 4450 1368
= 4451 372
imp 1366 4452
imp 874 4453
all 4454
all 4455
+ 61 1324
+ 4457 908
= 4458 372
imp 1376 4459
imp 874 4460
all 4461
all 4462
all 4463
spec 924 1264 937
spec 4464 1270 4465
spec 4456 57 4466
spec 4449 807 4467
spec 4443 8 4468
mp 823 4469 943
mp 1343 4470 1529
mp 4394 4438 4471
= 714 4391
+ 788 4395
= 704 4474
+ 4474 0
= 705 4476
imp 607 4477
imp 4475 4478
= 733 8
= 734 11
imp 621 4481
imp 4480 4482
all 4483
= 760 8
+ 760 20
= 4486 11
imp 281 4487
imp 4485 4488
all 4489
all 4490
spec 351 714 690
spec 4491 20 4492
spec 4484 4391 4493
spec 4479 1272 4494
= 704 0
+ 54 4390
+ 4497 3139
+ 4390 3138
= 4499 4390
+ 4395 3144
= 4501 4395
+ 54 4395
+ 4503 3147
= 4504 4398
imp 4502 4505
imp 948 4506
+ 4403 3153
= 4508 8
+ 54 4403
+ 4510 3156
= 4511 869
imp 4509 4512
imp 948 4513
all 4514
+ 4412 3163
= 4516 8
+ 54 4412
+ 4518 3166
= 4519 372
imp 4517 4520
imp 967 4521
all 4522
all 4523
+ 54 4422
+ 4525 981
= 4526 372
imp 4424 4527
imp 967 4528
all 4529
all 4530
all 4531
spec 997 4390 1010
spec 4532 3138 4533
spec 4524 57 4534
spec 4515 4390 4535
spec 4507 0 4536
mp 948 4537 1016
+ 1264 3137
= 4539 1264
+ 1276 3143
= 4541 1276
+ 4439 3197
= 4543 4439
imp 4542 4544
imp 823 4545
+ 1291 3152
= 4547 8
+ 4444 3204
= 4549 869
imp 4548 4550
imp 823 4551
all 4552
+ 1307 3162
= 4554 8
+ 4450 3212
= 4556 372
imp 4555 4557
imp 874 4558
all 4559
all 4560
spec 4464 3137 4465
spec 4561 57 4562
spec 4553 1264 4563
spec 4546 8 4564
mp 823 4565 943
+ 1405 3239
= 4567 1405
imp 1404 4568
imp 1345 4569
+ 1413 3246
= 4571 1359
imp 1412 4572
imp 1345 4573
all 4574
+ 1422 3254
= 4576 372
imp 1421 4577
imp 1364 4578
all 4579
all 4580
+ 1430 908
= 4582 372
imp 1049 4583
imp 1364 4584
all 4585
all 4586
all 4587
spec 1392 806 1393
spec 4588 1269 4589
spec 4581 1 4590
spec 4575 806 4591
spec 4570 20 4592
mp 1345 4593 1399
mp 1402 4594 1528
mp 4540 4566 4595
mp 4500 4538 4596
= 713 4497
+ 803 4395
= 703 4599
+ 4599 0
= 704 4601
imp 105 4602
imp 4600 4603
= 732 8
= 733 11
imp 281 4606
imp 4605 4607
all 4608
= 759 8
+ 759 20
= 4611 11
imp 281 4612
imp 4610 4613
all 4614
all 4615
spec 351 713 690
spec 4616 0 4617
spec 4609 4497 4618
spec 4604 3139 4619
= 703 0
+ 824 792
+ 791 4622
+ 810 4623
+ 355 4624
+ 788 4625
+ 54 4626
+ 790 2679
+ 355 4628
+ 803 4629
+ 54 4630
+ 4627 4631
+ 4626 4630
= 4633 4390
+ 851 792
+ 824 4635
+ 811 4636
+ 810 4637
+ 789 4638
+ 791 2690
+ 810 4640
+ 355 4641
+ 4639 4642
= 4643 4395
+ 54 4639
+ 54 4642
+ 4645 4646
= 4647 4503
imp 4644 4648
imp 1345 4649
+ 875 792
+ 851 4651
+ 812 4652
+ 811 4653
+ 790 4654
+ 824 2704
+ 811 4656
+ 810 4657
+ 4655 4658
= 4659 8
+ 54 4655
+ 54 4658
+ 4661 4662
= 4663 1359
imp 4660 4664
imp 1345 4665
all 4666
+ 898 792
+ 875 4668
+ 831 4669
+ 812 4670
+ 791 4671
+ 851 2719
+ 812 4673
+ 811 4674
+ 4672 4675
= 4676 8
+ 54 4672
+ 54 4675
+ 4678 4679
= 4680 372
imp 4677 4681
imp 1364 4682
all 4683
all 4684
+ 1625 792
+ 898 4686
+ 858 4687
+ 831 4688
+ 824 4689
+ 4690 113
= 4691 8
+ 54 4690
+ 4693 908
= 4694 372
imp 4692 4695
imp 1364 4696
all 4697
all 4698
all 4699
spec 1392 4626 1393
spec 4700 4630 4701
spec 4685 1 4702
spec 4667 4390 4703
spec 4650 0 4704
mp 1345 4705 1399
+ 4625 4629
= 4707 1264
+ 4638 4641
= 4709 1276
+ 61 4638
+ 54 4641
+ 4711 4712
= 4713 4439
imp 4710 4714
imp 823 4715
+ 4654 4657
= 4717 8
+ 61 4654
+ 54 4657
+ 4719 4720
= 4721 869
imp 4718 4722
imp 823 4723
all 4724
+ 4671 4674
= 4726 8
+ 61 4671
+ 54 4674
+ 4728 4729
= 4730 372
imp 4727 4731
imp 874 4732
all 4733
all 4734
+ 4689 113
= 4736 8
+ 61 4689
+ 4738 908
= 4739 372
imp 4737 4740
imp 874 4741
all 4742
all 4743
all 4744
spec 924 4625 937
spec 4745 4629 4746
spec 4735 57 4747
spec 4725 1264 4748
spec 4716 8 4749
mp 823 4750 943
+ 4624 4628
= 4752 806
+ 4637 4640
= 4754 828
+ 54 4637
+ 54 4640
+ 4756 4757
= 4758 1405
imp 4755 4759
imp 1345 4760
+ 4653 4656
= 4762 8
+ 54 4653
+ 54 4656
+ 4764 4765
= 4766 1359
imp 4763 4767
imp 1345 4768
all 4769
+ 4670 4673
= 4771 8
+ 54 4670
+ 54 4673
+ 4773 4774
= 4775 372
imp 4772 4776
imp 1364 4777
all 4778
all 4779
+ 4688 113
= 4781 8
+ 54 4688
+ 4783 908
= 4784 372
imp 4782 4785
imp 1364 4786
all 4787
all 4788
all 4789
spec 1392 4624 1393
spec 4790 4628 4791
spec 4780 1 4792
spec 4770 806 4793
spec 4761 20 4794
mp 1345 4795 1399
+ 4623 2679
= 4797 805
+ 4636 2690
= 4799 827
+ 54 4636
+ 61 2690
+ 4801 4802
= 4803 1068
imp 4800 4804
imp 948 4805
+ 4652 2704
= 4807 8
+ 54 4652
+ 61 2704
+ 4809 4810
= 4811 869
imp 4808 4812
imp 948 4813
all 4814
+ 4669 2719
= 4816 8
+ 54 4669
+ 61 2719
+ 4818 4819
= 4820 372
imp 4817 4821
imp 967 4822
all 4823
all 4824
+ 4687 113
= 4826 8
+ 54 4687
+ 4828 981
= 4829 372
imp 4827 4830
imp 967 4831
all 4832
all 4833
all 4834
spec 997 4623 1010
spec 4835 2679 4836
spec 4825 57 4837
spec 4815 805 4838
spec 4806 113 4839
mp 948 4840 1016
+ 4622 2678
= 4842 804
+ 4635 2689
= 4844 826
+ 61 4635
+ 4846 2888
= 4847 1114
imp 4845 4848
imp 823 4849
+ 4651 2703
= 4851 8
+ 61 4651
+ 4853 2895
= 4854 869
imp 4852 4855
imp 823 4856
all 4857
+ 4668 2718
= 4859 8
+ 61 4668
+ 4861 2903
= 4862 372
imp 4860 4863
imp 874 4864
all 4865
all 4866
+ 4686 113
= 4868 8
+ 61 4686
+ 4870 908
= 4871 372
imp 4869 4872
imp 874 4873
all 4874
all 4875
all 4876
spec 924 4622 937
spec 4877 2678 4878
spec 4867 57 4879
spec 4858 804 4880
spec 4850 128 4881
mp 823 4882 943
+ 61 792
+ 4884 2926
= 4885 1161
imp 1159 4886
imp 1828 4887
= 4885 1169
imp 1511 4889
imp 1828 4890
all 4891
= 4885 372
imp 1511 4893
imp 1839 4894
all 4895
all 4896
+ 4884 981
= 4898 372
imp 1181 4899
imp 1839 4900
all 4901
all 4902
all 4903
spec 1861 792 1862
spec 4904 1 4905
spec 4897 792 4906
spec 4892 792 4907
spec 4888 237 4908
mp 1828 4909 1876
mp 1159 4910 1216
mp 4843 4883 4911
mp 4798 4841 4912
mp 4753 4796 4913
mp 4708 4751 4914
mp 4634 4706 4915
= 563 4631
= 712 4627
+ 803 4639
= 702 4919
= 558 0
+ 4919 0
= 703 4922
imp 4921 4923
imp 4920 4924
= 731 8
= 619 0
= 732 11
imp 4927 4928
imp 4926 4929
all 4930
= 758 8
+ 758 20
= 4933 11
imp 281 4934
imp 4932 4935
all 4936
all 4937
spec 351 712 690
spec 4938 563 4939
spec 4931 4627 4940
spec 4925 4631 4941
= 702 0
+ 791 813
+ 810 4944
+ 355 4945
+ 788 4946
+ 54 4947
+ 1916 4948
+ 1566 4947
= 4950 4626
+ 824 832
+ 811 4952
+ 810 4953
+ 789 4954
+ 1579 4955
= 4956 4639
+ 54 4955
+ 1927 4958
= 4959 4645
imp 4957 4960
imp 1345 4961
+ 851 859
+ 812 4963
+ 811 4964
+ 790 4965
+ 1596 4966
= 4967 8
+ 54 4966
+ 1939 4969
= 4970 1359
imp 4968 4971
imp 1345 4972
all 4973
+ 875 883
+ 831 4975
+ 812 4976
+ 791 4977
+ 1614 4978
= 4979 8
+ 54 4978
+ 1952 4981
= 4982 372
imp 4980 4983
imp 1364 4984
all 4985
all 4986
+ 3179 908
= 4988 372
imp 3178 4989
imp 1364 4990
all 4991
all 4992
all 4993
spec 1392 1566 1393
spec 4994 4947 4995
spec 4987 1 4996
spec 4974 4626 4997
spec 4962 0 4998
mp 1345 4999 1399
+ 1565 4946
= 5001 4625
+ 1578 4954
= 5003 4638
+ 61 4954
+ 1652 5005
= 5006 4711
imp 5004 5007
imp 948 5008
+ 1595 4965
= 5010 8
+ 61 4965
+ 1660 5012
= 5013 869
imp 5011 5014
imp 948 5015
all 5016
+ 1613 4977
= 5018 8
+ 61 4977
+ 1669 5020
= 5021 372
imp 5019 5022
imp 967 5023
all 5024
all 5025
+ 3221 981
= 5027 372
imp 3220 5028
imp 967 5029
all 5030
all 5031
all 5032
spec 997 1565 1010
spec 5033 4946 5034
spec 5026 57 5035
spec 5017 4625 5036
spec 5009 8 5037
mp 948 5038 1016
+ 1564 4945
= 5040 4624
+ 1577 4953
= 5042 4637
+ 54 4953
+ 1697 5044
= 5045 4756
imp 5043 5046
imp 1345 5047
+ 1594 4964
= 5049 8
+ 54 4964
+ 1705 5051
= 5052 1359
imp 5050 5053
imp 1345 5054
all 5055
+ 1612 4976
= 5057 8
+ 54 4976
+ 1714 5059
= 5060 372
imp 5058 5061
imp 1364 5062
all 5063
all 5064
spec 3270 4945 3271
spec 5065 1 5066
spec 5056 4624 5067
spec 5048 20 5068
mp 1345 5069 1399
+ 1563 4944
= 5071 4623
+ 1576 4952
= 5073 4636
+ 54 4952
+ 1742 5075
= 5076 4801
imp 5074 5077
imp 1345 5078
+ 1593 4963
= 5080 8
+ 54 4963
+ 1750 5082
= 5083 1359
imp 5081 5084
imp 1345 5085
all 5086
+ 1611 4975
= 5088 8
+ 54 4975
+ 1759 5090
= 5091 372
imp 5089 5092
imp 1364 5093
all 5094
all 5095
spec 3309 4944 3310
spec 5096 1 5097
spec 5087 4623 5098
spec 5079 113 5099
mp 1345 5100 1399
+ 1557 813
= 5102 4622
+ 1571 832
= 5104 4635
+ 61 832
+ 1787 5106
= 5107 4846
imp 5105 5108
imp 948 5109
+ 1588 859
= 5111 8
+ 61 859
+ 1795 5113
= 5114 869
imp 5112 5115
imp 948 5116
all 5117
+ 1606 883
= 5119 8
+ 61 883
+ 1804 5121
= 5122 372
imp 5120 5123
imp 967 5124
all 5125
all 5126
+ 3339 981
= 5128 372
imp 1812 5129
imp 967 5130
all 5131
all 5132
all 5133
spec 997 1557 1010
spec 5134 813 5135
spec 5127 57 5136
spec 5118 4622 5137
spec 5110 128 5138
mp 948 5139 1016
+ 1829 1162
= 5141 4884
imp 1828 5142
imp 823 5143
= 5141 869
imp 1834 5145
imp 823 5146
all 5147
= 5141 372
imp 1834 5149
imp 874 5150
all 5151
all 5152
spec 3373 57 3374
spec 5153 57 5154
spec 5148 792 5155
spec 5144 237 5156
mp 823 5157 943
mp 1828 5158 1876
mp 5103 5140 5159
mp 5072 5101 5160
mp 5041 5070 5161
mp 5002 5039 5162
mp 4951 5000 5163
= 550 4948
= 605 0
= 702 3389
imp 5166 5167
imp 3388 5168
= 730 0
= 731 11
imp 5170 5171
imp 3393 5172
all 5173
spec 3404 550 3405
spec 5174 1916 5175
spec 5169 4948 5176
mp 2184 5177 3133
+ 803 4946
+ 54 5179
+ 5180 3533
+ 5179 3532
= 5182 4947
+ 355 4954
+ 5184 3537
= 5185 4955
+ 54 5184
+ 5187 3540
= 5188 4958
imp 5186 5189
imp 1345 5190
+ 810 4965
+ 5192 3545
= 5193 8
+ 54 5192
+ 5195 3548
= 5196 1359
imp 5194 5197
imp 1345 5198
all 5199
+ 811 4977
+ 5201 3554
= 5202 8
+ 54 5201
+ 5204 3557
= 5205 372
imp 5203 5206
imp 1364 5207
all 5208
all 5209
+ 898 3564
+ 858 5211
+ 831 5212
+ 812 5213
+ 5214 113
= 5215 8
+ 54 5214
+ 5217 908
= 5218 372
imp 5216 5219
imp 1364 5220
all 5221
all 5222
all 5223
spec 1392 5179 1393
spec 5224 3532 5225
spec 5210 1 5226
spec 5200 4947 5227
spec 5191 0 5228
mp 1345 5229 1399
+ 4946 3137
= 5231 4946
+ 4954 3143
= 5233 4954
+ 54 4954
+ 5235 3589
= 5236 5005
imp 5234 5237
imp 948 5238
+ 4965 3152
= 5240 8
+ 54 4965
+ 5242 3596
= 5243 869
imp 5241 5244
imp 948 5245
all 5246
+ 4977 3162
= 5248 8
+ 54 4977
+ 5250 3604
= 5251 372
imp 5249 5252
imp 967 5253
all 5254
all 5255
+ 5213 113
= 5257 8
+ 54 5213
+ 5259 981
= 5260 372
imp 5258 5261
imp 967 5262
all 5263
all 5264
all 5265
spec 997 4946 1010
spec 5266 3137 5267
spec 5256 57 5268
spec 5247 4946 5269
spec 5239 8 5270
mp 948 5271 1016
+ 4945 1269
= 5273 4945
+ 4953 1280
= 5275 4953
+ 5044 3239
= 5277 5044
imp 5276 5278
imp 1345 5279
+ 4964 1295
= 5281 8
+ 5051 3246
= 5283 1359
imp 5282 5284
imp 1345 5285
all 5286
+ 4976 1311
= 5288 8
+ 5059 3254
= 5290 372
imp 5289 5291
imp 1364 5292
all 5293
all 5294
+ 5212 113
= 5296 8
+ 54 5212
+ 5298 908
= 5299 372
imp 5297 5300
imp 1364 5301
all 5302
all 5303
all 5304
spec 1392 4945 1393
spec 5305 1269 5306
spec 5295 1 5307
spec 5287 4945 5308
spec 5280 20 5309
mp 1345 5310 1399
+ 4944 1268
= 5312 4944
+ 4952 1279
= 5314 4952
+ 5075 1448
= 5316 5075
imp 5315 5317
imp 1345 5318
+ 4963 1294
= 5320 8
+ 5082 1455
= 5322 1359
imp 5321 5323
imp 1345 5324
all 5325
+ 4975 1310
= 5327 8
+ 5090 1463
= 5329 372
imp 5328 5330
imp 1364 5331
all 5332
all 5333
+ 5211 113
= 5335 8
+ 54 5211
+ 5337 908
= 5338 372
imp 5336 5339
imp 1364 5340
all 5341
all 5342
all 5343
spec 1392 4944 1393
spec 5344 1268 5345
spec 5334 1 5346
spec 5326 4944 5347
spec 5319 113 5348
mp 1345 5349 1399
+ 5106 1479
= 5351 5106
imp 3708 5352
imp 823 5353
+ 5113 1486
= 5355 869
imp 3714 5356
imp 823 5357
all 5358
+ 5121 1494
= 5360 372
imp 3721 5361
imp 874 5362
all 5363
all 5364
+ 61 3564
+ 5366 908
= 5367 372
imp 3729 5368
imp 874 5369
all 5370
all 5371
all 5372
spec 924 813 937
spec 5373 1267 5374
spec 5365 57 5375
spec 5359 813 5376
spec 5354 128 5377
mp 823 5378 943
mp 3706 5379 3770
mp 5313 5350 5380
mp 5274 5311 5381
mp 5232 5272 5382
mp 5183 5230 5383
= 549 5180
+ 803 5184
= 534 5386
+ 5386 0
= 605 5388
imp 281 5389
imp 5387 5390
= 519 8
= 730 11
imp 607 5393
imp 5392 5394
all 5395
all 3397
spec 351 549 690
spec 5397 8 5398
spec 5396 5180 5399
spec 5391 3533 5400
= 534 0
+ 2214 2685
+ 2213 2684
= 5404 5179
+ 2224 2694
= 5406 5184
+ 2230 2698
= 5408 5187
imp 5407 5409
imp 1345 5410
+ 2238 2708
= 5412 8
+ 2244 2712
= 5414 1359
imp 5413 5415
imp 1345 5416
all 5417
+ 2253 2723
= 5419 8
+ 2259 2727
= 5421 372
imp 5420 5422
imp 1364 5423
all 5424
all 5425
spec 2279 2684 2280
spec 5426 1 5427
spec 5418 5179 5428
spec 5411 0 5429
mp 1345 5430 1399
+ 2212 816
= 5432 4946
+ 2223 835
= 5434 4954
+ 2290 2760
= 5436 5235
imp 5435 5437
imp 1345 5438
+ 2237 862
= 5440 8
+ 2298 2768
= 5442 1359
imp 5441 5443
imp 1345 5444
all 5445
+ 2252 886
= 5447 8
+ 2307 2777
= 5449 372
imp 5448 5450
imp 1364 5451
all 5452
all 5453
spec 2324 816 2325
spec 5454 1 5455
spec 5446 4946 5456
spec 5439 8 5457
mp 1345 5458 1399
+ 2211 815
= 5460 4945
+ 2222 834
= 5462 4953
+ 2335 1023
= 5464 5044
imp 5463 5465
imp 1345 5466
+ 2236 861
= 5468 8
+ 2343 1032
= 5470 1359
imp 5469 5471
imp 1345 5472
all 5473
+ 2251 885
= 5475 8
+ 2352 1041
= 5477 372
imp 5476 5478
imp 1364 5479
all 5480
all 5481
spec 2369 815 2370
spec 5482 1 5483
spec 5474 4945 5484
spec 5467 20 5485
mp 1345 5486 1399
+ 1911 814
= 5488 4944
+ 1920 833
= 5490 4952
+ 2380 1069
= 5492 5075
imp 5491 5493
imp 1345 5494
+ 1932 860
= 5496 8
+ 2388 1078
= 5498 1359
imp 5497 5499
imp 1345 5500
all 5501
+ 1945 884
= 5503 8
+ 2397 1087
= 5505 372
imp 5504 5506
imp 1364 5507
all 5508
all 5509
+ 2405 908
= 5511 372
imp 2092 5512
imp 1364 5513
all 5514
all 5515
all 5516
spec 1392 1911 1393
spec 5517 814 5518
spec 5510 1 5519
spec 5502 4944 5520
spec 5495 113 5521
mp 1345 5522 1399
+ 1267 813
= 5524 813
+ 1278 832
= 5526 832
+ 2111 1115
= 5528 5106
imp 5527 5529
imp 823 5530
+ 1293 859
= 5532 8
+ 2118 1124
= 5534 869
imp 5533 5535
imp 823 5536
all 5537
+ 1309 883
= 5539 8
+ 2126 1133
= 5541 372
imp 5540 5542
imp 874 5543
all 5544
all 5545
spec 2142 813 2143
spec 5546 57 5547
spec 5538 813 5548
spec 5531 128 5549
mp 823 5550 943
+ 1506 1162
= 5552 1162
imp 948 5553
imp 1345 5554
= 5552 1359
imp 2153 5556
imp 1345 5557
all 5558
= 5552 372
imp 2153 5560
imp 1364 5561
all 5562
all 5563
spec 2467 57 2468
spec 5564 1 5565
spec 5559 57 5566
spec 5555 237 5567
mp 1345 5568 1399
mp 948 5569 1016
mp 5525 5551 5570
mp 5489 5523 5571
mp 5461 5487 5572
mp 5433 5459 5573
mp 5405 5431 5574
= 534 2484
imp 2963 5576
imp 2483 5577
= 519 11
imp 2963 5579
imp 2488 5580
all 5581
spec 2500 57 2501
spec 5582 2214 5583
spec 5578 2685 5584
mp 2481 5585 2595
mp 2959 5586 3131
subst 5402 5403 5180 5575 5587
mp 5385 5401 5588
mp 3776 5589 3833
subst 5166 5181 4948 5384 5590
mp 5165 5178 5591
subst 4943 4949 4627 5164 5592
mp 4918 4942 5593
+ 2218 2683
+ 2217 2682
= 5596 4630
+ 2227 2693
= 5598 4642
+ 2231 2697
= 5600 4646
imp 5599 5601
imp 1345 5602
+ 2241 2707
= 5604 8
+ 2245 2711
= 5606 1359
imp 5605 5607
imp 1345 5608
all 5609
+ 2256 2722
= 5611 8
+ 2260 2726
= 5613 372
imp 5612 5614
imp 1364 5615
all 5616
all 5617
+ 882 1960
+ 875 5619
+ 831 5620
+ 812 5621
+ 5622 113
= 5623 8
+ 54 5622
+ 5625 908
= 5626 372
imp 5624 5627
imp 1364 5628
all 5629
all 5630
all 5631
spec 1392 2217 1393
spec 5632 2682 5633
spec 5618 1 5634
spec 5610 4630 5635
spec 5603 0 5636
mp 1345 5637 1399
+ 2216 2681
= 5639 4629
+ 2226 2692
= 5641 4641
+ 2291 2759
= 5643 4712
imp 5642 5644
imp 1345 5645
+ 2240 2706
= 5647 8
+ 2299 2767
= 5649 1359
imp 5648 5650
imp 1345 5651
all 5652
+ 2255 2721
= 5654 8
+ 2308 2776
= 5656 372
imp 5655 5657
imp 1364 5658
all 5659
all 5660
+ 5621 113
= 5662 8
+ 54 5621
+ 5664 908
= 5665 372
imp 5663 5666
imp 1364 5667
all 5668
all 5669
all 5670
spec 1392 2216 1393
spec 5671 2681 5672
spec 5661 1 5673
spec 5653 4629 5674
spec 5646 8 5675
mp 1345 5676 1399
+ 2215 2680
= 5678 4628
+ 2225 2691
= 5680 4640
+ 2336 2804
= 5682 4757
imp 5681 5683
imp 1345 5684
+ 2239 2705
= 5686 8
+ 2344 2811
= 5688 1359
imp 5687 5689
imp 1345 5690
all 5691
+ 2254 2720
= 5693 8
+ 2353 2819
= 5695 372
imp 5694 5696
imp 1364 5697
all 5698
all 5699
+ 5620 113
= 5701 8
+ 54 5620
+ 5703 908
= 5704 372
imp 5702 5705
imp 1364 5706
all 5707
all 5708
all 5709
spec 1392 2215 1393
spec 5710 2680 5711
spec 5700 1 5712
spec 5692 4628 5713
spec 5685 20 5714
mp 1345 5715 1399
+ 1268 2679
= 5717 2679
+ 1279 2690
= 5719 2690
+ 2381 2846
= 5721 4802
imp 5720 5722
imp 823 5723
+ 1294 2704
= 5725 8
+ 2389 2853
= 5727 869
imp 5726 5728
imp 823 5729
all 5730
+ 1310 2719
= 5732 8
+ 2398 2861
= 5734 372
imp 5733 5735
imp 874 5736
all 5737
all 5738
+ 5619 113
= 5740 8
+ 61 5619
+ 5742 908
= 5743 372
imp 5741 5744
imp 874 5745
all 5746
all 5747
all 5748
spec 924 1268 937
spec 5749 2679 5750
spec 5739 57 5751
spec 5731 2679 5752
spec 5724 113 5753
mp 823 5754 943
+ 1267 2678
= 5756 2678
+ 1278 2689
= 5758 2689
+ 1479 2888
= 5760 2888
imp 5759 5761
imp 1345 5762
+ 1293 2703
= 5764 8
+ 1486 2895
= 5766 1359
imp 5765 5767
imp 1345 5768
all 5769
+ 1309 2718
= 5771 8
+ 1494 2903
= 5773 372
imp 5772 5774
imp 1364 5775
all 5776
all 5777
+ 54 1960
+ 5779 908
= 5780 372
imp 2134 5781
imp 1364 5782
all 5783
all 5784
all 5785
spec 1392 1267 1393
spec 5786 2678 5787
spec 5778 1 5788
spec 5770 2678 5789
spec 5763 128 5790
mp 1345 5791 1399
+ 1506 2926
= 5793 2926
imp 1345 5794
imp 948 5795
= 5793 869
imp 2451 5797
imp 948 5798
all 5799
= 5793 372
imp 2451 5801
imp 967 5802
all 5803
all 5804
spec 2171 1 2172
spec 5805 57 5806
spec 5800 1 5807
spec 5796 237 5808
mp 948 5809 1016
mp 1345 5810 1399
mp 5757 5792 5811
mp 5718 5755 5812
mp 5679 5716 5813
mp 5640 5677 5814
mp 5597 5638 5815
= 128 2597
= 362 0
+ 2597 0
= 558 5819
imp 5818 5820
imp 5817 5821
= 237 8
= 613 0
= 619 11
imp 5824 5825
imp 5823 5826
all 5827
+ 362 20
= 5829 11
imp 281 5830
imp 2488 5831
all 5832
all 5833
spec 351 113 690
spec 5834 237 5835
spec 5828 2218 5836
spec 5822 2683 5837
mp 2480 5838 2674
mp 2960 5839 3065
subst 4921 5595 4631 5816 5840
mp 4917 5594 5841
subst 4621 4632 4497 4916 5842
mp 4598 4620 5843
mp 3386 5844 3470
subst 4496 4498 4391 4597 5845
mp 4473 4495 5846
mp 1532 5847 3525
subst 4376 4392 4137 4472 5848
mp 4375 4389 5849
subst 4135 4138 800 4374 5850
spec 353 715 690
subst 4132 4133 800 5851 5852
mp 4107 4131 5853
= 1 3138
= 1 3068
imp 4110 5856
spec 359 1 3071
spec 5857 3138 5858
= 1 3137
= 1 356
imp 4110 5861
spec 3080 1 3081
spec 5862 3137 5863
= 1 1269
= 1 3077
imp 4110 5866
spec 3090 1 3091
spec 5867 1269 5868
= 1 1268
= 1 3087
imp 4110 5871
spec 3100 1 3101
spec 5872 1268 5873
= 1 1267
= 1 3097
imp 4110 5876
spec 3110 1 3111
spec 5877 1267 5878
= 1 1
= 1 3107
imp 4110 5881
spec 3120 1 3121
spec 5882 1 5883
refl 1
law 5885
mp 5880 5884 5886
mp 5875 5879 5887
mp 5870 5874 5888
mp 5865 5869 5889
mp 5860 5864 5890
mp 5855 5859 5891
mp 4106 5854 5892
subst 787 3844 800 4105 5893
subst 787 800 778 3842 5894
mp 784 785 5895
intro 5896
mp 729 782 5897
+ 719 0
= 5899 704
imp 5900 95
all 5901
imp 5902 95
+ 740 0
= 5904 733
imp 5905 95
all 5906
imp 5907 95
+ 733 8
= 746 5909
imp 5910 95
all 5911
imp 5912 95
imp 697 5913
imp 5908 5914
+ 1251 0
= 5916 760
imp 5917 95
all 5918
imp 5919 95
+ 1253 0
+ 760 8
= 5921 5922
imp 5923 95
all 5924
imp 5925 95
imp 109 5926
imp 5920 5927
all 5928
+ 629 613
+ 5930 645
+ 645 128
+ 5931 5932
+ 5933 362
+ 5934 0
= 5935 113
imp 5936 95
all 5937
imp 5938 95
+ 5934 20
+ 5940 0
= 5941 136
imp 5942 95
all 5943
imp 5944 95
imp 109 5945
imp 5939 5946
all 5947
all 5948
spec 145 777 690
spec 5949 714 5950
spec 5929 9 5951
spec 5915 20 5952
+ 718 0
= 5954 703
imp 5955 95
all 5956
imp 5957 95
+ 739 0
= 5959 732
imp 5960 95
all 5961
imp 5962 95
+ 732 8
= 5904 5964
imp 5965 95
all 5966
imp 5967 95
imp 683 5968
imp 5963 5969
+ 1250 0
= 5971 759
imp 5972 95
all 5973
imp 5974 95
+ 1546 0
+ 759 8
= 5976 5977
imp 5978 95
all 5979
imp 5980 95
imp 109 5981
imp 5975 5982
all 5983
+ 5933 0
= 5985 113
imp 5986 95
all 5987
imp 5988 95
+ 5933 20
+ 5990 0
= 5991 136
imp 5992 95
all 5993
imp 5994 95
imp 109 5995
imp 5989 5996
all 5997
all 5998
spec 145 776 690
spec 5999 713 6000
spec 5984 20 6001
spec 5970 0 6002
+ 616 0
= 6004 558
imp 6005 95
all 6006
imp 6007 95
+ 717 0
= 6009 702
imp 6010 95
all 6011
imp 6012 95
+ 737 0
= 6014 731
imp 6015 95
all 6016
imp 6017 95
+ 738 0
= 6019 8
imp 6020 95
all 6021
imp 6022 95
+ 731 8
= 5959 6024
imp 6025 95
all 6026
imp 6027 95
imp 6023 6028
imp 6018 6029
+ 1248 0
= 6031 758
imp 6032 95
all 6033
imp 6034 95
+ 1900 0
+ 758 8
= 6036 6037
imp 6038 95
all 6039
imp 6040 95
imp 109 6041
imp 6035 6042
all 6043
+ 5931 0
= 6045 113
imp 6046 95
all 6047
imp 6048 95
+ 5931 20
+ 6050 0
= 6051 136
imp 6052 95
all 6053
imp 6054 95
imp 109 6055
imp 6049 6056
all 6057
all 6058
spec 145 775 690
spec 6059 712 6060
spec 6044 544 6061
spec 6030 563 6062
= 537 605
imp 6064 95
all 6065
imp 6066 95
+ 603 0
= 6068 519
imp 6069 95
all 6070
imp 6071 95
+ 363 0
= 6073 614
imp 6074 95
all 6075
imp 6076 95
= 618 8
imp 6078 95
all 6079
imp 6080 95
= 6014 632
imp 6082 95
all 6083
imp 6084 95
imp 6081 6085
imp 6077 6086
+ 628 0
= 6088 630
imp 6089 95
all 6090
imp 6091 95
+ 2200 0
= 6093 647
imp 6094 95
all 6095
imp 6096 95
imp 109 6097
imp 6092 6098
all 6099
+ 5930 0
= 6101 113
imp 6102 95
all 6103
imp 6104 95
+ 5930 20
+ 6106 0
= 6107 136
imp 6108 95
all 6109
imp 6110 95
imp 109 6111
imp 6105 6112
all 6113
all 6114
spec 145 365 690
spec 6115 534 6116
spec 6100 534 6117
spec 6087 550 6118
= 6073 8
imp 6120 95
all 6121
imp 6122 95
imp 2210 6123
spec 111 365 690
spec 6124 534 6125
mp 535 6126 690
mp 6072 6119 6127
= 534 550
imp 2188 6081
spec 111 534 690
spec 6130 550 6131
= 0 605
refl 550
law 6134
subst 6133 550 534 690 6135
mp 6129 6132 6136
mp 6067 6128 6137
mp 6013 6063 6138
imp 1888 6023
spec 111 544 690
spec 6140 563 6141
mp 564 6142 690
mp 6008 6139 6143
mp 5958 6003 6144
imp 607 683
spec 111 20 690
spec 6146 0 6147
mp 281 6148 690
mp 122 6145 6149
mp 5903 5953 6150
mp 303 6151 690
mp 725 5898 6152
mp 711 716 6153
intro 6154
mp 693 701 6155
mp 118 692 6156
= 259 20
imp 6158 95
all 6159
imp 6160 95
imp 6161 95
= 236 8
imp 6163 95
all 6164
imp 6165 95
imp 6166 95
imp 6167 687
spec 343 20 690
spec 6168 8 6169
+ 719 20
s 6171
+ 6172 0
= 6173 6171
imp 6174 95
all 6175
imp 6176 95
+ 777 8
spec 173 6178 690
+ 704 258
+ 6180 0
= 6181 6171
imp 6182 95
all 6183
imp 6184 95
= 6173 6180
imp 6186 95
all 6187
imp 6188 95
+ 740 113
s 6190
+ 6191 0
+ 733 235
= 6192 6193
imp 6194 95
all 6195
imp 6196 95
+ 6193 0
= 6198 8
imp 6199 95
all 6200
imp 6201 95
= 6192 8
imp 6203 95
all 6204
imp 6205 95
imp 6202 6206
imp 6197 6207
+ 1251 128
s 6209
+ 6210 0
= 6211 20
imp 6212 95
all 6213
imp 6214 95
= 6211 8
imp 6216 95
all 6217
imp 6218 95
imp 109 6219
imp 6215 6220
all 6221
+ 714 160
s 6178
spec 126 6224 690
spec 6222 6223 6225
spec 6208 6178 6226
+ 6224 1
= 6228 6223
spec 6187 1 690
+ 6172 1
= 6231 0
= 0 6180
= 6180 0
+ 789 815
+ 803 6235
+ 54 6236
+ 4391 6237
+ 4390 6236
= 6239 799
+ 790 834
+ 355 6241
+ 4395 6242
= 6243 842
+ 54 6242
+ 4398 6245
= 6246 847
imp 6244 6247
imp 823 6248
+ 791 861
+ 810 6250
+ 4403 6251
= 6252 8
+ 54 6251
+ 4406 6254
= 6255 869
imp 6253 6256
imp 823 6257
all 6258
+ 824 885
+ 811 6260
+ 4412 6261
= 6262 8
+ 54 6261
+ 4415 6264
= 6265 372
imp 6263 6266
imp 874 6267
all 6268
all 6269
spec 4432 6236 4433
spec 6270 57 6271
spec 6259 799 6272
spec 6249 0 6273
mp 823 6274 943
+ 1264 6235
= 6276 798
+ 1276 6241
= 6278 841
+ 54 6241
+ 4439 6280
= 6281 954
imp 6279 6282
imp 823 6283
+ 1291 6250
= 6285 8
+ 54 6250
+ 4444 6287
= 6288 869
imp 6286 6289
imp 823 6290
all 6291
+ 1307 6260
= 6293 8
+ 54 6260
+ 4450 6295
= 6296 372
imp 6294 6297
imp 874 6298
all 6299
all 6300
spec 4464 6235 4465
spec 6301 57 6302
spec 6292 798 6303
spec 6284 8 6304
mp 823 6305 943
+ 61 834
+ 1405 6307
= 6308 1025
imp 1021 6309
imp 948 6310
+ 61 861
+ 1413 6312
= 6313 869
imp 1030 6314
imp 948 6315
all 6316
+ 61 885
+ 1422 6318
= 6319 372
imp 1039 6320
imp 967 6321
all 6322
all 6323
spec 1437 815 1438
spec 6324 57 6325
spec 6317 797 6326
spec 6311 20 6327
mp 948 6328 1016
mp 1019 6329 1229
mp 6277 6306 6330
mp 6240 6275 6331
= 160 6237
= 6180 4476
imp 1243 6334
imp 4475 6335
= 235 0
= 6193 11
imp 6337 6338
imp 4480 6339
all 6340
spec 4491 160 4492
spec 6341 4391 6342
spec 6336 6237 6343
mp 4473 6344 5846
= 1845 0
+ 2685 1272
+ 2684 1271
= 6348 6236
+ 2694 1282
= 6350 6242
+ 2698 1286
= 6352 6245
imp 6351 6353
imp 1345 6354
+ 2708 1297
= 6356 8
+ 2712 1301
= 6358 1359
imp 6357 6359
imp 1345 6360
all 6361
+ 2723 1313
= 6363 8
+ 2727 1317
= 6365 372
imp 6364 6366
imp 1364 6367
all 6368
all 6369
spec 3578 1271 3579
spec 6370 1 6371
spec 6362 6236 6372
spec 6355 0 6373
mp 1345 6374 1399
+ 816 1270
= 6376 6235
+ 835 1281
= 6378 6241
+ 2760 1349
= 6380 6280
imp 6379 6381
imp 1345 6382
+ 862 1296
= 6384 8
+ 2768 1357
= 6386 1359
imp 6385 6387
imp 1345 6388
all 6389
+ 886 1312
= 6391 8
+ 2777 1368
= 6393 372
imp 6392 6394
imp 1364 6395
all 6396
all 6397
+ 3613 908
= 6399 372
imp 3612 6400
imp 1364 6401
all 6402
all 6403
all 6404
spec 1392 816 1393
spec 6405 1270 6406
spec 6398 1 6407
spec 6390 6235 6408
spec 6383 8 6409
mp 1345 6410 1399
+ 1023 1406
= 6412 6307
imp 3630 6413
imp 948 6414
+ 1032 1414
= 6416 869
imp 3636 6417
imp 948 6418
all 6419
+ 1041 1423
= 6421 372
imp 3643 6422
imp 967 6423
all 6424
all 6425
spec 4241 1269 4242
spec 6426 57 6427
spec 6420 815 6428
spec 6415 20 6429
mp 948 6430 1016
mp 3628 6431 3772
mp 6377 6411 6432
mp 6349 6375 6433
= 1845 3779
imp 607 6435
imp 3778 6436
+ 57 128
= 6438 11
imp 621 6439
imp 3783 6440
all 6441
spec 3792 20 3793
spec 6442 2685 6443
spec 6437 1272 6444
mp 2959 6445 3131
mp 1532 6446 3525
subst 6346 6347 6237 6434 6447
spec 353 20 690
subst 1243 3530 6237 6448 6449
mp 6333 6345 6450
subst 6234 6238 800 6332 6451
refl 6223
law 6453
subst 6233 6223 800 6452 6454
= 6224 800
= 6172 4108
= 6231 4111
imp 4110 6458
imp 6457 6459
= 6191 8
+ 6191 1
= 6462 11
imp 4110 6463
imp 6461 6464
all 6465
= 6210 8
+ 6210 20
= 6468 11
imp 281 6469
imp 6467 6470
all 6471
all 6472
spec 351 6224 690
spec 6473 1 6474
spec 6466 800 6475
spec 6460 3843 6476
= 6172 0
+ 57 6178
+ 57 6171
= 6480 0
= 6178 4137
= 6171 0
= 6480 3779
imp 6483 6484
imp 3778 6485
= 6190 0
+ 57 6190
= 6488 11
imp 6487 6489
imp 3783 6490
all 6491
spec 3792 6178 3793
spec 6492 2685 6493
spec 6486 4137 6494
mp 2959 6495 3131
+ 809 3533
+ 808 3532
= 6498 4136
+ 830 3537
= 6500 4141
+ 844 3540
= 6502 4144
imp 6501 6503
imp 823 6504
+ 857 3545
= 6506 8
+ 866 3548
= 6508 869
imp 6507 6509
imp 823 6510
all 6511
+ 881 3554
= 6513 8
+ 890 3557
= 6515 372
imp 6514 6516
imp 874 6517
all 6518
all 6519
spec 915 3532 938
spec 6520 57 6521
spec 6512 4136 6522
spec 6505 0 6523
mp 823 6524 943
+ 807 3137
= 6526 807
+ 829 3143
= 6528 829
+ 951 3589
= 6530 4185
imp 6529 6531
imp 948 6532
+ 856 3152
= 6534 8
+ 960 3596
= 6536 869
imp 6535 6537
imp 948 6538
all 6539
+ 880 3162
= 6541 8
+ 970 3604
= 6543 372
imp 6542 6544
imp 967 6545
all 6546
all 6547
spec 988 3137 1011
spec 6548 57 6549
spec 6540 807 6550
spec 6533 8 6551
mp 948 6552 1016
+ 1022 3239
= 6554 1022
imp 1404 6555
imp 823 6556
+ 1031 3246
= 6558 869
imp 1412 6559
imp 823 6560
all 6561
+ 1040 3254
= 6563 372
imp 1421 6564
imp 874 6565
all 6566
all 6567
spec 1057 1269 1058
spec 6568 57 6569
spec 6562 806 6570
spec 6557 20 6571
mp 823 6572 943
mp 1402 6573 1528
mp 6527 6553 6574
mp 6499 6525 6575
= 6171 1238
imp 281 6577
imp 1236 6578
= 6190 11
imp 607 6580
imp 1242 6581
all 6582
spec 1258 8 1259
spec 6583 809 6584
spec 6579 3533 6585
mp 1234 6586 3527
mp 3776 6587 3833
subst 6483 6497 4137 6576 6588
mp 6482 6496 6589
subst 6481 4138 800 4374 6590
spec 353 6178 690
subst 6478 6479 800 6591 6592
mp 6456 6477 6593
mp 4106 6594 5892
subst 6232 3844 800 4105 6595
subst 6232 800 6223 6455 6596
mp 6229 6230 6597
intro 6598
mp 6189 6227 6599
+ 704 0
= 6601 719
imp 6602 95
all 6603
imp 6604 95
+ 733 0
= 6606 740
imp 6607 95
all 6608
imp 6609 95
+ 740 8
= 6198 6611
imp 6612 95
all 6613
imp 6614 95
imp 6166 6615
imp 6610 6616
+ 760 0
= 6618 1251
imp 6619 95
all 6620
imp 6621 95
+ 4486 0
+ 1251 8
= 6623 6624
imp 6625 95
all 6626
imp 6627 95
imp 109 6628
imp 6622 6629
all 6630
+ 630 237
+ 645 6632
+ 613 644
+ 6633 6634
+ 6635 128
+ 6636 0
= 6637 113
imp 6638 95
all 6639
imp 6640 95
+ 6636 20
+ 6642 0
= 6643 136
imp 6644 95
all 6645
imp 6646 95
imp 109 6647
imp 6641 6648
all 6649
all 6650
spec 145 714 690
spec 6651 777 6652
spec 6631 160 6653
spec 6617 8 6654
+ 703 0
= 6656 718
imp 6657 95
all 6658
imp 6659 95
+ 732 0
= 6661 739
imp 6662 95
all 6663
imp 6664 95
+ 739 8
= 6606 6666
imp 6667 95
all 6668
imp 6669 95
imp 109 6670
imp 6665 6671
+ 759 0
= 6673 1250
imp 6674 95
all 6675
imp 6676 95
+ 4611 0
+ 1250 8
= 6678 6679
imp 6680 95
all 6681
imp 6682 95
imp 109 6683
imp 6677 6684
all 6685
+ 6635 0
= 6687 113
imp 6688 95
all 6689
imp 6690 95
+ 6635 20
+ 6692 0
= 6693 136
imp 6694 95
all 6695
imp 6696 95
imp 109 6697
imp 6691 6698
all 6699
all 6700
spec 145 713 690
spec 6701 776 6702
spec 6686 0 6703
spec 6672 20 6704
= 566 616
imp 6706 95
all 6707
imp 6708 95
+ 702 0
= 6710 717
imp 6711 95
all 6712
imp 6713 95
+ 731 0
= 6715 737
imp 6716 95
all 6717
imp 6718 95
+ 619 0
= 6720 8
imp 6721 95
all 6722
imp 6723 95
+ 737 8
= 6661 6725
imp 6726 95
all 6727
imp 6728 95
imp 6724 6729
imp 6719 6730
+ 758 0
= 6732 1248
imp 6733 95
all 6734
imp 6735 95
+ 4933 0
+ 1248 8
= 6737 6738
imp 6739 95
all 6740
imp 6741 95
imp 109 6742
imp 6736 6743
all 6744
+ 6633 0
= 6746 113
imp 6747 95
all 6748
imp 6749 95
+ 6633 20
+ 6751 0
= 6752 136
imp 6753 95
all 6754
imp 6755 95
imp 109 6756
imp 6750 6757
all 6758
all 6759
spec 145 712 690
spec 6760 775 6761
spec 6745 563 6762
spec 6731 544 6763
+ 605 0
= 6765 519
imp 6766 95
all 6767
imp 6768 95
= 537 603
imp 6770 95
all 6771
imp 6772 95
= 618 363
imp 6774 95
all 6775
imp 6776 95
+ 730 0
= 6778 8
imp 6779 95
all 6780
imp 6781 95
+ 363 8
= 6715 6783
imp 6784 95
all 6785
imp 6786 95
imp 6782 6787
imp 6777 6788
= 634 628
imp 6790 95
all 6791
imp 6792 95
+ 3399 0
+ 628 8
= 6794 6795
imp 6796 95
all 6797
imp 6798 95
imp 109 6799
imp 6793 6800
all 6801
= 649 113
imp 6803 95
all 6804
imp 6805 95
+ 645 20
+ 6807 0
= 6808 136
imp 6809 95
all 6810
imp 6811 95
imp 109 6812
imp 6806 6813
all 6814
all 6815
spec 145 534 690
spec 6816 365 6817
spec 6802 550 6818
spec 6789 534 6819
= 534 365
spec 6130 365 6131
= 0 603
refl 365
law 6824
subst 6823 365 534 690 6825
mp 6821 6822 6826
mp 6773 6820 6827
imp 5166 6782
spec 111 550 690
spec 6829 534 6830
mp 551 6831 690
mp 6769 6828 6832
mp 6714 6764 6833
= 563 544
imp 4921 6724
spec 111 563 690
spec 6836 544 6837
= 0 616
refl 544
law 6840
subst 6839 544 563 690 6841
mp 6835 6838 6842
mp 6709 6834 6843
mp 6660 6705 6844
spec 111 0 690
spec 110 20 6846
refl 20
law 6848
subst 317 20 0 690 6849
mp 502 6847 6850
mp 410 6845 6851
mp 6605 6655 6852
mp 6161 6853 690
mp 6185 6600 6854
mp 6177 6179 6855
intro 6856
mp 6162 6170 6857
mp 211 6157 6858
intro 6859
intro 6860
intro 6861
intro 6862
gen 6863
gen 6864
gen 6865
gen 6866
gen 6867
gen 6868
spec 679 237 6869
spec 671 128 6870
spec 657 113 6871
spec 642 20 6872
spec 627 8 6873
spec 612 0 6874
mp 535 6875 690
mp 551 6876 690
mp 564 6877 690
mp 281 6878 690
intro 6879
= 11 614
imp 6881 95
all 6882
imp 6883 95
+ 8 613
s 6885
+ 6886 0
+ 614 614
= 6887 6888
imp 6889 95
all 6890
imp 6891 95
imp 6884 6892
+ 20 57
= 11 6894
imp 6895 95
all 6896
imp 6897 95
+ 8 20
s 6899
+ 6900 0
+ 6894 6894
= 6901 6902
imp 6903 95
all 6904
imp 6905 95
imp 6898 6906
all 6907
+ 6902 0
= 6909 6899
imp 6910 95
all 6911
imp 6912 95
imp 6913 95
+ 113 57
+ 6915 6915
+ 6916 0
= 6917 8
imp 6918 95
all 6919
imp 6920 95
imp 6921 95
= 10 6916
imp 6923 95
all 6924
imp 6925 95
imp 6922 6926
+ 8 57
+ 6928 6928
spec 233 6929 690
spec 6927 16 6930
+ 6894 6899
s 6932
+ 6933 0
= 6934 6932
imp 6935 95
all 6936
imp 6937 95
+ 6928 16
spec 173 6939 690
+ 8 6902
+ 6941 0
= 6942 6932
imp 6943 95
all 6944
imp 6945 95
= 6934 6941
imp 6947 95
all 6948
imp 6949 95
+ 20 113
+ 6915 6951
s 6952
+ 6953 0
+ 20 6916
= 6954 6955
imp 6956 95
all 6957
imp 6958 95
+ 6955 0
= 6960 8
imp 6961 95
all 6962
imp 6963 95
= 6954 8
imp 6965 95
all 6966
imp 6967 95
imp 6964 6968
imp 6959 6969
+ 113 128
+ 549 6971
s 6972
+ 6973 0
= 6974 20
imp 6975 95
all 6976
imp 6977 95
= 6974 8
imp 6979 95
all 6980
imp 6981 95
imp 109 6982
imp 6978 6983
all 6984
+ 0 6929
s 6939
spec 126 6987 690
spec 6985 6986 6988
spec 6970 6939 6989
+ 6987 1
= 6991 6986
spec 6948 1 690
+ 6933 1
= 6994 0
* 792 8
+ 6996 792
+ 61 6997
= 0 6941
= 6941 0
+ 803 1
+ 61 7001
+ 54 6997
+ 7002 7003
+ 7001 6997
= 7005 6997
+ 355 1
* 792 20
+ 7008 792
+ 7007 7009
= 7010 7009
+ 61 7007
+ 54 7009
+ 7012 7013
+ 61 7009
= 7014 7015
imp 7011 7016
imp 823 7017
+ 810 1
* 792 113
+ 7020 792
+ 7019 7021
= 7022 8
+ 61 7019
+ 54 7021
+ 7024 7025
= 7026 869
imp 7023 7027
imp 823 7028
all 7029
+ 811 1
* 792 128
+ 7032 792
+ 7031 7033
= 7034 8
+ 61 7031
+ 54 7033
+ 7036 7037
= 7038 372
imp 7035 7039
imp 874 7040
all 7041
all 7042
+ 1267 113
= 7044 8
+ 61 1267
+ 7046 908
= 7047 372
imp 7045 7048
imp 874 7049
all 7050
all 7051
all 7052
spec 924 7001 937
spec 7053 6997 7054
spec 7043 57 7055
spec 7030 6997 7056
spec 7018 0 7057
mp 823 7058 943
+ 1506 1161
= 7060 1161
imp 4323 7061
imp 4323 7062
= 4322 8
= 7060 1169
imp 7064 7065
imp 4323 7066
all 7067
= 7060 372
imp 7064 7069
imp 4333 7070
all 7071
all 7072
+ 1506 4339
= 7074 372
imp 2164 7075
imp 4333 7076
all 7077
all 7078
all 7079
spec 4354 1 4355
spec 7080 792 7081
spec 7073 792 7082
spec 7068 792 7083
spec 7063 8 7084
mp 4323 7085 4361
mp 4323 7086 4361
mp 7006 7059 7087
= 6929 7003
= 0 7002
+ 788 7007
= 8 7091
= 6902 0
+ 7091 0
= 6941 7094
imp 7093 7095
imp 7092 7096
= 6916 0
= 6955 11
imp 7098 7099
imp 40 7100
all 7101
spec 351 0 690
spec 350 6929 7103
spec 7102 7002 7104
spec 7097 7003 7105
= 0 7091
= 7091 0
+ 0 7001
+ 8 7007
= 7110 11
= 7007 0
= 7007 2
refl 7001
law 7114
subst 7113 803 1 2578 7115
subst 7112 1344 1 2533 7116
refl 7109
law 7118
subst 7111 7001 1 7117 7119
+ 0 7007
= 7091 7121
refl 7002
law 7123
subst 7122 61 0 3464 7124
subst 7108 7109 2 7120 7125
subst 7108 2 0 3414 7126
subst 7107 7002 0 7127 7124
mp 7090 7106 7128
+ 788 57
+ 54 7130
+ 7131 7131
+ 7130 7130
= 7133 6997
+ 789 57
+ 7135 7135
= 7136 7009
+ 54 7135
+ 7138 7138
= 7139 7013
imp 7137 7140
imp 1345 7141
+ 790 57
+ 7143 7143
= 7144 8
+ 54 7143
+ 7146 7146
= 7147 1359
imp 7145 7148
imp 1345 7149
all 7150
+ 791 57
+ 7152 7152
= 7153 8
+ 54 7152
+ 7155 7155
= 7156 372
imp 7154 7157
imp 1364 7158
all 7159
all 7160
+ 1557 113
= 7162 8
+ 54 1557
+ 7164 908
= 7165 372
imp 7163 7166
imp 1364 7167
all 7168
all 7169
all 7170
spec 1392 7130 1393
spec 7171 7130 7172
spec 7161 1 7173
spec 7151 6997 7174
spec 7142 0 7175
mp 1345 7176 1399
spec 1833 8 1866
mp 1828 7178 1876
mp 1828 7179 1876
mp 7134 7177 7180
= 6928 7131
+ 803 7135
= 6894 7183
= 6894 0
+ 7183 0
= 6902 7186
imp 7185 7187
imp 7184 7188
= 6915 8
= 6915 0
= 6916 11
imp 7191 7192
imp 7190 7193
all 7194
= 549 8
+ 549 20
= 7197 11
imp 281 7198
imp 7196 7199
all 7200
all 7201
spec 351 6928 690
spec 7202 6928 7203
spec 7195 7131 7204
spec 7189 7131 7205
+ 788 1
+ 54 7207
+ 803 57
+ 54 7209
+ 7208 7210
+ 7207 7209
= 7212 7130
+ 789 1
+ 355 57
+ 7214 7215
= 7216 7135
+ 54 7214
+ 54 7215
+ 7218 7219
= 7220 7138
imp 7217 7221
imp 1345 7222
+ 790 1
+ 810 57
+ 7224 7225
= 7226 8
+ 54 7224
+ 54 7225
+ 7228 7229
= 7230 1359
imp 7227 7231
imp 1345 7232
all 7233
+ 791 1
+ 811 57
+ 7235 7236
= 7237 8
+ 54 7235
+ 54 7236
+ 7239 7240
= 7241 372
imp 7238 7242
imp 1364 7243
all 7244
all 7245
+ 2678 113
= 7247 8
+ 54 2678
+ 7249 908
= 7250 372
imp 7248 7251
imp 1364 7252
all 7253
all 7254
all 7255
spec 1392 7207 1393
spec 7256 7209 7257
spec 7246 1 7258
spec 7234 7130 7259
spec 7223 0 7260
mp 1345 7261 1399
spec 2930 8 2950
mp 823 7263 943
mp 948 7264 1016
mp 7213 7262 7265
= 57 7210
= 8 7208
+ 803 7214
= 20 7269
+ 7269 0
= 6894 7271
imp 2963 7272
imp 7270 7273
= 6915 11
imp 2963 7275
imp 280 7276
all 7277
= 134 11
imp 281 7279
imp 622 7280
all 7281
all 7282
spec 351 8 690
spec 7283 57 7284
spec 7278 7208 7285
spec 7274 7210 7286
= 0 7269
= 7269 0
+ 1 7207
+ 1 7214
= 7291 5
= 7214 0
= 7214 2
refl 7207
law 7295
subst 7294 788 8 3817 7296
subst 7293 3807 8 3809 7297
refl 7290
law 7299
subst 7292 7207 8 7298 7300
+ 0 7214
= 7269 7302
refl 7208
law 7304
subst 7303 54 1 2589 7305
subst 7289 7290 3801 7301 7306
subst 7289 3801 8 3802 7307
subst 7288 7208 8 7308 7305
mp 7268 7287 7309
= 57 7209
spec 3070 7209 3072
spec 3076 57 3082
mp 3114 7313 3125
mp 7311 7312 7314
mp 7267 7310 7315
subst 7185 7211 7131 7266 7316
mp 7182 7206 7317
mp 7182 7318 7317
subst 7093 7132 7003 7181 7319
mp 7089 7129 7320
subst 7000 7004 6998 7088 7321
refl 6986
law 7323
subst 6999 6986 6998 7322 7324
+ 54 7001
+ 6998 7326
+ 6997 7001
= 7328 6997
+ 7009 7007
= 7330 7009
+ 54 7007
+ 7015 7332
= 7333 7015
imp 7331 7334
imp 823 7335
+ 7021 7019
= 7337 8
+ 61 7021
+ 54 7019
+ 7339 7340
= 7341 869
imp 7338 7342
imp 823 7343
all 7344
+ 7033 7031
= 7346 8
+ 61 7033
+ 54 7031
+ 7348 7349
= 7350 372
imp 7347 7351
imp 874 7352
all 7353
all 7354
+ 804 113
= 7356 8
+ 61 804
+ 7358 908
= 7359 372
imp 7357 7360
imp 874 7361
all 7362
all 7363
all 7364
spec 924 6997 937
spec 7365 7001 7366
spec 7355 57 7367
spec 7345 6997 7368
spec 7336 0 7369
mp 823 7370 943
spec 1510 8 1523
mp 1159 7372 1216
mp 1159 7373 1216
mp 7329 7371 7374
= 1 7326
= 6987 6998
+ 788 7009
= 6933 7378
+ 7378 0
= 6994 7380
imp 4110 7381
imp 7379 7382
= 6953 8
+ 6953 1
= 7385 11
imp 4110 7386
imp 7384 7387
all 7388
= 6973 8
+ 6973 20
= 7391 11
imp 281 7392
imp 7390 7393
all 7394
all 7395
spec 351 6987 690
spec 7396 1 7397
spec 7389 6998 7398
spec 7383 7326 7399
= 6933 0
+ 57 6939
+ 57 6932
= 7403 0
+ 6996 57
+ 61 7405
+ 7210 7406
+ 7209 7405
= 7408 6997
+ 7008 57
+ 7215 7410
= 7411 7009
+ 61 7410
+ 7219 7413
= 7414 7015
imp 7412 7415
imp 948 7416
+ 7020 57
+ 7225 7418
= 7419 8
+ 61 7418
+ 7229 7421
= 7422 869
imp 7420 7423
imp 948 7424
all 7425
+ 7032 57
+ 7236 7427
= 7428 8
+ 61 7427
+ 7240 7430
= 7431 372
imp 7429 7432
imp 967 7433
all 7434
all 7435
+ 813 113
= 7437 8
+ 54 813
+ 7439 981
= 7440 372
imp 7438 7441
imp 967 7442
all 7443
all 7444
all 7445
spec 997 7209 1010
spec 7446 7405 7447
spec 7436 57 7448
spec 7426 6997 7449
spec 7417 0 7450
mp 948 7451 1016
+ 1160 57
+ 1162 7453
= 7454 1161
imp 1828 7455
imp 4323 7456
= 7454 1169
imp 1834 7458
imp 4323 7459
all 7460
= 7454 372
imp 1834 7462
imp 4333 7463
all 7464
all 7465
spec 4346 57 4356
spec 7466 792 7467
spec 7461 792 7468
spec 7457 8 7469
mp 4323 7470 4361
mp 1828 7471 1876
mp 7409 7452 7472
= 6939 7406
+ 803 7215
= 57 7475
= 6932 0
+ 7475 0
= 7403 7478
imp 7477 7479
imp 7476 7480
= 6952 0
+ 57 6952
= 7483 11
imp 7482 7484
imp 3783 7485
all 7486
spec 3792 6939 3793
spec 7487 7210 7488
spec 7481 7406 7489
mp 7267 7490 7315
+ 61 7207
+ 7131 7492
+ 7130 7207
= 7494 7405
+ 7135 7214
= 7496 7410
+ 61 7214
+ 7138 7498
= 7499 7413
imp 7497 7500
imp 948 7501
+ 7143 7224
= 7503 8
+ 61 7224
+ 7146 7505
= 7506 869
imp 7504 7507
imp 948 7508
all 7509
+ 7152 7235
= 7511 8
+ 61 7235
+ 7155 7513
= 7514 372
imp 7512 7515
imp 967 7516
all 7517
all 7518
+ 7164 981
= 7520 372
imp 7163 7521
imp 967 7522
all 7523
all 7524
all 7525
spec 997 7130 1010
spec 7526 7207 7527
spec 7519 57 7528
spec 7510 7405 7529
spec 7502 0 7530
mp 948 7531 1016
+ 1829 2926
= 7533 7453
imp 823 7534
imp 1828 7535
= 7533 1169
imp 3357 7537
imp 1828 7538
all 7539
= 7533 372
imp 3357 7541
imp 1839 7542
all 7543
all 7544
spec 1853 1 1863
spec 7545 792 7546
spec 7540 57 7547
spec 7536 8 7548
mp 1828 7549 1876
mp 823 7550 943
mp 7495 7532 7551
= 16 7492
= 6899 0
= 6932 7186
imp 7554 7555
imp 7184 7556
= 6951 0
= 6952 11
imp 7558 7559
imp 7190 7560
all 7561
spec 7202 16 7203
spec 7562 7131 7563
spec 7557 7492 7564
mp 7182 7565 7317
+ 7002 7208
+ 7001 7207
= 7568 7207
+ 7007 7214
= 7570 7214
+ 7012 7218
= 7572 7498
imp 7571 7573
imp 823 7574
+ 7019 7224
= 7576 8
+ 7024 7228
= 7578 869
imp 7577 7579
imp 823 7580
all 7581
+ 7031 7235
= 7583 8
+ 7036 7239
= 7585 372
imp 7584 7586
imp 874 7587
all 7588
all 7589
spec 7053 7207 7054
spec 7590 57 7591
spec 7582 7207 7592
spec 7575 0 7593
mp 823 7594 943
spec 5796 8 5808
mp 948 7596 1016
mp 1345 7597 1399
mp 7569 7595 7598
= 6899 7094
imp 281 7600
imp 7092 7601
= 6951 11
imp 607 7603
imp 40 7604
all 7605
spec 350 8 7103
spec 7606 7002 7607
spec 7602 7208 7608
mp 7090 7609 7128
mp 7268 7610 7309
subst 7554 7567 7492 7599 7611
mp 7553 7566 7612
subst 7477 7493 7406 7552 7613
mp 7474 7491 7614
subst 7404 7407 6998 7473 7615
spec 353 6939 690
subst 7401 7402 6998 7616 7617
mp 7377 7400 7618
= 1 7001
spec 5857 7001 5858
spec 5862 1 5863
mp 5880 7622 5886
mp 7620 7621 7623
mp 7376 7619 7624
subst 6995 7327 6998 7375 7625
subst 6995 6998 6986 7325 7626
mp 6992 6993 7627
intro 7628
mp 6950 6990 7629
= 28 6915
imp 7631 95
all 7632
imp 7633 95
+ 6915 8
= 6960 7635
imp 7636 95
all 7637
imp 7638 95
imp 6921 7639
imp 7634 7640
= 114 549
imp 7642 95
all 7643
imp 7644 95
+ 345 0
= 7646 550
imp 7647 95
all 7648
imp 7649 95
imp 109 7650
imp 7645 7651
all 7652
spec 145 0 690
spec 144 6928 7654
spec 7653 6929 7655
spec 7641 16 7656
mp 6898 7657 690
mp 6913 7658 690
mp 6946 7630 7659
mp 6938 6940 7660
intro 7661
mp 6914 6931 7662
intro 7663
gen 7664
gen 7665
spec 6908 237 7666
spec 6893 113 7667
mp 584 7668 690
mp 578 690 7669
mp 281 6880 7670
intro 7671
imp 620 95
all 7673
imp 7674 95
imp 559 7675
= 618 6885
+ 20 629
= 634 7678
imp 7679 95
all 7680
imp 7681 95
imp 7677 7682
all 7683
+ 6894 0
= 7685 6899
+ 6915 0
= 7687 6951
imp 7688 95
all 7689
imp 7690 95
imp 7686 7691
all 7692
all 7693
s 6951
+ 7695 0
= 7696 6915
imp 7697 95
all 7698
imp 7699 95
imp 7700 95
s 6971
+ 7702 0
= 7703 8
imp 7704 95
all 7705
imp 7706 95
imp 7707 95
= 11 6971
imp 7709 95
all 7710
imp 7711 95
imp 7708 7712
spec 343 6899 690
spec 7713 6894 7714
+ 6951 6915
s 7716
+ 7717 0
= 7718 7716
imp 7719 95
all 7720
imp 7721 95
+ 6899 6894
spec 173 7723 690
+ 7635 7695
+ 7725 0
= 7726 7716
imp 7727 95
all 7728
imp 7729 95
= 7718 7725
imp 7731 95
all 7732
imp 7733 95
+ 6971 549
s 7735
+ 7736 0
+ 7197 7702
= 7737 7738
imp 7739 95
all 7740
imp 7741 95
+ 7738 0
= 7743 8
imp 7744 95
all 7745
imp 7746 95
= 7737 8
imp 7748 95
all 7749
imp 7750 95
imp 7747 7751
imp 7742 7752
+ 128 237
+ 7754 534
s 7755
+ 7756 0
= 7757 20
imp 7758 95
all 7759
imp 7760 95
= 7757 8
imp 7762 95
all 7763
imp 7764 95
imp 109 7765
imp 7761 7766
all 7767
+ 7685 6900
s 7723
spec 126 7770 690
spec 7768 7769 7771
spec 7753 7723 7772
+ 7770 0
= 7774 7769
spec 7732 0 690
+ 7717 8
= 7777 0
+ 61 7378
= 0 7725
= 7725 0
+ 61 7183
+ 788 7135
+ 54 7783
+ 7782 7784
+ 7183 7783
= 7786 7378
+ 355 7143
+ 789 7143
+ 7788 7789
+ 789 7021
= 7790 7791
+ 61 7788
+ 54 7789
+ 7793 7794
+ 61 7791
= 7795 7796
imp 7792 7797
imp 823 7798
+ 810 7152
+ 790 7152
+ 7800 7801
= 7802 8
+ 61 7800
+ 54 7801
+ 7804 7805
= 7806 869
imp 7803 7807
imp 823 7808
all 7809
+ 1563 1558
= 7811 8
+ 61 1563
+ 54 1558
+ 7813 7814
= 7815 372
imp 7812 7816
imp 874 7817
all 7818
all 7819
+ 1576 113
= 7821 8
+ 61 1576
+ 7823 908
= 7824 372
imp 7822 7825
imp 874 7826
all 7827
all 7828
all 7829
spec 924 7183 937
spec 7830 7783 7831
spec 7820 57 7832
spec 7810 7378 7833
spec 7799 0 7834
mp 823 7835 943
= 7144 7021
+ 61 7143
+ 7146 7838
= 7839 7339
imp 7837 7840
imp 948 7841
+ 61 7152
+ 7155 7843
= 7844 869
imp 7154 7845
imp 948 7846
all 7847
= 1782 8
+ 61 1557
+ 7164 7850
= 7851 372
imp 7849 7852
imp 967 7853
all 7854
all 7855
+ 1571 113
= 7857 8
+ 1787 981
= 7859 372
imp 7858 7860
imp 967 7861
all 7862
all 7863
all 7864
spec 997 7135 1010
spec 7865 7135 7866
spec 7856 57 7867
spec 7848 7009 7868
spec 7842 8 7869
mp 948 7870 1016
spec 1833 20 1866
mp 1828 7872 1876
mp 1828 7873 1876
mp 7137 7871 7874
mp 7787 7836 7875
= 6900 7784
= 7685 7782
+ 788 7788
= 7635 7879
= 7695 0
+ 7879 0
= 7725 7882
imp 7881 7883
imp 7880 7884
= 7197 8
= 7702 0
= 7738 11
imp 7887 7888
imp 7886 7889
all 7890
+ 534 113
= 7892 8
+ 7892 20
= 7894 11
imp 281 7895
imp 7893 7896
all 7897
all 7898
spec 351 7685 690
spec 7899 6900 7900
spec 7891 7782 7901
spec 7885 7784 7902
= 7635 0
+ 54 7183
+ 803 7007
+ 61 7906
+ 7905 7907
+ 7183 7906
= 7909 7183
+ 355 7019
+ 7788 7911
= 7912 7788
+ 54 7788
+ 61 7911
+ 7914 7915
= 7916 7793
imp 7913 7917
imp 948 7918
+ 810 7031
+ 7800 7920
= 7921 8
+ 54 7800
+ 61 7920
+ 7923 7924
= 7925 869
imp 7922 7926
imp 948 7927
all 7928
= 3277 8
+ 54 1563
+ 61 1268
+ 7931 7932
= 7933 372
imp 7930 7934
imp 967 7935
all 7936
all 7937
+ 1742 981
= 7939 372
imp 7822 7940
imp 967 7941
all 7942
all 7943
all 7944
spec 997 7183 1010
spec 7945 7906 7946
spec 7938 57 7947
spec 7929 7183 7948
spec 7919 0 7949
mp 948 7950 1016
+ 7135 7007
= 7952 7135
+ 7143 7019
= 7954 7143
+ 7146 7340
= 7956 7146
imp 7955 7957
imp 1345 7958
+ 7152 7031
= 7960 8
+ 7155 7349
= 7962 1359
imp 7961 7963
imp 1345 7964
all 7965
= 3316 8
+ 54 1267
+ 7164 7968
= 7969 372
imp 7967 7970
imp 1364 7971
all 7972
all 7973
+ 1787 908
= 7975 372
imp 7858 7976
imp 1364 7977
all 7978
all 7979
all 7980
spec 1392 7135 1393
spec 7981 7007 7982
spec 7974 1 7983
spec 7966 7135 7984
spec 7959 8 7985
mp 1345 7986 1399
spec 3356 20 3377
mp 823 7988 943
mp 823 7989 943
mp 7953 7987 7990
mp 7910 7951 7991
= 0 7907
= 6894 7905
+ 803 7788
= 6915 7995
+ 7995 0
= 7635 7997
imp 105 7998
imp 7996 7999
= 534 8
= 605 11
imp 281 8002
imp 8001 8003
all 8004
all 8005
spec 351 6894 690
spec 8006 0 8007
spec 7201 7905 8008
spec 8000 7907 8009
+ 54 7269
+ 54 7475
+ 8011 8012
+ 7269 7475
= 8014 7183
+ 355 7224
+ 355 7225
+ 8016 8017
= 8018 7788
+ 54 8016
+ 54 8017
+ 8020 8021
= 8022 7914
imp 8019 8023
imp 1345 8024
+ 810 7235
+ 810 7236
+ 8026 8027
= 8028 8
+ 54 8026
+ 54 8027
+ 8030 8031
= 8032 1359
imp 8029 8033
imp 1345 8034
all 8035
= 2842 8
+ 54 2679
+ 54 814
+ 8038 8039
= 8040 372
imp 8037 8041
imp 1364 8042
all 8043
all 8044
+ 2690 113
= 8046 8
+ 2846 908
= 8048 372
imp 8047 8049
imp 1364 8050
all 8051
all 8052
all 8053
spec 1392 7269 1393
spec 8054 7475 8055
spec 8045 1 8056
spec 8036 7183 8057
spec 8025 0 8058
mp 1345 8059 1399
= 7226 7143
= 7230 7146
imp 8061 8062
imp 1345 8063
= 7241 1359
imp 7238 8065
imp 1345 8066
all 8067
= 2884 8
+ 7249 7439
= 8070 372
imp 8069 8071
imp 1364 8072
all 8073
all 8074
+ 2689 113
= 8076 8
+ 2888 908
= 8078 372
imp 8077 8079
imp 1364 8080
all 8081
all 8082
all 8083
spec 1392 7214 1393
spec 8084 7215 8085
spec 8075 1 8086
spec 8068 7135 8087
spec 8064 8 8088
mp 1345 8089 1399
spec 2930 20 2950
mp 823 8091 943
mp 948 8092 1016
mp 7217 8090 8093
mp 8015 8060 8094
= 57 8012
= 20 8011
+ 803 8016
= 113 8098
+ 8098 0
= 6915 8100
imp 2963 8101
imp 8099 8102
= 549 11
imp 2963 8104
imp 622 8105
all 8106
+ 237 20
= 8108 11
imp 281 8109
imp 5823 8110
all 8111
all 8112
spec 351 20 690
spec 8113 57 8114
spec 8107 8011 8115
spec 8103 8012 8116
= 0 8098
= 8098 0
+ 1 7269
+ 1 8016
= 8121 5
= 8016 0
+ 1 7224
= 8124 5
= 7224 0
= 7224 2
refl 7214
law 8128
subst 8127 789 20 3499 8129
subst 8126 3489 20 3491 8130
refl 7291
law 8132
subst 8125 7214 20 8131 8133
+ 0 7224
= 8016 8135
refl 7269
law 8137
subst 8136 803 1 2578 8138
subst 8123 7291 3479 8134 8139
subst 8123 3479 20 3480 8140
refl 8120
law 8142
subst 8122 7269 20 8141 8143
+ 0 8016
= 8098 8145
refl 8011
law 8147
subst 8146 54 1 2589 8148
subst 8119 8120 3479 8144 8149
subst 8119 3479 20 3480 8150
subst 8118 8011 20 8151 8148
mp 8097 8117 8152
spec 3070 7475 3072
= 57 7215
spec 3076 7215 3082
spec 3086 57 3092
mp 3114 8157 3125
mp 8155 8156 8158
mp 7476 8154 8159
mp 8096 8153 8160
subst 7191 8013 7905 8095 8161
mp 7994 8010 8162
+ 788 7911
= 0 8164
= 8164 0
+ 0 7906
+ 8 7911
= 8168 11
= 7911 0
+ 1 7007
+ 1 7019
= 8172 5
= 7019 0
= 7019 2
refl 7007
law 8176
subst 8175 355 1 2567 8177
subst 8174 1344 1 2533 8178
refl 8171
law 8180
subst 8173 7007 1 8179 8181
+ 0 7019
= 7911 8183
refl 7906
law 8185
subst 8184 803 1 2578 8186
subst 8170 8171 1344 8182 8187
subst 8170 1344 1 2533 8188
refl 8167
law 8190
subst 8169 7906 1 8189 8191
+ 0 7911
= 8164 8193
refl 7907
law 8195
subst 8194 61 0 3464 8196
subst 8166 8167 2 8192 8197
subst 8166 2 0 3414 8198
subst 8165 7907 0 8199 8196
mp 7993 8163 8200
subst 7904 7908 7782 7992 8201
mp 7878 7903 8202
+ 57 6899
+ 57 6951
= 8205 0
+ 788 7214
+ 54 8207
+ 8012 8208
+ 7475 8207
= 8210 7783
+ 789 7224
+ 8017 8212
= 8213 7789
+ 54 8212
+ 8021 8215
= 8216 7794
imp 8214 8217
imp 1345 8218
+ 790 7235
+ 8027 8220
= 8221 8
+ 54 8220
+ 8031 8223
= 8224 1359
imp 8222 8225
imp 1345 8226
all 8227
+ 791 2678
+ 814 8229
= 8230 8
+ 54 8229
+ 8039 8232
= 8233 372
imp 8231 8234
imp 1364 8235
all 8236
all 8237
+ 833 113
= 8239 8
+ 1069 908
= 8241 372
imp 8240 8242
imp 1364 8243
all 8244
all 8245
all 8246
spec 1392 7475 1393
spec 8247 8207 8248
spec 8238 1 8249
spec 8228 7783 8250
spec 8219 0 8251
mp 1345 8252 1399
+ 7215 7214
= 8254 7135
+ 7225 7224
= 8256 7143
+ 7229 7505
= 8258 7838
imp 8257 8259
imp 948 8260
+ 7236 7235
= 8262 8
+ 7240 7513
= 8264 869
imp 8263 8265
imp 948 8266
all 8267
+ 813 2678
= 8269 8
+ 61 2678
+ 7439 8271
= 8272 372
imp 8270 8273
imp 967 8274
all 8275
all 8276
+ 832 113
= 8278 8
+ 1115 981
= 8280 372
imp 8279 8281
imp 967 8282
all 8283
all 8284
all 8285
spec 997 7215 1010
spec 8286 7214 8287
spec 8277 57 8288
spec 8268 7135 8289
spec 8261 8 8290
mp 948 8291 1016
+ 1162 2926
= 8293 1829
imp 823 8294
imp 948 8295
= 8293 869
imp 3357 8297
imp 948 8298
all 8299
= 8293 372
imp 3357 8301
imp 967 8302
all 8303
all 8304
+ 1162 981
= 8306 372
imp 1846 8307
imp 967 8308
all 8309
all 8310
all 8311
spec 997 57 1010
spec 8312 1 8313
spec 8305 57 8314
spec 8300 57 8315
spec 8296 20 8316
mp 948 8317 1016
mp 823 8318 943
mp 8255 8292 8319
mp 8211 8253 8320
= 6899 8208
+ 803 8017
= 57 8323
+ 8323 0
= 8205 8325
imp 7558 8326
imp 8324 8327
= 6971 0
+ 57 6971
= 8330 11
imp 8329 8331
imp 3783 8332
all 8333
spec 3792 6899 3793
spec 8334 8012 8335
spec 8328 8208 8336
mp 8096 8337 8160
+ 54 7091
+ 8339 8011
+ 7091 7269
= 8341 8207
+ 789 7019
+ 8343 8016
= 8344 8212
+ 54 8343
+ 8346 8020
= 8347 8215
imp 8345 8348
imp 1345 8349
+ 790 7031
+ 8351 8026
= 8352 8
+ 54 8351
+ 8354 8030
= 8355 1359
imp 8353 8356
imp 1345 8357
all 8358
+ 1911 2679
= 8360 8
+ 54 1911
+ 8362 8038
= 8363 372
imp 8361 8364
imp 1364 8365
all 8366
all 8367
+ 1920 113
= 8369 8
+ 2380 908
= 8371 372
imp 8370 8372
imp 1364 8373
all 8374
all 8375
all 8376
spec 1392 7091 1393
spec 8377 7269 8378
spec 8368 1 8379
spec 8359 8207 8380
spec 8350 0 8381
mp 1345 8382 1399
= 7576 7224
= 7578 7505
imp 8384 8385
imp 823 8386
= 7585 869
imp 7584 8388
imp 823 8389
all 8390
= 5756 8
+ 7046 7249
= 8393 372
imp 8392 8394
imp 874 8395
all 8396
all 8397
+ 1278 113
= 8399 8
+ 2111 908
= 8401 372
imp 8400 8402
imp 874 8403
all 8404
all 8405
all 8406
spec 924 7007 937
spec 8407 7214 8408
spec 8398 57 8409
spec 8391 7214 8410
spec 8387 8 8411
mp 823 8412 943
spec 5796 20 5808
mp 948 8414 1016
mp 1345 8415 1399
mp 7571 8413 8416
mp 8342 8383 8417
= 8 8339
+ 803 8343
= 20 8420
+ 8420 0
= 6951 8422
imp 607 8423
imp 8421 8424
= 6971 11
imp 621 8426
imp 280 8427
all 8428
spec 7283 20 7284
spec 8429 8339 8430
spec 8425 8011 8431
= 0 8420
= 8420 0
+ 1 7091
+ 1 8343
= 8436 5
= 8343 0
+ 20 7019
= 8439 28
refl 7110
law 8441
subst 8440 7007 1 8179 8442
= 8343 8183
refl 7091
law 8445
subst 8444 788 8 3817 8446
subst 8438 7110 3807 8443 8447
subst 8438 3807 8 3809 8448
refl 8435
law 8450
subst 8437 7091 8 8449 8451
+ 0 8343
= 8420 8453
refl 8339
law 8455
subst 8454 54 1 2589 8456
subst 8434 8435 3801 8452 8457
subst 8434 3801 8 3802 8458
subst 8433 8339 8 8459 8456
mp 8419 8432 8460
mp 8097 8461 8152
subst 7558 8340 8208 8418 8462
mp 8322 8338 8463
subst 8206 8209 7784 8321 8464
spec 353 6899 690
subst 7881 8204 7784 8465 8466
mp 7877 8203 8467
subst 7781 7785 7779 7876 8468
refl 7769
law 8470
subst 7780 7769 7779 8469 8471
+ 54 7378
+ 8473 7907
+ 7378 7906
= 8475 7378
+ 7791 7911
= 8477 7791
+ 54 7791
+ 8479 7915
= 8480 7796
imp 8478 8481
imp 948 8482
+ 790 7033
+ 8484 7920
= 8485 8
+ 54 8484
+ 8487 7924
= 8488 869
imp 8486 8489
imp 948 8490
all 8491
= 1444 8
+ 54 805
+ 8494 7932
= 8495 372
imp 8493 8496
imp 967 8497
all 8498
all 8499
+ 827 113
= 8501 8
+ 54 827
+ 8503 981
= 8504 372
imp 8502 8505
imp 967 8506
all 8507
all 8508
all 8509
spec 997 7378 1010
spec 8510 7906 8511
spec 8500 57 8512
spec 8492 7378 8513
spec 8483 0 8514
mp 948 8515 1016
= 7337 7021
= 7341 7339
imp 8517 8518
imp 823 8519
= 7350 869
imp 7347 8521
imp 823 8522
all 8523
= 1475 8
+ 7358 7968
= 8526 372
imp 8525 8527
imp 874 8528
all 8529
all 8530
+ 826 113
= 8532 8
+ 1114 908
= 8534 372
imp 8533 8535
imp 874 8536
all 8537
all 8538
all 8539
spec 924 7009 937
spec 8540 7007 8541
spec 8531 57 8542
spec 8524 7009 8543
spec 8520 8 8544
mp 823 8545 943
spec 1510 20 1523
mp 1159 8547 1216
mp 1159 8548 1216
mp 7331 8546 8549
mp 8476 8516 8550
= 7770 8473
+ 803 7791
= 7717 8553
+ 8553 0
= 7777 8555
imp 105 8556
imp 8554 8557
= 7736 8
+ 7736 20
= 8560 11
imp 281 8561
imp 8559 8562
all 8563
= 7756 8
+ 7756 20
= 8566 11
imp 281 8567
imp 8565 8568
all 8569
all 8570
spec 351 7770 690
spec 8571 0 8572
spec 8564 8473 8573
spec 8558 7907 8574
= 7717 0
+ 57 7723
+ 57 7716
= 8578 0
+ 788 7410
+ 54 8580
+ 8012 8581
+ 7475 8580
= 8583 7378
+ 789 7418
+ 8017 8585
= 8586 7791
+ 54 8585
+ 8021 8588
= 8589 8479
imp 8587 8590
imp 1345 8591
+ 790 7427
+ 8027 8593
= 8594 8
+ 54 8593
+ 8031 8596
= 8597 1359
imp 8595 8598
imp 1345 8599
all 8600
+ 793 57
+ 791 8602
+ 814 8603
= 8604 8
+ 54 8603
+ 8039 8606
= 8607 372
imp 8605 8608
imp 1364 8609
all 8610
all 8611
spec 8247 8580 8248
spec 8612 1 8613
spec 8601 7378 8614
spec 8592 0 8615
mp 1345 8616 1399
= 7419 7021
= 7422 7339
imp 8618 8619
imp 948 8620
= 7431 869
imp 7429 8622
imp 948 8623
all 8624
+ 813 8602
= 8626 8
+ 61 8602
+ 7439 8628
= 8629 372
imp 8627 8630
imp 967 8631
all 8632
all 8633
spec 8286 7410 8287
spec 8634 57 8635
spec 8625 7009 8636
spec 8621 8 8637
mp 948 8638 1016
spec 7457 20 7469
mp 4323 8640 4361
mp 1828 8641 1876
mp 7412 8639 8642
mp 8584 8617 8643
= 7723 8581
= 7716 0
= 8578 8325
imp 8646 8647
imp 8324 8648
= 7735 0
+ 57 7735
= 8651 11
imp 8650 8652
imp 3783 8653
all 8654
spec 3792 7723 3793
spec 8655 8012 8656
spec 8649 8581 8657
mp 8096 8658 8160
+ 8208 7905
+ 8207 7183
= 8661 8580
+ 8212 7788
= 8663 8585
+ 8215 7914
= 8665 8588
imp 8664 8666
imp 1345 8667
+ 8220 7800
= 8669 8
+ 8223 7923
= 8671 1359
imp 8670 8672
imp 1345 8673
all 8674
+ 8229 1563
= 8676 8
+ 8232 7931
= 8678 372
imp 8677 8679
imp 1364 8680
all 8681
all 8682
+ 824 2689
+ 8684 113
= 8685 8
+ 54 8684
+ 8687 908
= 8688 372
imp 8686 8689
imp 1364 8690
all 8691
all 8692
all 8693
spec 1392 8207 1393
spec 8694 7183 8695
spec 8683 1 8696
spec 8675 8580 8697
spec 8668 0 8698
mp 1345 8699 1399
+ 7214 7135
= 8701 7410
+ 7224 7143
= 8703 7418
+ 7505 7146
= 8705 7421
imp 8704 8706
imp 823 8707
+ 7235 7152
= 8709 8
+ 7513 7155
= 8711 869
imp 8710 8712
imp 823 8713
all 8714
+ 2678 1557
= 8716 8
+ 8271 7164
= 8718 372
imp 8717 8719
imp 874 8720
all 8721
all 8722
+ 61 2689
+ 8724 908
= 8725 372
imp 8077 8726
imp 874 8727
all 8728
all 8729
all 8730
spec 924 7214 937
spec 8731 7135 8732
spec 8723 57 8733
spec 8715 7410 8734
spec 8708 8 8735
mp 823 8736 943
+ 2926 1829
= 8738 7453
imp 948 8739
imp 1828 8740
= 8738 1169
imp 2153 8742
imp 1828 8743
all 8744
= 8738 372
imp 2153 8746
imp 1839 8747
all 8748
all 8749
+ 2926 981
= 8751 372
imp 2164 8752
imp 1839 8753
all 8754
all 8755
all 8756
spec 1861 1 1862
spec 8757 57 8758
spec 8750 792 8759
spec 8745 57 8760
spec 8741 20 8761
mp 1828 8762 1876
mp 948 8763 1016
mp 8702 8737 8764
mp 8662 8700 8765
+ 803 8212
= 6951 8767
+ 8767 0
= 7716 8769
imp 7191 8770
imp 8768 8771
= 6971 8
= 549 0
= 7735 11
imp 8774 8775
imp 8773 8776
all 8777
= 7754 8
+ 7754 20
= 8780 11
imp 281 8781
imp 8779 8782
all 8783
all 8784
spec 351 6899 690
spec 8785 6894 8786
spec 8778 8208 8787
spec 8772 7905 8788
mp 8322 8789 8463
mp 7994 8790 8162
subst 8646 8660 8581 8766 8791
mp 8645 8659 8792
subst 8579 8582 8473 8644 8793
spec 353 7723 690
subst 8576 8577 8473 8794 8795
mp 8552 8575 8796
mp 7993 8797 8200
subst 7778 8474 7779 8551 8798
subst 7778 7779 7769 8472 8799
mp 7775 7776 8800
intro 8801
mp 7734 7773 8802
+ 7635 0
= 8804 6951
imp 8805 95
all 8806
imp 8807 95
+ 7197 0
= 8809 6971
imp 8810 95
all 8811
imp 8812 95
+ 6971 8
= 7743 8814
imp 8815 95
all 8816
imp 8817 95
imp 7707 8818
imp 8813 8819
+ 7892 0
= 8821 7754
imp 8822 95
all 8823
imp 8824 95
+ 7894 0
+ 7754 8
= 8826 8827
imp 8828 95
all 8829
imp 8830 95
imp 109 8831
imp 8825 8832
all 8833
+ 519 128
+ 8835 0
= 8836 113
imp 8837 95
all 8838
imp 8839 95
+ 8835 20
+ 8841 0
= 8842 136
imp 8843 95
all 8844
imp 8845 95
imp 109 8846
imp 8840 8847
all 8848
all 8849
spec 145 7685 690
spec 8850 6899 8851
spec 8834 6900 8852
spec 8820 6894 8853
= 8809 8
imp 8855 95
all 8856
imp 8857 95
imp 7904 8858
spec 111 7685 690
spec 8859 6899 8860
mp 7686 8861 690
mp 8808 8854 8862
mp 7700 8863 690
mp 7730 8803 8864
mp 7722 7724 8865
intro 8866
mp 7701 7715 8867
intro 8868
gen 8869
gen 8870
gen 8871
spec 7694 237 8872
spec 7684 113 8873
spec 7676 0 8874
mp 564 8875 690
mp 562 690 8876
mp 579 7672 8877
intro 8878
+ 238 0
= 8880 519
imp 8881 95
all 8882
imp 8883 95
s 362
+ 8885 0
= 8886 614
imp 8887 95
all 8888
imp 8889 95
imp 7677 95
all 8891
imp 8892 95
imp 530 8893
imp 8890 8894
= 161 630
imp 8896 95
all 8897
imp 8898 95
+ 8 629
= 634 8900
imp 8901 95
all 8902
imp 8903 95
imp 6881 8904
imp 8899 8905
all 8906
= 161 6915
imp 8908 95
all 8909
imp 8910 95
+ 8 113
= 7687 8912
imp 8913 95
all 8914
imp 8915 95
imp 6895 8916
imp 8911 8917
all 8918
all 8919
s 8912
+ 8921 0
= 8922 6915
imp 8923 95
all 8924
imp 8925 95
imp 8926 95
+ 20 128
s 8928
+ 8929 0
= 8930 8
imp 8931 95
all 8932
imp 8933 95
imp 8934 95
= 11 8928
imp 8936 95
all 8937
imp 8938 95
imp 8935 8939
spec 343 45 690
spec 8940 6894 8941
+ 6915 21
+ 8943 6915
s 8944
+ 8945 0
= 8946 8944
imp 8947 95
all 8948
imp 8949 95
+ 6894 11
+ 8951 6894
spec 173 8952 690
+ 160 6915
+ 8954 8921
+ 8955 0
= 8956 8944
imp 8957 95
all 8958
imp 8959 95
= 8946 8955
imp 8961 95
all 8962
imp 8963 95
+ 549 345
+ 8965 549
s 8966
+ 8967 0
+ 258 549
+ 8969 8929
= 8968 8970
imp 8971 95
all 8972
imp 8973 95
+ 8970 0
= 8975 8
imp 8976 95
all 8977
imp 8978 95
= 8968 8
imp 8980 95
all 8981
imp 8982 95
imp 8979 8983
imp 8974 8984
+ 534 365
+ 8986 534
s 8987
+ 8988 0
= 8989 20
imp 8990 95
all 8991
imp 8992 95
= 8989 8
imp 8994 95
all 8995
imp 8996 95
imp 109 8997
imp 8993 8998
all 8999
+ 9 6894
s 45
+ 9001 9002
s 8952
spec 126 9004 690
spec 9000 9003 9005
spec 8985 8952 9006
+ 9004 1
= 9008 9003
spec 8962 1 690
+ 8945 1
= 9011 0
+ 7008 794
+ 788 9013
+ 61 9014
= 0 8955
= 8955 0
+ 789 792
+ 788 9018
+ 54 9019
+ 9020 7782
+ 9019 7183
= 9022 9014
+ 790 792
+ 789 9024
+ 9025 7788
+ 7020 794
+ 789 9027
= 9026 9028
+ 54 9025
+ 9030 7793
+ 61 9028
= 9031 9032
imp 9029 9033
imp 948 9034
+ 791 792
+ 790 9036
+ 9037 7800
= 9038 8
+ 54 9037
+ 9040 7804
= 9041 869
imp 9039 9042
imp 948 9043
all 9044
+ 4623 1563
= 9046 8
+ 54 4623
+ 9048 7813
= 9049 372
imp 9047 9050
imp 967 9051
all 9052
all 9053
+ 4636 113
= 9055 8
+ 4801 981
= 9057 372
imp 9056 9058
imp 967 9059
all 9060
all 9061
all 9062
spec 997 9019 1010
spec 9063 7183 9064
spec 9054 57 9065
spec 9045 9014 9066
spec 9035 0 9067
mp 948 9068 1016
+ 9018 7135
= 9070 9013
+ 9024 7143
= 9072 9027
+ 61 9024
+ 9074 7146
+ 61 9027
= 9075 9076
imp 9073 9077
imp 823 9078
+ 9036 7152
= 9080 8
+ 61 9036
+ 9082 7155
= 9083 869
imp 9081 9084
imp 823 9085
all 9086
+ 4622 1557
= 9088 8
+ 61 4622
+ 9090 7164
= 9091 372
imp 9089 9092
imp 874 9093
all 9094
all 9095
+ 4635 113
= 9097 8
+ 4846 908
= 9099 372
imp 9098 9100
imp 874 9101
all 9102
all 9103
all 9104
spec 924 9018 937
spec 9105 7135 9106
spec 9096 57 9107
spec 9087 9013 9108
spec 9079 8 9109
mp 823 9110 943
+ 4884 1829
= 9112 1164
imp 1157 9113
imp 1828 9114
= 9112 1169
imp 1168 9116
imp 1828 9117
all 9118
= 9112 372
imp 1168 9120
imp 1839 9121
all 9122
all 9123
spec 4904 57 4905
spec 9124 792 9125
spec 9119 794 9126
spec 9115 20 9127
mp 1828 9128 1876
mp 1157 9129 1226
mp 9071 9111 9130
mp 9023 9069 9131
= 9002 7782
= 9001 9020
+ 803 9025
= 8954 9135
= 8921 0
+ 9135 0
= 8955 9138
imp 9137 9139
imp 9136 9140
= 8969 8
= 8929 0
= 8970 11
imp 9143 9144
imp 9142 9145
all 9146
+ 235 534
= 9148 8
+ 9148 20
= 9150 11
imp 281 9151
imp 9149 9152
all 9153
all 9154
spec 351 9001 690
spec 9155 9002 9156
spec 9147 9020 9157
spec 9141 7782 9158
= 8954 0
+ 788 7215
+ 54 9161
+ 9162 7905
+ 9161 7183
= 9164 9019
+ 789 7225
+ 9166 7788
= 9167 9025
+ 54 9166
+ 9169 7914
= 9170 9030
imp 9168 9171
imp 1345 9172
+ 790 7236
+ 9174 7800
= 9175 8
+ 54 9174
+ 9177 7923
= 9178 1359
imp 9176 9179
imp 1345 9180
all 9181
+ 4944 1563
= 9183 8
+ 54 4944
+ 9185 7931
= 9186 372
imp 9184 9187
imp 1364 9188
all 9189
all 9190
+ 4952 113
= 9192 8
+ 5075 908
= 9194 372
imp 9193 9195
imp 1364 9196
all 9197
all 9198
all 9199
spec 1392 9161 1393
spec 9200 7183 9201
spec 9191 1 9202
spec 9182 9019 9203
spec 9173 0 9204
mp 1345 9205 1399
+ 7215 7135
= 9207 9018
+ 7225 7143
= 9209 9024
+ 61 7225
+ 9211 7146
= 9212 9074
imp 9210 9213
imp 823 9214
+ 7236 7152
= 9216 8
+ 61 7236
+ 9218 7155
= 9219 869
imp 9217 9220
imp 823 9221
all 9222
+ 813 1557
= 9224 8
+ 61 813
+ 9226 7164
= 9227 372
imp 9225 9228
imp 874 9229
all 9230
all 9231
+ 5106 908
= 9233 372
imp 8279 9234
imp 874 9235
all 9236
all 9237
all 9238
spec 924 7215 937
spec 9239 7135 9240
spec 9232 57 9241
spec 9223 9018 9242
spec 9215 8 9243
mp 823 9244 943
+ 1162 1829
= 9246 4884
imp 1828 9247
imp 948 9248
= 9246 869
imp 1834 9250
imp 948 9251
all 9252
= 9246 372
imp 1834 9254
imp 967 9255
all 9256
all 9257
spec 8312 57 8313
spec 9258 57 9259
spec 9253 792 9260
spec 9249 20 9261
mp 948 9262 1016
mp 1828 9263 1876
mp 9208 9245 9264
mp 9165 9206 9265
= 9 9162
+ 803 9166
= 160 9268
+ 9268 0
= 8954 9270
imp 7191 9271
imp 9269 9272
= 258 8
= 8969 11
imp 8774 9275
imp 9274 9276
all 9277
= 235 8
+ 235 20
= 9280 11
imp 281 9281
imp 9279 9282
all 9283
all 9284
spec 351 9 690
spec 9285 6894 9286
spec 9278 9162 9287
spec 9273 7905 9288
+ 8012 8339
+ 7475 7091
= 9291 9161
+ 8017 8343
= 9293 9166
+ 8021 8346
= 9295 9169
imp 9294 9296
imp 1345 9297
+ 8027 8351
= 9299 8
+ 8031 8354
= 9301 1359
imp 9300 9302
imp 1345 9303
all 9304
+ 814 1911
= 9306 8
+ 8039 8362
= 9308 372
imp 9307 9309
imp 1364 9310
all 9311
all 9312
spec 8247 7091 8248
spec 9313 1 9314
spec 9305 9161 9315
spec 9298 0 9316
mp 1345 9317 1399
+ 7215 7007
= 9319 7215
+ 7225 7019
= 9321 7225
+ 7229 7024
= 9323 9211
imp 9322 9324
imp 948 9325
+ 7236 7031
= 9327 8
+ 7240 7036
= 9329 869
imp 9328 9330
imp 948 9331
all 9332
= 3705 8
+ 7439 7046
= 9335 372
imp 9334 9336
imp 967 9337
all 9338
all 9339
spec 8286 7007 8287
spec 9340 57 9341
spec 9333 7215 9342
spec 9326 8 9343
mp 948 9344 1016
spec 3747 20 3767
mp 1345 9346 1399
mp 823 9347 943
mp 9320 9345 9348
mp 9292 9318 9349
= 3530 8325
imp 281 9351
imp 8324 9352
spec 3787 8012 3794
spec 9353 8339 9354
mp 8096 9355 8160
mp 8419 9356 8460
subst 3531 9290 9162 9350 9357
subst 1237 3529 9162 9358 3836
mp 9267 9289 9359
mp 7994 9360 8162
subst 9160 9163 9020 9266 9361
mp 9134 9159 9362
+ 57 45
+ 57 8912
= 9365 0
+ 61 7269
+ 8012 9367
+ 7475 7269
= 9369 7183
+ 8017 8016
= 9371 7788
+ 61 8016
+ 8021 9373
= 9374 7793
imp 9372 9375
imp 948 9376
+ 8027 8026
= 9378 8
+ 61 8026
+ 8031 9380
= 9381 869
imp 9379 9382
imp 948 9383
all 9384
+ 814 2679
= 9386 8
+ 61 2679
+ 8039 9388
= 9389 372
imp 9387 9390
imp 967 9391
all 9392
all 9393
+ 1069 981
= 9395 372
imp 8240 9396
imp 967 9397
all 9398
all 9399
all 9400
spec 997 7475 1010
spec 9401 7269 9402
spec 9394 57 9403
spec 9385 7183 9404
spec 9377 0 9405
mp 948 9406 1016
+ 7229 7228
= 9408 7146
imp 8257 9409
imp 1345 9410
+ 7240 7239
= 9412 1359
imp 8263 9413
imp 1345 9414
all 9415
+ 7439 7249
= 9417 372
imp 8270 9418
imp 1364 9419
all 9420
all 9421
+ 1115 908
= 9423 372
imp 8279 9424
imp 1364 9425
all 9426
all 9427
all 9428
spec 1392 7215 1393
spec 9429 7214 9430
spec 9422 1 9431
spec 9416 7135 9432
spec 9411 8 9433
mp 1345 9434 1399
mp 8255 9435 8319
mp 9370 9407 9436
= 45 9367
= 8912 0
= 9365 8325
imp 9439 9440
imp 8324 9441
= 8928 0
+ 57 8928
= 9444 11
imp 9443 9445
imp 3783 9446
all 9447
spec 3792 45 3793
spec 9448 8012 9449
spec 9442 9367 9450
mp 8096 9451 8160
+ 7907 8011
+ 7906 7269
= 9454 7269
+ 7911 8016
= 9456 8016
+ 7915 8020
= 9458 9373
imp 9457 9459
imp 823 9460
+ 7920 8026
= 9462 8
+ 7924 8030
= 9464 869
imp 9463 9465
imp 823 9466
all 9467
= 5717 8
+ 7932 8038
= 9470 372
imp 9469 9471
imp 874 9472
all 9473
all 9474
+ 1279 113
= 9476 8
+ 2381 908
= 9478 372
imp 9477 9479
imp 874 9480
all 9481
all 9482
all 9483
spec 924 7906 937
spec 9484 7269 9485
spec 9475 57 9486
spec 9468 7269 9487
spec 9461 0 9488
mp 823 9489 943
+ 7340 7228
= 9491 7228
imp 8384 9492
imp 1345 9493
+ 7349 7239
= 9495 1359
imp 7584 9496
imp 1345 9497
all 9498
+ 7968 7249
= 9500 372
imp 8392 9501
imp 1364 9502
all 9503
all 9504
+ 1479 908
= 9506 372
imp 8400 9507
imp 1364 9508
all 9509
all 9510
all 9511
spec 1392 7007 1393
spec 9512 7214 9513
spec 9505 1 9514
spec 9499 7214 9515
spec 9494 8 9516
mp 1345 9517 1399
mp 7571 9518 8416
mp 9455 9490 9519
= 8 8164
+ 8164 0
= 8912 9522
imp 607 9523
imp 9521 9524
= 8928 11
imp 621 9526
imp 40 9527
all 9528
spec 350 20 7103
spec 9529 7907 9530
spec 9525 8011 9531
mp 7993 9532 8200
mp 8097 9533 8152
subst 9439 9453 9367 9520 9534
mp 9438 9452 9535
subst 9366 9368 7782 9437 9536
spec 353 45 690
subst 9137 9364 7782 9537 9538
mp 9133 9363 9539
subst 9017 9021 9015 9132 9540
refl 9003
law 9542
subst 9016 9003 9015 9541 9543
+ 54 7906
+ 9015 9545
+ 9014 7906
= 9547 9014
+ 9028 7911
= 9549 9028
+ 54 7911
+ 9032 9551
= 9552 9032
imp 9550 9553
imp 823 9554
+ 7032 794
+ 790 9556
+ 9557 7920
= 9558 8
+ 61 9557
+ 54 7920
+ 9560 9561
= 9562 869
imp 9559 9563
imp 823 9564
all 9565
= 3986 8
+ 61 796
+ 54 1268
+ 9568 9569
= 9570 372
imp 9567 9571
imp 874 9572
all 9573
all 9574
+ 839 113
= 9576 8
+ 1071 908
= 9578 372
imp 9577 9579
imp 874 9580
all 9581
all 9582
all 9583
spec 924 9014 937
spec 9584 7906 9585
spec 9575 57 9586
spec 9566 9014 9587
spec 9555 0 9588
mp 823 9589 943
+ 9013 7007
= 9591 9013
+ 9027 7019
= 9593 9027
+ 9076 7340
= 9595 9076
imp 9594 9596
imp 823 9597
+ 9556 7031
= 9599 8
+ 61 9556
+ 9601 7349
= 9602 869
imp 9600 9603
imp 823 9604
all 9605
= 4027 8
+ 61 795
+ 9608 7968
= 9609 372
imp 9607 9610
imp 874 9611
all 9612
all 9613
+ 838 113
= 9615 8
+ 1117 908
= 9617 372
imp 9616 9618
imp 874 9619
all 9620
all 9621
all 9622
spec 924 9013 937
spec 9623 7007 9624
spec 9614 57 9625
spec 9606 9013 9626
spec 9598 8 9627
mp 823 9628 943
spec 4073 20 4096
mp 1159 9630 1216
mp 4069 9631 4099
mp 9592 9629 9632
mp 9548 9590 9633
= 1 9545
= 9004 9015
+ 788 9028
= 8945 9637
+ 9637 0
= 9011 9639
imp 4110 9640
imp 9638 9641
= 8967 8
+ 8967 1
= 9644 11
imp 4110 9645
imp 9643 9646
all 9647
= 8988 8
+ 8988 20
= 9650 11
imp 281 9651
imp 9649 9652
all 9653
all 9654
spec 351 9004 690
spec 9655 1 9656
spec 9648 9015 9657
spec 9642 9545 9658
= 8945 0
+ 57 8952
+ 57 8944
= 9662 0
+ 8012 7779
+ 7475 7378
= 9665 9014
+ 8017 7791
= 9667 9028
+ 8021 7796
= 9669 9032
imp 9668 9670
imp 948 9671
+ 8027 8484
= 9673 8
+ 61 8484
+ 8031 9675
= 9676 869
imp 9674 9677
imp 948 9678
all 9679
= 4248 8
+ 61 805
+ 8039 9682
= 9683 372
imp 9681 9684
imp 967 9685
all 9686
all 9687
spec 9401 7378 9402
spec 9688 57 9689
spec 9680 9014 9690
spec 9672 0 9691
mp 948 9692 1016
+ 7215 7009
= 9694 9013
+ 7225 7021
= 9696 9027
+ 7229 7339
= 9698 9076
imp 9697 9699
imp 948 9700
+ 7236 7033
= 9702 8
+ 7240 7348
= 9704 869
imp 9703 9705
imp 948 9706
all 9707
= 4284 8
+ 7439 7358
= 9710 372
imp 9709 9711
imp 967 9712
all 9713
all 9714
spec 8286 7009 8287
spec 9715 57 9716
spec 9708 9013 9717
spec 9701 8 9718
mp 948 9719 1016
spec 4327 20 4359
mp 4323 9721 4361
mp 4321 9722 4368
mp 9695 9720 9723
mp 9666 9693 9724
= 8952 7779
= 8944 0
= 9662 8325
imp 9727 9728
imp 8324 9729
= 8966 0
+ 57 8966
= 9732 11
imp 9731 9733
imp 3783 9734
all 9735
spec 3792 8952 3793
spec 9736 8012 9737
spec 9730 7779 9738
mp 8096 9739 8160
+ 61 7783
+ 9741 7905
+ 7783 7183
= 9743 7378
+ 7789 7788
= 9745 7791
+ 61 7789
+ 9747 7914
= 9748 7796
imp 9746 9749
imp 823 9750
+ 7801 7800
= 9752 8
+ 61 7801
+ 9754 7923
= 9755 869
imp 9753 9756
imp 823 9757
all 9758
= 1737 8
+ 61 1558
+ 9761 7931
= 9762 372
imp 9760 9763
imp 874 9764
all 9765
all 9766
+ 1572 113
= 9768 8
+ 1741 908
= 9770 372
imp 9769 9771
imp 874 9772
all 9773
all 9774
all 9775
spec 924 7783 937
spec 9776 7183 9777
spec 9767 57 9778
spec 9759 7378 9779
spec 9751 0 9780
mp 823 9781 943
+ 7838 7146
= 9783 7339
imp 7837 9784
imp 823 9785
+ 7843 7155
= 9787 869
imp 7154 9788
imp 823 9789
all 9790
+ 7850 7164
= 9792 372
imp 7849 9793
imp 874 9794
all 9795
all 9796
+ 1786 908
= 9798 372
imp 7858 9799
imp 874 9800
all 9801
all 9802
all 9803
spec 924 7135 937
spec 9804 7135 9805
spec 9797 57 9806
spec 9791 7009 9807
spec 9786 8 9808
mp 823 9809 943
mp 7137 9810 7874
mp 9744 9782 9811
= 8951 9741
+ 788 7789
= 8943 9814
+ 9814 0
= 8944 9816
imp 7191 9817
imp 9815 9818
= 8965 8
= 8966 11
imp 8774 9821
imp 9820 9822
all 9823
= 8986 8
+ 8986 20
= 9826 11
imp 281 9827
imp 9825 9828
all 9829
all 9830
spec 351 8951 690
spec 9831 6894 9832
spec 9824 9741 9833
spec 9819 7905 9834
= 8943 0
+ 61 7091
+ 7905 9837
+ 7183 7091
= 9839 7783
+ 7788 8343
= 9841 7789
+ 61 8343
+ 7914 9843
= 9844 9747
imp 9842 9845
imp 948 9846
+ 7800 8351
= 9848 8
+ 61 8351
+ 7923 9850
= 9851 869
imp 9849 9852
imp 948 9853
all 9854
+ 1563 1911
= 9856 8
+ 61 1911
+ 7931 9858
= 9859 372
imp 9857 9860
imp 967 9861
all 9862
all 9863
spec 7945 7091 7946
spec 9864 57 9865
spec 9855 7783 9866
spec 9847 0 9867
mp 948 9868 1016
+ 7146 7024
= 9870 7838
imp 7955 9871
imp 948 9872
+ 7155 7036
= 9874 869
imp 7961 9875
imp 948 9876
all 9877
+ 7164 7046
= 9879 372
imp 7967 9880
imp 967 9881
all 9882
all 9883
spec 7865 7007 7866
spec 9884 57 9885
spec 9878 7135 9886
spec 9873 8 9887
mp 948 9888 1016
mp 7953 9889 7990
mp 9840 9869 9890
= 11 9837
= 21 0
= 8943 7997
imp 9893 9894
imp 7996 9895
= 345 0
= 8965 11
imp 9897 9898
imp 7196 9899
all 9900
spec 8006 11 8007
spec 9901 7905 9902
spec 9896 9837 9903
mp 7994 9904 8162
+ 8339 7907
+ 7091 7906
= 9907 7091
+ 8343 7911
= 9909 8343
+ 8346 7915
= 9911 9843
imp 9910 9912
imp 948 9913
+ 8351 7920
= 9915 8
+ 8354 7924
= 9917 869
imp 9916 9918
imp 948 9919
all 9920
= 2376 8
+ 8362 7932
= 9923 372
imp 9922 9924
imp 967 9925
all 9926
all 9927
+ 2380 981
= 9929 372
imp 8370 9930
imp 967 9931
all 9932
all 9933
all 9934
spec 997 7091 1010
spec 9935 7906 9936
spec 9928 57 9937
spec 9921 7091 9938
spec 9914 0 9939
mp 948 9940 1016
+ 7007 7007
= 9942 7007
+ 7019 7019
= 9944 7019
+ 7024 7340
= 9946 7024
imp 9945 9947
imp 823 9948
+ 7031 7031
= 9950 8
+ 7036 7349
= 9952 869
imp 9951 9953
imp 823 9954
all 9955
= 2419 8
+ 7046 7968
= 9958 372
imp 9957 9959
imp 874 9960
all 9961
all 9962
spec 8407 7007 8408
spec 9963 57 9964
spec 9956 7007 9965
spec 9949 8 9966
mp 823 9967 943
spec 2450 20 2471
mp 1345 9969 1399
mp 1345 9970 1399
mp 9943 9968 9971
mp 9908 9941 9972
= 21 8422
imp 105 9974
imp 8421 9975
spec 7283 0 7284
spec 349 8339 9977
spec 9976 7907 9978
mp 8419 9979 8460
mp 7993 9980 8200
subst 9893 9906 9837 9973 9981
mp 9892 9905 9982
subst 9836 9838 9741 9891 9983
mp 9813 9835 9984
mp 7994 9985 8162
subst 9727 9742 7779 9812 9986
mp 9726 9740 9987
subst 9663 9664 9015 9725 9988
spec 353 8952 690
subst 9660 9661 9015 9989 9990
mp 9636 9659 9991
= 1 7906
spec 5857 7906 5858
= 1 7007
spec 5862 7007 5863
spec 5867 1 5868
mp 5880 9997 5886
mp 9995 9996 9998
mp 9993 9994 9999
mp 9635 9992 10000
subst 9012 9546 9015 9634 10001
subst 9012 9015 9003 9544 10002
mp 9009 9010 10003
intro 10004
mp 8964 9007 10005
+ 8954 0
= 10007 8943
imp 10008 95
all 10009
imp 10010 95
+ 8969 0
= 10012 8965
imp 10013 95
all 10014
imp 10015 95
+ 8965 8
= 8975 10017
imp 10018 95
all 10019
imp 10020 95
imp 8934 10021
imp 10016 10022
+ 9148 0
= 10024 8986
imp 10025 95
all 10026
imp 10027 95
+ 9150 0
+ 8986 8
= 10029 10030
imp 10031 95
all 10032
imp 10033 95
imp 109 10034
imp 10028 10035
all 10036
+ 238 519
+ 10038 0
= 10039 113
imp 10040 95
all 10041
imp 10042 95
+ 10038 20
+ 10044 0
= 10045 136
imp 10046 95
all 10047
imp 10048 95
imp 109 10049
imp 10043 10050
all 10051
all 10052
spec 145 9001 690
spec 10053 8951 10054
spec 10037 9002 10055
spec 10023 6894 10056
= 7687 21
imp 10058 95
all 10059
imp 10060 95
= 259 549
imp 10062 95
all 10063
imp 10064 95
+ 549 0
= 10066 8
imp 10067 95
all 10068
imp 10069 95
= 10012 550
imp 10071 95
all 10072
imp 10073 95
imp 10070 10074
imp 10065 10075
= 236 534
imp 10077 95
all 10078
imp 10079 95
+ 9280 0
+ 534 8
= 10081 10082
imp 10083 95
all 10084
imp 10085 95
imp 109 10086
imp 10080 10087
all 10088
= 8880 113
imp 10090 95
all 10091
imp 10092 95
+ 238 20
+ 10094 0
= 10095 136
imp 10096 95
all 10097
imp 10098 95
imp 109 10099
imp 10093 10100
all 10101
all 10102
spec 145 9 690
spec 10103 6894 10104
spec 10089 6894 10105
spec 10076 11 10106
mp 8911 10107 690
= 6894 11
imp 7191 10070
spec 111 6894 690
spec 10110 11 10111
= 0 21
refl 11
law 10114
subst 10113 11 6894 690 10115
mp 10109 10112 10116
mp 10061 10108 10117
mp 10011 10057 10118
mp 8926 10119 690
mp 8960 10006 10120
mp 8950 8953 10121
intro 10122
mp 8927 8942 10123
intro 10124
intro 10125
gen 10126
gen 10127
gen 10128
spec 8920 237 10129
spec 8907 128 10130
spec 8895 113 10131
mp 8884 10132 690
mp 535 10133 690
mp 562 690 10134
mp 564 8879 10135
intro 10136
= 10 614
imp 10138 95
all 10139
imp 10140 95
+ 6928 0
= 10142 614
imp 10143 95
all 10144
imp 10145 95
imp 10141 10146
= 10 6894
imp 10148 95
all 10149
imp 10150 95
= 10142 6894
imp 10152 95
all 10153
imp 10154 95
imp 10151 10155
all 10156
s 6894
+ 10158 0
= 10159 6928
imp 10160 95
all 10161
imp 10162 95
imp 10163 95
s 6915
+ 10165 0
= 10166 8
imp 10167 95
all 10168
imp 10169 95
imp 10170 95
= 11 6915
imp 10172 95
all 10173
imp 10174 95
imp 10171 10175
spec 343 6928 690
spec 10176 4364 10177
+ 6894 6928
s 10179
+ 10180 0
= 10181 10179
imp 10182 95
all 10183
imp 10184 95
+ 6928 4364
spec 173 10186 690
+ 9 10158
+ 10188 0
= 10189 10179
imp 10190 95
all 10191
imp 10192 95
= 10181 10188
imp 10194 95
all 10195
imp 10196 95
+ 6915 6894
s 10198
+ 10199 0
+ 160 10165
= 10200 10201
imp 10202 95
all 10203
imp 10204 95
+ 10201 0
= 10206 8
imp 10207 95
all 10208
imp 10209 95
= 10200 8
imp 10211 95
all 10212
imp 10213 95
imp 10210 10214
imp 10205 10215
+ 549 6915
s 10217
+ 10218 0
= 10219 20
imp 10220 95
all 10221
imp 10222 95
= 10219 8
imp 10224 95
all 10225
imp 10226 95
imp 109 10227
imp 10223 10228
all 10229
s 6928
+ 185 10231
s 10186
spec 126 10233 690
spec 10230 10232 10234
spec 10216 10186 10235
+ 10233 1
= 10237 10232
spec 10195 1 690
+ 10180 1
= 10240 0
+ 788 794
+ 61 10242
= 0 10188
= 10188 0
+ 61 7209
+ 788 792
+ 54 10247
+ 10246 10248
+ 7209 10247
= 10250 10242
+ 7215 9018
+ 789 794
= 10252 10253
+ 61 7215
+ 54 9018
+ 10255 10256
+ 61 10253
= 10257 10258
imp 10254 10259
imp 823 10260
+ 7225 9024
= 10262 8
+ 54 9024
+ 9211 10264
= 10265 869
imp 10263 10266
imp 823 10267
all 10268
+ 7236 9036
= 10270 8
+ 54 9036
+ 9218 10272
= 10273 372
imp 10271 10274
imp 874 10275
all 10276
all 10277
+ 9226 908
= 10279 372
imp 7438 10280
imp 874 10281
all 10282
all 10283
all 10284
spec 924 7209 937
spec 10285 10247 10286
spec 10278 57 10287
spec 10269 10242 10288
spec 10261 0 10289
mp 823 10290 943
+ 1162 4884
+ 61 794
= 10292 10293
imp 4321 10294
imp 948 10295
= 10292 869
imp 4328 10297
imp 948 10298
all 10299
= 10292 372
imp 4328 10301
imp 967 10302
all 10303
all 10304
spec 8312 792 8313
spec 10305 57 10306
spec 10300 794 10307
spec 10296 8 10308
mp 948 10309 1016
mp 4321 10310 4368
mp 10251 10291 10311
= 10231 10248
= 185 10246
= 9 9161
= 10158 0
+ 9161 0
= 10188 10317
imp 10316 10318
imp 10315 10319
= 160 8
= 10165 0
= 10201 11
imp 10322 10323
imp 10321 10324
all 10325
+ 258 20
= 10327 11
imp 281 10328
imp 9274 10329
all 10330
all 10331
spec 351 185 690
spec 10332 10231 10333
spec 10326 10246 10334
spec 10320 10248 10335
= 9 0
= 3529 0
+ 7210 7002
+ 7209 7001
= 10340 7209
+ 7219 7012
= 10342 10255
imp 9320 10343
imp 948 10344
= 9321 8
= 9323 869
imp 10346 10347
imp 948 10348
all 10349
= 9329 372
imp 9328 10351
imp 967 10352
all 10353
all 10354
spec 7446 7001 7447
spec 10355 57 10356
spec 10350 7209 10357
spec 10345 0 10358
mp 948 10359 1016
spec 3747 8 3767
mp 1345 10361 1399
mp 823 10362 943
mp 10341 10360 10363
= 3529 7478
imp 105 10365
imp 7476 10366
spec 3792 0 3793
spec 3791 7210 10368
spec 10367 7002 10369
mp 7267 10370 7315
mp 7090 10371 7128
subst 10338 10339 10246 10364 10372
spec 353 0 690
subst 10337 221 10246 10373 10374
mp 10314 10336 10375
+ 57 6928
+ 57 6894
= 10378 0
+ 7210 7131
+ 7209 7130
= 10381 10247
+ 7219 7138
= 10383 10256
imp 9208 10384
imp 1345 10385
= 9209 8
+ 7229 7146
= 10388 1359
imp 10387 10389
imp 1345 10390
all 10391
+ 7240 7155
= 10393 372
imp 9217 10394
imp 1364 10395
all 10396
all 10397
+ 7439 908
= 10399 372
imp 7438 10400
imp 1364 10401
all 10402
all 10403
all 10404
spec 1392 7209 1393
spec 10405 7130 10406
spec 10398 1 10407
spec 10392 10247 10408
spec 10386 0 10409
mp 1345 10410 1399
spec 9249 8 9261
mp 948 10412 1016
mp 1828 10413 1876
mp 10382 10411 10414
= 10378 7478
imp 7185 10416
imp 7476 10417
+ 57 6915
= 10419 11
imp 7191 10420
imp 3783 10421
all 10422
spec 3792 6928 3793
spec 10423 7210 10424
spec 10418 7131 10425
mp 7267 10426 7315
mp 7182 10427 7317
subst 10379 10380 10248 10415 10428
spec 353 6928 690
subst 10316 10377 10248 10429 10430
mp 10313 10376 10431
subst 10245 10249 10243 10312 10432
refl 10232
law 10434
subst 10244 10232 10243 10433 10435
+ 10243 7326
+ 10242 7001
= 10438 10242
+ 10253 7007
= 10440 10253
+ 10258 7332
= 10442 10258
imp 10441 10443
imp 823 10444
+ 790 794
+ 10446 7019
= 10447 8
+ 61 10446
+ 10449 7340
= 10450 869
imp 10448 10451
imp 823 10452
all 10453
+ 791 794
+ 10455 7031
= 10456 8
+ 61 10455
+ 10458 7349
= 10459 372
imp 10457 10460
imp 874 10461
all 10462
all 10463
+ 824 794
+ 10465 113
= 10466 8
+ 61 10465
+ 10468 908
= 10469 372
imp 10467 10470
imp 874 10471
all 10472
all 10473
all 10474
spec 924 10242 937
spec 10475 7001 10476
spec 10464 57 10477
spec 10454 10242 10478
spec 10445 0 10479
mp 823 10480 943
+ 10293 1506
= 10482 10293
imp 4069 10483
imp 823 10484
= 10482 869
imp 4074 10486
imp 823 10487
all 10488
= 10482 372
imp 4074 10490
imp 874 10491
all 10492
all 10493
+ 10293 908
= 10495 372
imp 4085 10496
imp 874 10497
all 10498
all 10499
all 10500
spec 924 794 937
spec 10501 1 10502
spec 10494 57 10503
spec 10489 794 10504
spec 10485 8 10505
mp 823 10506 943
mp 4069 10507 4099
mp 10439 10481 10508
= 10233 10243
+ 788 10253
= 10180 10511
+ 10511 0
= 10240 10513
imp 4110 10514
imp 10512 10515
= 10199 8
+ 10199 1
= 10518 11
imp 4110 10519
imp 10517 10520
all 10521
= 10218 8
+ 10218 20
= 10524 11
imp 281 10525
imp 10523 10526
all 10527
all 10528
spec 351 10233 690
spec 10529 1 10530
spec 10522 10243 10531
spec 10516 7326 10532
= 10180 0
+ 57 10186
+ 57 10179
= 10536 0
+ 61 10247
+ 7210 10538
+ 61 9018
+ 7219 10540
= 10541 10258
imp 10254 10542
imp 948 10543
+ 7229 9074
= 10545 869
imp 10263 10546
imp 948 10547
all 10548
+ 7240 9082
= 10550 372
imp 10271 10551
imp 967 10552
all 10553
all 10554
spec 7446 10247 7447
spec 10555 57 10556
spec 10549 10242 10557
spec 10544 0 10558
mp 948 10559 1016
mp 10251 10560 10311
= 10186 10538
= 10179 0
= 10536 7478
imp 10563 10564
imp 7476 10565
= 10198 0
+ 57 10198
= 10568 11
imp 10567 10569
imp 3783 10570
all 10571
spec 3792 10186 3793
spec 10572 7210 10573
spec 10566 10538 10574
mp 7267 10575 7315
+ 7131 10246
+ 7130 7209
= 10578 10247
+ 7135 7215
= 10580 9018
+ 7138 10255
= 10582 10540
imp 10581 10583
imp 948 10584
+ 7143 7225
= 10586 8
+ 7146 9211
= 10588 869
imp 10587 10589
imp 948 10590
all 10591
+ 7152 7236
= 10593 8
+ 7155 9218
= 10595 372
imp 10594 10596
imp 967 10597
all 10598
all 10599
spec 7526 7209 7527
spec 10600 57 10601
spec 10592 10247 10602
spec 10585 0 10603
mp 948 10604 1016
spec 5144 8 5156
mp 823 10606 943
mp 1828 10607 1876
mp 10579 10605 10608
= 4364 10246
= 6928 0
= 10179 7186
imp 10611 10612
imp 7184 10613
= 10198 11
imp 7185 10615
imp 7190 10616
all 10617
spec 7202 4364 7203
spec 10618 7131 10619
spec 10614 10246 10620
mp 7182 10621 7317
+ 7002 7210
+ 7001 7209
= 10624 7209
+ 7007 7215
= 10626 7215
+ 7012 7219
= 10628 10255
imp 10627 10629
imp 823 10630
+ 7019 7225
= 10632 8
+ 7024 7229
= 10634 869
imp 10633 10635
imp 823 10636
all 10637
+ 7031 7236
= 10639 8
+ 7036 7240
= 10641 372
imp 10640 10642
imp 874 10643
all 10644
all 10645
spec 7053 7209 7054
spec 10646 57 10647
spec 10638 7209 10648
spec 10631 0 10649
mp 823 10650 943
spec 5555 8 5567
mp 1345 10652 1399
mp 948 10653 1016
mp 10625 10651 10654
= 6928 7094
imp 2963 10656
imp 7092 10657
imp 2963 10109
imp 40 10659
all 10660
spec 350 57 7103
spec 10661 7002 10662
spec 10658 7210 10663
mp 7090 10664 7128
mp 7267 10665 7315
subst 10611 10623 10246 10655 10666
mp 10610 10622 10667
subst 10563 10577 10538 10609 10668
mp 10562 10576 10669
subst 10537 10539 10243 10561 10670
spec 353 10186 690
subst 10534 10535 10243 10671 10672
mp 10510 10533 10673
mp 7376 10674 7624
subst 10241 10437 10243 10509 10675
subst 10241 10243 10232 10436 10676
mp 10238 10239 10677
intro 10678
mp 10197 10236 10679
= 10206 7635
imp 10681 95
all 10682
imp 10683 95
imp 10170 10684
imp 8911 10685
+ 10327 0
= 10687 550
imp 10688 95
all 10689
imp 10690 95
imp 109 10691
imp 10065 10692
all 10693
= 236 113
imp 10695 95
all 10696
imp 10697 95
= 10081 136
imp 10699 95
all 10700
imp 10701 95
imp 109 10702
imp 10698 10703
all 10704
all 10705
spec 145 185 690
spec 10706 6928 10707
spec 10694 10231 10708
spec 10686 4364 10709
mp 10151 10710 690
mp 10163 10711 690
mp 10193 10680 10712
mp 10185 10187 10713
intro 10714
mp 10164 10178 10715
intro 10716
gen 10717
gen 10718
spec 10157 237 10719
spec 10147 128 10720
mp 8884 10721 690
mp 548 690 10722
mp 551 10137 10723
intro 10724
imp 10141 6884
imp 10151 6898
all 10727
= 10159 8
imp 10729 95
all 10730
imp 10731 95
imp 10732 95
spec 10176 0 10177
+ 6894 8
s 10735
+ 10736 0
= 10737 10735
imp 10738 95
all 10739
imp 10740 95
spec 173 10142 690
= 10189 10735
imp 10743 95
all 10744
imp 10745 95
= 10737 10188
imp 10747 95
all 10748
imp 10749 95
+ 6915 20
s 10751
+ 10752 0
= 10753 10201
imp 10754 95
all 10755
imp 10756 95
= 10753 8
imp 10758 95
all 10759
imp 10760 95
imp 10210 10761
imp 10757 10762
+ 549 113
s 10764
+ 10765 0
= 10766 20
imp 10767 95
all 10768
imp 10769 95
= 10766 8
imp 10771 95
all 10772
imp 10773 95
imp 109 10774
imp 10770 10775
all 10776
s 10142
spec 126 10778 690
spec 10777 10232 10779
spec 10763 10142 10780
+ 10778 57
= 10782 10232
spec 10748 57 690
+ 10736 57
= 10785 0
+ 10538 7210
+ 10247 7209
= 10788 10242
+ 9018 7215
= 10790 10253
+ 10540 7219
= 10792 10258
imp 10791 10793
imp 823 10794
+ 9024 7225
= 10796 8
+ 9074 7229
= 10798 869
imp 10797 10799
imp 823 10800
all 10801
+ 9036 7236
= 10803 8
+ 9082 7240
= 10805 372
imp 10804 10806
imp 874 10807
all 10808
all 10809
+ 4622 113
= 10811 8
+ 9090 908
= 10813 372
imp 10812 10814
imp 874 10815
all 10816
all 10817
all 10818
spec 924 10247 937
spec 10819 7209 10820
spec 10810 57 10821
spec 10802 10242 10822
spec 10795 0 10823
mp 823 10824 943
+ 4884 1162
= 10826 10293
imp 1157 10827
imp 823 10828
= 10826 869
imp 1168 10830
imp 823 10831
all 10832
= 10826 372
imp 1168 10834
imp 874 10835
all 10836
all 10837
+ 4884 908
= 10839 372
imp 1181 10840
imp 874 10841
all 10842
all 10843
all 10844
spec 924 792 937
spec 10845 57 10846
spec 10838 57 10847
spec 10833 794 10848
spec 10829 8 10849
mp 823 10850 943
mp 1157 10851 1226
mp 10789 10825 10852
= 10778 10538
= 10736 9019
+ 9019 0
= 10785 10856
imp 2963 10857
imp 10855 10858
= 10752 8
+ 10752 57
= 10861 11
imp 2963 10862
imp 10860 10863
all 10864
= 10765 8
+ 10765 20
= 10867 11
imp 281 10868
imp 10866 10869
all 10870
all 10871
spec 351 10778 690
spec 10872 57 10873
spec 10865 10538 10874
spec 10859 7210 10875
= 10736 0
+ 57 10142
+ 57 10735
= 10879 0
+ 61 7130
+ 7210 10881
+ 61 7135
+ 7219 10883
= 10884 10540
imp 9208 10885
imp 948 10886
+ 7229 7838
= 10888 869
imp 10387 10889
imp 948 10890
all 10891
+ 7240 7843
= 10893 372
imp 9217 10894
imp 967 10895
all 10896
all 10897
spec 7446 7130 7447
spec 10898 57 10899
spec 10892 10247 10900
spec 10887 0 10901
mp 948 10902 1016
mp 10382 10903 10414
= 10142 10881
= 10735 0
= 10879 7478
imp 10906 10907
imp 7476 10908
= 10751 0
+ 57 10751
= 10911 11
imp 10910 10912
imp 3783 10913
all 10914
spec 3792 10142 3793
spec 10915 7210 10916
spec 10909 10881 10917
mp 7267 10918 7315
+ 7131 7002
+ 7130 7001
= 10921 7130
+ 7138 7012
= 10923 10883
imp 7953 10924
imp 948 10925
= 7954 8
= 9870 869
imp 10927 10928
imp 948 10929
all 10930
= 9874 372
imp 7961 10932
imp 967 10933
all 10934
all 10935
spec 7526 7001 7527
spec 10936 57 10937
spec 10931 7130 10938
spec 10926 0 10939
mp 948 10940 1016
spec 3356 8 3377
mp 823 10942 943
mp 823 10943 943
mp 10922 10941 10944
= 10735 7186
imp 105 10946
imp 7184 10947
= 10751 11
imp 281 10949
imp 7190 10950
all 10951
spec 7202 0 7203
spec 10952 7131 10953
spec 10948 7002 10954
mp 7182 10955 7317
mp 7090 10956 7128
subst 10906 10920 10881 10945 10957
mp 10905 10919 10958
subst 10880 10882 10538 10904 10959
spec 353 10142 690
subst 10877 10878 10538 10960 10961
mp 10854 10876 10962
mp 7267 10963 7315
subst 10786 10787 10243 10853 10964
subst 10786 10243 10232 10436 10965
mp 10783 10784 10966
intro 10967
mp 10750 10781 10968
spec 10686 0 10709
mp 10151 10970 690
mp 10732 10971 690
mp 10746 10969 10972
mp 10741 10742 10973
intro 10974
mp 10733 10734 10975
intro 10976
gen 10977
gen 10978
spec 10728 237 10979
spec 10726 128 10980
mp 8884 10981 690
mp 533 690 10982
mp 535 10725 10983
intro 10984
= 221 614
imp 10986 95
all 10987
imp 10988 95
imp 10141 10989
= 221 6894
imp 10991 95
all 10992
imp 10993 95
imp 10151 10994
all 10995
= 7685 1
imp 10997 95
all 10998
imp 10999 95
imp 11000 95
= 7687 8
imp 11002 95
all 11003
imp 11004 95
imp 11005 95
= 10 6915
imp 11007 95
all 11008
imp 11009 95
imp 11006 11010
spec 233 6928 690
spec 11011 1 11012
= 221 1
imp 11014 95
all 11015
imp 11016 95
spec 173 1 690
= 221 6915
imp 11019 95
all 11020
imp 11021 95
imp 11005 225
imp 11022 11023
imp 109 225
imp 479 11025
all 11026
spec 126 57 690
spec 11027 6928 11028
spec 11024 1 11029
= 3529 6928
spec 10992 8 690
= 0 6894
refl 6928
law 11034
subst 11033 6928 7131 7317 11035
+ 7210 7208
+ 7209 7207
= 11038 7130
+ 7219 7218
= 11040 7138
imp 8255 11041
imp 1345 11042
= 8256 8
= 9408 1359
imp 11044 11045
imp 1345 11046
all 11047
= 9412 372
imp 8263 11049
imp 1364 11050
all 11051
all 11052
spec 10405 7207 10406
spec 11053 1 11054
spec 11048 7130 11055
spec 11043 0 11056
mp 1345 11057 1399
spec 8296 8 8316
mp 948 11059 1016
mp 823 11060 943
mp 11039 11058 11061
= 3530 7478
imp 281 11063
imp 7476 11064
spec 3787 7210 3794
spec 11065 7208 11066
= 822 0
+ 7210 7326
+ 7219 7332
= 11070 7219
imp 9320 11071
imp 1345 11072
+ 7229 7340
= 11074 1359
imp 10346 11075
imp 1345 11076
all 11077
+ 7240 7349
= 11079 372
imp 9328 11080
imp 1364 11081
all 11082
all 11083
spec 10405 7001 10406
spec 11084 1 11085
spec 11078 7209 11086
spec 11073 0 11087
mp 1345 11088 1399
mp 10341 11089 10363
= 822 7478
imp 4110 11091
imp 7476 11092
= 822 11
imp 4110 11094
imp 3783 11095
all 11096
spec 3792 1 3793
spec 11097 7210 11098
spec 11093 7326 11099
mp 7267 11100 7315
mp 7376 11101 7624
subst 11068 11069 7210 11090 11102
spec 353 1 690
subst 2963 822 7210 11103 11104
mp 7267 11067 11105
mp 7268 11106 7309
subst 3531 11037 7131 11062 11107
subst 3531 7131 6928 11036 11108
mp 11031 11032 11109
intro 11110
mp 10994 11030 11111
mp 11000 11112 690
mp 11017 11018 11113
intro 11114
mp 11001 11013 11115
intro 11116
gen 11117
gen 11118
spec 10996 237 11119
spec 10990 128 11120
mp 8884 11121 690
mp 523 690 11122
mp 527 10985 11123
intro 11124
= 534 1
= 563 563
imp 11126 11127
* 519 0
+ 11129 558
= 11130 558
imp 11131 95
all 11132
imp 11133 95
imp 11134 95
imp 600 11135
imp 11136 95
imp 523 11137
imp 11138 95
imp 11128 11139
imp 11140 95
imp 11126 601
+ 11129 113
= 11143 558
imp 11144 95
all 11145
imp 11146 95
imp 11147 95
imp 527 11148
imp 11149 95
imp 523 11150
imp 11151 95
imp 11142 11152
imp 11153 95
= 519 1
= 113 558
imp 11155 11156
= 236 614
imp 11158 95
all 11159
imp 11160 95
* 614 0
+ 11162 128
= 11163 619
imp 11164 95
all 11165
imp 11166 95
imp 11167 95
imp 11161 11168
imp 11169 95
imp 10989 11170
imp 11171 95
imp 11157 11172
imp 11173 95
= 0 558
imp 11155 11175
+ 11162 8
= 11177 619
imp 11178 95
all 11179
imp 11180 95
imp 11181 95
imp 10141 11182
imp 11183 95
imp 10989 11184
imp 11185 95
imp 11176 11186
imp 11187 95
imp 11188 607
imp 11174 11189
= 614 1
= 8 619
imp 11191 11192
= 221 630
imp 11194 95
all 11195
imp 11196 95
* 630 0
+ 11198 20
= 11199 635
imp 11200 95
all 11201
imp 11202 95
imp 11203 95
imp 8899 11204
imp 11205 95
imp 11197 11206
imp 11207 95
imp 11193 11208
imp 11209 95
= 0 619
imp 11191 11211
= 10 630
imp 11213 95
all 11214
imp 11215 95
+ 11198 8
= 11217 635
imp 11218 95
all 11219
imp 11220 95
imp 11221 95
imp 11216 11222
imp 11223 95
imp 11197 11224
imp 11225 95
imp 11212 11226
imp 11227 95
imp 11228 105
imp 11210 11229
all 11230
= 8 635
imp 293 11232
= 305 6634
imp 11234 95
all 11235
imp 11236 95
imp 11237 95
imp 303 11238
imp 11239 95
imp 299 11240
imp 11241 95
imp 11233 11242
imp 11243 95
= 0 635
imp 293 11245
= 323 6634
imp 11247 95
all 11248
imp 11249 95
imp 11250 95
imp 322 11251
imp 11252 95
imp 299 11253
imp 11254 95
imp 11246 11255
imp 11256 95
imp 11257 105
imp 11244 11258
all 11259
all 11260
spec 339 563 690
spec 11261 534 11262
spec 11231 20 11263
spec 11190 563 11264
mp 11154 11265 690
refl 563
law 11267
intro 11268
mp 11128 690 11269
mp 600 690 690
* 534 1
+ 11272 563
= 11273 563
spec 11132 1 690
* 519 1
+ 11276 558
= 11277 0
+ 1 563
spec 6 563 690
+ 0 558
= 11277 11281
= 11276 0
* 925 1
mul0 925
law 11285
= 11276 51
+ 362 0
+ 0 362
= 11288 11289
spec 18 237 690
spec 11290 57 11291
refl 11272
law 11293
subst 11287 534 925 11292 11294
subst 11283 11284 1 11286 11295
refl 11273
law 11297
subst 11282 11272 1 11296 11298
subst 11278 11279 563 11280 11299
mp 11274 11275 11300
intro 11301
mp 11134 11271 11302
intro 11303
intro 11304
mp 11138 11270 11305
intro 11306
mp 11141 11266 11307
intro 11308
mp 602 11125 11309
intro 11310
imp 571 95
imp 565 11312
imp 11313 95
imp 7675 559
= 6720 614
imp 11316 95
all 11317
imp 11318 95
imp 11319 183
imp 11320 95
imp 11315 11321
imp 11322 95
= 11 619
imp 11324 95
all 11325
imp 11326 95
imp 11323 11327
= 28 635
imp 11329 95
all 11330
imp 11331 95
imp 11332 11324
+ 635 0
= 11334 20
imp 11335 95
all 11336
imp 11337 95
imp 11338 183
imp 11339 95
imp 11333 11340
imp 11341 95
= 11 635
imp 11343 95
all 11344
imp 11345 95
imp 11342 11346
all 11347
spec 413 563 690
spec 11348 534 11349
spec 11328 0 11350
mp 11314 11351 690
mp 596 11311 11352
intro 11353
imp 557 95
imp 552 11355
imp 11356 95
= 537 614
imp 11358 95
all 11359
imp 11360 95
imp 11361 545
= 618 519
imp 11363 95
all 11364
imp 11365 95
imp 11366 183
imp 11367 95
imp 11362 11368
imp 11369 95
imp 11370 6884
= 28 630
imp 11372 95
all 11373
imp 11374 95
imp 11375 6881
= 634 20
imp 11377 95
all 11378
imp 11379 95
imp 11380 183
imp 11381 95
imp 11376 11382
imp 11383 95
= 11 630
imp 11385 95
all 11386
imp 11387 95
imp 11384 11388
all 11389
spec 413 534 690
spec 11390 549 11391
spec 11371 8 11392
mp 11357 11393 690
mp 592 11354 11394
intro 11395
imp 11188 11327
imp 452 11211
= 372 635
imp 11399 95
all 11400
imp 11401 95
imp 11402 95
imp 231 11403
imp 11404 95
imp 479 11405
imp 11406 95
imp 11398 11407
imp 11408 95
imp 11409 11346
all 11410
spec 517 563 690
spec 11411 534 11412
spec 11397 20 11413
mp 11154 11414 690
mp 588 11396 11415
intro 11416
imp 543 95
imp 536 11418
imp 11419 95
= 11288 614
imp 11421 95
all 11422
imp 11423 95
imp 11424 530
= 618 362
imp 11426 95
all 11427
imp 11428 95
imp 11429 183
imp 11430 95
imp 11425 11431
imp 11432 95
imp 11433 6884
spec 11390 128 11391
spec 11434 113 11435
mp 11420 11436 690
mp 584 11417 11437
intro 11438
= 0 563
imp 11126 11440
= 10 519
imp 11442 95
all 11443
imp 11444 95
+ 11129 8
= 11446 558
imp 11447 95
all 11448
imp 11449 95
imp 11450 95
imp 11445 11451
imp 11452 95
imp 523 11453
imp 11454 95
imp 11441 11455
imp 11456 95
spec 11190 0 11264
mp 11154 11458 690
= 0 6885
imp 11191 11460
all 11461
= 6894 1
= 0 6899
imp 11463 11464
all 11465
all 11466
+ 6951 0
= 11468 8
imp 11469 95
all 11470
imp 11471 95
= 11 6951
imp 11473 95
all 11474
imp 11475 95
spec 206 0 690
spec 205 6899 11477
= 7696 8
imp 11479 95
all 11480
imp 11481 95
imp 11482 95
spec 7713 0 7714
= 7687 1
imp 11485 95
all 11486
imp 11487 95
= 221 549
imp 11489 95
all 11490
imp 11491 95
imp 10070 225
imp 11492 11493
spec 11027 6894 11028
spec 11494 1 11495
= 3530 6894
spec 11020 20 690
= 0 6915
refl 6894
law 11500
subst 11499 6894 7905 8162 11501
+ 8012 8011
+ 8021 8020
= 11504 7914
imp 9372 11505
imp 1345 11506
+ 8031 8030
= 11508 1359
imp 9379 11509
imp 1345 11510
all 11511
+ 8039 8038
= 11513 372
imp 9387 11514
imp 1364 11515
all 11516
all 11517
spec 8247 7269 8248
spec 11518 1 11519
spec 11512 7183 11520
spec 11507 0 11521
mp 1345 11522 1399
mp 9370 11523 9436
= 1845 8325
imp 607 11525
imp 8324 11526
spec 6442 8012 6443
spec 11527 8011 11528
+ 8012 9545
+ 7475 7906
= 11531 7475
+ 8017 7911
= 11533 8017
+ 8021 9551
= 11535 8021
imp 11534 11536
imp 1345 11537
+ 8027 7920
= 11539 8
+ 8031 9561
= 11541 1359
imp 11540 11542
imp 1345 11543
all 11544
= 3666 8
+ 8039 9569
= 11547 372
imp 11546 11548
imp 1364 11549
all 11550
all 11551
spec 8247 7906 8248
spec 11552 1 11553
spec 11545 7475 11554
spec 11538 0 11555
mp 1345 11556 1399
= 11074 7229
imp 9322 11558
imp 1345 11559
= 11079 1359
imp 9328 11561
imp 1345 11562
all 11563
+ 7439 7968
= 11565 372
imp 9334 11566
imp 1364 11567
all 11568
all 11569
spec 9429 7007 9430
spec 11570 1 11571
spec 11564 7215 11572
spec 11560 8 11573
mp 1345 11574 1399
mp 9320 11575 9348
mp 11532 11557 11576
= 822 8325
imp 4110 11578
imp 8324 11579
spec 11097 8012 11098
spec 11580 9545 11581
mp 8096 11582 8160
mp 9635 11583 10000
subst 11068 11530 8012 11577 11584
subst 2963 822 8012 11585 11104
mp 8096 11529 11586
mp 8097 11587 8152
subst 6346 11503 7905 11524 11588
subst 6346 7905 6894 11502 11589
mp 11497 11498 11590
intro 11591
mp 11022 11496 11592
spec 10110 1 10111
mp 11463 11594 690
mp 11488 11593 11595
mp 11017 11018 11596
intro 11597
mp 11483 11484 11598
mp 11476 11478 11599
= 10 6951
imp 11601 95
all 11602
imp 11603 95
imp 11604 95
spec 343 0 690
spec 342 6899 11606
mp 11605 11607 11598
mp 11472 11600 11608
intro 11609
gen 11610
gen 11611
gen 11612
spec 11467 237 11613
spec 11462 113 11614
spec 11176 0 11615
mp 11126 11616 690
intro 11617
mp 11441 690 11618
s 619
+ 11620 0
= 11621 6888
imp 11622 95
all 11623
imp 11624 95
imp 11625 10141
imp 559 11626
s 7678
+ 11628 0
+ 630 630
= 11629 11630
imp 11631 95
all 11632
imp 11633 95
imp 11634 11216
imp 7677 11635
all 11636
= 7696 6916
imp 11638 95
all 11639
imp 11640 95
imp 11641 11010
imp 7686 11642
all 11643
all 11644
imp 10070 95
= 10 549
imp 11647 95
all 11648
imp 11649 95
imp 11646 11650
spec 233 6894 690
spec 11651 0 11652
+ 6951 6916
+ 11654 8
s 11655
+ 11656 0
= 11657 11655
imp 11658 95
all 11659
imp 11660 95
+ 6899 6902
+ 11662 0
spec 173 11663 690
+ 7725 6915
+ 11665 0
= 11666 11655
imp 11667 95
all 11668
imp 11669 95
= 11657 11665
imp 11671 95
all 11672
imp 11673 95
+ 549 549
+ 6971 11675
+ 11676 20
s 11677
+ 11678 0
+ 7738 549
= 11679 11680
imp 11681 95
all 11682
imp 11683 95
+ 11680 0
= 11685 8
imp 11686 95
all 11687
imp 11688 95
= 11679 8
imp 11690 95
all 11691
imp 11692 95
imp 11689 11693
imp 11684 11694
+ 534 534
+ 7754 11696
+ 11697 113
s 11698
+ 11699 0
= 11700 20
imp 11701 95
all 11702
imp 11703 95
= 11700 8
imp 11705 95
all 11706
imp 11707 95
imp 109 11708
imp 11704 11709
all 11710
+ 7769 6894
s 11663
spec 126 11713 690
spec 11711 11712 11714
spec 11695 11663 11715
+ 11713 1
= 11717 11712
spec 11672 1 690
+ 11656 1
= 11720 0
* 794 20
+ 11722 794
+ 788 11723
+ 61 11724
= 0 11665
= 11665 0
+ 7779 7905
+ 7378 7183
= 11729 11724
+ 7791 7788
* 794 113
+ 11732 794
+ 789 11733
= 11731 11734
+ 7796 7914
+ 61 11734
= 11736 11737
imp 11735 11738
imp 823 11739
+ 8484 7800
= 11741 8
+ 9675 7923
= 11743 869
imp 11742 11744
imp 823 11745
all 11746
+ 805 1563
= 11748 8
+ 9682 7931
= 11750 372
imp 11749 11751
imp 874 11752
all 11753
all 11754
+ 1068 908
= 11756 372
imp 8502 11757
imp 874 11758
all 11759
all 11760
all 11761
spec 924 7378 937
spec 11762 7183 11763
spec 11755 57 11764
spec 11747 11724 11765
spec 11740 0 11766
mp 823 11767 943
+ 7009 7135
= 11769 11723
+ 7021 7143
= 11771 11733
+ 7339 7146
+ 61 11733
= 11773 11774
imp 11772 11775
imp 823 11776
+ 7033 7152
= 11778 8
+ 7348 7155
= 11780 869
imp 11779 11781
imp 823 11782
all 11783
+ 804 1557
= 11785 8
+ 7358 7164
= 11787 372
imp 11786 11788
imp 874 11789
all 11790
all 11791
spec 8540 7135 8541
spec 11792 57 11793
spec 11784 11723 11794
spec 11777 8 11795
mp 823 11796 943
+ 1161 1829
* 794 0
+ 11799 794
= 11798 11800
imp 1157 11801
imp 1157 11802
+ 11799 8
= 11798 11804
imp 1168 11805
imp 1157 11806
all 11807
= 1156 20
= 11798 372
imp 1168 11810
imp 11809 11811
all 11812
all 11813
+ 1161 981
= 11815 372
imp 1181 11816
imp 11809 11817
all 11818
all 11819
all 11820
+ 1189 981
= 11822 372
imp 366 11823
imp 11809 11824
all 11825
all 11826
all 11827
all 11828
spec 1208 57 1209
spec 11829 792 11830
spec 11821 57 11831
spec 11814 794 11832
spec 11808 794 11833
spec 11803 20 11834
mp 1157 11835 1226
mp 1157 11836 1226
mp 11770 11797 11837
mp 11730 11768 11838
= 7769 7779
+ 788 7791
= 7725 11841
+ 11841 0
= 11665 11843
imp 7191 11844
imp 11842 11845
= 7738 8
= 11680 11
imp 8774 11848
imp 11847 11849
all 11850
s 7754
+ 7892 11852
= 11853 8
+ 11853 20
= 11855 11
imp 281 11856
imp 11854 11857
all 11858
all 11859
spec 351 7769 690
spec 11860 6894 11861
spec 11851 7779 11862
spec 11846 7905 11863
mp 11840 11864 8469
mp 7994 11865 8162
subst 11727 11728 11725 11839 11866
refl 11712
law 11868
subst 11726 11712 11725 11867 11869
+ 11725 9545
+ 11724 7906
= 11872 11724
+ 11734 7911
= 11874 11734
+ 11737 9551
= 11876 11737
imp 11875 11877
imp 823 11878
* 794 128
+ 11880 794
+ 790 11881
+ 11882 7920
= 11883 8
+ 61 11882
+ 11885 9561
= 11886 869
imp 11884 11887
imp 823 11888
all 11889
* 794 237
+ 11891 794
+ 791 11892
+ 11893 1268
= 11894 8
+ 61 11893
+ 11896 9569
= 11897 372
imp 11895 11898
imp 874 11899
all 11900
all 11901
* 794 362
+ 11903 794
+ 824 11904
+ 11905 113
= 11906 8
+ 61 11905
+ 11908 908
= 11909 372
imp 11907 11910
imp 874 11911
all 11912
all 11913
all 11914
spec 924 11724 937
spec 11915 7906 11916
spec 11902 57 11917
spec 11890 11724 11918
spec 11879 0 11919
mp 823 11920 943
+ 11723 7007
= 11922 11723
+ 11733 7019
= 11924 11733
+ 11774 7340
= 11926 11774
imp 11925 11927
imp 823 11928
+ 11881 7031
= 11930 8
+ 61 11881
+ 11932 7349
= 11933 869
imp 11931 11934
imp 823 11935
all 11936
+ 11892 1267
= 11938 8
+ 61 11892
+ 11940 7968
= 11941 372
imp 11939 11942
imp 874 11943
all 11944
all 11945
+ 11904 113
= 11947 8
+ 61 11904
+ 11949 908
= 11950 372
imp 11948 11951
imp 874 11952
all 11953
all 11954
all 11955
spec 924 11723 937
spec 11956 7007 11957
spec 11946 57 11958
spec 11937 11723 11959
spec 11929 8 11960
mp 823 11961 943
+ 11800 1506
= 11963 11800
imp 4069 11964
imp 4069 11965
= 11963 11804
imp 4074 11967
imp 4069 11968
all 11969
= 4068 20
= 11963 372
imp 4074 11972
imp 11971 11973
all 11974
all 11975
+ 11800 908
= 11977 372
imp 4085 11978
imp 11971 11979
all 11980
all 11981
all 11982
+ 11799 128
+ 11984 908
= 11985 372
imp 366 11986
imp 11971 11987
all 11988
all 11989
all 11990
all 11991
+ 794 237
= 11993 20
+ 11984 370
= 11995 372
imp 366 11996
imp 11994 11997
all 11998
all 11999
all 12000
all 12001
all 12002
spec 381 794 690
spec 12003 1 12004
spec 11992 794 12005
spec 11983 1 12006
spec 11976 794 12007
spec 11970 794 12008
spec 11966 20 12009
mp 4069 12010 4099
mp 4069 12011 4099
mp 11923 11962 12012
mp 11873 11921 12013
= 11713 11725
+ 788 11734
= 11656 12016
+ 12016 0
= 11720 12018
imp 4110 12019
imp 12017 12020
= 11678 8
+ 11678 1
= 12023 11
imp 4110 12024
imp 12022 12025
all 12026
= 11699 8
+ 11699 20
= 12029 11
imp 281 12030
imp 12028 12031
all 12032
all 12033
spec 351 11713 690
spec 12034 1 12035
spec 12027 11725 12036
spec 12021 9545 12037
= 11656 0
+ 57 11663
+ 57 11655
= 12041 0
+ 11722 792
+ 788 12043
+ 61 12044
+ 8012 12045
+ 7475 12044
= 12047 11724
+ 11732 792
+ 789 12049
+ 8017 12050
= 12051 11734
+ 61 12050
+ 8021 12053
= 12054 11737
imp 12052 12055
imp 948 12056
+ 11880 792
+ 790 12058
+ 8027 12059
= 12060 8
+ 61 12059
+ 8031 12062
= 12063 869
imp 12061 12064
imp 948 12065
all 12066
+ 11891 792
+ 791 12068
+ 814 12069
= 12070 8
+ 61 12069
+ 8039 12072
= 12073 372
imp 12071 12074
imp 967 12075
all 12076
all 12077
spec 9401 12044 9402
spec 12078 57 12079
spec 12067 11724 12080
spec 12057 0 12081
mp 948 12082 1016
+ 7215 12043
= 12084 11723
+ 7225 12049
= 12086 11733
+ 61 12049
+ 7229 12088
= 12089 11774
imp 12087 12090
imp 948 12091
+ 7236 12058
= 12093 8
+ 61 12058
+ 7240 12095
= 12096 869
imp 12094 12097
imp 948 12098
all 12099
+ 813 12068
= 12101 8
+ 61 12068
+ 7439 12103
= 12104 372
imp 12102 12105
imp 967 12106
all 12107
all 12108
spec 8286 12043 8287
spec 12109 57 12110
spec 12100 11723 12111
spec 12092 8 12112
mp 948 12113 1016
+ 1 794
= 12115 794
+ 11799 792
+ 1162 12117
= 12118 11800
imp 4321 12119
imp 12116 12120
= 12118 11804
imp 4328 12122
imp 12116 12123
all 12124
= 12115 20
= 12118 372
imp 4328 12127
imp 12126 12128
all 12129
all 12130
+ 11799 113
+ 1162 12132
= 12133 372
imp 1846 12134
imp 12126 12135
all 12136
all 12137
all 12138
+ 989 12132
= 12140 372
imp 366 12141
imp 12126 12142
all 12143
all 12144
all 12145
all 12146
spec 1008 794 1009
spec 12147 57 12148
spec 12139 792 12149
spec 12131 794 12150
spec 12125 794 12151
spec 12121 20 12152
spec 6 794 690
mp 12116 12153 12154
mp 4321 12155 4368
mp 12085 12114 12156
mp 12048 12083 12157
= 11663 12045
= 11655 0
= 12041 8325
imp 12160 12161
imp 8324 12162
= 11677 0
+ 57 11677
= 12165 11
imp 12164 12166
imp 3783 12167
all 12168
spec 3792 11663 3793
spec 12169 8012 12170
spec 12163 12045 12171
mp 8096 12172 8160
+ 54 12044
+ 12174 7907
+ 12044 7906
= 12176 12044
+ 12050 7911
= 12178 12050
+ 54 12050
+ 12180 7915
= 12181 12053
imp 12179 12182
imp 948 12183
+ 12059 7920
= 12185 8
+ 54 12059
+ 12187 7924
= 12188 869
imp 12186 12189
imp 948 12190
all 12191
+ 12069 1268
= 12193 8
+ 54 12069
+ 12195 7932
= 12196 372
imp 12194 12197
imp 967 12198
all 12199
all 12200
+ 11903 792
+ 824 12202
+ 12203 113
= 12204 8
+ 54 12203
+ 12206 981
= 12207 372
imp 12205 12208
imp 967 12209
all 12210
all 12211
all 12212
spec 997 12044 1010
spec 12213 7906 12214
spec 12201 57 12215
spec 12192 12044 12216
spec 12184 0 12217
mp 948 12218 1016
+ 12043 7007
= 12220 12043
+ 12049 7019
= 12222 12049
+ 12088 7340
= 12224 12088
imp 12223 12225
imp 823 12226
+ 12058 7031
= 12228 8
+ 12095 7349
= 12230 869
imp 12229 12231
imp 823 12232
all 12233
+ 12068 1267
= 12235 8
+ 12103 7968
= 12237 372
imp 12236 12238
imp 874 12239
all 12240
all 12241
+ 12202 113
= 12243 8
+ 61 12202
+ 12245 908
= 12246 372
imp 12244 12247
imp 874 12248
all 12249
all 12250
all 12251
spec 924 12043 937
spec 12252 7007 12253
spec 12242 57 12254
spec 12234 12043 12255
spec 12227 8 12256
mp 823 12257 943
+ 12117 1506
= 12259 12117
imp 1159 12260
imp 4069 12261
= 12259 11804
imp 1511 12263
imp 4069 12264
all 12265
= 12259 372
imp 1511 12267
imp 11971 12268
all 12269
all 12270
+ 12117 908
= 12272 372
imp 1181 12273
imp 11971 12274
all 12275
all 12276
all 12277
spec 11992 792 12005
spec 12278 1 12279
spec 12271 794 12280
spec 12266 792 12281
spec 12262 20 12282
mp 4069 12283 4099
mp 1159 12284 1216
mp 12221 12258 12285
mp 12177 12219 12286
= 11662 12174
+ 803 12050
= 11654 12289
+ 12289 0
= 11655 12291
imp 105 12292
imp 12290 12293
= 11676 8
= 11677 11
imp 281 12296
imp 12295 12297
all 12298
= 11697 8
+ 11697 20
= 12301 11
imp 281 12302
imp 12300 12303
all 12304
all 12305
spec 351 11662 690
spec 12306 0 12307
spec 12299 12174 12308
spec 12294 7907 12309
= 11654 0
+ 803 7009
+ 54 12312
+ 8208 12313
+ 8207 12312
= 12315 12044
+ 355 7021
+ 8212 12317
= 12318 12050
+ 54 12317
+ 8215 12320
= 12321 12180
imp 12319 12322
imp 1345 12323
+ 810 7033
+ 8220 12325
= 12326 8
+ 54 12325
+ 8223 12328
= 12329 1359
imp 12327 12330
imp 1345 12331
all 12332
+ 811 804
+ 8229 12334
= 12335 8
+ 54 12334
+ 8232 12337
= 12338 372
imp 12336 12339
imp 1364 12340
all 12341
all 12342
spec 8694 12312 8695
spec 12343 1 12344
spec 12333 12044 12345
spec 12324 0 12346
mp 1345 12347 1399
+ 7214 7009
= 12349 12043
+ 7224 7021
= 12351 12049
+ 7505 7025
= 12353 12088
imp 12352 12354
imp 823 12355
+ 7235 7033
= 12357 8
+ 7513 7037
= 12359 869
imp 12358 12360
imp 823 12361
all 12362
+ 2678 804
= 12364 8
+ 54 804
+ 8271 12366
= 12367 372
imp 12365 12368
imp 874 12369
all 12370
all 12371
spec 8731 7009 8732
spec 12372 57 12373
spec 12363 12043 12374
spec 12356 8 12375
mp 823 12376 943
+ 2926 1161
= 12378 12117
imp 4323 12379
imp 4321 12380
= 12378 11804
imp 7064 12382
imp 4321 12383
all 12384
= 4320 20
= 12378 372
imp 7064 12387
imp 12386 12388
all 12389
all 12390
+ 2926 4339
= 12392 372
imp 2164 12393
imp 12386 12394
all 12395
all 12396
all 12397
+ 916 4339
= 12399 372
imp 366 12400
imp 12386 12401
all 12402
all 12403
all 12404
all 12405
spec 935 792 936
spec 12406 1 12407
spec 12398 792 12408
spec 12391 794 12409
spec 12385 792 12410
spec 12381 20 12411
mp 4321 12412 4368
mp 4323 12413 4361
mp 12350 12377 12414
mp 12316 12348 12415
= 6902 12313
= 11654 8769
imp 7098 12418
imp 8768 12419
= 11675 0
= 11676 11
imp 12421 12422
imp 8773 12423
all 12424
spec 8785 6902 8786
spec 12425 8208 12426
spec 12420 12313 12427
mp 8322 12428 8463
+ 7905 7905
+ 7183 7183
= 12431 12312
+ 7788 7788
= 12433 12317
+ 7914 7914
= 12435 12320
imp 12434 12436
imp 1345 12437
+ 7800 7800
= 12439 8
+ 7923 7923
= 12441 1359
imp 12440 12442
imp 1345 12443
all 12444
+ 1563 1563
= 12446 8
+ 7931 7931
= 12448 372
imp 12447 12449
imp 1364 12450
all 12451
all 12452
+ 1742 908
= 12454 372
imp 7822 12455
imp 1364 12456
all 12457
all 12458
all 12459
spec 1392 7183 1393
spec 12460 7183 12461
spec 12453 1 12462
spec 12445 12312 12463
spec 12438 0 12464
mp 1345 12465 1399
= 7147 7025
imp 7837 12467
imp 1345 12468
= 7156 1359
imp 7154 12470
imp 1345 12471
all 12472
+ 7164 7164
= 12474 372
imp 7849 12475
imp 1364 12476
all 12477
all 12478
spec 7981 7135 7982
spec 12479 1 12480
spec 12473 7009 12481
spec 12469 8 12482
mp 1345 12483 1399
mp 7137 12484 7874
mp 12432 12466 12485
= 6916 7997
imp 7191 12487
imp 7996 12488
= 11675 11
imp 8774 12490
imp 7196 12491
all 12492
spec 8006 6894 8007
spec 12493 7905 12494
spec 12489 7905 12495
mp 7994 12496 8162
mp 7994 12497 8162
subst 7098 12430 12313 12486 12498
mp 12417 12429 12499
subst 12311 12314 12174 12416 12500
mp 12288 12310 12501
mp 7993 12502 8200
subst 12160 12175 12045 12287 12503
mp 12159 12173 12504
subst 12042 12046 11725 12158 12505
spec 353 11663 690
subst 12039 12040 11725 12506 12507
mp 12015 12038 12508
mp 9635 12509 10000
subst 11721 11871 11725 12014 12510
subst 11721 11725 11712 11870 12511
mp 11718 11719 12512
intro 12513
mp 11674 11716 12514
= 7726 11654
imp 12516 95
all 12517
imp 12518 95
= 7743 11676
imp 12520 95
all 12521
imp 12522 95
+ 11676 8
= 11685 12524
imp 12525 95
all 12526
imp 12527 95
imp 10070 12528
imp 12523 12529
+ 11853 0
= 12531 11697
imp 12532 95
all 12533
imp 12534 95
+ 11855 0
+ 11697 8
= 12536 12537
imp 12538 95
all 12539
imp 12540 95
imp 109 12541
imp 12535 12542
all 12543
+ 237 362
s 12545
+ 8835 12546
+ 12547 0
= 12548 113
imp 12549 95
all 12550
imp 12551 95
+ 12547 20
+ 12553 0
= 12554 136
imp 12555 95
all 12556
imp 12557 95
imp 109 12558
imp 12552 12559
all 12560
all 12561
spec 145 7769 690
spec 12562 11662 12563
spec 12544 6894 12564
spec 12530 0 12565
spec 8820 6902 8853
mp 8808 12567 8862
mp 11641 12568 690
mp 12519 12566 12569
mp 11005 12570 690
mp 11670 12515 12571
mp 11661 11664 12572
intro 12573
mp 11006 11653 12574
intro 12575
intro 12576
gen 12577
gen 12578
gen 12579
spec 11645 237 12580
spec 11637 113 12581
spec 11627 0 12582
mp 564 12583 690
mp 578 12584 690
mp 11445 690 12585
* 534 57
+ 12587 0
= 12588 563
spec 11448 57 690
* 519 57
+ 12591 0
= 12592 558
imp 559 12593
* 614 57
+ 12595 0
= 12596 6885
imp 7677 12597
all 12598
* 6894 57
+ 12600 0
= 12601 6899
imp 7686 12602
all 12603
all 12604
* 6915 57
+ 12606 8
= 11468 12607
imp 12608 95
all 12609
imp 12610 95
+ 12607 0
= 12612 6951
imp 12613 95
all 12614
imp 12615 95
* 549 57
+ 12617 20
+ 12618 0
= 12619 8
imp 12620 95
all 12621
imp 12622 95
= 11 12618
imp 12624 95
all 12625
imp 12626 95
= 12607 0
imp 12627 12628
imp 12623 12629
spec 206 12601 690
spec 12630 6899 12631
= 7696 12607
imp 12633 95
all 12634
imp 12635 95
imp 12636 95
spec 7713 12601 7714
+ 6951 12607
s 12639
+ 12640 0
= 12641 12639
imp 12642 95
all 12643
imp 12644 95
+ 6899 12601
spec 173 12646 690
= 7726 12639
imp 12648 95
all 12649
imp 12650 95
= 12641 7725
imp 12652 95
all 12653
imp 12654 95
+ 6971 12618
s 12656
+ 12657 0
= 12658 7738
imp 12659 95
all 12660
imp 12661 95
= 12658 8
imp 12663 95
all 12664
imp 12665 95
imp 7747 12666
imp 12662 12667
+ 12587 113
+ 7754 12669
s 12670
+ 12671 0
= 12672 20
imp 12673 95
all 12674
imp 12675 95
= 12672 8
imp 12677 95
all 12678
imp 12679 95
imp 109 12680
imp 12676 12681
all 12682
s 12646
spec 126 12684 690
spec 12683 7769 12685
spec 12668 12646 12686
+ 12684 1
= 12688 7769
spec 12653 1 690
+ 12640 1
= 12691 0
+ 7779 9545
+ 7796 9551
= 12694 7796
imp 8478 12695
imp 823 12696
+ 9675 9561
= 12698 869
imp 8486 12699
imp 823 12700
all 12701
+ 9682 9569
= 12703 372
imp 8493 12704
imp 874 12705
all 12706
all 12707
spec 11762 7906 11763
spec 12708 57 12709
spec 12702 7378 12710
spec 12697 0 12711
mp 823 12712 943
mp 8476 12713 8550
= 12684 7779
= 12640 11841
= 12691 11843
imp 4110 12717
imp 12716 12718
= 12657 8
+ 12657 1
= 12721 11
imp 4110 12722
imp 12720 12723
all 12724
= 12671 8
+ 12671 20
= 12727 11
imp 281 12728
imp 12726 12729
all 12730
all 12731
spec 351 12684 690
spec 12732 1 12733
spec 12725 7779 12734
spec 12719 9545 12735
= 12640 0
+ 57 12646
+ 57 12639
= 12739 0
+ 61 8580
+ 8012 12741
+ 61 8585
+ 8021 12743
= 12744 7796
imp 8587 12745
imp 948 12746
+ 61 8593
+ 8031 12748
= 12749 869
imp 8595 12750
imp 948 12751
all 12752
+ 61 8603
+ 8039 12754
= 12755 372
imp 8605 12756
imp 967 12757
all 12758
all 12759
spec 9401 8580 9402
spec 12760 57 12761
spec 12753 7378 12762
spec 12747 0 12763
mp 948 12764 1016
mp 8584 12765 8643
= 12646 12741
= 12639 0
= 12739 8325
imp 12768 12769
imp 8324 12770
= 12656 0
+ 57 12656
= 12773 11
imp 12772 12774
imp 3783 12775
all 12776
spec 3792 12646 3793
spec 12777 8012 12778
spec 12771 12741 12779
mp 8096 12780 8160
+ 8208 7782
+ 8215 7793
= 12783 12743
imp 8664 12784
imp 948 12785
+ 8223 7804
= 12787 869
imp 8670 12788
imp 948 12789
all 12790
+ 8232 7813
= 12792 372
imp 8677 12793
imp 967 12794
all 12795
all 12796
+ 8687 981
= 12798 372
imp 8686 12799
imp 967 12800
all 12801
all 12802
all 12803
spec 997 8207 1010
spec 12804 7183 12805
spec 12797 57 12806
spec 12791 8580 12807
spec 12786 0 12808
mp 948 12809 1016
mp 8662 12810 8765
= 12601 7782
= 12639 8769
imp 12628 12813
imp 8768 12814
= 12618 0
= 12656 11
imp 12816 12817
imp 8773 12818
all 12819
spec 8785 12601 8786
spec 12820 8208 12821
spec 12815 7782 12822
mp 8322 12823 8463
= 12600 7905
= 12606 7995
= 12607 7997
imp 105 12827
imp 12826 12828
= 12617 8
= 12618 11
imp 281 12831
imp 12830 12832
all 12833
= 12587 8
+ 12587 20
= 12836 11
imp 281 12837
imp 12835 12838
all 12839
all 12840
spec 351 12600 690
spec 12841 0 12842
spec 12834 7905 12843
spec 12829 7907 12844
= 12606 0
* 57 6894
* 57 6915
= 12848 0
* 57 7905
* 57 7183
= 12851 7183
* 57 1
= 12853 1
* 57 7788
= 12855 7788
* 57 7914
= 12857 7914
imp 12856 12858
imp 12854 12859
* 57 7800
= 12861 8
* 57 7923
= 12863 1359
imp 12862 12864
imp 12854 12865
all 12866
= 12853 20
* 57 1563
= 12869 8
* 57 7931
= 12871 372
imp 12870 12872
imp 12868 12873
all 12874
all 12875
= 790 8
* 57 908
= 12878 372
imp 12877 12879
imp 12868 12880
all 12881
all 12882
all 12883
= 791 20
* 57 396
= 12886 372
imp 12877 12887
imp 12885 12888
all 12889
all 12890
all 12891
all 12892
spec 405 57 690
spec 12893 1 12894
spec 12884 7183 12895
spec 12876 1 12896
spec 12867 7183 12897
spec 12860 0 12898
spec 52 57 690
mp 12854 12899 12900
* 57 7135
= 12902 7135
* 57 7143
= 12904 7143
* 57 7146
= 12906 7146
imp 12905 12907
imp 12854 12908
* 57 7152
= 12910 8
* 57 7155
= 12912 1359
imp 12911 12913
imp 12854 12914
all 12915
* 57 1557
= 12917 8
* 57 7164
= 12919 372
imp 12918 12920
imp 12868 12921
all 12922
all 12923
spec 12884 7135 12895
spec 12924 1 12925
spec 12916 7135 12926
spec 12909 8 12927
mp 12854 12928 12900
* 57 57
= 12930 57
* 57 1829
= 12932 1829
imp 12931 12933
imp 12931 12934
= 12930 8
= 12932 869
imp 12936 12937
imp 12931 12938
all 12939
= 12930 20
= 12932 372
imp 12936 12942
imp 12941 12943
all 12944
all 12945
* 57 981
= 12947 372
imp 12877 12948
imp 12941 12949
all 12950
all 12951
all 12952
spec 12893 57 12894
spec 12953 57 12954
spec 12946 57 12955
spec 12940 57 12956
spec 12935 20 12957
spec 59 57 690
mp 12931 12958 12959
mp 12931 12960 12959
mp 12903 12929 12961
mp 12852 12901 12962
= 12848 61
imp 7191 12964
imp 3114 12965
* 57 549
= 12967 65
imp 8774 12968
imp 3783 12969
all 12970
= 789 65
imp 281 12972
imp 3783 12973
all 12974
all 12975
spec 389 57 690
spec 12976 6894 12977
spec 12971 57 12978
spec 12966 7905 12979
mp 3114 12980 3125
mp 7994 12981 8162
subst 12849 12850 7905 12963 12982
* 6915 0
* 0 6915
= 12984 12985
spec 72 6894 690
spec 12986 57 12987
subst 12846 12847 7905 12983 12988
mp 12825 12845 12989
mp 7993 12990 8200
subst 12628 7908 7782 7992 12991
mp 12812 12824 12992
subst 12768 12782 12741 12811 12993
mp 12767 12781 12994
subst 12740 12742 7779 12766 12995
spec 353 12646 690
subst 12737 12738 7779 12996 12997
mp 12715 12736 12998
mp 9635 12999 10000
subst 12692 12693 7779 12714 13000
subst 12692 7779 7769 8472 13001
mp 12689 12690 13002
intro 13003
mp 12655 12687 13004
spec 8820 12601 8853
mp 8808 13006 8862
mp 12636 13007 690
mp 12651 13005 13008
mp 12645 12647 13009
intro 13010
mp 12637 12638 13011
mp 12616 12632 13012
s 12607
+ 13014 0
= 13015 6951
imp 13016 95
all 13017
imp 13018 95
imp 13019 95
s 12618
+ 13021 0
= 13022 8
imp 13023 95
all 13024
imp 13025 95
imp 13026 95
imp 13027 12627
spec 343 12601 690
spec 13028 6899 13029
+ 7635 6951
s 13031
+ 13032 0
= 13033 13031
imp 13034 95
all 13035
imp 13036 95
+ 7685 6899
spec 173 13038 690
+ 6951 13014
+ 13040 0
= 13041 13031
imp 13042 95
all 13043
imp 13044 95
= 13033 13040
imp 13046 95
all 13047
imp 13048 95
+ 7197 6971
s 13050
+ 13051 0
+ 6971 13021
= 13052 13053
imp 13054 95
all 13055
imp 13056 95
+ 13053 0
= 13058 8
imp 13059 95
all 13060
imp 13061 95
= 13052 8
imp 13063 95
all 13064
imp 13065 95
imp 13062 13066
imp 13057 13067
+ 7892 7754
s 13069
+ 13070 0
= 13071 20
imp 13072 95
all 13073
imp 13074 95
= 13071 8
imp 13076 95
all 13077
imp 13078 95
imp 109 13079
imp 13075 13080
all 13081
s 12601
+ 6899 13083
s 13038
spec 126 13085 690
spec 13082 13084 13086
spec 13068 13038 13087
+ 13085 1
= 13089 13084
spec 13047 1 690
+ 13032 1
= 13092 0
= 0 13040
= 13040 0
+ 803 9018
+ 61 13096
+ 8208 13097
+ 8207 13096
= 13099 7378
+ 355 9024
+ 8212 13101
= 13102 7791
+ 61 13101
+ 8215 13104
= 13105 7796
imp 13103 13106
imp 948 13107
+ 810 9036
+ 8220 13109
= 13110 8
+ 61 13109
+ 8223 13112
= 13113 869
imp 13111 13114
imp 948 13115
all 13116
+ 811 4622
+ 8229 13118
= 13119 8
+ 61 13118
+ 8232 13121
= 13122 372
imp 13120 13123
imp 967 13124
all 13125
all 13126
spec 12804 13096 12805
spec 13127 57 13128
spec 13117 7378 13129
spec 13108 0 13130
mp 948 13131 1016
+ 7214 9018
= 13133 7009
+ 7224 9024
= 13135 7021
+ 7505 10264
= 13137 7339
imp 13136 13138
imp 823 13139
+ 7235 9036
= 13141 8
+ 7513 10272
= 13143 869
imp 13142 13144
imp 823 13145
all 13146
+ 2678 4622
= 13148 8
+ 54 4622
+ 8271 13150
= 13151 372
imp 13149 13152
imp 874 13153
all 13154
all 13155
spec 8731 9018 8732
spec 13156 57 13157
spec 13147 7009 13158
spec 13140 8 13159
mp 823 13160 943
+ 2926 4884
= 13162 1161
imp 4323 13163
imp 1828 13164
= 13162 1169
imp 7064 13166
imp 1828 13167
all 13168
= 13162 372
imp 7064 13170
imp 1839 13171
all 13172
all 13173
spec 8757 792 8758
spec 13174 792 13175
spec 13169 792 13176
spec 13165 20 13177
mp 1828 13178 1876
mp 4323 13179 4361
mp 13134 13161 13180
mp 13100 13132 13181
= 13083 13097
= 13014 0
= 13040 8769
imp 13184 13185
imp 8768 13186
= 13021 0
= 13053 11
imp 13188 13189
imp 8773 13190
all 13191
spec 8785 13083 8786
spec 13192 8208 13193
spec 13187 13097 13194
mp 8322 13195 8463
+ 57 12601
+ 57 12607
= 13198 0
+ 8012 7782
+ 7475 7183
= 13201 13096
+ 8017 7788
= 13203 13101
+ 8021 7793
= 13205 13104
imp 13204 13206
imp 948 13207
+ 8027 7800
= 13209 8
+ 8031 7804
= 13211 869
imp 13210 13212
imp 948 13213
all 13214
+ 814 1563
= 13216 8
+ 8039 7813
= 13218 372
imp 13217 13219
imp 967 13220
all 13221
all 13222
spec 9401 7183 9402
spec 13223 57 13224
spec 13215 13096 13225
spec 13208 0 13226
mp 948 13227 1016
= 10388 10264
imp 9210 13229
imp 1345 13230
= 10393 1359
imp 9217 13232
imp 1345 13233
all 13234
+ 7439 7164
= 13236 372
imp 9225 13237
imp 1364 13238
all 13239
all 13240
spec 9429 7135 9430
spec 13241 1 13242
spec 13235 9018 13243
spec 13231 8 13244
mp 1345 13245 1399
mp 9208 13246 9264
mp 13202 13228 13247
= 13198 8325
imp 12628 13249
imp 8324 13250
+ 57 12618
= 13252 11
imp 12816 13253
imp 3783 13254
all 13255
spec 3792 12601 3793
spec 13256 8012 13257
spec 13251 7782 13258
mp 8096 13259 8160
mp 12812 13260 12992
subst 13199 13200 13097 13248 13261
spec 353 12601 690
subst 13184 13197 13097 13262 13263
mp 13183 13196 13264
subst 13095 13098 7779 13182 13265
refl 13084
law 13267
subst 13094 13084 7779 13266 13268
= 13085 7779
= 13032 11841
= 13092 11843
imp 4110 13272
imp 13271 13273
= 13051 8
+ 13051 1
= 13276 11
imp 4110 13277
imp 13275 13278
all 13279
= 13070 8
+ 13070 20
= 13282 11
imp 281 13283
imp 13281 13284
all 13285
all 13286
spec 351 13085 690
spec 13287 1 13288
spec 13280 7779 13289
spec 13274 9545 13290
= 13032 0
+ 57 13038
+ 57 13031
= 13294 0
= 13038 12741
= 13031 0
= 13294 8325
imp 13297 13298
imp 8324 13299
= 13050 0
+ 57 13050
= 13302 11
imp 13301 13303
imp 3783 13304
all 13305
spec 3792 13038 3793
spec 13306 8012 13307
spec 13300 12741 13308
mp 8096 13309 8160
+ 7782 8208
+ 7183 8207
= 13312 8580
+ 7788 8212
= 13314 8585
+ 7793 8215
= 13316 12743
imp 13315 13317
imp 823 13318
+ 7800 8220
= 13320 8
+ 7804 8223
= 13322 869
imp 13321 13323
imp 823 13324
all 13325
+ 1563 8229
= 13327 8
+ 7813 8232
= 13329 372
imp 13328 13330
imp 874 13331
all 13332
all 13333
spec 7830 8207 7831
spec 13334 57 13335
spec 13326 8580 13336
spec 13319 0 13337
mp 823 13338 943
= 7503 7418
= 7506 7421
imp 13340 13341
imp 948 13342
= 7514 869
imp 7512 13344
imp 948 13345
all 13346
+ 1557 2678
= 13348 8
+ 7164 8271
= 13350 372
imp 13349 13351
imp 967 13352
all 13353
all 13354
spec 7865 7214 7866
spec 13355 57 13356
spec 13347 7410 13357
spec 13343 8 13358
mp 948 13359 1016
spec 7536 20 7548
mp 1828 13361 1876
mp 823 13362 943
mp 7497 13360 13363
mp 13313 13339 13364
= 13031 7882
imp 7558 13366
imp 7880 13367
= 13050 11
imp 8329 13369
imp 7886 13370
all 13371
spec 7899 6899 7900
spec 13372 7782 13373
spec 13368 8208 13374
mp 7878 13375 8202
mp 8322 13376 8463
subst 13297 13311 12741 13365 13377
mp 13296 13310 13378
subst 13295 12742 7779 12766 13379
spec 353 13038 690
subst 13292 13293 7779 13380 13381
mp 13270 13291 13382
mp 9635 13383 10000
subst 13093 12693 7779 12714 13384
subst 13093 7779 13084 13269 13385
mp 13090 13091 13386
intro 13387
mp 13049 13088 13388
= 11468 7635
imp 13390 95
all 13391
imp 13392 95
+ 6971 0
= 13394 7197
imp 13395 95
all 13396
imp 13397 95
+ 7197 8
= 13058 13399
imp 13400 95
all 13401
imp 13402 95
imp 13026 13403
imp 13398 13404
+ 7754 0
= 13406 7892
imp 13407 95
all 13408
imp 13409 95
+ 8780 0
+ 7892 8
= 13411 13412
imp 13413 95
all 13414
imp 13415 95
imp 109 13416
imp 13410 13417
all 13418
+ 12545 0
= 13420 113
imp 13421 95
all 13422
imp 13423 95
+ 12545 20
+ 13425 0
= 13426 136
imp 13427 95
all 13428
imp 13429 95
imp 109 13430
imp 13424 13431
all 13432
all 13433
spec 145 6899 690
spec 13434 7685 13435
spec 13419 13083 13436
spec 13405 6899 13437
= 6899 7685
= 13394 8
imp 13440 95
all 13441
imp 13442 95
imp 7558 13443
spec 111 6899 690
spec 13444 7685 13445
= 0 7635
refl 7685
law 13448
subst 13447 7685 6899 690 13449
mp 13439 13446 13450
mp 13393 13438 13451
mp 13019 13452 690
mp 13045 13389 13453
mp 13037 13039 13454
intro 13455
mp 13020 13030 13456
mp 12611 13013 13457
intro 13458
gen 13459
gen 13460
gen 13461
spec 12605 237 13462
spec 12599 113 13463
spec 12594 0 13464
mp 564 13465 690
mp 12589 12590 13466
intro 13467
mp 11450 12586 13468
intro 13469
intro 13470
mp 11454 11619 13471
intro 13472
mp 11457 11459 13473
intro 13474
imp 11323 11315
imp 11342 11333
all 13477
spec 219 563 690
spec 13478 534 13479
spec 13476 0 13480
mp 11314 13481 690
mp 562 13482 690
mp 564 13475 13483
intro 13484
intro 13485
mp 580 11439 13486
intro 13487
mp 571 690 690
intro 13489
intro 13490
mp 11313 690 13491
intro 13492
dne 13493
mp 571 13488 13494
intro 13495
mp 565 690 690
intro 13497
intro 13498
mp 11313 690 13499
intro 13500
dne 13501
mp 565 13496 13502
intro 13503
mp 557 690 690
intro 13505
intro 13506
mp 11356 690 13507
intro 13508
dne 13509
mp 557 13504 13510
intro 13511
mp 552 690 690
intro 13513
intro 13514
mp 11356 690 13515
intro 13516
dne 13517
mp 552 13512 13518
intro 13519
mp 543 690 690
intro 13521
intro 13522
mp 11419 690 13523
intro 13524
dne 13525
mp 543 13520 13526
intro 13527
mp 536 690 690
intro 13529
intro 13530
mp 11419 690 13531
intro 13532
dne 13533
mp 536 13528 13534
intro 13535
mp 11151 690 690
intro 13537
intro 13538
mp 11153 690 13539
intro 13540
dne 13541
mp 523 13542 690
mp 527 690 690
intro 13544
intro 13545
mp 11149 13543 13546
intro 13547
dne 13548
intro 13549
mp 528 13536 13550
intro 13551
intro 13552
intro 13553
intro 13554
intro 13555
gen 13556
gen 13557
gen 13558
gen 13559
gen 13560
gen 13561
intro 13562
imp 293 183
+ 149 0
= 13565 128
imp 13566 95
imp 457 13567
imp 13568 95
imp 13569 95
all 13570
imp 13571 95
imp 299 13572
imp 13573 95
imp 13564 13574
imp 13575 95
imp 13576 95
all 13577
= 438 237
imp 13579 95
imp 322 13580
imp 13581 95
imp 13582 95
all 13583
imp 13584 95
imp 479 13585
imp 13586 95
imp 475 13587
imp 13588 95
imp 13589 95
all 13590
imp 13591 95
spec 487 20 690
spec 13592 8 13593
= 28 128
imp 13595 95
all 13596
imp 13597 95
+ 8 76
= 13599 113
spec 13596 76 690
+ 20 149
= 13602 0
imp 542 452
= 221 128
imp 13605 95
all 13606
imp 13607 95
= 148 237
imp 13609 95
imp 273 13610
imp 13611 95
imp 13612 95
all 13613
imp 13614 95
imp 13608 13615
imp 13616 95
imp 13604 13617
imp 13618 95
= 0 128
imp 542 13620
+ 395 8
= 13622 237
imp 13623 95
all 13624
imp 13625 95
imp 13626 95
imp 457 13627
imp 13628 95
imp 13608 13629
imp 13630 95
imp 13621 13631
imp 13632 95
imp 13633 13566
imp 13619 13634
= 128 1
imp 13636 452
= 221 237
imp 13638 95
all 13639
imp 13640 95
= 10 362
imp 13642 95
all 13643
imp 13644 95
* 237 20
+ 13646 0
= 13647 362
imp 13648 95
imp 13645 13649
imp 13650 95
imp 13651 95
all 13652
imp 13653 95
imp 13641 13654
imp 13655 95
imp 13637 13656
imp 13657 95
= 0 237
imp 13636 13659
+ 369 8
= 13661 362
imp 13662 95
all 13663
imp 13664 95
imp 13665 95
imp 273 13666
imp 13667 95
imp 13641 13668
imp 13669 95
imp 13660 13670
imp 13671 95
imp 13672 276
imp 13658 13673
all 13674
= 458 613
imp 13676 95
imp 457 13677
imp 13678 95
imp 13679 95
all 13680
imp 13681 95
imp 299 13682
imp 13683 95
imp 453 13684
imp 13685 95
= 0 362
imp 293 13687
= 323 613
imp 13689 95
all 13690
imp 13691 95
imp 13692 95
imp 322 13693
imp 13694 95
imp 299 13695
imp 13696 95
imp 13688 13697
imp 13698 95
= 438 362
imp 13699 13700
imp 13686 13701
all 13702
all 13703
spec 500 113 690
spec 13704 20 13705
spec 13675 0 13706
spec 13635 8 13707
mp 13576 13708 690
mp 316 13709 690
* 0 20
+ 13711 8
+ 149 20
= 0 13713
= 13713 45
* 0 113
= 304 13716
spec 72 20 690
spec 13717 0 13718
refl 372
law 13720
subst 13715 76 13711 13719 13721
subst 13714 372 13712 13722 13721
+ 8 13711
= 28 45
spec 18 8 690
spec 13725 13711 13726
= 13602 28
refl 13599
law 13729
subst 13728 76 13711 13719 13730
subst 13603 13724 13712 13727 13731
subst 13603 13712 372 13723 13732
subst 13603 372 113 13710 13733
mp 13600 13601 13734
intro 13735
mp 13598 690 13736
intro 13737
gen 13738
mp 13578 13594 13739
intro 13740
dne 13741
intro 13742
gen 13743
gen 13744
gen 13745
mp 518 13563 13746
intro 13747
imp 293 95
imp 542 293
+ 264 0
= 13751 237
imp 13752 95
imp 273 13753
imp 13754 95
imp 13755 95
all 13756
imp 13757 95
imp 13608 13758
imp 13759 95
imp 13750 13760
imp 13761 95
imp 13633 462
imp 13762 13763
imp 13608 13764
imp 13672 279
imp 13658 13766
imp 13641 13767
all 13768
imp 13700 95
imp 322 13770
imp 13771 95
imp 13699 13772
imp 13686 13773
imp 299 13774
all 13775
all 13776
spec 494 113 690
spec 13777 20 13778
spec 13769 8 13779
spec 13765 0 13780
= 1 20
imp 13782 95
= 5 113
imp 13784 95
all 13785
imp 13786 95
imp 4110 95
imp 13788 225
imp 103 13789
spec 202 1 690
spec 13790 20 13791
spec 103 20 690
mp 13787 13792 13793
subst 183 1 20 690 5886
mp 293 690 13795
intro 13796
mp 13783 13794 13797
mp 299 13781 13798
mp 469 13799 690
mp 334 13800 690
mp 439 690 690
intro 13802
intro 13803
mp 441 13801 13804
intro 13805
dne 13806
mp 439 690 13807
intro 13808
+ 383 8
= 13810 0
mp 318 690 690
intro 13812
intro 13813
mp 333 690 13814
intro 13815
dne 13816
mp 293 13817 690
spec 6 0 690
= 13810 16
= 383 0
= 383 13711
refl 75
law 13823
subst 13822 20 1 690 13824
subst 13821 803 1 2578 13825
refl 438
law 13827
subst 13820 75 1 13826 13828
subst 13811 5 0 13819 13829
subst 13811 0 113 13818 13830
mp 439 690 13831
intro 13832
mp 13749 13809 13833
intro 13834
dne 13835
intro 13836
intro 13837
gen 13838
gen 13839
gen 13840
gen 13841
mp 501 13748 13842
intro 13843
mp 466 690 690
intro 13845
intro 13846
mp 468 690 13847
intro 13848
dne 13849
mp 299 13850 690
= 161 128
imp 13852 95
all 13853
imp 13854 95
= 13810 128
imp 13856 95
imp 13855 13857
imp 13858 95
+ 395 20
= 13860 237
imp 13861 95
all 13862
imp 13863 95
imp 13864 95
imp 13855 13865
imp 13866 95
imp 263 13862
imp 13868 95
+ 391 0
= 13870 362
imp 13871 95
imp 13645 13872
imp 13873 95
= 8 20
imp 13875 95
imp 607 13876
= 161 237
imp 13878 95
all 13879
imp 13880 95
+ 264 8
= 13882 237
imp 13883 95
imp 13881 13884
imp 13885 95
= 259 362
imp 13887 95
all 13888
imp 13889 95
+ 391 20
= 13891 362
imp 13892 95
imp 13890 13893
imp 13894 95
* 237 8
+ 13896 0
= 13897 362
imp 13898 95
imp 13645 13899
imp 13900 95
imp 622 282
imp 13902 95
imp 13901 13903
imp 13895 13904
= 236 613
imp 13906 95
all 13907
imp 13908 95
* 362 237
+ 13910 113
= 13911 613
imp 13912 95
imp 13909 13913
imp 13914 95
= 10 613
imp 13916 95
all 13917
imp 13918 95
* 362 8
+ 13920 0
= 13921 613
imp 13922 95
imp 13919 13923
imp 13924 95
imp 607 95
imp 5823 13926
imp 13927 95
imp 13925 13928
imp 13915 13929
all 13930
= 259 629
imp 13932 95
all 13933
imp 13934 95
* 613 362
+ 13936 20
= 13937 629
imp 13938 95
imp 13935 13939
imp 13940 95
= 10 629
imp 13942 95
all 13943
imp 13944 95
* 613 8
+ 13946 0
= 13947 629
imp 13948 95
imp 13945 13949
imp 13950 95
imp 2488 282
imp 13952 95
imp 13951 13953
imp 13941 13954
all 13955
all 13956
= 259 644
imp 13958 95
all 13959
imp 13960 95
* 629 113
+ 13962 20
= 13963 644
imp 13964 95
imp 13961 13965
imp 13966 95
= 10 644
imp 13968 95
all 13969
imp 13970 95
* 629 8
+ 13972 0
= 13973 644
imp 13974 95
imp 13971 13975
imp 13976 95
imp 13977 284
imp 13967 13978
all 13979
all 13980
all 13981
= 265 658
imp 13983 95
imp 263 13984
imp 13985 95
= 275 658
imp 13987 95
imp 273 13988
imp 13989 95
imp 13990 284
imp 13986 13991
all 13992
all 13993
all 13994
all 13995
spec 291 237 690
spec 13996 128 13997
spec 13982 113 13998
spec 13957 8 13999
spec 13931 0 14000
spec 13905 20 14001
mp 13886 14002 690
mp 13869 14003 690
mp 13875 690 690
intro 14005
intro 14006
mp 13877 14004 14007
intro 14008
dne 14009
subst 13874 8 20 14010 690
intro 14011
mp 263 690 690
mp 13861 14013 690
intro 14014
mp 13869 14012 14015
mp 269 690 14016
intro 14017
gen 14018
mp 13863 690 14019
intro 14020
dne 14021
intro 14022
mp 13864 690 690
intro 14024
intro 14025
mp 13866 690 14026
intro 14027
dne 14028
mp 13864 14023 14029
intro 14030
mp 13855 690 690
intro 14032
intro 14033
mp 13866 690 14034
intro 14035
dne 14036
mp 13855 14031 14037
intro 14038
= 8 128
imp 542 14040
imp 13608 13867
imp 14042 95
imp 14041 14043
mp 14042 690 690
intro 14045
intro 14046
mp 14044 690 14047
intro 14048
dne 14049
mp 13608 14050 690
mp 13867 14039 14051
intro 14052
mp 459 690 690
intro 14054
intro 14055
mp 461 690 14056
intro 14057
dne 14058
mp 459 14053 14059
intro 14060
mp 457 690 690
intro 14062
intro 14063
mp 461 690 14064
intro 14065
dne 14066
mp 457 14061 14067
intro 14068
mp 462 14069 690
mp 13859 690 14070
intro 14071
gen 14072
mp 464 13851 14073
intro 14074
dne 14075
intro 14076
intro 14077
intro 14078
gen 14079
gen 14080
gen 14081
gen 14082
mp 495 13844 14083
intro 14084
= 438 128
imp 14086 95
imp 322 14087
imp 14088 95
imp 14089 95
all 14090
imp 14091 95
imp 14092 95
all 14093
imp 14094 95
imp 225 14095
spec 450 8 690
spec 14096 0 14097
spec 13790 0 13791
spec 103 0 690
mp 103 14099 14100
subst 183 1 0 690 5886
mp 183 690 14102
intro 14103
mp 13788 14101 14104
mp 225 14098 14105
imp 13578 95
imp 542 183
imp 279 95
all 14109
imp 14110 95
imp 13608 14111
imp 14112 95
imp 14108 14113
imp 14114 95
imp 14115 95
all 14116
imp 14117 95
spec 14116 8 690
imp 462 13762
imp 279 13658
all 14121
imp 13772 13686
all 14123
all 14124
spec 473 113 690
spec 14125 20 14126
spec 14122 8 14127
spec 14120 0 14128
mp 442 14129 690
mp 469 14119 14130
intro 14131
mp 14118 690 14132
intro 14133
gen 14134
mp 444 690 14135
intro 14136
dne 14137
mp 14107 690 14138
intro 14139
gen 14140
mp 447 14106 14141
intro 14142
dne 14143
mp 486 690 14144
intro 14145
imp 183 5880
* 8 1
+ 14148 0
= 14149 20
imp 14150 95
imp 231 14151
imp 14152 95
imp 14153 95
all 14154
imp 14155 95
imp 225 14156
imp 14157 95
imp 14147 14158
imp 14159 95
spec 484 1 690
intro 5886
mp 14147 690 14162
imp 225 13788
spec 181 1 690
spec 14164 0 14165
mp 225 14166 690
= 0 8
refl 0
law 14169
subst 14168 0 1 690 14170
mp 4110 14167 14171
intro 14172
dne 14173
intro 14174
mp 14157 14163 14175
intro 14176
mp 14160 14161 14177
intro 14178
mp 486 690 14179
intro 14180
mp 184 14146 14181
intro 14182
dne 14183
gen 14184
gen 14185
mp 488 14085 14186
intro 14187
spec 14164 20 14165
= 221 160
imp 14190 95
all 14191
imp 14192 95
imp 178 225
imp 14193 14194
spec 11027 185 11028
spec 14195 20 14196
imp 103 418
spec 167 1 690
spec 14198 0 14199
mp 103 14200 14100
mp 418 14197 14201
mp 322 690 690
intro 14203
intro 14204
mp 441 690 14205
intro 14206
dne 14207
mp 322 14202 14208
mp 299 14189 14209
subst 317 20 1 690 6849
mp 13782 14210 14211
intro 14212
dne 14213
intro 14214
mp 453 690 14215
spec 463 0 690
mp 442 14217 690
intro 14218
intro 14219
mp 466 14216 14220
intro 14221
intro 14222
gen 14223
gen 14224
gen 14225
gen 14226
mp 474 14188 14227
intro 14228
spec 226 0 690
mp 225 14230 690
imp 13572 95
all 14232
imp 14233 95
imp 13585 95
all 14235
imp 14236 95
refl 8
law 14238
subst 502 8 185 690 14239
= 10 160
imp 14241 95
all 14242
imp 14243 95
* 160 0
+ 14245 8
= 14246 128
imp 14247 95
all 14248
imp 14249 95
imp 14250 95
imp 14244 14251
imp 14252 95
imp 14253 95
all 14254
spec 436 0 690
spec 435 20 14256
= 10 235
imp 14258 95
all 14259
imp 14260 95
* 258 8
+ 14262 0
= 14263 237
imp 14264 95
imp 14261 14265
imp 14266 95
imp 14267 95
all 14268
imp 14269 95
imp 14270 95
all 14271
imp 14272 95
= 10 238
imp 14274 95
all 14275
imp 14276 95
+ 243 0
= 14278 362
imp 14279 95
imp 14277 14280
imp 14281 95
imp 14282 95
all 14283
imp 14284 95
imp 14285 95
all 14286
imp 14287 95
spec 14286 0 690
= 161 258
imp 14290 95
all 14291
imp 14292 95
imp 14293 14248
imp 14294 95
spec 14268 8 690
mp 14293 690 690
mp 14247 14297 690
intro 14298
mp 14295 14296 14299
intro 14300
mp 14270 14289 14301
intro 14302
mp 14288 690 14303
intro 14304
gen 14305
mp 14249 690 14306
intro 14307
dne 14308
intro 14309
mp 14250 690 690
intro 14311
intro 14312
mp 14252 690 14313
intro 14314
dne 14315
mp 14250 14310 14316
intro 14317
mp 14244 690 690
intro 14319
intro 14320
mp 14252 690 14321
intro 14322
dne 14323
mp 14244 14318 14324
intro 14325
mp 14253 14326 690
mp 14273 690 14327
intro 14328
gen 14329
mp 14255 14257 14330
intro 14331
dne 14332
subst 14237 185 8 14240 14333
mp 14234 690 14334
intro 14335
gen 14336
mp 188 14231 14337
intro 14338
dne 14339
intro 14340
gen 14341
gen 14342
mp 451 14229 14343
intro 14344
= 425 160
imp 14346 95
all 14347
imp 14348 95
imp 14349 95
imp 423 14350
imp 14351 95
imp 14352 95
all 14353
imp 14354 95
imp 435 14355
all 14356
= 14246 1
imp 14358 95
all 14359
imp 14360 95
imp 14361 95
imp 14244 14362
imp 14363 95
imp 14364 95
all 14365
imp 14366 95
ind 435
+ 64 1
= 14369 1
imp 14370 95
all 14371
imp 14372 95
imp 14373 95
imp 418 14374
imp 14375 95
spec 14365 1 690
spec 418 0 690
mp 418 690 14378
* 185 1
+ 14380 1
= 14381 1
spec 14371 1 690
* 9 1
+ 14384 1
= 14385 0
mul0 185
law 14387
add0 14380
law 14389
subst 14386 14380 1 14388 14390
mp 14382 14383 14391
intro 14392
mp 14373 14379 14393
intro 14394
mp 14376 14377 14395
intro 14396
mp 14367 14368 14397
+ 246 8
= 14399 258
imp 14400 95
all 14401
imp 14402 95
imp 14403 95
imp 14261 14404
imp 14405 95
imp 14406 95
all 14407
imp 14408 95
mp 429 690 690
intro 14410
intro 14411
mp 431 690 14412
intro 14413
dne 14414
* 238 0
+ 14416 8
= 14417 235
imp 14418 95
all 14419
imp 14420 95
imp 14421 95
imp 14277 14422
imp 14423 95
imp 14424 95
all 14425
imp 14426 95
= 9 258
imp 14428 95
s 160
+ 14430 0
= 14431 235
imp 14432 95
all 14433
imp 14434 95
+ 246 160
= 14436 258
imp 14437 95
all 14438
imp 14439 95
imp 14440 95
imp 14435 14441
imp 14442 95
spec 14425 9 690
= 161 235
imp 14445 95
all 14446
imp 14447 95
imp 1237 95
s 258
+ 14450 0
= 14451 8
imp 14452 95
all 14453
imp 14454 95
imp 14449 14455
imp 697 14456
spec 202 9 690
spec 14457 258 14458
mp 14448 14459 690
mp 14429 14460 690
mp 14435 690 14461
+ 424 9
= 14463 160
spec 14438 0 690
+ 243 160
= 14466 0
s 425
+ 243 20
s 14469
= 14470 185
refl 14468
law 14472
subst 14471 425 20 690 14473
addS 424 8
law 14475
subst 14467 14468 160 14474 14476
mp 14464 14465 14477
intro 14478
mp 14440 14462 14479
intro 14480
mp 14443 14444 14481
intro 14482
mp 14427 690 14483
intro 14484
= 221 235
imp 14486 95
all 14487
imp 14488 95
+ 246 1
= 14490 258
imp 14491 95
all 14492
imp 14493 95
imp 14494 95
imp 14489 14495
imp 14496 95
spec 14425 1 690
spec 418 113 690
mp 14489 690 14499
* 258 185
+ 14501 1
= 14502 160
spec 14492 185 690
* 235 9
+ 14505 1
= 14506 0
+ 424 258
+ 243 235
= 14509 0
+ 70 0
+ 70 160
= 14511 14512
= 0 235
= 0 160
refl 9
law 14516
subst 14515 9 258 690 14517
refl 258
law 14519
subst 14514 258 9 14518 14520
+ 64 9
refl 14522
law 14523
subst 14513 9 258 14521 14524
subst 14510 14463 160 14477 14525
mulS 258 0
law 14527
add0 14501
law 14529
subst 14507 14501 14508 14528 14530
subst 14507 14508 160 14526 14531
mp 14503 14504 14532
intro 14533
mp 14494 14500 14534
intro 14535
mp 14497 14498 14536
intro 14537
mp 14427 690 14538
intro 14539
mp 14429 14485 14540
intro 14541
dne 14542
mp 14427 690 14543
intro 14544
gen 14545
mp 428 14415 14546
intro 14547
dne 14548
intro 14549
mp 423 690 690
intro 14551
intro 14552
mp 431 690 14553
intro 14554
dne 14555
mp 423 14550 14556
mp 14409 690 14557
intro 14558
gen 14559
mp 434 690 14560
intro 14561
dne 14562
intro 14563
gen 14564
mp 14357 14398 14565
gen 14566
mp 437 14345 14567
intro 14568
gen 14201
mp 419 14569 14570
intro 14571
imp 118 95
= 16 20
spec 408 8 690
mp 212 690 690
intro 14576
intro 14577
mp 215 690 14578
intro 14579
dne 14580
imp 683 95
imp 14582 687
spec 198 20 690
spec 14583 8 14584
mp 14573 14585 690
mp 211 14581 14586
spec 18 0 690
spec 17 8 14588
subst 7554 11 20 14587 14589
mp 14574 14575 14590
intro 14591
mp 410 690 14592
intro 14593
mp 213 690 690
intro 14595
intro 14596
mp 215 690 14597
intro 14598
dne 14599
mp 118 14600 690
subst 14168 0 1 14601 14170
subst 687 1 0 14602 13793
mp 410 690 14603
intro 14604
mp 14573 14594 14605
intro 14606
dne 14607
intro 14608
gen 14609
gen 14610
gen 14611
mp 414 14572 14612
intro 14613
+ 13896 128
* 362 14615
= 14616 0
* 391 0
+ 14618 393
* 13910 8
* 362 128
+ 14620 14621
= 14622 0
+ 76 393
+ 149 14621
= 14625 13565
refl 14624
law 14627
subst 14626 393 8 690 14628
+ 70 14621
= 14622 14630
refl 14619
law 14632
subst 14631 391 20 690 14633
subst 14623 14624 372 14629 14634
* 128 237
* 0 14636
* 113 237
+ 14637 14638
= 0 14622
+ 14637 393
* 237 362
* 8 14642
+ 14643 14621
+ 14643 0
= 14644 14645
* 0 362
= 367 14647
spec 72 237 690
spec 14648 113 14649
refl 14641
law 14651
subst 14646 393 14638 14650 14652
+ 0 14621
= 14622 14654
= 14620 0
* 14636 0
* 14642 8
= 14658 0
* 0 237
* 128 14660
* 8 362
* 237 14662
= 14663 0
* 0 128
* 14665 237
* 8 237
* 14667 0
* 8 369
= 14668 14669
spec 92 0 690
spec 91 128 14671
spec 14670 237 14672
* 395 237
* 13896 362
= 14675 14647
= 369 14660
spec 72 128 690
spec 14677 0 14678
refl 14674
law 14680
subst 14676 395 14665 14679 14681
= 0 14675
* 13896 0
* 237 65
= 14684 14685
* 13920 0
* 362 65
= 14687 14688
all 14689
spec 92 128 690
spec 14690 0 14691
spec 14686 237 14692
subst 14683 14674 14661 14693 14681
subst 14664 14674 14666 14682 14694
subst 14664 14666 14637 14673 14695
* 128 369
* 237 13920
= 14698 369
spec 14648 0 14649
refl 14697
law 14701
subst 14699 369 14660 14700 14702
* 14642 0
* 237 367
= 14704 14705
spec 14690 237 14691
spec 14706 0 14707
subst 14659 14697 14661 14703 14708
subst 14659 14661 14637 14696 14709
= 14620 70
spec 14648 128 14649
refl 14618
law 14713
subst 14711 391 14636 14712 14714
subst 14656 14657 14637 14710 14715
subst 14655 14618 14637 14716 14633
subst 14623 14641 14639 14653 14717
subst 14640 14619 14639 14718 14633
+ 14665 113
* 237 14720
+ 14667 128
* 362 14722
= 14723 0
* 237 14665
+ 14725 393
* 362 14667
+ 14727 14621
= 14728 0
= 14728 14654
= 14727 0
* 0 391
* 8 13910
= 14733 65
refl 14732
law 14735
subst 14734 391 14636 14712 14736
* 14660 128
* 14662 0
* 8 367
= 14739 14740
spec 91 237 14671
spec 14741 128 14742
* 369 128
* 13920 237
= 14745 14660
refl 14744
law 14747
subst 14746 369 14660 14700 14748
= 0 14745
* 13946 0
* 613 65
= 14751 14752
all 14753
spec 92 237 690
spec 14754 0 14755
spec 14689 128 14756
subst 14750 14744 14725 14757 14748
subst 14731 14744 14738 14749 14758
subst 14731 14738 14732 14743 14759
subst 14731 14732 14637 14737 14760
refl 14726
law 14762
subst 14730 14725 14637 14761 14763
subst 14729 14641 14639 14653 14764
+ 14667 0
* 362 14766
+ 14727 367
= 14767 14768
* 613 11
* 613 0
+ 13946 14771
= 14770 14772
all 14773
spec 80 237 690
spec 14774 14665 14775
spec 14769 113 14776
subst 14724 14726 14639 14765 14777
= 14616 367
+ 0 128
= 14615 14780
refl 396
law 14782
subst 14781 395 14665 14679 14783
refl 397
law 14785
subst 14779 396 14720 14784 14786
subst 14617 14721 14639 14778 14787
subst 14617 14639 14619 14719 14788
subst 14617 14619 372 14635 14789
intro 14790
intro 14791
gen 14792
gen 14793
gen 14794
gen 14795
gen 14796
gen 14797
mp 406 14614 14798
intro 14799
= 264 0
* 8 20
* 20 113
= 14803 76
refl 14802
law 14805
subst 14804 20 0 690 14806
= 264 13716
refl 383
law 14809
subst 14808 113 8 690 14810
subst 14801 14802 65 14807 14811
intro 14812
intro 14813
gen 14814
gen 14815
gen 14816
gen 14817
mp 390 14800 14818
intro 14819
+ 13946 237
+ 13920 128
+ 14821 14822
= 14823 0
* 363 0
+ 14825 365
* 628 8
+ 14827 603
= 14828 0
+ 76 365
+ 149 603
= 14831 13565
refl 14830
law 14833
subst 14832 365 8 690 14834
+ 70 603
= 14828 14836
refl 14826
law 14838
subst 14837 363 20 690 14839
subst 14829 14830 372 14835 14840
+ 14647 6971
+ 14660 14842
= 0 14828
+ 14660 14647
+ 14845 6971
* 8 613
+ 14662 14847
+ 14848 0
+ 14847 0
+ 14662 14850
= 14849 14851
* 20 613
+ 14853 8
+ 14854 0
+ 14853 11
= 14855 14856
all 14857
spec 26 14660 690
spec 14858 14647 14859
spec 14852 6971 14860
+ 14845 365
+ 14848 603
= 14863 14849
+ 0 237
= 529 14865
spec 18 128 690
spec 14866 113 14867
refl 14862
law 14869
subst 14864 365 6971 14868 14870
+ 0 603
= 14828 14872
= 14827 0
* 12545 0
+ 362 613
* 14876 8
= 14877 0
+ 369 367
+ 13920 13946
= 14880 0
+ 14660 367
+ 14662 13946
+ 14662 0
= 14883 14884
* 0 613
= 14771 14886
spec 72 362 690
spec 14887 0 14888
refl 14882
law 14890
subst 14885 367 14647 14889 14891
+ 0 13946
= 14880 14893
refl 14879
law 14895
subst 14894 369 14660 14700 14896
subst 14881 14882 14845 14892 14897
* 14876 0
+ 367 14771
= 14899 14900
+ 613 8
* 14902 0
+ 14771 65
= 14903 14904
all 14905
spec 86 237 690
spec 14906 362 14907
spec 14901 0 14908
subst 14878 14879 14845 14898 14909
= 14827 70
+ 613 0
+ 0 613
= 14912 14913
spec 18 362 690
spec 14914 237 14915
refl 14825
law 14917
subst 14911 363 12545 14916 14918
subst 14874 14875 14845 14910 14919
subst 14873 14825 14845 14920 14839
subst 14829 14862 14846 14871 14921
subst 14829 14846 14843 14861 14922
subst 14844 14826 14843 14923 14839
+ 14647 128
+ 14660 113
+ 14925 14926
+ 14847 237
+ 14662 128
+ 14928 14929
= 14930 0
+ 14660 6971
+ 14647 14932
+ 14847 14884
= 14934 14851
* 20 629
+ 14936 11
+ 14936 0
+ 8 14938
= 14937 14939
all 14940
spec 37 14647 690
spec 14941 14660 14942
spec 14935 6971 14943
+ 128 14926
+ 14647 14945
+ 237 14929
+ 14847 14947
= 14948 14850
= 14947 0
+ 14660 365
+ 14662 603
= 14952 14884
refl 14951
law 14954
subst 14953 365 6971 14868 14955
+ 237 14884
+ 14662 529
= 14957 14958
+ 362 11
+ 8 11288
= 14960 14961
all 14962
spec 37 128 690
spec 14963 14660 14964
spec 14959 113 14965
subst 14950 14951 14932 14956 14966
refl 14946
law 14968
subst 14949 14945 14932 14967 14969
+ 14928 0
+ 14847 529
= 14971 14972
+ 14936 8
+ 14974 0
= 14975 14937
all 14976
spec 26 14647 690
spec 14977 128 14978
spec 14973 14926 14979
subst 14931 14946 14933 14970 14980
subst 14931 14933 14843 14944 14981
+ 14925 370
+ 14928 14822
= 14984 14971
= 14822 14780
refl 370
law 14987
subst 14986 369 14660 14700 14988
refl 14983
law 14990
subst 14985 370 14926 14989 14991
+ 0 14822
= 14823 14993
= 14821 14865
refl 368
law 14996
subst 14995 367 14647 14889 14997
refl 371
law 14999
subst 14994 368 14925 14998 15000
subst 14824 14983 14927 14992 15001
subst 14824 14927 14843 14982 15002
subst 14824 14843 14826 14924 15003
subst 14824 14826 372 14841 15004
intro 15005
intro 15006
gen 15007
gen 15008
gen 15009
gen 15010
gen 15011
gen 15012
gen 15013
mp 382 14820 15014
intro 15015
+ 810 8
= 0 15017
= 15017 0
= 15017 16
refl 356
law 15021
subst 15020 355 1 2567 15022
subst 15019 5 0 13819 15023
subst 15018 356 0 15024 15022
subst 281 0 356 15025 690
intro 15026
gen 15027
gen 15028
gen 15029
mp 361 15016 15030
intro 15031
spec 17 57 14588
= 0 6928
s 2
s 3807
= 15036 185
refl 15035
law 15038
subst 15037 2 0 3414 15039
addS 0 1
law 15041
subst 10611 15035 185 15040 15042
refl 4364
law 15044
subst 15034 4364 185 15043 15045
subst 10337 4364 221 15033 15046
gen 15047
mp 354 15032 15048
intro 15049
= 365 0
= 6951 28
refl 6899
law 15053
subst 15052 20 0 690 15054
+ 0 113
= 365 15056
refl 345
law 15058
subst 15057 113 8 690 15059
subst 15051 6899 11 15055 15060
intro 15061
intro 15062
gen 15063
gen 15064
gen 15065
gen 15066
mp 352 15050 15067
intro 15068
imp 196 95
spec 233 0 690
spec 232 8 15071
mp 15070 15072 690
mp 178 690 15073
intro 15074
dne 15075
intro 15076
gen 15077
gen 15078
mp 344 15069 15079
intro 15080
= 259 128
imp 15082 95
all 15083
imp 15084 95
imp 15085 307
imp 15086 95
imp 608 95
imp 105 15088
= 236 237
imp 15090 95
all 15091
imp 15092 95
+ 274 113
= 15094 237
imp 15095 95
imp 15093 15096
imp 15097 95
= 8880 362
imp 15099 95
all 15100
imp 15101 95
+ 13646 128
= 15103 362
imp 15104 95
imp 15102 15105
imp 15106 95
imp 621 95
imp 40 15108
imp 15109 95
imp 13901 15110
imp 15107 15111
= 8886 613
imp 15113 95
all 15114
imp 15115 95
* 362 113
+ 15117 237
= 15118 613
imp 15119 95
imp 15116 15120
imp 15121 95
imp 2489 95
imp 280 15123
imp 15124 95
imp 13925 15125
imp 15122 15126
all 15127
* 613 128
+ 15129 20
= 15130 629
imp 15131 95
imp 13935 15132
imp 15133 95
imp 13951 13903
imp 15134 15135
all 15136
all 15137
spec 13982 8 13998
spec 15138 113 15139
spec 15128 0 15140
spec 15112 20 15141
mp 15098 15142 690
mp 13869 15143 690
mp 608 690 690
intro 15145
intro 15146
mp 15089 15144 15147
intro 15148
dne 15149
intro 15150
mp 13869 15151 14015
mp 608 690 15152
intro 15153
gen 15154
mp 13863 690 15155
intro 15156
dne 15157
intro 15158
mp 13864 15159 14029
intro 15160
mp 13855 15161 14037
intro 15162
= 1 113
imp 15164 95
= 5 128
imp 15166 95
all 15167
imp 15168 95
spec 13790 113 13791
spec 103 113 690
mp 15169 15170 15171
subst 183 1 113 690 5886
mp 542 690 15173
intro 15174
mp 15165 15172 15175
mp 13608 14050 15176
mp 13867 15163 15177
intro 15178
mp 15085 690 690
mp 306 15180 690
intro 15181
mp 15087 15179 15182
mp 40 690 15183
intro 15184
gen 15185
mp 308 690 15186
intro 15187
dne 15188
intro 15189
mp 309 690 690
intro 15191
intro 15192
mp 311 690 15193
intro 15194
dne 15195
mp 309 15190 15196
intro 15197
mp 303 690 690
intro 15199
intro 15200
mp 311 690 15201
intro 15202
dne 15203
mp 303 15198 15204
intro 15205
mp 313 690 690
intro 15207
intro 15208
mp 315 690 15209
intro 15210
dne 15211
mp 299 15212 13798
mp 312 15206 15213
mp 105 690 15214
intro 15215
subst 14168 0 113 13818 14170
mp 295 690 690
intro 15218
intro 15219
mp 315 690 15220
intro 15221
dne 15222
mp 293 15223 690
subst 281 113 0 15217 15224
mp 105 690 15225
intro 15226
mp 13749 15216 15227
intro 15228
dne 15229
intro 15230
intro 15231
gen 15232
gen 15233
gen 15234
gen 15235
mp 340 15081 15236
intro 15237
= 237 185
imp 15239 95
all 15240
spec 226 128 690
= 221 258
imp 15243 95
all 15244
imp 15245 95
imp 6166 225
imp 14489 15247
spec 11027 160 11028
spec 15248 128 15249
spec 14198 20 14199
mp 13787 15251 13793
mp 15246 15250 15252
intro 14013
intro 15254
mp 268 690 15255
intro 15256
dne 15257
mp 263 15253 15258
mp 13641 15242 15259
= 128 20
imp 280 95
imp 15261 15262
imp 15263 95
= 236 9
imp 15265 95
all 15266
imp 15267 95
* 185 128
+ 15269 113
= 15270 362
imp 15271 95
imp 15268 15272
imp 15273 95
* 185 20
+ 15275 8
= 15276 362
imp 15277 95
imp 165 15278
imp 15279 95
= 114 237
imp 15281 95
all 15282
imp 15283 95
= 529 113
imp 15285 95
all 15286
imp 15287 95
= 11288 8
imp 15289 95
all 15290
imp 15291 95
= 11 362
imp 15293 95
all 15294
imp 15295 95
imp 15296 2489
imp 15292 15297
spec 206 128 690
spec 15298 20 15299
= 259 160
imp 15301 95
all 15302
imp 15303 95
* 9 113
+ 15305 20
= 15306 613
+ 64 128
= 15308 613
imp 15309 687
imp 15307 15310
imp 15304 15311
= 236 258
imp 15313 95
all 15314
imp 15315 95
* 160 8
+ 15317 113
= 15318 629
+ 14245 237
= 15320 629
imp 15321 196
imp 15319 15322
imp 15316 15323
all 15324
= 8880 235
imp 15326 95
all 15327
imp 15328 95
+ 14262 128
= 15330 644
+ 424 20
= 15332 644
imp 15333 196
imp 15331 15334
imp 15329 15335
all 15336
all 15337
= 244 658
= 247 658
imp 15340 196
imp 15339 15341
imp 242 15342
all 15343
all 15344
all 15345
v n11
= 244 15347
= 247 15347
imp 15349 196
imp 15348 15350
imp 242 15351
all 15352
all 15353
all 15354
all 15355
spec 256 362 690
spec 15356 0 15357
spec 15346 8 15358
spec 15338 113 15359
spec 15325 20 15360
spec 15312 128 15361
mp 165 15362 690
mp 15277 15363 690
mp 15271 15364 690
mp 15288 15300 15365
= 8880 160
imp 15367 95
all 15368
imp 15369 95
* 9 237
+ 15371 128
= 15372 613
+ 64 20
= 15374 613
imp 15375 15296
imp 15373 15376
imp 15370 15377
= 8886 258
imp 15379 95
all 15380
imp 15381 95
+ 15317 237
= 15383 629
+ 14245 113
= 15385 629
imp 15386 196
imp 15384 15387
imp 15382 15388
all 15389
s 613
+ 15391 0
= 15392 235
imp 15393 95
all 15394
imp 15395 95
+ 14262 362
= 15397 644
imp 15398 15334
imp 15396 15399
all 15400
all 15401
spec 15346 113 15358
spec 15402 8 15403
spec 15390 128 15404
spec 15378 20 15405
mp 15268 15406 690
mp 15271 15407 690
mp 15277 15408 690
mp 15284 15366 15409
mp 15261 690 15410
+ 15269 8
= 15270 15412
= 14780 45
imp 15414 15261
= 14865 16
imp 15416 5823
all 15417
spec 49 113 690
spec 15418 8 15419
spec 15415 15269 15420
= 15372 0
= 15306 15374
refl 128
law 15424
subst 13659 128 20 15410 15425
refl 15276
law 15427
subst 15423 20 128 15426 15428
= 0 15306
subst 15430 15276 362 690 15428
subst 5824 15276 15412 15429 15431
subst 15422 362 15412 15432 690
mp 15413 15421 15433
mp 280 15411 15434
intro 15435
intro 15436
mp 15277 690 690
intro 15438
intro 15439
mp 15279 690 15440
intro 15441
dne 15442
mp 15277 15437 15443
intro 15444
mp 165 690 690
intro 15446
intro 15447
mp 15279 690 15448
intro 15449
dne 15450
mp 165 15445 15451
intro 15452
+ 13716 20
= 15454 613
imp 15455 95
imp 697 15456
imp 15457 95
subst 15458 237 185 690 690
mp 15280 15453 15459
intro 15460
mp 15271 690 690
intro 15462
intro 15463
mp 15273 690 15464
intro 15465
dne 15466
mp 15271 15461 15467
intro 15468
mp 15268 690 690
intro 15470
intro 15471
mp 15273 690 15472
intro 15473
dne 15474
mp 15268 15469 15475
intro 15476
= 8880 8
imp 15478 95
all 15479
imp 15480 95
+ 14660 128
= 15482 613
imp 15483 95
imp 15481 15484
imp 15485 95
subst 15486 237 185 690 690
mp 15274 15477 15487
mp 15264 690 15488
intro 15489
gen 15490
mp 15241 15260 15491
intro 15492
dne 15493
intro 15494
intro 15495
gen 15496
gen 15497
gen 15498
gen 15499
gen 15500
gen 15501
mp 292 15238 15502
intro 15503
* 238 20
+ 15505 128
s 15506
+ 15507 0
= 15508 15506
imp 15509 95
all 15510
imp 15511 95
spec 173 244 690
* 238 8
+ 15514 113
+ 15515 0
= 15516 15506
imp 15517 95
all 15518
imp 15519 95
= 15508 15515
imp 15521 95
all 15522
imp 15523 95
* 8885 113
+ 15525 237
s 15526
+ 15527 0
* 8885 20
+ 15529 128
= 15528 15530
imp 15531 95
all 15532
imp 15533 95
+ 15530 0
= 15535 8
imp 15536 95
all 15537
imp 15538 95
= 15528 8
imp 15540 95
all 15541
imp 15542 95
imp 15539 15543
imp 15534 15544
* 15391 128
+ 15546 362
s 15547
+ 15548 0
= 15549 20
imp 15550 95
all 15551
imp 15552 95
= 15549 8
imp 15554 95
all 15555
imp 15556 95
imp 109 15557
imp 15553 15558
all 15559
s 244
spec 126 15561 690
spec 15560 247 15562
spec 15545 244 15563
+ 15505 238
+ 15565 0
= 15566 15515
imp 15567 95
all 15568
imp 15569 95
= 15508 15565
imp 15571 95
all 15572
imp 15573 95
+ 15525 8885
= 15528 15575
imp 15576 95
all 15577
imp 15578 95
+ 15575 0
= 15580 8
imp 15581 95
all 15582
imp 15583 95
imp 15584 15543
imp 15579 15585
spec 15560 14509 15562
spec 15586 247 15587
+ 15505 235
+ 15589 0
= 15590 15565
imp 15591 95
all 15592
imp 15593 95
= 15508 15589
imp 15595 95
all 15596
imp 15597 95
+ 15525 238
= 15528 15599
imp 15600 95
all 15601
imp 15602 95
+ 15599 0
= 15604 8
imp 15605 95
all 15606
imp 15607 95
imp 15608 15543
imp 15603 15609
+ 243 258
spec 15560 15611 15562
spec 15610 14509 15612
= 15561 15611
= 15507 0
imp 15615 15543
spec 111 15561 690
spec 15616 15611 15617
= 0 15589
addS 243 113
law 15620
refl 15611
law 15622
subst 15619 15611 15561 15621 15623
mp 15614 15618 15624
mp 15598 15613 15625
+ 15505 0
= 15627 15505
imp 15628 95
all 15629
imp 15630 95
+ 15525 0
= 15632 15525
imp 15633 95
all 15634
imp 15635 95
+ 15525 8
= 15604 15637
imp 15638 95
all 15639
imp 15640 95
imp 15481 15641
imp 15636 15642
+ 15546 0
= 15644 15546
imp 15645 95
all 15646
imp 15647 95
+ 15546 20
+ 15649 0
+ 15546 8
= 15650 15651
imp 15652 95
all 15653
imp 15654 95
imp 109 15655
imp 15648 15656
all 15657
s 629
* 15659 237
+ 15660 0
= 15661 113
imp 15662 95
all 15663
imp 15664 95
+ 15660 20
+ 15666 0
= 15667 136
imp 15668 95
all 15669
imp 15670 95
imp 109 15671
imp 15665 15672
all 15673
all 15674
spec 145 243 690
spec 15675 243 15676
spec 15658 258 15677
spec 15643 235 15678
spec 98 243 690
mp 15631 15679 15680
mp 242 15681 690
mp 15594 15626 15682
mp 15574 15588 15683
+ 15514 0
= 15685 15515
imp 15686 95
all 15687
imp 15688 95
= 15566 15514
imp 15690 95
all 15691
imp 15692 95
= 15580 15529
imp 15694 95
all 15695
imp 15696 95
+ 15529 0
= 15698 8
imp 15699 95
all 15700
imp 15701 95
imp 15702 15584
imp 15697 15703
+ 15546 15391
+ 15705 0
= 15706 20
imp 15707 95
all 15708
imp 15709 95
= 15706 8
imp 15711 95
all 15712
imp 15713 95
imp 109 15714
imp 15710 15715
all 15716
spec 126 14509 690
spec 15717 246 15718
spec 15704 247 15719
* 238 160
+ 15721 0
= 15722 15514
imp 15723 95
all 15724
imp 15725 95
= 15566 15721
imp 15727 95
all 15728
imp 15729 95
* 8885 258
= 15580 15731
imp 15732 95
all 15733
imp 15734 95
+ 15731 0
= 15736 8
imp 15737 95
all 15738
imp 15739 95
imp 15740 15584
imp 15735 15741
spec 15717 14505 15718
spec 15742 246 15743
= 14509 14505
= 15565 0
imp 15746 15584
spec 111 14509 690
spec 15747 14505 15748
= 0 15721
mulS 235 8
law 15751
refl 14505
law 15753
subst 15750 14505 14509 15752 15754
mp 15745 15749 15755
mp 15730 15744 15756
= 8880 238
imp 15758 95
all 15759
imp 15760 95
= 8886 8885
imp 15762 95
all 15763
imp 15764 95
* 8885 8
= 15736 15766
imp 15767 95
all 15768
imp 15769 95
imp 697 15770
imp 15765 15771
= 15392 15391
imp 15773 95
all 15774
imp 15775 95
* 15391 20
+ 15777 0
* 15391 8
= 15778 15779
imp 15780 95
all 15781
imp 15782 95
imp 109 15783
imp 15776 15784
all 15785
+ 15659 0
= 15787 113
imp 15788 95
all 15789
imp 15790 95
* 15659 20
+ 15792 0
= 15793 149
imp 15794 95
all 15795
imp 15796 95
imp 109 15797
imp 15791 15798
all 15799
all 15800
spec 158 235 690
spec 15801 235 15802
spec 15786 9 15803
spec 15772 0 15804
spec 98 235 690
mp 15761 15805 15806
mp 178 15807 690
mp 15726 15757 15808
mp 15693 15720 15809
= 247 247
spec 15687 20 690
refl 247
law 15813
mp 15811 15812 15814
intro 15815
mp 15689 15810 15816
mp 15570 15684 15817
mp 15524 15564 15818
= 247 244
= 15515 0
imp 15821 15539
spec 111 247 690
spec 15822 244 15823
= 0 15506
refl 244
law 15826
subst 15825 244 237 690 15827
subst 15821 237 244 15828 690
mp 15820 15824 15829
mp 15520 15819 15830
mp 15512 15513 15831
intro 15832
mp 178 15833 15073
intro 15834
dne 15835
intro 15836
intro 15837
intro 15838
gen 15839
gen 15840
gen 15841
gen 15842
gen 15843
gen 15844
mp 257 15504 15845
intro 15846
imp 14168 95
spec 202 0 690
spec 201 8 15849
imp 122 95
imp 15851 410
spec 198 8 690
spec 15852 0 15853
mp 192 15854 690
mp 196 15850 15855
imp 281 122
spec 111 8 690
spec 15857 0 15858
subst 14168 0 8 690 14170
mp 105 15859 15860
mp 109 690 15861
intro 15862
mp 15848 15856 15863
intro 15864
gen 15865
gen 15866
mp 234 15847 15867
intro 15868
spec 190 0 690
mp 184 15870 14173
intro 15871
gen 15872
mp 227 15869 15873
intro 15874
mp 211 14581 690
intro 15876
intro 15877
gen 15878
gen 15879
gen 15880
mp 220 15875 15881
intro 15882
= 161 20
imp 15884 95
all 15885
imp 15886 95
spec 173 8 690
imp 109 697
imp 6161 15889
= 236 20
imp 15891 95
all 15892
imp 15893 95
imp 109 6166
imp 15894 15895
all 15896
spec 126 9 690
spec 15897 0 15898
spec 15890 8 15899
imp 282 697
imp 122 15901
spec 202 8 690
spec 15902 0 15903
mp 109 15904 690
mp 179 15905 690
mp 178 15900 15906
mp 196 15907 690
mp 15887 15888 15908
intro 15909
dne 15910
intro 15911
intro 15912
gen 15913
gen 15914
mp 207 15883 15915
intro 15916
mp 184 15870 690
spec 10696 0 690
+ 235 8
= 15920 0
= 0 134
refl 136
law 15923
subst 15922 136 20 690 15924
subst 317 20 136 15925 6849
= 15920 129
+ 57 15056
+ 113 185
+ 128 9
= 0 15930
= 15930 0
+ 113 221
+ 128 3529
= 15934 0
+ 57 114
+ 128 8
+ 57 15937
= 15938 221
= 129 14780
spec 18 113 690
spec 15940 0 15941
refl 15936
law 15943
subst 15939 114 15056 15942 15944
+ 128 221
+ 57 129
= 15946 15947
+ 237 11
+ 8 529
= 15949 15950
all 15951
spec 37 113 690
spec 15952 57 15953
spec 15948 0 15954
subst 15935 15936 15928 15945 15955
= 15930 129
refl 15929
law 15958
subst 15957 185 221 15047 15959
subst 15932 15933 15928 15956 15960
subst 15931 15929 15928 15961 15959
+ 1845 0
+ 6438 8
= 15964 0
+ 6438 0
= 15966 15947
+ 3529 0
+ 57 11
= 15968 15969
all 15970
spec 26 57 690
spec 15971 113 15972
spec 15967 0 15973
subst 15965 15936 15928 15945 15974
= 15920 16
spec 15940 57 15941
= 0 549
s 2613
s 2525
= 15980 185
refl 15979
law 15982
subst 15981 2613 113 2615 15983
addS 113 1
law 15985
subst 8774 15979 258 15984 15986
refl 6915
law 15988
subst 15978 6915 258 15987 15989
subst 6337 6915 1845 15977 15990
refl 259
law 15992
subst 15976 258 1845 15991 15993
subst 15921 15963 15928 15975 15994
subst 15921 15928 15929 15962 15995
subst 15927 185 8 14240 15996
subst 15921 136 20 15926 15997
mp 6158 15919 15998
intro 15999
mp 10698 690 16000
intro 16001
gen 16002
mp 188 15918 16003
intro 16004
dne 16005
mp 6161 690 16006
intro 16007
= 113 114
= 0 2613
refl 3489
law 16011
subst 16010 3489 20 3491 16012
subst 16009 1 0 14171 16013
subst 607 28 8 690 16014
mp 40 690 16015
intro 16016
dne 16017
mp 6161 690 16018
intro 16019
mp 184 16008 16020
intro 16021
dne 16022
mp 6161 690 16023
intro 16024
gen 16025
mp 108 690 16026
intro 16027
dne 16028
intro 16029
intro 16030
gen 16031
gen 16032
mp 203 15917 16033
intro 16034
= 11 160
imp 16036 95
all 16037
imp 16038 95
imp 341 16039
all 16040
imp 198 16041
all 16042
imp 103 95
= 11 1
imp 16045 95
all 16046
imp 16047 95
imp 16044 16048
all 16049
ind 198
mp 103 690 14100
intro 16052
dne 16053
intro 16054
gen 16055
mp 16050 16051 16056
= 28 258
imp 16058 95
all 16059
imp 16060 95
= 11 235
imp 16062 95
all 16063
imp 16064 95
spec 167 0 690
spec 166 20 16066
spec 14583 0 690
imp 683 15268
spec 167 20 690
spec 16069 0 16070
mp 122 16071 690
subst 6166 185 8 14240 16072
mp 6161 690 16073
intro 16074
mp 15851 16068 16075
mp 410 16067 16076
subst 16065 185 8 14240 16077
mp 16061 690 16078
intro 16079
gen 16080
mp 188 15918 16081
intro 16082
dne 16083
mp 16039 690 16084
intro 16085
= 11 258
imp 16087 95
all 16088
imp 16089 95
spec 103 9 690
subst 16090 1 0 14171 16091
mp 16039 690 16092
intro 16093
mp 184 16086 16094
intro 16095
dne 16096
intro 16097
gen 16098
intro 16099
gen 16100
mp 16043 16057 16101
mp 199 16035 16102
intro 16103
= 185 1
imp 16105 95
= 9 185
imp 16107 95
all 16108
imp 16109 95
imp 16106 16110
imp 190 16111
all 16112
imp 5880 95
= 1 185
imp 16115 95
all 16116
imp 16117 95
imp 16114 16118
ind 190
mp 5880 690 5886
intro 16121
dne 16122
intro 16123
mp 16119 16120 16124
= 185 185
spec 16108 0 690
refl 185
law 16128
mp 16126 16127 16129
intro 16130
intro 16131
intro 16132
gen 16133
mp 16113 16125 16134
mp 191 16104 16135
intro 16136
mp 178 15900 690
spec 110 8 6846
subst 502 8 0 690 14239
mp 14168 16139 16140
mp 196 16138 16141
mp 15887 15888 16142
intro 16143
intro 16144
gen 16145
gen 16146
mp 182 16137 16147
intro 16148
nz 0
law 16150
+ 8 185
= 16152 3807
+ 0 9
= 16154 2
= 9 1
imp 16155 16156
+ 0 160
= 16158 16
imp 16159 10321
all 16160
spec 49 185 690
spec 16161 1 16162
spec 16157 8 16163
+ 20 9
= 16165 0
+ 160 8
= 16167 0
= 0 3489
refl 3807
law 16170
subst 16169 3807 8 3809 16171
subst 16168 8 3807 16172 690
+ 57 16
= 0 16167
+ 3530 8
= 16176 0
+ 57 21
= 16178 221
spec 13725 0 13726
refl 15969
law 16181
subst 16179 11 16 16180 16182
+ 3530 0
+ 57 28
= 16184 16185
spec 15971 8 15972
spec 16186 0 16187
subst 16177 15969 16174 16183 16188
= 16167 16
spec 13725 57 13726
s 3489
= 16192 185
refl 15036
law 16194
subst 16193 3807 8 3809 16195
addS 8 1
law 16197
subst 7185 15036 9 16196 16198
subst 11033 6928 9 16199 11035
subst 1237 6928 3529 16191 16200
refl 10
law 16202
subst 16190 9 3529 16201 16203
subst 16168 15968 16174 16189 16204
subst 16175 10 16174 16205 16203
+ 8 221
+ 20 3529
= 16208 0
+ 20 221
= 16210 16185
+ 113 11
+ 8 114
= 16212 16213
all 16214
spec 37 8 690
spec 16215 57 16216
spec 16211 0 16217
subst 16209 15969 16174 16183 16218
= 16165 28
refl 16152
law 16221
subst 16220 185 221 15047 16222
subst 16166 16207 16174 16219 16223
subst 16166 16174 10 16206 16224
subst 16166 10 3807 16173 16225
mp 16153 16164 16226
mp 16105 16151 16227
mp 95 690 16228
intro 16229
gen 16230
mp 171 690 16231
intro 16232
dne 16233
intro 16234
gen 16235
mp 174 16149 16236
intro 16237
spec 15302 0 690
+ 258 8
= 16240 185
= 0 136
refl 28
law 16243
subst 16242 28 8 690 16244
subst 502 8 28 16245 14239
= 16240 0
s 28
s 136
= 0 16249
= 16249 0
+ 45 57
+ 8912 57
= 16253 0
+ 0 3530
= 16207 15969
spec 37 0 690
spec 36 57 16257
spec 16256 20 16258
+ 0 6894
+ 8 6915
= 16261 11
= 114 15056
spec 18 20 690
spec 16263 57 16264
refl 16260
law 16266
subst 16262 6894 3530 16265 16267
+ 8912 0
= 16269 16213
spec 26 0 690
spec 25 20 16271
spec 16270 57 16272
subst 16254 16260 16255 16268 16273
subst 16254 16255 9364 16259 16274
= 0 16253
+ 45 1
s 16277
+ 8912 1
s 16279
= 16280 185
add0 45
law 16282
refl 16278
law 16284
subst 16281 16277 45 16283 16285
addS 45 1
law 16287
subst 16254 16278 9002 16286 16288
refl 16252
law 16290
subst 16276 16252 9002 16289 16291
= 16249 185
spec 16263 0 16264
refl 16248
law 16295
subst 16293 28 45 16294 16296
subst 16251 9002 16252 16292 16297
subst 16251 16252 9364 16275 16298
subst 16250 16248 9364 16299 16296
+ 1845 8
= 16301 0
+ 57 136
= 16303 221
refl 16185
law 16305
subst 16304 28 45 16294 16306
= 15963 15936
spec 15971 20 15972
spec 16308 0 16309
subst 16302 16185 9364 16307 16310
= 16240 16
= 15979 185
refl 16192
law 16314
subst 16313 3489 20 3491 16315
addS 20 1
law 16317
subst 7191 16192 160 16316 16318
subst 11499 6894 160 16319 11501
subst 1243 6894 3530 16265 16320
refl 161
law 16322
subst 16312 160 3530 16321 16323
subst 16247 16184 9364 16311 16324
subst 16247 9364 16248 16300 16325
subst 16241 28 8 16246 16326
mp 162 16239 16327
intro 16328
mp 15304 690 16329
intro 16330
gen 16331
mp 108 690 16332
intro 16333
dne 16334
intro 16335
gen 16336
gen 16337
mp 168 16238 16338
intro 16339
+ 393 0
= 16341 147
imp 16342 95
all 16343
imp 16344 95
+ 14621 0
= 16346 393
imp 16347 95
all 16348
imp 16349 95
* 8 113
+ 16351 395
+ 393 16352
= 16353 147
spec 16348 16352 690
* 20 128
+ 16356 70
+ 14621 16357
= 16358 13716
+ 237 8
= 0 5829
refl 16360
law 16362
subst 16361 16360 128 690 16363
subst 13659 128 16360 16364 15425
* 5829 8
+ 16356 16366
+ 14621 16367
* 5829 0
= 16368 16369
= 0 15937
refl 114
law 16372
subst 16371 114 20 690 16373
subst 317 20 114 16374 6849
= 16368 0
+ 16351 14638
+ 14660 16377
+ 70 16378
* 16360 114
* 5829 15937
= 0 16381
= 16381 0
+ 8 237
* 16384 15056
+ 20 362
+ 8 128
* 16386 16387
= 16388 0
+ 70 16351
+ 14660 14638
+ 16390 16391
+ 14802 16356
* 128 362
+ 14662 16394
+ 16393 16395
= 16396 0
+ 16351 16391
+ 70 16398
+ 16356 16395
+ 14802 16400
+ 14802 0
= 16401 16402
+ 16356 14884
+ 16356 0
+ 14662 16405
= 16404 16406
+ 14638 11
+ 14638 0
+ 8 16409
= 16408 16410
all 16411
spec 37 16351 690
spec 16412 14660 16413
spec 16407 14638 16414
refl 16399
law 16416
subst 16403 16398 16378 16415 16417
+ 16393 0
+ 14802 16405
= 16419 16420
+ 14803 8
+ 16422 0
+ 14803 11
= 16423 16424
all 16425
spec 26 70 690
spec 16426 16351 16427
spec 16421 16391 16428
subst 16397 16399 16379 16418 16429
* 8 15056
* 237 15056
+ 16431 16432
* 20 16387
* 362 16387
+ 16434 16435
= 16436 0
+ 16390 16432
+ 16393 16435
= 16439 16419
= 16435 0
+ 369 393
+ 13920 14621
= 16443 0
+ 14660 393
+ 14662 14621
= 16446 14884
refl 16445
law 16448
subst 16447 393 14638 14650 16449
= 16443 14654
refl 16442
law 16452
subst 16451 369 14660 14700 16453
subst 16444 16445 16391 16450 16454
* 362 11
+ 13920 367
= 16456 16457
spec 14774 0 14775
spec 16458 113 16459
subst 16441 16442 16391 16455 16460
refl 16438
law 16462
subst 16440 16432 16391 16461 16463
+ 0 16435
= 16436 16465
= 16434 0
+ 65 16351
+ 75 16356
+ 0 16356
= 16469 16470
= 76 13711
spec 72 8 690
spec 16472 0 16473
refl 16468
law 16475
subst 16471 65 70 16474 16476
* 113 11
+ 149 304
= 16478 16479
all 16480
spec 80 8 690
spec 16481 0 16482
spec 78 113 16483
subst 16467 16468 16390 16477 16484
refl 16433
law 16486
subst 16466 16431 16390 16485 16487
subst 16437 16438 16392 16464 16488
* 16386 0
+ 76 367
= 16490 16491
* 136 0
+ 304 65
= 16493 16494
all 16495
spec 86 8 690
spec 16496 237 16497
spec 16492 15056 16498
subst 16389 16433 16392 16489 16499
subst 16389 16392 16379 16430 16500
* 16384 114
* 16386 15937
= 16503 16490
refl 16502
law 16505
subst 16504 114 15056 15942 16506
* 0 15937
= 16381 16508
spec 11290 8 11291
refl 16380
law 16511
subst 16509 16360 16384 16510 16512
subst 16383 16502 16385 16507 16513
subst 16383 16385 16379 16501 16514
subst 16382 16380 16379 16515 16512
+ 14660 16351
+ 70 16517
+ 14638 16518
+ 14662 16356
+ 14802 16520
+ 16394 16521
= 16522 0
+ 14638 16517
+ 70 16524
+ 16394 16520
+ 14802 16526
= 16527 16402
= 16526 0
+ 14638 16351
+ 14660 16530
+ 16394 16356
+ 14662 16532
= 16533 14884
+ 16394 0
+ 0 16394
= 16535 16536
spec 18 14638 690
spec 16537 16351 16538
refl 16531
law 16540
subst 16534 16530 16377 16539 16541
+ 16394 14884
+ 14662 16535
= 16543 16544
* 237 613
+ 16546 11
+ 16546 0
+ 8 16548
= 16547 16549
all 16550
spec 37 14638 690
spec 16551 14660 16552
spec 16545 16351 16553
subst 16529 16531 16378 16542 16554
refl 16525
law 16556
subst 16528 16524 16378 16555 16557
+ 16394 16402
+ 14802 16535
= 16559 16560
spec 16551 70 16552
spec 16561 16517 16562
subst 16523 16525 16379 16558 16563
* 16360 0
+ 16351 16565
+ 14638 16566
+ 16394 16367
= 16568 16535
= 16367 0
+ 70 14660
+ 16351 16571
+ 14802 14662
+ 16356 16573
= 16574 0
+ 16351 14660
+ 70 16576
+ 16356 14662
+ 14802 16578
= 16579 16402
= 16405 16470
spec 18 16351 690
spec 16581 14660 16582
refl 16577
law 16584
subst 16580 16576 16517 16583 16585
+ 16356 16402
= 16587 16420
spec 16412 70 16413
spec 16588 14660 16589
subst 16575 16577 16518 16586 16590
= 16367 16405
= 16366 0
* 16384 0
* 16386 8
= 16595 0
+ 65 369
+ 75 13920
= 16598 0
+ 70 369
+ 14802 13920
= 16601 16402
refl 16600
law 16603
subst 16602 369 14660 14700 16604
+ 0 13920
= 16598 16606
refl 16597
law 16608
subst 16607 65 70 16474 16609
subst 16599 16600 16571 16605 16610
spec 16492 0 16498
subst 16596 16597 16571 16611 16612
= 16366 70
refl 16565
law 16615
subst 16614 16360 16384 16510 16616
subst 16593 16594 16571 16613 16617
refl 16566
law 16619
subst 16592 16565 16571 16618 16620
subst 16570 16572 16518 16591 16621
refl 16567
law 16623
subst 16569 16566 16518 16622 16624
+ 0 16367
= 16368 16626
+ 393 16566
refl 16628
law 16629
subst 16627 393 14638 14650 16630
subst 16376 16567 16519 16625 16631
subst 16376 16519 16379 16564 16632
subst 16376 16379 16380 16516 16633
subst 16370 114 20 16375 16634
subst 16359 16360 128 16365 16635
mp 16354 16355 16636
intro 16637
mp 16350 690 16638
intro 16639
gen 16640
mp 117 690 16641
intro 16642
dne 16643
mp 16345 690 16644
intro 16645
gen 16646
mp 132 690 16647
intro 16648
dne 16649
intro 16650
intro 16651
gen 16652
gen 16653
gen 16654
gen 16655
mp 159 16340 16656
intro 16657
+ 237 113
+ 16659 0
= 16660 134
imp 16661 95
all 16662
imp 16663 95
+ 362 128
+ 16665 0
= 16666 16659
imp 16667 95
all 16668
imp 16669 95
+ 16659 11
= 16671 134
spec 16668 11 690
+ 16665 21
= 16674 15056
+ 5829 0
= 16674 16676
= 16674 0
+ 8 563
+ 0 16679
+ 16360 114
+ 5829 15937
= 0 16682
= 16682 0
+ 16384 15056
+ 16386 16387
= 16686 0
+ 0 563
+ 8 16688
spec 16215 0 16216
spec 35 563 16690
+ 237 15056
+ 8 16692
+ 362 16387
+ 20 16694
= 16695 28
= 16694 0
+ 0 16659
+ 8 16665
= 16699 11
spec 11290 113 11291
refl 16698
law 16702
subst 16700 16659 563 16701 16703
+ 613 11
+ 8 14912
= 16705 16706
all 16707
spec 37 237 690
spec 16708 0 16709
spec 14962 113 16710
subst 16697 16698 16688 16704 16711
refl 16693
law 16713
subst 16696 16692 16688 16712 16714
+ 16386 0
+ 20 11288
= 16716 16717
+ 136 0
= 16719 16212
all 16720
spec 26 8 690
spec 16721 237 16722
spec 16718 15056 16723
subst 16687 16693 16689 16715 16724
subst 16687 16689 16680 16691 16725
+ 16384 114
+ 16386 15937
= 16728 16716
refl 16727
law 16730
subst 16729 114 15056 15942 16731
+ 0 15937
= 16682 16733
refl 16681
law 16735
subst 16734 16360 16384 16510 16736
subst 16684 16727 16685 16732 16737
subst 16684 16685 16680 16726 16738
subst 16683 16681 16680 16739 16736
+ 563 16
+ 558 6899
= 16742 0
+ 0 16384
+ 113 16744
+ 8 16386
+ 128 16746
= 16747 0
+ 113 16384
+ 0 16749
+ 128 16386
+ 8 16751
= 16752 11
+ 128 28
+ 20 129
= 16754 16755
spec 15952 8 15953
spec 16756 237 16757
refl 16750
law 16759
subst 16753 16749 16679 16758 16760
+ 128 11
+ 8 129
= 16762 16763
spec 15952 0 15953
spec 16764 16384 16765
subst 16748 16750 16680 16761 16766
+ 237 16
+ 113 16768
+ 362 6899
+ 128 16770
= 16771 129
= 16770 0
+ 0 16360
+ 8 5829
= 16775 11
refl 16774
law 16777
subst 16776 16360 16384 16510 16778
spec 14962 8 16710
subst 16773 16774 16744 16779 16780
refl 16769
law 16782
subst 16772 16768 16744 16781 16783
+ 128 11288
= 566 16785
+ 16360 0
= 16787 15949
all 16788
spec 26 113 690
spec 16789 237 16790
spec 16786 16 16791
subst 16743 16769 16745 16784 16792
subst 16743 16745 16680 16767 16793
+ 563 11
+ 558 21
= 16796 566
refl 16795
law 16798
subst 16797 11 16 16180 16799
+ 0 21
= 16674 16801
refl 16671
law 16803
subst 16802 16659 563 16701 16804
subst 16678 16795 16741 16800 16805
subst 16678 16741 16680 16794 16806
subst 16678 16680 16681 16740 16807
subst 16677 114 20 16375 16808
subst 16675 16360 128 16365 16809
mp 16672 16673 16810
intro 16811
mp 16670 690 16812
intro 16813
gen 16814
mp 117 690 16815
intro 16816
dne 16817
mp 16664 690 16818
intro 16819
gen 16820
mp 132 690 16821
intro 16822
dne 16823
intro 16824
intro 16825
gen 16826
gen 16827
gen 16828
gen 16829
mp 146 16658 16830
intro 16831
= 129 20
imp 16833 95
all 16834
imp 16835 95
= 16762 20
spec 15286 11 690
+ 237 21
= 16839 0
= 16839 16
= 0 8108
refl 15937
law 16843
subst 16842 15937 113 690 16844
refl 113
law 16846
subst 13620 113 15937 16845 16847
+ 0 16387
+ 15937 0
+ 8108 8
= 0 16851
= 16851 0
+ 16387 0
+ 20 237
+ 16855 8
= 16856 0
+ 8 14780
spec 35 128 16690
+ 20 16360
= 16860 28
spec 14866 0 14867
refl 16763
law 16863
subst 16861 129 14780 16862 16864
+ 16855 0
+ 20 529
= 16866 16867
spec 16721 128 16722
spec 16868 0 16869
subst 16857 16763 16858 16865 16870
subst 16857 16858 16849 16859 16871
= 16851 16
spec 14866 8 14867
refl 16850
law 16875
subst 16873 15937 16387 16874 16876
subst 16853 16854 16849 16872 16877
subst 16852 16850 16849 16878 16876
+ 128 16
+ 237 6899
= 16881 0
+ 8 8108
= 16883 11
refl 16733
law 16885
subst 16884 15937 16387 16874 16886
spec 14963 0 14964
spec 15951 8 16888
subst 16882 16733 16849 16887 16889
= 16839 529
refl 16762
law 16892
subst 16891 11 16 16180 16893
subst 16840 16880 16849 16890 16894
subst 16840 16849 16850 16879 16895
subst 16841 15937 113 16848 16896
subst 16840 114 20 16375 16897
mp 16837 16838 16898
intro 16899
mp 15288 690 16900
intro 16901
gen 16902
mp 117 690 16903
intro 16904
dne 16905
mp 16836 690 16906
intro 16907
gen 16908
mp 117 690 16909
intro 16910
dne 16911
intro 16912
intro 16913
gen 16914
gen 16915
gen 16916
mp 127 16832 16917
intro 16918
= 3807 0
spec 107 1 690
= 3489 0
subst 16922 8 0 690 3809
mp 16920 16921 16923
intro 16924
intro 16925
gen 16926
gen 16927
mp 112 16919 16928
intro 16929
spec 101 0 690
mp 6 16931 13819
intro 16932
gen 16933
mp 104 16930 16934
intro 16935
spec 96 1 690
mp 3 16937 3414
intro 16938
gen 16939
mp 99 16936 16940
intro 16941
* 75 185
* 8 185
* 20 16944
= 16943 16945
imp 90 16946
all 16947
* 65 1
* 8 51
= 16949 16950
ind 90
* 75 1
= 16953 0
* 20 1
= 16955 76
= 0 14148
mul0 0
law 16958
refl 51
law 16960
subst 16957 51 1 16959 16961
refl 14148
law 16963
subst 16956 1 51 16962 16964
= 0 16955
mul0 8
law 16967
subst 16966 14148 1 16968 16964
subst 4110 14148 16950 16965 16969
mul0 65
law 16971
subst 16954 1 16950 16970 16972
mp 16951 16952 16973
* 383 9
= 16975 0
+ 88 75
* 383 8
+ 16978 383
= 16979 0
+ 89 75
* 113 75
+ 16982 383
= 16983 0
+ 65 8
* 20 16985
+ 75 20
* 113 16987
= 16988 304
* 20 9
= 0 16990
mulS 8 0
law 16992
refl 16944
law 16994
subst 16991 16944 16985 16993 16995
refl 16986
law 16997
subst 16989 16985 16944 16996 16998
= 0 16988
* 113 438
+ 16982 304
= 17001 17002
* 128 11
+ 274 395
= 17004 17005
all 17006
spec 80 20 690
spec 17007 65 17008
spec 17003 8 17009
subst 17000 16986 16981 17010 16998
subst 16984 16986 16945 16999 17011
+ 0 383
= 16979 17013
refl 16977
law 17015
subst 17014 88 89 690 17016
subst 16980 16981 16945 17012 17017
mulS 75 0
law 17019
subst 16976 16977 16945 17018 17020
intro 17021
gen 17022
mp 16948 16974 17023
gen 17024
gen 17025
mp 93 16942 17026
intro 17027
* 345 8
= 17029 0
* 0 21
* 8 345
= 17032 0
+ 13711 70
+ 16351 14802
= 17035 0
+ 76 70
+ 149 14802
= 17038 13565
spec 72 0 690
spec 71 8 17040
refl 17037
law 17042
subst 17039 70 65 17041 17043
+ 0 14802
= 17035 17045
spec 71 20 17040
refl 17034
law 17048
subst 17046 13711 76 17047 17049
subst 17036 17037 83 17044 17050
* 8 114
+ 16351 65
= 17052 17053
spec 80 0 690
spec 79 20 17055
spec 17054 8 17056
subst 17033 17034 83 17051 17057
* 345 0
* 0 345
= 17059 17060
spec 72 21 690
spec 17061 0 17062
subst 17030 17031 83 17058 17063
gen 17064
gen 17065
gen 17066
mp 87 17028 17067
intro 17068
* 20 16152
* 20 185
+ 75 17071
= 17070 17072
imp 78 17073
all 17074
* 8 2
+ 65 14148
= 17076 17077
ind 78
* 20 3807
= 17080 0
= 75 0
+ 65 1
+ 75 1
= 17084 438
refl 17083
law 17086
subst 17085 1 14148 16969 17087
= 0 17084
add0 65
law 17090
subst 17089 17083 65 17091 17087
subst 17082 17083 17077 17088 17092
= 17080 76
refl 17076
law 17095
subst 17094 2 0 3414 17096
subst 17081 65 17077 17093 17097
mp 17078 17079 17098
* 113 16165
= 17100 0
* 20 12
s 21
* 113 17103
= 17104 0
+ 74 20
* 113 21
+ 17107 113
= 17108 0
+ 77 20
+ 383 149
+ 17111 113
= 17112 0
+ 76 20
+ 75 17114
+ 149 113
+ 383 17116
= 17117 458
* 113 9
= 0 17119
mulS 20 0
law 17121
refl 17071
law 17123
subst 17120 17071 17114 17122 17124
refl 17115
law 17126
subst 17118 17114 17071 17125 17127
+ 17111 0
+ 383 13565
= 17129 17130
+ 13882 0
+ 264 11
= 17132 17133
all 17134
spec 26 75 690
spec 17135 76 17136
spec 17131 20 17137
subst 17113 17115 17072 17128 17138
= 17108 15056
refl 17106
law 17141
subst 17140 74 77 690 17142
subst 17109 17110 17072 17139 17143
mulS 20 11
law 17145
subst 17105 17106 17072 17144 17146
= 17100 304
addS 8 0
law 17149
refl 17070
law 17151
subst 17148 16152 12 17150 17152
subst 17101 17102 17072 17147 17153
intro 17154
gen 17155
mp 17075 17099 17156
gen 17157
gen 17158
mp 81 17069 17159
intro 17160
* 185 8
= 16944 17162
imp 71 17163
all 17164
= 51 54
ind 71
= 14148 0
= 0 803
refl 54
law 17170
subst 17169 54 1 2589 17171
subst 17168 1 54 17172 16959
mp 17166 17167 17173
= 16990 0
= 16987 0
+ 70 8
* 9 20
= 0 17178
spec 68 0 690
spec 67 8 17180
refl 17162
law 17182
subst 17179 17162 17177 17181 17183
= 16987 45
refl 16985
law 17186
subst 17185 65 70 690 17187
subst 17176 17177 17162 17184 17188
subst 17175 16985 17162 17189 16993
intro 17190
gen 17191
mp 17165 17174 17192
gen 17193
mp 73 17161 17194
intro 17195
* 9 185
+ 16944 185
= 17197 17198
imp 67 17199
all 17200
+ 51 1
= 14380 17202
ind 67
= 14384 0
+ 14148 1
= 0 17206
add0 51
law 17208
refl 17202
law 17210
subst 17207 17202 51 17209 17211
subst 4110 51 17202 17212 16962
subst 17205 1 17202 17213 14388
mp 17203 17204 17214
* 160 9
= 17216 0
+ 15317 160
= 17218 0
+ 66 9
+ 75 8
+ 17221 160
= 17222 0
+ 66 8
s 17224
+ 17221 20
s 17226
= 17227 0
+ 16985 0
s 17229
+ 16987 8
s 17231
= 17232 0
+ 16985 185
+ 16987 9
= 17235 16154
refl 17234
law 17237
subst 17236 16985 16944 16996 17238
= 0 17235
addS 16985 0
law 17241
subst 17240 17234 17230 17242 17238
subst 17233 17234 17198 17239 17243
= 17227 185
+ 17221 0
+ 438 8
= 17246 17247
+ 13810 0
+ 458 8
= 17249 17250
all 17251
spec 32 65 690
spec 17252 0 17253
spec 17248 8 17254
refl 17225
law 17256
subst 17245 17224 17229 17255 17257
subst 17228 17230 17198 17244 17258
addS 66 8
law 17260
subst 17223 17225 17198 17259 17261
= 17218 16158
subst 17263 64 66 690 14524
subst 17219 17220 17198 17262 17264
mulS 9 0
law 17266
subst 17217 14522 17198 17265 17267
intro 17268
gen 17269
mp 17201 17215 17270
gen 17271
mp 69 17196 17272
intro 17273
* 57 185
= 17275 185
imp 62 17276
all 17277
ind 62
mul0 57
law 17280
mp 12854 17279 17281
* 57 9
= 17283 0
= 7130 0
s 2926
s 7207
= 17287 0
s 61
s 788
= 17290 185
refl 17289
law 17292
subst 17291 61 0 690 17293
= 17287 185
add0 61
law 17296
refl 17286
law 17298
subst 17295 2926 61 17297 17299
subst 17288 17289 185 17294 17300
addS 61 1
law 17302
subst 17285 17286 185 17301 17303
mulS 57 0
law 17305
subst 17284 1829 185 17304 17306
intro 17307
gen 17308
mp 17278 17282 17309
mp 63 17274 17310
intro 17311
* 8 57
= 17313 0
+ 51 0
+ 14148 8
= 17316 0
= 17316 16
refl 17315
law 17319
subst 17318 51 1 16959 17320
subst 17317 5 0 13819 17321
mulS 0 1
law 17323
subst 17314 17315 0 17322 17324
gen 17325
mp 60 17312 17326
intro 17327
* 1 185
= 17329 1
imp 55 17330
all 17331
* 1 1
= 17333 1
ind 55
mul0 1
law 17336
mp 17334 17335 17337
* 1 9
= 17339 0
= 7001 0
add0 54
law 17342
subst 17341 54 1 690 17343
mulS 1 0
law 17345
subst 17340 1506 1 17344 17346
intro 17347
gen 17348
mp 17332 17338 17349
mp 56 17328 17350
intro 17351
gen 16959
mp 53 17352 17353
intro 17354
= 114 28
imp 17356 608
= 129 11
imp 17358 622
all 17359
spec 43 20 690
spec 17360 8 17361
spec 17357 0 17362
= 136 0
subst 9439 16 11 14589 690
subst 17364 45 11 17365 16294
mp 39 17363 17366
intro 17367
gen 17368
gen 17369
gen 17370
mp 50 17355 17371
intro 17372
+ 20 185
= 17374 16152
imp 17375 40
imp 41 17376
all 17377
= 3807 2
imp 17379 105
ind 41
subst 16922 2 0 3414 690
subst 281 3807 0 17382 16172
intro 17383
mp 17380 17381 17384
= 16248 12
inj 28 11
law 17387
+ 113 9
= 17389 0
subst 17390 16152 12 17150 690
= 0 17389
addS 20 0
law 17393
refl 17374
law 17395
subst 17392 17374 16248 17394 17396
subst 16251 17374 12 17391 17397
mp 17386 17388 17398
mp 39 690 17399
intro 17400
intro 17401
gen 17402
mp 17378 17385 17403
gen 17404
gen 17405
mp 44 17373 17406
intro 17407
+ 113 21
= 17409 0
+ 345 8
= 17411 0
+ 6899 0
+ 20 114
= 11468 17414
spec 16721 20 16722
spec 17415 0 17416
= 17411 16
spec 16263 8 16264
refl 22
law 17420
subst 17418 21 6899 17419 17421
subst 17412 17413 34 17417 17422
= 0 17411
+ 113 28
= 7646 17425
= 16850 16762
all 17427
spec 26 20 690
spec 17428 8 17429
spec 17426 0 17430
subst 17424 22 23 17431 17421
subst 17410 22 34 17423 17432
gen 17433
gen 17434
gen 17435
mp 38 17408 17436
intro 17437
+ 20 16
+ 136 20
= 0 17440
spec 17428 0 17429
spec 16720 8 17442
refl 29
law 17444
subst 17441 29 17439 17443 17445
= 17409 114
refl 23
law 17448
subst 17447 11 16 16180 17449
subst 17410 17439 29 17446 17450
subst 17412 23 29 17451 17431
gen 17452
gen 17453
gen 17454
mp 33 17438 17455
intro 17456
+ 21 185
+ 20 16152
= 17458 17459
imp 24 17460
all 17461
+ 11 1
+ 8 2
= 17463 17464
ind 24
+ 21 1
= 17467 0
= 21 28
= 0 3807
refl 2
law 17471
subst 17470 2 0 3414 17472
subst 17469 0 2 17473 10115
add0 11
law 17475
subst 17468 11 17464 17474 17476
mp 17465 17466 17477
+ 345 9
= 17479 0
s 22
s 17411
= 17482 0
s 23
s 17409
= 17485 0
+ 20 12
+ 113 17103
= 17488 114
= 0 16165
subst 17490 16152 12 17150 16222
refl 17487
law 17492
subst 17489 12 16152 17491 17493
= 0 17488
addS 20 11
law 17496
subst 17495 17487 17484 17497 17493
subst 17486 17487 17459 17494 17498
= 17482 185
refl 17481
law 17501
subst 17500 22 23 690 17502
subst 17483 17484 17459 17499 17503
addS 21 0
law 17505
subst 17480 17481 17459 17504 17506
intro 17507
gen 17508
mp 17462 17478 17509
gen 17510
gen 17511
mp 27 17457 17512
intro 17513
+ 185 8
= 16152 17515
imp 17 17516
all 17517
= 2 5
ind 17
= 0 3801
refl 5
law 17522
subst 17521 5 0 13819 17523
subst 16920 0 5 17524 3414
mp 17519 17520 17525
= 17103 0
s 16
+ 9 20
= 0 17529
spec 14 0 690
spec 13 8 17531
refl 17515
law 17533
subst 17530 17515 17528 17532 17534
= 17103 185
refl 12
law 17537
subst 17536 11 16 690 17538
subst 17527 17528 17515 17535 17539
subst 16166 12 17515 17540 17150
intro 17541
gen 17542
mp 17518 17526 17543
gen 17544
mp 19 17514 17545
intro 17546
+ 9 185
s 16152
= 17548 17549
imp 13 17550
all 17551
+ 185 1
= 17553 15035
ind 13
+ 9 1
= 17556 0
subst 16107 0 2 17473 16129
add0 185
law 17559
subst 17557 185 15035 17558 17560
mp 17554 17555 17561
+ 160 9
= 17563 0
s 10
s 16167
= 17566 0
s 12
s 17103
= 17569 185
refl 17568
law 17571
subst 17570 12 16152 17491 17572
= 17566 185
refl 17565
law 17575
subst 17574 10 12 690 17576
subst 17567 17568 17549 17573 17577
addS 9 0
law 17579
subst 17564 17565 17549 17578 17580
intro 17581
gen 17582
mp 17552 17562 17583
gen 17584
mp 15 17547 17585
intro 17586
+ 1 185
= 17588 185
imp 6 17589
all 17590
ind 6
mp 1345 17592 2533
+ 1 9
= 17594 0
s 5
s 3801
= 17597 185
refl 17596
law 17599
subst 17598 5 0 690 17600
addS 1 0
law 17602
subst 17595 17596 185 17601 17603
intro 17604
gen 17605
mp 17591 17593 17606
mp 7 17587 17607
intro 17608
gen 3414
mp 4 17609 17610"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n1 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((n0 + (Nat.succ 0)) = 0) → (n3 = (n2 + n0))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, (((((n0 + (Nat.succ 0)) * n6) + n3) = (n2 + n0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0)))) → ((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((n0 + (Nat.succ 0)) + n6) = (n2 + n0)) → False)) → False) → (((n0 + (Nat.succ 0)) + n5) = (n2 + n0))) → ((((∀ n6 : Nat, ((((n2 + n0) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (n5 = 0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (n0 + (Nat.succ 0))) → False)) → False) → (n3 = n4)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n1 + n6) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = n1)) → (n2 = 0))) → (((((n0 + (Nat.succ 0)) = 0) → (n3 = (n2 + n0))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 + (Nat.succ 0)))) → ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (n0 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) * n6) + n3) = (n2 + n0)))))) → ((((∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = (n0 + (Nat.succ 0)))) → (((n1 + (Nat.succ 0)) + n4) = (n0 + (Nat.succ 0)))) ∧ ((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = (n1 + (Nat.succ 0)))) → (n4 = 0))) → ((((∃ n6 : Nat, (((n0 + (Nat.succ 0)) + n6) = (n2 + n0))) → (((n0 + (Nat.succ 0)) + n5) = (n2 + n0))) ∧ ((∃ n6 : Nat, (((n2 + n0) + n6) = (n0 + (Nat.succ 0)))) → (n5 = 0))) → ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (n0 + (Nat.succ 0)))) → (n3 = n4)))))))))))) :=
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
