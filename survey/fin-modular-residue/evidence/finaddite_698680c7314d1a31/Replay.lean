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
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n3
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
z
= 0 17
v n1
v n2
+ 10 20
= 19 21
imp 18 22
s 17
+ 24 2
= 25 4
imp 26 6
all 27
imp 28 6
s 20
+ 30 2
= 31 4
imp 32 6
all 33
imp 34 6
* 4 2
+ 36 20
+ 0 10
= 37 38
imp 39 6
all 40
imp 41 6
imp 42 6
imp 35 43
imp 44 6
imp 29 45
imp 46 6
imp 23 47
imp 48 6
+ 4 2
= 50 38
imp 51 6
all 52
imp 53 6
+ 0 2
= 55 21
imp 54 56
+ 38 2
= 58 4
imp 59 6
all 60
imp 61 6
= 2 17
imp 62 63
imp 64 6
imp 57 65
imp 66 6
= 19 2
imp 54 68
s 38
+ 70 2
= 71 4
imp 72 6
all 73
imp 74 6
imp 75 22
imp 76 6
imp 69 77
imp 78 6
imp 67 79
imp 49 80
imp 16 81
imp 9 82
all 83
all 84
all 85
all 86
all 87"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
= 11 8
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 8
imp 91 86
all 92
imp 93 86
all 94
= 8 0
= 28 8
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 0
= 105 20
imp 106 86
all 107
imp 108 86
= 105 8
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 0
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 20
+ 125 0
+ 104 8
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 20
+ 138 0
* 104 8
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 20
+ 151 0
= 152 9
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 10 8
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 8
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 0 1
imp 174 86
s 0
= 8 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 11 20
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 10 20
imp 199 86
all 200
imp 201 86
imp 183 202
all 203
all 204
imp 169 86
imp 206 187
all 207
all 208
= 104 8
= 20 0
+ 104 20
= 212 11
imp 211 213
imp 210 214
all 215
all 216
all 217
all 218
+ 54 0
= 176 220
all 221
* 1 20
+ 223 0
= 8 224
imp 96 225
all 226
all 227
all 228
v n6
v n5
+ 230 231
= 232 20
+ 119 104
= 234 8
* 230 0
+ 236 119
* 231 0
+ 238 104
+ 237 239
+ 73 8
= 240 241
imp 235 242
imp 233 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
= 220 8
imp 252 86
all 253
imp 254 86
imp 255 180
all 256
s 119
+ 258 0
s 231
= 259 260
imp 261 86
all 262
imp 263 86
* 258 8
+ 265 104
= 266 231
* 258 0
+ 268 20
= 269 231
imp 270 187
imp 267 271
imp 264 272
all 273
all 274
all 275
all 276
all 277
all 278
s 104
+ 280 0
= 281 231
imp 282 86
all 283
imp 284 86
* 119 104
+ 286 20
= 287 231
imp 288 86
imp 285 289
imp 290 86
= 10 231
imp 292 86
all 293
imp 294 86
* 119 8
+ 296 0
= 297 231
imp 298 86
imp 295 299
imp 300 86
imp 211 86
imp 210 302
imp 303 86
imp 301 304
imp 291 305
all 306
all 307
all 308
all 309
all 310
all 311
= 20 1
= 8 104
imp 313 314
= 220 104
imp 316 86
all 317
imp 318 86
= 152 104
imp 320 86
all 321
imp 322 86
* 104 0
+ 324 20
= 325 119
imp 326 86
all 327
imp 328 86
imp 329 86
imp 323 330
imp 331 86
imp 319 332
imp 333 86
imp 315 334
imp 335 86
= 0 104
imp 313 337
= 10 104
imp 339 86
all 340
imp 341 86
+ 324 8
= 343 119
imp 344 86
all 345
imp 346 86
imp 347 86
imp 342 348
imp 349 86
imp 319 350
imp 351 86
imp 338 352
imp 353 86
imp 354 96
imp 336 355
all 356
all 357
all 358
all 359
s 234
+ 361 0
= 362 231
imp 363 86
all 364
imp 365 86
= 8 212
imp 366 367
+ 231 0
= 369 234
imp 370 86
all 371
imp 372 86
imp 373 96
hyp
= 120 212
= 119 1
= 0 212
imp 377 378
= 220 231
imp 380 86
all 381
imp 382 86
+ 238 8
= 384 234
imp 385 86
all 386
imp 387 86
imp 388 86
imp 295 389
imp 390 86
imp 383 391
imp 392 86
imp 379 393
imp 394 86
imp 377 367
= 152 231
imp 397 86
all 398
imp 399 86
+ 238 20
= 401 234
imp 402 86
all 403
imp 404 86
imp 405 86
imp 400 406
imp 407 86
imp 383 408
imp 409 86
imp 396 410
imp 411 86
= 231 1
= 20 234
imp 413 414
= 220 230
imp 416 86
all 417
imp 418 86
= 281 230
imp 420 86
all 421
imp 422 86
+ 236 104
+ 231 119
= 424 425
imp 426 86
all 427
imp 428 86
imp 429 86
imp 423 430
imp 431 86
imp 419 432
imp 433 86
imp 415 434
imp 435 86
= 0 234
imp 413 437
= 10 230
imp 439 86
all 440
imp 441 86
+ 236 8
= 443 425
imp 444 86
all 445
imp 446 86
imp 447 86
imp 442 448
imp 449 86
imp 419 450
imp 451 86
imp 438 452
imp 453 86
imp 454 211
imp 436 455
= 230 1
= 8 425
imp 457 458
v n7
= 220 460
imp 461 86
all 462
imp 463 86
= 152 460
imp 465 86
all 466
imp 467 86
* 460 0
+ 469 20
= 470 232
imp 471 86
all 472
imp 473 86
imp 474 86
imp 468 475
imp 476 86
imp 464 477
imp 478 86
imp 459 479
imp 480 86
= 0 425
imp 457 482
= 10 460
imp 484 86
all 485
imp 486 86
+ 469 8
= 488 232
imp 489 86
all 490
imp 491 86
imp 492 86
imp 487 493
imp 494 86
imp 464 495
imp 496 86
imp 483 497
imp 498 86
imp 499 96
imp 481 500
all 501
= 8 232
imp 313 503
+ 460 230
= 325 505
imp 506 86
all 507
imp 508 86
imp 509 86
imp 323 510
imp 511 86
imp 319 512
imp 513 86
imp 504 514
imp 515 86
= 0 232
imp 313 517
= 343 505
imp 519 86
all 520
imp 521 86
imp 522 86
imp 342 523
imp 524 86
imp 319 525
imp 526 86
imp 518 527
imp 528 86
imp 529 96
imp 516 530
all 531
all 532
spec 359 212 375
spec 533 119 534
spec 502 8 535
spec 456 0 536
mp 412 537 375
mp 395 538 375
intro 539
+ 234 0
= 541 8
imp 542 86
all 543
imp 544 86
= 11 234
imp 546 86
all 547
imp 548 86
spec 197 0 375
spec 196 212 550
= 362 8
imp 552 86
all 553
imp 554 86
imp 555 86
s 425
+ 557 0
= 558 8
imp 559 86
all 560
imp 561 86
imp 562 86
= 11 425
imp 564 86
all 565
imp 566 86
imp 563 567
spec 208 212 375
spec 568 0 569
+ 234 8
s 571
+ 572 0
= 573 571
imp 574 86
all 575
imp 576 86
+ 212 0
spec 164 578 375
+ 231 8
+ 580 361
+ 581 0
= 582 571
imp 583 86
all 584
imp 585 86
= 573 581
imp 587 86
all 588
imp 589 86
+ 425 20
s 591
+ 592 0
+ 230 20
+ 594 557
= 593 595
imp 596 86
all 597
imp 598 86
+ 595 0
= 600 8
imp 601 86
all 602
imp 603 86
= 593 8
imp 605 86
all 606
imp 607 86
imp 604 608
imp 599 609
+ 232 104
s 611
+ 612 0
= 613 20
imp 614 86
all 615
imp 616 86
= 613 8
imp 618 86
all 619
imp 620 86
imp 100 621
imp 617 622
all 623
s 212
+ 120 625
s 578
spec 117 627 375
spec 624 626 628
spec 610 578 629
+ 627 119
= 631 626
spec 588 119 375
+ 572 231
= 634 0
* 1 8
* 54 20
* 54 104
* 54 119
+ 639 54
+ 638 640
+ 637 641
+ 636 642
+ 58 643
= 0 581
= 581 0
* 1 104
+ 639 1
+ 647 648
+ 223 649
+ 636 650
+ 58 651
* 1 119
+ 653 54
+ 638 654
+ 637 655
+ 636 656
+ 51 657
+ 652 658
+ 651 657
= 660 643
+ 54 1
= 662 54
* 54 231
+ 664 1
+ 653 665
+ 647 666
+ 223 667
* 1 231
+ 669 54
+ 639 670
+ 638 671
+ 223 672
+ 668 673
+ 664 54
+ 639 675
+ 638 676
+ 223 677
= 674 678
+ 58 668
+ 51 673
+ 680 681
+ 58 678
= 682 683
imp 679 684
imp 663 685
* 54 230
+ 687 1
+ 669 688
+ 653 689
+ 647 690
* 1 230
+ 692 54
+ 664 693
+ 639 694
+ 647 695
+ 691 696
= 697 8
+ 58 691
+ 51 696
+ 699 700
+ 58 8
= 701 702
imp 698 703
imp 663 704
all 705
= 662 20
* 54 460
+ 708 1
+ 692 709
+ 669 710
+ 653 711
* 1 460
+ 713 54
+ 687 714
+ 664 715
+ 653 716
+ 712 717
= 718 8
+ 58 712
+ 51 717
+ 720 721
= 722 241
imp 719 723
imp 707 724
all 725
all 726
v n8
* 54 728
+ 729 1
+ 713 730
+ 692 731
+ 669 732
+ 733 104
= 734 8
+ 58 733
+ 51 104
+ 736 737
= 738 241
imp 735 739
imp 707 740
all 741
all 742
all 743
+ 58 119
+ 745 737
= 746 241
imp 235 747
imp 707 748
all 749
all 750
all 751
all 752
+ 54 231
= 754 20
+ 745 239
= 756 241
imp 235 757
imp 755 758
all 759
all 760
all 761
all 762
all 763
spec 250 54 375
spec 764 1 765
spec 753 651 766
spec 744 657 767
spec 727 54 768
spec 706 643 769
spec 686 0 770
spec 3 54 375
mp 663 771 772
+ 650 656
= 774 642
+ 1 1
= 776 1
+ 667 672
= 778 677
+ 51 667
+ 51 672
+ 780 781
+ 51 677
= 782 783
imp 779 784
imp 777 785
+ 690 695
= 787 8
+ 51 690
+ 51 695
+ 789 790
+ 51 8
= 791 792
imp 788 793
imp 777 794
all 795
= 776 20
+ 711 716
= 798 8
+ 51 711
+ 51 716
+ 800 801
= 802 241
imp 799 803
imp 797 804
all 805
all 806
+ 732 104
= 808 8
+ 51 732
+ 810 737
= 811 241
imp 809 812
imp 797 813
all 814
all 815
all 816
+ 51 119
+ 818 737
= 819 241
imp 235 820
imp 797 821
all 822
all 823
all 824
all 825
+ 1 231
= 827 20
+ 818 239
= 829 241
imp 235 830
imp 828 831
all 832
all 833
all 834
all 835
all 836
spec 250 1 375
spec 837 1 838
spec 826 650 839
spec 817 656 840
spec 807 1 841
spec 796 642 842
spec 786 8 843
spec 3 1 375
mp 777 844 845
+ 649 655
= 847 641
+ 1 54
= 849 54
+ 666 671
= 851 676
+ 51 666
+ 58 671
+ 853 854
+ 58 676
= 855 856
imp 852 857
imp 850 858
+ 689 694
= 860 8
+ 51 689
+ 58 694
+ 862 863
= 864 702
imp 861 865
imp 850 866
all 867
= 849 20
+ 710 715
= 870 8
+ 51 710
+ 58 715
+ 872 873
= 874 241
imp 871 875
imp 869 876
all 877
all 878
+ 731 104
= 880 8
+ 51 731
+ 58 104
+ 882 883
= 884 241
imp 881 885
imp 869 886
all 887
all 888
all 889
+ 818 883
= 891 241
imp 235 892
imp 869 893
all 894
all 895
all 896
all 897
spec 837 54 838
spec 898 649 899
spec 890 655 900
spec 879 54 901
spec 868 641 902
spec 859 20 903
spec 6 54 375
mp 850 904 905
+ 648 654
= 907 640
+ 665 670
= 909 675
+ 51 665
+ 58 670
+ 911 912
+ 58 675
= 913 914
imp 910 915
imp 850 916
+ 688 693
= 918 8
+ 51 688
+ 58 693
+ 920 921
= 922 702
imp 919 923
imp 850 924
all 925
+ 709 714
= 927 8
+ 51 709
+ 58 714
+ 929 930
= 931 241
imp 928 932
imp 869 933
all 934
all 935
+ 730 104
= 937 8
+ 51 730
+ 939 883
= 940 241
imp 938 941
imp 869 942
all 943
all 944
all 945
spec 898 648 899
spec 946 654 947
spec 936 54 948
spec 926 640 949
spec 917 104 950
mp 850 951 905
+ 58 1
+ 51 54
+ 953 954
+ 58 54
= 955 956
imp 850 957
imp 663 958
= 849 8
= 955 702
imp 960 961
imp 663 962
all 963
= 955 241
imp 960 965
imp 707 966
all 967
all 968
+ 1 104
= 970 8
+ 953 737
= 972 241
imp 971 973
imp 707 974
all 975
all 976
all 977
spec 753 1 766
spec 978 54 979
spec 969 54 980
spec 964 54 981
spec 959 119 982
mp 663 983 772
mp 850 984 905
mp 908 952 985
mp 848 906 986
mp 775 846 987
mp 661 773 988
= 625 658
= 120 652
* 54 8
+ 992 668
= 580 993
= 361 0
+ 993 0
= 581 996
imp 995 997
imp 994 998
= 594 8
= 557 0
= 595 11
imp 1001 1002
imp 1000 1003
all 1004
+ 460 104
= 1006 8
+ 1006 20
= 1008 11
imp 211 1009
imp 1007 1010
all 1011
all 1012
spec 218 120 375
spec 1013 625 1014
spec 1005 652 1015
spec 999 658 1016
= 580 0
+ 51 651
+ 653 1
+ 647 1020
+ 223 1021
+ 636 1022
+ 58 1023
+ 1019 1024
+ 651 1023
= 1026 651
+ 669 1
+ 653 1028
+ 647 1029
+ 223 1030
+ 668 1031
= 1032 668
+ 51 668
+ 58 1031
+ 1034 1035
= 1036 680
imp 1033 1037
imp 850 1038
+ 692 1
+ 669 1040
+ 653 1041
+ 647 1042
+ 691 1043
= 1044 8
+ 51 691
+ 58 1043
+ 1046 1047
= 1048 702
imp 1045 1049
imp 850 1050
all 1051
+ 713 1
+ 692 1053
+ 669 1054
+ 653 1055
+ 712 1056
= 1057 8
+ 51 712
+ 58 1056
+ 1059 1060
= 1061 241
imp 1058 1062
imp 869 1063
all 1064
all 1065
+ 51 733
+ 1067 883
= 1068 241
imp 735 1069
imp 869 1070
all 1071
all 1072
all 1073
spec 898 651 899
spec 1074 1023 1075
spec 1066 54 1076
spec 1052 651 1077
spec 1039 0 1078
mp 850 1079 905
+ 650 1022
= 1081 650
+ 667 1030
= 1083 667
+ 51 1030
+ 780 1085
= 1086 780
imp 1084 1087
imp 777 1088
+ 690 1042
= 1090 8
+ 51 1042
+ 789 1092
= 1093 792
imp 1091 1094
imp 777 1095
all 1096
+ 711 1055
= 1098 8
+ 51 1055
+ 800 1100
= 1101 241
imp 1099 1102
imp 797 1103
all 1104
all 1105
spec 817 1022 840
spec 1106 1 1107
spec 1097 650 1108
spec 1089 8 1109
mp 777 1110 845
+ 649 1021
= 1112 649
+ 666 1029
= 1114 666
+ 51 1029
+ 853 1116
= 1117 853
imp 1115 1118
imp 777 1119
+ 689 1041
= 1121 8
+ 51 1041
+ 862 1123
= 1124 792
imp 1122 1125
imp 777 1126
all 1127
+ 710 1054
= 1129 8
+ 51 1054
+ 872 1131
= 1132 241
imp 1130 1133
imp 797 1134
all 1135
all 1136
+ 882 737
= 1138 241
imp 881 1139
imp 797 1140
all 1141
all 1142
all 1143
spec 826 649 839
spec 1144 1021 1145
spec 1137 1 1146
spec 1128 649 1147
spec 1120 20 1148
mp 777 1149 845
+ 648 1020
= 1151 648
+ 665 1028
= 1153 665
+ 51 1028
+ 911 1155
= 1156 911
imp 1154 1157
imp 777 1158
+ 688 1040
= 1160 8
+ 51 1040
+ 920 1162
= 1163 792
imp 1161 1164
imp 777 1165
all 1166
+ 709 1053
= 1168 8
+ 51 1053
+ 929 1170
= 1171 241
imp 1169 1172
imp 797 1173
all 1174
all 1175
+ 939 737
= 1177 241
imp 938 1178
imp 797 1179
all 1180
all 1181
all 1182
spec 826 648 839
spec 1183 1020 1184
spec 1176 1 1185
spec 1167 648 1186
spec 1159 104 1187
mp 777 1188 845
+ 51 1
+ 953 1190
= 1191 953
imp 777 1192
imp 663 1193
= 776 8
= 1191 702
imp 1195 1196
imp 663 1197
all 1198
= 1191 241
imp 1195 1200
imp 707 1201
all 1202
all 1203
spec 978 1 979
spec 1204 54 1205
spec 1199 1 1206
spec 1194 119 1207
mp 663 1208 772
mp 777 1209 845
mp 1152 1189 1210
mp 1113 1150 1211
mp 1082 1111 1212
mp 1027 1080 1213
= 0 1024
= 119 1019
+ 636 668
= 231 1217
+ 1217 0
= 580 1219
imp 96 1220
imp 1218 1221
= 230 8
= 594 11
imp 211 1224
imp 1223 1225
all 1226
= 460 8
+ 460 20
= 1229 11
imp 211 1230
imp 1228 1231
all 1232
all 1233
spec 218 119 375
spec 1234 0 1235
spec 1227 1019 1236
spec 1222 1024 1237
= 0 1217
= 1217 0
+ 1 119
spec 6 119 375
+ 1 651
+ 1 668
= 1244 5
= 668 0
+ 1 650
+ 1 667
= 1248 5
= 667 0
+ 1 649
+ 1 666
= 1252 5
= 666 0
+ 1 648
+ 1 665
= 1256 5
= 665 0
+ 119 1
add0 119
law 1260
= 665 2
spec 59 119 375
refl 648
law 1264
subst 1262 639 119 1263 1265
subst 1258 1259 119 1261 1266
refl 1255
law 1268
subst 1257 648 119 1267 1269
+ 0 665
= 666 1271
spec 52 104 375
refl 649
law 1274
subst 1272 647 1 1273 1275
subst 1254 1255 1241 1270 1276
subst 1254 1241 119 1242 1277
refl 1251
law 1279
subst 1253 649 119 1278 1280
+ 0 666
= 667 1282
spec 52 20 375
refl 650
law 1285
subst 1283 223 1 1284 1286
subst 1250 1251 1241 1281 1287
subst 1250 1241 119 1242 1288
refl 1247
law 1290
subst 1249 650 119 1289 1291
+ 0 667
= 668 1293
spec 52 8 375
refl 651
law 1296
subst 1294 636 1 1295 1297
subst 1246 1247 1241 1292 1298
subst 1246 1241 119 1242 1299
refl 1243
law 1301
subst 1245 651 119 1300 1302
+ 0 668
= 1217 1304
spec 52 0 375
refl 1019
law 1307
subst 1305 51 1 1306 1308
subst 1240 1243 1241 1303 1309
subst 1240 1241 119 1242 1310
subst 1239 1019 119 1311 1308
mp 1216 1238 1312
+ 992 1031
= 0 1314
= 1314 0
add0 0
law 1317
+ 0 1023
+ 8 1031
= 1320 11
= 1031 0
add0 1
law 1323
+ 1 1022
+ 1 1030
= 1326 5
= 1030 0
+ 1 1021
+ 1 1029
= 1330 5
= 1029 0
+ 1 1020
+ 1 1028
= 1334 5
= 1028 0
= 1028 2
spec 52 119 375
refl 1020
law 1339
subst 1337 653 1 1338 1340
subst 1336 776 1 1324 1341
refl 1333
law 1343
subst 1335 1020 1 1342 1344
+ 0 1028
= 1029 1346
refl 1021
law 1348
subst 1347 647 1 1273 1349
subst 1332 1333 776 1345 1350
subst 1332 776 1 1324 1351
refl 1329
law 1353
subst 1331 1021 1 1352 1354
+ 0 1029
= 1030 1356
refl 1022
law 1358
subst 1357 223 1 1284 1359
subst 1328 1329 776 1355 1360
subst 1328 776 1 1324 1361
refl 1325
law 1363
subst 1327 1022 1 1362 1364
+ 0 1030
= 1031 1366
refl 1023
law 1368
subst 1367 636 1 1295 1369
subst 1322 1325 776 1365 1370
subst 1322 776 1 1324 1371
refl 1319
law 1373
subst 1321 1023 1 1372 1374
+ 0 1031
= 1314 1376
spec 59 0 375
refl 1024
law 1379
subst 1377 58 0 1378 1380
subst 1316 1319 2 1375 1381
subst 1316 2 0 1318 1382
subst 1315 1024 0 1383 1380
mp 1215 1313 1384
subst 1018 1025 652 1214 1385
mp 991 1017 1386
+ 54 212
+ 54 234
= 1389 0
+ 647 654
+ 223 1391
+ 636 1392
+ 51 1393
+ 638 1020
+ 637 1395
+ 636 1396
+ 51 1397
+ 1394 1398
+ 1393 1397
= 1400 657
+ 653 670
+ 647 1402
+ 223 1403
+ 639 1028
+ 638 1405
+ 223 1406
+ 1404 1407
= 1408 673
+ 51 1404
+ 51 1407
+ 1410 1411
= 1412 681
imp 1409 1413
imp 777 1414
+ 669 693
+ 653 1416
+ 647 1417
+ 664 1040
+ 639 1419
+ 647 1420
+ 1418 1421
= 1422 8
+ 51 1418
+ 51 1421
+ 1424 1425
= 1426 792
imp 1423 1427
imp 777 1428
all 1429
+ 692 714
+ 669 1431
+ 653 1432
+ 687 1053
+ 664 1434
+ 653 1435
+ 1433 1436
= 1437 8
+ 51 1433
+ 51 1436
+ 1439 1440
= 1441 241
imp 1438 1442
imp 797 1443
all 1444
all 1445
* 1 728
+ 1447 54
+ 713 1448
+ 692 1449
+ 669 1450
+ 1451 104
= 1452 8
+ 51 1451
+ 1454 737
= 1455 241
imp 1453 1456
imp 797 1457
all 1458
all 1459
all 1460
spec 826 1393 839
spec 1461 1397 1462
spec 1446 1 1463
spec 1430 657 1464
spec 1415 0 1465
mp 777 1466 845
+ 1392 1396
= 1468 656
+ 1403 1406
= 1470 672
+ 51 1403
+ 51 1406
+ 1472 1473
= 1474 781
imp 1471 1475
imp 777 1476
+ 1417 1420
= 1478 8
+ 51 1417
+ 51 1420
+ 1480 1481
= 1482 792
imp 1479 1483
imp 777 1484
all 1485
+ 1432 1435
= 1487 8
+ 51 1432
+ 51 1435
+ 1489 1490
= 1491 241
imp 1488 1492
imp 797 1493
all 1494
all 1495
+ 1450 104
= 1497 8
+ 51 1450
+ 1499 737
= 1500 241
imp 1498 1501
imp 797 1502
all 1503
all 1504
all 1505
spec 826 1392 839
spec 1506 1396 1507
spec 1496 1 1508
spec 1486 656 1509
spec 1477 8 1510
mp 777 1511 845
+ 1391 1395
= 1513 655
+ 1402 1405
= 1515 671
+ 51 1402
+ 58 1405
+ 1517 1518
= 1519 854
imp 1516 1520
imp 850 1521
+ 1416 1419
= 1523 8
+ 51 1416
+ 58 1419
+ 1525 1526
= 1527 702
imp 1524 1528
imp 850 1529
all 1530
+ 1431 1434
= 1532 8
+ 51 1431
+ 58 1434
+ 1534 1535
= 1536 241
imp 1533 1537
imp 869 1538
all 1539
all 1540
+ 1449 104
= 1542 8
+ 51 1449
+ 1544 883
= 1545 241
imp 1543 1546
imp 869 1547
all 1548
all 1549
all 1550
spec 898 1391 899
spec 1551 1395 1552
spec 1541 54 1553
spec 1531 655 1554
spec 1522 20 1555
mp 850 1556 905
+ 654 1020
= 1558 654
+ 670 1028
= 1560 670
+ 51 670
+ 58 1028
+ 1562 1563
= 1564 912
imp 1561 1565
imp 850 1566
+ 693 1040
= 1568 8
+ 51 693
+ 58 1040
+ 1570 1571
= 1572 702
imp 1569 1573
imp 850 1574
all 1575
+ 714 1053
= 1577 8
+ 51 714
+ 58 1053
+ 1579 1580
= 1581 241
imp 1578 1582
imp 869 1583
all 1584
all 1585
+ 1448 104
= 1587 8
+ 51 1448
+ 1589 883
= 1590 241
imp 1588 1591
imp 869 1592
all 1593
all 1594
all 1595
spec 898 654 899
spec 1596 1020 1597
spec 1586 54 1598
spec 1576 654 1599
spec 1567 104 1600
mp 850 1601 905
+ 954 1190
= 1603 954
imp 663 1604
imp 777 1605
= 662 8
= 1603 792
imp 1607 1608
imp 777 1609
all 1610
= 1603 241
imp 1607 1612
imp 797 1613
all 1614
all 1615
+ 54 104
= 1617 8
+ 954 737
= 1619 241
imp 1618 1620
imp 797 1621
all 1622
all 1623
all 1624
spec 826 54 839
spec 1625 1 1626
spec 1616 1 1627
spec 1611 54 1628
spec 1606 119 1629
mp 777 1630 845
mp 663 1631 772
mp 1559 1602 1632
mp 1514 1557 1633
mp 1469 1512 1634
mp 1401 1467 1635
= 212 1398
= 54 1394
+ 636 1404
= 54 1639
= 234 0
+ 1639 0
= 1389 1642
imp 1641 1643
imp 1640 1644
= 54 8
= 425 0
+ 54 425
= 1648 11
imp 1647 1649
imp 1646 1650
all 1651
+ 54 20
= 1653 11
imp 211 1654
imp 1646 1655
all 1656
all 1657
spec 218 54 375
spec 1658 212 1659
spec 1652 1394 1660
spec 1645 1398 1661
= 54 1393
= 54 0
+ 636 0
= 54 1665
imp 1664 1666
spec 228 0 375
spec 227 54 1668
spec 1667 1393 1669
= 54 1392
= 54 224
imp 1664 1672
+ 647 0
= 8 1674
imp 96 1675
all 1676
spec 228 8 375
spec 1677 54 1678
spec 1673 1392 1679
= 54 1391
= 54 1674
imp 1664 1682
+ 653 0
= 8 1684
imp 96 1685
all 1686
spec 228 20 375
spec 1687 54 1688
spec 1683 1391 1689
= 54 654
= 54 1684
imp 1664 1692
+ 669 0
= 8 1694
imp 96 1695
all 1696
spec 228 104 375
spec 1697 54 1698
spec 1693 654 1699
= 54 54
= 54 1694
imp 1664 1702
+ 692 0
= 8 1704
imp 96 1705
all 1706
spec 228 119 375
spec 1707 54 1708
spec 1703 54 1709
refl 54
law 1711
mp 1701 1710 1712
mp 1691 1700 1713
mp 1681 1690 1714
mp 1671 1680 1715
mp 1663 1670 1716
mp 1638 1662 1717
+ 223 1395
+ 636 1719
+ 51 1720
+ 637 1021
+ 636 1722
+ 51 1723
+ 1721 1724
+ 1720 1723
= 1726 1397
+ 647 1405
+ 223 1728
+ 638 1029
+ 223 1730
+ 1729 1731
= 1732 1407
+ 51 1729
+ 51 1731
+ 1734 1735
= 1736 1411
imp 1733 1737
imp 777 1738
+ 653 1419
+ 647 1740
+ 639 1041
+ 647 1742
+ 1741 1743
= 1744 8
+ 51 1741
+ 51 1743
+ 1746 1747
= 1748 792
imp 1745 1749
imp 777 1750
all 1751
+ 669 1434
+ 653 1753
+ 664 1054
+ 653 1755
+ 1754 1756
= 1757 8
+ 51 1754
+ 51 1756
+ 1759 1760
= 1761 241
imp 1758 1762
imp 797 1763
all 1764
all 1765
+ 1447 1
+ 708 1767
+ 692 1768
+ 669 1769
+ 1770 104
= 1771 8
+ 51 1770
+ 1773 737
= 1774 241
imp 1772 1775
imp 797 1776
all 1777
all 1778
all 1779
spec 826 1720 839
spec 1780 1723 1781
spec 1766 1 1782
spec 1752 1397 1783
spec 1739 0 1784
mp 777 1785 845
+ 1719 1722
= 1787 1396
+ 1728 1730
= 1789 1406
+ 51 1728
+ 51 1730
+ 1791 1792
= 1793 1473
imp 1790 1794
imp 777 1795
+ 1740 1742
= 1797 8
+ 51 1740
+ 51 1742
+ 1799 1800
= 1801 792
imp 1798 1802
imp 777 1803
all 1804
+ 1753 1755
= 1806 8
+ 51 1753
+ 51 1755
+ 1808 1809
= 1810 241
imp 1807 1811
imp 797 1812
all 1813
all 1814
+ 1769 104
= 1816 8
+ 51 1769
+ 1818 737
= 1819 241
imp 1817 1820
imp 797 1821
all 1822
all 1823
all 1824
spec 826 1719 839
spec 1825 1722 1826
spec 1815 1 1827
spec 1805 1396 1828
spec 1796 8 1829
mp 777 1830 845
+ 1395 1021
= 1832 1395
+ 1405 1029
= 1834 1405
+ 51 1405
+ 58 1029
+ 1836 1837
= 1838 1518
imp 1835 1839
imp 850 1840
+ 1419 1041
= 1842 8
+ 51 1419
+ 58 1041
+ 1844 1845
= 1846 702
imp 1843 1847
imp 850 1848
all 1849
+ 1434 1054
= 1851 8
+ 51 1434
+ 58 1054
+ 1853 1854
= 1855 241
imp 1852 1856
imp 869 1857
all 1858
all 1859
+ 1768 104
= 1861 8
+ 51 1768
+ 1863 883
= 1864 241
imp 1862 1865
imp 869 1866
all 1867
all 1868
all 1869
spec 898 1395 899
spec 1870 1021 1871
spec 1860 54 1872
spec 1850 1395 1873
spec 1841 20 1874
mp 850 1875 905
+ 1020 1020
= 1877 1020
+ 1028 1028
= 1879 1028
+ 1563 1155
= 1881 1563
imp 1880 1882
imp 663 1883
+ 1040 1040
= 1885 8
+ 1571 1162
= 1887 702
imp 1886 1888
imp 663 1889
all 1890
+ 1053 1053
= 1892 8
+ 1580 1170
= 1894 241
imp 1893 1895
imp 707 1896
all 1897
all 1898
+ 1767 104
= 1900 8
+ 58 1767
+ 1902 737
= 1903 241
imp 1901 1904
imp 707 1905
all 1906
all 1907
all 1908
spec 753 1020 766
spec 1909 1020 1910
spec 1899 54 1911
spec 1891 1020 1912
spec 1884 104 1913
mp 663 1914 772
+ 1190 1190
= 1916 1190
imp 777 1917
imp 777 1918
= 1916 792
imp 1195 1920
imp 777 1921
all 1922
= 1916 241
imp 1195 1924
imp 797 1925
all 1926
all 1927
+ 1190 737
= 1929 241
imp 971 1930
imp 797 1931
all 1932
all 1933
all 1934
spec 826 1 839
spec 1935 1 1936
spec 1928 1 1937
spec 1923 1 1938
spec 1919 119 1939
mp 777 1940 845
mp 777 1941 845
mp 1878 1915 1942
mp 1833 1876 1943
mp 1788 1831 1944
mp 1727 1786 1945
= 20 1724
= 104 1721
+ 636 1729
= 119 1949
= 104 0
+ 1949 0
= 234 1952
imp 1951 1953
imp 1950 1954
= 231 8
= 119 0
= 425 11
imp 1957 1958
imp 1956 1959
all 1960
all 1227
spec 218 104 375
spec 1962 20 1963
spec 1961 1721 1964
spec 1955 1724 1965
= 0 1949
= 1949 0
spec 6 104 375
+ 1 1720
+ 1 1729
= 1971 5
= 1729 0
+ 1 1719
+ 1 1728
= 1975 5
= 1728 0
+ 1 1395
+ 1 1405
= 1979 5
= 1405 0
+ 104 1
add0 104
law 1983
+ 104 1020
+ 119 1028
= 1986 120
refl 1985
law 1988
subst 1987 1020 1 1342 1989
= 1405 1346
spec 59 104 375
refl 1395
law 1993
subst 1991 638 104 1992 1994
subst 1981 1985 1982 1990 1995
subst 1981 1982 104 1984 1996
refl 1978
law 1998
subst 1980 1395 104 1997 1999
+ 0 1405
= 1728 2001
refl 1719
law 2003
subst 2002 223 1 1284 2004
subst 1977 1978 970 2000 2005
subst 1977 970 104 1969 2006
refl 1974
law 2008
subst 1976 1719 104 2007 2009
+ 0 1728
= 1729 2011
refl 1720
law 2013
subst 2012 636 1 1295 2014
subst 1973 1974 970 2010 2015
subst 1973 970 104 1969 2016
refl 1970
law 2018
subst 1972 1720 104 2017 2019
+ 0 1729
= 1949 2021
refl 1721
law 2023
subst 2022 51 1 1306 2024
subst 1968 1970 970 2020 2025
subst 1968 970 104 1969 2026
subst 1967 1721 104 2027 2024
mp 1948 1966 2028
+ 636 1731
= 0 2030
= 2030 0
+ 1 20
spec 6 20 375
+ 1 1723
+ 1 1731
= 2036 5
= 1731 0
+ 1 1722
+ 1 1730
= 2040 5
= 1730 0
+ 20 1
add0 20
law 2044
+ 20 1021
+ 104 1029
= 2047 105
refl 2046
law 2049
subst 2048 1021 1 1352 2050
= 1730 1356
spec 59 20 375
refl 1722
law 2054
subst 2052 637 20 2053 2055
subst 2042 2046 2043 2051 2056
subst 2042 2043 20 2045 2057
refl 2039
law 2059
subst 2041 1722 20 2058 2060
+ 0 1730
= 1731 2062
refl 1723
law 2064
subst 2063 636 1 1295 2065
subst 2038 2039 2033 2061 2066
subst 2038 2033 20 2034 2067
refl 2035
law 2069
subst 2037 1723 20 2068 2070
+ 0 1731
= 2030 2072
refl 1724
law 2074
subst 2073 51 1 1306 2075
subst 2032 2035 2033 2071 2076
subst 2032 2033 20 2034 2077
subst 2031 1724 20 2078 2075
mp 1947 2029 2079
subst 1641 1725 1398 1946 2080
mp 1637 1718 2081
subst 1390 1399 658 1636 2082
spec 221 212 375
subst 995 1388 658 2083 2084
mp 990 1387 2085
subst 646 659 644 989 2086
refl 626
law 2088
subst 645 626 644 2087 2089
+ 58 657
+ 2091 1019
+ 657 651
= 2093 643
+ 673 668
= 2095 678
+ 58 673
+ 2097 1034
= 2098 683
imp 2096 2099
imp 663 2100
+ 696 691
= 2102 8
+ 58 696
+ 2104 1046
= 2105 702
imp 2103 2106
imp 663 2107
all 2108
+ 717 712
= 2110 8
+ 58 717
+ 2112 1059
= 2113 241
imp 2111 2114
imp 707 2115
all 2116
all 2117
+ 708 1448
+ 687 2119
+ 669 2120
+ 2121 104
= 2122 8
+ 58 2121
+ 2124 737
= 2125 241
imp 2123 2126
imp 707 2127
all 2128
all 2129
all 2130
spec 753 657 766
spec 2131 651 2132
spec 2118 54 2133
spec 2109 643 2134
spec 2101 0 2135
mp 663 2136 772
+ 656 650
= 2138 642
+ 672 667
= 2140 677
+ 781 780
= 2142 783
imp 2141 2143
imp 777 2144
+ 695 690
= 2146 8
+ 790 789
= 2148 792
imp 2147 2149
imp 777 2150
all 2151
+ 716 711
= 2153 8
+ 801 800
= 2155 241
imp 2154 2156
imp 797 2157
all 2158
all 2159
+ 2120 104
= 2161 8
+ 51 2120
+ 2163 737
= 2164 241
imp 2162 2165
imp 797 2166
all 2167
all 2168
all 2169
spec 826 656 839
spec 2170 650 2171
spec 2160 1 2172
spec 2152 642 2173
spec 2145 8 2174
mp 777 2175 845
+ 655 649
= 2177 641
+ 671 666
= 2179 676
+ 854 853
= 2181 856
imp 2180 2182
imp 663 2183
+ 694 689
= 2185 8
+ 863 862
= 2187 702
imp 2186 2188
imp 663 2189
all 2190
+ 715 710
= 2192 8
+ 873 872
= 2194 241
imp 2193 2195
imp 707 2196
all 2197
all 2198
+ 2119 104
= 2200 8
+ 58 2119
+ 2202 737
= 2203 241
imp 2201 2204
imp 707 2205
all 2206
all 2207
all 2208
spec 753 655 766
spec 2209 649 2210
spec 2199 54 2211
spec 2191 641 2212
spec 2184 20 2213
mp 663 2214 772
+ 654 648
= 2216 640
+ 670 665
= 2218 675
+ 912 911
= 2220 914
imp 2219 2221
imp 663 2222
+ 693 688
= 2224 8
+ 921 920
= 2226 702
imp 2225 2227
imp 663 2228
all 2229
+ 714 709
= 2231 8
+ 930 929
= 2233 241
imp 2232 2234
imp 707 2235
all 2236
all 2237
+ 58 1448
+ 2239 737
= 2240 241
imp 1588 2241
imp 707 2242
all 2243
all 2244
all 2245
spec 753 654 766
spec 2246 648 2247
spec 2238 54 2248
spec 2230 640 2249
spec 2223 104 2250
mp 663 2251 772
+ 954 953
= 2253 956
imp 663 2254
imp 850 2255
= 2253 702
imp 1607 2257
imp 850 2258
all 2259
= 2253 241
imp 1607 2261
imp 869 2262
all 2263
all 2264
+ 954 883
= 2266 241
imp 1618 2267
imp 869 2268
all 2269
all 2270
all 2271
spec 898 54 899
spec 2272 1 2273
spec 2265 54 2274
spec 2260 54 2275
spec 2256 119 2276
mp 850 2277 905
mp 663 2278 772
mp 2217 2252 2279
mp 2178 2215 2280
mp 2139 2176 2281
mp 2094 2137 2282
= 627 2091
+ 992 673
= 572 2285
= 231 0
+ 2285 0
= 634 2288
imp 2287 2289
imp 2286 2290
= 592 8
= 230 0
+ 592 230
= 2294 11
imp 2293 2295
imp 2292 2296
all 2297
= 612 8
+ 612 20
= 2300 11
imp 211 2301
imp 2299 2302
all 2303
all 2304
spec 218 627 375
spec 2305 119 2306
spec 2298 2091 2307
spec 2291 1019 2308
= 572 0
+ 54 578
+ 54 571
= 2312 0
+ 58 1397
+ 1394 2314
+ 58 1407
+ 1410 2316
= 2317 2097
imp 1409 2318
imp 850 2319
+ 58 1421
+ 1424 2321
= 2322 702
imp 1423 2323
imp 850 2324
all 2325
+ 58 1436
+ 1439 2327
= 2328 241
imp 1438 2329
imp 869 2330
all 2331
all 2332
+ 1454 883
= 2334 241
imp 1453 2335
imp 869 2336
all 2337
all 2338
all 2339
spec 898 1393 899
spec 2340 1397 2341
spec 2333 54 2342
spec 2326 657 2343
spec 2320 0 2344
mp 850 2345 905
mp 1401 2346 1635
= 578 2314
= 571 0
= 2312 1642
imp 2349 2350
imp 1640 2351
= 591 0
+ 54 591
= 2354 11
imp 2353 2355
imp 1646 2356
all 2357
spec 1658 578 1659
spec 2358 1394 2359
spec 2352 2314 2360
mp 1638 2361 1717
+ 1398 1024
+ 1397 1023
= 2364 1397
+ 1407 1031
= 2366 1407
+ 1411 1035
= 2368 2316
imp 2367 2369
imp 850 2370
+ 1421 1043
= 2372 8
+ 1425 1047
= 2374 702
imp 2373 2375
imp 850 2376
all 2377
+ 1436 1056
= 2379 8
+ 1440 1060
= 2381 241
imp 2380 2382
imp 869 2383
all 2384
all 2385
+ 687 1768
+ 669 2387
+ 2388 104
= 2389 8
+ 51 2388
+ 2391 883
= 2392 241
imp 2390 2393
imp 869 2394
all 2395
all 2396
all 2397
spec 898 1397 899
spec 2398 1023 2399
spec 2386 54 2400
spec 2378 1397 2401
spec 2371 0 2402
mp 850 2403 905
+ 1396 1022
= 2405 1396
+ 1406 1030
= 2407 1406
+ 1473 1085
= 2409 1473
imp 2408 2410
imp 777 2411
+ 1420 1042
= 2413 8
+ 1481 1092
= 2415 792
imp 2414 2416
imp 777 2417
all 2418
+ 1435 1055
= 2420 8
+ 1490 1100
= 2422 241
imp 2421 2423
imp 797 2424
all 2425
all 2426
+ 2387 104
= 2428 8
+ 51 2387
+ 2430 737
= 2431 241
imp 2429 2432
imp 797 2433
all 2434
all 2435
all 2436
spec 826 1396 839
spec 2437 1022 2438
spec 2427 1 2439
spec 2419 1396 2440
spec 2412 8 2441
mp 777 2442 845
+ 1518 1116
= 2444 1518
imp 1835 2445
imp 663 2446
+ 1526 1123
= 2448 702
imp 1843 2449
imp 663 2450
all 2451
+ 1535 1131
= 2453 241
imp 1852 2454
imp 707 2455
all 2456
all 2457
+ 58 1768
+ 2459 737
= 2460 241
imp 1862 2461
imp 707 2462
all 2463
all 2464
all 2465
spec 753 1395 766
spec 2466 1021 2467
spec 2458 54 2468
spec 2452 1395 2469
spec 2447 20 2470
mp 663 2471 772
mp 1833 2472 1943
mp 2406 2443 2473
mp 2365 2404 2474
+ 636 1407
= 234 2476
+ 2476 0
= 571 2478
imp 96 2479
imp 2477 2480
= 425 8
= 591 11
imp 211 2483
imp 2482 2484
all 2485
= 232 8
+ 232 20
= 2488 11
imp 211 2489
imp 2487 2490
all 2491
all 2492
spec 218 212 375
spec 2493 0 2494
spec 2486 1398 2495
spec 2481 1024 2496
mp 1637 2497 2081
mp 1215 2498 1384
subst 2349 2363 2314 2475 2499
mp 2348 2362 2500
subst 2313 2315 2091 2347 2501
spec 221 578 375
subst 2310 2311 2091 2502 2503
mp 2284 2309 2504
mp 1216 2505 1312
subst 635 2092 644 2283 2506
subst 635 644 626 2090 2507
mp 632 633 2508
intro 2509
mp 590 630 2510
+ 580 0
= 2512 234
imp 2513 86
all 2514
imp 2515 86
+ 594 0
= 2517 425
imp 2518 86
all 2519
imp 2520 86
+ 425 8
= 600 2522
imp 2523 86
all 2524
imp 2525 86
imp 562 2526
imp 2521 2527
+ 1006 0
= 2529 232
imp 2530 86
all 2531
imp 2532 86
+ 1008 0
+ 232 8
= 2534 2535
imp 2536 86
all 2537
imp 2538 86
imp 100 2539
imp 2533 2540
all 2541
+ 728 119
+ 2543 0
= 2544 104
imp 2545 86
all 2546
imp 2547 86
+ 2543 20
+ 2549 0
= 2550 127
imp 2551 86
all 2552
imp 2553 86
imp 100 2554
imp 2548 2555
all 2556
all 2557
spec 136 120 375
spec 2558 212 2559
spec 2542 625 2560
spec 2528 0 2561
= 2517 8
imp 2563 86
all 2564
imp 2565 86
imp 1018 2566
spec 102 120 375
spec 2567 212 2568
mp 376 2569 375
mp 2516 2562 2570
mp 555 2571 375
mp 586 2511 2572
mp 577 579 2573
intro 2574
mp 556 570 2575
mp 549 551 2576
= 10 234
imp 2578 86
all 2579
imp 2580 86
imp 2581 86
spec 208 0 375
spec 207 212 2583
+ 580 1
+ 2585 234
s 2586
+ 2587 0
= 2588 2586
imp 2589 86
all 2590
imp 2591 86
+ 120 1
+ 2593 212
spec 164 2594 375
+ 234 231
+ 2596 9
+ 2597 0
= 2598 2586
imp 2599 86
all 2600
imp 2601 86
= 2588 2597
imp 2603 86
all 2604
imp 2605 86
+ 594 1
+ 2607 425
s 2608
+ 2609 0
+ 425 230
+ 2611 151
= 2610 2612
imp 2613 86
all 2614
imp 2615 86
+ 2612 0
= 2617 8
imp 2618 86
all 2619
imp 2620 86
= 2610 8
imp 2622 86
all 2623
imp 2624 86
imp 2621 2625
imp 2616 2626
+ 1006 1
+ 2628 232
s 2629
+ 2630 0
= 2631 20
imp 2632 86
all 2633
imp 2634 86
= 2631 8
imp 2636 86
all 2637
imp 2638 86
imp 100 2639
imp 2635 2640
all 2641
+ 212 119
+ 2643 176
s 2594
spec 117 2645 375
spec 2642 2644 2646
spec 2627 2594 2647
+ 2645 1
= 2649 2644
spec 2604 1 375
+ 2587 1
= 2652 0
= 0 2597
= 2597 0
+ 638 648
+ 637 2656
+ 636 2657
+ 51 2658
+ 58 1393
+ 2659 2660
+ 2658 1393
= 2662 643
+ 639 665
+ 638 2664
+ 223 2665
+ 2666 1404
= 2667 678
+ 51 2666
+ 58 1404
+ 2669 2670
= 2671 683
imp 2668 2672
imp 850 2673
+ 664 688
+ 639 2675
+ 647 2676
+ 2677 1418
= 2678 8
+ 51 2677
+ 58 1418
+ 2680 2681
= 2682 702
imp 2679 2683
imp 850 2684
all 2685
+ 687 709
+ 664 2687
+ 653 2688
+ 2689 1433
= 2690 8
+ 51 2689
+ 58 1433
+ 2692 2693
= 2694 241
imp 2691 2695
imp 869 2696
all 2697
all 2698
+ 708 730
+ 687 2700
+ 669 2701
+ 2702 104
= 2703 8
+ 51 2702
+ 2705 883
= 2706 241
imp 2704 2707
imp 869 2708
all 2709
all 2710
all 2711
spec 898 2658 899
spec 2712 1393 2713
spec 2699 54 2714
spec 2686 643 2715
spec 2674 0 2716
mp 850 2717 905
+ 2657 1392
= 2719 642
+ 2665 1403
= 2721 677
+ 51 2665
+ 2723 1472
= 2724 783
imp 2722 2725
imp 777 2726
+ 2676 1417
= 2728 8
+ 51 2676
+ 2730 1480
= 2731 792
imp 2729 2732
imp 777 2733
all 2734
+ 2688 1432
= 2736 8
+ 51 2688
+ 2738 1489
= 2739 241
imp 2737 2740
imp 797 2741
all 2742
all 2743
+ 2701 104
= 2745 8
+ 51 2701
+ 2747 737
= 2748 241
imp 2746 2749
imp 797 2750
all 2751
all 2752
all 2753
spec 826 2657 839
spec 2754 1392 2755
spec 2744 1 2756
spec 2735 642 2757
spec 2727 8 2758
mp 777 2759 845
+ 2656 1391
= 2761 641
+ 2664 1402
= 2763 676
+ 58 2664
+ 2765 1517
= 2766 856
imp 2764 2767
imp 663 2768
+ 2675 1416
= 2770 8
+ 58 2675
+ 2772 1525
= 2773 702
imp 2771 2774
imp 663 2775
all 2776
+ 2687 1431
= 2778 8
+ 58 2687
+ 2780 1534
= 2781 241
imp 2779 2782
imp 707 2783
all 2784
all 2785
+ 2700 104
= 2787 8
+ 58 2700
+ 2789 737
= 2790 241
imp 2788 2791
imp 707 2792
all 2793
all 2794
all 2795
spec 753 2656 766
spec 2796 1391 2797
spec 2786 54 2798
spec 2777 641 2799
spec 2769 20 2800
mp 663 2801 772
+ 58 665
+ 2803 1562
= 2804 914
imp 910 2805
imp 663 2806
+ 58 688
+ 2808 1570
= 2809 702
imp 919 2810
imp 663 2811
all 2812
+ 58 709
+ 2814 1579
= 2815 241
imp 928 2816
imp 707 2817
all 2818
all 2819
+ 58 730
+ 2821 737
= 2822 241
imp 938 2823
imp 707 2824
all 2825
all 2826
all 2827
spec 753 648 766
spec 2828 654 2829
spec 2820 54 2830
spec 2813 640 2831
spec 2807 104 2832
mp 663 2833 772
mp 908 2834 985
mp 2762 2802 2835
mp 2720 2760 2836
mp 2663 2718 2837
= 176 2660
= 2643 2659
+ 636 2666
= 2596 2841
= 9 0
+ 2841 0
= 2597 2844
imp 2843 2845
imp 2842 2846
= 2611 8
= 151 0
= 2612 11
imp 2849 2850
imp 2848 2851
all 2852
+ 232 460
= 2854 8
+ 2854 20
= 2856 11
imp 211 2857
imp 2855 2858
all 2859
all 2860
spec 218 2643 375
spec 2861 176 2862
spec 2853 2659 2863
spec 2847 2660 2864
= 2596 0
+ 1398 1019
+ 1397 651
= 2868 2658
+ 1407 668
= 2870 2666
+ 1411 1034
= 2872 2669
imp 2871 2873
imp 777 2874
+ 1421 691
= 2876 8
+ 1425 1046
= 2878 792
imp 2877 2879
imp 777 2880
all 2881
+ 1436 712
= 2883 8
+ 1440 1059
= 2885 241
imp 2884 2886
imp 797 2887
all 2888
all 2889
+ 2391 737
= 2891 241
imp 2390 2892
imp 797 2893
all 2894
all 2895
all 2896
spec 826 1397 839
spec 2897 651 2898
spec 2890 1 2899
spec 2882 2658 2900
spec 2875 0 2901
mp 777 2902 845
+ 1396 650
= 2904 2657
+ 1406 667
= 2906 2665
+ 1473 780
= 2908 2723
imp 2907 2909
imp 777 2910
+ 1420 690
= 2912 8
+ 1481 789
= 2914 792
imp 2913 2915
imp 777 2916
all 2917
+ 1435 711
= 2919 8
+ 1490 800
= 2921 241
imp 2920 2922
imp 797 2923
all 2924
all 2925
spec 2437 650 2438
spec 2926 1 2927
spec 2918 2657 2928
spec 2911 8 2929
mp 777 2930 845
+ 1395 649
= 2932 2656
+ 1405 666
= 2934 2664
+ 1518 853
= 2936 2765
imp 2935 2937
imp 663 2938
+ 1419 689
= 2940 8
+ 1526 862
= 2942 702
imp 2941 2943
imp 663 2944
all 2945
+ 1434 710
= 2947 8
+ 1535 872
= 2949 241
imp 2948 2950
imp 707 2951
all 2952
all 2953
spec 2466 649 2467
spec 2954 54 2955
spec 2946 2656 2956
spec 2939 20 2957
mp 663 2958 772
+ 1020 648
= 2960 648
+ 1028 665
= 2962 665
+ 1563 911
= 2964 2803
imp 2963 2965
imp 663 2966
+ 1040 688
= 2968 8
+ 1571 920
= 2970 702
imp 2969 2971
imp 663 2972
all 2973
+ 1053 709
= 2975 8
+ 1580 929
= 2977 241
imp 2976 2978
imp 707 2979
all 2980
all 2981
spec 1909 648 1910
spec 2982 54 2983
spec 2974 648 2984
spec 2967 104 2985
mp 663 2986 772
+ 1190 953
= 2988 953
imp 777 2989
imp 850 2990
= 2988 702
imp 1195 2992
imp 850 2993
all 2994
= 2988 241
imp 1195 2996
imp 869 2997
all 2998
all 2999
+ 1190 883
= 3001 241
imp 971 3002
imp 869 3003
all 3004
all 3005
all 3006
spec 898 1 899
spec 3007 1 3008
spec 3000 54 3009
spec 2995 1 3010
spec 2991 119 3011
mp 850 3012 905
mp 777 3013 845
mp 2961 2987 3014
mp 2933 2959 3015
mp 2905 2931 3016
mp 2869 2903 3017
= 2596 2478
imp 2287 3019
imp 2477 3020
= 2611 11
imp 2293 3022
imp 2482 3023
all 3024
spec 2493 119 2494
spec 3025 1398 3026
spec 3021 1019 3027
mp 1637 3028 2081
mp 1216 3029 1312
subst 2866 2867 2659 3018 3030
mp 2840 2865 3031
+ 54 8
= 3033 0
+ 1394 1024
+ 1393 1023
= 3036 1393
+ 1404 1031
= 3038 1404
+ 1410 1035
= 3040 2670
imp 3039 3041
imp 850 3042
+ 1418 1043
= 3044 8
+ 1424 1047
= 3046 702
imp 3045 3047
imp 850 3048
all 3049
+ 1433 1056
= 3051 8
+ 1439 1060
= 3053 241
imp 3052 3054
imp 869 3055
all 3056
all 3057
spec 2340 1023 2341
spec 3058 54 3059
spec 3050 1393 3060
spec 3043 0 3061
mp 850 3062 905
+ 1392 1022
= 3064 1392
+ 1403 1030
= 3066 1403
+ 1472 1085
= 3068 1472
imp 3067 3069
imp 777 3070
+ 1417 1042
= 3072 8
+ 1480 1092
= 3074 792
imp 3073 3075
imp 777 3076
all 3077
+ 1432 1055
= 3079 8
+ 1489 1100
= 3081 241
imp 3080 3082
imp 797 3083
all 3084
all 3085
spec 1506 1022 1507
spec 3086 1 3087
spec 3078 1392 3088
spec 3071 8 3089
mp 777 3090 845
+ 1391 1021
= 3092 1391
+ 1402 1029
= 3094 1402
+ 1517 1116
= 3096 1517
imp 3095 3097
imp 777 3098
+ 1416 1041
= 3100 8
+ 1525 1123
= 3102 792
imp 3101 3103
imp 777 3104
all 3105
+ 1431 1054
= 3107 8
+ 1534 1131
= 3109 241
imp 3108 3110
imp 797 3111
all 3112
all 3113
+ 1544 737
= 3115 241
imp 1543 3116
imp 797 3117
all 3118
all 3119
all 3120
spec 826 1391 839
spec 3121 1021 3122
spec 3114 1 3123
spec 3106 1391 3124
spec 3099 20 3125
mp 777 3126 845
+ 1562 1155
= 3128 1562
imp 1561 3129
imp 777 3130
+ 1570 1162
= 3132 792
imp 1569 3133
imp 777 3134
all 3135
+ 1579 1170
= 3137 241
imp 1578 3138
imp 797 3139
all 3140
all 3141
+ 1589 737
= 3143 241
imp 1588 3144
imp 797 3145
all 3146
all 3147
all 3148
spec 826 654 839
spec 3149 1020 3150
spec 3142 1 3151
spec 3136 654 3152
spec 3131 104 3153
mp 777 3154 845
mp 1559 3155 1632
mp 3093 3127 3156
mp 3065 3091 3157
mp 3037 3063 3158
= 3033 1642
imp 96 3160
imp 1640 3161
spec 1658 0 1659
spec 1657 1394 3163
spec 3162 1024 3164
mp 1638 3165 1717
mp 1215 3166 1384
subst 3034 3035 2660 3159 3167
spec 221 0 375
subst 2843 220 2660 3168 3169
mp 2839 3032 3170
subst 2655 2661 644 2838 3171
refl 2644
law 3173
subst 2654 2644 644 3172 3174
+ 51 1023
+ 644 3176
+ 643 1023
= 3178 643
+ 678 1031
= 3180 678
+ 51 1031
+ 683 3182
= 3183 683
imp 3181 3184
imp 663 3185
+ 687 54
+ 664 3187
+ 639 3188
+ 647 3189
+ 3190 1043
= 3191 8
+ 58 3190
+ 51 1043
+ 3193 3194
= 3195 702
imp 3192 3196
imp 663 3197
all 3198
+ 708 54
+ 687 3200
+ 664 3201
+ 653 3202
+ 3203 1056
= 3204 8
+ 58 3203
+ 51 1056
+ 3206 3207
= 3208 241
imp 3205 3209
imp 707 3210
all 3211
all 3212
+ 729 54
+ 708 3214
+ 687 3215
+ 669 3216
+ 3217 104
= 3218 8
+ 58 3217
+ 3220 737
= 3221 241
imp 3219 3222
imp 707 3223
all 3224
all 3225
all 3226
spec 753 643 766
spec 3227 1023 3228
spec 3213 54 3229
spec 3199 643 3230
spec 3186 0 3231
mp 663 3232 772
+ 642 1022
= 3234 642
+ 677 1030
= 3236 677
+ 783 1085
= 3238 783
imp 3237 3239
imp 777 3240
+ 3189 1042
= 3242 8
+ 51 3189
+ 3244 1092
= 3245 792
imp 3243 3246
imp 777 3247
all 3248
+ 3202 1055
= 3250 8
+ 51 3202
+ 3252 1100
= 3253 241
imp 3251 3254
imp 797 3255
all 3256
all 3257
+ 3216 104
= 3259 8
+ 51 3216
+ 3261 737
= 3262 241
imp 3260 3263
imp 797 3264
all 3265
all 3266
all 3267
spec 826 642 839
spec 3268 1022 3269
spec 3258 1 3270
spec 3249 642 3271
spec 3241 8 3272
mp 777 3273 845
+ 641 1021
= 3275 641
+ 676 1029
= 3277 676
+ 856 1116
= 3279 856
imp 3278 3280
imp 663 3281
+ 3188 1041
= 3283 8
+ 58 3188
+ 3285 1123
= 3286 702
imp 3284 3287
imp 663 3288
all 3289
+ 3201 1054
= 3291 8
+ 58 3201
+ 3293 1131
= 3294 241
imp 3292 3295
imp 707 3296
all 3297
all 3298
+ 3215 104
= 3300 8
+ 58 3215
+ 3302 737
= 3303 241
imp 3301 3304
imp 707 3305
all 3306
all 3307
all 3308
spec 753 641 766
spec 3309 1021 3310
spec 3299 54 3311
spec 3290 641 3312
spec 3282 20 3313
mp 663 3314 772
+ 640 1020
= 3316 640
+ 675 1028
= 3318 675
+ 914 1155
= 3320 914
imp 3319 3321
imp 663 3322
+ 3187 1040
= 3324 8
+ 58 3187
+ 3326 1162
= 3327 702
imp 3325 3328
imp 663 3329
all 3330
+ 3200 1053
= 3332 8
+ 58 3200
+ 3334 1170
= 3335 241
imp 3333 3336
imp 707 3337
all 3338
all 3339
+ 3214 104
= 3341 8
+ 58 3214
+ 3343 737
= 3344 241
imp 3342 3345
imp 707 3346
all 3347
all 3348
all 3349
spec 753 640 766
spec 3350 1020 3351
spec 3340 54 3352
spec 3331 640 3353
spec 3323 104 3354
mp 663 3355 772
+ 956 1190
= 3357 956
imp 663 3358
imp 663 3359
= 3357 702
imp 1607 3361
imp 663 3362
all 3363
= 3357 241
imp 1607 3365
imp 707 3366
all 3367
all 3368
+ 956 737
= 3370 241
imp 1618 3371
imp 707 3372
all 3373
all 3374
all 3375
spec 753 54 766
spec 3376 1 3377
spec 3369 54 3378
spec 3364 54 3379
spec 3360 119 3380
mp 663 3381 772
mp 663 3382 772
mp 3317 3356 3383
mp 3276 3315 3384
mp 3235 3274 3385
mp 3179 3233 3386
= 1 3176
= 2645 644
+ 992 678
= 2587 3390
= 1 0
+ 3390 0
= 2652 3393
imp 3392 3394
imp 3391 3395
= 2609 8
+ 2609 1
= 3398 11
imp 3392 3399
imp 3397 3400
all 3401
= 2630 8
+ 2630 20
= 3404 11
imp 211 3405
imp 3403 3406
all 3407
all 3408
spec 218 2645 375
spec 3409 1 3410
spec 3402 644 3411
spec 3396 3176 3412
= 2587 0
+ 54 2594
+ 54 2586
= 3416 0
+ 58 2658
+ 1394 3418
+ 1393 2658
= 3420 643
+ 1404 2666
= 3422 678
+ 58 2666
+ 1410 3424
= 3425 683
imp 3423 3426
imp 850 3427
+ 1418 2677
= 3429 8
+ 58 2677
+ 1424 3431
= 3432 702
imp 3430 3433
imp 850 3434
all 3435
+ 1433 2689
= 3437 8
+ 58 2689
+ 1439 3439
= 3440 241
imp 3438 3441
imp 869 3442
all 3443
all 3444
spec 2340 2658 2341
spec 3445 54 3446
spec 3436 643 3447
spec 3428 0 3448
mp 850 3449 905
+ 1392 2657
= 3451 642
+ 1403 2665
= 3453 677
+ 1472 2723
= 3455 783
imp 3454 3456
imp 777 3457
+ 1417 2676
= 3459 8
+ 1480 2730
= 3461 792
imp 3460 3462
imp 777 3463
all 3464
+ 1432 2688
= 3466 8
+ 1489 2738
= 3468 241
imp 3467 3469
imp 797 3470
all 3471
all 3472
spec 1506 2657 1507
spec 3473 1 3474
spec 3465 642 3475
spec 3458 8 3476
mp 777 3477 845
+ 1391 2656
= 3479 641
+ 1402 2664
= 3481 676
+ 1517 2765
= 3483 856
imp 3482 3484
imp 850 3485
+ 1416 2675
= 3487 8
+ 1525 2772
= 3489 702
imp 3488 3490
imp 850 3491
all 3492
+ 1431 2687
= 3494 8
+ 1534 2780
= 3496 241
imp 3495 3497
imp 869 3498
all 3499
all 3500
spec 1551 2656 1552
spec 3501 54 3502
spec 3493 641 3503
spec 3486 20 3504
mp 850 3505 905
+ 1562 2803
= 3507 914
imp 2219 3508
imp 850 3509
+ 1570 2808
= 3511 702
imp 2225 3512
imp 850 3513
all 3514
+ 1579 2814
= 3516 241
imp 2232 3517
imp 869 3518
all 3519
all 3520
spec 1596 648 1597
spec 3521 54 3522
spec 3515 640 3523
spec 3510 104 3524
mp 850 3525 905
mp 2217 3526 2279
mp 3480 3506 3527
mp 3452 3478 3528
mp 3421 3450 3529
= 2594 3418
= 2586 0
= 3416 1642
imp 3532 3533
imp 1640 3534
= 2608 0
+ 54 2608
= 3537 11
imp 3536 3538
imp 1646 3539
all 3540
spec 1658 2594 1659
spec 3541 1394 3542
spec 3535 3418 3543
mp 1638 3544 1717
+ 652 1398
+ 651 1397
= 3547 2658
+ 668 1407
= 3549 2666
+ 680 1411
= 3551 3424
imp 3550 3552
imp 663 3553
+ 691 1421
= 3555 8
+ 699 1425
= 3557 702
imp 3556 3558
imp 663 3559
all 3560
+ 712 1436
= 3562 8
+ 720 1440
= 3564 241
imp 3563 3565
imp 707 3566
all 3567
all 3568
spec 744 1397 767
spec 3569 54 3570
spec 3561 2658 3571
spec 3554 0 3572
mp 663 3573 772
+ 650 1396
= 3575 2657
+ 667 1406
= 3577 2665
+ 780 1473
= 3579 2723
imp 3578 3580
imp 777 3581
+ 690 1420
= 3583 8
+ 789 1481
= 3585 792
imp 3584 3586
imp 777 3587
all 3588
+ 711 1435
= 3590 8
+ 800 1490
= 3592 241
imp 3591 3593
imp 797 3594
all 3595
all 3596
spec 817 1396 840
spec 3597 1 3598
spec 3589 2657 3599
spec 3582 8 3600
mp 777 3601 845
+ 649 1395
= 3603 2656
+ 666 1405
= 3605 2664
+ 853 1518
= 3607 2765
imp 3606 3608
imp 850 3609
+ 689 1419
= 3611 8
+ 862 1526
= 3613 702
imp 3612 3614
imp 850 3615
all 3616
+ 710 1434
= 3618 8
+ 872 1535
= 3620 241
imp 3619 3621
imp 869 3622
all 3623
all 3624
spec 890 1395 900
spec 3625 54 3626
spec 3617 2656 3627
spec 3610 20 3628
mp 850 3629 905
+ 911 1563
= 3631 2803
imp 1154 3632
imp 850 3633
+ 920 1571
= 3635 702
imp 1161 3636
imp 850 3637
all 3638
+ 929 1580
= 3640 241
imp 1169 3641
imp 869 3642
all 3643
all 3644
spec 946 1020 947
spec 3645 54 3646
spec 3639 648 3647
spec 3634 104 3648
mp 850 3649 905
mp 1152 3650 1210
mp 3604 3630 3651
mp 3576 3602 3652
mp 3548 3574 3653
= 2593 652
= 2585 993
= 2586 996
imp 1641 3657
imp 3656 3658
= 2607 8
= 2608 11
imp 1647 3661
imp 3660 3662
all 3663
= 2628 8
+ 2628 20
= 3666 11
imp 211 3667
imp 3665 3668
all 3669
all 3670
spec 218 2593 375
spec 3671 212 3672
spec 3664 652 3673
spec 3659 1398 3674
= 2585 0
+ 652 3176
+ 680 3182
= 3678 680
imp 1033 3679
imp 663 3680
+ 699 3194
= 3682 702
imp 1045 3683
imp 663 3684
all 3685
+ 720 3207
= 3687 241
imp 1058 3688
imp 707 3689
all 3690
all 3691
spec 744 1023 767
spec 3692 54 3693
spec 3686 651 3694
spec 3681 0 3695
mp 663 3696 772
mp 1027 3697 1213
= 2585 996
imp 3392 3699
imp 994 3700
= 2607 11
imp 3392 3702
imp 1000 3703
all 3704
spec 1013 1 1014
spec 3705 652 3706
spec 3701 3176 3707
mp 991 3708 1386
= 1 1023
= 1 1665
imp 3392 3711
spec 227 1 1668
spec 3712 1023 3713
= 1 1022
= 1 224
imp 3392 3716
spec 1677 1 1678
spec 3717 1022 3718
= 1 1021
= 1 1674
imp 3392 3721
spec 1687 1 1688
spec 3722 1021 3723
= 1 1020
= 1 1684
imp 3392 3726
spec 1697 1 1698
spec 3727 1020 3728
= 1 1
= 1 1694
imp 3392 3731
spec 1707 1 1708
spec 3732 1 3733
refl 1
law 3735
mp 3730 3734 3736
mp 3725 3729 3737
mp 3720 3724 3738
mp 3715 3719 3739
mp 3710 3714 3740
mp 3388 3709 3741
subst 3676 3677 652 3698 3742
mp 3655 3675 3743
mp 1637 3744 2081
subst 3532 3546 3418 3654 3745
mp 3531 3545 3746
subst 3417 3419 644 3530 3747
spec 221 2594 375
subst 3414 3415 644 3748 3749
mp 3389 3413 3750
mp 3388 3751 3741
subst 2653 3177 644 3387 3752
subst 2653 644 2644 3175 3753
mp 2650 2651 3754
intro 3755
mp 2606 2648 3756
+ 2596 0
= 3758 2585
imp 3759 86
all 3760
imp 3761 86
+ 2611 0
= 3763 2607
imp 3764 86
all 3765
imp 3766 86
+ 2607 8
= 2617 3768
imp 3769 86
all 3770
imp 3771 86
imp 169 3772
imp 3767 3773
+ 2854 0
= 3775 2628
imp 3776 86
all 3777
imp 3778 86
+ 2856 0
+ 2628 8
= 3780 3781
imp 3782 86
all 3783
imp 3784 86
imp 100 3785
imp 3779 3786
all 3787
+ 505 728
+ 3789 0
= 3790 104
imp 3791 86
all 3792
imp 3793 86
+ 3789 20
+ 3795 0
= 3796 127
imp 3797 86
all 3798
imp 3799 86
imp 100 3800
imp 3794 3801
all 3802
all 3803
spec 136 2643 375
spec 3804 2593 3805
spec 3788 176 3806
spec 3774 212 3807
= 369 1
imp 3809 86
all 3810
imp 3811 86
= 541 580
imp 3813 86
all 3814
imp 3815 86
+ 425 0
= 3817 594
imp 3818 86
all 3819
imp 3820 86
+ 230 0
= 3822 8
imp 3823 86
all 3824
imp 3825 86
+ 594 8
= 3763 3827
imp 3828 86
all 3829
imp 3830 86
imp 3826 3831
imp 3821 3832
+ 232 0
= 3834 1006
imp 3835 86
all 3836
imp 3837 86
+ 2488 0
+ 1006 8
= 3839 3840
imp 3841 86
all 3842
imp 3843 86
imp 100 3844
imp 3838 3845
all 3846
+ 505 0
= 3848 104
imp 3849 86
all 3850
imp 3851 86
+ 505 20
+ 3853 0
= 3854 127
imp 3855 86
all 3856
imp 3857 86
imp 100 3858
imp 3852 3859
all 3860
all 3861
spec 136 212 375
spec 3862 120 3863
spec 3847 119 3864
spec 3833 1 3865
= 212 120
= 3817 8
imp 3868 86
all 3869
imp 3870 86
imp 1641 3871
spec 102 212 375
spec 3872 120 3873
= 0 580
refl 120
law 3876
subst 3875 120 212 375 3877
mp 3867 3874 3878
mp 3816 3866 3879
imp 2287 3826
spec 102 119 375
spec 3881 1 3882
mp 377 3883 375
mp 3812 3880 3884
mp 3762 3808 3885
mp 2581 3886 375
mp 2602 3757 3887
mp 2592 2595 3888
intro 3889
mp 2582 2584 3890
mp 545 2577 3891
intro 3892
mp 379 375 3893
= 369 8
imp 3895 86
all 3896
imp 3897 86
imp 3898 86
imp 3826 86
imp 3900 442
spec 204 119 375
spec 3901 0 3902
+ 2596 231
+ 3904 8
s 3905
+ 3906 0
= 3907 3905
imp 3908 86
all 3909
imp 3910 86
+ 2643 119
+ 3912 0
spec 164 3913 375
+ 580 258
+ 3915 280
+ 3916 231
+ 3917 0
= 3918 3905
imp 3919 86
all 3920
imp 3921 86
= 3907 3917
imp 3923 86
all 3924
imp 3925 86
+ 2611 230
+ 3927 20
s 3928
+ 3929 0
+ 594 260
+ 3931 258
+ 3932 230
= 3930 3933
imp 3934 86
all 3935
imp 3936 86
+ 3933 0
= 3938 8
imp 3939 86
all 3940
imp 3941 86
= 3930 8
imp 3943 86
all 3944
imp 3945 86
imp 3942 3946
imp 3937 3947
+ 2854 460
+ 3949 104
s 3950
+ 3951 0
= 3952 20
imp 3953 86
all 3954
imp 3955 86
= 3952 8
imp 3957 86
all 3958
imp 3959 86
imp 100 3960
imp 3956 3961
all 3962
+ 120 280
+ 3964 151
+ 3965 119
s 3913
spec 117 3967 375
spec 3963 3966 3968
spec 3948 3913 3969
+ 3967 54
= 3971 3966
spec 3924 54 375
+ 3906 54
= 3974 0
s 54
* 3976 119
+ 3977 3976
+ 638 3978
+ 637 3979
+ 636 3980
+ 58 3981
= 0 3917
= 3917 0
+ 639 3976
+ 638 3985
+ 637 3986
+ 636 3987
+ 58 3988
+ 3989 1019
+ 3988 651
= 3991 3981
+ 664 3976
+ 639 3993
+ 638 3994
+ 223 3995
+ 3996 668
* 3976 231
+ 3998 3976
+ 639 3999
+ 638 4000
+ 223 4001
= 3997 4002
+ 58 3996
+ 4004 1034
+ 58 4002
= 4005 4006
imp 4003 4007
imp 663 4008
+ 687 3976
+ 664 4010
+ 639 4011
+ 647 4012
+ 4013 691
= 4014 8
+ 58 4013
+ 4016 1046
= 4017 702
imp 4015 4018
imp 663 4019
all 4020
+ 708 3976
+ 687 4022
+ 664 4023
+ 653 4024
+ 4025 712
= 4026 8
+ 58 4025
+ 4028 1059
= 4029 241
imp 4027 4030
imp 707 4031
all 4032
all 4033
+ 729 3976
+ 708 4035
+ 687 4036
+ 669 4037
+ 4038 104
= 4039 8
+ 58 4038
+ 4041 737
= 4042 241
imp 4040 4043
imp 707 4044
all 4045
all 4046
all 4047
spec 753 3988 766
spec 4048 651 4049
spec 4034 54 4050
spec 4021 3981 4051
spec 4009 0 4052
mp 663 4053 772
+ 3987 650
= 4055 3980
+ 3995 667
= 4057 4001
+ 51 3995
+ 4059 780
+ 51 4001
= 4060 4061
imp 4058 4062
imp 777 4063
+ 4012 690
= 4065 8
+ 51 4012
+ 4067 789
= 4068 792
imp 4066 4069
imp 777 4070
all 4071
+ 4024 711
= 4073 8
+ 51 4024
+ 4075 800
= 4076 241
imp 4074 4077
imp 797 4078
all 4079
all 4080
+ 4037 104
= 4082 8
+ 51 4037
+ 4084 737
= 4085 241
imp 4083 4086
imp 797 4087
all 4088
all 4089
all 4090
spec 826 3987 839
spec 4091 650 4092
spec 4081 1 4093
spec 4072 3980 4094
spec 4064 8 4095
mp 777 4096 845
+ 3986 649
= 4098 3979
+ 3994 666
= 4100 4000
+ 58 3994
+ 4102 853
+ 58 4000
= 4103 4104
imp 4101 4105
imp 663 4106
+ 4011 689
= 4108 8
+ 58 4011
+ 4110 862
= 4111 702
imp 4109 4112
imp 663 4113
all 4114
+ 4023 710
= 4116 8
+ 58 4023
+ 4118 872
= 4119 241
imp 4117 4120
imp 707 4121
all 4122
all 4123
+ 4036 104
= 4125 8
+ 58 4036
+ 4127 737
= 4128 241
imp 4126 4129
imp 707 4130
all 4131
all 4132
all 4133
spec 753 3986 766
spec 4134 649 4135
spec 4124 54 4136
spec 4115 3979 4137
spec 4107 20 4138
mp 663 4139 772
+ 3985 648
= 4141 3978
+ 3993 665
= 4143 3999
+ 58 3993
+ 4145 911
+ 58 3999
= 4146 4147
imp 4144 4148
imp 663 4149
+ 4010 688
= 4151 8
+ 58 4010
+ 4153 920
= 4154 702
imp 4152 4155
imp 663 4156
all 4157
+ 4022 709
= 4159 8
+ 58 4022
+ 4161 929
= 4162 241
imp 4160 4163
imp 707 4164
all 4165
all 4166
+ 4035 104
= 4168 8
+ 58 4035
+ 4170 737
= 4171 241
imp 4169 4172
imp 707 4173
all 4174
all 4175
all 4176
spec 753 3985 766
spec 4177 648 4178
spec 4167 54 4179
spec 4158 3978 4180
spec 4150 104 4181
mp 663 4182 772
+ 3976 1
= 4184 3976
+ 54 54
= 4186 3976
+ 58 3976
+ 4188 953
* 3976 0
+ 4190 3976
= 4189 4191
imp 4185 4192
imp 4187 4193
= 4184 8
+ 4190 8
= 4189 4196
imp 4195 4197
imp 4187 4198
all 4199
= 4186 20
= 4189 241
imp 4195 4202
imp 4201 4203
all 4204
all 4205
+ 3976 104
= 4207 8
+ 4188 883
= 4209 241
imp 4208 4210
imp 4201 4211
all 4212
all 4213
all 4214
+ 745 883
= 4216 241
imp 235 4217
imp 4201 4218
all 4219
all 4220
all 4221
all 4222
spec 764 54 765
spec 4223 3976 4224
spec 4215 1 4225
spec 4206 3976 4226
spec 4200 3976 4227
spec 4194 119 4228
= 4186 0
s 662
= 4231 176
refl 4231
law 4233
subst 4232 662 54 772 4234
addS 54 1
law 4236
subst 4230 4231 3976 4235 4237
mp 4187 4229 4238
spec 3 3976 375
mp 4185 4239 4240
mp 4142 4183 4241
mp 4099 4140 4242
mp 4056 4097 4243
mp 3992 4054 4244
= 3965 3989
+ 992 3996
= 3916 4247
+ 4247 0
= 3917 4249
imp 2287 4250
imp 4248 4251
= 3932 8
= 3933 11
imp 2293 4254
imp 4253 4255
all 4256
s 230
+ 1006 4258
+ 4259 260
= 4260 8
+ 4260 20
= 4262 11
imp 211 4263
imp 4261 4264
all 4265
all 4266
spec 218 3965 375
spec 4267 119 4268
spec 4257 3989 4269
spec 4252 1019 4270
= 3916 0
+ 223 641
+ 636 4273
+ 58 4274
+ 637 1391
+ 636 4276
+ 51 4277
+ 4275 4278
+ 4274 4277
= 4280 3988
+ 647 676
+ 223 4282
+ 638 1402
+ 223 4284
+ 4283 4285
= 4286 3996
+ 58 4283
+ 51 4285
+ 4288 4289
= 4290 4004
imp 4287 4291
imp 663 4292
+ 653 3188
+ 647 4294
+ 639 1416
+ 647 4296
+ 4295 4297
= 4298 8
+ 58 4295
+ 51 4297
+ 4300 4301
= 4302 702
imp 4299 4303
imp 663 4304
all 4305
+ 669 3201
+ 653 4307
+ 664 1431
+ 653 4309
+ 4308 4310
= 4311 8
+ 58 4308
+ 51 4310
+ 4313 4314
= 4315 241
imp 4312 4316
imp 707 4317
all 4318
all 4319
+ 692 3215
+ 669 4321
+ 4322 104
= 4323 8
+ 58 4322
+ 4325 737
= 4326 241
imp 4324 4327
imp 707 4328
all 4329
all 4330
all 4331
spec 753 4274 766
spec 4332 4277 4333
spec 4320 54 4334
spec 4306 3988 4335
spec 4293 0 4336
mp 663 4337 772
+ 4273 4276
= 4339 3987
+ 4282 4284
= 4341 3995
+ 51 4282
+ 51 4284
+ 4343 4344
= 4345 4059
imp 4342 4346
imp 777 4347
+ 4294 4296
= 4349 8
+ 51 4294
+ 51 4296
+ 4351 4352
= 4353 792
imp 4350 4354
imp 777 4355
all 4356
+ 4307 4309
= 4358 8
+ 51 4307
+ 51 4309
+ 4360 4361
= 4362 241
imp 4359 4363
imp 797 4364
all 4365
all 4366
+ 4321 104
= 4368 8
+ 51 4321
+ 4370 737
= 4371 241
imp 4369 4372
imp 797 4373
all 4374
all 4375
all 4376
spec 826 4273 839
spec 4377 4276 4378
spec 4367 1 4379
spec 4357 3987 4380
spec 4348 8 4381
mp 777 4382 845
+ 641 1391
= 4384 3986
+ 676 1402
= 4386 3994
+ 51 676
+ 58 1402
+ 4388 4389
= 4390 4102
imp 4387 4391
imp 850 4392
+ 3188 1416
= 4394 8
+ 51 3188
+ 58 1416
+ 4396 4397
= 4398 702
imp 4395 4399
imp 850 4400
all 4401
+ 3201 1431
= 4403 8
+ 51 3201
+ 58 1431
+ 4405 4406
= 4407 241
imp 4404 4408
imp 869 4409
all 4410
all 4411
+ 51 3215
+ 4413 883
= 4414 241
imp 3301 4415
imp 869 4416
all 4417
all 4418
all 4419
spec 898 641 899
spec 4420 1391 4421
spec 4412 54 4422
spec 4402 3986 4423
spec 4393 20 4424
mp 850 4425 905
+ 640 654
= 4427 3985
+ 675 670
= 4429 3993
+ 914 1562
= 4431 4145
imp 4430 4432
imp 663 4433
+ 3187 693
= 4435 8
+ 3326 1570
= 4437 702
imp 4436 4438
imp 663 4439
all 4440
+ 3200 714
= 4442 8
+ 3334 1579
= 4444 241
imp 4443 4445
imp 707 4446
all 4447
all 4448
spec 3350 654 3351
spec 4449 54 4450
spec 4441 3985 4451
spec 4434 104 4452
mp 663 4453 772
+ 956 954
= 4455 4188
imp 4187 4456
imp 663 4457
= 4186 8
= 4455 702
imp 4459 4460
imp 663 4461
all 4462
= 4455 241
imp 4459 4464
imp 707 4465
all 4466
all 4467
spec 3376 54 3377
spec 4468 54 4469
spec 4463 3976 4470
spec 4458 119 4471
mp 663 4472 772
mp 4187 4473 4238
mp 4428 4454 4474
mp 4385 4426 4475
mp 4340 4383 4476
mp 4281 4338 4477
= 151 4278
= 3964 4275
+ 992 4283
= 3915 4481
= 280 0
+ 4481 0
= 3916 4484
imp 4483 4485
imp 4482 4486
= 3931 8
= 258 0
= 3932 11
imp 4489 4490
imp 4488 4491
all 4492
= 4259 8
+ 4259 20
= 4495 11
imp 211 4496
imp 4494 4497
all 4498
all 4499
spec 218 3964 375
spec 4500 151 4501
spec 4493 4275 4502
spec 4487 4278 4503
= 3915 0
+ 223 655
+ 636 4506
+ 51 4507
+ 652 4508
+ 651 4507
= 4510 4274
+ 647 671
+ 223 4512
+ 668 4513
= 4514 4283
+ 51 4513
+ 680 4516
= 4517 4288
imp 4515 4518
imp 663 4519
+ 653 694
+ 647 4521
+ 691 4522
= 4523 8
+ 51 4522
+ 699 4525
= 4526 702
imp 4524 4527
imp 663 4528
all 4529
+ 669 715
+ 653 4531
+ 712 4532
= 4533 8
+ 51 4532
+ 720 4535
= 4536 241
imp 4534 4537
imp 707 4538
all 4539
all 4540
spec 744 4507 767
spec 4541 54 4542
spec 4530 4274 4543
spec 4520 0 4544
mp 663 4545 772
+ 650 4506
= 4547 4273
+ 667 4512
= 4549 4282
+ 51 4512
+ 780 4551
= 4552 4343
imp 4550 4553
imp 777 4554
+ 690 4521
= 4556 8
+ 51 4521
+ 789 4558
= 4559 792
imp 4557 4560
imp 777 4561
all 4562
+ 711 4531
= 4564 8
+ 51 4531
+ 800 4566
= 4567 241
imp 4565 4568
imp 797 4569
all 4570
all 4571
spec 817 4506 840
spec 4572 1 4573
spec 4563 4273 4574
spec 4555 8 4575
mp 777 4576 845
+ 51 671
+ 853 4578
= 4579 4388
imp 852 4580
imp 777 4581
+ 51 694
+ 862 4583
= 4584 792
imp 861 4585
imp 777 4586
all 4587
+ 51 715
+ 872 4589
= 4590 241
imp 871 4591
imp 797 4592
all 4593
all 4594
spec 1144 655 1145
spec 4595 1 4596
spec 4588 641 4597
spec 4582 20 4598
mp 777 4599 845
mp 848 4600 986
mp 4548 4577 4601
mp 4511 4546 4602
= 280 4508
= 3915 996
imp 4489 4605
imp 994 4606
= 260 0
= 3931 11
imp 4608 4609
imp 1000 4610
all 4611
spec 1013 280 1014
spec 4612 652 4613
spec 4607 4508 4614
mp 991 4615 1386
+ 54 119
= 4617 0
+ 1394 1721
+ 1393 1720
= 4620 4507
+ 1404 1729
= 4622 4513
+ 1410 1734
= 4624 4516
imp 4623 4625
imp 777 4626
+ 1418 1741
= 4628 8
+ 1424 1746
= 4630 792
imp 4629 4631
imp 777 4632
all 4633
+ 1433 1754
= 4635 8
+ 1439 1759
= 4637 241
imp 4636 4638
imp 797 4639
all 4640
all 4641
spec 1461 1720 1462
spec 4642 1 4643
spec 4634 4507 4644
spec 4627 0 4645
mp 777 4646 845
+ 1392 1719
= 4648 4506
+ 1403 1728
= 4650 4512
+ 1472 1791
= 4652 4551
imp 4651 4653
imp 777 4654
+ 1417 1740
= 4656 8
+ 1480 1799
= 4658 792
imp 4657 4659
imp 777 4660
all 4661
+ 1432 1753
= 4663 8
+ 1489 1808
= 4665 241
imp 4664 4666
imp 797 4667
all 4668
all 4669
spec 1506 1719 1507
spec 4670 1 4671
spec 4662 4506 4672
spec 4655 8 4673
mp 777 4674 845
+ 1517 1836
= 4676 4578
imp 1516 4677
imp 777 4678
+ 1525 1844
= 4680 792
imp 1524 4681
imp 777 4682
all 4683
+ 1534 1853
= 4685 241
imp 1533 4686
imp 797 4687
all 4688
all 4689
spec 3121 1395 3122
spec 4690 1 4691
spec 4684 655 4692
spec 4679 20 4693
mp 777 4694 845
mp 1514 4695 1633
mp 4649 4675 4696
mp 4621 4647 4697
= 4617 1642
imp 1957 4699
imp 1640 4700
= 754 11
imp 2287 4702
imp 1646 4703
all 4704
spec 1658 104 1659
spec 4705 1394 4706
spec 4701 1721 4707
mp 1638 4708 1717
mp 1948 4709 2028
subst 4618 4619 4508 4698 4710
spec 221 104 375
subst 4489 1617 4508 4711 4712
mp 4604 4616 4713
subst 4505 4509 4275 4603 4714
mp 4480 4504 4715
= 1617 0
+ 1394 1724
+ 1393 1723
= 4719 4277
+ 1404 1731
= 4721 4285
+ 1410 1735
= 4723 4289
imp 4722 4724
imp 777 4725
+ 1418 1743
= 4727 8
+ 1424 1747
= 4729 792
imp 4728 4730
imp 777 4731
all 4732
+ 1433 1756
= 4734 8
+ 1439 1760
= 4736 241
imp 4735 4737
imp 797 4738
all 4739
all 4740
spec 1461 1723 1462
spec 4741 1 4742
spec 4733 4277 4743
spec 4726 0 4744
mp 777 4745 845
+ 1392 1722
= 4747 4276
+ 1403 1730
= 4749 4284
+ 1472 1792
= 4751 4344
imp 4750 4752
imp 777 4753
+ 1417 1742
= 4755 8
+ 1480 1800
= 4757 792
imp 4756 4758
imp 777 4759
all 4760
+ 1432 1755
= 4762 8
+ 1489 1809
= 4764 241
imp 4763 4765
imp 797 4766
all 4767
all 4768
spec 1506 1722 1507
spec 4769 1 4770
spec 4761 4276 4771
spec 4754 8 4772
mp 777 4773 845
+ 1517 1837
= 4775 4389
imp 3095 4776
imp 850 4777
+ 1525 1845
= 4779 702
imp 3101 4780
imp 850 4781
all 4782
+ 1534 1854
= 4784 241
imp 3108 4785
imp 869 4786
all 4787
all 4788
spec 1551 1021 1552
spec 4789 54 4790
spec 4783 1391 4791
spec 4778 20 4792
mp 850 4793 905
mp 3093 4794 3156
mp 4748 4774 4795
mp 4720 4746 4796
= 1617 1642
imp 1951 4798
imp 1640 4799
= 4617 11
imp 1957 4801
imp 1646 4802
all 4803
spec 1658 20 1659
spec 4804 1394 4805
spec 4800 1724 4806
mp 1638 4807 1717
mp 1947 4808 2079
subst 4717 4718 4278 4797 4809
spec 221 20 375
subst 4483 1653 4278 4810 4811
mp 4479 4716 4812
subst 4272 4279 3989 4478 4813
mp 4246 4271 4814
mp 1216 4815 1312
subst 3984 3990 3982 4245 4816
refl 3966
law 4818
subst 3983 3966 3982 4817 4819
+ 3977 54
+ 638 4821
+ 637 4822
+ 636 4823
+ 58 4824
+ 4825 1394
+ 4824 1393
= 4827 3981
+ 3998 54
+ 639 4829
+ 638 4830
+ 223 4831
+ 4832 1404
= 4833 4002
+ 58 4832
+ 4835 1410
= 4836 4006
imp 4834 4837
imp 663 4838
* 3976 230
+ 4840 54
+ 664 4841
+ 639 4842
+ 647 4843
+ 4844 1418
= 4845 8
+ 58 4844
+ 4847 1424
= 4848 702
imp 4846 4849
imp 663 4850
all 4851
* 3976 460
+ 4853 54
+ 687 4854
+ 664 4855
+ 653 4856
+ 4857 1433
= 4858 8
+ 58 4857
+ 4860 1439
= 4861 241
imp 4859 4862
imp 707 4863
all 4864
all 4865
* 3976 728
+ 4867 54
+ 708 4868
+ 687 4869
+ 669 4870
+ 4871 104
= 4872 8
+ 58 4871
+ 4874 737
= 4875 241
imp 4873 4876
imp 707 4877
all 4878
all 4879
all 4880
spec 753 4824 766
spec 4881 1393 4882
spec 4866 54 4883
spec 4852 3981 4884
spec 4839 0 4885
mp 663 4886 772
+ 4823 1392
= 4888 3980
+ 4831 1403
= 4890 4001
+ 51 4831
+ 4892 1472
= 4893 4061
imp 4891 4894
imp 777 4895
+ 4843 1417
= 4897 8
+ 51 4843
+ 4899 1480
= 4900 792
imp 4898 4901
imp 777 4902
all 4903
+ 4856 1432
= 4905 8
+ 51 4856
+ 4907 1489
= 4908 241
imp 4906 4909
imp 797 4910
all 4911
all 4912
+ 4870 104
= 4914 8
+ 51 4870
+ 4916 737
= 4917 241
imp 4915 4918
imp 797 4919
all 4920
all 4921
all 4922
spec 826 4823 839
spec 4923 1392 4924
spec 4913 1 4925
spec 4904 3980 4926
spec 4896 8 4927
mp 777 4928 845
+ 4822 1391
= 4930 3979
+ 4830 1402
= 4932 4000
+ 58 4830
+ 4934 1517
= 4935 4104
imp 4933 4936
imp 663 4937
+ 4842 1416
= 4939 8
+ 58 4842
+ 4941 1525
= 4942 702
imp 4940 4943
imp 663 4944
all 4945
+ 4855 1431
= 4947 8
+ 58 4855
+ 4949 1534
= 4950 241
imp 4948 4951
imp 707 4952
all 4953
all 4954
+ 4869 104
= 4956 8
+ 58 4869
+ 4958 737
= 4959 241
imp 4957 4960
imp 707 4961
all 4962
all 4963
all 4964
spec 753 4822 766
spec 4965 1391 4966
spec 4955 54 4967
spec 4946 3979 4968
spec 4938 20 4969
mp 663 4970 772
+ 4821 654
= 4972 3978
+ 4829 670
= 4974 3999
+ 58 4829
+ 4976 1562
= 4977 4147
imp 4975 4978
imp 663 4979
+ 4841 693
= 4981 8
+ 58 4841
+ 4983 1570
= 4984 702
imp 4982 4985
imp 663 4986
all 4987
+ 4854 714
= 4989 8
+ 58 4854
+ 4991 1579
= 4992 241
imp 4990 4993
imp 707 4994
all 4995
all 4996
+ 4868 104
= 4998 8
+ 58 4868
+ 5000 737
= 5001 241
imp 4999 5002
imp 707 5003
all 5004
all 5005
all 5006
spec 753 4821 766
spec 5007 654 5008
spec 4997 54 5009
spec 4988 3978 5010
spec 4980 104 5011
mp 663 5012 772
+ 4190 54
+ 5014 954
= 5015 4191
imp 4187 5016
imp 4185 5017
= 5015 4196
imp 4459 5019
imp 4185 5020
all 5021
= 4184 20
= 5015 241
imp 4459 5024
imp 5023 5025
all 5026
all 5027
+ 5014 737
= 5029 241
imp 1618 5030
imp 5023 5031
all 5032
all 5033
all 5034
+ 4190 119
+ 5036 737
= 5037 241
imp 235 5038
imp 5023 5039
all 5040
all 5041
all 5042
all 5043
+ 3976 231
= 5045 20
+ 5036 239
= 5047 241
imp 235 5048
imp 5046 5049
all 5050
all 5051
all 5052
all 5053
all 5054
spec 250 3976 375
spec 5055 1 5056
spec 5044 54 5057
spec 5035 54 5058
spec 5028 3976 5059
spec 5022 3976 5060
spec 5018 119 5061
mp 4185 5062 4240
mp 4187 5063 4238
mp 4973 5013 5064
mp 4931 4971 5065
mp 4889 4929 5066
mp 4828 4887 5067
= 3967 4825
+ 992 4832
= 3906 5070
+ 5070 0
= 3974 5072
imp 1664 5073
imp 5071 5074
= 3929 8
+ 3929 54
= 5077 11
imp 1664 5078
imp 5076 5079
all 5080
= 3951 8
+ 3951 20
= 5083 11
imp 211 5084
imp 5082 5085
all 5086
all 5087
spec 218 3967 375
spec 5088 54 5089
spec 5081 4825 5090
spec 5075 1394 5091
= 3906 0
+ 54 3913
+ 54 3905
= 5095 0
+ 3977 1
+ 638 5097
+ 637 5098
+ 636 5099
+ 58 5100
+ 1394 5101
+ 1393 5100
= 5103 4824
+ 3998 1
+ 639 5105
+ 638 5106
+ 223 5107
+ 1404 5108
= 5109 4832
+ 58 5108
+ 1410 5111
= 5112 4835
imp 5110 5113
imp 850 5114
+ 4840 1
+ 664 5116
+ 639 5117
+ 647 5118
+ 1418 5119
= 5120 8
+ 58 5119
+ 1424 5122
= 5123 702
imp 5121 5124
imp 850 5125
all 5126
+ 4853 1
+ 687 5128
+ 664 5129
+ 653 5130
+ 1433 5131
= 5132 8
+ 58 5131
+ 1439 5134
= 5135 241
imp 5133 5136
imp 869 5137
all 5138
all 5139
spec 2340 5100 2341
spec 5140 54 5141
spec 5127 4824 5142
spec 5115 0 5143
mp 850 5144 905
+ 1392 5099
= 5146 4823
+ 1403 5107
= 5148 4831
+ 51 5107
+ 1472 5150
= 5151 4892
imp 5149 5152
imp 777 5153
+ 1417 5118
= 5155 8
+ 51 5118
+ 1480 5157
= 5158 792
imp 5156 5159
imp 777 5160
all 5161
+ 1432 5130
= 5163 8
+ 51 5130
+ 1489 5165
= 5166 241
imp 5164 5167
imp 797 5168
all 5169
all 5170
spec 1506 5099 1507
spec 5171 1 5172
spec 5162 4823 5173
spec 5154 8 5174
mp 777 5175 845
+ 1391 5098
= 5177 4822
+ 1402 5106
= 5179 4830
+ 58 5106
+ 1517 5181
= 5182 4934
imp 5180 5183
imp 850 5184
+ 1416 5117
= 5186 8
+ 58 5117
+ 1525 5188
= 5189 702
imp 5187 5190
imp 850 5191
all 5192
+ 1431 5129
= 5194 8
+ 58 5129
+ 1534 5196
= 5197 241
imp 5195 5198
imp 869 5199
all 5200
all 5201
spec 1551 5098 1552
spec 5202 54 5203
spec 5193 4822 5204
spec 5185 20 5205
mp 850 5206 905
+ 654 5097
= 5208 4821
+ 670 5105
= 5210 4829
+ 58 5105
+ 1562 5212
= 5213 4976
imp 5211 5214
imp 850 5215
+ 693 5116
= 5217 8
+ 58 5116
+ 1570 5219
= 5220 702
imp 5218 5221
imp 850 5222
all 5223
+ 714 5128
= 5225 8
+ 58 5128
+ 1579 5227
= 5228 241
imp 5226 5229
imp 869 5230
all 5231
all 5232
spec 1596 5097 1597
spec 5233 54 5234
spec 5224 4821 5235
spec 5216 104 5236
mp 850 5237 905
+ 1 3976
= 5239 3976
+ 4190 1
+ 954 5241
= 5242 5014
imp 663 5243
imp 5240 5244
= 5242 4196
imp 1607 5246
imp 5240 5247
all 5248
= 5239 20
= 5242 241
imp 1607 5251
imp 5250 5252
all 5253
all 5254
+ 4190 104
+ 954 5256
= 5257 241
imp 1618 5258
imp 5250 5259
all 5260
all 5261
all 5262
+ 818 5256
= 5264 241
imp 235 5265
imp 5250 5266
all 5267
all 5268
all 5269
all 5270
spec 837 3976 838
spec 5271 54 5272
spec 5263 1 5273
spec 5255 3976 5274
spec 5249 54 5275
spec 5245 119 5276
spec 6 3976 375
mp 5240 5277 5278
mp 663 5279 772
mp 5209 5238 5280
mp 5178 5207 5281
mp 5147 5176 5282
mp 5104 5145 5283
= 3913 5101
= 3905 0
= 5095 1642
imp 5286 5287
imp 1640 5288
= 3928 0
+ 54 3928
= 5291 11
imp 5290 5292
imp 1646 5293
all 5294
spec 1658 3913 1659
spec 5295 1394 5296
spec 5289 5101 5297
mp 1638 5298 1717
+ 51 5100
+ 5300 1024
+ 5100 1023
= 5302 5100
+ 5108 1031
= 5304 5108
+ 51 5108
+ 5306 1035
= 5307 5111
imp 5305 5308
imp 850 5309
+ 5119 1043
= 5311 8
+ 51 5119
+ 5313 1047
= 5314 702
imp 5312 5315
imp 850 5316
all 5317
+ 5131 1056
= 5319 8
+ 51 5131
+ 5321 1060
= 5322 241
imp 5320 5323
imp 869 5324
all 5325
all 5326
+ 4867 1
+ 708 5328
+ 687 5329
+ 669 5330
+ 5331 104
= 5332 8
+ 51 5331
+ 5334 883
= 5335 241
imp 5333 5336
imp 869 5337
all 5338
all 5339
all 5340
spec 898 5100 899
spec 5341 1023 5342
spec 5327 54 5343
spec 5318 5100 5344
spec 5310 0 5345
mp 850 5346 905
+ 5099 1022
= 5348 5099
+ 5107 1030
= 5350 5107
+ 5150 1085
= 5352 5150
imp 5351 5353
imp 777 5354
+ 5118 1042
= 5356 8
+ 5157 1092
= 5358 792
imp 5357 5359
imp 777 5360
all 5361
+ 5130 1055
= 5363 8
+ 5165 1100
= 5365 241
imp 5364 5366
imp 797 5367
all 5368
all 5369
+ 5330 104
= 5371 8
+ 51 5330
+ 5373 737
= 5374 241
imp 5372 5375
imp 797 5376
all 5377
all 5378
all 5379
spec 826 5099 839
spec 5380 1022 5381
spec 5370 1 5382
spec 5362 5099 5383
spec 5355 8 5384
mp 777 5385 845
+ 5098 1021
= 5387 5098
+ 5106 1029
= 5389 5106
+ 5181 1116
= 5391 5181
imp 5390 5392
imp 663 5393
+ 5117 1041
= 5395 8
+ 5188 1123
= 5397 702
imp 5396 5398
imp 663 5399
all 5400
+ 5129 1054
= 5402 8
+ 5196 1131
= 5404 241
imp 5403 5405
imp 707 5406
all 5407
all 5408
+ 5329 104
= 5410 8
+ 58 5329
+ 5412 737
= 5413 241
imp 5411 5414
imp 707 5415
all 5416
all 5417
all 5418
spec 753 5098 766
spec 5419 1021 5420
spec 5409 54 5421
spec 5401 5098 5422
spec 5394 20 5423
mp 663 5424 772
+ 5097 1020
= 5426 5097
+ 5105 1028
= 5428 5105
+ 5212 1155
= 5430 5212
imp 5429 5431
imp 663 5432
+ 5116 1040
= 5434 8
+ 5219 1162
= 5436 702
imp 5435 5437
imp 663 5438
all 5439
+ 5128 1053
= 5441 8
+ 5227 1170
= 5443 241
imp 5442 5444
imp 707 5445
all 5446
all 5447
+ 5328 104
= 5449 8
+ 58 5328
+ 5451 737
= 5452 241
imp 5450 5453
imp 707 5454
all 5455
all 5456
all 5457
spec 753 5097 766
spec 5458 1020 5459
spec 5448 54 5460
spec 5440 5097 5461
spec 5433 104 5462
mp 663 5463 772
+ 5241 1190
= 5465 5241
imp 777 5466
imp 4185 5467
= 5465 4196
imp 1195 5469
imp 4185 5470
all 5471
= 5465 241
imp 1195 5473
imp 5023 5474
all 5475
all 5476
+ 5241 737
= 5478 241
imp 971 5479
imp 5023 5480
all 5481
all 5482
all 5483
spec 5044 1 5057
spec 5484 1 5485
spec 5477 3976 5486
spec 5472 1 5487
spec 5468 119 5488
mp 4185 5489 4240
mp 777 5490 845
mp 5427 5464 5491
mp 5388 5425 5492
mp 5349 5386 5493
mp 5303 5347 5494
= 3912 5300
+ 636 5108
= 3904 5497
+ 5497 0
= 3905 5499
imp 96 5500
imp 5498 5501
= 3927 8
= 3928 11
imp 211 5504
imp 5503 5505
all 5506
= 3949 8
+ 3949 20
= 5509 11
imp 211 5510
imp 5508 5511
all 5512
all 5513
spec 218 3912 375
spec 5514 0 5515
spec 5507 5300 5516
spec 5502 1024 5517
= 3904 0
+ 2659 1019
+ 2658 651
= 5521 5100
+ 2666 668
= 5523 5108
+ 2669 1034
= 5525 5306
imp 5524 5526
imp 777 5527
+ 2677 691
= 5529 8
+ 2680 1046
= 5531 792
imp 5530 5532
imp 777 5533
all 5534
+ 2689 712
= 5536 8
+ 2692 1059
= 5538 241
imp 5537 5539
imp 797 5540
all 5541
all 5542
+ 2705 737
= 5544 241
imp 2704 5545
imp 797 5546
all 5547
all 5548
all 5549
spec 826 2658 839
spec 5550 651 5551
spec 5543 1 5552
spec 5535 5100 5553
spec 5528 0 5554
mp 777 5555 845
+ 2657 650
= 5557 5099
+ 2665 667
= 5559 5107
+ 2723 780
= 5561 5150
imp 5560 5562
imp 777 5563
+ 2676 690
= 5565 8
+ 2730 789
= 5567 792
imp 5566 5568
imp 777 5569
all 5570
+ 2688 711
= 5572 8
+ 2738 800
= 5574 241
imp 5573 5575
imp 797 5576
all 5577
all 5578
spec 2754 650 2755
spec 5579 1 5580
spec 5571 5099 5581
spec 5564 8 5582
mp 777 5583 845
+ 2656 649
= 5585 5098
+ 2664 666
= 5587 5106
+ 2765 853
= 5589 5181
imp 5588 5590
imp 663 5591
+ 2675 689
= 5593 8
+ 2772 862
= 5595 702
imp 5594 5596
imp 663 5597
all 5598
+ 2687 710
= 5600 8
+ 2780 872
= 5602 241
imp 5601 5603
imp 707 5604
all 5605
all 5606
spec 2796 649 2797
spec 5607 54 5608
spec 5599 5098 5609
spec 5592 20 5610
mp 663 5611 772
+ 648 648
= 5613 5097
+ 665 665
= 5615 5105
+ 2803 911
= 5617 5212
imp 5616 5618
imp 663 5619
+ 688 688
= 5621 8
+ 2808 920
= 5623 702
imp 5622 5624
imp 663 5625
all 5626
+ 709 709
= 5628 8
+ 2814 929
= 5630 241
imp 5629 5631
imp 707 5632
all 5633
all 5634
spec 2828 648 2829
spec 5635 54 5636
spec 5627 5097 5637
spec 5620 104 5638
mp 663 5639 772
+ 953 953
= 5641 5241
imp 777 5642
imp 4187 5643
= 5641 4196
imp 1195 5645
imp 4187 5646
all 5647
= 5641 241
imp 1195 5649
imp 4201 5650
all 5651
all 5652
+ 953 883
= 5654 241
imp 971 5655
imp 4201 5656
all 5657
all 5658
all 5659
spec 4223 1 4224
spec 5660 1 5661
spec 5653 3976 5662
spec 5648 1 5663
spec 5644 119 5664
mp 4187 5665 4238
mp 777 5666 845
mp 5614 5640 5667
mp 5586 5612 5668
mp 5558 5584 5669
mp 5522 5556 5670
= 3904 2844
imp 2287 5672
imp 2842 5673
= 3927 11
imp 2293 5675
imp 2848 5676
all 5677
spec 2861 119 2862
spec 5678 2659 5679
spec 5674 1019 5680
mp 2840 5681 3031
mp 1216 5682 1312
subst 5519 5520 5300 5671 5683
mp 5496 5518 5684
mp 1215 5685 1384
subst 5286 5301 5101 5495 5686
mp 5285 5299 5687
subst 5096 5102 4825 5284 5688
spec 221 3913 375
subst 5093 5094 4825 5689 5690
mp 5069 5092 5691
mp 1638 5692 1717
subst 3975 4826 3982 5068 5693
subst 3975 3982 3966 4820 5694
mp 3972 3973 5695
intro 5696
mp 3926 3970 5697
+ 3916 0
= 5699 3904
imp 5700 86
all 5701
imp 5702 86
+ 3932 0
= 5704 3927
imp 5705 86
all 5706
imp 5707 86
+ 3927 8
= 3938 5709
imp 5710 86
all 5711
imp 5712 86
imp 3826 5713
imp 5708 5714
+ 4260 0
= 5716 3949
imp 5717 86
all 5718
imp 5719 86
+ 4262 0
+ 3949 8
= 5721 5722
imp 5723 86
all 5724
imp 5725 86
imp 100 5726
imp 5720 5727
all 5728
s 460
+ 2543 5730
+ 5731 4258
+ 5732 0
= 5733 104
imp 5734 86
all 5735
imp 5736 86
+ 5732 20
+ 5738 0
= 5739 127
imp 5740 86
all 5741
imp 5742 86
imp 100 5743
imp 5737 5744
all 5745
all 5746
spec 136 3965 375
spec 5747 3912 5748
spec 5729 119 5749
spec 5715 0 5750
+ 3915 0
= 5752 2596
imp 5753 86
all 5754
imp 5755 86
+ 3931 0
= 5757 2611
imp 5758 86
all 5759
imp 5760 86
= 259 8
imp 5762 86
all 5763
imp 5764 86
+ 2611 8
= 5704 5766
imp 5767 86
all 5768
imp 5769 86
imp 5765 5770
imp 5761 5771
+ 4259 0
= 5773 2854
imp 5774 86
all 5775
imp 5776 86
+ 4495 0
+ 2854 8
= 5778 5779
imp 5780 86
all 5781
imp 5782 86
imp 100 5783
imp 5777 5784
all 5785
+ 5731 0
= 5787 104
imp 5788 86
all 5789
imp 5790 86
+ 5731 20
+ 5792 0
= 5793 127
imp 5794 86
all 5795
imp 5796 86
imp 100 5797
imp 5791 5798
all 5799
all 5800
spec 136 3964 375
spec 5801 2643 5802
spec 5786 151 5803
spec 5772 119 5804
= 259 231
imp 5806 86
all 5807
imp 5808 86
+ 260 0
= 5810 8
imp 5811 86
all 5812
imp 5813 86
= 5757 2522
imp 5815 86
all 5816
imp 5817 86
imp 5814 5818
imp 2521 5819
spec 2542 280 2560
spec 5820 119 5821
mp 2516 5822 2570
mp 5809 5823 375
mp 5756 5805 5824
mp 285 5825 375
mp 5703 5751 5826
mp 3898 5827 375
mp 3922 5698 5828
mp 3911 3914 5829
intro 5830
mp 3899 3903 5831
mp 295 375 5832
* 119 54
+ 5834 0
= 5835 212
spec 386 54 375
* 231 54
+ 5838 8
= 5839 0
+ 0 119
+ 0 231
= 369 5842
spec 18 119 375
spec 5843 0 5844
subst 3875 120 5841 5845 3877
= 5839 16
spec 56 119 375
refl 5835
law 5849
subst 5847 5834 119 5848 5850
subst 5840 120 5841 5845 5851
subst 5840 5841 120 5846 5852
subst 5840 120 212 375 5853
mp 5836 5837 5854
intro 5855
mp 388 5833 5856
intro 5857
intro 5858
mp 392 3894 5859
intro 5860
mp 395 540 5861
intro 5862
imp 373 376
= 541 231
imp 5865 86
all 5866
imp 5867 86
imp 5868 174
imp 5869 86
imp 5864 5870
mp 5864 375 375
intro 5872
intro 5873
mp 5871 375 5874
intro 5875
dne 5876
mp 373 5877 375
mp 376 5863 5878
intro 5879
mp 374 375 5880
= 212 212
imp 377 5882
+ 238 234
= 5884 234
imp 5885 86
all 5886
imp 5887 86
imp 5888 86
imp 366 5889
imp 5890 86
imp 383 5891
imp 5892 86
imp 5883 5893
imp 5894 86
spec 456 212 536
mp 412 5896 375
mp 5895 5897 375
intro 5898
refl 212
law 5900
intro 5901
mp 5883 375 5902
mp 366 375 375
* 119 1
+ 5905 212
= 5906 212
spec 5886 1 375
* 231 1
+ 5909 234
= 5910 0
+ 20 104
= 120 5841
spec 18 104 375
spec 5913 20 5914
subst 437 212 5912 5915 5901
+ 1 5912
spec 6 5912 375
+ 1 212
+ 1 234
= 5920 5
refl 5919
law 5922
subst 5921 212 5912 5915 5923
+ 0 234
= 5910 5925
mul0 119
law 5927
refl 5906
law 5929
subst 5926 5905 1 5928 5930
subst 5911 5919 5917 5924 5931
subst 5911 5917 5912 5918 5932
subst 5911 5912 212 5916 5933
mp 5907 5908 5934
intro 5935
mp 5888 5904 5936
intro 5937
intro 5938
mp 5892 5903 5939
intro 5940
mp 5895 5899 5941
intro 5942
mp 368 5881 5943
intro 5944
intro 5945
intro 5946
intro 5947
intro 5948
gen 5949
gen 5950
gen 5951
gen 5952
gen 5953
intro 5954
imp 313 86
= 281 119
imp 5957 86
all 5958
imp 5959 86
imp 5960 327
imp 5961 86
= 152 119
imp 5963 86
all 5964
imp 5965 86
* 119 0
+ 5967 20
= 5968 231
imp 5969 86
all 5970
imp 5971 86
imp 5972 86
imp 5966 5973
imp 5974 86
= 104 20
imp 285 5970
imp 5977 86
imp 5976 86
imp 96 5979
+ 296 104
= 5981 231
imp 5982 86
imp 5809 5983
imp 5984 86
= 5810 230
imp 5986 86
all 5987
imp 5988 86
* 231 20
+ 5990 119
= 5991 230
imp 5992 86
imp 5989 5993
imp 5994 86
* 231 8
+ 5996 0
= 5997 230
imp 5998 86
imp 442 5999
imp 6000 86
imp 1957 86
imp 40 6002
imp 6003 86
imp 6001 6004
imp 5995 6005
+ 4258 0
= 6007 460
imp 6008 86
all 6009
imp 6010 86
* 230 104
+ 6012 231
= 6013 460
imp 6014 86
imp 6011 6015
imp 6016 86
* 230 8
+ 6018 0
= 6019 460
imp 6020 86
imp 487 6021
imp 6022 86
imp 2287 86
imp 210 6024
imp 6025 86
imp 6023 6026
imp 6017 6027
all 6028
= 281 728
imp 6030 86
all 6031
imp 6032 86
* 460 119
+ 6034 20
= 6035 728
imp 6036 86
imp 6033 6037
imp 6038 86
= 10 728
imp 6040 86
all 6041
imp 6042 86
* 460 8
+ 6044 0
= 6045 728
imp 6046 86
imp 6043 6047
imp 6048 86
= 119 8
imp 6050 302
imp 6051 86
imp 6049 6052
imp 6039 6053
all 6054
all 6055
v n9
= 281 6057
imp 6058 86
all 6059
imp 6060 86
* 728 104
+ 6062 20
= 6063 6057
imp 6064 86
imp 6061 6065
imp 6066 86
= 10 6057
imp 6068 86
all 6069
imp 6070 86
* 728 8
+ 6072 0
= 6073 6057
imp 6074 86
imp 6071 6075
imp 6076 86
imp 6077 304
imp 6067 6078
all 6079
all 6080
all 6081
v n10
= 287 6083
imp 6084 86
imp 285 6085
imp 6086 86
= 297 6083
imp 6088 86
imp 295 6089
imp 6090 86
imp 6091 304
imp 6087 6092
all 6093
all 6094
all 6095
all 6096
spec 311 231 375
spec 6097 119 6098
spec 6082 8 6099
spec 6056 104 6100
spec 6029 0 6101
spec 6006 20 6102
mp 5985 6103 375
mp 5978 6104 375
mp 5976 375 375
intro 6106
intro 6107
mp 5980 6105 6108
intro 6109
dne 6110
intro 6111
mp 285 375 375
mp 5969 6113 375
intro 6114
mp 5978 6112 6115
mp 5976 375 6116
intro 6117
gen 6118
mp 5971 375 6119
intro 6120
dne 6121
intro 6122
mp 5972 375 375
intro 6124
intro 6125
mp 5974 375 6126
intro 6127
dne 6128
mp 5972 6123 6129
intro 6130
mp 5966 375 375
intro 6132
intro 6133
mp 5974 375 6134
intro 6135
dne 6136
mp 5966 6131 6137
intro 6138
= 220 119
imp 6140 86
all 6141
imp 6142 86
= 104 1
= 8 119
imp 6144 6145
imp 6143 5975
imp 6147 86
imp 6146 6148
mp 6147 375 375
intro 6150
intro 6151
mp 6149 375 6152
intro 6153
dne 6154
= 1 104
imp 6156 86
= 5 119
imp 6158 86
all 6159
imp 6160 86
imp 3392 86
imp 6162 255
imp 94 6163
spec 193 1 375
spec 6164 104 6165
spec 94 104 375
mp 6161 6166 6167
subst 174 1 104 375 3736
mp 6144 375 6169
intro 6170
mp 6157 6168 6171
mp 6143 6155 6172
mp 5975 6139 6173
intro 6174
mp 5960 375 375
mp 326 6176 375
intro 6177
mp 5962 6175 6178
mp 40 375 6179
intro 6180
gen 6181
mp 328 375 6182
intro 6183
dne 6184
intro 6185
mp 329 375 375
intro 6187
intro 6188
mp 331 375 6189
intro 6190
dne 6191
mp 329 6186 6192
intro 6193
mp 323 375 375
intro 6195
intro 6196
mp 331 375 6197
intro 6198
dne 6199
mp 323 6194 6200
intro 6201
mp 333 375 375
intro 6203
intro 6204
mp 335 375 6205
intro 6206
dne 6207
= 1 20
imp 6209 86
= 5 104
imp 6211 86
all 6212
imp 6213 86
spec 6164 20 6165
spec 94 20 375
mp 6214 6215 6216
subst 174 1 20 375 3736
mp 313 375 6218
intro 6219
mp 6210 6217 6220
mp 319 6208 6221
mp 332 6202 6222
mp 96 375 6223
intro 6224
= 0 8
mp 338 375 375
intro 6227
intro 6228
mp 353 375 6229
intro 6230
dne 6231
mp 313 6232 375
refl 0
law 6234
subst 6226 0 104 6233 6235
mp 315 375 375
intro 6237
intro 6238
mp 335 375 6239
intro 6240
dne 6241
mp 313 6242 375
subst 211 104 0 6236 6243
mp 96 375 6244
intro 6245
mp 5956 6225 6246
intro 6247
dne 6248
intro 6249
intro 6250
gen 6251
gen 6252
gen 6253
gen 6254
mp 360 5955 6255
intro 6256
= 231 176
imp 6258 86
all 6259
spec 256 119 375
= 220 280
imp 6262 86
all 6263
imp 6264 86
= 220 258
imp 6266 86
all 6267
imp 6268 86
imp 5765 255
imp 6269 6270
= 220 20
imp 6272 86
all 6273
imp 6274 86
imp 100 255
imp 6275 6276
all 6277
spec 117 54 375
spec 6278 151 6279
spec 6271 119 6280
= 220 9
imp 6282 86
all 6283
imp 6284 86
imp 94 6285
spec 158 1 375
spec 6286 20 6287
mp 6214 6288 6216
mp 6265 6281 6289
intro 6113
intro 6291
mp 290 375 6292
intro 6293
dne 6294
mp 285 6290 6295
mp 383 6261 6296
= 119 20
imp 210 86
imp 6298 6299
imp 6300 86
= 259 9
imp 6302 86
all 6303
imp 6304 86
* 176 119
+ 6306 104
= 6307 230
imp 6308 86
imp 6305 6309
imp 6310 86
* 176 20
+ 6312 8
= 6313 230
imp 6314 86
imp 156 6315
imp 6316 86
= 105 231
imp 6318 86
all 6319
imp 6320 86
= 369 104
imp 6322 86
all 6323
imp 6324 86
= 11 230
imp 6326 86
all 6327
imp 6328 86
imp 6329 2287
imp 3826 6330
spec 197 119 375
spec 6331 20 6332
= 281 151
imp 6334 86
all 6335
imp 6336 86
* 9 104
+ 6338 20
= 6339 460
+ 61 119
= 6341 460
= 11 119
imp 6343 86
all 6344
imp 6345 86
imp 6342 6346
imp 6340 6347
imp 6337 6348
= 259 280
imp 6350 86
all 6351
imp 6352 86
* 151 8
+ 6354 104
= 6355 728
* 151 0
+ 6357 231
= 6358 728
imp 6359 187
imp 6356 6360
imp 6353 6361
all 6362
= 5810 258
imp 6364 86
all 6365
imp 6366 86
* 280 8
+ 6368 119
= 6369 6057
* 280 0
+ 6371 20
= 6372 6057
imp 6373 187
imp 6370 6374
imp 6367 6375
all 6376
all 6377
= 266 6083
= 269 6083
imp 6380 187
imp 6379 6381
imp 264 6382
all 6383
all 6384
all 6385
v n11
= 266 6387
= 269 6387
imp 6389 187
imp 6388 6390
imp 264 6391
all 6392
all 6393
all 6394
all 6395
spec 278 230 375
spec 6396 0 6397
spec 6386 8 6398
spec 6378 104 6399
spec 6363 20 6400
spec 6349 119 6401
mp 156 6402 375
mp 6314 6403 375
mp 6308 6404 375
mp 6325 6333 6405
= 5810 151
imp 6407 86
all 6408
imp 6409 86
* 9 231
+ 6411 119
= 6412 460
+ 61 20
= 6414 460
imp 6415 6329
imp 6413 6416
imp 6410 6417
= 6007 280
imp 6419 86
all 6420
imp 6421 86
+ 6354 231
= 6423 728
+ 6357 104
= 6425 728
imp 6426 187
imp 6424 6427
imp 6422 6428
all 6429
+ 5730 0
= 6431 258
imp 6432 86
all 6433
imp 6434 86
+ 6368 230
= 6436 6057
imp 6437 6374
imp 6435 6438
all 6439
all 6440
spec 6386 104 6398
spec 6441 8 6442
spec 6430 119 6443
spec 6418 20 6444
mp 6305 6445 375
mp 6308 6446 375
mp 6314 6447 375
mp 6321 6406 6448
mp 6298 375 6449
+ 6306 8
= 6307 6451
= 5841 45
imp 6453 6298
= 5842 16
imp 6455 1956
all 6456
spec 49 104 375
spec 6457 8 6458
spec 6454 6306 6459
= 6412 0
= 460 0
= 6339 6414
= 0 231
refl 119
law 6465
subst 6464 119 20 6449 6466
refl 6313
law 6468
subst 6463 20 119 6467 6469
= 0 6339
subst 6471 6313 230 375 6469
subst 6462 6313 6451 6470 6472
subst 6461 230 6451 6473 375
mp 6452 6460 6474
mp 210 6450 6475
intro 6476
intro 6477
mp 6314 375 375
intro 6479
intro 6480
mp 6316 375 6481
intro 6482
dne 6483
mp 6314 6478 6484
intro 6485
mp 156 375 375
intro 6487
intro 6488
mp 6316 375 6489
intro 6490
dne 6491
mp 156 6486 6492
intro 6493
= 281 8
imp 6495 86
all 6496
imp 6497 86
* 0 104
+ 6499 20
= 6500 460
imp 6501 86
imp 6498 6502
imp 6503 86
subst 6504 231 176 375 375
mp 6317 6494 6505
intro 6506
mp 6308 375 375
intro 6508
intro 6509
mp 6310 375 6510
intro 6511
dne 6512
mp 6308 6507 6513
intro 6514
mp 6305 375 375
intro 6516
intro 6517
mp 6310 375 6518
intro 6519
dne 6520
mp 6305 6515 6521
intro 6522
* 0 231
+ 6524 119
= 6525 460
imp 6526 86
imp 5814 6527
imp 6528 86
subst 6529 231 176 375 375
mp 6311 6523 6530
mp 6301 375 6531
intro 6532
gen 6533
mp 6260 6297 6534
intro 6535
dne 6536
intro 6537
intro 6538
gen 6539
gen 6540
gen 6541
gen 6542
gen 6543
gen 6544
mp 312 6257 6545
intro 6546
* 260 20
+ 6548 119
s 6549
+ 6550 0
= 6551 6549
imp 6552 86
all 6553
imp 6554 86
spec 164 266 375
* 260 8
+ 6557 104
+ 6558 0
= 6559 6549
imp 6560 86
all 6561
imp 6562 86
= 6551 6558
imp 6564 86
all 6565
imp 6566 86
* 4258 104
+ 6568 231
s 6569
+ 6570 0
* 4258 20
+ 6572 119
= 6571 6573
imp 6574 86
all 6575
imp 6576 86
+ 6573 0
= 6578 8
imp 6579 86
all 6580
imp 6581 86
= 6571 8
imp 6583 86
all 6584
imp 6585 86
imp 6582 6586
imp 6577 6587
* 5730 119
+ 6589 230
s 6590
+ 6591 0
= 6592 20
imp 6593 86
all 6594
imp 6595 86
= 6592 8
imp 6597 86
all 6598
imp 6599 86
imp 100 6600
imp 6596 6601
all 6602
s 266
spec 117 6604 375
spec 6603 269 6605
spec 6588 266 6606
+ 6548 260
+ 6608 0
= 6609 6558
imp 6610 86
all 6611
imp 6612 86
= 6551 6608
imp 6614 86
all 6615
imp 6616 86
+ 6568 4258
= 6571 6618
imp 6619 86
all 6620
imp 6621 86
+ 6618 0
= 6623 8
imp 6624 86
all 6625
imp 6626 86
imp 6627 6586
imp 6622 6628
+ 265 258
spec 6603 6630 6605
spec 6629 269 6631
+ 6548 258
+ 6633 0
= 6634 6608
imp 6635 86
all 6636
imp 6637 86
= 6551 6633
imp 6639 86
all 6640
imp 6641 86
+ 6568 260
= 6571 6643
imp 6644 86
all 6645
imp 6646 86
+ 6643 0
= 6648 8
imp 6649 86
all 6650
imp 6651 86
imp 6652 6586
imp 6647 6653
+ 265 280
spec 6603 6655 6605
spec 6654 6630 6656
= 6604 6655
= 6550 0
imp 6659 6586
spec 102 6604 375
spec 6660 6655 6661
= 0 6633
addS 265 104
law 6664
refl 6655
law 6666
subst 6663 6655 6604 6665 6667
mp 6658 6662 6668
mp 6642 6657 6669
+ 6548 0
= 6671 6548
imp 6672 86
all 6673
imp 6674 86
+ 6568 0
= 6676 6568
imp 6677 86
all 6678
imp 6679 86
+ 6568 8
= 6648 6681
imp 6682 86
all 6683
imp 6684 86
imp 5814 6685
imp 6680 6686
+ 6589 0
= 6688 6589
imp 6689 86
all 6690
imp 6691 86
+ 6589 20
+ 6693 0
+ 6589 8
= 6694 6695
imp 6696 86
all 6697
imp 6698 86
imp 100 6699
imp 6692 6700
all 6701
s 728
* 6703 231
+ 6704 0
= 6705 104
imp 6706 86
all 6707
imp 6708 86
+ 6704 20
+ 6710 0
= 6711 127
imp 6712 86
all 6713
imp 6714 86
imp 100 6715
imp 6709 6716
all 6717
all 6718
spec 136 265 375
spec 6719 265 6720
spec 6702 280 6721
spec 6687 258 6722
spec 89 265 375
mp 6675 6723 6724
mp 264 6725 375
mp 6638 6670 6726
mp 6617 6632 6727
+ 6557 0
= 6729 6558
imp 6730 86
all 6731
imp 6732 86
= 6609 6557
imp 6734 86
all 6735
imp 6736 86
= 6623 6572
imp 6738 86
all 6739
imp 6740 86
+ 6572 0
= 6742 8
imp 6743 86
all 6744
imp 6745 86
imp 6746 6627
imp 6741 6747
+ 6589 5730
+ 6749 0
= 6750 20
imp 6751 86
all 6752
imp 6753 86
= 6750 8
imp 6755 86
all 6756
imp 6757 86
imp 100 6758
imp 6754 6759
all 6760
spec 117 6630 375
spec 6761 268 6762
spec 6748 269 6763
* 260 151
+ 6765 0
= 6766 6557
imp 6767 86
all 6768
imp 6769 86
= 6609 6765
imp 6771 86
all 6772
imp 6773 86
* 4258 280
= 6623 6775
imp 6776 86
all 6777
imp 6778 86
+ 6775 0
= 6780 8
imp 6781 86
all 6782
imp 6783 86
imp 6784 6627
imp 6779 6785
* 258 9
spec 6761 6787 6762
spec 6786 268 6788
= 6630 6787
= 6608 0
imp 6791 6627
spec 102 6630 375
spec 6792 6787 6793
= 0 6765
mulS 258 8
law 6796
refl 6787
law 6798
subst 6795 6787 6630 6797 6799
mp 6790 6794 6800
mp 6774 6789 6801
= 5810 260
imp 6803 86
all 6804
imp 6805 86
= 6007 4258
imp 6807 86
all 6808
imp 6809 86
* 4258 8
= 6780 6811
imp 6812 86
all 6813
imp 6814 86
imp 6498 6815
imp 6810 6816
= 6431 5730
imp 6818 86
all 6819
imp 6820 86
* 5730 20
+ 6822 0
* 5730 8
= 6823 6824
imp 6825 86
all 6826
imp 6827 86
imp 100 6828
imp 6821 6829
all 6830
+ 6703 0
= 6832 104
imp 6833 86
all 6834
imp 6835 86
* 6703 20
+ 6837 0
= 6838 140
imp 6839 86
all 6840
imp 6841 86
imp 100 6842
imp 6836 6843
all 6844
all 6845
spec 149 258 375
spec 6846 258 6847
spec 6831 9 6848
spec 6817 0 6849
spec 89 258 375
mp 6806 6850 6851
mp 169 6852 375
mp 6770 6802 6853
mp 6737 6764 6854
= 269 269
spec 6731 20 375
refl 269
law 6858
mp 6856 6857 6859
intro 6860
mp 6733 6855 6861
mp 6613 6728 6862
mp 6567 6607 6863
= 269 266
= 6558 0
imp 6866 6582
spec 102 269 375
spec 6867 266 6868
= 0 6549
refl 266
law 6871
subst 6870 266 231 375 6872
subst 6866 231 266 6873 375
mp 6865 6869 6874
mp 6563 6864 6875
mp 6555 6556 6876
intro 6877
imp 187 86
spec 204 0 375
spec 203 8 6880
mp 6879 6881 375
mp 169 6878 6882
intro 6883
dne 6884
intro 6885
intro 6886
intro 6887
gen 6888
gen 6889
gen 6890
gen 6891
gen 6892
gen 6893
mp 279 6547 6894
intro 6895
spec 181 0 375
imp 255 6162
spec 172 1 375
spec 6898 0 6899
mp 255 6900 375
subst 6226 0 1 375 6235
mp 3392 6901 6902
intro 6903
mp 175 6897 6904
intro 6905
gen 6906
mp 257 6896 6907
intro 6908
+ 6044 231
+ 6018 119
+ 6910 6911
= 6912 0
* 232 0
+ 6914 234
* 505 8
+ 6916 425
= 6917 0
+ 73 234
+ 140 425
+ 140 0
= 6920 6921
refl 6919
law 6923
subst 6922 234 8 375 6924
+ 67 425
= 6917 6926
refl 6915
law 6928
subst 6927 232 20 375 6929
subst 6918 6919 241 6925 6930
* 0 230
+ 104 119
+ 6932 6933
+ 6524 6934
= 0 6917
+ 6524 6932
+ 6937 6933
* 8 230
* 8 460
+ 6939 6940
+ 6941 0
+ 6940 0
+ 6939 6943
= 6942 6944
* 20 460
+ 6946 8
+ 6947 0
+ 6946 11
= 6948 6949
all 6950
spec 26 6524 375
spec 6951 6932 6952
spec 6945 6933 6953
+ 6937 234
+ 6941 425
= 6956 6942
spec 5843 104 5844
refl 6955
law 6959
subst 6957 234 6933 6958 6960
+ 0 425
= 6917 6962
= 6916 0
+ 231 230
* 6965 0
+ 230 460
* 6967 8
= 6968 0
+ 238 236
+ 6018 6044
= 6971 0
+ 6524 236
+ 6939 6044
+ 6939 0
= 6974 6975
* 0 460
= 469 6977
spec 69 230 375
spec 6978 0 6979
refl 6973
law 6981
subst 6976 236 6932 6980 6982
+ 0 6044
= 6971 6984
= 236 6932
spec 69 231 375
spec 6986 0 6987
refl 6970
law 6989
subst 6985 238 6524 6988 6990
subst 6972 6973 6937 6983 6991
* 6967 0
+ 236 469
= 6993 6994
+ 460 8
* 6996 0
+ 469 62
= 6997 6998
all 6999
spec 83 231 375
spec 7000 230 7001
spec 6995 0 7002
subst 6969 6970 6937 6992 7003
= 6916 67
+ 460 0
+ 0 460
= 7006 7007
spec 18 230 375
spec 7008 231 7009
refl 6914
law 7011
subst 7005 232 6965 7010 7012
subst 6964 6966 6937 7004 7013
subst 6963 6914 6937 7014 6929
subst 6918 6955 6938 6961 7015
subst 6918 6938 6935 6954 7016
subst 6936 6915 6935 7017 6929
+ 6932 119
+ 6524 104
+ 7019 7020
+ 6940 231
+ 6939 119
+ 7022 7023
= 7024 0
+ 6524 6933
+ 6932 7026
+ 6940 6975
= 7028 6944
* 20 728
+ 7030 11
+ 7030 0
+ 8 7032
= 7031 7033
all 7034
spec 37 6932 375
spec 7035 6524 7036
spec 7029 6933 7037
+ 119 7020
+ 6932 7039
+ 231 7023
+ 6940 7041
= 7042 6943
= 7041 0
+ 6524 234
+ 6939 425
= 7046 6975
refl 7045
law 7048
subst 7047 234 6933 6958 7049
+ 231 6975
+ 6939 369
= 7051 7052
+ 230 11
+ 8 3822
= 7054 7055
all 7056
spec 37 119 375
spec 7057 6524 7058
spec 7053 104 7059
subst 7044 7045 7026 7050 7060
refl 7040
law 7062
subst 7043 7039 7026 7061 7063
+ 7022 0
+ 6940 369
= 7065 7066
+ 7030 8
+ 7068 0
= 7069 7031
all 7070
spec 26 6932 375
spec 7071 119 7072
spec 7067 7020 7073
subst 7025 7040 7027 7064 7074
subst 7025 7027 6935 7038 7075
+ 7019 239
+ 7022 6911
= 7078 7065
= 6911 5841
refl 239
law 7081
subst 7080 238 6524 6988 7082
refl 7077
law 7084
subst 7079 239 7020 7083 7085
+ 0 6911
= 6912 7087
= 6910 5842
refl 237
law 7090
subst 7089 236 6932 6980 7091
refl 240
law 7093
subst 7088 237 7019 7092 7094
subst 6913 7077 7021 7086 7095
subst 6913 7021 6935 7076 7096
subst 6913 6935 6915 7018 7097
subst 6913 6915 241 6931 7098
intro 7099
intro 7100
gen 7101
gen 7102
gen 7103
gen 7104
gen 7105
gen 7106
gen 7107
mp 251 6909 7108
intro 7109
+ 647 8
= 0 7111
= 7111 0
spec 6 0 375
= 7111 16
refl 224
law 7116
subst 7115 223 1 1284 7117
subst 7113 5 0 7114 7118
subst 7112 224 0 7119 7117
subst 211 0 224 7120 375
intro 7121
gen 7122
gen 7123
gen 7124
mp 229 7110 7125
intro 7126
+ 0 54
spec 18 0 375
spec 17 54 7129
+ 8 54
= 0 7131
= 7131 0
s 2
+ 8 1
s 7135
= 7136 176
refl 7134
law 7138
subst 7137 2 0 1318 7139
addS 0 1
law 7141
subst 7133 7134 176 7140 7142
refl 7128
law 7144
subst 7132 7128 176 7143 7145
subst 2843 7128 220 7130 7146
gen 7147
mp 222 7127 7148
intro 7149
+ 8 20
= 5912 28
refl 7151
law 7153
subst 7152 20 0 375 7154
+ 0 104
= 234 7156
subst 7157 104 8 375 5901
subst 1641 7151 11 7155 7158
intro 7159
intro 7160
gen 7161
gen 7162
gen 7163
gen 7164
mp 219 7150 7165
intro 7166
mp 169 375 6882
intro 7168
dne 7169
intro 7170
gen 7171
gen 7172
mp 209 7167 7173
intro 7174
imp 6226 86
spec 193 0 375
spec 192 8 7177
imp 113 86
= 11 104
imp 7180 86
all 7181
imp 7182 86
imp 7179 7183
spec 189 8 375
spec 7184 0 7185
mp 183 7186 375
mp 187 7178 7187
imp 211 113
spec 102 8 375
spec 7189 0 7190
subst 6226 0 8 375 6235
mp 96 7191 7192
mp 100 375 7193
intro 7194
mp 7176 7188 7195
intro 7196
gen 7197
gen 7198
mp 205 7175 7199
intro 7200
= 152 20
imp 7202 86
all 7203
imp 7204 86
spec 164 8 375
= 281 20
imp 7207 86
all 7208
imp 7209 86
imp 100 6498
imp 7210 7211
= 259 20
imp 7213 86
all 7214
imp 7215 86
imp 100 5765
imp 7216 7217
all 7218
spec 117 9 375
spec 7219 0 7220
spec 7212 8 7221
imp 302 6498
imp 113 7223
spec 193 8 375
spec 7224 0 7225
mp 100 7226 375
mp 170 7227 375
mp 169 7222 7228
mp 187 7229 375
mp 7205 7206 7230
intro 7231
dne 7232
intro 7233
intro 7234
gen 7235
gen 7236
mp 198 7201 7237
intro 7238
mp 175 6897 375
= 259 104
imp 7241 86
all 7242
imp 7243 86
spec 7242 0 375
+ 258 8
= 7246 0
= 0 125
refl 127
law 7249
subst 7248 127 20 375 7250
refl 20
law 7252
subst 337 20 127 7251 7253
= 7246 120
= 0 20
refl 8
law 7257
subst 7256 8 176 375 7258
+ 54 7156
+ 104 176
+ 119 9
= 0 7262
= 7262 0
+ 104 220
+ 119 3033
= 7266 0
+ 54 105
+ 119 8
+ 54 7269
= 7270 220
spec 5913 0 5914
refl 7268
law 7273
subst 7271 105 7156 7272 7274
+ 119 220
+ 54 120
= 7276 7277
+ 231 11
+ 8 369
= 7279 7280
all 7281
spec 37 104 375
spec 7282 54 7283
spec 7278 0 7284
subst 7267 7268 7260 7275 7285
= 7262 120
refl 7261
law 7288
subst 7287 176 220 7147 7289
subst 7264 7265 7260 7286 7290
subst 7263 7261 7260 7291 7289
+ 1617 0
+ 4617 8
= 7294 0
+ 4617 0
= 7296 7277
+ 3033 0
+ 54 11
= 7298 7299
all 7300
spec 26 54 375
spec 7301 104 7302
spec 7297 0 7303
subst 7295 7268 7260 7275 7304
= 7246 16
+ 104 54
spec 5913 54 5914
+ 119 54
= 0 7309
= 7309 0
s 1982
s 1259
= 7313 176
refl 7312
law 7315
subst 7314 1982 104 1984 7316
addS 104 1
law 7318
subst 7311 7312 280 7317 7319
refl 7307
law 7321
subst 7310 7307 280 7320 7322
subst 4489 7307 1617 7308 7323
refl 281
law 7325
subst 7306 280 1617 7324 7326
subst 7247 7293 7260 7305 7327
subst 7247 7260 7261 7292 7328
subst 7255 176 8 7259 7329
subst 7247 127 20 7254 7330
mp 7207 7245 7331
intro 7332
mp 7244 375 7333
intro 7334
gen 7335
mp 179 7240 7336
intro 7337
dne 7338
mp 7210 375 7339
intro 7340
= 104 105
= 0 1982
refl 2043
law 7344
subst 7343 2043 20 2045 7345
subst 7342 1 0 6902 7346
subst 1951 28 8 375 7347
mp 40 375 7348
intro 7349
dne 7350
mp 7210 375 7351
intro 7352
mp 175 7341 7353
intro 7354
dne 7355
mp 7210 375 7356
intro 7357
gen 7358
mp 99 375 7359
intro 7360
dne 7361
intro 7362
intro 7363
gen 7364
gen 7365
mp 194 7239 7366
intro 7367
= 11 151
imp 7369 86
all 7370
imp 7371 86
imp 206 7372
all 7373
imp 189 7374
all 7375
imp 94 86
= 11 1
imp 7378 86
all 7379
imp 7380 86
imp 7377 7381
all 7382
ind 189
spec 94 0 375
mp 94 375 7385
intro 7386
dne 7387
intro 7388
gen 7389
mp 7383 7384 7390
= 28 280
imp 7392 86
all 7393
imp 7394 86
= 11 258
imp 7396 86
all 7397
imp 7398 86
spec 158 0 375
spec 157 20 7400
= 120 8
imp 7402 86
all 7403
imp 7404 86
imp 7405 86
imp 7406 6346
spec 7407 0 375
imp 7405 6305
spec 158 20 375
spec 7409 0 7410
mp 113 7411 375
subst 5765 176 8 7259 7412
mp 7210 375 7413
intro 7414
mp 7179 7408 7415
mp 7183 7401 7416
subst 7399 176 8 7259 7417
mp 7395 375 7418
intro 7419
gen 7420
mp 179 7240 7421
intro 7422
dne 7423
mp 7372 375 7424
intro 7425
= 11 280
imp 7427 86
all 7428
imp 7429 86
spec 94 9 375
subst 7430 1 0 6902 7431
mp 7372 375 7432
intro 7433
mp 175 7426 7434
intro 7435
dne 7436
intro 7437
gen 7438
intro 7439
gen 7440
mp 7376 7391 7441
mp 190 7368 7442
intro 7443
= 176 1
imp 7445 86
= 9 176
imp 7447 86
all 7448
imp 7449 86
imp 7446 7450
imp 181 7451
all 7452
imp 3730 86
= 1 176
imp 7455 86
all 7456
imp 7457 86
imp 7454 7458
ind 181
mp 3730 375 3736
intro 7461
dne 7462
intro 7463
mp 7459 7460 7464
= 176 176
spec 7448 0 375
refl 176
law 7468
mp 7466 7467 7469
intro 7470
intro 7471
intro 7472
gen 7473
mp 7453 7465 7474
mp 182 7444 7475
intro 7476
mp 169 7222 375
spec 102 0 375
spec 101 8 7479
subst 7256 8 0 375 7258
mp 6226 7480 7481
mp 187 7478 7482
mp 7205 7206 7483
intro 7484
intro 7485
gen 7486
gen 7487
mp 173 7477 7488
intro 7489
nz 0
law 7491
+ 8 176
= 7493 7135
+ 0 9
= 7495 2
= 9 1
imp 7496 7497
+ 0 151
= 7499 16
= 151 8
imp 7500 7501
all 7502
spec 49 176 375
spec 7503 1 7504
spec 7498 8 7505
+ 20 9
= 7507 0
+ 151 8
= 7509 0
= 0 2043
add0 8
law 7512
refl 7135
law 7514
subst 7511 7135 8 7513 7515
subst 7510 8 7135 7516 375
+ 54 16
= 0 7509
+ 1653 8
= 7520 0
+ 54 21
= 7522 220
= 28 45
spec 18 8 375
spec 7524 0 7525
refl 7299
law 7527
subst 7523 11 16 7526 7528
+ 1653 0
+ 54 28
= 7530 7531
spec 7301 8 7302
spec 7532 0 7533
subst 7521 7299 7518 7529 7534
= 7509 16
spec 7524 54 7525
+ 20 54
= 0 7538
= 7538 0
s 2043
= 7541 176
refl 7136
law 7543
subst 7542 7135 8 7513 7544
addS 8 1
law 7546
subst 7540 7136 9 7545 7547
refl 7131
law 7549
subst 7539 7131 9 7548 7550
subst 2849 7131 3033 7537 7551
refl 10
law 7553
subst 7536 9 3033 7552 7554
subst 7510 7298 7518 7535 7555
subst 7519 10 7518 7556 7554
+ 8 220
+ 20 3033
= 7559 0
+ 20 220
= 7561 7531
+ 104 11
+ 8 105
= 7563 7564
all 7565
spec 37 8 375
spec 7566 54 7567
spec 7562 0 7568
subst 7560 7299 7518 7529 7569
= 7507 28
refl 7493
law 7572
subst 7571 176 220 7147 7573
subst 7508 7558 7518 7570 7574
subst 7508 7518 10 7557 7575
subst 7508 10 7135 7517 7576
mp 7494 7506 7577
mp 7445 7492 7578
mp 86 375 7579
intro 7580
gen 7581
mp 162 375 7582
intro 7583
dne 7584
intro 7585
gen 7586
mp 165 7490 7587
intro 7588
spec 6335 0 375
+ 280 8
= 7591 176
= 0 127
refl 28
law 7594
subst 7593 28 8 375 7595
subst 7256 8 28 7596 7258
= 7591 0
+ 54 45
s 28
s 127
= 0 7601
= 7601 0
+ 45 54
+ 8 104
+ 7605 54
= 7606 0
+ 0 1653
= 7558 7299
spec 37 0 375
spec 36 54 7610
spec 7609 20 7611
+ 0 7538
+ 8 7307
= 7614 11
= 105 7156
spec 18 20 375
spec 7616 54 7617
refl 7613
law 7619
subst 7615 7538 1653 7618 7620
+ 7605 0
= 7622 7564
spec 26 0 375
spec 25 20 7624
spec 7623 54 7625
subst 7607 7613 7608 7621 7626
subst 7607 7608 7599 7612 7627
s 45
= 0 7606
+ 45 1
s 7631
+ 7605 1
s 7633
= 7634 176
add0 45
law 7636
refl 7632
law 7638
subst 7635 7631 45 7637 7639
addS 45 1
law 7641
subst 7607 7632 7629 7640 7642
refl 7604
law 7644
subst 7630 7604 7629 7643 7645
= 7601 176
spec 7616 0 7617
refl 7600
law 7649
subst 7647 28 45 7648 7650
subst 7603 7629 7604 7646 7651
subst 7603 7604 7599 7628 7652
subst 7602 7600 7599 7653 7650
+ 1617 8
= 7655 0
+ 54 127
= 7657 220
refl 7531
law 7659
subst 7658 28 45 7648 7660
= 7293 7268
spec 7301 20 7302
spec 7662 0 7663
subst 7656 7531 7599 7661 7664
= 7591 16
= 0 7307
= 7307 0
= 7312 176
refl 7541
law 7670
subst 7669 2043 20 2045 7671
addS 20 1
law 7673
subst 7668 7541 151 7672 7674
refl 7538
law 7676
subst 7667 7538 151 7675 7677
subst 4483 7538 1653 7618 7678
refl 152
law 7680
subst 7666 151 1653 7679 7681
subst 7598 7530 7599 7665 7682
subst 7598 7599 7600 7654 7683
subst 7592 28 8 7597 7684
mp 153 7590 7685
intro 7686
mp 6337 375 7687
intro 7688
gen 7689
mp 99 375 7690
intro 7691
dne 7692
intro 7693
gen 7694
gen 7695
mp 159 7589 7696
intro 7697
* 231 104
+ 7699 0
= 7700 138
imp 7701 86
all 7702
imp 7703 86
* 230 119
+ 7705 0
= 7706 7699
imp 7707 86
all 7708
imp 7709 86
* 8 104
+ 7711 5967
+ 7699 7712
= 7713 138
spec 7708 7712 375
* 20 119
+ 7716 67
+ 7705 7717
= 7718 6499
= 0 594
refl 580
law 7721
subst 7720 580 119 375 7722
subst 6464 119 580 7723 6466
* 594 8
+ 7716 7725
+ 7705 7726
* 594 0
= 7727 7728
= 0 7269
refl 105
law 7731
subst 7730 105 20 375 7732
subst 337 20 105 7733 7253
= 7727 0
* 104 231
+ 7711 7736
+ 6524 7737
+ 67 7738
* 580 105
* 594 7269
= 0 7741
= 7741 0
+ 8 231
* 7744 7156
+ 20 230
+ 8 119
* 7746 7747
= 7748 0
+ 67 7711
+ 6524 7736
+ 7750 7751
* 8 20
+ 7753 7716
* 119 230
+ 6939 7755
+ 7754 7756
= 7757 0
+ 7711 7751
+ 67 7759
+ 7716 7756
+ 7753 7761
+ 7753 0
= 7762 7763
+ 7716 6975
+ 7716 0
+ 6939 7766
= 7765 7767
+ 7736 11
+ 7736 0
+ 8 7770
= 7769 7771
all 7772
spec 37 7711 375
spec 7773 6524 7774
spec 7768 7736 7775
refl 7760
law 7777
subst 7764 7759 7738 7776 7778
+ 7754 0
+ 7753 7766
= 7780 7781
* 20 104
+ 7783 8
+ 7784 0
+ 7783 11
= 7785 7786
all 7787
spec 26 67 375
spec 7788 7711 7789
spec 7782 7751 7790
subst 7758 7760 7739 7779 7791
* 8 7156
* 231 7156
+ 7793 7794
* 20 7747
* 230 7747
+ 7796 7797
= 7798 0
+ 7750 7794
+ 7754 7797
= 7801 7780
= 7797 0
+ 238 7699
+ 6018 7705
= 7805 0
+ 6524 7699
+ 6939 7705
= 7808 6975
spec 6986 104 6987
refl 7807
law 7811
subst 7809 7699 7736 7810 7812
+ 0 7705
= 7805 7814
refl 7804
law 7816
subst 7815 238 6524 6988 7817
subst 7806 7807 7751 7813 7818
* 230 11
+ 6018 236
= 7820 7821
* 460 11
+ 6044 469
= 7823 7824
all 7825
spec 77 231 375
spec 7826 0 7827
spec 7822 104 7828
subst 7803 7804 7751 7819 7829
refl 7800
law 7831
subst 7802 7794 7751 7830 7832
+ 0 7797
= 7798 7834
= 7796 0
+ 62 7711
+ 72 7716
+ 0 7716
= 7838 7839
* 0 20
= 73 7841
spec 69 8 375
spec 7842 0 7843
refl 7837
law 7845
subst 7840 62 67 7844 7846
* 104 11
+ 140 324
= 7848 7849
all 7850
spec 77 8 375
spec 7851 0 7852
spec 75 104 7853
subst 7836 7837 7750 7847 7854
refl 7795
law 7856
subst 7835 7793 7750 7855 7857
subst 7799 7800 7752 7833 7858
* 7746 0
+ 73 236
= 7860 7861
* 127 0
+ 324 62
= 7863 7864
all 7865
spec 83 8 375
spec 7866 231 7867
spec 7862 7156 7868
subst 7749 7795 7752 7859 7869
subst 7749 7752 7739 7792 7870
* 7744 105
* 7746 7269
= 7873 7860
refl 7872
law 7875
subst 7874 105 7156 7272 7876
* 0 7269
= 7741 7878
+ 0 230
= 3822 7880
spec 18 231 375
spec 7881 8 7882
refl 7740
law 7884
subst 7879 580 7744 7883 7885
subst 7743 7872 7745 7877 7886
subst 7743 7745 7739 7871 7887
subst 7742 7740 7739 7888 7885
+ 6524 7711
+ 67 7890
+ 7736 7891
+ 6939 7716
+ 7753 7893
+ 7755 7894
= 7895 0
+ 7736 7890
+ 67 7897
+ 7755 7893
+ 7753 7899
= 7900 7763
= 7899 0
+ 7736 7711
+ 6524 7903
+ 7755 7716
+ 6939 7905
= 7906 6975
+ 7755 0
+ 0 7755
= 7908 7909
spec 18 7736 375
spec 7910 7711 7911
refl 7904
law 7913
subst 7907 7903 7737 7912 7914
+ 7755 6975
+ 6939 7908
= 7916 7917
* 231 460
+ 7919 11
+ 7919 0
+ 8 7921
= 7920 7922
all 7923
spec 37 7736 375
spec 7924 6524 7925
spec 7918 7711 7926
subst 7902 7904 7738 7915 7927
refl 7898
law 7929
subst 7901 7897 7738 7928 7930
+ 7755 7763
+ 7753 7908
= 7932 7933
spec 7924 67 7925
spec 7934 7890 7935
subst 7896 7898 7739 7931 7936
* 580 0
+ 7711 7938
+ 7736 7939
+ 7755 7726
= 7941 7908
= 7726 0
+ 67 6524
+ 7711 7944
+ 7753 6939
+ 7716 7946
= 7947 0
+ 7711 6524
+ 67 7949
+ 7716 6939
+ 7753 7951
= 7952 7763
= 7766 7839
spec 18 7711 375
spec 7954 6524 7955
refl 7950
law 7957
subst 7953 7949 7890 7956 7958
+ 7716 7763
= 7960 7781
spec 7773 67 7774
spec 7961 6524 7962
subst 7948 7950 7891 7959 7963
= 7726 7766
= 7725 0
* 7744 0
* 7746 8
= 7968 0
+ 62 238
+ 72 6018
= 7971 0
+ 67 238
+ 7753 6018
= 7974 7763
refl 7973
law 7976
subst 7975 238 6524 6988 7977
+ 0 6018
= 7971 7979
refl 7970
law 7981
subst 7980 62 67 7844 7982
subst 7972 7973 7944 7978 7983
spec 7862 0 7868
subst 7969 7970 7944 7984 7985
= 7725 67
refl 7938
law 7988
subst 7987 580 7744 7883 7989
subst 7966 7967 7944 7986 7990
refl 7939
law 7992
subst 7965 7938 7944 7991 7993
subst 7943 7945 7891 7964 7994
refl 7940
law 7996
subst 7942 7939 7891 7995 7997
+ 0 7726
= 7727 7999
+ 7699 7939
refl 8001
law 8002
subst 8000 7699 7736 7810 8003
subst 7735 7940 7892 7998 8004
subst 7735 7892 7739 7937 8005
subst 7735 7739 7740 7889 8006
subst 7729 105 20 7734 8007
subst 7719 580 119 7724 8008
mp 7714 7715 8009
intro 8010
mp 7710 375 8011
intro 8012
gen 8013
mp 108 375 8014
intro 8015
dne 8016
mp 7704 375 8017
intro 8018
gen 8019
mp 123 375 8020
intro 8021
dne 8022
intro 8023
intro 8024
gen 8025
gen 8026
gen 8027
gen 8028
mp 150 7698 8029
intro 8030
+ 231 104
+ 8032 0
= 8033 125
imp 8034 86
all 8035
imp 8036 86
+ 230 119
+ 8038 0
= 8039 8032
imp 8040 86
all 8041
imp 8042 86
+ 8032 11
= 8044 125
spec 8041 11 375
+ 8038 21
= 8047 7156
= 8047 2517
= 8047 0
+ 104 231
+ 8 8051
+ 0 8052
+ 580 105
+ 594 7269
= 0 8055
= 8055 0
+ 7744 7156
+ 7746 7747
= 8059 0
+ 0 8051
+ 8 8061
spec 7566 0 7567
spec 35 8051 8063
+ 231 7156
+ 8 8065
+ 230 7747
+ 20 8067
= 8068 28
= 8067 0
+ 0 8032
+ 8 8038
= 8072 11
spec 7881 104 7882
refl 8071
law 8075
subst 8073 8032 8051 8074 8076
+ 460 11
+ 8 7006
= 8078 8079
all 8080
spec 37 231 375
spec 8081 0 8082
spec 7056 104 8083
subst 8070 8071 8061 8077 8084
refl 8066
law 8086
subst 8069 8065 8061 8085 8087
+ 7746 0
+ 20 3822
= 8089 8090
+ 127 0
= 8092 7563
all 8093
spec 26 8 375
spec 8094 231 8095
spec 8091 7156 8096
subst 8060 8066 8062 8088 8097
subst 8060 8062 8053 8064 8098
+ 7744 105
+ 7746 7269
= 8101 8089
refl 8100
law 8103
subst 8102 105 7156 7272 8104
+ 0 7269
= 8055 8106
refl 8054
law 8108
subst 8107 580 7744 7883 8109
subst 8057 8100 8058 8105 8110
subst 8057 8058 8053 8099 8111
subst 8056 8054 8053 8112 8109
+ 8051 16
+ 119 230
+ 8115 7151
= 8116 0
+ 0 7744
+ 104 8118
+ 8 7746
+ 119 8120
= 8121 0
+ 104 7744
+ 0 8123
+ 119 7746
+ 8 8125
= 8126 11
+ 119 28
+ 20 120
= 8128 8129
spec 7282 8 7283
spec 8130 231 8131
refl 8124
law 8133
subst 8127 8123 8052 8132 8134
+ 119 11
+ 8 120
= 8136 8137
spec 7282 0 7283
spec 8138 7744 8139
subst 8122 8124 8053 8135 8140
+ 231 16
+ 104 8142
+ 230 7151
+ 119 8144
= 8145 120
= 8144 0
+ 0 580
+ 8 594
= 8149 11
refl 8148
law 8151
subst 8150 580 7744 7883 8152
spec 7056 8 8083
subst 8147 8148 8118 8153 8154
refl 8143
law 8156
subst 8146 8142 8118 8155 8157
+ 8115 0
+ 119 3822
= 8159 8160
= 2512 7279
all 8162
spec 26 104 375
spec 8163 231 8164
spec 8161 16 8165
subst 8117 8143 8119 8158 8166
subst 8117 8119 8053 8141 8167
+ 8051 11
+ 8115 21
= 8170 8159
refl 8169
law 8172
subst 8171 11 16 7526 8173
+ 0 21
= 8047 8175
refl 8044
law 8177
subst 8176 8032 8051 8074 8178
subst 8050 8169 8114 8174 8179
subst 8050 8114 8053 8168 8180
subst 8050 8053 8054 8113 8181
subst 8049 105 20 7734 8182
subst 8048 580 119 7724 8183
mp 8045 8046 8184
intro 8185
mp 8043 375 8186
intro 8187
gen 8188
mp 108 375 8189
intro 8190
dne 8191
mp 8037 375 8192
intro 8193
gen 8194
mp 123 375 8195
intro 8196
dne 8197
intro 8198
intro 8199
gen 8200
gen 8201
gen 8202
gen 8203
mp 137 8031 8204
intro 8205
= 120 20
imp 8207 86
all 8208
imp 8209 86
= 8136 20
spec 6323 11 375
+ 231 21
= 8213 0
= 8213 16
= 0 119
+ 231 20
= 0 8217
refl 7269
law 8219
subst 8218 7269 104 375 8220
refl 104
law 8222
subst 8216 104 7269 8221 8223
+ 0 7747
+ 7269 0
+ 8217 8
= 0 8227
= 8227 0
+ 7747 0
+ 20 231
+ 8231 8
= 8232 0
+ 8 5841
spec 35 119 8063
+ 20 580
= 8236 28
refl 8137
law 8238
subst 8237 120 5841 5845 8239
+ 8231 0
+ 20 369
= 8241 8242
spec 8094 119 8095
spec 8243 0 8244
subst 8233 8137 8234 8240 8245
subst 8233 8234 8225 8235 8246
= 8227 16
spec 5843 8 5844
refl 8226
law 8250
subst 8248 7269 7747 8249 8251
subst 8229 8230 8225 8247 8252
subst 8228 8226 8225 8253 8251
+ 119 16
+ 231 7151
= 8256 0
+ 8 8217
= 8258 11
refl 8106
law 8260
subst 8259 7269 7747 8249 8261
spec 7057 0 7058
spec 7281 8 8263
subst 8257 8106 8225 8262 8264
= 8213 369
refl 8136
law 8267
subst 8266 11 16 7526 8268
subst 8214 8255 8225 8265 8269
subst 8214 8225 8226 8254 8270
subst 8215 7269 104 8224 8271
subst 8214 105 20 7734 8272
mp 8211 8212 8273
intro 8274
mp 6325 375 8275
intro 8276
gen 8277
mp 108 375 8278
intro 8279
dne 8280
mp 8210 375 8281
intro 8282
gen 8283
mp 108 375 8284
intro 8285
dne 8286
intro 8287
intro 8288
gen 8289
gen 8290
gen 8291
mp 118 8206 8292
intro 8293
= 7135 0
spec 98 1 375
= 2043 0
subst 8297 8 0 375 7513
mp 8295 8296 8298
intro 8299
intro 8300
gen 8301
gen 8302
mp 103 8294 8303
intro 8304
spec 92 0 375
mp 6 8306 7114
intro 8307
gen 8308
mp 95 8305 8309
intro 8310
spec 87 1 375
mp 3 8312 1318
intro 8313
gen 8314
mp 90 8311 8315
intro 8316
* 212 8
= 8318 0
* 0 21
* 8 212
= 8321 0
+ 7841 67
+ 7711 7753
= 8324 0
+ 73 67
+ 140 7753
= 8327 6921
spec 69 0 375
spec 68 8 8329
refl 8326
law 8331
subst 8328 67 62 8330 8332
+ 0 7753
= 8324 8334
spec 68 20 8329
refl 8323
law 8337
subst 8335 7841 73 8336 8338
subst 8325 8326 80 8333 8339
* 8 105
+ 7711 62
= 8341 8342
spec 77 0 375
spec 76 20 8344
spec 8343 8 8345
subst 8322 8323 80 8340 8346
* 212 0
* 0 212
= 8348 8349
spec 69 21 375
spec 8350 0 8351
subst 8319 8320 80 8347 8352
gen 8353
gen 8354
gen 8355
mp 84 8317 8356
intro 8357
* 20 7493
* 20 176
+ 72 8360
= 8359 8361
imp 75 8362
all 8363
* 8 2
* 8 1
+ 62 8366
= 8365 8367
ind 75
* 20 7135
= 8370 0
= 72 0
+ 62 1
+ 72 1
+ 72 0
= 8374 8375
* 20 1
= 0 8377
mul0 8
law 8379
refl 8366
law 8381
subst 8378 8366 1 8380 8382
refl 8373
law 8384
subst 8376 1 8366 8383 8385
= 0 8374
add0 62
law 8388
subst 8387 8373 62 8389 8385
subst 8372 8373 8367 8386 8390
= 8370 73
refl 8365
law 8393
subst 8392 2 0 1318 8394
subst 8371 62 8367 8391 8395
mp 8368 8369 8396
* 104 7507
= 8398 0
* 20 12
s 21
* 104 8401
= 8402 0
+ 71 20
* 104 21
+ 8405 104
= 8406 0
+ 74 20
* 104 20
+ 8409 140
+ 8410 104
= 8411 0
+ 73 20
+ 72 8413
+ 140 104
+ 8409 8415
+ 8409 0
= 8416 8417
* 104 9
= 0 8419
mulS 20 0
law 8421
refl 8360
law 8423
subst 8420 8360 8413 8422 8424
refl 8414
law 8426
subst 8418 8413 8360 8425 8427
+ 8410 0
+ 8409 6921
= 8429 8430
+ 286 8
+ 8432 0
+ 286 11
= 8433 8434
all 8435
spec 26 72 375
spec 8436 73 8437
spec 8431 20 8438
subst 8412 8414 8361 8428 8439
= 8406 7156
refl 8404
law 8442
subst 8441 71 74 375 8443
subst 8407 8408 8361 8440 8444
mulS 20 11
law 8446
subst 8403 8404 8361 8445 8447
= 8398 324
addS 8 0
law 8450
refl 8359
law 8452
subst 8449 7493 12 8451 8453
subst 8399 8400 8361 8448 8454
intro 8455
gen 8456
mp 8364 8397 8457
gen 8458
gen 8459
mp 78 8358 8460
intro 8461
* 8 176
* 176 8
= 8463 8464
imp 68 8465
all 8466
* 0 1
= 8468 51
ind 68
= 8366 0
= 0 636
refl 51
law 8473
subst 8472 51 1 1306 8474
mul0 0
law 8476
subst 8471 1 51 8475 8477
mp 8469 8470 8478
* 20 9
= 8480 0
+ 62 8
+ 72 20
= 8483 0
+ 67 8
* 9 20
= 0 8486
spec 65 0 375
spec 64 8 8488
refl 8464
law 8490
subst 8487 8464 8485 8489 8491
= 8483 45
refl 8482
law 8494
subst 8493 62 67 375 8495
subst 8484 8485 8464 8492 8496
mulS 8 0
law 8498
subst 8481 8482 8464 8497 8499
intro 8500
gen 8501
mp 8467 8479 8502
gen 8503
mp 70 8462 8504
intro 8505
* 9 176
+ 8463 176
= 8507 8508
imp 64 8509
all 8510
* 176 1
+ 8468 1
= 8512 8513
ind 64
* 9 1
= 8516 0
+ 8366 1
= 0 8518
add0 8468
law 8520
refl 8513
law 8522
subst 8519 8513 8468 8521 8523
= 0 8366
refl 8468
law 8526
subst 8525 8468 1 8477 8527
subst 3392 8468 8513 8524 8528
mul0 176
law 8530
subst 8517 1 8513 8529 8531
mp 8514 8515 8532
* 151 9
= 8534 0
+ 61 9
+ 6354 151
= 8537 0
+ 63 9
+ 72 8
+ 8540 151
= 8541 0
+ 63 8
s 8543
+ 8540 20
s 8545
= 8546 0
+ 8482 0
s 8548
+ 8483 8
s 8550
= 8551 0
+ 8482 176
+ 8483 9
= 8554 7495
= 0 8480
refl 8463
law 8557
subst 8556 8463 8482 8499 8558
refl 8553
law 8560
subst 8555 8482 8463 8559 8561
= 0 8554
addS 8482 0
law 8564
subst 8563 8553 8549 8565 8561
subst 8552 8553 8508 8562 8566
= 8546 176
+ 8540 0
+ 8375 8
= 8569 8570
+ 8409 8
+ 8572 0
+ 8417 8
= 8573 8574
all 8575
spec 32 62 375
spec 8576 0 8577
spec 8571 8 8578
refl 8544
law 8580
subst 8568 8543 8548 8579 8581
subst 8547 8549 8508 8567 8582
addS 63 8
law 8584
subst 8542 8544 8508 8583 8585
= 8537 7499
refl 8536
law 8588
subst 8587 61 63 375 8589
subst 8538 8539 8508 8586 8590
mulS 9 0
law 8592
subst 8535 8536 8508 8591 8593
intro 8594
gen 8595
mp 8511 8533 8596
gen 8597
mp 66 8506 8598
intro 8599
* 54 176
= 8601 176
imp 59 8602
all 8603
* 54 1
= 8605 1
ind 59
mul0 54
law 8608
mp 8606 8607 8609
* 54 9
= 8611 0
+ 992 54
= 8613 0
s 953
+ 992 1
s 8616
= 8617 0
s 58
s 992
= 8620 176
refl 8619
law 8622
subst 8621 58 0 375 8623
= 8617 176
add0 58
law 8626
refl 8615
law 8628
subst 8625 953 58 8627 8629
subst 8618 8619 176 8624 8630
addS 58 1
law 8632
subst 8614 8615 176 8631 8633
mulS 54 0
law 8635
subst 8612 956 176 8634 8636
intro 8637
gen 8638
mp 8604 8610 8639
mp 60 8600 8640
intro 8641
* 8 54
= 8643 0
+ 8468 0
+ 8366 8
= 8646 0
= 8646 16
refl 8645
law 8649
subst 8648 8468 1 8477 8650
subst 8647 5 0 7114 8651
mulS 0 1
law 8653
subst 8644 8645 0 8652 8654
gen 8655
mp 57 8642 8656
intro 8657
* 1 176
= 8659 1
imp 52 8660
all 8661
* 1 1
= 8663 1
ind 52
mul0 1
law 8666
mp 8664 8665 8667
* 1 9
= 8669 0
+ 636 1
= 8671 0
add0 51
law 8673
subst 8672 51 1 375 8674
mulS 1 0
law 8676
subst 8670 1190 1 8675 8677
intro 8678
gen 8679
mp 8662 8668 8680
mp 53 8658 8681
intro 8682
= 105 28
imp 8684 5976
= 120 11
imp 8686 6050
all 8687
spec 43 20 375
spec 8688 8 8689
spec 8685 0 8690
= 127 0
= 7605 0
spec 17 8 7129
subst 8693 16 11 8694 375
subst 8692 45 11 8695 7648
mp 39 8691 8696
intro 8697
gen 8698
gen 8699
gen 8700
mp 50 8683 8701
intro 8702
+ 20 176
= 8704 7493
imp 8705 40
imp 41 8706
all 8707
= 7135 2
imp 8709 96
ind 41
subst 8297 2 0 1318 375
subst 211 7135 0 8712 7516
intro 8713
mp 8710 8711 8714
= 7600 12
inj 28 11
law 8717
+ 104 9
= 8719 0
subst 8720 7493 12 8451 375
= 0 8719
addS 20 0
law 8723
refl 8704
law 8725
subst 8722 8704 7600 8724 8726
subst 7603 8704 12 8721 8727
mp 8716 8718 8728
mp 39 375 8729
intro 8730
intro 8731
gen 8732
mp 8708 8715 8733
gen 8734
gen 8735
mp 44 8703 8736
intro 8737
+ 104 21
= 8739 0
+ 212 8
= 8741 0
+ 7151 0
+ 5912 0
+ 20 105
= 8744 8745
spec 8094 20 8095
spec 8746 0 8747
= 8741 16
spec 7616 8 7617
refl 22
law 8751
subst 8749 21 7151 8750 8752
subst 8742 8743 34 8748 8753
= 0 8741
+ 104 28
= 578 8756
= 8226 8136
all 8758
spec 26 20 375
spec 8759 8 8760
spec 8757 0 8761
subst 8755 22 23 8762 8752
subst 8740 22 34 8754 8763
gen 8764
gen 8765
gen 8766
mp 38 8738 8767
intro 8768
+ 20 16
+ 127 20
= 0 8771
spec 8759 0 8760
spec 8093 8 8773
refl 29
law 8775
subst 8772 29 8770 8774 8776
= 8739 105
refl 23
law 8779
subst 8778 11 16 7526 8780
subst 8740 8770 29 8777 8781
subst 8742 23 29 8782 8762
gen 8783
gen 8784
gen 8785
mp 33 8769 8786
intro 8787
+ 21 176
+ 20 7493
= 8789 8790
imp 24 8791
all 8792
+ 11 1
+ 8 2
= 8794 8795
ind 24
+ 21 1
= 8798 0
= 21 28
= 0 7135
refl 2
law 8802
subst 8801 2 0 1318 8803
refl 11
law 8805
subst 8800 0 2 8804 8806
add0 11
law 8808
subst 8799 11 8795 8807 8809
mp 8796 8797 8810
+ 212 9
= 8812 0
s 22
s 8741
= 8815 0
s 23
s 8739
= 8818 0
+ 20 12
+ 104 8401
= 8821 105
= 0 7507
subst 8823 7493 12 8451 7573
refl 8820
law 8825
subst 8822 12 7493 8824 8826
= 0 8821
addS 20 11
law 8829
subst 8828 8820 8817 8830 8826
subst 8819 8820 8790 8827 8831
= 8815 176
refl 8814
law 8834
subst 8833 22 23 375 8835
subst 8816 8817 8790 8832 8836
addS 21 0
law 8838
subst 8813 8814 8790 8837 8839
intro 8840
gen 8841
mp 8793 8811 8842
gen 8843
gen 8844
mp 27 8788 8845
intro 8846
+ 176 8
= 7493 8848
imp 17 8849
all 8850
= 2 5
ind 17
+ 1 8
= 0 8854
refl 5
law 8856
subst 8855 5 0 7114 8857
subst 8295 0 5 8858 1318
mp 8852 8853 8859
= 8401 0
s 16
+ 9 20
= 0 8863
spec 14 0 375
spec 13 8 8865
refl 8848
law 8867
subst 8864 8848 8862 8866 8868
= 8401 176
refl 12
law 8871
subst 8870 11 16 375 8872
subst 8861 8862 8848 8869 8873
subst 7508 12 8848 8874 8451
intro 8875
gen 8876
mp 8851 8860 8877
gen 8878
mp 19 8847 8879
intro 8880
+ 9 176
s 7493
= 8882 8883
imp 13 8884
all 8885
+ 176 1
= 8887 7134
ind 13
+ 9 1
= 8890 0
subst 7447 0 2 8804 7469
add0 176
law 8893
subst 8891 176 7134 8892 8894
mp 8888 8889 8895
+ 151 9
= 8897 0
s 10
s 7509
= 8900 0
s 12
s 8401
= 8903 176
refl 8902
law 8905
subst 8904 12 7493 8824 8906
= 8900 176
refl 8899
law 8909
subst 8908 10 12 375 8910
subst 8901 8902 8883 8907 8911
addS 9 0
law 8913
subst 8898 8899 8883 8912 8914
intro 8915
gen 8916
mp 8886 8896 8917
gen 8918
mp 15 8881 8919
intro 8920
+ 1 176
= 8922 176
imp 6 8923
all 8924
ind 6
mp 777 8926 1324
+ 1 9
= 8928 0
s 5
s 8854
= 8931 176
refl 8930
law 8933
subst 8932 5 0 375 8934
addS 1 0
law 8936
subst 8929 8930 176 8935 8937
intro 8938
gen 8939
mp 8925 8927 8940
mp 7 8921 8941
intro 8942
gen 1318
mp 4 8943 8944"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((((n0 = 0) → (n3 = (n1 + n2))) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n0) → False)) → False) → ((((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((n0 * n5) + n3) = (n1 + n2)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (n1 + n2)) → False)) → False) → ((n0 + n4) = (n1 + n2))) → ((((∀ n5 : Nat, ((((n1 + n2) + n5) = n0) → False)) → False) → (n4 = 0)) → False)) → False) → (((((∀ n5 : Nat, (((n0 + n5) = (n1 + n2)) → False)) → False) → (n3 = n4)) → ((((∀ n5 : Nat, ((((Nat.succ (n1 + n2)) + n5) = n0) → False)) → False) → (n3 = (n1 + n2))) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((((n0 = 0) → (n3 = (n1 + n2))) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n0)) ∧ (∃ n5 : Nat, (((n0 * n5) + n3) = (n1 + n2)))))) → ((((∃ n5 : Nat, ((n0 + n5) = (n1 + n2))) → ((n0 + n4) = (n1 + n2))) ∧ ((∃ n5 : Nat, (((n1 + n2) + n5) = n0)) → (n4 = 0))) → (((∃ n5 : Nat, ((n0 + n5) = (n1 + n2))) → (n3 = n4)) ∧ ((∃ n5 : Nat, (((Nat.succ (n1 + n2)) + n5) = n0)) → (n3 = (n1 + n2))))))))))))) :=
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
