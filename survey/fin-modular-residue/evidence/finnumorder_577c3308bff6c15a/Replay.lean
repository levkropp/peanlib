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
  peanis_table% "v n1
v n0
+ 0 1
z
= 2 3
bot
imp 4 5
all 6
imp 7 5
= 1 3
imp 8 9
imp 9 8
imp 11 5
imp 10 12
imp 13 5
all 14"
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
imp 158 88
imp 92 171
all 172
all 173
= 10 20
imp 175 83
all 176
imp 177 83
imp 154 178
all 179
all 180
imp 166 83
imp 182 158
all 183
all 184
= 96 8
= 20 0
+ 96 20
= 188 11
imp 187 189
imp 186 190
all 191
all 192
all 193
all 194
+ 54 0
= 147 196
all 197
* 1 20
+ 199 0
= 8 200
imp 88 201
all 202
all 203
all 204
v n6
v n5
+ 206 207
= 208 20
+ 111 96
= 210 8
* 206 0
+ 212 111
* 207 0
+ 214 96
+ 213 215
+ 70 8
= 216 217
imp 211 218
imp 209 219
all 220
all 221
all 222
all 223
all 224
all 225
all 226
= 11 1
imp 228 83
all 229
imp 230 83
imp 145 231
imp 231 145
hyp
spec 173 0 234
spec 172 1 235
= 196 8
imp 237 83
all 238
imp 239 83
imp 240 83
imp 241 231
spec 184 1 234
spec 242 0 243
+ 1 8
s 245
+ 246 0
= 247 245
imp 248 83
all 249
imp 250 83
spec 143 5 234
+ 8 54
+ 253 0
= 254 245
imp 255 83
all 256
imp 257 83
= 247 253
imp 259 83
all 260
imp 261 83
+ 1 20
s 263
+ 264 0
+ 20 54
= 265 266
imp 267 83
all 268
imp 269 83
+ 266 0
= 271 8
imp 272 83
all 273
imp 274 83
= 265 8
imp 276 83
all 277
imp 278 83
imp 275 279
imp 270 280
+ 1 96
s 282
+ 283 0
= 284 20
imp 285 83
all 286
imp 287 83
= 284 8
imp 289 83
all 290
imp 291 83
imp 92 292
imp 288 293
all 294
+ 0 54
s 5
spec 109 297 234
spec 295 296 298
spec 281 5 299
+ 297 1
= 301 296
spec 260 1 234
+ 246 1
= 304 0
+ 55 54
= 0 253
= 253 0
+ 55 1
+ 51 54
+ 309 310
+ 1 54
= 312 54
+ 54 1
= 314 54
= 311 306
imp 313 316
imp 315 317
= 312 8
+ 55 8
= 311 320
imp 319 321
imp 315 322
all 323
= 314 20
= 311 217
imp 319 326
imp 325 327
all 328
all 329
= 282 8
+ 51 96
+ 309 332
= 333 217
imp 331 334
imp 325 335
all 336
all 337
all 338
+ 55 111
+ 340 332
= 341 217
imp 211 342
imp 325 343
all 344
all 345
all 346
all 347
+ 54 207
= 349 20
+ 340 215
= 351 217
imp 211 352
imp 350 353
all 354
all 355
all 356
all 357
all 358
spec 226 54 234
spec 359 1 360
spec 348 1 361
spec 339 54 362
spec 330 54 363
spec 324 54 364
spec 318 0 365
spec 3 54 234
mp 315 366 367
spec 6 54 234
mp 313 368 369
= 54 310
= 0 309
* 54 8
+ 373 1
= 8 374
= 54 0
+ 374 0
= 253 377
imp 376 378
imp 375 379
= 266 11
imp 376 381
imp 40 382
all 383
spec 194 0 234
spec 193 54 385
spec 384 309 386
spec 380 310 387
= 0 374
= 374 0
add0 0
law 391
= 374 2
spec 56 0 234
refl 309
law 395
subst 393 55 0 394 396
subst 390 2 0 392 397
subst 389 309 0 398 396
mp 372 388 399
= 314 0
+ 51 1
+ 310 402
+ 1 1
= 404 1
= 403 310
imp 315 406
imp 405 407
= 314 8
+ 51 8
= 403 410
imp 409 411
imp 405 412
all 413
= 404 20
= 403 217
imp 409 416
imp 415 417
all 418
all 419
+ 54 96
= 421 8
+ 310 332
= 423 217
imp 422 424
imp 415 425
all 426
all 427
all 428
+ 51 111
+ 430 332
= 431 217
imp 211 432
imp 415 433
all 434
all 435
all 436
all 437
+ 1 207
= 439 20
+ 430 215
= 441 217
imp 211 442
imp 440 443
all 444
all 445
all 446
all 447
all 448
spec 226 1 234
spec 449 1 450
spec 438 54 451
spec 429 1 452
spec 420 1 453
spec 414 54 454
spec 408 0 455
spec 3 1 234
mp 405 456 457
mp 315 458 367
= 1 402
* 1 8
+ 461 54
= 54 462
= 1 0
+ 462 0
= 314 465
imp 464 466
imp 463 467
= 54 8
= 314 11
imp 464 470
imp 469 471
all 472
+ 54 20
= 474 11
imp 187 475
imp 469 476
all 477
all 478
spec 194 54 234
spec 479 1 480
spec 473 310 481
spec 468 402 482
= 54 54
+ 461 0
= 54 485
imp 376 486
spec 204 0 234
spec 203 54 488
spec 487 54 489
refl 54
law 491
mp 484 490 492
mp 371 483 493
= 1 1
= 1 485
imp 464 496
spec 203 1 488
spec 497 1 498
refl 1
law 500
mp 495 499 501
mp 460 494 502
subst 401 403 310 459 503
spec 197 1 234
subst 376 314 310 504 505
mp 371 400 506
subst 308 311 306 370 507
refl 296
law 509
subst 307 296 306 508 510
+ 306 402
= 512 306
imp 315 513
imp 315 514
= 512 320
imp 409 516
imp 315 517
all 518
= 512 217
imp 409 520
imp 325 521
all 522
all 523
+ 306 332
= 525 217
imp 422 526
imp 325 527
all 528
all 529
all 530
spec 348 54 361
spec 531 1 532
spec 524 54 533
spec 519 54 534
spec 515 0 535
mp 315 536 367
mp 315 537 367
= 297 306
+ 373 54
= 246 540
+ 540 0
= 304 542
imp 464 543
imp 541 544
= 264 8
+ 264 1
= 547 11
imp 464 548
imp 546 549
all 550
= 283 8
+ 283 20
= 553 11
imp 187 554
imp 552 555
all 556
all 557
spec 194 297 234
spec 558 1 559
spec 551 306 560
spec 545 402 561
= 246 0
+ 54 5
+ 54 245
= 565 0
+ 310 309
= 567 306
imp 315 568
imp 313 569
= 567 320
imp 409 571
imp 313 572
all 573
= 312 20
= 567 217
imp 409 576
imp 575 577
all 578
all 579
+ 55 96
+ 310 581
= 582 217
imp 422 583
imp 575 584
all 585
all 586
all 587
+ 430 581
= 589 217
imp 211 590
imp 575 591
all 592
all 593
all 594
all 595
spec 449 54 450
spec 596 54 597
spec 588 1 598
spec 580 54 599
spec 574 54 600
spec 570 0 601
mp 313 602 369
mp 315 603 367
= 5 309
= 245 0
= 565 465
imp 606 607
imp 463 608
= 263 0
+ 54 263
= 611 11
imp 610 612
imp 469 613
all 614
spec 479 5 480
spec 615 310 616
spec 609 309 617
mp 371 618 493
+ 402 309
= 620 309
imp 405 621
imp 313 622
= 404 8
= 620 320
imp 624 625
imp 313 626
all 627
= 620 217
imp 624 629
imp 575 630
all 631
all 632
+ 402 581
= 634 217
imp 331 635
imp 575 636
all 637
all 638
all 639
spec 596 1 597
spec 640 1 641
spec 633 54 642
spec 628 1 643
spec 623 0 644
mp 313 645 369
mp 405 646 457
+ 461 1
= 1 648
+ 648 0
= 245 650
imp 88 651
imp 649 652
= 1 8
= 263 11
imp 187 655
imp 654 656
all 657
all 658
spec 194 1 234
spec 659 0 660
spec 658 402 661
spec 653 309 662
mp 460 663 502
mp 372 664 399
subst 606 620 309 647 665
mp 605 619 666
subst 566 567 306 604 667
spec 197 5 234
subst 563 564 306 668 669
mp 539 562 670
mp 460 671 502
subst 305 512 306 538 672
subst 305 306 296 511 673
mp 302 303 674
intro 675
mp 262 300 676
= 28 1
imp 678 83
all 679
imp 680 83
= 271 245
imp 682 83
all 683
imp 684 83
imp 240 685
imp 681 686
= 97 1
imp 688 83
all 689
imp 690 83
+ 188 0
= 692 245
imp 693 83
all 694
imp 695 83
imp 92 696
imp 691 697
all 698
spec 128 0 234
spec 127 1 700
spec 699 54 701
spec 687 0 702
mp 231 703 234
mp 240 704 234
mp 258 677 705
mp 251 252 706
intro 707
mp 241 244 708
mp 231 236 709
= 10 1
imp 711 83
all 712
imp 713 83
imp 714 83
spec 184 0 234
spec 183 1 716
= 196 1
imp 718 83
all 719
imp 720 83
spec 143 1 234
= 196 9
imp 723 83
all 724
imp 725 83
= 196 130
imp 727 83
all 728
imp 729 83
imp 166 240
imp 730 731
= 196 20
imp 733 83
all 734
imp 735 83
imp 92 240
imp 736 737
all 738
spec 109 54 234
spec 739 147 740
spec 732 1 741
= 196 147
spec 724 0 234
+ 54 8
= 745 0
= 0 9
= 9 0
= 745 465
imp 88 749
imp 463 750
spec 479 0 480
spec 478 310 752
spec 751 309 753
mp 371 754 493
mp 372 755 399
subst 746 567 306 604 756
spec 197 0 234
subst 748 196 306 757 758
refl 147
law 760
subst 747 147 306 759 761
mp 371 754 506
mp 372 763 399
subst 746 567 306 604 764
subst 746 306 147 762 765
mp 743 744 766
intro 767
mp 726 742 768
mp 714 769 234
mp 721 722 770
intro 771
mp 715 717 772
mp 86 710 773
intro 774
mp 233 234 775
spec 94 0 234
spec 93 1 777
mp 145 778 234
mp 231 703 779
mp 240 780 234
mp 258 677 781
mp 251 252 782
intro 783
mp 241 244 784
intro 785
mp 232 776 786
intro 787
gen 788
intro 789
v n7
* 791 8
+ 792 207
* 206 8
+ 794 111
+ 793 795
= 796 0
* 208 0
+ 798 210
+ 791 206
* 800 8
+ 207 111
+ 801 802
= 803 0
+ 70 210
* 96 8
+ 806 802
+ 806 0
= 807 808
refl 805
law 810
subst 809 210 8 234 811
+ 64 802
= 803 813
refl 799
law 815
subst 814 208 20 234 816
subst 804 805 217 812 817
* 0 207
* 0 206
+ 96 111
+ 820 821
+ 819 822
= 0 803
+ 819 820
+ 825 821
* 8 206
* 8 791
+ 827 828
+ 829 0
+ 828 0
+ 827 831
= 830 832
* 20 791
+ 834 8
+ 835 0
+ 834 11
= 836 837
all 838
spec 26 819 234
spec 839 820 840
spec 833 821 841
+ 825 210
+ 829 802
= 844 830
+ 207 0
+ 0 207
= 846 847
spec 18 111 234
spec 848 96 849
refl 843
law 851
subst 845 210 821 850 852
+ 0 802
= 803 854
= 801 0
+ 207 206
* 857 0
+ 206 791
* 859 8
= 860 0
+ 214 212
+ 794 792
= 863 0
+ 819 212
+ 827 792
+ 827 0
= 866 867
* 791 0
* 0 791
= 869 870
spec 66 206 234
spec 871 0 872
refl 865
law 874
subst 868 212 820 873 875
+ 0 792
= 863 877
= 212 820
spec 66 207 234
spec 879 0 880
refl 862
law 882
subst 878 214 819 881 883
subst 864 865 825 876 884
* 859 0
+ 212 869
= 886 887
+ 791 8
* 889 0
+ 869 59
= 890 891
all 892
spec 80 207 234
spec 893 206 894
spec 888 0 895
subst 861 862 825 885 896
= 801 64
+ 791 0
+ 0 791
= 899 900
spec 18 206 234
spec 901 207 902
refl 798
law 904
subst 898 208 857 903 905
subst 856 858 825 897 906
subst 855 798 825 907 816
subst 804 843 826 853 908
subst 804 826 823 842 909
subst 824 799 823 910 816
+ 820 111
+ 819 96
+ 912 913
+ 828 207
+ 827 111
+ 915 916
= 917 0
+ 819 821
+ 820 919
+ 828 867
= 921 832
v n8
* 20 923
+ 924 11
+ 924 0
+ 8 926
= 925 927
all 928
spec 37 820 234
spec 929 819 930
spec 922 821 931
+ 111 913
+ 820 933
+ 207 916
+ 828 935
= 936 831
= 935 0
+ 819 210
+ 827 802
= 940 867
refl 939
law 942
subst 941 210 821 850 943
+ 207 867
+ 827 846
= 945 946
+ 206 11
+ 206 0
+ 8 949
= 948 950
all 951
spec 37 111 234
spec 952 819 953
spec 947 96 954
subst 938 939 919 944 955
refl 934
law 957
subst 937 933 919 956 958
+ 915 0
+ 828 846
= 960 961
+ 924 8
+ 963 0
= 964 925
all 965
spec 26 820 234
spec 966 111 967
spec 962 913 968
subst 918 934 920 959 969
subst 918 920 823 932 970
+ 912 215
+ 915 795
= 973 960
+ 0 111
= 795 975
refl 215
law 977
subst 976 214 819 881 978
refl 972
law 980
subst 974 215 913 979 981
+ 0 795
= 796 983
= 793 847
refl 213
law 986
subst 985 212 820 873 987
refl 216
law 989
subst 984 213 912 988 990
subst 797 972 914 982 991
subst 797 914 823 971 992
subst 797 823 799 911 993
subst 797 799 217 818 994
intro 995
intro 996
gen 997
gen 998
gen 999
gen 1000
gen 1001
gen 1002
gen 1003
mp 227 790 1004
intro 1005
* 1 96
+ 1007 8
= 0 1008
= 1008 0
spec 6 0 234
= 1008 16
spec 52 20 234
refl 200
law 1014
subst 1012 199 1 1013 1015
subst 1010 5 0 1011 1016
subst 1009 200 0 1017 1015
subst 187 0 200 1018 234
intro 1019
gen 1020
gen 1021
gen 1022
mp 205 1006 1023
intro 1024
spec 18 0 234
spec 17 54 1026
s 2
+ 8 1
s 1029
= 1030 147
refl 1028
law 1032
subst 1031 2 0 392 1033
addS 0 1
law 1035
subst 308 1028 147 1034 1036
subst 307 296 147 1037 510
subst 748 296 196 1027 1038
gen 1039
mp 198 1025 1040
intro 1041
= 210 0
+ 8 20
+ 20 96
= 1045 28
refl 1044
law 1047
subst 1046 20 0 234 1048
+ 0 96
= 210 1050
refl 188
law 1052
subst 1051 96 8 234 1053
subst 1043 1044 11 1049 1054
intro 1055
intro 1056
gen 1057
gen 1058
gen 1059
gen 1060
mp 195 1042 1061
intro 1062
imp 158 83
spec 180 0 234
spec 179 8 1065
mp 1064 1066 234
mp 166 234 1067
intro 1068
dne 1069
intro 1070
gen 1071
gen 1072
mp 185 1063 1073
intro 1074
= 0 8
imp 1076 83
spec 169 0 234
spec 168 8 1078
imp 105 83
= 11 96
imp 1081 83
all 1082
imp 1083 83
imp 1080 1084
spec 160 8 234
spec 1085 0 1086
mp 154 1087 234
mp 158 1079 1088
imp 187 105
spec 94 8 234
spec 1090 0 1091
refl 0
law 1093
subst 1076 0 8 234 1094
mp 88 1092 1095
mp 92 234 1096
intro 1097
mp 1077 1089 1098
intro 1099
gen 1100
gen 1101
mp 181 1075 1102
intro 1103
= 131 20
imp 1105 83
all 1106
imp 1107 83
spec 143 8 234
s 96
+ 1110 0
= 1111 20
imp 1112 83
all 1113
imp 1114 83
= 1111 8
imp 1116 83
all 1117
imp 1118 83
imp 92 1119
imp 1115 1120
s 111
+ 1122 0
= 1123 20
imp 1124 83
all 1125
imp 1126 83
= 1123 8
imp 1128 83
all 1129
imp 1130 83
imp 92 1131
imp 1127 1132
all 1133
spec 109 9 234
spec 1134 0 1135
spec 1121 8 1136
imp 187 83
imp 1138 1119
imp 105 1139
spec 169 8 234
spec 1140 0 1141
mp 92 1142 234
mp 162 1143 234
mp 166 1137 1144
mp 158 1145 234
mp 1108 1109 1146
intro 1147
dne 1148
intro 1149
intro 1150
gen 1151
gen 1152
mp 174 1104 1153
intro 1154
spec 152 0 234
mp 146 1156 234
= 1123 96
imp 1158 83
all 1159
imp 1160 83
spec 1159 0 234
+ 1122 8
= 1163 0
= 0 96
= 0 117
refl 119
law 1167
subst 1166 119 20 234 1168
refl 20
law 1170
subst 1165 20 119 1169 1171
= 1163 112
= 0 20
refl 8
law 1175
subst 1174 8 147 234 1176
+ 54 1050
+ 96 147
+ 111 9
= 0 1180
= 1180 0
+ 96 196
+ 111 745
= 1184 0
+ 54 97
+ 111 8
+ 54 1187
= 1188 196
= 112 975
spec 18 96 234
spec 1190 0 1191
refl 1186
law 1193
subst 1189 97 1050 1192 1194
+ 111 196
+ 54 112
= 1196 1197
+ 207 11
+ 8 846
= 1199 1200
all 1201
spec 37 96 234
spec 1202 54 1203
spec 1198 0 1204
subst 1185 1186 1178 1195 1205
= 1180 112
refl 1179
law 1208
subst 1207 147 196 1039 1209
subst 1182 1183 1178 1206 1210
subst 1181 1179 1178 1211 1209
+ 421 0
+ 54 111
+ 1214 8
= 1215 0
+ 1214 0
= 1217 1197
+ 745 0
+ 54 11
= 1219 1220
all 1221
spec 26 54 234
spec 1222 96 1223
spec 1218 0 1224
subst 1216 1186 1178 1195 1225
= 1163 16
= 1122 0
+ 96 54
spec 1190 54 1191
+ 111 54
= 0 1231
= 1231 0
+ 96 1
s 1234
+ 111 1
s 1236
= 1237 147
add0 96
law 1239
refl 1235
law 1241
subst 1238 1234 96 1240 1242
addS 96 1
law 1244
subst 1233 1235 1110 1243 1245
refl 1229
law 1247
subst 1232 1229 1110 1246 1248
subst 1228 1229 421 1230 1249
refl 1111
law 1251
subst 1227 1110 421 1250 1252
subst 1164 1213 1178 1226 1253
subst 1164 1178 1179 1212 1254
subst 1173 147 8 1177 1255
subst 1164 119 20 1172 1256
mp 1112 1162 1257
intro 1258
mp 1161 234 1259
intro 1260
gen 1261
mp 150 1157 1262
intro 1263
dne 1264
mp 1115 234 1265
intro 1266
= 96 0
= 96 97
subst 1076 0 1 234 1094
= 0 1234
+ 20 1
add0 20
law 1273
refl 1272
law 1275
subst 1271 1272 20 1274 1276
subst 1269 1 0 1270 1277
subst 1268 28 8 234 1278
mp 40 234 1279
intro 1280
dne 1281
mp 1115 234 1282
intro 1283
mp 146 1267 1284
intro 1285
dne 1286
mp 1115 234 1287
intro 1288
gen 1289
mp 91 234 1290
intro 1291
dne 1292
intro 1293
intro 1294
gen 1295
gen 1296
mp 170 1155 1297
intro 1298
= 11 130
imp 1300 83
all 1301
imp 1302 83
imp 182 1303
all 1304
imp 160 1305
all 1306
imp 86 83
imp 1308 231
all 1309
ind 160
spec 86 0 234
mp 86 234 1312
intro 1313
dne 1314
intro 1315
gen 1316
mp 1310 1311 1317
= 28 1110
imp 1319 83
all 1320
imp 1321 83
= 11 1122
imp 1323 83
all 1324
imp 1325 83
spec 137 0 234
spec 136 20 1327
= 112 8
imp 1329 83
all 1330
imp 1331 83
imp 1332 83
= 11 111
imp 1334 83
all 1335
imp 1336 83
imp 1333 1337
spec 1338 0 234
= 1123 9
imp 1340 83
all 1341
imp 1342 83
imp 1332 1343
spec 137 20 234
spec 1344 0 1345
mp 105 1346 234
subst 1131 147 8 1177 1347
mp 1115 234 1348
intro 1349
mp 1080 1339 1350
mp 1084 1328 1351
subst 1326 147 8 1177 1352
mp 1322 234 1353
intro 1354
gen 1355
mp 150 1157 1356
intro 1357
dne 1358
mp 1303 234 1359
intro 1360
= 11 1110
imp 1362 83
all 1363
imp 1364 83
spec 86 9 234
subst 1365 1 0 1270 1366
mp 1303 234 1367
intro 1368
mp 146 1361 1369
intro 1370
dne 1371
intro 1372
gen 1373
intro 1374
gen 1375
mp 1307 1318 1376
mp 161 1299 1377
intro 1378
= 147 1
imp 1380 83
= 9 147
imp 1382 83
all 1383
imp 1384 83
imp 1381 1385
imp 152 1386
all 1387
imp 495 83
= 1 147
imp 1390 83
all 1391
imp 1392 83
imp 1389 1393
ind 152
mp 495 234 501
intro 1396
dne 1397
intro 1398
mp 1394 1395 1399
= 147 147
spec 1383 0 234
mp 1401 1402 761
intro 1403
intro 1404
intro 1405
gen 1406
mp 1388 1400 1407
mp 153 1379 1408
intro 1409
nz 0
law 1411
+ 8 147
= 1413 1029
+ 0 9
= 1415 2
= 9 1
imp 1416 1417
+ 0 130
= 1419 16
= 130 8
imp 1420 1421
all 1422
spec 49 147 234
spec 1423 1 1424
spec 1418 8 1425
+ 20 9
= 1427 0
+ 130 8
= 1429 0
= 0 1272
add0 8
law 1432
refl 1029
law 1434
subst 1431 1029 8 1433 1435
subst 1430 8 1029 1436 234
+ 54 16
= 0 1429
+ 474 8
= 1440 0
+ 54 21
= 1442 196
= 28 45
spec 18 8 234
spec 1444 0 1445
refl 1220
law 1447
subst 1443 11 16 1446 1448
+ 474 0
+ 54 28
= 1450 1451
spec 1222 8 1223
spec 1452 0 1453
subst 1441 1220 1438 1449 1454
= 1429 16
= 130 0
spec 1444 54 1445
= 0 266
= 266 0
s 1272
= 1461 147
refl 1030
law 1463
subst 1462 1029 8 1433 1464
addS 8 1
law 1466
subst 1460 1030 9 1465 1467
refl 253
law 1469
subst 1459 253 9 1468 1470
subst 1457 253 745 1458 1471
refl 10
law 1473
subst 1456 9 745 1472 1474
subst 1430 1219 1438 1455 1475
subst 1439 10 1438 1476 1474
+ 8 196
+ 20 745
= 1479 0
+ 20 196
= 1481 1451
+ 96 11
+ 8 97
= 1483 1484
all 1485
spec 37 8 234
spec 1486 54 1487
spec 1482 0 1488
subst 1480 1220 1438 1449 1489
= 1427 28
refl 1413
law 1492
subst 1491 147 196 1039 1493
subst 1428 1478 1438 1490 1494
subst 1428 1438 10 1477 1495
subst 1428 10 1029 1437 1496
mp 1414 1426 1497
mp 1380 1412 1498
mp 83 234 1499
intro 1500
gen 1501
mp 141 234 1502
intro 1503
dne 1504
intro 1505
gen 1506
mp 144 1410 1507
intro 1508
= 1111 130
imp 1510 83
all 1511
imp 1512 83
spec 1511 0 234
+ 1110 8
= 1515 147
= 0 119
refl 28
law 1518
subst 1517 28 8 234 1519
subst 1174 8 28 1520 1176
= 1515 0
+ 54 45
s 28
s 119
= 0 1525
= 1525 0
+ 45 54
+ 8 96
+ 1529 54
= 1530 0
+ 0 474
= 1478 1220
spec 37 0 234
spec 36 54 1534
spec 1533 20 1535
+ 0 266
+ 8 1229
= 1538 11
= 97 1050
spec 18 20 234
spec 1540 54 1541
refl 1537
law 1543
subst 1539 266 474 1542 1544
+ 1529 0
= 1546 1484
spec 26 0 234
spec 25 20 1548
spec 1547 54 1549
subst 1531 1537 1532 1545 1550
subst 1531 1532 1523 1536 1551
s 45
= 0 1530
+ 45 1
s 1555
+ 1529 1
s 1557
= 1558 147
add0 45
law 1560
refl 1556
law 1562
subst 1559 1555 45 1561 1563
addS 45 1
law 1565
subst 1531 1556 1553 1564 1566
refl 1528
law 1568
subst 1554 1528 1553 1567 1569
= 1525 147
spec 1540 0 1541
refl 1524
law 1573
subst 1571 28 45 1572 1574
subst 1527 1553 1528 1570 1575
subst 1527 1528 1523 1552 1576
subst 1526 1524 1523 1577 1574
+ 421 8
= 1579 0
+ 54 119
= 1581 196
refl 1451
law 1583
subst 1582 28 45 1572 1584
= 1213 1186
spec 1222 20 1223
spec 1586 0 1587
subst 1580 1451 1523 1585 1588
= 1515 16
= 1110 0
= 0 1229
= 1229 0
= 1235 147
refl 1461
law 1595
subst 1594 1272 20 1274 1596
addS 20 1
law 1598
subst 1593 1461 130 1597 1599
refl 266
law 1601
subst 1592 266 130 1600 1602
subst 1591 266 474 1542 1603
refl 131
law 1605
subst 1590 130 474 1604 1606
subst 1522 1450 1523 1589 1607
subst 1522 1523 1524 1578 1608
subst 1516 28 8 1521 1609
mp 132 1514 1610
intro 1611
mp 1513 234 1612
intro 1613
gen 1614
mp 91 234 1615
intro 1616
dne 1617
intro 1618
gen 1619
gen 1620
mp 138 1509 1621
intro 1622
+ 207 96
+ 1624 0
= 1625 117
imp 1626 83
all 1627
imp 1628 83
+ 206 111
+ 1630 0
= 1631 1624
imp 1632 83
all 1633
imp 1634 83
+ 1624 11
= 1636 117
spec 1633 11 234
+ 1630 21
= 1639 1050
+ 207 8
= 0 207
+ 206 20
= 0 1643
refl 1641
law 1645
subst 1644 1641 111 234 1646
refl 111
law 1648
subst 1642 111 1641 1647 1649
+ 1643 0
= 1639 1651
= 0 1187
refl 97
law 1654
subst 1653 97 20 234 1655
subst 1165 20 97 1656 1171
= 1639 0
+ 96 207
+ 8 1659
+ 0 1660
+ 1641 97
+ 1643 1187
= 0 1663
= 1663 0
+ 8 207
+ 1666 1050
+ 20 206
+ 8 111
+ 1668 1669
= 1670 0
+ 0 1659
+ 8 1672
spec 1486 0 1487
spec 35 1659 1674
+ 207 1050
+ 8 1676
+ 206 1669
+ 20 1678
= 1679 28
= 1678 0
+ 0 1624
+ 8 1630
= 1683 11
+ 0 206
= 949 1685
spec 18 207 234
spec 1686 96 1687
refl 1682
law 1689
subst 1684 1624 1659 1688 1690
+ 791 11
+ 8 899
= 1692 1693
all 1694
spec 37 207 234
spec 1695 0 1696
spec 951 96 1697
subst 1681 1682 1672 1691 1698
refl 1677
law 1700
subst 1680 1676 1672 1699 1701
+ 1668 0
+ 20 949
= 1703 1704
+ 119 0
= 1706 1483
all 1707
spec 26 8 234
spec 1708 207 1709
spec 1705 1050 1710
subst 1671 1677 1673 1702 1711
subst 1671 1673 1661 1675 1712
+ 1666 97
+ 1668 1187
= 1715 1703
refl 1714
law 1717
subst 1716 97 1050 1192 1718
+ 0 1187
= 1663 1720
spec 1686 8 1687
refl 1662
law 1723
subst 1721 1641 1666 1722 1724
subst 1665 1714 1667 1719 1725
subst 1665 1667 1661 1713 1726
subst 1664 1662 1661 1727 1724
+ 1659 16
+ 111 206
+ 1730 1044
= 1731 0
+ 0 1666
+ 96 1733
+ 8 1668
+ 111 1735
= 1736 0
+ 96 1666
+ 0 1738
+ 111 1668
+ 8 1740
= 1741 11
+ 111 28
+ 20 112
= 1743 1744
spec 1202 8 1203
spec 1745 207 1746
refl 1739
law 1748
subst 1742 1738 1660 1747 1749
+ 111 11
+ 8 112
= 1751 1752
spec 1202 0 1203
spec 1753 1666 1754
subst 1737 1739 1661 1750 1755
+ 207 16
+ 96 1757
+ 206 1044
+ 111 1759
= 1760 112
= 1759 0
+ 0 1641
+ 8 1643
= 1764 11
refl 1763
law 1766
subst 1765 1641 1666 1722 1767
spec 951 8 1697
subst 1762 1763 1733 1768 1769
refl 1758
law 1771
subst 1761 1757 1733 1770 1772
+ 1730 0
+ 111 949
= 1774 1775
+ 1641 0
= 1777 1199
all 1778
spec 26 96 234
spec 1779 207 1780
spec 1776 16 1781
subst 1732 1758 1734 1773 1782
subst 1732 1734 1661 1756 1783
+ 1659 11
+ 1730 21
= 1786 1774
refl 1785
law 1788
subst 1787 11 16 1446 1789
+ 0 21
= 1639 1791
refl 1636
law 1793
subst 1792 1624 1659 1688 1794
subst 1658 1785 1729 1790 1795
subst 1658 1729 1661 1784 1796
subst 1658 1661 1662 1728 1797
subst 1652 97 20 1657 1798
subst 1640 1641 111 1650 1799
mp 1637 1638 1800
intro 1801
mp 1635 234 1802
intro 1803
gen 1804
mp 100 234 1805
intro 1806
dne 1807
mp 1629 234 1808
intro 1809
gen 1810
mp 115 234 1811
intro 1812
dne 1813
intro 1814
intro 1815
gen 1816
gen 1817
gen 1818
gen 1819
mp 129 1623 1820
intro 1821
= 112 20
imp 1823 83
all 1824
imp 1825 83
= 846 96
imp 1827 83
all 1828
imp 1829 83
= 1751 20
spec 1828 11 234
+ 207 21
= 1833 0
= 1833 16
= 0 111
+ 207 20
= 0 1837
refl 1187
law 1839
subst 1838 1187 96 234 1840
refl 96
law 1842
subst 1836 96 1187 1841 1843
+ 0 1669
+ 1187 0
+ 1837 8
= 0 1847
= 1847 0
+ 1669 0
+ 20 207
+ 1851 8
= 1852 0
+ 8 975
spec 35 111 1674
+ 20 1641
= 1856 28
spec 848 0 849
refl 1752
law 1859
subst 1857 112 975 1858 1860
+ 1851 0
+ 20 846
= 1862 1863
spec 1708 111 1709
spec 1864 0 1865
subst 1853 1752 1854 1861 1866
subst 1853 1854 1845 1855 1867
= 1847 16
spec 848 8 849
refl 1846
law 1871
subst 1869 1187 1669 1870 1872
subst 1849 1850 1845 1868 1873
subst 1848 1846 1845 1874 1872
+ 111 16
+ 207 1044
= 1877 0
+ 8 1837
= 1879 11
refl 1720
law 1881
subst 1880 1187 1669 1870 1882
spec 952 0 953
spec 1201 8 1884
subst 1878 1720 1845 1883 1885
= 1833 846
refl 1751
law 1888
subst 1887 11 16 1446 1889
subst 1834 1876 1845 1886 1890
subst 1834 1845 1846 1875 1891
subst 1835 1187 96 1844 1892
subst 1834 97 20 1657 1893
mp 1831 1832 1894
intro 1895
mp 1830 234 1896
intro 1897
gen 1898
mp 100 234 1899
intro 1900
dne 1901
mp 1826 234 1902
intro 1903
gen 1904
mp 100 234 1905
intro 1906
dne 1907
intro 1908
intro 1909
gen 1910
gen 1911
gen 1912
mp 110 1822 1913
intro 1914
= 1029 0
spec 90 1 234
= 1272 0
subst 1918 8 0 234 1433
mp 1916 1917 1919
intro 1920
intro 1921
gen 1922
gen 1923
mp 95 1915 1924
intro 1925
spec 84 0 234
mp 6 1927 1011
intro 1928
gen 1929
mp 87 1926 1930
intro 1931
* 188 8
= 1933 0
* 0 21
* 8 188
= 1936 0
* 0 20
+ 1938 64
* 8 96
* 8 20
+ 1940 1941
= 1942 0
+ 70 64
+ 806 1941
= 1945 808
spec 66 0 234
spec 65 8 1947
refl 1944
law 1949
subst 1946 64 59 1948 1950
+ 0 1941
= 1942 1952
spec 65 20 1947
refl 1939
law 1955
subst 1953 1938 70 1954 1956
subst 1943 1944 77 1951 1957
* 8 97
+ 1940 59
= 1959 1960
spec 74 0 234
spec 73 20 1962
spec 1961 8 1963
subst 1937 1939 77 1958 1964
* 188 0
* 0 188
= 1966 1967
spec 66 21 234
spec 1968 0 1969
subst 1934 1935 77 1965 1970
gen 1971
gen 1972
gen 1973
mp 81 1932 1974
intro 1975
* 20 1413
* 20 147
+ 69 1978
= 1977 1979
imp 72 1980
all 1981
* 8 2
* 8 1
+ 59 1984
= 1983 1985
ind 72
* 20 1029
= 1988 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 1992 1993
* 20 1
= 0 1995
mul0 8
law 1997
refl 1984
law 1999
subst 1996 1984 1 1998 2000
refl 1991
law 2002
subst 1994 1 1984 2001 2003
= 0 1992
add0 59
law 2006
subst 2005 1991 59 2007 2003
subst 1990 1991 1985 2004 2008
= 1988 70
refl 1983
law 2011
subst 2010 2 0 392 2012
subst 1989 59 1985 2009 2013
mp 1986 1987 2014
* 96 1427
= 2016 0
* 20 12
s 21
* 96 2019
= 2020 0
+ 68 20
* 96 21
+ 2023 96
= 2024 0
+ 71 20
* 96 20
+ 2027 806
+ 2028 96
= 2029 0
+ 70 20
+ 69 2031
+ 806 96
+ 2027 2033
+ 2027 0
= 2034 2035
* 96 9
= 0 2037
mulS 20 0
law 2039
refl 1978
law 2041
subst 2038 1978 2031 2040 2042
refl 2032
law 2044
subst 2036 2031 1978 2043 2045
+ 2028 0
+ 2027 808
= 2047 2048
* 111 96
+ 2050 8
+ 2051 0
+ 2050 11
= 2052 2053
all 2054
spec 26 69 234
spec 2055 70 2056
spec 2049 20 2057
subst 2030 2032 1979 2046 2058
= 2024 1050
refl 2022
law 2061
subst 2060 68 71 234 2062
subst 2025 2026 1979 2059 2063
mulS 20 11
law 2065
subst 2021 2022 1979 2064 2066
* 96 0
= 2016 2068
addS 8 0
law 2070
refl 1977
law 2072
subst 2069 1413 12 2071 2073
subst 2017 2018 1979 2067 2074
intro 2075
gen 2076
mp 1982 2015 2077
gen 2078
gen 2079
mp 75 1976 2080
intro 2081
* 8 147
* 147 8
= 2083 2084
imp 65 2085
all 2086
* 0 1
= 2088 51
ind 65
= 1984 0
= 0 461
spec 52 0 234
refl 51
law 2094
subst 2092 51 1 2093 2095
mul0 0
law 2097
subst 2091 1 51 2096 2098
mp 2089 2090 2099
* 20 9
= 2101 0
+ 59 8
+ 69 20
= 2104 0
+ 64 8
* 9 20
= 0 2107
spec 62 0 234
spec 61 8 2109
refl 2084
law 2111
subst 2108 2084 2106 2110 2112
= 2104 45
refl 2103
law 2115
subst 2114 59 64 234 2116
subst 2105 2106 2084 2113 2117
mulS 8 0
law 2119
subst 2102 2103 2084 2118 2120
intro 2121
gen 2122
mp 2087 2100 2123
gen 2124
mp 67 2082 2125
intro 2126
* 9 147
+ 2083 147
= 2128 2129
imp 61 2130
all 2131
* 147 1
+ 2088 1
= 2133 2134
ind 61
* 9 1
= 2137 0
+ 1984 1
= 0 2139
add0 2088
law 2141
refl 2134
law 2143
subst 2140 2134 2088 2142 2144
= 0 1984
refl 2088
law 2147
subst 2146 2088 1 2098 2148
subst 464 2088 2134 2145 2149
mul0 147
law 2151
subst 2138 1 2134 2150 2152
mp 2135 2136 2153
* 130 9
= 2155 0
+ 58 9
* 130 8
+ 2158 130
= 2159 0
+ 60 9
+ 69 8
+ 2162 130
= 2163 0
+ 60 8
s 2165
+ 2162 20
s 2167
= 2168 0
+ 2103 0
s 2170
+ 2104 8
s 2172
= 2173 0
+ 2103 147
+ 2104 9
= 2176 1415
= 0 2101
refl 2083
law 2179
subst 2178 2083 2103 2120 2180
refl 2175
law 2182
subst 2177 2103 2083 2181 2183
= 0 2176
addS 2103 0
law 2186
subst 2185 2175 2171 2187 2183
subst 2174 2175 2129 2184 2188
= 2168 147
+ 2162 0
+ 1993 8
= 2191 2192
+ 2027 8
+ 2194 0
+ 2035 8
= 2195 2196
all 2197
spec 32 59 234
spec 2198 0 2199
spec 2193 8 2200
refl 2166
law 2202
subst 2190 2165 2170 2201 2203
subst 2169 2171 2129 2189 2204
addS 60 8
law 2206
subst 2164 2166 2129 2205 2207
= 2159 1419
refl 2157
law 2210
subst 2209 58 60 234 2211
subst 2160 2161 2129 2208 2212
mulS 9 0
law 2214
subst 2156 2157 2129 2213 2215
intro 2216
gen 2217
mp 2132 2154 2218
gen 2219
mp 63 2127 2220
intro 2221
* 54 147
= 2223 147
imp 56 2224
all 2225
* 54 1
= 2227 1
ind 56
mul0 54
law 2230
mp 2228 2229 2231
* 54 9
= 2233 0
= 540 0
s 309
s 374
= 2237 0
s 55
s 373
= 2240 147
refl 2239
law 2242
subst 2241 55 0 234 2243
= 2237 147
add0 55
law 2246
refl 2236
law 2248
subst 2245 309 55 2247 2249
subst 2238 2239 147 2244 2250
addS 55 1
law 2252
subst 2235 2236 147 2251 2253
mulS 54 0
law 2255
subst 2234 306 147 2254 2256
intro 2257
gen 2258
mp 2226 2232 2259
mp 57 2222 2260
intro 2261
* 1 147
= 2263 1
imp 52 2264
all 2265
* 1 1
= 2267 1
ind 52
mul0 1
law 2270
mp 2268 2269 2271
* 1 9
= 2273 0
= 648 0
add0 51
law 2276
subst 2275 51 1 234 2277
mulS 1 0
law 2279
subst 2274 402 1 2278 2280
intro 2281
gen 2282
mp 2266 2272 2283
mp 53 2262 2284
intro 2285
= 97 28
= 96 20
imp 2287 2288
= 112 11
= 111 8
imp 2290 2291
all 2292
spec 43 20 234
spec 2293 8 2294
spec 2289 0 2295
= 119 0
= 1529 0
spec 17 8 1026
subst 2298 16 11 2299 234
subst 2297 45 11 2300 1572
mp 39 2296 2301
intro 2302
gen 2303
gen 2304
gen 2305
mp 50 2286 2306
intro 2307
+ 20 147
= 2309 1413
imp 2310 40
imp 41 2311
all 2312
= 1029 2
imp 2314 88
ind 41
subst 1918 2 0 392 234
subst 187 1029 0 2317 1436
intro 2318
mp 2315 2316 2319
= 1524 12
inj 28 11
law 2322
+ 96 9
= 2324 0
subst 2325 1413 12 2071 234
= 0 2324
addS 20 0
law 2328
refl 2309
law 2330
subst 2327 2309 1524 2329 2331
subst 1527 2309 12 2326 2332
mp 2321 2323 2333
mp 39 234 2334
intro 2335
intro 2336
gen 2337
mp 2313 2320 2338
gen 2339
gen 2340
mp 44 2308 2341
intro 2342
+ 96 21
= 2344 0
+ 188 8
= 2346 0
+ 1044 0
+ 1045 0
+ 20 97
= 2349 2350
spec 1708 20 1709
spec 2351 0 2352
= 2346 16
spec 1540 8 1541
refl 22
law 2356
subst 2354 21 1044 2355 2357
subst 2347 2348 34 2353 2358
= 0 2346
+ 96 28
= 692 2361
= 1846 1751
all 2363
spec 26 20 234
spec 2364 8 2365
spec 2362 0 2366
subst 2360 22 23 2367 2357
subst 2345 22 34 2359 2368
gen 2369
gen 2370
gen 2371
mp 38 2343 2372
intro 2373
+ 20 16
+ 119 20
= 0 2376
spec 2364 0 2365
spec 1707 8 2378
refl 29
law 2380
subst 2377 29 2375 2379 2381
= 2344 97
refl 23
law 2384
subst 2383 11 16 1446 2385
subst 2345 2375 29 2382 2386
subst 2347 23 29 2387 2367
gen 2388
gen 2389
gen 2390
mp 33 2374 2391
intro 2392
+ 21 147
+ 20 1413
= 2394 2395
imp 24 2396
all 2397
+ 11 1
+ 8 2
= 2399 2400
ind 24
+ 21 1
= 2403 0
= 21 28
= 0 1029
refl 2
law 2407
subst 2406 2 0 392 2408
refl 11
law 2410
subst 2405 0 2 2409 2411
add0 11
law 2413
subst 2404 11 2400 2412 2414
mp 2401 2402 2415
+ 188 9
= 2417 0
s 22
s 2346
= 2420 0
s 23
s 2344
= 2423 0
+ 20 12
+ 96 2019
= 2426 97
= 0 1427
subst 2428 1413 12 2071 1493
refl 2425
law 2430
subst 2427 12 1413 2429 2431
= 0 2426
addS 20 11
law 2434
subst 2433 2425 2422 2435 2431
subst 2424 2425 2395 2432 2436
= 2420 147
refl 2419
law 2439
subst 2438 22 23 234 2440
subst 2421 2422 2395 2437 2441
addS 21 0
law 2443
subst 2418 2419 2395 2442 2444
intro 2445
gen 2446
mp 2398 2416 2447
gen 2448
gen 2449
mp 27 2393 2450
intro 2451
+ 147 8
= 1413 2453
imp 17 2454
all 2455
= 2 5
ind 17
= 0 245
refl 5
law 2460
subst 2459 5 0 1011 2461
subst 1916 0 5 2462 392
mp 2457 2458 2463
= 2019 0
s 16
+ 9 20
= 0 2467
spec 14 0 234
spec 13 8 2469
refl 2453
law 2471
subst 2468 2453 2466 2470 2472
= 2019 147
refl 12
law 2475
subst 2474 11 16 234 2476
subst 2465 2466 2453 2473 2477
subst 1428 12 2453 2478 2071
intro 2479
gen 2480
mp 2456 2464 2481
gen 2482
mp 19 2452 2483
intro 2484
+ 9 147
s 1413
= 2486 2487
imp 13 2488
all 2489
+ 147 1
= 2491 1028
ind 13
+ 9 1
= 2494 0
subst 1382 0 2 2409 761
add0 147
law 2497
subst 2495 147 1028 2496 2498
mp 2492 2493 2499
+ 130 9
= 2501 0
s 10
s 1429
= 2504 0
s 12
s 2019
= 2507 147
refl 2506
law 2509
subst 2508 12 1413 2429 2510
= 2504 147
refl 2503
law 2513
subst 2512 10 12 234 2514
subst 2505 2506 2487 2511 2515
addS 9 0
law 2517
subst 2502 2503 2487 2516 2518
intro 2519
gen 2520
mp 2490 2500 2521
gen 2522
mp 15 2485 2523
intro 2524
+ 1 147
= 2526 147
imp 6 2527
all 2528
ind 6
add0 1
law 2531
mp 405 2530 2532
+ 1 9
= 2534 0
= 246 147
refl 297
law 2537
subst 2536 5 0 234 2538
addS 1 0
law 2540
subst 2535 297 147 2539 2541
intro 2542
gen 2543
mp 2529 2533 2544
mp 7 2525 2545
intro 2546
gen 392
mp 4 2547 2548"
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
    (∀ n0 : Nat, (((((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False) → (n0 = 0)) → (((n0 = 0) → ((∀ n1 : Nat, (((n0 + n1) = 0) → False)) → False)) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (((∃ n1 : Nat, ((n0 + n1) = 0)) → (n0 = 0)) ∧ ((n0 = 0) → (∃ n1 : Nat, ((n0 + n1) = 0))))) :=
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
