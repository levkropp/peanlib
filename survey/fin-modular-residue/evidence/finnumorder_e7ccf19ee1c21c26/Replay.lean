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
z
= 0 1
bot
imp 2 3
v n2
= 5 1
v n0
s 1
= 7 8
imp 6 9
+ 8 7
v n3
= 11 12
imp 13 3
all 14
imp 15 3
s 0
+ 17 7
= 18 12
imp 19 3
all 20
imp 21 3
* 12 7
+ 23 0
= 24 8
imp 25 3
all 26
imp 27 3
imp 28 3
imp 22 29
imp 30 3
imp 16 31
imp 32 3
imp 10 33
imp 34 3
+ 0 7
= 36 5
imp 37 3
all 38
imp 39 3
imp 35 40
imp 4 41
all 42
all 43
all 44"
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
= 10 20
imp 196 83
all 197
imp 198 83
imp 180 199
all 200
all 201
imp 166 83
imp 203 184
all 204
all 205
= 101 8
= 20 0
+ 101 20
= 209 11
imp 208 210
imp 207 211
all 212
all 213
all 214
all 215
+ 54 0
= 173 217
all 218
* 1 20
+ 220 0
= 8 221
imp 93 222
all 223
all 224
all 225
v n6
v n5
+ 227 228
= 229 20
+ 116 101
= 231 8
* 227 0
+ 233 116
* 228 0
+ 235 101
+ 234 236
+ 70 8
= 237 238
imp 232 239
imp 230 240
all 241
all 242
all 243
all 244
all 245
all 246
all 247
= 217 8
imp 249 83
all 250
imp 251 83
imp 252 177
all 253
= 217 9
imp 255 83
all 256
imp 257 83
all 258
s 101
= 10 260
imp 261 83
all 262
imp 263 83
* 260 0
+ 265 8
= 266 20
imp 267 83
all 268
imp 269 83
imp 270 83
imp 264 271
imp 272 83
imp 273 83
all 274
imp 275 83
all 276
all 277
= 10 101
imp 279 83
all 280
imp 281 83
+ 69 0
= 283 101
imp 284 83
imp 282 285
imp 286 83
imp 287 83
all 288
imp 289 83
imp 290 83
all 291
imp 292 83
imp 252 293
all 294
all 295
= 20 1
= 8 1
imp 297 298
= 217 101
imp 300 83
all 301
imp 302 83
= 10 116
imp 304 83
all 305
imp 306 83
* 101 20
+ 308 0
= 309 116
imp 310 83
imp 307 311
imp 312 83
imp 313 83
all 314
imp 315 83
imp 303 316
imp 317 83
imp 299 318
imp 319 83
imp 287 320
all 321
all 322
all 323
all 324
imp 298 171
= 217 20
imp 327 83
all 328
imp 329 83
imp 330 290
imp 331 83
imp 326 332
imp 333 83
imp 334 83
all 335
imp 336 83
all 337
all 338
s 116
+ 340 0
s 228
= 341 342
imp 343 83
all 344
imp 345 83
* 340 8
+ 347 101
= 348 228
* 340 0
+ 350 20
= 351 228
imp 352 184
imp 349 353
imp 346 354
all 355
all 356
all 357
all 358
all 359
all 360
+ 260 0
= 362 228
imp 363 83
all 364
imp 365 83
* 116 101
+ 367 20
= 368 228
imp 369 83
imp 366 370
imp 371 83
= 10 228
imp 373 83
all 374
imp 375 83
* 116 8
+ 377 0
= 378 228
imp 379 83
imp 376 380
imp 381 83
imp 208 83
imp 207 383
imp 384 83
imp 382 385
imp 372 386
all 387
all 388
all 389
all 390
all 391
all 392
= 0 101
imp 297 394
* 101 0
+ 396 8
= 397 116
imp 398 83
all 399
imp 400 83
imp 401 83
imp 282 402
imp 403 83
imp 303 404
imp 405 83
imp 395 406
imp 407 83
imp 408 287
imp 320 409
imp 303 410
all 411
all 412
all 413
all 414
imp 408 284
imp 320 416
all 417
all 418
all 419
all 420
= 0 20
imp 298 422
= 238 101
imp 424 83
all 425
imp 426 83
imp 427 83
imp 199 428
imp 429 83
imp 330 430
imp 431 83
imp 423 432
imp 433 83
= 11 101
imp 435 83
all 436
imp 437 83
imp 434 438
all 439
all 440
all 441
= 11 54
imp 443 83
all 444
imp 445 83
= 362 8
imp 447 83
all 448
imp 449 83
imp 450 83
imp 451 438
hyp
spec 205 8 453
spec 452 0 454
+ 20 54
+ 456 8
s 457
+ 458 0
= 459 457
imp 460 83
all 461
imp 462 83
+ 8 54
+ 464 0
spec 161 465 453
+ 54 8
+ 467 148
+ 468 0
= 469 457
imp 470 83
all 471
imp 472 83
= 459 468
imp 474 83
all 475
imp 476 83
+ 101 54
+ 478 20
s 479
+ 480 0
+ 54 20
+ 482 260
= 481 483
imp 484 83
all 485
imp 486 83
+ 483 0
= 488 8
imp 489 83
all 490
imp 491 83
= 481 8
imp 493 83
all 494
imp 495 83
imp 492 496
imp 487 497
+ 116 54
+ 499 101
s 500
+ 501 0
= 502 20
imp 503 83
all 504
imp 505 83
= 502 8
imp 507 83
all 508
imp 509 83
imp 97 510
imp 506 511
all 512
+ 217 9
s 465
spec 114 515 453
spec 513 514 516
spec 498 465 517
+ 515 1
= 519 514
spec 475 1 453
+ 458 1
= 522 0
* 54 8
s 54
+ 220 525
+ 524 526
+ 55 527
= 0 468
= 468 0
* 1 8
+ 220 54
+ 531 532
+ 55 533
+ 524 532
+ 51 535
+ 534 536
+ 533 535
= 538 527
+ 54 1
= 540 54
* 1 101
+ 542 54
+ 220 543
* 54 20
+ 545 543
+ 544 546
+ 542 525
+ 545 548
= 547 549
+ 55 544
+ 51 546
+ 551 552
+ 55 549
= 553 554
imp 550 555
imp 541 556
* 1 116
+ 558 54
+ 542 559
* 54 101
+ 561 559
+ 560 562
= 563 8
+ 55 560
+ 51 562
+ 565 566
+ 55 8
= 567 568
imp 564 569
imp 541 570
all 571
= 540 20
* 1 228
+ 574 54
+ 558 575
* 54 116
+ 577 575
+ 576 578
= 579 8
+ 55 576
+ 51 578
+ 581 582
= 583 238
imp 580 584
imp 573 585
all 586
all 587
* 1 227
+ 589 54
+ 574 590
+ 591 101
= 592 8
+ 55 591
+ 51 101
+ 594 595
= 596 238
imp 593 597
imp 573 598
all 599
all 600
all 601
+ 55 116
+ 603 595
= 604 238
imp 232 605
imp 573 606
all 607
all 608
all 609
all 610
+ 54 228
= 612 20
+ 603 236
= 614 238
imp 232 615
imp 613 616
all 617
all 618
all 619
all 620
all 621
spec 247 54 453
spec 622 1 623
spec 611 533 624
spec 602 535 625
spec 588 54 626
spec 572 527 627
spec 557 0 628
spec 3 54 453
mp 541 629 630
+ 532 532
= 632 526
+ 1 54
= 634 54
+ 543 543
= 636 548
+ 51 543
+ 55 543
+ 638 639
+ 55 548
= 640 641
imp 637 642
imp 635 643
+ 559 559
= 645 8
+ 51 559
+ 55 559
+ 647 648
= 649 568
imp 646 650
imp 635 651
all 652
= 634 20
+ 575 575
= 655 8
+ 51 575
+ 55 575
+ 657 658
= 659 238
imp 656 660
imp 654 661
all 662
all 663
+ 590 101
= 665 8
+ 51 590
+ 55 101
+ 667 668
= 669 238
imp 666 670
imp 654 671
all 672
all 673
all 674
+ 51 116
+ 676 668
= 677 238
imp 232 678
imp 654 679
all 680
all 681
all 682
all 683
+ 1 228
= 685 20
+ 676 236
= 687 238
imp 232 688
imp 686 689
all 690
all 691
all 692
all 693
all 694
spec 247 1 453
spec 695 54 696
spec 684 532 697
spec 675 532 698
spec 664 54 699
spec 653 526 700
spec 644 8 701
spec 6 54 453
mp 635 702 703
+ 54 54
= 705 525
+ 1 1
= 707 1
+ 51 54
+ 709 709
+ 51 525
= 710 711
imp 706 712
imp 708 713
= 705 8
+ 51 8
= 710 716
imp 715 717
imp 708 718
all 719
= 707 20
= 710 238
imp 715 722
imp 721 723
all 724
all 725
+ 54 101
= 727 8
+ 709 595
= 729 238
imp 728 730
imp 721 731
all 732
all 733
all 734
+ 676 595
= 736 238
imp 232 737
imp 721 738
all 739
all 740
all 741
all 742
spec 695 1 696
spec 743 54 744
spec 735 54 745
spec 726 1 746
spec 720 525 747
spec 714 20 748
spec 3 1 453
mp 708 749 750
= 705 0
s 540
= 753 173
refl 753
law 755
subst 754 540 54 630 756
addS 54 1
law 758
subst 752 753 525 757 759
mp 706 751 760
mp 633 704 761
mp 539 631 762
= 9 536
= 217 534
+ 524 544
= 467 766
= 148 0
+ 766 0
= 468 769
imp 768 770
imp 767 771
= 482 8
= 260 0
= 483 11
imp 774 775
imp 773 776
all 777
+ 727 20
= 779 11
imp 208 780
imp 728 781
all 782
all 783
spec 215 217 453
spec 784 9 785
spec 778 534 786
spec 772 536 787
= 467 0
+ 51 533
+ 220 1
+ 531 791
+ 55 792
+ 790 793
+ 533 792
= 795 533
+ 542 1
+ 220 797
+ 544 798
= 799 544
+ 51 544
+ 55 798
+ 801 802
= 803 551
imp 800 804
imp 635 805
+ 558 1
+ 542 807
+ 560 808
= 809 8
+ 51 560
+ 55 808
+ 811 812
= 813 568
imp 810 814
imp 635 815
all 816
+ 574 1
+ 558 818
+ 576 819
= 820 8
+ 51 576
+ 55 819
+ 822 823
= 824 238
imp 821 825
imp 654 826
all 827
all 828
+ 51 591
+ 830 668
= 831 238
imp 593 832
imp 654 833
all 834
all 835
all 836
spec 684 533 697
spec 837 792 838
spec 829 54 839
spec 817 533 840
spec 806 0 841
mp 635 842 703
+ 532 791
= 844 532
+ 543 797
= 846 543
+ 51 797
+ 638 848
= 849 638
imp 847 850
imp 708 851
+ 559 807
= 853 8
+ 51 807
+ 647 855
= 856 716
imp 854 857
imp 708 858
all 859
+ 575 818
= 861 8
+ 51 818
+ 657 863
= 864 238
imp 862 865
imp 721 866
all 867
all 868
+ 667 595
= 870 238
imp 666 871
imp 721 872
all 873
all 874
all 875
spec 743 532 744
spec 876 791 877
spec 869 1 878
spec 860 532 879
spec 852 8 880
mp 708 881 750
+ 51 1
+ 709 883
= 884 709
imp 541 885
imp 708 886
= 540 8
= 884 716
imp 888 889
imp 708 890
all 891
= 884 238
imp 888 893
imp 721 894
all 895
all 896
spec 735 1 745
spec 897 1 898
spec 892 54 899
spec 887 20 900
mp 708 901 750
mp 541 902 630
mp 845 882 903
mp 796 843 904
= 0 793
= 54 790
+ 531 544
= 54 908
+ 908 0
= 467 910
imp 93 911
imp 909 912
= 54 8
= 482 11
imp 208 915
imp 914 916
all 917
all 918
spec 215 54 453
spec 919 0 920
spec 918 790 921
spec 913 793 922
= 54 0
= 540 0
+ 51 792
+ 790 926
+ 51 798
+ 801 928
= 929 801
imp 800 930
imp 708 931
+ 51 808
+ 811 933
= 934 716
imp 810 935
imp 708 936
all 937
+ 51 819
+ 822 939
= 940 238
imp 821 941
imp 721 942
all 943
all 944
+ 830 595
= 946 238
imp 593 947
imp 721 948
all 949
all 950
all 951
spec 743 533 744
spec 952 792 953
spec 945 1 954
spec 938 533 955
spec 932 0 956
mp 708 957 750
mp 796 958 904
= 1 926
= 1 0
= 540 910
imp 961 962
imp 909 963
= 540 11
imp 961 965
imp 914 966
all 967
spec 919 1 920
spec 968 790 969
spec 964 926 970
= 54 533
+ 531 0
= 54 973
imp 924 974
spec 225 0 453
spec 224 54 976
spec 975 533 977
= 54 532
= 54 221
imp 924 980
+ 542 0
= 8 982
imp 93 983
all 984
spec 225 8 453
spec 985 54 986
spec 981 532 987
= 54 54
= 54 982
imp 924 990
+ 558 0
= 8 992
imp 93 993
all 994
spec 225 20 453
spec 995 54 996
spec 991 54 997
refl 54
law 999
mp 989 998 1000
mp 979 988 1001
mp 972 978 1002
mp 907 971 1003
= 1 792
= 1 973
imp 961 1006
spec 224 1 976
spec 1007 792 1008
= 1 791
= 1 221
imp 961 1011
spec 985 1 986
spec 1012 791 1013
= 1 1
= 1 982
imp 961 1016
spec 995 1 996
spec 1017 1 1018
refl 1
law 1020
mp 1015 1019 1021
mp 1010 1014 1022
mp 1005 1009 1023
mp 960 1004 1024
subst 925 927 790 959 1025
spec 218 1 453
subst 924 540 790 1026 1027
mp 907 923 1028
+ 524 798
= 0 1030
= 1030 0
add0 0
law 1033
+ 0 792
+ 8 798
= 1036 11
= 798 0
add0 1
law 1039
+ 1 791
+ 1 797
= 1042 5
= 797 0
= 797 2
spec 52 20 453
refl 791
law 1047
subst 1045 220 1 1046 1048
subst 1044 707 1 1040 1049
refl 1041
law 1051
subst 1043 791 1 1050 1052
+ 0 797
= 798 1054
spec 52 8 453
refl 792
law 1057
subst 1055 531 1 1056 1058
subst 1038 1041 707 1053 1059
subst 1038 707 1 1040 1060
refl 1035
law 1062
subst 1037 792 1 1061 1063
+ 0 798
= 1030 1065
spec 56 0 453
refl 793
law 1068
subst 1066 55 0 1067 1069
subst 1032 1035 2 1064 1070
subst 1032 2 0 1034 1071
subst 1031 793 0 1072 1069
mp 906 1029 1073
subst 789 794 534 905 1074
mp 765 788 1075
= 482 0
+ 524 791
+ 51 1078
+ 790 1079
+ 533 1078
= 1081 535
+ 545 797
+ 544 1083
= 1084 546
+ 51 1083
+ 801 1086
= 1087 552
imp 1085 1088
imp 708 1089
+ 561 807
+ 560 1091
= 1092 8
+ 51 1091
+ 811 1094
= 1095 716
imp 1093 1096
imp 708 1097
all 1098
+ 577 818
+ 576 1100
= 1101 8
+ 51 1100
+ 822 1103
= 1104 238
imp 1102 1105
imp 721 1106
all 1107
all 1108
spec 952 1078 953
spec 1109 1 1110
spec 1099 535 1111
spec 1090 0 1112
mp 708 1113 750
+ 55 797
+ 638 1115
= 1116 639
imp 847 1117
imp 635 1118
+ 55 807
+ 647 1120
= 1121 568
imp 854 1122
imp 635 1123
all 1124
+ 55 818
+ 657 1126
= 1127 238
imp 862 1128
imp 654 1129
all 1130
all 1131
spec 675 791 698
spec 1132 54 1133
spec 1125 532 1134
spec 1119 8 1135
mp 635 1136 703
mp 845 1137 903
mp 1082 1114 1138
= 8 1079
= 482 910
imp 208 1141
imp 909 1142
= 101 0
= 727 11
imp 1144 1145
imp 914 1146
all 1147
spec 919 8 920
spec 1148 790 1149
spec 1143 1079 1150
mp 907 1151 1003
+ 531 1083
= 0 1153
= 1153 0
+ 1 8
spec 6 8 453
+ 1 1078
+ 1 1083
= 1159 5
= 1083 0
+ 8 1
add0 8
law 1163
+ 8 791
+ 20 797
= 1166 28
refl 1165
law 1168
subst 1167 791 1 1050 1169
= 1083 1054
spec 56 8 453
refl 1078
law 1173
subst 1171 524 8 1172 1174
subst 1161 1165 1162 1170 1175
subst 1161 1162 8 1164 1176
refl 1158
law 1178
subst 1160 1078 8 1177 1179
+ 0 1083
= 1153 1181
spec 52 0 453
refl 1079
law 1184
subst 1182 51 1 1183 1185
subst 1155 1158 1156 1180 1186
subst 1155 1156 8 1157 1187
subst 1154 1079 8 1188 1185
mp 1140 1152 1189
subst 1077 1080 536 1139 1190
spec 218 8 453
subst 768 467 536 1191 1192
mp 764 1076 1193
subst 530 537 528 763 1194
refl 514
law 1196
subst 529 514 528 1195 1197
+ 528 926
+ 527 792
= 1200 527
+ 549 798
= 1202 549
+ 554 928
= 1204 554
imp 1203 1205
imp 541 1206
+ 558 525
+ 561 1208
+ 1209 808
= 1210 8
+ 55 1209
+ 1212 933
= 1213 568
imp 1211 1214
imp 541 1215
all 1216
+ 574 525
+ 577 1218
+ 1219 819
= 1220 8
+ 55 1219
+ 1222 939
= 1223 238
imp 1221 1224
imp 573 1225
all 1226
all 1227
* 54 228
+ 589 525
+ 1229 1230
+ 1231 101
= 1232 8
+ 55 1231
+ 1234 595
= 1235 238
imp 1233 1236
imp 573 1237
all 1238
all 1239
all 1240
spec 611 527 624
spec 1241 792 1242
spec 1228 54 1243
spec 1217 527 1244
spec 1207 0 1245
mp 541 1246 630
+ 526 791
= 1248 526
+ 548 797
= 1250 548
+ 641 848
= 1252 641
imp 1251 1253
imp 541 1254
+ 1208 807
= 1256 8
+ 55 1208
+ 1258 855
= 1259 568
imp 1257 1260
imp 541 1261
all 1262
+ 1218 818
= 1264 8
+ 55 1218
+ 1266 863
= 1267 238
imp 1265 1268
imp 573 1269
all 1270
all 1271
+ 1230 101
= 1273 8
+ 55 1230
+ 1275 595
= 1276 238
imp 1274 1277
imp 573 1278
all 1279
all 1280
all 1281
spec 611 526 624
spec 1282 791 1283
spec 1272 54 1284
spec 1263 526 1285
spec 1255 8 1286
mp 541 1287 630
+ 525 1
= 1289 525
+ 711 883
= 1291 711
imp 1290 1292
imp 708 1293
= 1289 8
= 1291 716
imp 1295 1296
imp 708 1297
all 1298
= 1291 238
imp 1295 1300
imp 721 1301
all 1302
all 1303
+ 525 101
= 1305 8
+ 711 595
= 1307 238
imp 1306 1308
imp 721 1309
all 1310
all 1311
all 1312
spec 743 525 744
spec 1313 1 1314
spec 1304 1 1315
spec 1299 525 1316
spec 1294 20 1317
mp 708 1318 750
spec 3 525 453
mp 1290 1319 1320
mp 1249 1288 1321
mp 1201 1247 1322
= 515 528
+ 524 549
= 458 1325
+ 1325 0
= 522 1327
imp 961 1328
imp 1326 1329
= 480 8
+ 480 1
= 1332 11
imp 961 1333
imp 1331 1334
all 1335
= 501 8
+ 501 20
= 1338 11
imp 208 1339
imp 1337 1340
all 1341
all 1342
spec 215 515 453
spec 1343 1 1344
spec 1336 528 1345
spec 1330 926 1346
= 458 0
+ 54 465
+ 54 457
= 1350 0
+ 55 535
+ 790 1352
+ 55 546
+ 801 1354
= 1355 554
imp 550 1356
imp 635 1357
+ 55 562
+ 811 1359
= 1360 568
imp 564 1361
imp 635 1362
all 1363
+ 55 578
+ 822 1365
= 1366 238
imp 580 1367
imp 654 1368
all 1369
all 1370
spec 837 535 838
spec 1371 54 1372
spec 1364 527 1373
spec 1358 0 1374
mp 635 1375 703
mp 539 1376 762
= 465 1352
= 457 0
= 1350 910
imp 1379 1380
imp 909 1381
= 479 0
+ 54 479
= 1384 11
imp 1383 1385
imp 914 1386
all 1387
spec 919 465 920
spec 1388 790 1389
spec 1382 1352 1390
mp 907 1391 1003
+ 536 793
+ 535 792
= 1394 535
+ 546 798
= 1396 546
+ 552 802
= 1398 1354
imp 1397 1399
imp 635 1400
+ 562 808
= 1402 8
+ 566 812
= 1404 568
imp 1403 1405
imp 635 1406
all 1407
+ 578 819
= 1409 8
+ 582 823
= 1411 238
imp 1410 1412
imp 654 1413
all 1414
all 1415
+ 1229 590
+ 1417 101
= 1418 8
+ 51 1417
+ 1420 668
= 1421 238
imp 1419 1422
imp 654 1423
all 1424
all 1425
all 1426
spec 684 535 697
spec 1427 792 1428
spec 1416 54 1429
spec 1408 535 1430
spec 1401 0 1431
mp 635 1432 703
+ 639 848
= 1434 639
imp 847 1435
imp 541 1436
+ 648 855
= 1438 568
imp 854 1439
imp 541 1440
all 1441
+ 658 863
= 1443 238
imp 862 1444
imp 573 1445
all 1446
all 1447
+ 55 590
+ 1449 595
= 1450 238
imp 666 1451
imp 573 1452
all 1453
all 1454
all 1455
spec 611 532 624
spec 1456 791 1457
spec 1448 54 1458
spec 1442 532 1459
spec 1437 8 1460
mp 541 1461 630
mp 845 1462 903
mp 1395 1433 1463
= 464 536
+ 531 546
= 456 1466
+ 1466 0
= 457 1468
imp 93 1469
imp 1467 1470
= 478 8
= 479 11
imp 208 1473
imp 1472 1474
all 1475
= 499 8
+ 499 20
= 1478 11
imp 208 1479
imp 1477 1480
all 1481
all 1482
spec 215 464 453
spec 1483 0 1484
spec 1476 536 1485
spec 1471 793 1486
= 456 0
+ 1079 790
+ 1078 533
= 1490 535
+ 1083 544
= 1492 546
+ 1086 801
= 1494 552
imp 1493 1495
imp 708 1496
+ 1091 560
= 1498 8
+ 1094 811
= 1500 716
imp 1499 1501
imp 708 1502
all 1503
+ 1100 576
= 1505 8
+ 1103 822
= 1507 238
imp 1506 1508
imp 721 1509
all 1510
all 1511
+ 589 1
+ 1229 1513
+ 1514 101
= 1515 8
+ 51 1514
+ 1517 595
= 1518 238
imp 1516 1519
imp 721 1520
all 1521
all 1522
all 1523
spec 743 1078 744
spec 1524 533 1525
spec 1512 1 1526
spec 1504 535 1527
spec 1497 0 1528
mp 708 1529 750
+ 791 532
= 1531 532
+ 797 543
= 1533 543
+ 1115 638
= 1535 639
imp 1534 1536
imp 541 1537
+ 807 559
= 1539 8
+ 1120 647
= 1541 568
imp 1540 1542
imp 541 1543
all 1544
+ 818 575
= 1546 8
+ 1126 657
= 1548 238
imp 1547 1549
imp 573 1550
all 1551
all 1552
+ 1513 101
= 1554 8
+ 55 1513
+ 1556 595
= 1557 238
imp 1555 1558
imp 573 1559
all 1560
all 1561
all 1562
spec 611 791 624
spec 1563 532 1564
spec 1553 54 1565
spec 1545 532 1566
spec 1538 8 1567
mp 541 1568 630
+ 883 709
= 1570 709
imp 635 1571
imp 708 1572
= 634 8
= 1570 716
imp 1574 1575
imp 708 1576
all 1577
= 1570 238
imp 1574 1579
imp 721 1580
all 1581
all 1582
+ 1 101
= 1584 8
+ 883 595
= 1586 238
imp 1585 1587
imp 721 1588
all 1589
all 1590
all 1591
spec 743 1 744
spec 1592 54 1593
spec 1583 1 1594
spec 1578 54 1595
spec 1573 20 1596
mp 708 1597 750
mp 635 1598 703
mp 1532 1569 1599
mp 1491 1530 1600
= 20 1153
+ 1153 0
= 456 1603
imp 924 1604
imp 1602 1605
= 478 11
imp 924 1607
imp 207 1608
all 1609
= 116 8
= 122 11
imp 208 1612
imp 1611 1613
all 1614
all 1615
spec 215 8 453
spec 1616 54 1617
spec 1610 1079 1618
spec 1606 790 1619
mp 1140 1620 1189
mp 907 1621 1003
subst 1488 1489 536 1601 1622
mp 1465 1487 1623
mp 906 1624 1073
subst 1379 1393 1352 1464 1625
mp 1378 1392 1626
subst 1351 1353 528 1377 1627
spec 218 465 453
subst 1348 1349 528 1628 1629
mp 1324 1347 1630
mp 960 1631 1024
subst 523 1199 528 1323 1632
subst 523 528 514 1198 1633
mp 520 521 1634
intro 1635
mp 477 518 1636
+ 467 0
= 1638 456
imp 1639 83
all 1640
imp 1641 83
+ 482 0
= 1643 478
imp 1644 83
all 1645
imp 1646 83
+ 478 8
= 488 1648
imp 1649 83
all 1650
imp 1651 83
imp 450 1652
imp 1647 1653
+ 727 0
= 1655 499
imp 1656 83
all 1657
imp 1658 83
+ 779 0
+ 499 8
= 1660 1661
imp 1662 83
all 1663
imp 1664 83
imp 97 1665
imp 1659 1666
all 1667
+ 54 116
+ 1669 0
= 1670 101
imp 1671 83
all 1672
imp 1673 83
+ 1669 20
+ 1675 0
= 1676 124
imp 1677 83
all 1678
imp 1679 83
imp 97 1680
imp 1674 1681
all 1682
all 1683
spec 133 217 453
spec 1684 464 1685
spec 1668 9 1686
spec 1654 0 1687
= 1643 124
imp 1689 83
all 1690
imp 1691 83
imp 97 1692
imp 303 1693
= 217 116
imp 1695 83
all 1696
imp 1697 83
+ 116 8
= 1643 1699
imp 1700 83
all 1701
imp 1702 83
imp 97 1703
imp 1698 1704
all 1705
all 1694
all 1707
spec 133 54 453
spec 1708 8 1709
spec 1706 0 1710
spec 1694 54 1711
mp 330 1712 453
mp 446 1713 453
mp 1642 1688 1714
mp 166 1715 453
mp 473 1637 1716
mp 463 466 1717
intro 1718
mp 203 455 1719
intro 1720
= 0 54
imp 297 1722
= 397 54
imp 1724 83
all 1725
imp 1726 83
imp 1727 83
imp 282 1728
imp 1729 83
imp 303 1730
imp 1731 83
imp 1723 1732
imp 1733 83
= 101 1
imp 1735 1722
* 116 0
+ 1737 8
= 1738 54
imp 1739 83
all 1740
imp 1741 83
imp 1742 83
imp 307 1743
imp 1744 83
imp 1698 1745
imp 1746 83
imp 1736 1747
imp 1748 83
imp 1749 446
imp 298 1722
= 238 54
imp 1752 83
all 1753
imp 1754 83
imp 1755 83
imp 199 1756
imp 1757 83
imp 330 1758
imp 1759 83
imp 1751 1760
imp 1761 83
imp 1762 446
all 1763
spec 441 54 453
spec 1764 20 1765
spec 1750 0 1766
mp 1734 1767 453
mp 446 1721 1768
intro 1769
= 28 1
imp 1771 83
all 1772
imp 1773 83
imp 1774 83
imp 110 83
imp 1776 282
spec 201 8 453
spec 1777 1 1778
= 5 20
imp 1780 83
all 1781
imp 1782 83
imp 438 208
imp 110 1784
spec 194 8 453
spec 1785 1 1786
imp 330 83
imp 252 83
= 11 1
imp 1790 83
all 1791
imp 1792 83
imp 1789 1793
spec 205 1 453
spec 1794 8 1795
+ 1 20
s 1797
+ 1798 0
= 1799 1797
imp 1800 83
all 1801
imp 1802 83
spec 161 1156 453
+ 456 0
= 1805 1797
imp 1806 83
all 1807
imp 1808 83
= 1799 456
imp 1810 83
all 1811
imp 1812 83
s 1584
+ 1814 0
= 1815 478
imp 1816 83
all 1817
imp 1818 83
+ 478 0
= 1820 8
imp 1821 83
all 1822
imp 1823 83
= 1815 8
imp 1825 83
all 1826
imp 1827 83
imp 1824 1828
imp 1819 1829
+ 1 116
s 1831
+ 1832 0
= 1833 20
imp 1834 83
all 1835
imp 1836 83
= 1833 8
imp 1838 83
all 1839
imp 1840 83
imp 97 1841
imp 1837 1842
all 1843
s 1156
spec 114 1845 453
spec 1844 464 1846
spec 1830 1156 1847
+ 1845 1
= 1849 464
spec 1811 1 453
+ 1798 1
= 1852 0
= 0 456
mp 907 1621 1028
subst 1488 1489 536 1601 1855
refl 464
law 1857
subst 1854 464 536 1856 1858
+ 536 926
+ 552 928
= 1861 552
imp 1397 1862
imp 708 1863
+ 566 933
= 1865 716
imp 1403 1866
imp 708 1867
all 1868
+ 582 939
= 1870 238
imp 1410 1871
imp 721 1872
all 1873
all 1874
+ 1420 595
= 1876 238
imp 1419 1877
imp 721 1878
all 1879
all 1880
all 1881
spec 743 535 744
spec 1882 792 1883
spec 1875 1 1884
spec 1869 535 1885
spec 1864 0 1886
mp 708 1887 750
mp 1395 1888 1463
= 1845 536
= 1798 1466
= 1852 1468
imp 961 1892
imp 1891 1893
= 1814 8
+ 1814 1
= 1896 11
imp 961 1897
imp 1895 1898
all 1899
= 1832 8
+ 1832 20
= 1902 11
imp 208 1903
imp 1901 1904
all 1905
all 1906
spec 215 1845 453
spec 1907 1 1908
spec 1900 536 1909
spec 1894 926 1910
= 1798 0
+ 54 1156
+ 54 1797
= 1914 0
= 1156 1079
= 1797 0
= 1914 910
imp 1917 1918
imp 909 1919
= 1584 0
+ 54 1584
= 1922 11
imp 1921 1923
imp 914 1924
all 1925
spec 919 1156 920
spec 1926 790 1927
spec 1920 1079 1928
mp 907 1929 1003
+ 926 1079
+ 792 1078
= 1932 1078
+ 798 1083
= 1934 1083
+ 928 1086
= 1936 1086
imp 1935 1937
imp 708 1938
+ 808 1091
= 1940 8
+ 933 1094
= 1942 716
imp 1941 1943
imp 708 1944
all 1945
+ 819 1100
= 1947 8
+ 939 1103
= 1949 238
imp 1948 1950
imp 721 1951
all 1952
all 1953
+ 574 1513
+ 1955 101
= 1956 8
+ 51 1955
+ 1958 595
= 1959 238
imp 1957 1960
imp 721 1961
all 1962
all 1963
all 1964
spec 743 792 744
spec 1965 1078 1966
spec 1954 1 1967
spec 1946 1078 1968
spec 1939 0 1969
mp 708 1970 750
+ 791 791
= 1972 791
+ 797 797
= 1974 797
+ 848 1115
= 1976 1115
imp 1975 1977
imp 635 1978
+ 807 807
= 1980 8
+ 855 1120
= 1982 568
imp 1981 1983
imp 635 1984
all 1985
+ 818 818
= 1987 8
+ 863 1126
= 1989 238
imp 1988 1990
imp 654 1991
all 1992
all 1993
+ 51 1513
+ 1995 668
= 1996 238
imp 1555 1997
imp 654 1998
all 1999
all 2000
all 2001
spec 684 791 697
spec 2002 791 2003
spec 1994 54 2004
spec 1986 791 2005
spec 1979 8 2006
mp 635 2007 703
+ 883 883
= 2009 883
imp 708 2010
imp 708 2011
= 707 8
= 2009 716
imp 2013 2014
imp 708 2015
all 2016
= 2009 238
imp 2013 2018
imp 721 2019
all 2020
all 2021
spec 1592 1 1593
spec 2022 1 2023
spec 2017 1 2024
spec 2012 20 2025
mp 708 2026 750
mp 708 2027 750
mp 1973 2008 2028
mp 1933 1971 2029
+ 531 798
= 1 2031
+ 2031 0
= 1797 2033
imp 208 2034
imp 2032 2035
= 1 8
= 1584 11
imp 1144 2038
imp 2037 2039
all 2040
= 1797 11
imp 208 2042
imp 2037 2043
all 2044
all 2045
spec 215 1 453
spec 2046 8 2047
spec 2041 926 2048
spec 2036 1079 2049
mp 960 2050 1024
mp 1140 2051 1189
subst 1917 1931 1079 2030 2052
mp 1916 1930 2053
subst 1915 1080 536 1139 2054
spec 218 1156 453
subst 1912 1913 536 2055 2056
mp 1890 1911 2057
mp 960 2058 1024
subst 1853 1860 536 1889 2059
subst 1853 536 464 1859 2060
mp 1850 1851 2061
intro 2062
mp 1813 1848 2063
= 102 1
imp 2065 83
all 2066
imp 2067 83
= 1820 1156
imp 2069 83
all 2070
imp 2071 83
imp 252 2072
imp 2068 2073
= 117 1
imp 2075 83
all 2076
imp 2077 83
= 123 1156
imp 2079 83
all 2080
imp 2081 83
imp 97 2082
imp 2078 2083
all 2084
+ 228 0
= 2086 101
imp 2087 83
all 2088
imp 2089 83
+ 228 20
+ 2091 0
= 2092 124
imp 2093 83
all 2094
imp 2095 83
imp 97 2096
imp 2090 2097
all 2098
all 2099
spec 133 8 453
spec 2100 1 2101
spec 2085 54 2102
spec 2074 8 2103
mp 1774 2104 453
mp 330 2105 453
mp 1809 2064 2106
mp 1803 1804 2107
intro 2108
mp 1788 1796 2109
mp 1774 1787 2110
= 149 1
imp 2112 83
all 2113
imp 2114 83
imp 2115 83
spec 452 1 454
= 217 1
imp 2118 83
all 2119
imp 2120 83
spec 161 1 453
= 217 148
imp 2123 83
all 2124
imp 2125 83
= 217 260
imp 2127 83
all 2128
imp 2129 83
imp 450 252
imp 2130 2131
imp 97 252
imp 330 2133
all 2134
spec 114 54 453
spec 2135 9 2136
spec 2132 1 2137
= 467 9
spec 2124 8 453
= 0 148
refl 9
law 2142
subst 2141 9 536 1193 2143
mp 907 1151 1028
mp 1140 2145 1189
subst 1077 1080 536 1139 2146
subst 1077 536 9 2144 2147
mp 2139 2140 2148
intro 2149
mp 2126 2138 2150
mp 2115 2151 453
mp 2121 2122 2152
intro 2153
mp 2116 2117 2154
mp 1783 2111 2155
mp 298 453 2156
intro 2157
mp 1775 1779 2158
mp 330 1770 2159
intro 2160
intro 2161
gen 2162
gen 2163
gen 2164
intro 2165
imp 297 171
+ 137 0
= 2168 116
imp 2169 83
imp 307 2170
imp 2171 83
imp 2172 83
all 2173
imp 2174 83
imp 303 2175
imp 2176 83
imp 2167 2177
imp 2178 83
imp 2179 83
all 2180
= 283 228
imp 2182 83
imp 282 2183
imp 2184 83
imp 2185 83
all 2186
imp 2187 83
imp 330 2188
imp 2189 83
imp 326 2190
imp 2191 83
imp 2192 83
all 2193
imp 2194 83
spec 338 20 453
spec 2195 8 2196
= 28 116
imp 2198 83
all 2199
imp 2200 83
+ 8 70
= 2202 101
spec 2199 70 453
+ 20 137
= 2205 0
= 8 101
imp 297 2207
= 149 101
imp 2209 83
all 2210
imp 2211 83
+ 396 20
= 2213 116
imp 2214 83
all 2215
imp 2216 83
imp 2217 83
imp 2212 2218
imp 2219 83
imp 303 2220
imp 2221 83
imp 2208 2222
imp 2223 83
imp 1735 298
= 136 228
imp 2226 83
imp 376 2227
imp 2228 83
imp 2229 83
all 2230
imp 2231 83
imp 1698 2232
imp 2233 83
imp 2225 2234
imp 2235 83
= 0 116
imp 1735 2237
= 1738 228
imp 2239 83
all 2240
imp 2241 83
imp 2242 83
imp 307 2243
imp 2244 83
imp 1698 2245
imp 2246 83
imp 2238 2247
imp 2248 83
imp 2249 2169
imp 2236 2250
= 116 1
imp 2252 298
= 217 228
imp 2254 83
all 2255
imp 2256 83
= 10 227
imp 2258 83
all 2259
imp 2260 83
* 228 20
+ 2262 0
= 2263 227
imp 2264 83
imp 2261 2265
imp 2266 83
imp 2267 83
all 2268
imp 2269 83
imp 2257 2270
imp 2271 83
imp 2253 2272
imp 2273 83
= 0 228
imp 2252 2275
+ 235 8
= 2277 227
imp 2278 83
all 2279
imp 2280 83
imp 2281 83
imp 376 2282
imp 2283 83
imp 2257 2284
imp 2285 83
imp 2276 2286
imp 2287 83
imp 2288 379
imp 2274 2289
all 2290
v n7
= 309 2292
imp 2293 83
imp 307 2294
imp 2295 83
imp 2296 83
all 2297
imp 2298 83
imp 303 2299
imp 2300 83
imp 299 2301
imp 2302 83
= 0 227
imp 297 2304
= 397 2292
imp 2306 83
all 2307
imp 2308 83
imp 2309 83
imp 282 2310
imp 2311 83
imp 303 2312
imp 2313 83
imp 2305 2314
imp 2315 83
= 283 227
imp 2316 2317
imp 2303 2318
all 2319
all 2320
spec 420 101 453
spec 2321 20 2322
spec 2291 0 2323
spec 2251 8 2324
mp 2179 2325 453
mp 2224 2326 453
* 0 20
+ 2328 8
+ 137 20
= 0 2330
= 2330 45
* 0 101
= 396 2333
spec 66 20 453
spec 2334 0 2335
refl 238
law 2337
subst 2332 70 2328 2336 2338
subst 2331 238 2329 2339 2338
+ 8 2328
= 28 45
spec 18 8 453
spec 2342 2328 2343
= 2205 28
refl 2202
law 2346
subst 2345 70 2328 2336 2347
subst 2206 2341 2329 2344 2348
subst 2206 2329 238 2340 2349
subst 2206 238 101 2327 2350
mp 2203 2204 2351
intro 2352
mp 2201 453 2353
intro 2354
gen 2355
mp 2181 2197 2356
intro 2357
dne 2358
intro 2359
gen 2360
gen 2361
gen 2362
mp 442 2166 2363
intro 2364
imp 297 83
imp 1735 297
+ 367 0
= 2368 228
imp 2369 83
imp 376 2370
imp 2371 83
imp 2372 83
all 2373
imp 2374 83
imp 1698 2375
imp 2376 83
imp 2367 2377
imp 2378 83
imp 2249 313
imp 2379 2380
imp 1698 2381
imp 2288 382
imp 2274 2383
imp 2257 2384
all 2385
imp 2317 83
imp 282 2387
imp 2388 83
imp 2316 2389
imp 2303 2390
imp 303 2391
all 2392
all 2393
spec 414 101 453
spec 2394 20 2395
spec 2386 8 2396
spec 2382 0 2397
= 1 20
imp 2399 83
= 5 101
imp 2401 83
all 2402
imp 2403 83
imp 961 83
imp 2405 252
imp 91 2406
spec 190 1 453
spec 2407 20 2408
spec 91 20 453
mp 2404 2409 2410
subst 171 1 20 453 1021
mp 297 453 2412
intro 2413
mp 2400 2411 2414
mp 303 2398 2415
mp 320 2416 453
mp 408 2417 453
mp 284 453 453
intro 2419
intro 2420
mp 286 2418 2421
intro 2422
dne 2423
mp 284 453 2424
intro 2425
+ 308 8
= 2427 0
mp 395 453 453
intro 2429
intro 2430
mp 407 453 2431
intro 2432
dne 2433
mp 297 2434 453
spec 6 0 453
= 2427 16
= 308 0
= 308 2328
refl 69
law 2440
subst 2439 20 1 453 2441
subst 2438 531 1 1056 2442
refl 283
law 2444
subst 2437 69 1 2443 2445
subst 2428 5 0 2436 2446
subst 2428 0 101 2435 2447
mp 284 453 2448
intro 2449
mp 2366 2426 2450
intro 2451
dne 2452
intro 2453
intro 2454
gen 2455
gen 2456
gen 2457
gen 2458
mp 421 2365 2459
intro 2460
mp 317 453 453
intro 2462
intro 2463
mp 319 453 2464
intro 2465
dne 2466
mp 303 2467 453
= 149 116
imp 2469 83
all 2470
imp 2471 83
= 2427 116
imp 2473 83
imp 2472 2474
imp 2475 83
+ 1737 20
= 2477 228
imp 2478 83
all 2479
imp 2480 83
imp 2481 83
imp 2472 2482
imp 2483 83
imp 366 2479
imp 2485 83
* 228 116
+ 2487 0
= 2488 227
imp 2489 83
imp 2261 2490
imp 2491 83
= 8 20
imp 2493 83
imp 1144 2494
= 149 228
imp 2496 83
all 2497
imp 2498 83
+ 367 8
= 2500 228
imp 2501 83
imp 2499 2502
imp 2503 83
= 362 227
imp 2505 83
all 2506
imp 2507 83
+ 2487 20
= 2509 227
imp 2510 83
imp 2508 2511
imp 2512 83
* 228 8
+ 2514 0
= 2515 227
imp 2516 83
imp 2261 2517
imp 2518 83
imp 1611 383
imp 2520 83
imp 2519 2521
imp 2513 2522
= 341 2292
imp 2524 83
all 2525
imp 2526 83
* 227 228
+ 2528 101
= 2529 2292
imp 2530 83
imp 2527 2531
imp 2532 83
= 10 2292
imp 2534 83
all 2535
imp 2536 83
* 227 8
+ 2538 0
= 2539 2292
imp 2540 83
imp 2537 2541
imp 2542 83
= 228 8
imp 1144 83
imp 2544 2545
imp 2546 83
imp 2543 2547
imp 2533 2548
all 2549
v n8
= 362 2551
imp 2552 83
all 2553
imp 2554 83
* 2292 227
+ 2556 20
= 2557 2551
imp 2558 83
imp 2555 2559
imp 2560 83
= 10 2551
imp 2562 83
all 2563
imp 2564 83
* 2292 8
+ 2566 0
= 2567 2551
imp 2568 83
imp 2565 2569
imp 2570 83
= 227 8
imp 2572 383
imp 2573 83
imp 2571 2574
imp 2561 2575
all 2576
all 2577
v n9
= 362 2579
imp 2580 83
all 2581
imp 2582 83
* 2551 101
+ 2584 20
= 2585 2579
imp 2586 83
imp 2583 2587
imp 2588 83
= 10 2579
imp 2590 83
all 2591
imp 2592 83
* 2551 8
+ 2594 0
= 2595 2579
imp 2596 83
imp 2593 2597
imp 2598 83
imp 2599 385
imp 2589 2600
all 2601
all 2602
all 2603
v n10
= 368 2605
imp 2606 83
imp 366 2607
imp 2608 83
= 378 2605
imp 2610 83
imp 376 2611
imp 2612 83
imp 2613 385
imp 2609 2614
all 2615
all 2616
all 2617
all 2618
spec 392 228 453
spec 2619 116 2620
spec 2604 101 2621
spec 2578 8 2622
spec 2550 0 2623
spec 2523 20 2624
mp 2504 2625 453
mp 2486 2626 453
mp 2493 453 453
intro 2628
intro 2629
mp 2495 2627 2630
intro 2631
dne 2632
subst 2492 8 20 2633 453
intro 2634
mp 366 453 453
mp 2478 2636 453
intro 2637
mp 2486 2635 2638
mp 372 453 2639
intro 2640
gen 2641
mp 2480 453 2642
intro 2643
dne 2644
intro 2645
mp 2481 453 453
intro 2647
intro 2648
mp 2483 453 2649
intro 2650
dne 2651
mp 2481 2646 2652
intro 2653
mp 2472 453 453
intro 2655
intro 2656
mp 2483 453 2657
intro 2658
dne 2659
mp 2472 2654 2660
intro 2661
= 8 116
imp 1735 2663
imp 1698 2484
imp 2665 83
imp 2664 2666
mp 2665 453 453
intro 2668
intro 2669
mp 2667 453 2670
intro 2671
dne 2672
mp 1698 2673 453
mp 2484 2662 2674
intro 2675
mp 310 453 453
intro 2677
intro 2678
mp 312 453 2679
intro 2680
dne 2681
mp 310 2676 2682
intro 2683
mp 307 453 453
intro 2685
intro 2686
mp 312 453 2687
intro 2688
dne 2689
mp 307 2684 2690
intro 2691
mp 313 2692 453
mp 2476 453 2693
intro 2694
gen 2695
mp 315 2468 2696
intro 2697
dne 2698
intro 2699
intro 2700
intro 2701
gen 2702
gen 2703
gen 2704
gen 2705
mp 415 2461 2706
intro 2707
= 228 173
imp 2709 83
all 2710
spec 253 116 453
= 217 340
imp 2713 83
all 2714
imp 2715 83
= 341 8
imp 2717 83
all 2718
imp 2719 83
imp 2720 252
imp 2716 2721
spec 2135 148 2136
spec 2722 116 2723
imp 91 258
spec 155 1 453
spec 2725 20 2726
mp 2404 2727 2410
mp 2130 2724 2728
intro 2636
intro 2730
mp 371 453 2731
intro 2732
dne 2733
mp 366 2729 2734
mp 2257 2712 2735
= 116 20
imp 207 83
imp 2737 2738
imp 2739 83
= 341 9
imp 2741 83
all 2742
imp 2743 83
* 173 116
+ 2745 101
= 2746 227
imp 2747 83
imp 2744 2748
imp 2749 83
* 173 20
+ 2751 8
= 2752 227
imp 2753 83
imp 153 2754
imp 2755 83
= 102 228
imp 2757 83
all 2758
imp 2759 83
+ 227 0
= 2761 8
imp 2762 83
all 2763
imp 2764 83
= 11 227
imp 2766 83
all 2767
imp 2768 83
= 228 0
imp 2769 2770
imp 2765 2771
spec 194 116 453
spec 2772 20 2773
= 362 148
imp 2775 83
all 2776
imp 2777 83
* 9 101
+ 2779 20
= 2780 2292
+ 58 116
= 2782 2292
= 11 116
imp 2784 83
all 2785
imp 2786 83
imp 2783 2787
imp 2781 2788
imp 2778 2789
= 341 260
imp 2791 83
all 2792
imp 2793 83
* 148 8
+ 2795 101
= 2796 2551
* 148 0
+ 2798 228
= 2799 2551
imp 2800 184
imp 2797 2801
imp 2794 2802
all 2803
+ 342 0
= 2805 340
imp 2806 83
all 2807
imp 2808 83
* 260 8
+ 2810 116
= 2811 2579
+ 265 20
= 2813 2579
imp 2814 184
imp 2812 2815
imp 2809 2816
all 2817
all 2818
= 348 2605
= 351 2605
imp 2821 184
imp 2820 2822
imp 346 2823
all 2824
all 2825
all 2826
v n11
= 348 2828
= 351 2828
imp 2830 184
imp 2829 2831
imp 346 2832
all 2833
all 2834
all 2835
all 2836
spec 360 227 453
spec 2837 0 2838
spec 2827 8 2839
spec 2819 101 2840
spec 2804 20 2841
spec 2790 116 2842
mp 153 2843 453
mp 2753 2844 453
mp 2747 2845 453
mp 2090 2774 2846
= 2805 148
imp 2848 83
all 2849
imp 2850 83
* 9 228
+ 2852 116
= 2853 2292
+ 58 20
= 2855 2292
imp 2856 2769
imp 2854 2857
imp 2851 2858
s 227
+ 2860 0
= 2861 260
imp 2862 83
all 2863
imp 2864 83
+ 2795 228
= 2866 2551
+ 2798 101
= 2868 2551
imp 2869 184
imp 2867 2870
imp 2865 2871
all 2872
s 2292
+ 2874 0
= 2875 340
imp 2876 83
all 2877
imp 2878 83
+ 2810 227
= 2880 2579
imp 2881 2815
imp 2879 2882
all 2883
all 2884
spec 2827 101 2839
spec 2885 8 2886
spec 2873 116 2887
spec 2859 20 2888
mp 2744 2889 453
mp 2747 2890 453
mp 2753 2891 453
mp 2760 2847 2892
mp 2737 453 2893
+ 2745 8
= 2746 2895
+ 0 116
= 2897 45
imp 2898 2737
+ 0 228
= 2900 16
imp 2901 2544
all 2902
spec 49 101 453
spec 2903 8 2904
spec 2899 2745 2905
= 2853 0
= 2292 0
= 2780 2855
refl 116
law 2910
subst 2275 116 20 2893 2911
refl 2752
law 2913
subst 2909 20 116 2912 2914
= 0 2780
subst 2916 2752 227 453 2914
subst 2908 2752 2895 2915 2917
subst 2907 227 2895 2918 453
mp 2896 2906 2919
mp 207 2894 2920
intro 2921
intro 2922
mp 2753 453 453
intro 2924
intro 2925
mp 2755 453 2926
intro 2927
dne 2928
mp 2753 2923 2929
intro 2930
mp 153 453 453
intro 2932
intro 2933
mp 2755 453 2934
intro 2935
dne 2936
mp 153 2931 2937
intro 2938
+ 2333 20
= 2940 2292
imp 2941 83
imp 450 2942
imp 2943 83
subst 2944 228 173 453 453
mp 2756 2939 2945
intro 2946
mp 2747 453 453
intro 2948
intro 2949
mp 2749 453 2950
intro 2951
dne 2952
mp 2747 2947 2953
intro 2954
mp 2744 453 453
intro 2956
intro 2957
mp 2749 453 2958
intro 2959
dne 2960
mp 2744 2955 2961
intro 2962
= 2805 8
imp 2964 83
all 2965
imp 2966 83
* 0 228
+ 2968 116
= 2969 2292
imp 2970 83
imp 2967 2971
imp 2972 83
subst 2973 228 173 453 453
mp 2750 2963 2974
mp 2740 453 2975
intro 2976
gen 2977
mp 2711 2736 2978
intro 2979
dne 2980
intro 2981
intro 2982
gen 2983
gen 2984
gen 2985
gen 2986
gen 2987
gen 2988
mp 393 2708 2989
intro 2990
* 342 20
+ 2992 116
s 2993
+ 2994 0
= 2995 2993
imp 2996 83
all 2997
imp 2998 83
spec 161 348 453
* 342 8
+ 3001 101
+ 3002 0
= 3003 2993
imp 3004 83
all 3005
imp 3006 83
= 2995 3002
imp 3008 83
all 3009
imp 3010 83
* 2860 101
+ 3012 228
s 3013
+ 3014 0
* 2860 20
+ 3016 116
= 3015 3017
imp 3018 83
all 3019
imp 3020 83
+ 3017 0
= 3022 8
imp 3023 83
all 3024
imp 3025 83
= 3015 8
imp 3027 83
all 3028
imp 3029 83
imp 3026 3030
imp 3021 3031
* 2874 116
+ 3033 227
s 3034
+ 3035 0
= 3036 20
imp 3037 83
all 3038
imp 3039 83
= 3036 8
imp 3041 83
all 3042
imp 3043 83
imp 97 3044
imp 3040 3045
all 3046
s 348
spec 114 3048 453
spec 3047 351 3049
spec 3032 348 3050
+ 2992 342
+ 3052 0
= 3053 3002
imp 3054 83
all 3055
imp 3056 83
= 2995 3052
imp 3058 83
all 3059
imp 3060 83
+ 3012 2860
= 3015 3062
imp 3063 83
all 3064
imp 3065 83
+ 3062 0
= 3067 8
imp 3068 83
all 3069
imp 3070 83
imp 3071 3030
imp 3066 3072
+ 347 340
spec 3047 3074 3049
spec 3073 351 3075
+ 2992 340
+ 3077 0
= 3078 3052
imp 3079 83
all 3080
imp 3081 83
= 2995 3077
imp 3083 83
all 3084
imp 3085 83
+ 3012 342
= 3015 3087
imp 3088 83
all 3089
imp 3090 83
+ 3087 0
= 3092 8
imp 3093 83
all 3094
imp 3095 83
imp 3096 3030
imp 3091 3097
+ 347 260
spec 3047 3099 3049
spec 3098 3074 3100
= 3048 3099
= 2994 0
imp 3103 3030
spec 99 3048 453
spec 3104 3099 3105
= 0 3077
addS 347 101
law 3108
refl 3099
law 3110
subst 3107 3099 3048 3109 3111
mp 3102 3106 3112
mp 3086 3101 3113
+ 2992 0
= 3115 2992
imp 3116 83
all 3117
imp 3118 83
+ 3012 0
= 3120 3012
imp 3121 83
all 3122
imp 3123 83
+ 3012 8
= 3092 3125
imp 3126 83
all 3127
imp 3128 83
imp 2967 3129
imp 3124 3130
+ 3033 0
= 3132 3033
imp 3133 83
all 3134
imp 3135 83
+ 3033 20
+ 3137 0
+ 3033 8
= 3138 3139
imp 3140 83
all 3141
imp 3142 83
imp 97 3143
imp 3136 3144
all 3145
s 2551
* 3147 228
+ 3148 0
= 3149 101
imp 3150 83
all 3151
imp 3152 83
+ 3148 20
+ 3154 0
= 3155 124
imp 3156 83
all 3157
imp 3158 83
imp 97 3159
imp 3153 3160
all 3161
all 3162
spec 133 347 453
spec 3163 347 3164
spec 3146 260 3165
spec 3131 340 3166
spec 86 347 453
mp 3119 3167 3168
mp 346 3169 453
mp 3082 3114 3170
mp 3061 3076 3171
+ 3001 0
= 3173 3002
imp 3174 83
all 3175
imp 3176 83
= 3053 3001
imp 3178 83
all 3179
imp 3180 83
= 3067 3016
imp 3182 83
all 3183
imp 3184 83
+ 3016 0
= 3186 8
imp 3187 83
all 3188
imp 3189 83
imp 3190 3071
imp 3185 3191
+ 3033 2874
+ 3193 0
= 3194 20
imp 3195 83
all 3196
imp 3197 83
= 3194 8
imp 3199 83
all 3200
imp 3201 83
imp 97 3202
imp 3198 3203
all 3204
spec 114 3074 453
spec 3205 350 3206
spec 3192 351 3207
* 342 148
+ 3209 0
= 3210 3001
imp 3211 83
all 3212
imp 3213 83
= 3053 3209
imp 3215 83
all 3216
imp 3217 83
* 2860 260
= 3067 3219
imp 3220 83
all 3221
imp 3222 83
+ 3219 0
= 3224 8
imp 3225 83
all 3226
imp 3227 83
imp 3228 3071
imp 3223 3229
* 340 9
spec 3205 3231 3206
spec 3230 350 3232
= 3074 3231
= 3052 0
imp 3235 3071
spec 99 3074 453
spec 3236 3231 3237
= 0 3209
mulS 340 8
law 3240
refl 3231
law 3242
subst 3239 3231 3074 3241 3243
mp 3234 3238 3244
mp 3218 3233 3245
= 2805 342
imp 3247 83
all 3248
imp 3249 83
= 2861 2860
imp 3251 83
all 3252
imp 3253 83
* 2860 8
= 3224 3255
imp 3256 83
all 3257
imp 3258 83
imp 450 3259
imp 3254 3260
= 2875 2874
imp 3262 83
all 3263
imp 3264 83
* 2874 20
+ 3266 0
* 2874 8
= 3267 3268
imp 3269 83
all 3270
imp 3271 83
imp 97 3272
imp 3265 3273
all 3274
+ 3147 0
= 3276 101
imp 3277 83
all 3278
imp 3279 83
* 3147 20
+ 3281 0
= 3282 137
imp 3283 83
all 3284
imp 3285 83
imp 97 3286
imp 3280 3287
all 3288
all 3289
spec 146 340 453
spec 3290 340 3291
spec 3275 9 3292
spec 3261 0 3293
spec 86 340 453
mp 3250 3294 3295
mp 166 3296 453
mp 3214 3246 3297
mp 3181 3208 3298
= 351 351
spec 3175 20 453
refl 351
law 3302
mp 3300 3301 3303
intro 3304
mp 3177 3299 3305
mp 3057 3172 3306
mp 3011 3051 3307
= 351 348
= 3002 0
imp 3310 3026
spec 99 351 453
spec 3311 348 3312
= 0 2993
refl 348
law 3315
subst 3314 348 228 453 3316
subst 3310 228 348 3317 453
mp 3309 3313 3318
mp 3007 3308 3319
mp 2999 3000 3320
intro 3321
imp 184 83
spec 201 0 453
spec 200 8 3324
mp 3323 3325 453
mp 166 3322 3326
intro 3327
dne 3328
intro 3329
intro 3330
intro 3331
gen 3332
gen 3333
gen 3334
gen 3335
gen 3336
gen 3337
mp 361 2991 3338
intro 3339
= 283 116
imp 3341 83
imp 282 3342
imp 3343 83
imp 3344 83
all 3345
imp 3346 83
imp 3347 83
all 3348
imp 3349 83
imp 252 3350
spec 295 8 453
spec 3351 0 3352
spec 2407 0 2408
spec 91 0 453
mp 91 3354 3355
subst 171 1 0 453 1021
mp 171 453 3357
intro 3358
mp 2405 3356 3359
mp 252 3353 3360
imp 2181 83
imp 1735 171
imp 382 83
all 3364
imp 3365 83
imp 1698 3366
imp 3367 83
imp 3363 3368
imp 3369 83
imp 3370 83
all 3371
imp 3372 83
spec 3371 8 453
imp 313 2379
imp 382 2274
all 3376
imp 2389 2303
all 3378
all 3379
spec 324 101 453
spec 3380 20 3381
spec 3377 8 3382
spec 3375 0 3383
mp 287 3384 453
mp 320 3374 3385
intro 3386
mp 3373 453 3387
intro 3388
gen 3389
mp 289 453 3390
intro 3391
dne 3392
mp 3362 453 3393
intro 3394
gen 3395
mp 292 3361 3396
intro 3397
dne 3398
mp 337 453 3399
intro 3400
imp 171 1015
* 8 1
+ 3403 0
= 3404 20
imp 3405 83
imp 199 3406
imp 3407 83
imp 3408 83
all 3409
imp 3410 83
imp 252 3411
imp 3412 83
imp 3402 3413
imp 3414 83
spec 335 1 453
intro 1021
mp 3402 453 3417
imp 252 2405
spec 169 1 453
spec 3419 0 3420
mp 252 3421 453
= 0 8
refl 0
law 3424
subst 3423 0 1 453 3425
mp 961 3422 3426
intro 3427
dne 3428
intro 3429
mp 3412 3418 3430
intro 3431
mp 3415 3416 3432
intro 3433
mp 337 453 3434
intro 3435
mp 172 3401 3436
intro 3437
dne 3438
gen 3439
gen 3440
mp 339 3340 3441
intro 3442
spec 3419 20 3420
imp 166 252
imp 2126 3445
spec 2135 173 2136
spec 3446 20 3447
spec 2725 0 2726
mp 91 3449 3355
mp 258 3448 3450
mp 282 453 453
intro 3452
intro 3453
mp 286 453 3454
intro 3455
dne 3456
mp 282 3451 3457
mp 303 3444 3458
refl 20
law 3460
subst 394 20 1 453 3461
mp 2399 3459 3462
intro 3463
dne 3464
intro 3465
mp 299 453 3466
spec 314 0 453
mp 287 3468 453
intro 3469
intro 3470
mp 317 3467 3471
intro 3472
intro 3473
gen 3474
gen 3475
gen 3476
gen 3477
mp 325 3443 3478
intro 3479
spec 253 0 453
mp 252 3481 453
imp 2175 83
all 3483
imp 3484 83
imp 2188 83
all 3486
imp 3487 83
refl 8
law 3489
subst 422 8 173 453 3490
= 10 148
imp 3492 83
all 3493
imp 3494 83
+ 2798 8
= 3496 116
imp 3497 83
all 3498
imp 3499 83
imp 3500 83
imp 3495 3501
imp 3502 83
imp 3503 83
all 3504
spec 277 0 453
spec 276 20 3506
= 10 340
imp 3508 83
all 3509
imp 3510 83
+ 2810 0
= 3512 228
imp 3513 83
imp 3511 3514
imp 3515 83
imp 3516 83
all 3517
imp 3518 83
imp 3519 83
all 3520
imp 3521 83
= 10 342
imp 3523 83
all 3524
imp 3525 83
+ 347 0
= 3527 227
imp 3528 83
imp 3526 3529
imp 3530 83
imp 3531 83
all 3532
imp 3533 83
imp 3534 83
all 3535
imp 3536 83
spec 3535 0 453
= 149 260
imp 3539 83
all 3540
imp 3541 83
imp 3542 3498
imp 3543 83
spec 3517 8 453
mp 3542 453 453
mp 3497 3546 453
intro 3547
mp 3544 3545 3548
intro 3549
mp 3519 3538 3550
intro 3551
mp 3537 453 3552
intro 3553
gen 3554
mp 3499 453 3555
intro 3556
dne 3557
intro 3558
mp 3500 453 453
intro 3560
intro 3561
mp 3502 453 3562
intro 3563
dne 3564
mp 3500 3559 3565
intro 3566
mp 3495 453 453
intro 3568
intro 3569
mp 3502 453 3570
intro 3571
dne 3572
mp 3495 3567 3573
intro 3574
mp 3503 3575 453
mp 3522 453 3576
intro 3577
gen 3578
mp 3505 3507 3579
intro 3580
dne 3581
subst 3488 173 8 3491 3582
mp 3485 453 3583
intro 3584
gen 3585
mp 176 3482 3586
intro 3587
dne 3588
intro 3589
gen 3590
gen 3591
mp 296 3480 3592
intro 3593
= 266 148
imp 3595 83
all 3596
imp 3597 83
imp 3598 83
imp 264 3599
imp 3600 83
imp 3601 83
all 3602
imp 3603 83
imp 276 3604
all 3605
= 3496 1
imp 3607 83
all 3608
imp 3609 83
imp 3610 83
imp 3495 3611
imp 3612 83
imp 3613 83
all 3614
imp 3615 83
ind 276
+ 58 1
= 3618 1
imp 3619 83
all 3620
imp 3621 83
imp 3622 83
imp 258 3623
imp 3624 83
spec 3614 1 453
spec 258 0 453
mp 258 453 3627
* 173 1
+ 3629 1
= 3630 1
spec 3620 1 453
* 9 1
+ 3633 1
= 3634 0
mul0 173
law 3636
add0 3629
law 3638
subst 3635 3629 1 3637 3639
mp 3631 3632 3640
intro 3641
mp 3622 3628 3642
intro 3643
mp 3625 3626 3644
intro 3645
mp 3616 3617 3646
+ 350 8
= 3648 260
imp 3649 83
all 3650
imp 3651 83
imp 3652 83
imp 3511 3653
imp 3654 83
imp 3655 83
all 3656
imp 3657 83
mp 270 453 453
intro 3659
intro 3660
mp 272 453 3661
intro 3662
dne 3663
* 342 0
+ 3665 8
= 3666 340
imp 3667 83
all 3668
imp 3669 83
imp 3670 83
imp 3526 3671
imp 3672 83
imp 3673 83
all 3674
imp 3675 83
= 9 260
imp 3677 83
s 148
+ 3679 0
= 3680 340
imp 3681 83
all 3682
imp 3683 83
+ 350 148
= 3685 260
imp 3686 83
all 3687
imp 3688 83
imp 3689 83
imp 3684 3690
imp 3691 83
spec 3674 9 453
= 149 340
imp 3694 83
all 3695
imp 3696 83
imp 768 83
s 260
+ 3699 0
= 3700 8
imp 3701 83
all 3702
imp 3703 83
imp 3698 3704
imp 450 3705
spec 190 9 453
spec 3706 260 3707
mp 3697 3708 453
mp 3678 3709 453
mp 3684 453 3710
+ 265 9
= 3712 148
spec 3687 0 453
+ 347 148
= 3715 0
s 266
+ 347 20
s 3718
= 3719 173
refl 3717
law 3721
subst 3720 266 20 453 3722
addS 265 8
law 3724
subst 3716 3717 148 3723 3725
mp 3713 3714 3726
intro 3727
mp 3689 3711 3728
intro 3729
mp 3692 3693 3730
intro 3731
mp 3676 453 3732
intro 3733
+ 350 1
= 3735 260
imp 3736 83
all 3737
imp 3738 83
imp 3739 83
imp 2716 3740
imp 3741 83
spec 3674 1 453
spec 258 101 453
mp 2716 453 3744
* 260 173
+ 3746 1
= 3747 148
spec 3737 173 453
+ 3231 1
= 3750 0
+ 265 260
= 3074 0
+ 64 0
+ 64 148
= 3754 3755
= 0 340
subst 2141 9 260 453 2143
refl 260
law 3759
subst 3757 260 9 3758 3760
+ 58 9
refl 3762
law 3763
subst 3756 9 260 3761 3764
subst 3753 3712 148 3726 3765
mulS 260 0
law 3767
add0 3746
law 3769
subst 3751 3746 3752 3768 3770
subst 3751 3752 148 3766 3771
mp 3748 3749 3772
intro 3773
mp 3739 3745 3774
intro 3775
mp 3742 3743 3776
intro 3777
mp 3676 453 3778
intro 3779
mp 3678 3734 3780
intro 3781
dne 3782
mp 3676 453 3783
intro 3784
gen 3785
mp 269 3664 3786
intro 3787
dne 3788
intro 3789
mp 264 453 453
intro 3791
intro 3792
mp 272 453 3793
intro 3794
dne 3795
mp 264 3790 3796
mp 3658 453 3797
intro 3798
gen 3799
mp 275 453 3800
intro 3801
dne 3802
intro 3803
gen 3804
mp 3606 3647 3805
gen 3806
mp 278 3594 3807
intro 3808
gen 3450
mp 259 3809 3810
intro 3811
spec 178 0 453
mp 172 3813 3428
intro 3814
gen 3815
mp 254 3812 3816
intro 3817
+ 2566 228
+ 2538 116
+ 3819 3820
= 3821 0
* 229 0
+ 3823 231
+ 2292 227
* 3825 8
+ 228 116
+ 3826 3827
= 3828 0
+ 70 231
+ 137 3827
= 3831 2168
refl 3830
law 3833
subst 3832 231 8 453 3834
+ 64 3827
= 3828 3836
refl 3824
law 3838
subst 3837 229 20 453 3839
subst 3829 3830 238 3835 3840
* 0 227
+ 101 116
+ 3842 3843
+ 2968 3844
= 0 3828
+ 2968 3842
+ 3847 3843
* 8 227
* 8 2292
+ 3849 3850
+ 3851 0
+ 3850 0
+ 3849 3853
= 3852 3854
* 20 2292
+ 3856 8
+ 3857 0
+ 3856 11
= 3858 3859
all 3860
spec 26 2968 453
spec 3861 3842 3862
spec 3855 3843 3863
+ 3847 231
+ 3851 3827
= 3866 3852
= 2086 2900
spec 18 116 453
spec 3868 101 3869
refl 3865
law 3871
subst 3867 231 3843 3870 3872
+ 0 3827
= 3828 3874
= 3826 0
+ 228 227
* 3877 0
+ 227 2292
* 3879 8
= 3880 0
+ 235 233
+ 2538 2566
= 3883 0
+ 2968 233
+ 3849 2566
+ 3849 0
= 3886 3887
* 2292 0
* 0 2292
= 3889 3890
spec 66 227 453
spec 3891 0 3892
refl 3885
law 3894
subst 3888 233 3842 3893 3895
+ 0 2566
= 3883 3897
= 233 3842
spec 66 228 453
spec 3899 0 3900
refl 3882
law 3902
subst 3898 235 2968 3901 3903
subst 3884 3885 3847 3896 3904
* 3879 0
+ 233 3889
= 3906 3907
+ 2292 8
* 3909 0
+ 3889 59
= 3910 3911
all 3912
spec 80 228 453
spec 3913 227 3914
spec 3908 0 3915
subst 3881 3882 3847 3905 3916
= 3826 64
+ 2292 0
+ 0 2292
= 3919 3920
spec 18 227 453
spec 3921 228 3922
refl 3823
law 3924
subst 3918 229 3877 3923 3925
subst 3876 3878 3847 3917 3926
subst 3875 3823 3847 3927 3839
subst 3829 3865 3848 3873 3928
subst 3829 3848 3845 3864 3929
subst 3846 3824 3845 3930 3839
+ 3842 116
+ 2968 101
+ 3932 3933
+ 3850 228
+ 3849 116
+ 3935 3936
= 3937 0
+ 2968 3843
+ 3842 3939
+ 3850 3887
= 3941 3854
* 20 2551
+ 3943 11
+ 3943 0
+ 8 3945
= 3944 3946
all 3947
spec 37 3842 453
spec 3948 2968 3949
spec 3942 3843 3950
+ 116 3933
+ 3842 3952
+ 228 3936
+ 3850 3954
= 3955 3853
= 3954 0
+ 2968 231
+ 3849 3827
= 3959 3887
refl 3958
law 3961
subst 3960 231 3843 3870 3962
+ 228 3887
+ 3849 2086
= 3964 3965
+ 227 11
+ 8 2761
= 3967 3968
all 3969
spec 37 116 453
spec 3970 2968 3971
spec 3966 101 3972
subst 3957 3958 3939 3963 3973
refl 3953
law 3975
subst 3956 3952 3939 3974 3976
+ 3935 0
+ 3850 2086
= 3978 3979
+ 3943 8
+ 3981 0
= 3982 3944
all 3983
spec 26 3842 453
spec 3984 116 3985
spec 3980 3933 3986
subst 3938 3953 3940 3977 3987
subst 3938 3940 3845 3951 3988
+ 3932 236
+ 3935 3820
= 3991 3978
= 3820 2897
refl 236
law 3994
subst 3993 235 2968 3901 3995
refl 3990
law 3997
subst 3992 236 3933 3996 3998
+ 0 3820
= 3821 4000
= 3819 2900
refl 234
law 4003
subst 4002 233 3842 3893 4004
refl 237
law 4006
subst 4001 234 3932 4005 4007
subst 3822 3990 3934 3999 4008
subst 3822 3934 3845 3989 4009
subst 3822 3845 3824 3931 4010
subst 3822 3824 238 3841 4011
intro 4012
intro 4013
gen 4014
gen 4015
gen 4016
gen 4017
gen 4018
gen 4019
gen 4020
mp 248 3818 4021
intro 4022
+ 542 8
= 0 4024
= 4024 0
= 4024 16
refl 221
law 4028
subst 4027 220 1 1046 4029
subst 4026 5 0 2436 4030
subst 4025 221 0 4031 4029
subst 208 0 221 4032 453
intro 4033
gen 4034
gen 4035
gen 4036
mp 226 4023 4037
intro 4038
= 9 0
+ 0 54
spec 18 0 453
spec 17 54 4042
= 0 464
= 464 0
s 2
s 1162
= 4047 173
refl 4046
law 4049
subst 4048 2 0 1034 4050
addS 0 1
law 4052
subst 4045 4046 173 4051 4053
refl 4041
law 4055
subst 4044 4041 173 4054 4056
subst 4040 4041 217 4043 4057
gen 4058
mp 219 4039 4059
intro 4060
= 231 0
+ 8 20
+ 20 101
= 4064 28
refl 4063
law 4066
subst 4065 20 0 453 4067
+ 0 101
= 231 4069
refl 209
law 4071
subst 4070 101 8 453 4072
subst 4062 4063 11 4068 4073
intro 4074
intro 4075
gen 4076
gen 4077
gen 4078
gen 4079
mp 216 4061 4080
intro 4081
mp 166 453 3326
intro 4083
dne 4084
intro 4085
gen 4086
gen 4087
mp 206 4082 4088
intro 4089
imp 3423 83
spec 190 0 453
spec 189 8 4092
imp 1776 438
spec 186 8 453
spec 4094 0 4095
mp 180 4096 453
mp 184 4093 4097
imp 208 110
spec 99 8 453
spec 4099 0 4100
subst 3423 0 8 453 3425
mp 93 4101 4102
mp 97 453 4103
intro 4104
mp 4091 4098 4105
intro 4106
gen 4107
gen 4108
mp 202 4090 4109
intro 4110
= 149 20
imp 4112 83
all 4113
imp 4114 83
spec 161 8 453
= 362 20
imp 4117 83
all 4118
imp 4119 83
imp 97 450
imp 4120 4121
= 341 20
imp 4123 83
all 4124
imp 4125 83
imp 97 2720
imp 4126 4127
all 4128
spec 114 9 453
spec 4129 0 4130
spec 4122 8 4131
imp 383 450
imp 110 4133
spec 190 8 453
spec 4134 0 4135
mp 97 4136 453
mp 167 4137 453
mp 166 4132 4138
mp 184 4139 453
mp 4115 4116 4140
intro 4141
dne 4142
intro 4143
intro 4144
gen 4145
gen 4146
mp 195 4111 4147
intro 4148
mp 172 3813 453
= 341 101
imp 4151 83
all 4152
imp 4153 83
spec 4152 0 453
+ 340 8
= 4156 0
= 0 122
refl 124
law 4159
subst 4158 124 20 453 4160
subst 394 20 124 4161 3461
= 4156 117
+ 54 4069
+ 101 173
+ 116 9
= 0 4166
= 4166 0
+ 101 217
+ 116 467
= 4170 0
+ 54 102
+ 54 1699
= 4173 217
= 117 2897
spec 18 101 453
spec 4175 0 4176
refl 4172
law 4178
subst 4174 102 4069 4177 4179
+ 116 217
+ 54 117
= 4181 4182
+ 228 11
+ 8 2086
= 4184 4185
all 4186
spec 37 101 453
spec 4187 54 4188
spec 4183 0 4189
subst 4171 4172 4164 4180 4190
= 4166 117
refl 4165
law 4193
subst 4192 173 217 4058 4194
subst 4168 4169 4164 4191 4195
subst 4167 4165 4164 4196 4194
+ 1669 8
= 4198 0
= 1670 4182
+ 54 11
= 1638 4201
all 4202
spec 26 54 453
spec 4203 101 4204
spec 4200 0 4205
subst 4199 4172 4164 4180 4206
= 4156 16
= 340 0
spec 4175 54 4176
= 0 499
= 499 0
+ 101 1
s 4213
+ 116 1
s 4215
= 4216 173
add0 101
law 4218
refl 4214
law 4220
subst 4217 4213 101 4219 4221
addS 101 1
law 4223
subst 4212 4214 260 4222 4224
refl 478
law 4226
subst 4211 478 260 4225 4227
subst 4209 478 727 4210 4228
refl 362
law 4230
subst 4208 260 727 4229 4231
subst 4157 1655 4164 4207 4232
subst 4157 4164 4165 4197 4233
subst 4163 173 8 3491 4234
subst 4157 124 20 4162 4235
mp 4117 4155 4236
intro 4237
mp 4154 453 4238
intro 4239
gen 4240
mp 176 4150 4241
intro 4242
dne 4243
mp 4120 453 4244
intro 4245
= 101 102
= 0 4213
+ 20 1
add0 20
law 4250
refl 4249
law 4252
subst 4248 4249 20 4251 4253
subst 4247 1 0 3426 4254
subst 1144 28 8 453 4255
mp 40 453 4256
intro 4257
dne 4258
mp 4120 453 4259
intro 4260
mp 172 4246 4261
intro 4262
dne 4263
mp 4120 453 4264
intro 4265
gen 4266
mp 96 453 4267
intro 4268
dne 4269
intro 4270
intro 4271
gen 4272
gen 4273
mp 191 4149 4274
intro 4275
= 11 148
imp 4277 83
all 4278
imp 4279 83
imp 203 4280
all 4281
imp 186 4282
all 4283
imp 91 83
imp 4285 1793
all 4286
ind 186
mp 91 453 3355
intro 4289
dne 4290
intro 4291
gen 4292
mp 4287 4288 4293
= 28 260
imp 4295 83
all 4296
imp 4297 83
= 11 340
imp 4299 83
all 4300
imp 4301 83
spec 155 0 453
spec 154 20 4303
= 117 8
imp 4305 83
all 4306
imp 4307 83
imp 4308 83
imp 4309 2787
spec 4310 0 453
imp 4308 2744
spec 155 20 453
spec 4312 0 4313
mp 110 4314 453
subst 2720 173 8 3491 4315
mp 4120 453 4316
intro 4317
mp 1776 4311 4318
mp 438 4304 4319
subst 4302 173 8 3491 4320
mp 4298 453 4321
intro 4322
gen 4323
mp 176 4150 4324
intro 4325
dne 4326
mp 4280 453 4327
intro 4328
= 11 260
imp 4330 83
all 4331
imp 4332 83
spec 91 9 453
subst 4333 1 0 3426 4334
mp 4280 453 4335
intro 4336
mp 172 4329 4337
intro 4338
dne 4339
intro 4340
gen 4341
intro 4342
gen 4343
mp 4284 4294 4344
mp 187 4276 4345
intro 4346
= 173 1
imp 4348 83
= 9 173
imp 4350 83
all 4351
imp 4352 83
imp 4349 4353
imp 178 4354
all 4355
imp 1015 83
= 1 173
imp 4358 83
all 4359
imp 4360 83
imp 4357 4361
ind 178
mp 1015 453 1021
intro 4364
dne 4365
intro 4366
mp 4362 4363 4367
= 173 173
spec 4351 0 453
refl 173
law 4371
mp 4369 4370 4372
intro 4373
intro 4374
intro 4375
gen 4376
mp 4356 4368 4377
mp 179 4347 4378
intro 4379
mp 166 4132 453
spec 99 0 453
spec 98 8 4382
subst 422 8 0 453 3490
mp 3423 4383 4384
mp 184 4381 4385
mp 4115 4116 4386
intro 4387
intro 4388
gen 4389
gen 4390
mp 170 4380 4391
intro 4392
nz 0
law 4394
+ 8 173
= 4396 1162
+ 0 9
= 4398 2
= 9 1
imp 4399 4400
+ 0 148
= 4402 16
= 148 8
imp 4403 4404
all 4405
spec 49 173 453
spec 4406 1 4407
spec 4401 8 4408
+ 20 9
= 4410 0
+ 148 8
= 4412 0
= 0 4249
refl 1162
law 4415
subst 4414 1162 8 1164 4416
subst 4413 8 1162 4417 453
+ 54 16
= 0 4412
+ 482 8
= 4421 0
+ 54 21
= 4423 217
spec 2342 0 2343
refl 4201
law 4426
subst 4424 11 16 4425 4427
+ 54 28
= 1643 4429
spec 4203 8 4204
spec 4430 0 4431
subst 4422 4201 4419 4428 4432
= 4412 16
spec 2342 54 2343
s 4249
= 4436 173
refl 4047
law 4438
subst 4437 1162 8 1164 4439
addS 8 1
law 4441
subst 1488 4047 9 4440 4442
subst 1854 464 9 4443 1858
subst 768 464 467 4435 4444
refl 10
law 4446
subst 4434 9 467 4445 4447
subst 4413 1638 4419 4433 4448
subst 4420 10 4419 4449 4447
+ 8 217
+ 20 467
= 4452 0
+ 20 217
= 4454 4429
+ 101 11
+ 8 102
= 4456 4457
all 4458
spec 37 8 453
spec 4459 54 4460
spec 4455 0 4461
subst 4453 4201 4419 4428 4462
= 4410 28
refl 4396
law 4465
subst 4464 173 217 4058 4466
subst 4411 4451 4419 4463 4467
subst 4411 4419 10 4450 4468
subst 4411 10 1162 4418 4469
mp 4397 4409 4470
mp 4348 4395 4471
mp 83 453 4472
intro 4473
gen 4474
mp 159 453 4475
intro 4476
dne 4477
intro 4478
gen 4479
mp 162 4393 4480
intro 4481
spec 2776 0 453
+ 260 8
= 4484 173
= 0 124
refl 28
law 4487
subst 4486 28 8 453 4488
subst 422 8 28 4489 3490
= 4484 0
+ 54 45
s 28
s 124
= 0 4494
= 4494 0
+ 45 54
+ 8 101
+ 4498 54
= 4499 0
+ 0 482
= 4451 4201
spec 37 0 453
spec 36 54 4503
spec 4502 20 4504
+ 0 456
+ 8 478
= 4507 11
= 102 4069
spec 18 20 453
spec 4509 54 4510
refl 4506
law 4512
subst 4508 456 482 4511 4513
+ 4498 0
= 4515 4457
spec 26 0 453
spec 25 20 4517
spec 4516 54 4518
subst 4500 4506 4501 4514 4519
subst 4500 4501 4492 4505 4520
s 45
= 0 4499
+ 45 1
s 4524
+ 4498 1
s 4526
= 4527 173
add0 45
law 4529
refl 4525
law 4531
subst 4528 4524 45 4530 4532
addS 45 1
law 4534
subst 4500 4525 4522 4533 4535
refl 4497
law 4537
subst 4523 4497 4522 4536 4538
= 4494 173
spec 4509 0 4510
refl 4493
law 4542
subst 4540 28 45 4541 4543
subst 4496 4522 4497 4539 4544
subst 4496 4497 4492 4521 4545
subst 4495 4493 4492 4546 4543
+ 727 8
= 4548 0
+ 54 124
= 4550 217
refl 4429
law 4552
subst 4551 28 45 4541 4553
= 1655 4172
spec 4203 20 4204
spec 4555 0 4556
subst 4549 4429 4492 4554 4557
= 4484 16
= 0 478
= 478 0
= 4214 173
refl 4436
law 4563
subst 4562 4249 20 4251 4564
addS 20 1
law 4566
subst 4561 4436 148 4565 4567
refl 456
law 4569
subst 4560 456 148 4568 4570
subst 774 456 482 4511 4571
refl 149
law 4573
subst 4559 148 482 4572 4574
subst 4491 1643 4492 4558 4575
subst 4491 4492 4493 4547 4576
subst 4485 28 8 4490 4577
mp 150 4483 4578
intro 4579
mp 2778 453 4580
intro 4581
gen 4582
mp 96 453 4583
intro 4584
dne 4585
intro 4586
gen 4587
gen 4588
mp 156 4482 4589
intro 4590
* 228 101
+ 4592 0
= 4593 135
imp 4594 83
all 4595
imp 4596 83
* 227 116
+ 4598 0
= 4599 4592
imp 4600 83
all 4601
imp 4602 83
* 8 101
+ 4604 1737
+ 4592 4605
= 4606 135
spec 4601 4605 453
* 20 116
+ 4609 64
+ 4598 4610
= 4611 2333
+ 228 8
+ 227 20
= 0 4614
refl 4613
law 4616
subst 4615 4613 116 453 4617
subst 2275 116 4613 4618 2911
* 4614 8
+ 4609 4620
+ 4598 4621
* 4614 0
= 4622 4623
= 0 1699
refl 102
law 4626
subst 4625 102 20 453 4627
subst 394 20 102 4628 3461
= 4622 0
* 101 228
+ 4604 4631
+ 2968 4632
+ 64 4633
* 4613 102
* 4614 1699
= 0 4636
= 4636 0
+ 8 228
* 4639 4069
+ 20 227
+ 8 116
* 4641 4642
= 4643 0
+ 64 4604
+ 2968 4631
+ 4645 4646
* 8 20
+ 4648 4609
* 116 227
+ 3849 4650
+ 4649 4651
= 4652 0
+ 4604 4646
+ 64 4654
+ 4609 4651
+ 4648 4656
+ 4648 0
= 4657 4658
+ 4609 3887
+ 4609 0
+ 3849 4661
= 4660 4662
+ 4631 11
+ 4631 0
+ 8 4665
= 4664 4666
all 4667
spec 37 4604 453
spec 4668 2968 4669
spec 4663 4631 4670
refl 4655
law 4672
subst 4659 4654 4633 4671 4673
+ 4649 0
+ 4648 4661
= 4675 4676
* 20 101
+ 4678 8
+ 4679 0
+ 4678 11
= 4680 4681
all 4682
spec 26 64 453
spec 4683 4604 4684
spec 4677 4646 4685
subst 4653 4655 4634 4674 4686
* 8 4069
* 228 4069
+ 4688 4689
* 20 4642
* 227 4642
+ 4691 4692
= 4693 0
+ 4645 4689
+ 4649 4692
= 4696 4675
= 4692 0
+ 235 4592
+ 2538 4598
= 4700 0
+ 2968 4592
+ 3849 4598
= 4703 3887
spec 3899 101 3900
refl 4702
law 4706
subst 4704 4592 4631 4705 4707
+ 0 4598
= 4700 4709
refl 4699
law 4711
subst 4710 235 2968 3901 4712
subst 4701 4702 4646 4708 4713
* 227 11
+ 2538 233
= 4715 4716
* 2292 11
+ 2566 3889
= 4718 4719
all 4720
spec 74 228 453
spec 4721 0 4722
spec 4717 101 4723
subst 4698 4699 4646 4714 4724
refl 4695
law 4726
subst 4697 4689 4646 4725 4727
+ 0 4692
= 4693 4729
= 4691 0
+ 59 4604
+ 69 4609
+ 0 4609
= 4733 4734
= 70 2328
spec 66 8 453
spec 4736 0 4737
refl 4732
law 4739
subst 4735 59 64 4738 4740
* 101 11
+ 137 396
= 4742 4743
all 4744
spec 74 8 453
spec 4745 0 4746
spec 72 101 4747
subst 4731 4732 4645 4741 4748
refl 4690
law 4750
subst 4730 4688 4645 4749 4751
subst 4694 4695 4647 4728 4752
* 4641 0
+ 70 233
= 4754 4755
* 124 0
+ 396 59
= 4757 4758
all 4759
spec 80 8 453
spec 4760 228 4761
spec 4756 4069 4762
subst 4644 4690 4647 4753 4763
subst 4644 4647 4634 4687 4764
* 4639 102
* 4641 1699
= 4767 4754
refl 4766
law 4769
subst 4768 102 4069 4177 4770
* 0 1699
= 4636 4772
+ 0 227
= 2761 4774
spec 18 228 453
spec 4775 8 4776
refl 4635
law 4778
subst 4773 4613 4639 4777 4779
subst 4638 4766 4640 4771 4780
subst 4638 4640 4634 4765 4781
subst 4637 4635 4634 4782 4779
+ 2968 4604
+ 64 4784
+ 4631 4785
+ 3849 4609
+ 4648 4787
+ 4650 4788
= 4789 0
+ 4631 4784
+ 64 4791
+ 4650 4787
+ 4648 4793
= 4794 4658
= 4793 0
+ 4631 4604
+ 2968 4797
+ 4650 4609
+ 3849 4799
= 4800 3887
+ 4650 0
+ 0 4650
= 4802 4803
spec 18 4631 453
spec 4804 4604 4805
refl 4798
law 4807
subst 4801 4797 4632 4806 4808
+ 4650 3887
+ 3849 4802
= 4810 4811
* 228 2292
+ 4813 11
+ 4813 0
+ 8 4815
= 4814 4816
all 4817
spec 37 4631 453
spec 4818 2968 4819
spec 4812 4604 4820
subst 4796 4798 4633 4809 4821
refl 4792
law 4823
subst 4795 4791 4633 4822 4824
+ 4650 4658
+ 4648 4802
= 4826 4827
spec 4818 64 4819
spec 4828 4784 4829
subst 4790 4792 4634 4825 4830
* 4613 0
+ 4604 4832
+ 4631 4833
+ 4650 4621
= 4835 4802
= 4621 0
+ 64 2968
+ 4604 4838
+ 4648 3849
+ 4609 4840
= 4841 0
+ 4604 2968
+ 64 4843
+ 4609 3849
+ 4648 4845
= 4846 4658
= 4661 4734
spec 18 4604 453
spec 4848 2968 4849
refl 4844
law 4851
subst 4847 4843 4784 4850 4852
+ 4609 4658
= 4854 4676
spec 4668 64 4669
spec 4855 2968 4856
subst 4842 4844 4785 4853 4857
= 4621 4661
= 4620 0
* 4639 0
* 4641 8
= 4862 0
+ 59 235
+ 69 2538
= 4865 0
+ 64 235
+ 4648 2538
= 4868 4658
refl 4867
law 4870
subst 4869 235 2968 3901 4871
+ 0 2538
= 4865 4873
refl 4864
law 4875
subst 4874 59 64 4738 4876
subst 4866 4867 4838 4872 4877
spec 4756 0 4762
subst 4863 4864 4838 4878 4879
= 4620 64
refl 4832
law 4882
subst 4881 4613 4639 4777 4883
subst 4860 4861 4838 4880 4884
refl 4833
law 4886
subst 4859 4832 4838 4885 4887
subst 4837 4839 4785 4858 4888
refl 4834
law 4890
subst 4836 4833 4785 4889 4891
+ 0 4621
= 4622 4893
+ 4592 4833
refl 4895
law 4896
subst 4894 4592 4631 4705 4897
subst 4630 4834 4786 4892 4898
subst 4630 4786 4634 4831 4899
subst 4630 4634 4635 4783 4900
subst 4624 102 20 4629 4901
subst 4612 4613 116 4619 4902
mp 4607 4608 4903
intro 4904
mp 4603 453 4905
intro 4906
gen 4907
mp 105 453 4908
intro 4909
dne 4910
mp 4597 453 4911
intro 4912
gen 4913
mp 120 453 4914
intro 4915
dne 4916
intro 4917
intro 4918
gen 4919
gen 4920
gen 4921
gen 4922
mp 147 4591 4923
intro 4924
+ 228 101
+ 4926 0
= 4927 122
imp 4928 83
all 4929
imp 4930 83
+ 227 116
+ 4932 0
= 4933 4926
imp 4934 83
all 4935
imp 4936 83
+ 4926 11
= 4938 122
spec 4935 11 453
+ 4932 21
= 4941 4069
+ 4614 0
= 4941 4943
= 4941 0
+ 101 228
+ 8 4946
+ 0 4947
+ 4613 102
+ 4614 1699
= 0 4950
= 4950 0
+ 4639 4069
+ 4641 4642
= 4954 0
+ 0 4946
+ 8 4956
spec 4459 0 4460
spec 35 4946 4958
+ 228 4069
+ 8 4960
+ 227 4642
+ 20 4962
= 4963 28
= 4962 0
+ 0 4926
+ 8 4932
= 4967 11
spec 4775 101 4776
refl 4966
law 4970
subst 4968 4926 4946 4969 4971
+ 2292 11
+ 8 3919
= 4973 4974
all 4975
spec 37 228 453
spec 4976 0 4977
spec 3969 101 4978
subst 4965 4966 4956 4972 4979
refl 4961
law 4981
subst 4964 4960 4956 4980 4982
+ 4641 0
+ 20 2761
= 4984 4985
+ 124 0
= 4987 4456
all 4988
spec 26 8 453
spec 4989 228 4990
spec 4986 4069 4991
subst 4955 4961 4957 4983 4992
subst 4955 4957 4948 4959 4993
+ 4639 102
+ 4641 1699
= 4996 4984
refl 4995
law 4998
subst 4997 102 4069 4177 4999
+ 0 1699
= 4950 5001
refl 4949
law 5003
subst 5002 4613 4639 4777 5004
subst 4952 4995 4953 5000 5005
subst 4952 4953 4948 4994 5006
subst 4951 4949 4948 5007 5004
+ 4946 16
+ 116 227
+ 5010 4063
= 5011 0
+ 0 4639
+ 101 5013
+ 8 4641
+ 116 5015
= 5016 0
+ 101 4639
+ 0 5018
+ 116 4641
+ 8 5020
= 5021 11
+ 116 28
+ 20 117
= 5023 5024
spec 4187 8 4188
spec 5025 228 5026
refl 5019
law 5028
subst 5022 5018 4947 5027 5029
+ 116 11
+ 8 117
= 5031 5032
spec 4187 0 4188
spec 5033 4639 5034
subst 5017 5019 4948 5030 5035
+ 228 16
+ 101 5037
+ 227 4063
+ 116 5039
= 5040 117
= 5039 0
+ 0 4613
+ 8 4614
= 5044 11
refl 5043
law 5046
subst 5045 4613 4639 4777 5047
spec 3969 8 4978
subst 5042 5043 5013 5048 5049
refl 5038
law 5051
subst 5041 5037 5013 5050 5052
+ 5010 0
+ 116 2761
= 5054 5055
+ 4613 0
= 5057 4184
all 5058
spec 26 101 453
spec 5059 228 5060
spec 5056 16 5061
subst 5012 5038 5014 5053 5062
subst 5012 5014 4948 5036 5063
+ 4946 11
+ 5010 21
= 5066 5054
refl 5065
law 5068
subst 5067 11 16 4425 5069
+ 0 21
= 4941 5071
refl 4938
law 5073
subst 5072 4926 4946 4969 5074
subst 4945 5065 5009 5070 5075
subst 4945 5009 4948 5064 5076
subst 4945 4948 4949 5008 5077
subst 4944 102 20 4629 5078
subst 4942 4613 116 4619 5079
mp 4939 4940 5080
intro 5081
mp 4937 453 5082
intro 5083
gen 5084
mp 105 453 5085
intro 5086
dne 5087
mp 4931 453 5088
intro 5089
gen 5090
mp 120 453 5091
intro 5092
dne 5093
intro 5094
intro 5095
gen 5096
gen 5097
gen 5098
gen 5099
mp 134 4925 5100
intro 5101
= 117 20
imp 5103 83
all 5104
imp 5105 83
= 5031 20
spec 2088 11 453
+ 228 21
= 5109 0
= 5109 16
= 0 2091
refl 1699
law 5113
subst 5112 1699 101 453 5114
refl 101
law 5116
subst 2237 101 1699 5115 5117
+ 0 4642
+ 1699 0
+ 2091 8
= 0 5121
= 5121 0
+ 4642 0
+ 20 228
+ 5125 8
= 5126 0
+ 8 2897
spec 35 116 4958
+ 20 4613
= 5130 28
spec 3868 0 3869
refl 5032
law 5133
subst 5131 117 2897 5132 5134
+ 5125 0
+ 20 2086
= 5136 5137
spec 4989 116 4990
spec 5138 0 5139
subst 5127 5032 5128 5135 5140
subst 5127 5128 5119 5129 5141
= 5121 16
spec 3868 8 3869
refl 5120
law 5145
subst 5143 1699 4642 5144 5146
subst 5123 5124 5119 5142 5147
subst 5122 5120 5119 5148 5146
+ 116 16
+ 228 4063
= 5151 0
+ 8 2091
= 5153 11
refl 5001
law 5155
subst 5154 1699 4642 5144 5156
spec 3970 0 3971
spec 4186 8 5158
subst 5152 5001 5119 5157 5159
= 5109 2086
refl 5031
law 5162
subst 5161 11 16 4425 5163
subst 5110 5150 5119 5160 5164
subst 5110 5119 5120 5149 5165
subst 5111 1699 101 5118 5166
subst 5110 102 20 4629 5167
mp 5107 5108 5168
intro 5169
mp 2090 453 5170
intro 5171
gen 5172
mp 105 453 5173
intro 5174
dne 5175
mp 5106 453 5176
intro 5177
gen 5178
mp 105 453 5179
intro 5180
dne 5181
intro 5182
intro 5183
gen 5184
gen 5185
gen 5186
mp 115 5102 5187
intro 5188
= 1162 0
spec 95 1 453
= 4249 0
subst 5192 8 0 453 1164
mp 5190 5191 5193
intro 5194
intro 5195
gen 5196
gen 5197
mp 100 5189 5198
intro 5199
spec 89 0 453
mp 6 5201 2436
intro 5202
gen 5203
mp 92 5200 5204
intro 5205
spec 84 1 453
mp 3 5207 1034
intro 5208
gen 5209
mp 87 5206 5210
intro 5211
* 209 8
= 5213 0
* 0 21
* 8 209
= 5216 0
+ 2328 64
+ 4604 4648
= 5219 0
+ 70 64
+ 137 4648
= 5222 2168
spec 66 0 453
spec 65 8 5224
refl 5221
law 5226
subst 5223 64 59 5225 5227
+ 0 4648
= 5219 5229
spec 65 20 5224
refl 5218
law 5232
subst 5230 2328 70 5231 5233
subst 5220 5221 77 5228 5234
* 8 102
+ 4604 59
= 5236 5237
spec 74 0 453
spec 73 20 5239
spec 5238 8 5240
subst 5217 5218 77 5235 5241
* 209 0
* 0 209
= 5243 5244
spec 66 21 453
spec 5245 0 5246
subst 5214 5215 77 5242 5247
gen 5248
gen 5249
gen 5250
mp 81 5212 5251
intro 5252
* 20 4396
* 20 173
+ 69 5255
= 5254 5256
imp 72 5257
all 5258
* 8 2
+ 59 3403
= 5260 5261
ind 72
* 20 1162
= 5264 0
= 69 0
+ 59 1
+ 69 1
= 5268 283
* 20 1
= 0 5270
mul0 8
law 5272
refl 3403
law 5274
subst 5271 3403 1 5273 5275
refl 5267
law 5277
subst 5269 1 3403 5276 5278
= 0 5268
add0 59
law 5281
subst 5280 5267 59 5282 5278
subst 5266 5267 5261 5279 5283
= 5264 70
refl 5260
law 5286
subst 5285 2 0 1034 5287
subst 5265 59 5261 5284 5288
mp 5262 5263 5289
* 101 4410
= 5291 0
* 20 12
s 21
* 101 5294
= 5295 0
+ 68 20
* 101 21
+ 5298 101
= 5299 0
+ 71 20
+ 308 137
+ 5302 101
= 5303 0
+ 70 20
+ 69 5305
+ 137 101
+ 308 5307
= 5308 309
* 101 9
= 0 5310
mulS 20 0
law 5312
refl 5255
law 5314
subst 5311 5255 5305 5313 5315
refl 5306
law 5317
subst 5309 5305 5255 5316 5318
+ 5302 0
+ 308 2168
= 5320 5321
+ 2500 0
+ 367 11
= 5323 5324
all 5325
spec 26 69 453
spec 5326 70 5327
spec 5322 20 5328
subst 5304 5306 5256 5319 5329
= 5299 4069
refl 5297
law 5332
subst 5331 68 71 453 5333
subst 5300 5301 5256 5330 5334
mulS 20 11
law 5336
subst 5296 5297 5256 5335 5337
= 5291 396
addS 8 0
law 5340
refl 5254
law 5342
subst 5339 4396 12 5341 5343
subst 5292 5293 5256 5338 5344
intro 5345
gen 5346
mp 5259 5290 5347
gen 5348
gen 5349
mp 75 5253 5350
intro 5351
* 8 173
* 173 8
= 5353 5354
imp 65 5355
all 5356
* 0 1
= 5358 51
ind 65
= 3403 0
= 0 531
refl 51
law 5363
subst 5362 51 1 1183 5364
mul0 0
law 5366
subst 5361 1 51 5365 5367
mp 5359 5360 5368
* 20 9
= 5370 0
+ 59 8
+ 69 20
= 5373 0
+ 64 8
* 9 20
= 0 5376
spec 62 0 453
spec 61 8 5378
refl 5354
law 5380
subst 5377 5354 5375 5379 5381
= 5373 45
refl 5372
law 5384
subst 5383 59 64 453 5385
subst 5374 5375 5354 5382 5386
mulS 8 0
law 5388
subst 5371 5372 5354 5387 5389
intro 5390
gen 5391
mp 5357 5369 5392
gen 5393
mp 67 5352 5394
intro 5395
* 9 173
+ 5353 173
= 5397 5398
imp 61 5399
all 5400
+ 5358 1
= 3629 5402
ind 61
= 3633 0
+ 3403 1
= 0 5406
add0 5358
law 5408
refl 5402
law 5410
subst 5407 5402 5358 5409 5411
= 0 3403
refl 5358
law 5414
subst 5413 5358 1 5367 5415
subst 961 5358 5402 5412 5416
subst 5405 1 5402 5417 3637
mp 5403 5404 5418
* 148 9
= 5420 0
+ 2795 148
= 5422 0
+ 60 9
+ 69 8
+ 5425 148
= 5426 0
+ 60 8
s 5428
+ 5425 20
s 5430
= 5431 0
+ 5372 0
s 5433
+ 5373 8
s 5435
= 5436 0
+ 5372 173
+ 5373 9
= 5439 4398
= 0 5370
refl 5353
law 5442
subst 5441 5353 5372 5389 5443
refl 5438
law 5445
subst 5440 5372 5353 5444 5446
= 0 5439
addS 5372 0
law 5449
subst 5448 5438 5434 5450 5446
subst 5437 5438 5398 5447 5451
= 5431 173
+ 5425 0
+ 283 8
= 5454 5455
+ 2427 0
+ 309 8
= 5457 5458
all 5459
spec 32 59 453
spec 5460 0 5461
spec 5456 8 5462
refl 5429
law 5464
subst 5453 5428 5433 5463 5465
subst 5432 5434 5398 5452 5466
addS 60 8
law 5468
subst 5427 5429 5398 5467 5469
= 5422 4402
subst 5471 58 60 453 3764
subst 5423 5424 5398 5470 5472
mulS 9 0
law 5474
subst 5421 3762 5398 5473 5475
intro 5476
gen 5477
mp 5401 5419 5478
gen 5479
mp 63 5396 5480
intro 5481
* 54 173
= 5483 173
imp 56 5484
all 5485
* 54 1
= 5487 1
ind 56
mul0 54
law 5490
mp 5488 5489 5491
* 54 9
= 5493 0
+ 55 54
+ 524 54
= 5496 0
+ 55 1
s 5498
+ 524 1
s 5500
= 5501 0
s 55
s 524
= 5504 173
refl 5503
law 5506
subst 5505 55 0 453 5507
= 5501 173
add0 55
law 5510
refl 5499
law 5512
subst 5509 5498 55 5511 5513
subst 5502 5503 173 5508 5514
addS 55 1
law 5516
subst 5497 5499 173 5515 5517
mulS 54 0
law 5519
subst 5494 5495 173 5518 5520
intro 5521
gen 5522
mp 5486 5492 5523
mp 57 5482 5524
intro 5525
* 1 173
= 5527 1
imp 52 5528
all 5529
* 1 1
= 5531 1
ind 52
mul0 1
law 5534
mp 5532 5533 5535
* 1 9
= 5537 0
+ 531 1
= 5539 0
add0 51
law 5541
subst 5540 51 1 453 5542
mulS 1 0
law 5544
subst 5538 883 1 5543 5545
intro 5546
gen 5547
mp 5530 5536 5548
mp 53 5526 5549
intro 5550
= 102 28
= 101 20
imp 5552 5553
= 117 11
imp 5555 1611
all 5556
spec 43 20 453
spec 5557 8 5558
spec 5554 0 5559
= 124 0
= 4498 0
spec 17 8 4042
subst 5562 16 11 5563 453
subst 5561 45 11 5564 4541
mp 39 5560 5565
intro 5566
gen 5567
gen 5568
gen 5569
mp 50 5551 5570
intro 5571
+ 20 173
= 5573 4396
imp 5574 40
imp 41 5575
all 5576
= 1162 2
imp 5578 93
ind 41
subst 5192 2 0 1034 453
subst 208 1162 0 5581 4417
intro 5582
mp 5579 5580 5583
= 4493 12
inj 28 11
law 5586
+ 101 9
= 5588 0
subst 5589 4396 12 5341 453
= 0 5588
addS 20 0
law 5592
refl 5573
law 5594
subst 5591 5573 4493 5593 5595
subst 4496 5573 12 5590 5596
mp 5585 5587 5597
mp 39 453 5598
intro 5599
intro 5600
gen 5601
mp 5577 5584 5602
gen 5603
gen 5604
mp 44 5572 5605
intro 5606
+ 101 21
= 5608 0
+ 209 8
= 5610 0
+ 4063 0
+ 4064 0
+ 20 102
= 5613 5614
spec 4989 20 4990
spec 5615 0 5616
= 5610 16
spec 4509 8 4510
refl 22
law 5620
subst 5618 21 4063 5619 5621
subst 5611 5612 34 5617 5622
= 0 5610
+ 209 0
+ 101 28
= 5625 5626
= 5120 5031
all 5628
spec 26 20 453
spec 5629 8 5630
spec 5627 0 5631
subst 5624 22 23 5632 5621
subst 5609 22 34 5623 5633
gen 5634
gen 5635
gen 5636
mp 38 5607 5637
intro 5638
+ 20 16
+ 124 20
= 0 5641
spec 5629 0 5630
spec 4988 8 5643
refl 29
law 5645
subst 5642 29 5640 5644 5646
= 5608 102
refl 23
law 5649
subst 5648 11 16 4425 5650
subst 5609 5640 29 5647 5651
subst 5611 23 29 5652 5632
gen 5653
gen 5654
gen 5655
mp 33 5639 5656
intro 5657
+ 21 173
+ 20 4396
= 5659 5660
imp 24 5661
all 5662
+ 11 1
+ 8 2
= 5664 5665
ind 24
+ 21 1
= 5668 0
= 21 28
= 0 1162
refl 2
law 5672
subst 5671 2 0 1034 5673
refl 11
law 5675
subst 5670 0 2 5674 5676
add0 11
law 5678
subst 5669 11 5665 5677 5679
mp 5666 5667 5680
+ 209 9
= 5682 0
s 22
s 5610
= 5685 0
s 23
s 5608
= 5688 0
+ 20 12
+ 101 5294
= 5691 102
= 0 4410
subst 5693 4396 12 5341 4466
refl 5690
law 5695
subst 5692 12 4396 5694 5696
= 0 5691
addS 20 11
law 5699
subst 5698 5690 5687 5700 5696
subst 5689 5690 5660 5697 5701
= 5685 173
refl 5684
law 5704
subst 5703 22 23 453 5705
subst 5686 5687 5660 5702 5706
addS 21 0
law 5708
subst 5683 5684 5660 5707 5709
intro 5710
gen 5711
mp 5663 5681 5712
gen 5713
gen 5714
mp 27 5658 5715
intro 5716
+ 173 8
= 4396 5718
imp 17 5719
all 5720
= 2 5
ind 17
= 0 1156
refl 5
law 5725
subst 5724 5 0 2436 5726
subst 5190 0 5 5727 1034
mp 5722 5723 5728
= 5294 0
s 16
+ 9 20
= 0 5732
spec 14 0 453
spec 13 8 5734
refl 5718
law 5736
subst 5733 5718 5731 5735 5737
= 5294 173
refl 12
law 5740
subst 5739 11 16 453 5741
subst 5730 5731 5718 5738 5742
subst 4411 12 5718 5743 5341
intro 5744
gen 5745
mp 5721 5729 5746
gen 5747
mp 19 5717 5748
intro 5749
+ 9 173
s 4396
= 5751 5752
imp 13 5753
all 5754
+ 173 1
= 5756 4046
ind 13
+ 9 1
= 5759 0
subst 4350 0 2 5674 4372
add0 173
law 5762
subst 5760 173 4046 5761 5763
mp 5757 5758 5764
+ 148 9
= 5766 0
s 10
s 4412
= 5769 0
s 12
s 5294
= 5772 173
refl 5771
law 5774
subst 5773 12 4396 5694 5775
= 5769 173
refl 5768
law 5778
subst 5777 10 12 453 5779
subst 5770 5771 5752 5776 5780
addS 9 0
law 5782
subst 5767 5768 5752 5781 5783
intro 5784
gen 5785
mp 5755 5765 5786
gen 5787
mp 15 5750 5788
intro 5789
+ 1 173
= 5791 173
imp 6 5792
all 5793
ind 6
mp 708 5795 1040
+ 1 9
= 5797 0
s 5
= 1845 173
refl 5799
law 5801
subst 5800 5 0 453 5802
addS 1 0
law 5804
subst 5798 5799 173 5803 5805
intro 5806
gen 5807
mp 5794 5796 5808
mp 7 5790 5809
intro 5810
gen 1034
mp 4 5811 5812"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 17
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 17 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → (((((n0 = 0) → (n2 = (Nat.succ 0))) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n1 = 0) → False) → ((((n0 = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = (Nat.succ 0)))))) → (∃ n3 : Nat, ((n2 + n3) = n1))))))) :=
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
