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
v n4
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n2
+ 12 2
v n1
+ 13 14
= 15 0
imp 11 16
+ 6 4
= 18 3
imp 19 8
all 20
imp 21 8
= 14 1
imp 22 23
imp 24 8
imp 17 25
imp 26 8
+ 13 4
= 28 6
imp 29 8
all 30
imp 31 8
+ 14 2
+ 33 4
= 34 0
imp 32 35
= 18 13
imp 37 8
all 38
imp 39 8
= 4 1
imp 40 41
imp 42 8
imp 36 43
imp 44 8
s 0
+ 46 4
= 47 6
imp 48 8
all 49
imp 50 8
= 4 12
imp 51 52
imp 45 53
imp 27 54
all 55
all 56
all 57
all 58"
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
= 28 96
imp 175 83
all 176
imp 177 83
imp 178 155
imp 101 145
imp 180 83
imp 179 181
imp 182 83
= 11 96
imp 184 83
all 185
imp 186 83
imp 183 187
all 188
all 189
all 190
= 97 111
imp 192 83
all 193
imp 194 83
= 21 96
imp 195 196
= 8 1
imp 116 198
imp 199 83
imp 197 200
imp 201 83
imp 195 175
imp 116 145
imp 204 83
imp 203 205
imp 206 83
imp 207 88
imp 202 208
all 209
all 210
all 211
all 212
= 10 20
imp 214 83
all 215
imp 216 83
imp 154 217
all 218
all 219
imp 166 83
imp 221 158
all 222
all 223
= 96 8
= 20 0
+ 96 20
= 227 11
imp 226 228
imp 225 229
all 230
all 231
all 232
all 233
+ 54 0
= 147 235
all 236
* 1 20
+ 238 0
= 8 239
imp 88 240
all 241
all 242
all 243
v n6
v n5
+ 245 246
= 247 20
+ 111 96
= 249 8
* 245 0
+ 251 111
* 246 0
+ 253 96
+ 252 254
+ 70 8
= 255 256
imp 250 257
imp 248 258
all 259
all 260
all 261
all 262
all 263
all 264
all 265
= 28 111
imp 267 83
all 268
imp 269 83
= 11 111
imp 271 83
all 272
imp 273 83
+ 20 54
+ 275 0
= 276 111
imp 277 83
all 278
imp 279 83
+ 8 54
+ 281 20
= 282 96
imp 280 283
= 112 275
imp 285 83
all 286
imp 287 83
= 20 1
imp 288 289
imp 290 83
imp 284 291
imp 292 83
+ 281 0
= 294 96
imp 280 295
imp 288 145
imp 297 83
imp 296 298
imp 299 83
+ 96 54
+ 301 0
= 302 246
imp 303 83
all 304
imp 305 83
+ 275 8
= 307 111
imp 306 308
+ 246 0
= 310 301
imp 311 83
all 312
imp 313 83
imp 314 198
imp 315 83
imp 309 316
imp 317 83
imp 306 277
imp 314 145
imp 320 83
imp 319 321
imp 322 83
imp 323 88
imp 318 324
+ 111 54
+ 326 0
= 327 245
imp 328 83
all 329
imp 330 83
+ 301 8
= 332 246
imp 331 333
+ 245 0
= 335 326
imp 336 83
all 337
imp 338 83
imp 339 198
imp 340 83
imp 334 341
imp 342 83
imp 331 303
imp 339 145
imp 345 83
imp 344 346
imp 347 83
imp 348 88
imp 343 349
all 350
v n7
= 97 352
imp 353 83
all 354
imp 355 83
= 21 245
imp 356 357
+ 352 0
= 359 96
imp 360 83
all 361
imp 362 83
imp 363 198
imp 364 83
imp 358 365
imp 366 83
= 28 245
imp 356 368
imp 363 145
imp 370 83
imp 369 371
imp 372 83
imp 373 88
imp 367 374
all 375
all 376
hyp
spec 212 96 378
spec 377 281 379
spec 351 0 380
spec 325 20 381
mp 300 382 378
= 302 111
imp 384 83
all 385
imp 386 83
= 307 96
imp 387 388
= 112 301
imp 390 83
all 391
imp 392 83
imp 393 198
+ 275 96
= 112 395
imp 396 83
all 397
imp 398 83
+ 395 0
= 400 111
imp 401 83
all 402
imp 403 83
+ 301 111
+ 405 0
= 406 8
imp 407 83
all 408
imp 409 83
= 11 405
imp 411 83
all 412
imp 413 83
= 395 0
imp 414 415
imp 410 416
spec 173 282 378
spec 417 96 418
s 111
+ 420 0
= 421 395
imp 422 83
all 423
imp 424 83
imp 425 83
s 246
+ 427 0
= 428 8
imp 429 83
all 430
imp 431 83
imp 432 83
= 11 246
imp 434 83
all 435
imp 436 83
imp 433 437
spec 223 96 378
spec 438 282 439
+ 111 395
s 441
+ 442 0
= 443 441
imp 444 83
all 445
imp 446 83
+ 96 282
spec 143 448 378
+ 301 20
+ 450 420
+ 451 0
= 452 441
imp 453 83
all 454
imp 455 83
= 443 451
imp 457 83
all 458
imp 459 83
+ 246 405
s 461
+ 462 0
+ 326 96
+ 464 427
= 463 465
imp 466 83
all 467
imp 468 83
+ 465 0
= 470 8
imp 471 83
all 472
imp 473 83
= 463 8
imp 475 83
all 476
imp 477 83
imp 474 478
imp 469 479
+ 326 246
+ 245 481
s 482
+ 483 0
= 484 20
imp 485 83
all 486
imp 487 83
= 484 8
imp 489 83
all 490
imp 491 83
imp 92 492
imp 488 493
all 494
s 96
+ 307 496
s 448
spec 109 498 378
spec 495 497 499
spec 480 448 500
+ 498 1
= 502 497
spec 458 1 378
+ 442 1
= 505 0
* 54 8
* 54 20
* 54 96
s 54
+ 509 510
+ 508 511
+ 507 512
+ 51 513
= 0 451
= 451 0
* 1 96
+ 517 54
+ 508 518
+ 507 519
+ 51 520
* 1 8
+ 509 54
+ 238 523
+ 522 524
+ 51 525
+ 521 526
+ 520 525
= 528 513
+ 1 1
= 530 1
* 1 111
+ 532 54
+ 509 533
+ 508 534
* 54 111
+ 536 54
+ 517 537
+ 238 538
+ 535 539
+ 536 510
+ 509 541
+ 508 542
= 540 543
+ 51 535
+ 51 539
+ 545 546
+ 51 543
= 547 548
imp 544 549
imp 531 550
* 1 246
+ 552 54
+ 536 553
+ 509 554
* 54 246
+ 556 54
+ 532 557
+ 517 558
+ 555 559
= 560 8
+ 51 555
+ 51 559
+ 562 563
+ 51 8
= 564 565
imp 561 566
imp 531 567
all 568
= 530 20
* 1 245
+ 571 54
+ 556 572
+ 536 573
* 54 245
+ 575 54
+ 552 576
+ 532 577
+ 574 578
= 579 8
+ 51 574
+ 51 578
+ 581 582
= 583 256
imp 580 584
imp 570 585
all 586
all 587
* 1 352
+ 589 54
+ 575 590
+ 556 591
+ 592 96
= 593 8
+ 51 592
+ 51 96
+ 595 596
= 597 256
imp 594 598
imp 570 599
all 600
all 601
all 602
+ 51 111
+ 604 596
= 605 256
imp 250 606
imp 570 607
all 608
all 609
all 610
all 611
+ 1 246
= 613 20
+ 604 254
= 615 256
imp 250 616
imp 614 617
all 618
all 619
all 620
all 621
all 622
spec 265 1 378
spec 623 1 624
spec 612 520 625
spec 603 525 626
spec 588 1 627
spec 569 513 628
spec 551 0 629
spec 3 1 378
mp 531 630 631
+ 519 524
= 633 512
+ 54 1
= 635 54
+ 534 538
= 637 542
+ 55 534
+ 51 538
+ 639 640
+ 55 542
= 641 642
imp 638 643
imp 636 644
+ 554 558
= 646 8
+ 55 554
+ 51 558
+ 648 649
+ 55 8
= 650 651
imp 647 652
imp 636 653
all 654
= 635 20
+ 573 577
= 657 8
+ 55 573
+ 51 577
+ 659 660
= 661 256
imp 658 662
imp 656 663
all 664
all 665
+ 591 96
= 667 8
+ 55 591
+ 669 596
= 670 256
imp 668 671
imp 656 672
all 673
all 674
all 675
+ 55 111
+ 677 596
= 678 256
imp 250 679
imp 656 680
all 681
all 682
all 683
all 684
+ 54 246
= 686 20
+ 677 254
= 688 256
imp 250 689
imp 687 690
all 691
all 692
all 693
all 694
all 695
spec 265 54 378
spec 696 1 697
spec 685 519 698
spec 676 524 699
spec 666 54 700
spec 655 512 701
spec 645 8 702
spec 3 54 378
mp 636 703 704
+ 518 523
= 706 511
+ 533 537
= 708 541
+ 55 533
+ 51 537
+ 710 711
+ 55 541
= 712 713
imp 709 714
imp 636 715
+ 553 557
= 717 8
+ 55 553
+ 51 557
+ 719 720
= 721 651
imp 718 722
imp 636 723
all 724
+ 572 576
= 726 8
+ 55 572
+ 51 576
+ 728 729
= 730 256
imp 727 731
imp 656 732
all 733
all 734
+ 590 96
= 736 8
+ 55 590
+ 738 596
= 739 256
imp 737 740
imp 656 741
all 742
all 743
all 744
spec 685 518 698
spec 745 523 746
spec 735 54 747
spec 725 511 748
spec 716 20 749
mp 636 750 704
+ 54 54
= 752 510
+ 1 54
= 754 54
+ 51 54
+ 55 54
+ 756 757
+ 55 510
= 758 759
imp 753 760
imp 755 761
= 752 8
= 758 651
imp 763 764
imp 755 765
all 766
= 754 20
= 758 256
imp 763 769
imp 768 770
all 771
all 772
+ 54 96
= 774 8
+ 55 96
+ 756 776
= 777 256
imp 775 778
imp 768 779
all 780
all 781
all 782
+ 604 776
= 784 256
imp 250 785
imp 768 786
all 787
all 788
all 789
all 790
spec 623 54 624
spec 791 54 792
spec 783 54 793
spec 773 54 794
spec 767 510 795
spec 762 96 796
spec 6 54 378
mp 755 797 798
= 752 0
s 635
= 801 147
refl 801
law 803
subst 802 635 54 704 804
addS 54 1
law 806
subst 800 801 510 805 807
mp 753 799 808
mp 707 751 809
mp 634 705 810
mp 529 632 811
= 496 526
= 307 521
+ 522 535
= 450 815
= 420 0
+ 815 0
= 451 818
imp 817 819
imp 816 820
= 464 8
= 427 0
= 465 11
imp 823 824
imp 822 825
all 826
+ 246 54
+ 828 111
= 829 8
+ 829 20
= 831 11
imp 226 832
imp 830 833
all 834
all 835
spec 233 307 378
spec 836 496 837
spec 827 521 838
spec 821 526 839
= 450 0
+ 522 519
+ 51 842
+ 517 1
+ 238 844
+ 507 845
+ 51 846
+ 843 847
+ 842 846
= 849 520
+ 238 534
+ 532 1
+ 517 852
+ 508 853
+ 851 854
= 855 535
+ 51 851
+ 51 854
+ 857 858
= 859 545
imp 856 860
imp 531 861
+ 517 554
+ 552 1
+ 532 864
+ 509 865
+ 863 866
= 867 8
+ 51 863
+ 51 866
+ 869 870
= 871 565
imp 868 872
imp 531 873
all 874
+ 532 573
+ 571 1
+ 552 877
+ 536 878
+ 876 879
= 880 8
+ 51 876
+ 51 879
+ 882 883
= 884 256
imp 881 885
imp 570 886
all 887
all 888
+ 552 591
+ 890 96
= 891 8
+ 51 890
+ 893 596
= 894 256
imp 892 895
imp 570 896
all 897
all 898
all 899
spec 612 842 625
spec 900 846 901
spec 889 1 902
spec 875 520 903
spec 862 0 904
mp 531 905 631
+ 519 845
= 907 519
+ 534 853
= 909 534
+ 51 534
+ 55 853
+ 911 912
= 913 639
imp 910 914
imp 755 915
+ 554 865
= 917 8
+ 51 554
+ 55 865
+ 919 920
= 921 651
imp 918 922
imp 755 923
all 924
+ 573 878
= 926 8
+ 51 573
+ 55 878
+ 928 929
= 930 256
imp 927 931
imp 768 932
all 933
all 934
+ 51 591
+ 936 776
= 937 256
imp 668 938
imp 768 939
all 940
all 941
all 942
spec 791 519 792
spec 943 845 944
spec 935 54 945
spec 925 519 946
spec 916 8 947
mp 755 948 798
+ 518 844
= 950 518
+ 533 852
= 952 533
+ 51 852
+ 710 954
= 955 710
imp 953 956
imp 636 957
+ 553 864
= 959 8
+ 51 864
+ 719 961
= 962 651
imp 960 963
imp 636 964
all 965
+ 572 877
= 967 8
+ 51 877
+ 728 969
= 970 256
imp 968 971
imp 656 972
all 973
all 974
spec 745 844 746
spec 975 54 976
spec 966 518 977
spec 958 20 978
mp 636 979 704
+ 51 1
+ 756 981
= 982 756
imp 636 983
imp 531 984
= 635 8
= 982 565
imp 986 987
imp 531 988
all 989
= 982 256
imp 986 991
imp 570 992
all 993
all 994
+ 756 596
= 996 256
imp 775 997
imp 570 998
all 999
all 1000
all 1001
spec 612 54 625
spec 1002 1 1003
spec 995 1 1004
spec 990 54 1005
spec 985 96 1006
mp 531 1007 631
mp 636 1008 704
mp 951 980 1009
mp 908 949 1010
mp 850 906 1011
= 8 847
= 275 843
+ 522 851
= 301 1015
+ 1015 0
= 450 1017
imp 226 1018
imp 1016 1019
= 326 8
= 96 0
= 464 11
imp 1022 1023
imp 1021 1024
all 1025
= 828 8
+ 828 20
= 1028 11
imp 226 1029
imp 1027 1030
all 1031
all 1032
spec 233 275 378
spec 1033 8 1034
spec 1026 843 1035
spec 1020 847 1036
= 301 0
+ 508 844
+ 522 1039
+ 51 1040
+ 238 518
+ 522 1042
+ 51 1043
+ 1041 1044
+ 1040 1043
= 1046 842
+ 509 852
+ 238 1048
+ 517 533
+ 238 1050
+ 1049 1051
= 1052 851
+ 51 1049
+ 51 1051
+ 1054 1055
= 1056 857
imp 1053 1057
imp 531 1058
+ 536 864
+ 517 1060
+ 532 553
+ 517 1062
+ 1061 1063
= 1064 8
+ 51 1061
+ 51 1063
+ 1066 1067
= 1068 565
imp 1065 1069
imp 531 1070
all 1071
+ 556 877
+ 532 1073
+ 552 572
+ 532 1075
+ 1074 1076
= 1077 8
+ 51 1074
+ 51 1076
+ 1079 1080
= 1081 256
imp 1078 1082
imp 570 1083
all 1084
all 1085
+ 589 1
+ 575 1087
+ 552 1088
+ 1089 96
= 1090 8
+ 51 1089
+ 1092 596
= 1093 256
imp 1091 1094
imp 570 1095
all 1096
all 1097
all 1098
spec 612 1040 625
spec 1099 1043 1100
spec 1086 1 1101
spec 1072 842 1102
spec 1059 0 1103
mp 531 1104 631
+ 1039 1042
= 1106 519
+ 1048 1050
= 1108 534
+ 51 1048
+ 51 1050
+ 1110 1111
= 1112 911
imp 1109 1113
imp 531 1114
+ 1060 1062
= 1116 8
+ 51 1060
+ 51 1062
+ 1118 1119
= 1120 565
imp 1117 1121
imp 531 1122
all 1123
+ 1073 1075
= 1125 8
+ 51 1073
+ 51 1075
+ 1127 1128
= 1129 256
imp 1126 1130
imp 570 1131
all 1132
all 1133
+ 1088 96
= 1135 8
+ 51 1088
+ 1137 596
= 1138 256
imp 1136 1139
imp 570 1140
all 1141
all 1142
all 1143
spec 612 1039 625
spec 1144 1042 1145
spec 1134 1 1146
spec 1124 519 1147
spec 1115 8 1148
mp 531 1149 631
+ 844 518
= 1151 518
+ 852 533
= 1153 533
+ 55 852
+ 51 533
+ 1155 1156
= 1157 710
imp 1154 1158
imp 636 1159
+ 864 553
= 1161 8
+ 55 864
+ 51 553
+ 1163 1164
= 1165 651
imp 1162 1166
imp 636 1167
all 1168
+ 877 572
= 1170 8
+ 55 877
+ 51 572
+ 1172 1173
= 1174 256
imp 1171 1175
imp 656 1176
all 1177
all 1178
+ 1087 96
= 1180 8
+ 55 1087
+ 1182 596
= 1183 256
imp 1181 1184
imp 656 1185
all 1186
all 1187
all 1188
spec 685 844 698
spec 1189 518 1190
spec 1179 54 1191
spec 1169 518 1192
spec 1160 20 1193
mp 636 1194 704
+ 981 756
= 1196 756
imp 755 1197
imp 531 1198
= 754 8
= 1196 565
imp 1200 1201
imp 531 1202
all 1203
= 1196 256
imp 1200 1205
imp 570 1206
all 1207
all 1208
+ 1 96
= 1210 8
+ 981 596
= 1212 256
imp 1211 1213
imp 570 1214
all 1215
all 1216
all 1217
spec 612 1 625
spec 1218 54 1219
spec 1209 1 1220
spec 1204 54 1221
spec 1199 96 1222
mp 531 1223 631
mp 755 1224 798
mp 1152 1195 1225
mp 1107 1150 1226
mp 1047 1105 1227
= 54 1044
= 20 1041
+ 522 1049
= 96 1231
= 54 0
+ 1231 0
= 301 1234
imp 1233 1235
imp 1232 1236
= 111 8
= 326 11
imp 1233 1239
imp 1238 1240
all 1241
= 246 8
+ 246 20
= 1244 11
imp 226 1245
imp 1243 1246
all 1247
all 1248
spec 233 20 378
spec 1249 54 1250
spec 1242 1041 1251
spec 1237 1044 1252
= 0 1231
= 1231 0
+ 1 20
spec 6 20 378
+ 1 1040
+ 1 1049
= 1259 5
= 1049 0
+ 1 1039
+ 1 1048
= 1263 5
= 1048 0
+ 20 1
add0 20
law 1267
+ 20 844
+ 96 852
= 1270 97
= 852 0
add0 1
law 1273
= 852 2
spec 52 96 378
refl 844
law 1277
subst 1275 517 1 1276 1278
subst 1272 530 1 1274 1279
refl 1269
law 1281
subst 1271 844 1 1280 1282
+ 0 852
= 1048 1284
spec 56 20 378
refl 1039
law 1287
subst 1285 508 20 1286 1288
subst 1265 1269 1266 1283 1289
subst 1265 1266 20 1268 1290
refl 1262
law 1292
subst 1264 1039 20 1291 1293
+ 0 1048
= 1049 1295
spec 52 8 378
refl 1040
law 1298
subst 1296 522 1 1297 1299
subst 1261 1262 1256 1294 1300
subst 1261 1256 20 1257 1301
refl 1258
law 1303
subst 1260 1040 20 1302 1304
+ 0 1049
= 1231 1306
spec 52 0 378
refl 1041
law 1309
subst 1307 51 1 1308 1310
subst 1255 1258 1256 1305 1311
subst 1255 1256 20 1257 1312
subst 1254 1041 20 1313 1310
mp 1230 1253 1314
= 54 1043
+ 522 0
= 54 1317
imp 1233 1318
spec 243 0 378
spec 242 54 1320
spec 1319 1043 1321
= 54 1042
= 54 239
imp 1233 1324
+ 517 0
= 8 1326
imp 88 1327
all 1328
spec 243 8 378
spec 1329 54 1330
spec 1325 1042 1331
= 54 518
= 54 1326
imp 1233 1334
+ 532 0
= 8 1336
imp 88 1337
all 1338
spec 243 20 378
spec 1339 54 1340
spec 1335 518 1341
= 54 54
= 54 1336
imp 1233 1344
+ 552 0
= 8 1346
imp 88 1347
all 1348
spec 243 96 378
spec 1349 54 1350
spec 1345 54 1351
refl 54
law 1353
mp 1343 1352 1354
mp 1333 1342 1355
mp 1323 1332 1356
mp 1316 1322 1357
mp 1229 1315 1358
subst 1038 1045 843 1228 1359
mp 1014 1037 1360
+ 522 854
= 0 1362
= 1362 0
+ 1 8
spec 6 8 378
+ 1 846
+ 1 854
= 1368 5
= 854 0
+ 8 1
add0 8
law 1372
+ 8 845
+ 20 853
= 1375 28
= 853 0
+ 1 844
+ 1 852
= 1379 5
refl 1378
law 1381
subst 1380 844 1 1280 1382
= 853 1284
spec 52 20 378
refl 845
law 1386
subst 1384 238 1 1385 1387
subst 1377 1378 530 1383 1388
subst 1377 530 1 1274 1389
refl 1374
law 1391
subst 1376 845 1 1390 1392
+ 0 853
= 854 1394
spec 56 8 378
refl 846
law 1397
subst 1395 507 8 1396 1398
subst 1370 1374 1371 1393 1399
subst 1370 1371 8 1373 1400
refl 1367
law 1402
subst 1369 846 8 1401 1403
+ 0 854
= 1362 1405
refl 847
law 1407
subst 1406 51 1 1308 1408
subst 1364 1367 1365 1404 1409
subst 1364 1365 8 1366 1410
subst 1363 847 8 1411 1408
mp 1013 1361 1412
subst 841 848 521 1012 1413
mp 814 840 1414
+ 54 111
= 1416 0
+ 509 1
+ 238 1418
+ 522 1419
+ 51 1420
+ 1044 1421
+ 1043 1420
= 1423 525
+ 536 1
+ 517 1425
+ 238 1426
+ 1051 1427
= 1428 539
+ 51 1427
+ 1055 1430
= 1431 546
imp 1429 1432
imp 531 1433
+ 556 1
+ 532 1435
+ 517 1436
+ 1063 1437
= 1438 8
+ 51 1437
+ 1067 1440
= 1441 565
imp 1439 1442
imp 531 1443
all 1444
+ 575 1
+ 552 1446
+ 532 1447
+ 1076 1448
= 1449 8
+ 51 1448
+ 1080 1451
= 1452 256
imp 1450 1453
imp 570 1454
all 1455
all 1456
+ 571 590
+ 552 1458
+ 1459 96
= 1460 8
+ 51 1459
+ 1462 596
= 1463 256
imp 1461 1464
imp 570 1465
all 1466
all 1467
all 1468
spec 612 1043 625
spec 1469 1420 1470
spec 1457 1 1471
spec 1445 525 1472
spec 1434 0 1473
mp 531 1474 631
+ 1042 1419
= 1476 524
+ 1050 1426
= 1478 538
+ 51 1426
+ 1111 1480
= 1481 640
imp 1479 1482
imp 531 1483
+ 1062 1436
= 1485 8
+ 51 1436
+ 1119 1487
= 1488 565
imp 1486 1489
imp 531 1490
all 1491
+ 1075 1447
= 1493 8
+ 51 1447
+ 1128 1495
= 1496 256
imp 1494 1497
imp 570 1498
all 1499
all 1500
+ 1458 96
= 1502 8
+ 51 1458
+ 1504 596
= 1505 256
imp 1503 1506
imp 570 1507
all 1508
all 1509
all 1510
spec 612 1042 625
spec 1511 1419 1512
spec 1501 1 1513
spec 1492 524 1514
spec 1484 8 1515
mp 531 1516 631
+ 518 1418
= 1518 523
+ 533 1425
= 1520 537
+ 51 1425
+ 1156 1522
= 1523 711
imp 1521 1524
imp 531 1525
+ 553 1435
= 1527 8
+ 51 1435
+ 1164 1529
= 1530 565
imp 1528 1531
imp 531 1532
all 1533
+ 572 1446
= 1535 8
+ 51 1446
+ 1173 1537
= 1538 256
imp 1536 1539
imp 570 1540
all 1541
all 1542
+ 51 590
+ 1544 596
= 1545 256
imp 737 1546
imp 570 1547
all 1548
all 1549
all 1550
spec 612 518 625
spec 1551 1418 1552
spec 1543 1 1553
spec 1534 523 1554
spec 1526 20 1555
mp 531 1556 631
+ 55 1
+ 756 1558
= 1559 757
imp 636 1560
imp 755 1561
= 1559 651
imp 986 1563
imp 755 1564
all 1565
= 1559 256
imp 986 1567
imp 768 1568
all 1569
all 1570
spec 783 1 793
spec 1571 54 1572
spec 1566 54 1573
spec 1562 96 1574
mp 755 1575 798
mp 636 1576 704
mp 1519 1557 1577
mp 1477 1517 1578
mp 1424 1475 1579
= 96 1421
+ 522 1051
= 54 1582
= 111 0
+ 1582 0
= 1416 1585
imp 1584 1586
imp 1583 1587
= 54 8
= 246 0
= 686 11
imp 1590 1591
imp 1589 1592
all 1593
+ 54 20
= 1595 11
imp 226 1596
imp 1589 1597
all 1598
all 1599
spec 233 54 378
spec 1600 96 1601
spec 1594 1044 1602
spec 1588 1421 1603
mp 1229 1604 1358
+ 522 1427
= 0 1606
= 1606 0
spec 6 96 378
+ 1 1420
+ 1 1427
= 1611 5
= 1427 0
+ 1 1419
+ 1 1426
= 1615 5
= 1426 0
+ 1 1418
+ 1 1425
= 1619 5
= 1425 0
+ 96 1
add0 96
law 1623
= 1425 2
spec 56 96 378
refl 1418
law 1627
subst 1625 509 96 1626 1628
subst 1621 1622 96 1624 1629
refl 1618
law 1631
subst 1620 1418 96 1630 1632
+ 0 1425
= 1426 1634
refl 1419
law 1636
subst 1635 238 1 1385 1637
subst 1617 1618 1210 1633 1638
subst 1617 1210 96 1609 1639
refl 1614
law 1641
subst 1616 1419 96 1640 1642
+ 0 1426
= 1427 1644
refl 1420
law 1646
subst 1645 522 1 1297 1647
subst 1613 1614 1210 1643 1648
subst 1613 1210 96 1609 1649
refl 1610
law 1651
subst 1612 1420 96 1650 1652
+ 0 1427
= 1606 1654
refl 1421
law 1656
subst 1655 51 1 1308 1657
subst 1608 1610 1210 1653 1658
subst 1608 1210 96 1609 1659
subst 1607 1421 96 1660 1657
mp 1581 1605 1661
subst 1417 1422 526 1580 1662
spec 236 96 378
subst 817 774 526 1663 1664
mp 813 1415 1665
subst 516 527 514 812 1666
refl 497
law 1668
subst 515 497 514 1667 1669
+ 522 845
+ 51 1671
+ 514 1672
+ 513 1671
= 1674 513
+ 238 853
+ 543 1676
= 1677 543
+ 51 1676
+ 548 1679
= 1680 548
imp 1678 1681
imp 531 1682
+ 556 510
+ 536 1684
+ 509 1685
+ 517 865
+ 1686 1687
= 1688 8
+ 51 1686
+ 51 1687
+ 1690 1691
= 1692 565
imp 1689 1693
imp 531 1694
all 1695
+ 575 510
+ 556 1697
+ 536 1698
+ 532 878
+ 1699 1700
= 1701 8
+ 51 1699
+ 51 1700
+ 1703 1704
= 1705 256
imp 1702 1706
imp 570 1707
all 1708
all 1709
* 54 352
+ 1711 510
+ 575 1712
+ 556 1713
+ 1714 96
= 1715 8
+ 51 1714
+ 1717 596
= 1718 256
imp 1716 1719
imp 570 1720
all 1721
all 1722
all 1723
spec 612 513 625
spec 1724 1671 1725
spec 1710 1 1726
spec 1696 513 1727
spec 1683 0 1728
mp 531 1729 631
+ 512 845
= 1731 512
+ 542 853
= 1733 542
+ 51 853
+ 642 1735
= 1736 642
imp 1734 1737
imp 636 1738
+ 1685 865
= 1740 8
+ 55 1685
+ 51 865
+ 1742 1743
= 1744 651
imp 1741 1745
imp 636 1746
all 1747
+ 1698 878
= 1749 8
+ 55 1698
+ 51 878
+ 1751 1752
= 1753 256
imp 1750 1754
imp 656 1755
all 1756
all 1757
+ 1713 96
= 1759 8
+ 55 1713
+ 1761 596
= 1762 256
imp 1760 1763
imp 656 1764
all 1765
all 1766
all 1767
spec 685 512 698
spec 1768 845 1769
spec 1758 54 1770
spec 1748 512 1771
spec 1739 8 1772
mp 636 1773 704
+ 511 844
= 1775 511
+ 541 852
= 1777 541
+ 713 954
= 1779 713
imp 1778 1780
imp 636 1781
+ 1684 864
= 1783 8
+ 55 1684
+ 1785 961
= 1786 651
imp 1784 1787
imp 636 1788
all 1789
+ 1697 877
= 1791 8
+ 55 1697
+ 1793 969
= 1794 256
imp 1792 1795
imp 656 1796
all 1797
all 1798
+ 1712 96
= 1800 8
+ 55 1712
+ 1802 596
= 1803 256
imp 1801 1804
imp 656 1805
all 1806
all 1807
all 1808
spec 685 511 698
spec 1809 844 1810
spec 1799 54 1811
spec 1790 511 1812
spec 1782 20 1813
mp 636 1814 704
+ 510 1
= 1816 510
+ 759 981
= 1818 759
imp 1817 1819
imp 636 1820
= 1816 8
= 1818 651
imp 1822 1823
imp 636 1824
all 1825
= 1818 256
imp 1822 1827
imp 656 1828
all 1829
all 1830
+ 510 96
= 1832 8
+ 759 596
= 1834 256
imp 1833 1835
imp 656 1836
all 1837
all 1838
all 1839
spec 685 510 698
spec 1840 1 1841
spec 1831 54 1842
spec 1826 510 1843
spec 1821 96 1844
mp 636 1845 704
spec 3 510 378
mp 1817 1846 1847
mp 1776 1815 1848
mp 1732 1774 1849
mp 1675 1730 1850
= 1 1672
= 498 514
+ 522 543
= 442 1854
= 1 0
+ 1854 0
= 505 1857
imp 1856 1858
imp 1855 1859
= 462 8
+ 462 1
= 1862 11
imp 1856 1863
imp 1861 1864
all 1865
= 483 8
+ 483 20
= 1868 11
imp 226 1869
imp 1867 1870
all 1871
all 1872
spec 233 498 378
spec 1873 1 1874
spec 1866 514 1875
spec 1860 1672 1876
= 442 0
+ 54 448
+ 54 441
= 1880 0
+ 508 523
+ 507 1882
+ 51 1883
+ 1044 1884
+ 1043 1883
= 1886 513
+ 509 537
+ 508 1888
+ 1051 1889
= 1890 543
+ 51 1889
+ 1055 1892
= 1893 548
imp 1891 1894
imp 531 1895
+ 536 557
+ 509 1897
+ 1063 1898
= 1899 8
+ 51 1898
+ 1067 1901
= 1902 565
imp 1900 1903
imp 531 1904
all 1905
+ 556 576
+ 536 1907
+ 1076 1908
= 1909 8
+ 51 1908
+ 1080 1911
= 1912 256
imp 1910 1913
imp 570 1914
all 1915
all 1916
spec 1469 1883 1470
spec 1917 1 1918
spec 1906 513 1919
spec 1896 0 1920
mp 531 1921 631
+ 1042 1882
= 1923 512
+ 1050 1888
= 1925 542
+ 55 1888
+ 1111 1927
= 1928 642
imp 1926 1929
imp 755 1930
+ 1062 1897
= 1932 8
+ 55 1897
+ 1119 1934
= 1935 651
imp 1933 1936
imp 755 1937
all 1938
+ 1075 1907
= 1940 8
+ 55 1907
+ 1128 1942
= 1943 256
imp 1941 1944
imp 768 1945
all 1946
all 1947
+ 1504 776
= 1949 256
imp 1503 1950
imp 768 1951
all 1952
all 1953
all 1954
spec 791 1042 792
spec 1955 1882 1956
spec 1948 54 1957
spec 1939 512 1958
spec 1931 8 1959
mp 755 1960 798
+ 55 537
+ 1156 1962
= 1963 713
imp 709 1964
imp 755 1965
+ 55 557
+ 1164 1967
= 1968 651
imp 718 1969
imp 755 1970
all 1971
+ 55 576
+ 1173 1973
= 1974 256
imp 727 1975
imp 768 1976
all 1977
all 1978
+ 1544 776
= 1980 256
imp 737 1981
imp 768 1982
all 1983
all 1984
all 1985
spec 791 518 792
spec 1986 523 1987
spec 1979 54 1988
spec 1972 511 1989
spec 1966 20 1990
mp 755 1991 798
mp 707 1992 809
mp 1924 1961 1993
mp 1887 1922 1994
= 448 1884
= 441 0
= 1880 1585
imp 1997 1998
imp 1583 1999
= 461 0
+ 54 461
= 2002 11
imp 2001 2003
imp 1589 2004
all 2005
spec 1600 448 1601
spec 2006 1044 2007
spec 2000 1884 2008
mp 1229 2009 1358
+ 1421 521
+ 1420 520
= 2012 1883
+ 1427 535
= 2014 1889
+ 1430 545
= 2016 1892
imp 2015 2017
imp 531 2018
+ 1437 555
= 2020 8
+ 1440 562
= 2022 565
imp 2021 2023
imp 531 2024
all 2025
+ 1448 574
= 2027 8
+ 1451 581
= 2029 256
imp 2028 2030
imp 570 2031
all 2032
all 2033
+ 1711 1
+ 571 2035
+ 552 2036
+ 2037 96
= 2038 8
+ 51 2037
+ 2040 596
= 2041 256
imp 2039 2042
imp 570 2043
all 2044
all 2045
all 2046
spec 612 1420 625
spec 2047 520 2048
spec 2034 1 2049
spec 2026 1883 2050
spec 2019 0 2051
mp 531 2052 631
+ 1419 519
= 2054 1882
+ 1426 534
= 2056 1888
+ 1480 639
= 2058 1927
imp 2057 2059
imp 755 2060
+ 1436 554
= 2062 8
+ 1487 648
= 2064 651
imp 2063 2065
imp 755 2066
all 2067
+ 1447 573
= 2069 8
+ 1495 659
= 2071 256
imp 2070 2072
imp 768 2073
all 2074
all 2075
+ 2036 96
= 2077 8
+ 51 2036
+ 2079 776
= 2080 256
imp 2078 2081
imp 768 2082
all 2083
all 2084
all 2085
spec 791 1419 792
spec 2086 519 2087
spec 2076 54 2088
spec 2068 1882 2089
spec 2061 8 2090
mp 755 2091 798
+ 1418 518
= 2093 523
+ 1425 533
= 2095 537
+ 1522 710
= 2097 1962
imp 2096 2098
imp 755 2099
+ 1435 553
= 2101 8
+ 1529 719
= 2103 651
imp 2102 2104
imp 755 2105
all 2106
+ 1446 572
= 2108 8
+ 1537 728
= 2110 256
imp 2109 2111
imp 768 2112
all 2113
all 2114
+ 2035 96
= 2116 8
+ 51 2035
+ 2118 776
= 2119 256
imp 2117 2120
imp 768 2121
all 2122
all 2123
all 2124
spec 791 1418 792
spec 2125 518 2126
spec 2115 54 2127
spec 2107 523 2128
spec 2100 20 2129
mp 755 2130 798
+ 1558 756
= 2132 757
imp 755 2133
imp 636 2134
= 2132 651
imp 1200 2136
imp 636 2137
all 2138
= 2132 256
imp 1200 2140
imp 656 2141
all 2142
all 2143
+ 1558 596
= 2145 256
imp 1211 2146
imp 656 2147
all 2148
all 2149
all 2150
spec 685 1 698
spec 2151 54 2152
spec 2144 54 2153
spec 2139 54 2154
spec 2135 96 2155
mp 636 2156 704
mp 755 2157 798
mp 2094 2131 2158
mp 2055 2092 2159
mp 2013 2053 2160
= 282 521
= 111 1606
+ 1606 0
= 441 2164
imp 415 2165
imp 2163 2166
= 405 0
= 461 11
imp 2168 2169
imp 1243 2170
all 2171
= 245 8
+ 245 20
= 2174 11
imp 226 2175
imp 2173 2176
all 2177
all 2178
spec 233 96 378
spec 2179 282 2180
spec 2172 1421 2181
spec 2167 521 2182
mp 1581 2183 1661
+ 507 1042
+ 51 2185
+ 2186 1041
+ 2185 1040
= 2188 520
+ 508 1050
+ 2190 1049
= 2191 535
+ 51 2190
+ 2193 1054
= 2194 545
imp 2192 2195
imp 531 2196
+ 509 1062
+ 2198 1061
= 2199 8
+ 51 2198
+ 2201 1066
= 2202 565
imp 2200 2203
imp 531 2204
all 2205
+ 536 1075
+ 2207 1074
= 2208 8
+ 51 2207
+ 2210 1079
= 2211 256
imp 2209 2212
imp 570 2213
all 2214
all 2215
+ 556 1458
+ 2217 96
= 2218 8
+ 51 2217
+ 2220 596
= 2221 256
imp 2219 2222
imp 570 2223
all 2224
all 2225
all 2226
spec 612 2185 625
spec 2227 1040 2228
spec 2216 1 2229
spec 2206 520 2230
spec 2197 0 2231
mp 531 2232 631
+ 1042 1039
= 2234 519
+ 1050 1048
= 2236 534
+ 55 1050
+ 2238 1110
= 2239 639
imp 2237 2240
imp 636 2241
+ 1062 1060
= 2243 8
+ 55 1062
+ 2245 1118
= 2246 651
imp 2244 2247
imp 636 2248
all 2249
+ 1075 1073
= 2251 8
+ 55 1075
+ 2253 1127
= 2254 256
imp 2252 2255
imp 656 2256
all 2257
all 2258
+ 55 1458
+ 2260 596
= 2261 256
imp 1503 2262
imp 656 2263
all 2264
all 2265
all 2266
spec 685 1042 698
spec 2267 1039 2268
spec 2259 54 2269
spec 2250 519 2270
spec 2242 8 2271
mp 636 2272 704
+ 1156 1155
= 2274 710
imp 953 2275
imp 755 2276
+ 1164 1163
= 2278 651
imp 960 2279
imp 755 2280
all 2281
+ 1173 1172
= 2283 256
imp 968 2284
imp 768 2285
all 2286
all 2287
spec 1986 844 1987
spec 2288 54 2289
spec 2282 518 2290
spec 2277 20 2291
mp 755 2292 798
mp 951 2293 1009
mp 2235 2273 2294
mp 2189 2233 2295
= 281 2186
+ 522 2190
= 275 2298
+ 2298 0
= 395 2300
imp 1022 2301
imp 2299 2302
= 301 8
= 405 11
imp 1584 2305
imp 2304 2306
all 2307
+ 326 20
= 2309 11
imp 226 2310
imp 1021 2311
all 2312
all 2313
spec 233 281 378
spec 2314 20 2315
spec 2308 2186 2316
spec 2303 1041 2317
= 275 0
+ 847 1044
+ 846 1043
= 2321 2185
+ 854 1051
= 2323 2190
+ 858 1055
= 2325 2193
imp 2324 2326
imp 531 2327
+ 866 1063
= 2329 8
+ 870 1067
= 2331 565
imp 2330 2332
imp 531 2333
all 2334
+ 879 1076
= 2336 8
+ 883 1080
= 2338 256
imp 2337 2339
imp 570 2340
all 2341
all 2342
+ 571 1087
+ 556 2344
+ 2345 96
= 2346 8
+ 51 2345
+ 2348 596
= 2349 256
imp 2347 2350
imp 570 2351
all 2352
all 2353
all 2354
spec 612 846 625
spec 2355 1043 2356
spec 2343 1 2357
spec 2335 2185 2358
spec 2328 0 2359
mp 531 2360 631
+ 845 1042
= 2362 1042
+ 853 1050
= 2364 1050
+ 912 1111
= 2366 2238
imp 2365 2367
imp 636 2368
+ 865 1062
= 2370 8
+ 920 1119
= 2372 651
imp 2371 2373
imp 636 2374
all 2375
+ 878 1075
= 2377 8
+ 929 1128
= 2379 256
imp 2378 2380
imp 656 2381
all 2382
all 2383
+ 2344 96
= 2385 8
+ 55 2344
+ 2387 596
= 2388 256
imp 2386 2389
imp 656 2390
all 2391
all 2392
all 2393
spec 685 845 698
spec 2394 1042 2395
spec 2384 54 2396
spec 2376 1042 2397
spec 2369 8 2398
mp 636 2399 704
+ 954 1156
= 2401 1156
imp 1154 2402
imp 531 2403
+ 961 1164
= 2405 565
imp 1162 2406
imp 531 2407
all 2408
+ 969 1173
= 2410 256
imp 1171 2411
imp 570 2412
all 2413
all 2414
+ 51 1087
+ 2416 596
= 2417 256
imp 1181 2418
imp 570 2419
all 2420
all 2421
all 2422
spec 612 844 625
spec 2423 518 2424
spec 2415 1 2425
spec 2409 518 2426
spec 2404 20 2427
mp 531 2428 631
mp 1152 2429 1225
mp 2363 2400 2430
mp 2322 2361 2431
= 20 1362
+ 1362 0
= 275 2434
imp 1233 2435
imp 2433 2436
= 301 11
imp 1233 2438
imp 225 2439
all 2440
= 117 11
imp 226 2442
imp 1238 2443
all 2444
all 2445
spec 233 8 378
spec 2446 54 2447
spec 2441 847 2448
spec 2437 1044 2449
mp 1013 2450 1412
mp 1229 2451 1358
subst 2319 2320 2186 2432 2452
mp 2297 2318 2453
mp 1230 2454 1314
subst 415 2187 521 2296 2455
mp 2162 2184 2456
subst 1997 2011 1884 2161 2457
mp 1996 2010 2458
subst 1881 1885 514 1995 2459
spec 236 448 378
subst 1878 1879 514 2460 2461
mp 1853 1877 2462
= 1 1671
= 1 1317
imp 1856 2465
spec 242 1 1320
spec 2466 1671 2467
= 1 845
= 1 239
imp 1856 2470
spec 1329 1 1330
spec 2471 845 2472
= 1 844
= 1 1326
imp 1856 2475
spec 1339 1 1340
spec 2476 844 2477
= 1 1
= 1 1336
imp 1856 2480
spec 1349 1 1350
spec 2481 1 2482
refl 1
law 2484
mp 2479 2483 2485
mp 2474 2478 2486
mp 2469 2473 2487
mp 2464 2468 2488
mp 1852 2463 2489
subst 506 1673 514 1851 2490
subst 506 514 497 1670 2491
mp 503 504 2492
intro 2493
mp 460 501 2494
+ 450 0
= 2496 111
imp 2497 83
all 2498
imp 2499 83
+ 464 0
= 2501 246
imp 2502 83
all 2503
imp 2504 83
+ 246 8
= 470 2506
imp 2507 83
all 2508
imp 2509 83
imp 432 2510
imp 2505 2511
+ 829 0
= 2513 245
imp 2514 83
all 2515
imp 2516 83
+ 831 0
+ 245 8
= 2518 2519
imp 2520 83
all 2521
imp 2522 83
imp 92 2523
imp 2517 2524
all 2525
+ 245 54
+ 2527 246
+ 2528 0
= 2529 96
imp 2530 83
all 2531
imp 2532 83
+ 2528 20
+ 2534 0
= 2535 119
imp 2536 83
all 2537
imp 2538 83
imp 92 2539
imp 2533 2540
all 2541
all 2542
spec 128 307 378
spec 2543 96 2544
spec 2526 496 2545
spec 2512 282 2546
= 2501 8
imp 2548 83
all 2549
imp 2550 83
imp 841 2551
spec 94 307 378
spec 2552 96 2553
mp 388 2554 378
mp 2500 2547 2555
mp 425 2556 378
mp 456 2495 2557
mp 447 449 2558
intro 2559
mp 426 440 2560
mp 404 419 2561
s 395
+ 2563 0
= 2564 111
imp 2565 83
all 2566
imp 2567 83
imp 2568 83
s 405
+ 2570 0
= 2571 8
imp 2572 83
all 2573
imp 2574 83
imp 2575 83
imp 2576 414
spec 223 282 378
spec 2577 96 2578
+ 450 111
s 2580
+ 2581 0
= 2582 2580
imp 2583 83
all 2584
imp 2585 83
+ 307 96
spec 143 2587 378
+ 111 2563
+ 2589 0
= 2590 2580
imp 2591 83
all 2592
imp 2593 83
= 2582 2589
imp 2595 83
all 2596
imp 2597 83
+ 464 246
s 2599
+ 2600 0
+ 246 2570
= 2601 2602
imp 2603 83
all 2604
imp 2605 83
+ 2602 0
= 2607 8
imp 2608 83
all 2609
imp 2610 83
= 2601 8
imp 2612 83
all 2613
imp 2614 83
imp 2611 2615
imp 2606 2616
+ 829 245
s 2618
+ 2619 0
= 2620 20
imp 2621 83
all 2622
imp 2623 83
= 2620 8
imp 2625 83
all 2626
imp 2627 83
imp 92 2628
imp 2624 2629
all 2630
s 282
+ 96 2632
s 2587
spec 109 2634 378
spec 2631 2633 2635
spec 2617 2587 2636
+ 2634 1
= 2638 2633
spec 2596 1 378
+ 2581 1
= 2641 0
= 0 2589
= 2589 0
+ 517 510
+ 508 2645
+ 507 2646
+ 51 2647
+ 1421 2648
+ 1420 2647
= 2650 513
+ 532 510
+ 509 2652
+ 508 2653
+ 1427 2654
= 2655 543
+ 51 2654
+ 1430 2657
= 2658 548
imp 2656 2659
imp 531 2660
+ 552 510
+ 536 2662
+ 509 2663
+ 1437 2664
= 2665 8
+ 51 2664
+ 1440 2667
= 2668 565
imp 2666 2669
imp 531 2670
all 2671
+ 571 510
+ 556 2673
+ 536 2674
+ 1448 2675
= 2676 8
+ 51 2675
+ 1451 2678
= 2679 256
imp 2677 2680
imp 570 2681
all 2682
all 2683
spec 2047 2647 2048
spec 2684 1 2685
spec 2672 513 2686
spec 2661 0 2687
mp 531 2688 631
+ 1419 2646
= 2690 512
+ 1426 2653
= 2692 542
+ 55 2653
+ 1480 2694
= 2695 642
imp 2693 2696
imp 755 2697
+ 1436 2663
= 2699 8
+ 55 2663
+ 1487 2701
= 2702 651
imp 2700 2703
imp 755 2704
all 2705
+ 1447 2674
= 2707 8
+ 55 2674
+ 1495 2709
= 2710 256
imp 2708 2711
imp 768 2712
all 2713
all 2714
spec 2086 2646 2087
spec 2715 54 2716
spec 2706 512 2717
spec 2698 8 2718
mp 755 2719 798
+ 1418 2645
= 2721 511
+ 1425 2652
= 2723 541
+ 55 2652
+ 1522 2725
= 2726 713
imp 2724 2727
imp 755 2728
+ 1435 2662
= 2730 8
+ 55 2662
+ 1529 2732
= 2733 651
imp 2731 2734
imp 755 2735
all 2736
+ 1446 2673
= 2738 8
+ 55 2673
+ 1537 2740
= 2741 256
imp 2739 2742
imp 768 2743
all 2744
all 2745
spec 2125 2645 2126
spec 2746 54 2747
spec 2737 511 2748
spec 2729 20 2749
mp 755 2750 798
+ 1 510
= 2752 510
+ 51 510
+ 1558 2754
= 2755 759
imp 2753 2756
imp 636 2757
= 2752 8
= 2755 651
imp 2759 2760
imp 636 2761
all 2762
= 2755 256
imp 2759 2764
imp 656 2765
all 2766
all 2767
spec 2151 510 2152
spec 2768 54 2769
spec 2763 510 2770
spec 2758 96 2771
mp 636 2772 704
spec 6 510 378
mp 2753 2773 2774
mp 2722 2751 2775
mp 2691 2720 2776
mp 2651 2689 2777
= 2632 2648
= 2563 0
= 2589 2164
imp 2780 2781
imp 2163 2782
= 2570 0
= 2602 11
imp 2784 2785
imp 1243 2786
all 2787
spec 2179 2632 2180
spec 2788 1421 2789
spec 2783 2648 2790
mp 1581 2791 1661
+ 54 282
+ 54 395
= 2794 0
+ 1044 521
+ 1043 520
= 2797 2647
+ 1051 535
= 2799 2654
+ 1055 545
= 2801 2657
imp 2800 2802
imp 531 2803
+ 1063 555
= 2805 8
+ 1067 562
= 2807 565
imp 2806 2808
imp 531 2809
all 2810
+ 1076 574
= 2812 8
+ 1080 581
= 2814 256
imp 2813 2815
imp 570 2816
all 2817
all 2818
spec 1469 520 1470
spec 2819 1 2820
spec 2811 2647 2821
spec 2804 0 2822
mp 531 2823 631
+ 1042 519
= 2825 2646
+ 1050 534
= 2827 2653
+ 1111 639
= 2829 2694
imp 2828 2830
imp 755 2831
+ 1062 554
= 2833 8
+ 1119 648
= 2835 651
imp 2834 2836
imp 755 2837
all 2838
+ 1075 573
= 2840 8
+ 1128 659
= 2842 256
imp 2841 2843
imp 768 2844
all 2845
all 2846
spec 1955 519 1956
spec 2847 54 2848
spec 2839 2646 2849
spec 2832 8 2850
mp 755 2851 798
+ 518 518
= 2853 2645
+ 533 533
= 2855 2652
+ 1156 710
= 2857 2725
imp 2856 2858
imp 755 2859
+ 553 553
= 2861 8
+ 1164 719
= 2863 651
imp 2862 2864
imp 755 2865
all 2866
+ 572 572
= 2868 8
+ 1173 728
= 2870 256
imp 2869 2871
imp 768 2872
all 2873
all 2874
spec 1986 518 1987
spec 2875 54 2876
spec 2867 2645 2877
spec 2860 20 2878
mp 755 2879 798
+ 756 756
= 2881 2754
imp 753 2882
imp 531 2883
= 2881 565
imp 763 2885
imp 531 2886
all 2887
= 2881 256
imp 763 2889
imp 570 2890
all 2891
all 2892
spec 1002 54 1003
spec 2893 1 2894
spec 2888 510 2895
spec 2884 96 2896
mp 531 2897 631
mp 753 2898 808
mp 2854 2880 2899
mp 2826 2852 2900
mp 2798 2824 2901
= 2794 1585
imp 415 2903
imp 1583 2904
+ 54 405
= 2906 11
imp 2168 2907
imp 1589 2908
all 2909
spec 1600 282 1601
spec 2910 1044 2911
spec 2905 521 2912
mp 1229 2913 1358
mp 2162 2914 2456
subst 2795 2796 2648 2902 2915
spec 236 282 378
subst 2780 2793 2648 2916 2917
mp 2779 2792 2918
subst 2644 2649 514 2778 2919
refl 2633
law 2921
subst 2643 2633 514 2920 2922
= 2634 514
= 2581 1854
= 2641 1857
imp 1856 2926
imp 2925 2927
= 2600 8
+ 2600 1
= 2930 11
imp 1856 2931
imp 2929 2932
all 2933
= 2619 8
+ 2619 20
= 2936 11
imp 226 2937
imp 2935 2938
all 2939
all 2940
spec 233 2634 378
spec 2941 1 2942
spec 2934 514 2943
spec 2928 1672 2944
= 2581 0
+ 54 2587
+ 54 2580
= 2948 0
= 2587 1884
= 2580 0
= 2948 1585
imp 2951 2952
imp 1583 2953
= 2599 0
+ 54 2599
= 2956 11
imp 2955 2957
imp 1589 2958
all 2959
spec 1600 2587 1601
spec 2960 1044 2961
spec 2954 1884 2962
mp 1229 2963 1358
+ 521 1421
+ 520 1420
= 2966 1883
+ 535 1427
= 2968 1889
+ 545 1430
= 2970 1892
imp 2969 2971
imp 531 2972
+ 555 1437
= 2974 8
+ 562 1440
= 2976 565
imp 2975 2977
imp 531 2978
all 2979
+ 574 1448
= 2981 8
+ 581 1451
= 2983 256
imp 2982 2984
imp 570 2985
all 2986
all 2987
spec 603 1420 626
spec 2988 1 2989
spec 2980 1883 2990
spec 2973 0 2991
mp 531 2992 631
+ 519 1419
= 2994 1882
+ 534 1426
= 2996 1888
+ 639 1480
= 2998 1927
imp 2997 2999
imp 636 3000
+ 554 1436
= 3002 8
+ 648 1487
= 3004 651
imp 3003 3005
imp 636 3006
all 3007
+ 573 1447
= 3009 8
+ 659 1495
= 3011 256
imp 3010 3012
imp 656 3013
all 3014
all 3015
spec 676 1419 699
spec 3016 54 3017
spec 3008 1882 3018
spec 3001 8 3019
mp 636 3020 704
+ 710 1522
= 3022 1962
imp 1521 3023
imp 636 3024
+ 719 1529
= 3026 651
imp 1528 3027
imp 636 3028
all 3029
+ 728 1537
= 3031 256
imp 1536 3032
imp 656 3033
all 3034
all 3035
spec 745 1418 746
spec 3036 54 3037
spec 3030 523 3038
spec 3025 20 3039
mp 636 3040 704
mp 1519 3041 1577
mp 2995 3021 3042
mp 2967 2993 3043
= 2580 818
imp 1584 3045
imp 816 3046
= 2599 11
imp 1590 3048
imp 822 3049
all 3050
spec 836 96 837
spec 3051 521 3052
spec 3047 1421 3053
mp 814 3054 1414
mp 1581 3055 1661
subst 2951 2965 1884 3044 3056
mp 2950 2964 3057
subst 2949 1885 514 1995 3058
spec 236 2587 378
subst 2946 2947 514 3059 3060
mp 2924 2945 3061
mp 1852 3062 2489
subst 2642 1673 514 1851 3063
subst 2642 514 2633 2923 3064
mp 2639 2640 3065
intro 3066
mp 2598 2637 3067
= 112 450
imp 3069 83
all 3070
imp 3071 83
= 310 464
imp 3073 83
all 3074
imp 3075 83
+ 464 8
= 2607 3077
imp 3078 83
all 3079
imp 3080 83
imp 2575 3081
imp 3076 3082
= 335 829
imp 3084 83
all 3085
imp 3086 83
+ 2174 0
+ 829 8
= 3088 3089
imp 3090 83
all 3091
imp 3092 83
imp 92 3093
imp 3087 3094
all 3095
+ 352 20
+ 3097 0
= 3098 119
imp 3099 83
all 3100
imp 3101 83
imp 92 3102
imp 363 3103
all 3104
all 3105
spec 128 96 378
spec 3106 307 3107
spec 3096 2632 3108
spec 3083 96 3109
= 96 307
= 310 8
imp 3112 83
all 3113
imp 3114 83
imp 1584 3115
spec 94 96 378
spec 3116 307 3117
= 0 450
refl 307
law 3120
subst 3119 307 96 378 3121
mp 3111 3118 3122
mp 3072 3110 3123
mp 2568 3124 378
mp 2594 3068 3125
mp 2586 2588 3126
intro 3127
mp 2569 2579 3128
mp 399 2562 3129
intro 3130
= 421 301
imp 3132 83
all 3133
imp 3134 83
imp 3135 83
spec 438 275 439
+ 111 301
s 3138
+ 3139 0
= 3140 3138
imp 3141 83
all 3142
imp 3143 83
+ 96 275
spec 143 3145 378
+ 496 420
+ 3147 0
= 3148 3138
imp 3149 83
all 3150
imp 3151 83
= 3140 3147
imp 3153 83
all 3154
imp 3155 83
+ 246 326
s 3157
+ 3158 0
+ 420 427
= 3159 3160
imp 3161 83
all 3162
imp 3163 83
+ 3160 0
= 3165 8
imp 3166 83
all 3167
imp 3168 83
= 3159 8
imp 3170 83
all 3171
imp 3172 83
imp 3169 3173
imp 3164 3174
+ 245 828
s 3176
+ 3177 0
= 3178 20
imp 3179 83
all 3180
imp 3181 83
= 3178 8
imp 3183 83
all 3184
imp 3185 83
imp 92 3186
imp 3182 3187
all 3188
+ 130 496
s 3145
spec 109 3191 378
spec 3189 3190 3192
spec 3175 3145 3193
+ 3191 1
= 3195 3190
spec 3154 1 378
+ 3139 1
= 3198 0
+ 522 512
+ 51 3200
= 0 3147
= 3147 0
+ 843 526
+ 842 525
= 3205 3200
+ 851 539
+ 238 542
= 3207 3208
+ 857 546
+ 51 3208
= 3210 3211
imp 3209 3212
imp 531 3213
+ 863 559
= 3215 8
+ 869 563
= 3217 565
imp 3216 3218
imp 531 3219
all 3220
+ 876 578
= 3222 8
+ 882 582
= 3224 256
imp 3223 3225
imp 570 3226
all 3227
all 3228
spec 900 525 901
spec 3229 1 3230
spec 3221 3200 3231
spec 3214 0 3232
mp 531 3233 631
+ 911 640
+ 51 542
= 3235 3236
imp 638 3237
imp 531 3238
+ 919 649
= 3240 565
imp 647 3241
imp 531 3242
all 3243
+ 928 660
= 3245 256
imp 658 3246
imp 570 3247
all 3248
all 3249
+ 936 596
= 3251 256
imp 668 3252
imp 570 3253
all 3254
all 3255
all 3256
spec 612 519 625
spec 3257 524 3258
spec 3250 1 3259
spec 3244 512 3260
spec 3239 8 3261
mp 531 3262 631
mp 634 3263 810
mp 3206 3234 3264
= 130 843
= 496 1015
= 3147 1017
imp 817 3268
imp 3267 3269
= 420 8
= 3160 11
imp 823 3272
imp 3271 3273
all 3274
= 427 8
+ 427 20
= 3277 11
imp 226 3278
imp 3276 3279
all 3280
all 3281
spec 233 130 378
spec 3282 496 3283
spec 3275 843 3284
spec 3270 526 3285
= 496 0
= 774 0
+ 1044 1041
+ 1043 1040
= 3290 842
+ 1051 1049
= 3292 851
+ 1055 1054
= 3294 857
imp 3293 3295
imp 531 3296
+ 1063 1061
= 3298 8
+ 1067 1066
= 3300 565
imp 3299 3301
imp 531 3302
all 3303
+ 1076 1074
= 3305 8
+ 1080 1079
= 3307 256
imp 3306 3308
imp 570 3309
all 3310
all 3311
spec 1469 1040 1470
spec 3312 1 3313
spec 3304 842 3314
spec 3297 0 3315
mp 531 3316 631
+ 1111 1110
= 3318 911
imp 2237 3319
imp 531 3320
+ 1119 1118
= 3322 565
imp 2244 3323
imp 531 3324
all 3325
+ 1128 1127
= 3327 256
imp 2252 3328
imp 570 3329
all 3330
all 3331
spec 1511 1039 1512
spec 3332 1 3333
spec 3326 519 3334
spec 3321 8 3335
mp 531 3336 631
mp 2235 3337 2294
mp 3291 3317 3338
= 774 1585
imp 1022 3340
imp 1583 3341
= 1416 11
imp 1584 3343
imp 1589 3344
all 3345
spec 1600 20 1601
spec 3346 1044 3347
spec 3342 1041 3348
mp 1229 3349 1358
mp 1230 3350 1314
subst 3288 3289 843 3339 3351
spec 236 20 378
subst 3287 1595 843 3352 3353
mp 3266 3286 3354
mp 813 3355 1665
subst 3203 3204 3201 3265 3356
refl 3190
law 3358
subst 3202 3190 3201 3357 3359
+ 3201 1672
+ 3200 1671
= 3362 3200
+ 3208 1676
= 3364 3208
+ 3211 1679
= 3366 3211
imp 3365 3367
imp 531 3368
+ 517 1685
+ 3370 1687
= 3371 8
+ 51 3370
+ 3373 1691
= 3374 565
imp 3372 3375
imp 531 3376
all 3377
+ 532 1698
+ 3379 1700
= 3380 8
+ 51 3379
+ 3382 1704
= 3383 256
imp 3381 3384
imp 570 3385
all 3386
all 3387
+ 552 1713
+ 3389 96
= 3390 8
+ 51 3389
+ 3392 596
= 3393 256
imp 3391 3394
imp 570 3395
all 3396
all 3397
all 3398
spec 612 3200 625
spec 3399 1671 3400
spec 3388 1 3401
spec 3378 3200 3402
spec 3369 0 3403
mp 531 3404 631
+ 3236 1735
= 3406 3236
imp 1734 3407
imp 531 3408
+ 51 1685
+ 3410 1743
= 3411 565
imp 1741 3412
imp 531 3413
all 3414
+ 51 1698
+ 3416 1752
= 3417 256
imp 1750 3418
imp 570 3419
all 3420
all 3421
+ 51 1713
+ 3423 596
= 3424 256
imp 1760 3425
imp 570 3426
all 3427
all 3428
all 3429
spec 612 512 625
spec 3430 845 3431
spec 3422 1 3432
spec 3415 512 3433
spec 3409 8 3434
mp 531 3435 631
mp 1732 3436 1849
mp 3363 3405 3437
= 3191 3201
+ 522 3208
= 3139 3440
+ 3440 0
= 3198 3442
imp 1856 3443
imp 3441 3444
= 3158 8
+ 3158 1
= 3447 11
imp 1856 3448
imp 3446 3449
all 3450
= 3177 8
+ 3177 20
= 3453 11
imp 226 3454
imp 3452 3455
all 3456
all 3457
spec 233 3191 378
spec 3458 1 3459
spec 3451 3201 3460
spec 3445 1672 3461
= 3139 0
+ 54 3145
+ 54 3138
= 3465 0
+ 522 1882
+ 51 3467
+ 1044 3468
+ 1043 3467
= 3470 3200
+ 238 1888
+ 1051 3472
= 3473 3208
+ 51 3472
+ 1055 3475
= 3476 3211
imp 3474 3477
imp 531 3478
+ 517 1897
+ 1063 3480
= 3481 8
+ 51 3480
+ 1067 3483
= 3484 565
imp 3482 3485
imp 531 3486
all 3487
+ 532 1907
+ 1076 3489
= 3490 8
+ 51 3489
+ 1080 3492
= 3493 256
imp 3491 3494
imp 570 3495
all 3496
all 3497
spec 1469 3467 1470
spec 3498 1 3499
spec 3488 3200 3500
spec 3479 0 3501
mp 531 3502 631
+ 51 1888
+ 1111 3504
= 3505 3236
imp 1926 3506
imp 531 3507
+ 51 1897
+ 1119 3509
= 3510 565
imp 1933 3511
imp 531 3512
all 3513
+ 51 1907
+ 1128 3515
= 3516 256
imp 1941 3517
imp 570 3518
all 3519
all 3520
spec 1511 1882 1512
spec 3521 1 3522
spec 3514 512 3523
spec 3508 8 3524
mp 531 3525 631
mp 1924 3526 1993
mp 3471 3503 3527
= 3145 3468
= 3138 0
= 3465 1585
imp 3530 3531
imp 1583 3532
= 3157 0
+ 54 3157
= 3535 11
imp 3534 3536
imp 1589 3537
all 3538
spec 1600 3145 1601
spec 3539 1044 3540
spec 3533 3468 3541
mp 1229 3542 1358
+ 1421 843
+ 1420 842
= 3545 3467
+ 1427 851
= 3547 3472
+ 1430 857
= 3549 3475
imp 3548 3550
imp 531 3551
+ 1437 863
= 3553 8
+ 1440 869
= 3555 565
imp 3554 3556
imp 531 3557
all 3558
+ 1448 876
= 3560 8
+ 1451 882
= 3562 256
imp 3561 3563
imp 570 3564
all 3565
all 3566
spec 2047 842 2048
spec 3567 1 3568
spec 3559 3467 3569
spec 3552 0 3570
mp 531 3571 631
+ 1480 911
= 3573 3504
imp 2057 3574
imp 531 3575
+ 1487 919
= 3577 565
imp 2063 3578
imp 531 3579
all 3580
+ 1495 928
= 3582 256
imp 2070 3583
imp 570 3584
all 3585
all 3586
+ 2079 596
= 3588 256
imp 2078 3589
imp 570 3590
all 3591
all 3592
all 3593
spec 612 1419 625
spec 3594 519 3595
spec 3587 1 3596
spec 3581 1882 3597
spec 3576 8 3598
mp 531 3599 631
mp 2055 3600 2159
mp 3546 3572 3601
= 3138 2164
imp 1038 3603
imp 2163 3604
= 326 0
= 3157 11
imp 3606 3607
imp 1243 3608
all 3609
spec 2179 275 2180
spec 3610 1421 3611
spec 3605 843 3612
mp 1581 3613 1661
mp 1014 3614 1360
subst 3530 3544 3468 3602 3615
mp 3529 3543 3616
subst 3466 3469 3201 3528 3617
spec 236 3145 378
subst 3463 3464 3201 3618 3619
mp 3439 3462 3620
mp 1852 3621 2489
subst 3199 3361 3201 3438 3622
subst 3199 3201 3190 3360 3623
mp 3196 3197 3624
intro 3625
mp 3156 3194 3626
+ 496 0
= 3628 111
imp 3629 83
all 3630
imp 3631 83
= 421 246
imp 3633 83
all 3634
imp 3635 83
= 3165 2506
imp 3637 83
all 3638
imp 3639 83
imp 432 3640
imp 3636 3641
= 428 245
imp 3643 83
all 3644
imp 3645 83
+ 3277 0
= 3647 2519
imp 3648 83
all 3649
imp 3650 83
imp 92 3651
imp 3646 3652
all 3653
s 245
+ 3655 0
= 3656 96
imp 3657 83
all 3658
imp 3659 83
+ 3655 20
+ 3661 0
= 3662 119
imp 3663 83
all 3664
imp 3665 83
imp 92 3666
imp 3660 3667
all 3668
all 3669
spec 128 130 378
spec 3670 96 3671
spec 3654 496 3672
spec 3642 275 3673
mp 3632 3674 378
mp 3135 3675 378
mp 3152 3627 3676
mp 3144 3146 3677
intro 3678
mp 3136 3137 3679
mp 387 378 3680
mp 388 3131 3681
intro 3682
mp 297 378 378
intro 3684
intro 3685
mp 299 378 3686
intro 3687
dne 3688
mp 297 3683 3689
intro 3690
mp 296 378 378
intro 3692
intro 3693
mp 299 378 3694
intro 3695
dne 3696
mp 296 3691 3697
intro 3698
imp 394 83
imp 389 3700
mp 394 378 378
intro 3702
intro 3703
mp 3701 378 3704
intro 3705
dne 3706
mp 394 3699 3707
intro 3708
mp 389 378 378
intro 3710
intro 3711
mp 3701 378 3712
intro 3713
dne 3714
mp 389 3709 3715
intro 3716
mp 284 378 3717
= 5 96
imp 3719 83
all 3720
imp 3721 83
= 97 1
imp 3723 83
all 3724
imp 3725 83
= 112 8
imp 3727 83
all 3728
imp 3729 83
imp 274 1022
imp 3730 3731
spec 173 20 378
spec 3732 1 3733
= 235 96
imp 3735 83
all 3736
imp 3737 83
imp 3738 83
= 235 8
imp 3740 83
all 3741
imp 3742 83
imp 3743 83
= 11 1
imp 3745 83
all 3746
imp 3747 83
imp 3744 3748
spec 223 1 378
spec 3749 20 3750
+ 275 111
+ 3752 96
s 3753
+ 3754 0
= 3755 3753
imp 3756 83
all 3757
imp 3758 83
+ 281 96
+ 3760 20
spec 143 3761 378
+ 111 450
+ 3763 54
+ 3764 0
= 3765 3753
imp 3766 83
all 3767
imp 3768 83
= 3755 3764
imp 3770 83
all 3771
imp 3772 83
+ 301 246
+ 3774 111
s 3775
+ 3776 0
+ 246 464
+ 3778 54
= 3777 3779
imp 3780 83
all 3781
imp 3782 83
+ 3779 0
= 3784 8
imp 3785 83
all 3786
imp 3787 83
= 3777 8
imp 3789 83
all 3790
imp 3791 83
imp 3788 3792
imp 3783 3793
+ 326 245
+ 3795 246
s 3796
+ 3797 0
= 3798 20
imp 3799 83
all 3800
imp 3801 83
= 3798 8
imp 3803 83
all 3804
imp 3805 83
imp 92 3806
imp 3802 3807
all 3808
+ 96 307
+ 3810 54
s 3761
spec 109 3812 378
spec 3809 3811 3813
spec 3794 3761 3814
+ 3812 1
= 3816 3811
spec 3771 1 378
+ 3754 1
= 3819 0
= 0 3764
= 3764 0
+ 1884 1044
+ 1883 1043
= 3824 513
+ 1889 1051
= 3826 543
+ 1892 1055
= 3828 548
imp 3827 3829
imp 531 3830
+ 1898 1063
= 3832 8
+ 1901 1067
= 3834 565
imp 3833 3835
imp 531 3836
all 3837
+ 1908 1076
= 3839 8
+ 1911 1080
= 3841 256
imp 3840 3842
imp 570 3843
all 3844
all 3845
+ 1711 54
+ 575 3847
+ 556 3848
+ 3849 96
= 3850 8
+ 51 3849
+ 3852 596
= 3853 256
imp 3851 3854
imp 570 3855
all 3856
all 3857
all 3858
spec 612 1883 625
spec 3859 1043 3860
spec 3846 1 3861
spec 3838 513 3862
spec 3831 0 3863
mp 531 3864 631
+ 1882 1042
= 3866 512
+ 1888 1050
= 3868 542
+ 1927 1111
= 3870 642
imp 3869 3871
imp 636 3872
+ 1897 1062
= 3874 8
+ 1934 1119
= 3876 651
imp 3875 3877
imp 636 3878
all 3879
+ 1907 1075
= 3881 8
+ 1942 1128
= 3883 256
imp 3882 3884
imp 656 3885
all 3886
all 3887
+ 3848 96
= 3889 8
+ 55 3848
+ 3891 596
= 3892 256
imp 3890 3893
imp 656 3894
all 3895
all 3896
all 3897
spec 685 1882 698
spec 3898 1042 3899
spec 3888 54 3900
spec 3880 512 3901
spec 3873 8 3902
mp 636 3903 704
+ 523 518
= 3905 511
+ 537 533
= 3907 541
+ 1962 1156
= 3909 713
imp 3908 3910
imp 636 3911
+ 557 553
= 3913 8
+ 1967 1164
= 3915 651
imp 3914 3916
imp 636 3917
all 3918
+ 576 572
= 3920 8
+ 1973 1173
= 3922 256
imp 3921 3923
imp 656 3924
all 3925
all 3926
+ 3847 96
= 3928 8
+ 55 3847
+ 3930 596
= 3931 256
imp 3929 3932
imp 656 3933
all 3934
all 3935
all 3936
spec 685 523 698
spec 3937 518 3938
spec 3927 54 3939
spec 3919 511 3940
spec 3912 20 3941
mp 636 3942 704
+ 757 756
= 3944 759
imp 753 3945
imp 636 3946
= 3944 651
imp 763 3948
imp 636 3949
all 3950
= 3944 256
imp 763 3952
imp 656 3953
all 3954
all 3955
+ 757 596
= 3957 256
imp 775 3958
imp 656 3959
all 3960
all 3961
all 3962
spec 685 54 698
spec 3963 54 3964
spec 3956 54 3965
spec 3951 510 3966
spec 3947 96 3967
mp 636 3968 704
mp 753 3969 808
mp 3906 3943 3970
mp 3867 3904 3971
mp 3825 3865 3972
= 3810 1884
+ 522 1889
= 3763 3975
+ 3975 0
= 3764 3977
imp 1233 3978
imp 3976 3979
= 3778 8
= 3779 11
imp 1233 3982
imp 3981 3983
all 3984
+ 245 829
= 3986 8
+ 3986 20
= 3988 11
imp 226 3989
imp 3987 3990
all 3991
all 3992
spec 233 3810 378
spec 3993 54 3994
spec 3985 1884 3995
spec 3980 1044 3996
= 3763 0
= 3763 2164
imp 841 3999
imp 2163 4000
= 464 0
= 3778 11
imp 4002 4003
imp 1243 4004
all 4005
spec 2179 307 2180
spec 4006 1421 4007
spec 4001 521 4008
mp 1581 4009 1661
mp 814 4010 1414
subst 3998 2011 1884 2161 4011
mp 3974 3997 4012
= 635 0
+ 1044 1672
+ 1043 1671
= 4016 1043
+ 1051 1676
= 4018 1051
+ 1055 1679
= 4020 1055
imp 4019 4021
imp 531 4022
+ 1063 1687
= 4024 8
+ 1067 1691
= 4026 565
imp 4025 4027
imp 531 4028
all 4029
+ 1076 1700
= 4031 8
+ 1080 1704
= 4033 256
imp 4032 4034
imp 570 4035
all 4036
all 4037
spec 1469 1671 1470
spec 4038 1 4039
spec 4030 1043 4040
spec 4023 0 4041
mp 531 4042 631
+ 1042 845
= 4044 1042
+ 1050 853
= 4046 1050
+ 1111 1735
= 4048 1111
imp 4047 4049
imp 531 4050
+ 1062 865
= 4052 8
+ 1119 1743
= 4054 565
imp 4053 4055
imp 531 4056
all 4057
+ 1075 878
= 4059 8
+ 1128 1752
= 4061 256
imp 4060 4062
imp 570 4063
all 4064
all 4065
spec 1511 845 1512
spec 4066 1 4067
spec 4058 1042 4068
spec 4051 8 4069
mp 531 4070 631
+ 1156 954
= 4072 1156
imp 953 4073
imp 531 4074
+ 1164 961
= 4076 565
imp 960 4077
imp 531 4078
all 4079
+ 1173 969
= 4081 256
imp 968 4082
imp 570 4083
all 4084
all 4085
spec 1551 844 1552
spec 4086 1 4087
spec 4080 518 4088
spec 4075 20 4089
mp 531 4090 631
mp 951 4091 1009
mp 4045 4071 4092
mp 4017 4043 4093
= 635 1585
imp 1856 4095
imp 1583 4096
= 635 11
imp 1856 4098
imp 1589 4099
all 4100
spec 1600 1 1601
spec 4101 1044 4102
spec 4097 1672 4103
mp 1229 4104 1358
mp 1852 4105 2489
subst 4014 4015 1044 4094 4106
spec 236 1 378
subst 1233 635 1044 4107 4108
mp 1229 4013 4109
subst 3822 3823 514 3973 4110
refl 3811
law 4112
subst 3821 3811 514 4111 4113
= 3812 514
= 3754 1854
= 3819 1857
imp 1856 4117
imp 4116 4118
= 3776 8
+ 3776 1
= 4121 11
imp 1856 4122
imp 4120 4123
all 4124
= 3797 8
+ 3797 20
= 4127 11
imp 226 4128
imp 4126 4129
all 4130
all 4131
spec 233 3812 378
spec 4132 1 4133
spec 4125 514 4134
spec 4119 1672 4135
= 3754 0
+ 54 3761
+ 54 3753
= 4139 0
= 3761 1884
= 3753 0
= 4139 1585
imp 4142 4143
imp 1583 4144
= 3775 0
+ 54 3775
= 4147 11
imp 4146 4148
imp 1589 4149
all 4150
spec 1600 3761 1601
spec 4151 1044 4152
spec 4145 1884 4153
mp 1229 4154 1358
+ 507 524
+ 51 4156
+ 4157 1041
+ 4156 1040
= 4159 1883
+ 508 538
+ 4161 1049
= 4162 1889
+ 51 4161
+ 4164 1054
= 4165 1892
imp 4163 4166
imp 531 4167
+ 509 558
+ 4169 1061
= 4170 8
+ 51 4169
+ 4172 1066
= 4173 565
imp 4171 4174
imp 531 4175
all 4176
+ 536 577
+ 4178 1074
= 4179 8
+ 51 4178
+ 4181 1079
= 4182 256
imp 4180 4183
imp 570 4184
all 4185
all 4186
+ 571 3847
+ 556 4188
+ 4189 96
= 4190 8
+ 51 4189
+ 4192 596
= 4193 256
imp 4191 4194
imp 570 4195
all 4196
all 4197
all 4198
spec 612 4156 625
spec 4199 1040 4200
spec 4187 1 4201
spec 4177 1883 4202
spec 4168 0 4203
mp 531 4204 631
+ 524 1039
= 4206 1882
+ 538 1048
= 4208 1888
+ 55 538
+ 4210 1110
= 4211 1927
imp 4209 4212
imp 636 4213
+ 558 1060
= 4215 8
+ 55 558
+ 4217 1118
= 4218 651
imp 4216 4219
imp 636 4220
all 4221
+ 577 1073
= 4223 8
+ 55 577
+ 4225 1127
= 4226 256
imp 4224 4227
imp 656 4228
all 4229
all 4230
+ 4188 96
= 4232 8
+ 55 4188
+ 4234 596
= 4235 256
imp 4233 4236
imp 656 4237
all 4238
all 4239
all 4240
spec 685 524 698
spec 4241 1039 4242
spec 4231 54 4243
spec 4222 1882 4244
spec 4214 8 4245
mp 636 4246 704
+ 523 844
= 4248 523
+ 537 852
= 4250 537
+ 711 1155
= 4252 1962
imp 4251 4253
imp 755 4254
+ 557 864
= 4256 8
+ 720 1163
= 4258 651
imp 4257 4259
imp 755 4260
all 4261
+ 576 877
= 4263 8
+ 729 1172
= 4265 256
imp 4264 4266
imp 768 4267
all 4268
all 4269
+ 51 3847
+ 4271 776
= 4272 256
imp 3929 4273
imp 768 4274
all 4275
all 4276
all 4277
spec 791 523 792
spec 4278 844 4279
spec 4270 54 4280
spec 4262 523 4281
spec 4255 20 4282
mp 755 4283 798
+ 757 981
= 4285 757
imp 636 4286
imp 636 4287
= 4285 651
imp 986 4289
imp 636 4290
all 4291
= 4285 256
imp 986 4293
imp 656 4294
all 4295
all 4296
spec 3963 1 3964
spec 4297 54 4298
spec 4292 54 4299
spec 4288 96 4300
mp 636 4301 704
mp 636 4302 704
mp 4249 4284 4303
mp 4207 4247 4304
mp 4160 4205 4305
= 3760 4157
+ 522 4161
= 3752 4308
+ 4308 0
= 3753 4310
imp 1022 4311
imp 4309 4312
= 3774 8
= 3775 11
imp 1584 4315
imp 4314 4316
all 4317
= 3795 8
+ 3795 20
= 4320 11
imp 226 4321
imp 4319 4322
all 4323
all 4324
spec 233 3760 378
spec 4325 20 4326
spec 4318 4157 4327
spec 4313 1041 4328
= 3752 0
+ 2186 1421
+ 2185 1420
= 4332 4156
+ 2190 1427
= 4334 4161
+ 2193 1430
= 4336 4164
imp 4335 4337
imp 531 4338
+ 2198 1437
= 4340 8
+ 2201 1440
= 4342 565
imp 4341 4343
imp 531 4344
all 4345
+ 2207 1448
= 4347 8
+ 2210 1451
= 4349 256
imp 4348 4350
imp 570 4351
all 4352
all 4353
spec 2227 1420 2228
spec 4354 1 4355
spec 4346 4156 4356
spec 4339 0 4357
mp 531 4358 631
+ 2238 1480
= 4360 4210
imp 1479 4361
imp 636 4362
+ 2245 1487
= 4364 651
imp 1486 4365
imp 636 4366
all 4367
+ 2253 1495
= 4369 256
imp 1494 4370
imp 656 4371
all 4372
all 4373
spec 2267 1419 2268
spec 4374 54 4375
spec 4368 524 4376
spec 4363 8 4377
mp 636 4378 704
mp 1477 4379 1578
mp 4333 4359 4380
= 3752 2300
imp 1584 4382
imp 2299 4383
= 3774 11
imp 1590 4385
imp 2304 4386
all 4387
spec 2314 96 2315
spec 4388 2186 4389
spec 4384 1421 4390
mp 2297 4391 2453
mp 1581 4392 1661
subst 4330 4331 4157 4381 4393
mp 4307 4329 4394
mp 1230 4395 1314
subst 4142 4158 1884 4306 4396
mp 4141 4155 4397
subst 4140 1885 514 1995 4398
spec 236 3761 378
subst 4137 4138 514 4399 4400
mp 4115 4136 4401
mp 1852 4402 2489
subst 3820 1673 514 1851 4403
subst 3820 514 3811 4114 4404
mp 3817 3818 4405
intro 4406
mp 3773 3815 4407
+ 3763 0
= 4409 3752
imp 4410 83
all 4411
imp 4412 83
+ 3778 0
= 4414 3774
imp 4415 83
all 4416
imp 4417 83
+ 3774 8
= 3784 4419
imp 4420 83
all 4421
imp 4422 83
imp 3743 4423
imp 4418 4424
+ 3986 0
= 4426 3795
imp 4427 83
all 4428
imp 4429 83
+ 3988 0
+ 3795 8
= 4431 4432
imp 4433 83
all 4434
imp 4435 83
imp 92 4436
imp 4430 4437
all 4438
+ 352 2528
+ 4440 0
= 4441 96
imp 4442 83
all 4443
imp 4444 83
+ 4440 20
+ 4446 0
= 4447 119
imp 4448 83
all 4449
imp 4450 83
imp 92 4451
imp 4445 4452
all 4453
all 4454
spec 128 3810 378
spec 4455 3760 4456
spec 4439 54 4457
spec 4425 20 4458
= 4414 332
imp 4460 83
all 4461
imp 4462 83
imp 2551 4463
imp 314 4464
+ 326 8
= 3088 4466
imp 4467 83
all 4468
imp 4469 83
imp 92 4470
imp 339 4471
all 4472
spec 3106 281 3107
spec 4473 307 4474
spec 4465 96 4475
mp 288 4476 378
mp 2500 4477 2555
mp 4413 4459 4478
mp 3738 4479 378
mp 3769 4408 4480
mp 3759 3762 4481
intro 4482
mp 3739 3751 4483
mp 3726 3734 4484
= 3628 1
imp 4486 83
all 4487
imp 4488 83
imp 4489 83
= 421 8
imp 4491 83
all 4492
imp 4493 83
imp 4494 83
imp 4495 274
spec 223 20 378
spec 4496 1 4497
= 235 1
imp 4499 83
all 4500
imp 4501 83
spec 143 1 378
= 235 496
imp 4504 83
all 4505
imp 4506 83
= 235 420
imp 4508 83
all 4509
imp 4510 83
imp 4494 3743
imp 4511 4512
= 235 20
imp 4514 83
all 4515
imp 4516 83
imp 92 3743
imp 4517 4518
all 4519
spec 109 54 378
spec 4520 130 4521
spec 4513 1 4522
= 1595 130
spec 4505 20 378
= 0 496
refl 130
law 4527
subst 4526 130 843 3354 4528
mp 1229 3349 4109
mp 1230 4530 1314
subst 3288 3289 843 3339 4531
subst 3288 843 130 4529 4532
mp 4524 4525 4533
intro 4534
mp 4507 4523 4535
mp 4489 4536 378
mp 4502 4503 4537
intro 4538
mp 4490 4498 4539
mp 3722 4485 4540
intro 4541
mp 388 4542 3681
intro 4543
mp 297 4544 3689
intro 4545
mp 296 4546 3697
intro 4547
mp 394 4548 3707
intro 4549
mp 389 4550 3715
intro 4551
mp 290 3718 4552
intro 4553
mp 293 383 4554
intro 4555
imp 323 437
imp 368 83
all 4558
imp 4559 83
imp 4560 434
= 335 20
imp 4562 83
all 4563
imp 4564 83
imp 4565 145
imp 4566 83
imp 4561 4567
imp 4568 83
= 11 245
imp 4570 83
all 4571
imp 4572 83
imp 4569 4573
all 4574
spec 190 96 378
spec 4575 281 4576
spec 4557 0 4577
mp 300 4578 378
mp 274 4556 4579
intro 4580
imp 3701 83
= 327 246
imp 4583 83
all 4584
imp 4585 83
imp 4586 384
= 310 326
imp 4588 83
all 4589
imp 4590 83
imp 4591 145
imp 4592 83
imp 4587 4593
imp 4594 83
imp 4595 437
spec 4575 275 4576
spec 4596 8 4597
mp 4582 4598 378
mp 270 4581 4599
intro 4600
intro 4601
intro 4602
gen 4603
gen 4604
gen 4605
gen 4606
intro 4607
* 352 8
+ 4609 246
* 245 8
+ 4611 111
+ 4610 4612
= 4613 0
* 247 0
+ 4615 249
+ 352 245
* 4617 8
+ 246 111
+ 4618 4619
= 4620 0
+ 70 249
* 96 8
+ 4623 4619
+ 4623 0
= 4624 4625
refl 4622
law 4627
subst 4626 249 8 378 4628
+ 64 4619
= 4620 4630
refl 4616
law 4632
subst 4631 247 20 378 4633
subst 4621 4622 256 4629 4634
* 0 246
* 0 245
+ 96 111
+ 4637 4638
+ 4636 4639
= 0 4620
+ 4636 4637
+ 4642 4638
* 8 245
* 8 352
+ 4644 4645
+ 4646 0
+ 4645 0
+ 4644 4648
= 4647 4649
* 20 352
+ 4651 8
+ 4652 0
+ 4651 11
= 4653 4654
all 4655
spec 26 4636 378
spec 4656 4637 4657
spec 4650 4638 4658
+ 4642 249
+ 4646 4619
= 4661 4647
+ 0 246
= 310 4663
spec 18 111 378
spec 4664 96 4665
refl 4660
law 4667
subst 4662 249 4638 4666 4668
+ 0 4619
= 4620 4670
= 4618 0
+ 246 245
* 4673 0
+ 245 352
* 4675 8
= 4676 0
+ 253 251
+ 4611 4609
= 4679 0
+ 4636 251
+ 4644 4609
+ 4644 0
= 4682 4683
* 352 0
* 0 352
= 4685 4686
spec 66 245 378
spec 4687 0 4688
refl 4681
law 4690
subst 4684 251 4637 4689 4691
+ 0 4609
= 4679 4693
= 251 4637
spec 66 246 378
spec 4695 0 4696
refl 4678
law 4698
subst 4694 253 4636 4697 4699
subst 4680 4681 4642 4692 4700
* 4675 0
+ 251 4685
= 4702 4703
+ 352 8
* 4705 0
+ 4685 59
= 4706 4707
all 4708
spec 80 246 378
spec 4709 245 4710
spec 4704 0 4711
subst 4677 4678 4642 4701 4712
= 4618 64
+ 0 352
= 359 4715
spec 18 245 378
spec 4716 246 4717
refl 4615
law 4719
subst 4714 247 4673 4718 4720
subst 4672 4674 4642 4713 4721
subst 4671 4615 4642 4722 4633
subst 4621 4660 4643 4669 4723
subst 4621 4643 4640 4659 4724
subst 4641 4616 4640 4725 4633
+ 4637 111
+ 4636 96
+ 4727 4728
+ 4645 246
+ 4644 111
+ 4730 4731
= 4732 0
+ 4636 4638
+ 4637 4734
+ 4645 4683
= 4736 4649
v n8
* 20 4738
+ 4739 11
+ 4739 0
+ 8 4741
= 4740 4742
all 4743
spec 37 4637 378
spec 4744 4636 4745
spec 4737 4638 4746
+ 111 4728
+ 4637 4748
+ 246 4731
+ 4645 4750
= 4751 4648
= 4750 0
+ 4636 249
+ 4644 4619
= 4755 4683
refl 4754
law 4757
subst 4756 249 4638 4666 4758
+ 246 4683
+ 4644 310
= 4760 4761
+ 245 11
+ 8 335
= 4763 4764
all 4765
spec 37 111 378
spec 4766 4636 4767
spec 4762 96 4768
subst 4753 4754 4734 4759 4769
refl 4749
law 4771
subst 4752 4748 4734 4770 4772
+ 4730 0
+ 4645 310
= 4774 4775
+ 4739 8
+ 4777 0
= 4778 4740
all 4779
spec 26 4637 378
spec 4780 111 4781
spec 4776 4728 4782
subst 4733 4749 4735 4773 4783
subst 4733 4735 4640 4747 4784
+ 4727 254
+ 4730 4612
= 4787 4774
+ 0 111
= 4612 4789
refl 254
law 4791
subst 4790 253 4636 4697 4792
refl 4786
law 4794
subst 4788 254 4728 4793 4795
+ 0 4612
= 4613 4797
= 4610 4663
refl 252
law 4800
subst 4799 251 4637 4689 4801
refl 255
law 4803
subst 4798 252 4727 4802 4804
subst 4614 4786 4729 4796 4805
subst 4614 4729 4640 4785 4806
subst 4614 4640 4616 4726 4807
subst 4614 4616 256 4635 4808
intro 4809
intro 4810
gen 4811
gen 4812
gen 4813
gen 4814
gen 4815
gen 4816
gen 4817
mp 266 4608 4818
intro 4819
+ 517 8
= 0 4821
= 4821 0
spec 6 0 378
= 4821 16
refl 239
law 4826
subst 4825 238 1 1385 4827
subst 4823 5 0 4824 4828
subst 4822 239 0 4829 4827
subst 226 0 239 4830 378
intro 4831
gen 4832
gen 4833
gen 4834
mp 244 4820 4835
intro 4836
= 9 0
+ 0 54
spec 18 0 378
spec 17 54 4840
= 0 281
= 281 0
s 2
s 1371
= 4845 147
add0 0
law 4847
refl 4844
law 4849
subst 4846 2 0 4848 4850
addS 0 1
law 4852
subst 4843 4844 147 4851 4853
refl 4839
law 4855
subst 4842 4839 147 4854 4856
subst 4838 4839 235 4841 4857
gen 4858
mp 237 4837 4859
intro 4860
= 249 0
+ 8 20
+ 20 96
= 4864 28
refl 4863
law 4866
subst 4865 20 0 378 4867
+ 0 96
= 249 4869
refl 227
law 4871
subst 4870 96 8 378 4872
subst 4862 4863 11 4868 4873
intro 4874
intro 4875
gen 4876
gen 4877
gen 4878
gen 4879
mp 234 4861 4880
intro 4881
imp 158 83
spec 219 0 378
spec 218 8 4884
mp 4883 4885 378
mp 166 378 4886
intro 4887
dne 4888
intro 4889
gen 4890
gen 4891
mp 224 4882 4892
intro 4893
= 0 8
imp 4895 83
spec 169 0 378
spec 168 8 4897
imp 105 83
imp 4899 187
spec 160 8 378
spec 4900 0 4901
mp 154 4902 378
mp 158 4898 4903
imp 226 105
spec 94 8 378
spec 4905 0 4906
refl 0
law 4908
subst 4895 0 8 378 4909
mp 88 4907 4910
mp 92 378 4911
intro 4912
mp 4896 4904 4913
intro 4914
gen 4915
gen 4916
mp 220 4894 4917
intro 4918
imp 116 83
= 21 28
= 4869 16
imp 4922 225
all 4923
spec 49 8 378
spec 4924 0 4925
spec 47 20 4926
= 227 0
= 0 119
mp 203 378 378
intro 4930
intro 4931
mp 206 378 4932
intro 4933
dne 4934
imp 3115 83
imp 4936 437
spec 160 96 378
spec 4937 20 4938
mp 4920 4939 378
mp 195 4935 4940
refl 28
law 4942
subst 4929 28 96 4941 4943
mp 197 378 378
intro 4945
intro 4946
mp 201 378 4947
intro 4948
dne 4949
mp 195 4950 4940
subst 4928 96 28 4944 4951
mp 4921 4927 4952
mp 88 378 4953
intro 4954
mp 204 378 378
intro 4956
intro 4957
mp 206 378 4958
intro 4959
dne 4960
mp 116 4961 378
subst 4895 0 1 4962 4909
mp 199 378 378
intro 4964
intro 4965
mp 201 378 4966
intro 4967
dne 4968
mp 116 4969 378
subst 226 1 0 4963 4970
mp 88 378 4971
intro 4972
mp 4920 4955 4973
intro 4974
dne 4975
intro 4976
intro 4977
gen 4978
gen 4979
gen 4980
gen 4981
mp 213 4919 4982
intro 4983
imp 101 83
= 16 20
spec 185 8 378
= 4863 0
mp 179 378 378
intro 4989
intro 4990
mp 182 378 4991
intro 4992
dne 4993
imp 3730 83
imp 4995 274
spec 160 20 378
spec 4996 8 4997
mp 4985 4998 378
mp 178 4994 4999
spec 17 8 4840
subst 4988 11 20 5000 5001
mp 4986 4987 5002
intro 5003
mp 187 378 5004
intro 5005
mp 180 378 378
intro 5007
intro 5008
mp 182 378 5009
intro 5010
dne 5011
mp 101 5012 378
subst 4895 0 1 5013 4909
spec 86 20 378
subst 274 1 0 5014 5015
mp 187 378 5016
intro 5017
mp 4985 5006 5018
intro 5019
dne 5020
intro 5021
gen 5022
gen 5023
gen 5024
mp 191 4984 5025
intro 5026
= 131 20
imp 5028 83
all 5029
imp 5030 83
spec 143 8 378
= 3628 20
imp 5033 83
all 5034
imp 5035 83
= 3628 8
imp 5037 83
all 5038
imp 5039 83
imp 92 5040
imp 5036 5041
= 421 20
imp 5043 83
all 5044
imp 5045 83
imp 92 4494
imp 5046 5047
all 5048
spec 109 9 378
spec 5049 0 5050
spec 5042 8 5051
imp 226 83
imp 5053 5040
imp 105 5054
spec 169 8 378
spec 5055 0 5056
mp 92 5057 378
mp 162 5058 378
mp 166 5052 5059
mp 158 5060 378
mp 5031 5032 5061
intro 5062
dne 5063
intro 5064
intro 5065
gen 5066
gen 5067
mp 174 5027 5068
intro 5069
spec 152 0 378
mp 146 5071 378
= 421 96
imp 5073 83
all 5074
imp 5075 83
spec 5074 0 378
+ 420 8
= 5078 0
= 0 96
= 0 117
refl 119
law 5082
subst 5081 119 20 378 5083
refl 20
law 5085
subst 5080 20 119 5084 5086
= 5078 112
= 0 20
refl 8
law 5090
subst 5089 8 147 378 5091
+ 54 4869
+ 96 147
+ 111 9
= 0 5095
= 5095 0
+ 96 235
+ 54 8
+ 111 5099
= 5100 0
+ 54 97
+ 111 8
+ 54 5103
= 5104 235
= 112 4789
spec 18 96 378
spec 5106 0 5107
refl 5102
law 5109
subst 5105 97 4869 5108 5110
+ 111 235
+ 54 112
= 5112 5113
+ 246 11
+ 8 310
= 5115 5116
all 5117
spec 37 96 378
spec 5118 54 5119
spec 5114 0 5120
subst 5101 5102 5093 5111 5121
= 5095 112
refl 5094
law 5124
subst 5123 147 235 4858 5125
subst 5097 5098 5093 5122 5126
subst 5096 5094 5093 5127 5125
+ 774 0
+ 1416 8
= 5130 0
+ 1416 0
= 5132 5113
+ 5099 0
+ 54 11
= 5134 5135
all 5136
spec 26 54 378
spec 5137 96 5138
spec 5133 0 5139
subst 5131 5102 5093 5111 5140
= 5078 16
spec 5106 54 5107
= 0 326
s 1622
+ 111 1
s 5146
= 5147 147
refl 5145
law 5149
subst 5148 1622 96 1624 5150
addS 96 1
law 5152
subst 3606 5145 496 5151 5153
refl 301
law 5155
subst 5144 301 496 5154 5156
subst 817 301 774 5143 5157
refl 3628
law 5159
subst 5142 496 774 5158 5160
subst 5079 5129 5093 5141 5161
subst 5079 5093 5094 5128 5162
subst 5088 147 8 5092 5163
subst 5079 119 20 5087 5164
mp 5033 5077 5165
intro 5166
mp 5076 378 5167
intro 5168
gen 5169
mp 150 5072 5170
intro 5171
dne 5172
mp 5036 378 5173
intro 5174
= 96 97
subst 4895 0 1 378 4909
= 0 1622
refl 1266
law 5179
subst 5178 1266 20 1268 5180
subst 5176 1 0 5177 5181
subst 1022 28 8 378 5182
mp 40 378 5183
intro 5184
dne 5185
mp 5036 378 5186
intro 5187
mp 146 5175 5188
intro 5189
dne 5190
mp 5036 378 5191
intro 5192
gen 5193
mp 91 378 5194
intro 5195
dne 5196
intro 5197
intro 5198
gen 5199
gen 5200
mp 170 5070 5201
intro 5202
= 11 130
imp 5204 83
all 5205
imp 5206 83
imp 221 5207
all 5208
imp 160 5209
all 5210
imp 86 83
imp 5212 3748
all 5213
ind 160
spec 86 0 378
mp 86 378 5216
intro 5217
dne 5218
intro 5219
gen 5220
mp 5214 5215 5221
= 28 496
imp 5223 83
all 5224
imp 5225 83
= 11 420
imp 5227 83
all 5228
imp 5229 83
spec 137 0 378
spec 136 20 5231
spec 4996 0 378
= 421 9
imp 5234 83
all 5235
imp 5236 83
imp 3730 5237
spec 137 20 378
spec 5238 0 5239
mp 105 5240 378
subst 4494 147 8 5092 5241
mp 5036 378 5242
intro 5243
mp 4899 5233 5244
mp 187 5232 5245
subst 5230 147 8 5092 5246
mp 5226 378 5247
intro 5248
gen 5249
mp 150 5072 5250
intro 5251
dne 5252
mp 5207 378 5253
intro 5254
= 11 496
imp 5256 83
all 5257
imp 5258 83
spec 86 9 378
subst 5259 1 0 5177 5260
mp 5207 378 5261
intro 5262
mp 146 5255 5263
intro 5264
dne 5265
intro 5266
gen 5267
intro 5268
gen 5269
mp 5211 5222 5270
mp 161 5203 5271
intro 5272
= 147 1
imp 5274 83
= 9 147
imp 5276 83
all 5277
imp 5278 83
imp 5275 5279
imp 152 5280
all 5281
imp 2479 83
= 1 147
imp 5284 83
all 5285
imp 5286 83
imp 5283 5287
ind 152
mp 2479 378 2485
intro 5290
dne 5291
intro 5292
mp 5288 5289 5293
= 147 147
spec 5277 0 378
refl 147
law 5297
mp 5295 5296 5298
intro 5299
intro 5300
intro 5301
gen 5302
mp 5282 5294 5303
mp 153 5273 5304
intro 5305
nz 0
law 5307
+ 8 147
= 5309 1371
+ 0 9
= 5311 2
= 9 1
imp 5312 5313
+ 0 130
= 5315 16
= 130 8
imp 5316 5317
all 5318
spec 49 147 378
spec 5319 1 5320
spec 5314 8 5321
+ 20 9
= 5323 0
+ 130 8
= 5325 0
= 0 1266
refl 1371
law 5328
subst 5327 1371 8 1373 5329
subst 5326 8 1371 5330 378
+ 54 16
= 0 5325
+ 1595 8
= 5334 0
+ 54 21
= 5336 235
= 28 45
spec 18 8 378
spec 5338 0 5339
refl 5135
law 5341
subst 5337 11 16 5340 5342
+ 1595 0
+ 54 28
= 5344 5345
spec 5137 8 5138
spec 5346 0 5347
subst 5335 5135 5332 5343 5348
= 5325 16
= 130 0
spec 5338 54 5339
= 0 275
s 1266
= 5354 147
refl 4845
law 5356
subst 5355 1371 8 1373 5357
addS 8 1
law 5359
subst 2319 4845 9 5358 5360
refl 281
law 5362
subst 5353 281 9 5361 5363
subst 5351 281 5099 5352 5364
refl 10
law 5366
subst 5350 9 5099 5365 5367
subst 5326 5134 5332 5349 5368
subst 5333 10 5332 5369 5367
+ 8 235
+ 20 5099
= 5372 0
+ 20 235
= 5374 5345
+ 96 11
+ 8 97
= 5376 5377
all 5378
spec 37 8 378
spec 5379 54 5380
spec 5375 0 5381
subst 5373 5135 5332 5343 5382
= 5323 28
refl 5309
law 5385
subst 5384 147 235 4858 5386
subst 5324 5371 5332 5383 5387
subst 5324 5332 10 5370 5388
subst 5324 10 1371 5331 5389
mp 5310 5322 5390
mp 5274 5308 5391
mp 83 378 5392
intro 5393
gen 5394
mp 141 378 5395
intro 5396
dne 5397
intro 5398
gen 5399
mp 144 5306 5400
intro 5401
= 3628 130
imp 5403 83
all 5404
imp 5405 83
spec 5404 0 378
+ 496 8
= 5408 147
subst 4929 28 8 378 4943
subst 5089 8 28 5410 5091
= 5408 0
+ 54 45
s 28
s 119
= 0 5415
= 5415 0
+ 45 54
+ 8 96
+ 5419 54
= 5420 0
+ 0 1595
= 5371 5135
spec 37 0 378
spec 36 54 5424
spec 5423 20 5425
+ 0 275
+ 8 301
= 5428 11
= 97 4869
spec 18 20 378
spec 5430 54 5431
refl 5427
law 5433
subst 5429 275 1595 5432 5434
+ 5419 0
= 5436 5377
spec 26 0 378
spec 25 20 5438
spec 5437 54 5439
subst 5421 5427 5422 5435 5440
subst 5421 5422 5413 5426 5441
s 45
= 0 5420
+ 45 1
s 5445
+ 5419 1
s 5447
= 5448 147
add0 45
law 5450
refl 5446
law 5452
subst 5449 5445 45 5451 5453
addS 45 1
law 5455
subst 5421 5446 5443 5454 5456
refl 5418
law 5458
subst 5444 5418 5443 5457 5459
= 5415 147
spec 5430 0 5431
refl 5414
law 5463
subst 5461 28 45 5462 5464
subst 5417 5443 5418 5460 5465
subst 5417 5418 5413 5442 5466
subst 5416 5414 5413 5467 5464
+ 774 8
= 5469 0
+ 54 119
= 5471 235
refl 5345
law 5473
subst 5472 28 45 5462 5474
= 5129 5102
spec 5137 20 5138
spec 5476 0 5477
subst 5470 5345 5413 5475 5478
= 5408 16
= 0 301
= 5145 147
refl 5354
law 5483
subst 5482 1266 20 1268 5484
addS 20 1
law 5486
subst 1038 5354 130 5485 5487
refl 275
law 5489
subst 5481 275 130 5488 5490
subst 3287 275 1595 5432 5491
refl 131
law 5493
subst 5480 130 1595 5492 5494
subst 5412 5344 5413 5479 5495
subst 5412 5413 5414 5468 5496
subst 5409 28 8 5411 5497
mp 132 5407 5498
intro 5499
mp 5406 378 5500
intro 5501
gen 5502
mp 91 378 5503
intro 5504
dne 5505
intro 5506
gen 5507
gen 5508
mp 138 5402 5509
intro 5510
+ 246 96
+ 5512 0
= 5513 117
imp 5514 83
all 5515
imp 5516 83
+ 245 111
+ 5518 0
= 5519 5512
imp 5520 83
all 5521
imp 5522 83
+ 5512 11
= 5524 117
spec 5521 11 378
+ 5518 21
= 5527 4869
= 0 246
= 0 2174
refl 2506
law 5531
subst 5530 2506 111 378 5532
refl 111
law 5534
subst 5529 111 2506 5533 5535
= 5527 3088
= 0 5103
refl 97
law 5539
subst 5538 97 20 378 5540
subst 5080 20 97 5541 5086
= 5527 0
+ 96 246
+ 8 5544
+ 0 5545
+ 2506 97
+ 2174 5103
= 0 5548
= 5548 0
+ 8 246
+ 5551 4869
+ 20 245
+ 8 111
+ 5553 5554
= 5555 0
+ 0 5544
+ 8 5557
spec 5379 0 5380
spec 35 5544 5559
+ 246 4869
+ 8 5561
+ 245 5554
+ 20 5563
= 5564 28
= 5563 0
+ 0 5512
+ 8 5518
= 5568 11
+ 0 245
= 335 5570
spec 18 246 378
spec 5571 96 5572
refl 5567
law 5574
subst 5569 5512 5544 5573 5575
+ 352 11
+ 8 359
= 5577 5578
all 5579
spec 37 246 378
spec 5580 0 5581
spec 4765 96 5582
subst 5566 5567 5557 5576 5583
refl 5562
law 5585
subst 5565 5561 5557 5584 5586
+ 5553 0
+ 20 335
= 5588 5589
+ 119 0
= 5591 5376
all 5592
spec 26 8 378
spec 5593 246 5594
spec 5590 4869 5595
subst 5556 5562 5558 5587 5596
subst 5556 5558 5546 5560 5597
+ 5551 97
+ 5553 5103
= 5600 5588
refl 5599
law 5602
subst 5601 97 4869 5108 5603
+ 0 5103
= 5548 5605
spec 5571 8 5572
refl 5547
law 5608
subst 5606 2506 5551 5607 5609
subst 5550 5599 5552 5604 5610
subst 5550 5552 5546 5598 5611
subst 5549 5547 5546 5612 5609
+ 5544 16
+ 111 245
+ 5615 4863
= 5616 0
+ 0 5551
+ 96 5618
+ 8 5553
+ 111 5620
= 5621 0
+ 96 5551
+ 0 5623
+ 111 5553
+ 8 5625
= 5626 11
+ 111 28
+ 20 112
= 5628 5629
spec 5118 8 5119
spec 5630 246 5631
refl 5624
law 5633
subst 5627 5623 5545 5632 5634
+ 111 11
+ 8 112
= 5636 5637
spec 5118 0 5119
spec 5638 5551 5639
subst 5622 5624 5546 5635 5640
+ 246 16
+ 96 5642
+ 245 4863
+ 111 5644
= 5645 112
= 5644 0
+ 0 2506
+ 8 2174
= 5649 11
refl 5648
law 5651
subst 5650 2506 5551 5607 5652
spec 4765 8 5582
subst 5647 5648 5618 5653 5654
refl 5643
law 5656
subst 5646 5642 5618 5655 5657
+ 5615 0
+ 111 335
= 5659 5660
+ 2506 0
= 5662 5115
all 5663
spec 26 96 378
spec 5664 246 5665
spec 5661 16 5666
subst 5617 5643 5619 5658 5667
subst 5617 5619 5546 5641 5668
+ 5544 11
+ 5615 21
= 5671 5659
refl 5670
law 5673
subst 5672 11 16 5340 5674
+ 0 21
= 5527 5676
refl 5524
law 5678
subst 5677 5512 5544 5573 5679
subst 5543 5670 5614 5675 5680
subst 5543 5614 5546 5669 5681
subst 5543 5546 5547 5613 5682
subst 5537 97 20 5542 5683
subst 5528 2506 111 5536 5684
mp 5525 5526 5685
intro 5686
mp 5523 378 5687
intro 5688
gen 5689
mp 100 378 5690
intro 5691
dne 5692
mp 5517 378 5693
intro 5694
gen 5695
mp 115 378 5696
intro 5697
dne 5698
intro 5699
intro 5700
gen 5701
gen 5702
gen 5703
gen 5704
mp 129 5511 5705
intro 5706
= 112 20
imp 5708 83
all 5709
imp 5710 83
= 310 96
imp 5712 83
all 5713
imp 5714 83
= 5636 20
spec 5713 11 378
+ 246 21
= 5718 0
= 5718 16
= 0 111
= 0 1244
refl 5103
law 5723
subst 5722 5103 96 378 5724
refl 96
law 5726
subst 5721 96 5103 5725 5727
+ 0 5554
+ 5103 0
+ 1244 8
= 0 5731
= 5731 0
+ 5554 0
+ 20 246
+ 5735 8
= 5736 0
+ 8 4789
spec 35 111 5559
+ 20 2506
= 5740 28
spec 4664 0 4665
refl 5637
law 5743
subst 5741 112 4789 5742 5744
+ 5735 0
+ 20 310
= 5746 5747
spec 5593 111 5594
spec 5748 0 5749
subst 5737 5637 5738 5745 5750
subst 5737 5738 5729 5739 5751
= 5731 16
spec 4664 8 4665
refl 5730
law 5755
subst 5753 5103 5554 5754 5756
subst 5733 5734 5729 5752 5757
subst 5732 5730 5729 5758 5756
+ 111 16
+ 246 4863
= 5761 0
+ 8 1244
= 5763 11
refl 5605
law 5765
subst 5764 5103 5554 5754 5766
spec 4766 0 4767
spec 5117 8 5768
subst 5762 5605 5729 5767 5769
= 5718 310
refl 5636
law 5772
subst 5771 11 16 5340 5773
subst 5719 5760 5729 5770 5774
subst 5719 5729 5730 5759 5775
subst 5720 5103 96 5728 5776
subst 5719 97 20 5542 5777
mp 5716 5717 5778
intro 5779
mp 5715 378 5780
intro 5781
gen 5782
mp 100 378 5783
intro 5784
dne 5785
mp 5711 378 5786
intro 5787
gen 5788
mp 100 378 5789
intro 5790
dne 5791
intro 5792
intro 5793
gen 5794
gen 5795
gen 5796
mp 110 5707 5797
intro 5798
= 1371 0
spec 90 1 378
= 1266 0
subst 5802 8 0 378 1373
mp 5800 5801 5803
intro 5804
intro 5805
gen 5806
gen 5807
mp 95 5799 5808
intro 5809
spec 84 0 378
mp 6 5811 4824
intro 5812
gen 5813
mp 87 5810 5814
intro 5815
* 227 8
= 5817 0
* 0 21
* 8 227
= 5820 0
* 0 20
+ 5822 64
* 8 96
* 8 20
+ 5824 5825
= 5826 0
+ 70 64
+ 4623 5825
= 5829 4625
spec 66 0 378
spec 65 8 5831
refl 5828
law 5833
subst 5830 64 59 5832 5834
+ 0 5825
= 5826 5836
spec 65 20 5831
refl 5823
law 5839
subst 5837 5822 70 5838 5840
subst 5827 5828 77 5835 5841
* 8 97
+ 5824 59
= 5843 5844
spec 74 0 378
spec 73 20 5846
spec 5845 8 5847
subst 5821 5823 77 5842 5848
* 227 0
* 0 227
= 5850 5851
spec 66 21 378
spec 5852 0 5853
subst 5818 5819 77 5849 5854
gen 5855
gen 5856
gen 5857
mp 81 5816 5858
intro 5859
* 20 5309
* 20 147
+ 69 5862
= 5861 5863
imp 72 5864
all 5865
* 8 2
* 8 1
+ 59 5868
= 5867 5869
ind 72
* 20 1371
= 5872 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 5876 5877
* 20 1
= 0 5879
mul0 8
law 5881
refl 5868
law 5883
subst 5880 5868 1 5882 5884
refl 5875
law 5886
subst 5878 1 5868 5885 5887
= 0 5876
add0 59
law 5890
subst 5889 5875 59 5891 5887
subst 5874 5875 5869 5888 5892
= 5872 70
refl 5867
law 5895
subst 5894 2 0 4848 5896
subst 5873 59 5869 5893 5897
mp 5870 5871 5898
* 96 5323
= 5900 0
* 20 12
s 21
* 96 5903
= 5904 0
+ 68 20
* 96 21
+ 5907 96
= 5908 0
+ 71 20
* 96 20
+ 5911 4623
+ 5912 96
= 5913 0
+ 70 20
+ 69 5915
+ 4623 96
+ 5911 5917
+ 5911 0
= 5918 5919
* 96 9
= 0 5921
mulS 20 0
law 5923
refl 5862
law 5925
subst 5922 5862 5915 5924 5926
refl 5916
law 5928
subst 5920 5915 5862 5927 5929
+ 5912 0
+ 5911 4625
= 5931 5932
* 111 96
+ 5934 8
+ 5935 0
+ 5934 11
= 5936 5937
all 5938
spec 26 69 378
spec 5939 70 5940
spec 5933 20 5941
subst 5914 5916 5863 5930 5942
= 5908 4869
refl 5906
law 5945
subst 5944 68 71 378 5946
subst 5909 5910 5863 5943 5947
mulS 20 11
law 5949
subst 5905 5906 5863 5948 5950
* 96 0
= 5900 5952
addS 8 0
law 5954
refl 5861
law 5956
subst 5953 5309 12 5955 5957
subst 5901 5902 5863 5951 5958
intro 5959
gen 5960
mp 5866 5899 5961
gen 5962
gen 5963
mp 75 5860 5964
intro 5965
* 8 147
* 147 8
= 5967 5968
imp 65 5969
all 5970
* 0 1
= 5972 51
ind 65
= 5868 0
= 0 522
refl 51
law 5977
subst 5976 51 1 1308 5978
mul0 0
law 5980
subst 5975 1 51 5979 5981
mp 5973 5974 5982
* 20 9
= 5984 0
+ 59 8
+ 69 20
= 5987 0
+ 64 8
* 9 20
= 0 5990
spec 62 0 378
spec 61 8 5992
refl 5968
law 5994
subst 5991 5968 5989 5993 5995
= 5987 45
refl 5986
law 5998
subst 5997 59 64 378 5999
subst 5988 5989 5968 5996 6000
mulS 8 0
law 6002
subst 5985 5986 5968 6001 6003
intro 6004
gen 6005
mp 5971 5983 6006
gen 6007
mp 67 5966 6008
intro 6009
* 9 147
+ 5967 147
= 6011 6012
imp 61 6013
all 6014
* 147 1
+ 5972 1
= 6016 6017
ind 61
* 9 1
= 6020 0
+ 5868 1
= 0 6022
add0 5972
law 6024
refl 6017
law 6026
subst 6023 6017 5972 6025 6027
= 0 5868
refl 5972
law 6030
subst 6029 5972 1 5981 6031
subst 1856 5972 6017 6028 6032
mul0 147
law 6034
subst 6021 1 6017 6033 6035
mp 6018 6019 6036
* 130 9
= 6038 0
+ 58 9
* 130 8
+ 6041 130
= 6042 0
+ 60 9
+ 69 8
+ 6045 130
= 6046 0
+ 60 8
s 6048
+ 6045 20
s 6050
= 6051 0
+ 5986 0
s 6053
+ 5987 8
s 6055
= 6056 0
+ 5986 147
+ 5987 9
= 6059 5311
= 0 5984
refl 5967
law 6062
subst 6061 5967 5986 6003 6063
refl 6058
law 6065
subst 6060 5986 5967 6064 6066
= 0 6059
addS 5986 0
law 6069
subst 6068 6058 6054 6070 6066
subst 6057 6058 6012 6067 6071
= 6051 147
+ 6045 0
+ 5877 8
= 6074 6075
+ 5911 8
+ 6077 0
+ 5919 8
= 6078 6079
all 6080
spec 32 59 378
spec 6081 0 6082
spec 6076 8 6083
refl 6049
law 6085
subst 6073 6048 6053 6084 6086
subst 6052 6054 6012 6072 6087
addS 60 8
law 6089
subst 6047 6049 6012 6088 6090
= 6042 5315
refl 6040
law 6093
subst 6092 58 60 378 6094
subst 6043 6044 6012 6091 6095
mulS 9 0
law 6097
subst 6039 6040 6012 6096 6098
intro 6099
gen 6100
mp 6015 6037 6101
gen 6102
mp 63 6010 6103
intro 6104
* 54 147
= 6106 147
imp 56 6107
all 6108
* 54 1
= 6110 1
ind 56
mul0 54
law 6113
mp 6111 6112 6114
* 54 9
= 6116 0
+ 507 54
= 6118 0
s 1558
+ 507 1
s 6121
= 6122 0
s 55
s 507
= 6125 147
refl 6124
law 6127
subst 6126 55 0 378 6128
= 6122 147
add0 55
law 6131
refl 6120
law 6133
subst 6130 1558 55 6132 6134
subst 6123 6124 147 6129 6135
addS 55 1
law 6137
subst 6119 6120 147 6136 6138
mulS 54 0
law 6140
subst 6117 757 147 6139 6141
intro 6142
gen 6143
mp 6109 6115 6144
mp 57 6105 6145
intro 6146
* 1 147
= 6148 1
imp 52 6149
all 6150
* 1 1
= 6152 1
ind 52
mul0 1
law 6155
mp 6153 6154 6156
* 1 9
= 6158 0
+ 522 1
= 6160 0
add0 51
law 6162
subst 6161 51 1 378 6163
mulS 1 0
law 6165
subst 6159 981 1 6164 6166
intro 6167
gen 6168
mp 6151 6157 6169
mp 53 6147 6170
intro 6171
= 97 28
= 96 20
imp 6173 6174
= 112 11
imp 6176 1238
all 6177
spec 43 20 378
spec 6178 8 6179
spec 6175 0 6180
= 119 0
= 5419 0
subst 6183 16 11 5001 378
subst 6182 45 11 6184 5462
mp 39 6181 6185
intro 6186
gen 6187
gen 6188
gen 6189
mp 50 6172 6190
intro 6191
+ 20 147
= 6193 5309
imp 6194 40
imp 41 6195
all 6196
= 1371 2
imp 6198 88
ind 41
subst 5802 2 0 4848 378
subst 226 1371 0 6201 5330
intro 6202
mp 6199 6200 6203
= 5414 12
inj 28 11
law 6206
+ 96 9
= 6208 0
subst 6209 5309 12 5955 378
= 0 6208
addS 20 0
law 6212
refl 6193
law 6214
subst 6211 6193 5414 6213 6215
subst 5417 6193 12 6210 6216
mp 6205 6207 6217
mp 39 378 6218
intro 6219
intro 6220
gen 6221
mp 6197 6204 6222
gen 6223
gen 6224
mp 44 6192 6225
intro 6226
+ 96 21
= 6228 0
+ 227 8
= 6230 0
+ 4863 0
+ 4864 0
+ 20 97
= 6233 6234
spec 5593 20 5594
spec 6235 0 6236
= 6230 16
spec 5430 8 5431
refl 22
law 6240
subst 6238 21 4863 6239 6241
subst 6231 6232 34 6237 6242
= 0 6230
+ 227 0
+ 96 28
= 6245 6246
= 5730 5636
all 6248
spec 26 20 378
spec 6249 8 6250
spec 6247 0 6251
subst 6244 22 23 6252 6241
subst 6229 22 34 6243 6253
gen 6254
gen 6255
gen 6256
mp 38 6227 6257
intro 6258
+ 20 16
+ 119 20
= 0 6261
spec 6249 0 6250
spec 5592 8 6263
refl 29
law 6265
subst 6262 29 6260 6264 6266
= 6228 97
refl 23
law 6269
subst 6268 11 16 5340 6270
subst 6229 6260 29 6267 6271
subst 6231 23 29 6272 6252
gen 6273
gen 6274
gen 6275
mp 33 6259 6276
intro 6277
+ 21 147
+ 20 5309
= 6279 6280
imp 24 6281
all 6282
+ 11 1
+ 8 2
= 6284 6285
ind 24
+ 21 1
= 6288 0
= 0 1371
refl 2
law 6291
subst 6290 2 0 4848 6292
refl 11
law 6294
subst 4921 0 2 6293 6295
add0 11
law 6297
subst 6289 11 6285 6296 6298
mp 6286 6287 6299
+ 227 9
= 6301 0
s 22
s 6230
= 6304 0
s 23
s 6228
= 6307 0
+ 20 12
+ 96 5903
= 6310 97
= 0 5323
subst 6312 5309 12 5955 5386
refl 6309
law 6314
subst 6311 12 5309 6313 6315
= 0 6310
addS 20 11
law 6318
subst 6317 6309 6306 6319 6315
subst 6308 6309 6280 6316 6320
= 6304 147
refl 6303
law 6323
subst 6322 22 23 378 6324
subst 6305 6306 6280 6321 6325
addS 21 0
law 6327
subst 6302 6303 6280 6326 6328
intro 6329
gen 6330
mp 6283 6300 6331
gen 6332
gen 6333
mp 27 6278 6334
intro 6335
+ 147 8
= 5309 6337
imp 17 6338
all 6339
= 2 5
ind 17
= 0 1365
refl 5
law 6344
subst 6343 5 0 4824 6345
subst 5800 0 5 6346 4848
mp 6341 6342 6347
= 5903 0
s 16
+ 9 20
= 0 6351
spec 14 0 378
spec 13 8 6353
refl 6337
law 6355
subst 6352 6337 6350 6354 6356
= 5903 147
refl 12
law 6359
subst 6358 11 16 378 6360
subst 6349 6350 6337 6357 6361
subst 5324 12 6337 6362 5955
intro 6363
gen 6364
mp 6340 6348 6365
gen 6366
mp 19 6336 6367
intro 6368
+ 9 147
s 5309
= 6370 6371
imp 13 6372
all 6373
+ 147 1
= 6375 4844
ind 13
+ 9 1
= 6378 0
subst 5276 0 2 6293 5298
add0 147
law 6381
subst 6379 147 4844 6380 6382
mp 6376 6377 6383
+ 130 9
= 6385 0
s 10
s 5325
= 6388 0
s 12
s 5903
= 6391 147
refl 6390
law 6393
subst 6392 12 5309 6313 6394
= 6388 147
refl 6387
law 6397
subst 6396 10 12 378 6398
subst 6389 6390 6371 6395 6399
addS 9 0
law 6401
subst 6386 6387 6371 6400 6402
intro 6403
gen 6404
mp 6374 6384 6405
gen 6406
mp 15 6369 6407
intro 6408
+ 1 147
= 6410 147
imp 6 6411
all 6412
ind 6
mp 531 6414 1274
+ 1 9
= 6416 0
s 5
s 1365
= 6419 147
refl 6418
law 6421
subst 6420 5 0 378 6422
addS 1 0
law 6424
subst 6417 6418 147 6423 6425
intro 6426
gen 6427
mp 6413 6415 6428
mp 7 6409 6429
intro 6430
gen 4848
mp 4 6431 6432"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((n1 + (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (n1 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((n2 + (Nat.succ 0)) + n4) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (n2 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((n1 + (Nat.succ 0)) + n4) = n0)) → (((n1 + (Nat.succ 0)) + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (n1 + (Nat.succ 0)))) → (n2 = 0))) → ((((∃ n4 : Nat, (((n2 + (Nat.succ 0)) + n4) = n0)) → (((n2 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (n2 + (Nat.succ 0)))) → (n3 = 0))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = n1)))))))) :=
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
