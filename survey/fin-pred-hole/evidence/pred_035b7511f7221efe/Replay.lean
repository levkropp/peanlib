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
  peanis_table% "v n2
z
s 1
+ 0 2
v n4
= 3 4
v n3
s 6
v n0
+ 7 8
= 9 4
bot
imp 10 11
all 12
imp 13 11
v n1
+ 15 2
= 16 6
imp 14 17
+ 4 8
= 19 6
imp 20 11
all 21
imp 22 11
= 15 6
imp 23 24
imp 25 11
imp 18 26
imp 27 11
+ 8 2
= 29 6
v n5
+ 31 8
= 32 4
imp 33 11
all 34
imp 35 11
= 15 8
imp 36 37
imp 30 38
imp 28 39
imp 5 40
all 41
all 42
all 43
all 44
all 45"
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
= 96 8
= 20 0
+ 96 20
= 184 11
imp 183 185
imp 182 186
all 187
all 188
all 189
all 190
+ 54 0
= 147 192
all 193
* 1 20
+ 195 0
= 8 196
imp 88 197
all 198
all 199
all 200
v n6
v n5
+ 202 203
= 204 20
+ 111 96
= 206 8
* 202 0
+ 208 111
* 203 0
+ 210 96
+ 209 211
+ 70 8
= 212 213
imp 207 214
imp 205 215
all 216
all 217
all 218
all 219
all 220
all 221
all 222
imp 166 83
imp 224 158
all 225
all 226
s 96
+ 228 0
= 229 111
imp 230 83
all 231
imp 232 83
+ 8 54
= 234 96
imp 233 235
= 8 96
imp 116 237
= 11 96
imp 239 83
all 240
imp 241 83
imp 242 183
imp 105 243
hyp
spec 173 8 245
spec 244 0 246
imp 178 83
spec 226 0 245
spec 225 8 249
+ 234 111
+ 251 20
s 252
+ 253 0
= 254 252
imp 255 83
all 256
imp 257 83
+ 0 54
+ 259 96
+ 260 8
spec 143 261 245
+ 20 54
+ 111 263
+ 264 9
+ 265 0
= 266 252
imp 267 83
all 268
imp 269 83
= 254 265
imp 271 83
all 272
imp 273 83
+ 263 203
+ 275 96
s 276
+ 277 0
+ 96 54
+ 203 279
+ 280 130
= 278 281
imp 282 83
all 283
imp 284 83
+ 281 0
= 286 8
imp 287 83
all 288
imp 289 83
= 278 8
imp 291 83
all 292
imp 293 83
imp 290 294
imp 285 295
+ 279 202
+ 297 111
s 298
+ 299 0
= 300 20
imp 301 83
all 302
imp 303 83
= 300 8
imp 305 83
all 306
imp 307 83
imp 92 308
imp 304 309
all 310
+ 96 234
+ 312 147
s 261
spec 109 314 245
spec 311 313 315
spec 296 261 316
+ 314 1
= 318 313
spec 272 1 245
+ 253 1
= 321 0
* 54 8
* 54 96
* 1 111
s 54
+ 325 326
+ 324 327
+ 195 328
+ 323 329
+ 55 330
= 0 265
= 265 0
+ 325 54
+ 324 334
+ 195 335
+ 323 336
+ 51 337
* 1 8
* 1 96
+ 340 334
+ 195 341
+ 339 342
+ 55 343
+ 338 344
+ 337 343
= 346 330
+ 1 54
= 348 54
* 54 20
* 54 111
* 1 203
+ 352 54
+ 351 353
+ 340 354
+ 350 355
+ 325 353
+ 340 357
+ 195 358
+ 356 359
+ 352 326
+ 351 361
+ 340 362
+ 350 363
= 360 364
+ 51 356
+ 55 359
+ 366 367
+ 55 364
= 368 369
imp 365 370
imp 349 371
* 54 203
* 1 202
+ 374 54
+ 373 375
+ 325 376
+ 324 377
+ 352 375
+ 325 379
+ 340 380
+ 378 381
= 382 8
+ 51 378
+ 55 381
+ 384 385
+ 55 8
= 386 387
imp 383 388
imp 349 389
all 390
= 348 20
* 54 202
v n7
* 1 394
+ 395 54
+ 393 396
+ 352 397
+ 351 398
+ 374 396
+ 352 400
+ 325 401
+ 399 402
= 403 8
+ 51 399
+ 55 402
+ 405 406
= 407 213
imp 404 408
imp 392 409
all 410
all 411
* 54 394
v n8
* 1 414
+ 415 54
+ 413 416
+ 374 417
+ 373 418
+ 419 96
= 420 8
+ 51 419
+ 55 96
+ 422 423
= 424 213
imp 421 425
imp 392 426
all 427
all 428
all 429
+ 51 111
+ 431 423
= 432 213
imp 207 433
imp 392 434
all 435
all 436
all 437
all 438
+ 1 203
= 440 20
+ 431 211
= 442 213
imp 207 443
imp 441 444
all 445
all 446
all 447
all 448
all 449
spec 222 1 245
spec 450 54 451
spec 439 337 452
spec 430 343 453
spec 412 54 454
spec 391 330 455
spec 372 0 456
spec 6 54 245
mp 349 457 458
+ 336 342
= 460 329
+ 54 1
= 462 54
+ 355 358
= 464 363
+ 55 355
+ 51 358
+ 466 467
+ 55 363
= 468 469
imp 465 470
imp 463 471
+ 377 380
= 473 8
+ 55 377
+ 51 380
+ 475 476
= 477 387
imp 474 478
imp 463 479
all 480
= 462 20
+ 398 401
= 483 8
+ 55 398
+ 51 401
+ 485 486
= 487 213
imp 484 488
imp 482 489
all 490
all 491
+ 418 96
= 493 8
+ 55 418
+ 51 96
+ 495 496
= 497 213
imp 494 498
imp 482 499
all 500
all 501
all 502
+ 55 111
+ 504 496
= 505 213
imp 207 506
imp 482 507
all 508
all 509
all 510
all 511
+ 54 203
= 513 20
+ 504 211
= 515 213
imp 207 516
imp 514 517
all 518
all 519
all 520
all 521
all 522
spec 222 54 245
spec 523 1 524
spec 512 336 525
spec 503 342 526
spec 492 54 527
spec 481 329 528
spec 472 8 529
spec 3 54 245
mp 463 530 531
+ 335 341
= 533 328
+ 1 1
= 535 1
+ 354 357
= 537 362
+ 51 354
+ 51 357
+ 539 540
+ 51 362
= 541 542
imp 538 543
imp 536 544
+ 376 379
= 546 8
+ 51 376
+ 51 379
+ 548 549
+ 51 8
= 550 551
imp 547 552
imp 536 553
all 554
= 535 20
+ 397 400
= 557 8
+ 51 397
+ 51 400
+ 559 560
= 561 213
imp 558 562
imp 556 563
all 564
all 565
+ 417 96
= 567 8
+ 51 417
+ 569 496
= 570 213
imp 568 571
imp 556 572
all 573
all 574
all 575
+ 431 496
= 577 213
imp 207 578
imp 556 579
all 580
all 581
all 582
all 583
spec 450 1 451
spec 584 335 585
spec 576 341 586
spec 566 1 587
spec 555 328 588
spec 545 20 589
spec 3 1 245
mp 536 590 591
+ 334 334
= 593 327
+ 353 353
= 595 361
+ 55 353
+ 51 353
+ 597 598
+ 55 361
= 599 600
imp 596 601
imp 463 602
+ 375 375
= 604 8
+ 55 375
+ 51 375
+ 606 607
= 608 387
imp 605 609
imp 463 610
all 611
+ 396 396
= 613 8
+ 55 396
+ 51 396
+ 615 616
= 617 213
imp 614 618
imp 482 619
all 620
all 621
+ 416 96
= 623 8
+ 55 416
+ 625 496
= 626 213
imp 624 627
imp 482 628
all 629
all 630
all 631
spec 512 334 525
spec 632 334 633
spec 622 54 634
spec 612 327 635
spec 603 96 636
mp 463 637 531
+ 54 54
= 639 326
+ 51 54
+ 641 641
+ 51 326
= 642 643
imp 640 644
imp 536 645
= 639 8
= 642 551
imp 647 648
imp 536 649
all 650
= 642 213
imp 647 652
imp 556 653
all 654
all 655
+ 54 96
= 657 8
+ 641 496
= 659 213
imp 658 660
imp 556 661
all 662
all 663
all 664
spec 584 54 585
spec 665 54 666
spec 656 1 667
spec 651 326 668
spec 646 111 669
mp 536 670 591
= 639 0
s 462
= 673 147
refl 673
law 675
subst 674 462 54 531 676
addS 54 1
law 678
subst 672 673 326 677 679
mp 640 671 680
mp 594 638 681
mp 534 592 682
mp 461 532 683
mp 347 459 684
= 147 344
= 312 338
+ 339 356
= 264 688
= 9 0
+ 688 0
= 265 691
imp 690 692
imp 689 693
= 280 8
= 130 0
= 281 11
imp 696 697
imp 695 698
all 699
+ 111 54
+ 202 701
= 702 8
+ 702 20
= 704 11
imp 183 705
imp 703 706
all 707
all 708
spec 190 312 245
spec 709 147 710
spec 700 338 711
spec 694 344 712
= 264 0
+ 325 1
+ 324 715
+ 195 716
+ 339 717
+ 51 718
+ 323 342
+ 51 720
+ 719 721
+ 718 720
= 723 337
+ 352 1
+ 351 725
+ 340 726
+ 195 727
+ 350 358
+ 728 729
= 730 356
+ 51 728
+ 51 729
+ 732 733
= 734 366
imp 731 735
imp 536 736
+ 374 1
+ 373 738
+ 325 739
+ 340 740
+ 324 380
+ 741 742
= 743 8
+ 51 741
+ 51 742
+ 745 746
= 747 551
imp 744 748
imp 536 749
all 750
+ 395 1
+ 393 752
+ 352 753
+ 325 754
+ 351 401
+ 755 756
= 757 8
+ 51 755
+ 51 756
+ 759 760
= 761 213
imp 758 762
imp 556 763
all 764
all 765
+ 415 1
+ 413 767
+ 374 768
+ 352 769
+ 770 96
= 771 8
+ 51 770
+ 773 496
= 774 213
imp 772 775
imp 556 776
all 777
all 778
all 779
spec 584 718 585
spec 780 720 781
spec 766 1 782
spec 751 337 783
spec 737 0 784
mp 536 785 591
+ 717 342
= 787 336
+ 727 358
= 789 355
+ 51 727
+ 55 358
+ 791 792
= 793 466
imp 790 794
imp 349 795
+ 740 380
= 797 8
+ 51 740
+ 55 380
+ 799 800
= 801 387
imp 798 802
imp 349 803
all 804
+ 754 401
= 806 8
+ 51 754
+ 55 401
+ 808 809
= 810 213
imp 807 811
imp 392 812
all 813
all 814
+ 769 96
= 816 8
+ 51 769
+ 818 423
= 819 213
imp 817 820
imp 392 821
all 822
all 823
all 824
spec 439 717 452
spec 825 342 826
spec 815 54 827
spec 805 336 828
spec 796 8 829
mp 349 830 458
+ 716 341
= 832 335
+ 726 357
= 834 354
+ 51 726
+ 836 540
= 837 539
imp 835 838
imp 536 839
+ 739 379
= 841 8
+ 51 739
+ 843 549
= 844 551
imp 842 845
imp 536 846
all 847
+ 753 400
= 849 8
+ 51 753
+ 851 560
= 852 213
imp 850 853
imp 556 854
all 855
all 856
+ 768 96
= 858 8
+ 51 768
+ 860 496
= 861 213
imp 859 862
imp 556 863
all 864
all 865
all 866
spec 584 716 585
spec 867 341 868
spec 857 1 869
spec 848 335 870
spec 840 20 871
mp 536 872 591
+ 715 334
= 874 334
+ 725 353
= 876 353
+ 55 725
+ 878 598
= 879 597
imp 877 880
imp 463 881
+ 738 375
= 883 8
+ 55 738
+ 885 607
= 886 387
imp 884 887
imp 463 888
all 889
+ 752 396
= 891 8
+ 55 752
+ 893 616
= 894 213
imp 892 895
imp 482 896
all 897
all 898
+ 767 96
= 900 8
+ 55 767
+ 902 496
= 903 213
imp 901 904
imp 482 905
all 906
all 907
all 908
spec 512 715 525
spec 909 334 910
spec 899 54 911
spec 890 334 912
spec 882 96 913
mp 463 914 531
+ 51 1
+ 916 641
= 917 641
imp 349 918
imp 536 919
= 348 8
= 917 551
imp 921 922
imp 536 923
all 924
= 917 213
imp 921 926
imp 556 927
all 928
all 929
+ 1 96
= 931 8
+ 916 496
= 933 213
imp 932 934
imp 556 935
all 936
all 937
all 938
spec 584 1 585
spec 939 54 940
spec 930 1 941
spec 925 54 942
spec 920 111 943
mp 536 944 591
mp 349 945 458
mp 875 915 946
mp 833 873 947
mp 788 831 948
mp 724 786 949
= 234 721
= 96 719
+ 339 728
= 111 953
= 263 0
+ 953 0
= 264 956
imp 955 957
imp 954 958
= 203 8
= 279 0
= 280 11
imp 961 962
imp 960 963
all 964
= 202 8
+ 202 20
= 967 11
imp 183 968
imp 966 969
all 970
all 971
spec 190 96 245
spec 972 234 973
spec 965 719 974
spec 959 721 975
= 0 953
= 953 0
spec 6 96 245
+ 1 718
+ 1 728
= 981 5
= 728 0
+ 1 717
+ 1 727
= 985 5
= 727 0
+ 1 716
+ 1 726
= 989 5
= 726 0
+ 96 1
add0 96
law 993
+ 96 715
+ 111 725
= 996 112
= 725 0
add0 1
law 999
= 725 2
spec 52 111 245
refl 715
law 1003
subst 1001 325 1 1002 1004
subst 998 535 1 1000 1005
refl 995
law 1007
subst 997 715 1 1006 1008
+ 0 725
= 726 1010
spec 56 96 245
refl 716
law 1013
subst 1011 324 96 1012 1014
subst 991 995 992 1009 1015
subst 991 992 96 994 1016
refl 988
law 1018
subst 990 716 96 1017 1019
+ 0 726
= 727 1021
spec 52 20 245
refl 717
law 1024
subst 1022 195 1 1023 1025
subst 987 988 931 1020 1026
subst 987 931 96 979 1027
refl 984
law 1029
subst 986 717 96 1028 1030
+ 0 727
= 728 1032
spec 52 8 245
refl 718
law 1035
subst 1033 339 1 1034 1036
subst 983 984 931 1031 1037
subst 983 931 96 979 1038
refl 980
law 1040
subst 982 718 96 1039 1041
+ 0 728
= 953 1043
spec 52 0 245
refl 719
law 1046
subst 1044 51 1 1045 1047
subst 978 980 931 1042 1048
subst 978 931 96 979 1049
subst 977 719 96 1050 1047
mp 952 976 1051
+ 340 715
+ 195 1053
+ 323 1054
+ 51 1055
+ 51 343
+ 1056 1057
+ 1055 343
= 1059 720
+ 325 725
+ 340 1061
+ 350 1062
+ 1063 359
= 1064 729
+ 51 1063
+ 51 359
+ 1066 1067
= 1068 733
imp 1065 1069
imp 536 1070
+ 352 738
+ 325 1072
+ 324 1073
+ 1074 381
= 1075 8
+ 51 1074
+ 51 381
+ 1077 1078
= 1079 551
imp 1076 1080
imp 536 1081
all 1082
+ 374 752
+ 352 1084
+ 351 1085
+ 1086 402
= 1087 8
+ 51 1086
+ 51 402
+ 1089 1090
= 1091 213
imp 1088 1092
imp 556 1093
all 1094
all 1095
+ 395 767
+ 374 1097
+ 373 1098
+ 1099 96
= 1100 8
+ 51 1099
+ 1102 496
= 1103 213
imp 1101 1104
imp 556 1105
all 1106
all 1107
all 1108
spec 584 1055 585
spec 1109 343 1110
spec 1096 1 1111
spec 1083 720 1112
spec 1071 0 1113
mp 536 1114 591
+ 1054 342
= 1116 342
+ 1062 358
= 1118 358
+ 55 1062
+ 1120 467
= 1121 792
imp 1119 1122
imp 463 1123
+ 1073 380
= 1125 8
+ 55 1073
+ 1127 476
= 1128 387
imp 1126 1129
imp 463 1130
all 1131
+ 1085 401
= 1133 8
+ 55 1085
+ 1135 486
= 1136 213
imp 1134 1137
imp 482 1138
all 1139
all 1140
+ 1098 96
= 1142 8
+ 55 1098
+ 1144 496
= 1145 213
imp 1143 1146
imp 482 1147
all 1148
all 1149
all 1150
spec 512 1054 525
spec 1151 342 1152
spec 1141 54 1153
spec 1132 342 1154
spec 1124 8 1155
mp 463 1156 531
+ 1053 341
= 1158 341
+ 1061 357
= 1160 357
+ 51 1061
+ 1162 540
= 1163 540
imp 1161 1164
imp 536 1165
+ 1072 379
= 1167 8
+ 51 1072
+ 1169 549
= 1170 551
imp 1168 1171
imp 536 1172
all 1173
+ 1084 400
= 1175 8
+ 51 1084
+ 1177 560
= 1178 213
imp 1176 1179
imp 556 1180
all 1181
all 1182
+ 1097 96
= 1184 8
+ 51 1097
+ 1186 496
= 1187 213
imp 1185 1188
imp 556 1189
all 1190
all 1191
all 1192
spec 584 1053 585
spec 1193 341 1194
spec 1183 1 1195
spec 1174 341 1196
spec 1166 20 1197
mp 536 1198 591
+ 51 725
+ 1200 598
= 1201 598
imp 877 1202
imp 536 1203
+ 51 738
+ 1205 607
= 1206 551
imp 884 1207
imp 536 1208
all 1209
+ 51 752
+ 1211 616
= 1212 213
imp 892 1213
imp 556 1214
all 1215
all 1216
+ 51 767
+ 1218 496
= 1219 213
imp 901 1220
imp 556 1221
all 1222
all 1223
all 1224
spec 584 715 585
spec 1225 334 1226
spec 1217 1 1227
spec 1210 334 1228
spec 1204 96 1229
mp 536 1230 591
mp 875 1231 946
mp 1159 1199 1232
mp 1117 1157 1233
mp 1060 1115 1234
= 54 1057
= 8 1056
+ 339 1063
= 20 1238
= 54 0
+ 1238 0
= 263 1241
imp 1240 1242
imp 1239 1243
= 279 11
imp 1240 1245
imp 182 1246
all 1247
= 111 8
= 117 11
imp 183 1250
imp 1249 1251
all 1252
all 1253
spec 190 8 245
spec 1254 54 1255
spec 1248 1056 1256
spec 1244 1057 1257
= 0 1238
= 1238 0
+ 1 8
spec 6 8 245
+ 1 1055
+ 1 1063
= 1264 5
= 1063 0
+ 8 1
add0 8
law 1268
+ 8 1054
+ 20 1062
= 1271 28
= 1062 0
+ 1 1053
+ 1 1061
= 1275 5
= 1061 0
+ 1 715
+ 1 725
= 1279 5
refl 1278
law 1281
subst 1280 715 1 1006 1282
= 1061 1010
spec 52 96 245
refl 1053
law 1286
subst 1284 340 1 1285 1287
subst 1277 1278 535 1283 1288
subst 1277 535 1 1000 1289
refl 1274
law 1291
subst 1276 1053 1 1290 1292
+ 0 1061
= 1062 1294
refl 1054
law 1296
subst 1295 195 1 1023 1297
subst 1273 1274 535 1293 1298
subst 1273 535 1 1000 1299
refl 1270
law 1301
subst 1272 1054 1 1300 1302
+ 0 1062
= 1063 1304
spec 56 8 245
refl 1055
law 1307
subst 1305 323 8 1306 1308
subst 1266 1270 1267 1303 1309
subst 1266 1267 8 1269 1310
refl 1263
law 1312
subst 1265 1055 8 1311 1313
+ 0 1063
= 1238 1315
refl 1056
law 1317
subst 1316 51 1 1045 1318
subst 1260 1263 1261 1314 1319
subst 1260 1261 8 1262 1320
subst 1259 1056 8 1321 1318
mp 1237 1258 1322
= 54 343
+ 339 0
= 54 1325
imp 1240 1326
spec 200 0 245
spec 199 54 1328
spec 1327 343 1329
= 54 342
= 54 196
imp 1240 1332
+ 340 0
= 8 1334
imp 88 1335
all 1336
spec 200 8 245
spec 1337 54 1338
spec 1333 342 1339
= 54 341
= 54 1334
imp 1240 1342
+ 325 0
= 8 1344
imp 88 1345
all 1346
spec 200 20 245
spec 1347 54 1348
spec 1343 341 1349
= 54 334
= 54 1344
imp 1240 1352
+ 352 0
= 8 1354
imp 88 1355
all 1356
spec 200 96 245
spec 1357 54 1358
spec 1353 334 1359
= 54 54
= 54 1354
imp 1240 1362
+ 374 0
= 8 1364
imp 88 1365
all 1366
spec 200 111 245
spec 1367 54 1368
spec 1363 54 1369
refl 54
law 1371
mp 1361 1370 1372
mp 1351 1360 1373
mp 1341 1350 1374
mp 1331 1340 1375
mp 1324 1330 1376
mp 1236 1323 1377
subst 955 1058 721 1235 1378
mp 951 1052 1379
subst 714 722 338 950 1380
mp 687 713 1381
+ 54 8
= 1383 0
+ 339 1054
+ 55 1385
+ 1057 1386
+ 343 1385
= 1388 343
+ 195 1062
+ 359 1390
= 1391 359
+ 55 1390
+ 1067 1393
= 1394 367
imp 1392 1395
imp 349 1396
+ 340 1073
+ 381 1398
= 1399 8
+ 55 1398
+ 1078 1401
= 1402 387
imp 1400 1403
imp 349 1404
all 1405
+ 325 1085
+ 402 1407
= 1408 8
+ 55 1407
+ 1090 1410
= 1411 213
imp 1409 1412
imp 392 1413
all 1414
all 1415
+ 395 416
+ 374 1417
+ 352 1418
+ 1419 96
= 1420 8
+ 51 1419
+ 1422 423
= 1423 213
imp 1421 1424
imp 392 1425
all 1426
all 1427
all 1428
spec 439 343 452
spec 1429 1385 1430
spec 1416 54 1431
spec 1406 343 1432
spec 1397 0 1433
mp 349 1434 458
+ 342 1054
= 1436 342
+ 358 1062
= 1438 358
+ 51 1062
+ 467 1440
= 1441 467
imp 1439 1442
imp 536 1443
+ 380 1073
= 1445 8
+ 51 1073
+ 476 1447
= 1448 551
imp 1446 1449
imp 536 1450
all 1451
+ 401 1085
= 1453 8
+ 51 1085
+ 486 1455
= 1456 213
imp 1454 1457
imp 556 1458
all 1459
all 1460
+ 1418 96
= 1462 8
+ 51 1418
+ 1464 496
= 1465 213
imp 1463 1466
imp 556 1467
all 1468
all 1469
all 1470
spec 584 342 585
spec 1471 1054 1472
spec 1461 1 1473
spec 1452 342 1474
spec 1444 8 1475
mp 536 1476 591
+ 341 1053
= 1478 341
+ 357 1061
= 1480 357
+ 540 1162
= 1482 540
imp 1481 1483
imp 536 1484
+ 379 1072
= 1486 8
+ 549 1169
= 1488 551
imp 1487 1489
imp 536 1490
all 1491
+ 400 1084
= 1493 8
+ 560 1177
= 1495 213
imp 1494 1496
imp 556 1497
all 1498
all 1499
+ 1417 96
= 1501 8
+ 51 1417
+ 1503 496
= 1504 213
imp 1502 1505
imp 556 1506
all 1507
all 1508
all 1509
spec 584 341 585
spec 1510 1053 1511
spec 1500 1 1512
spec 1492 341 1513
spec 1485 20 1514
mp 536 1515 591
+ 334 715
= 1517 334
+ 353 725
= 1519 353
+ 598 1200
= 1521 598
imp 1520 1522
imp 536 1523
+ 375 738
= 1525 8
+ 607 1205
= 1527 551
imp 1526 1528
imp 536 1529
all 1530
+ 396 752
= 1532 8
+ 616 1211
= 1534 213
imp 1533 1535
imp 556 1536
all 1537
all 1538
+ 51 416
+ 1540 496
= 1541 213
imp 624 1542
imp 556 1543
all 1544
all 1545
all 1546
spec 584 334 585
spec 1547 715 1548
spec 1539 1 1549
spec 1531 334 1550
spec 1524 96 1551
mp 536 1552 591
+ 641 916
= 1554 641
imp 463 1555
imp 536 1556
= 462 8
= 1554 551
imp 1558 1559
imp 536 1560
all 1561
= 1554 213
imp 1558 1563
imp 556 1564
all 1565
all 1566
spec 665 1 666
spec 1567 1 1568
spec 1562 54 1569
spec 1557 111 1570
mp 536 1571 591
mp 463 1572 531
mp 1518 1553 1573
mp 1479 1516 1574
mp 1437 1477 1575
mp 1389 1435 1576
= 0 1386
+ 339 359
= 54 1579
+ 1579 0
= 1383 1581
imp 88 1582
imp 1580 1583
= 54 8
+ 54 20
= 1586 11
imp 183 1587
imp 1585 1588
all 1589
all 1590
spec 190 54 245
spec 1591 0 1592
spec 1590 1057 1593
spec 1584 1386 1594
mp 1236 1595 1377
+ 323 1390
= 0 1597
= 1597 0
add0 0
law 1600
+ 0 1385
+ 8 1390
= 1603 11
= 1390 0
+ 1 1054
+ 1 1062
= 1607 5
refl 1606
law 1609
subst 1608 1054 1 1300 1610
= 1390 1304
refl 1385
law 1613
subst 1612 339 1 1034 1614
subst 1605 1606 535 1611 1615
subst 1605 535 1 1000 1616
refl 1602
law 1618
subst 1604 1385 1 1617 1619
+ 0 1390
= 1597 1621
spec 56 0 245
refl 1386
law 1624
subst 1622 55 0 1623 1625
subst 1599 1602 2 1620 1626
subst 1599 2 0 1601 1627
subst 1598 1386 0 1628 1625
mp 1578 1596 1629
subst 1384 1387 344 1577 1630
spec 193 0 245
subst 690 192 344 1631 1632
mp 686 1382 1633
subst 333 345 331 685 1634
refl 313
law 1636
subst 332 313 331 1635 1637
+ 51 1385
+ 331 1639
+ 330 1385
= 1641 330
+ 364 1390
= 1643 364
+ 51 1390
+ 369 1645
= 1646 369
imp 1644 1647
imp 463 1648
+ 374 326
+ 373 1650
+ 325 1651
+ 324 1652
+ 1653 1398
= 1654 8
+ 55 1653
+ 51 1398
+ 1656 1657
= 1658 387
imp 1655 1659
imp 463 1660
all 1661
+ 395 326
+ 393 1663
+ 352 1664
+ 351 1665
+ 1666 1407
= 1667 8
+ 55 1666
+ 51 1407
+ 1669 1670
= 1671 213
imp 1668 1672
imp 482 1673
all 1674
all 1675
+ 415 326
+ 413 1677
+ 374 1678
+ 373 1679
+ 1680 96
= 1681 8
+ 55 1680
+ 1683 496
= 1684 213
imp 1682 1685
imp 482 1686
all 1687
all 1688
all 1689
spec 512 330 525
spec 1690 1385 1691
spec 1676 54 1692
spec 1662 330 1693
spec 1649 0 1694
mp 463 1695 531
+ 329 1054
= 1697 329
+ 363 1062
= 1699 363
+ 469 1440
= 1701 469
imp 1700 1702
imp 463 1703
+ 1652 1073
= 1705 8
+ 55 1652
+ 1707 1447
= 1708 387
imp 1706 1709
imp 463 1710
all 1711
+ 1665 1085
= 1713 8
+ 55 1665
+ 1715 1455
= 1716 213
imp 1714 1717
imp 482 1718
all 1719
all 1720
+ 1679 96
= 1722 8
+ 55 1679
+ 1724 496
= 1725 213
imp 1723 1726
imp 482 1727
all 1728
all 1729
all 1730
spec 512 329 525
spec 1731 1054 1732
spec 1721 54 1733
spec 1712 329 1734
spec 1704 8 1735
mp 463 1736 531
+ 328 1053
= 1738 328
+ 362 1061
= 1740 362
+ 542 1162
= 1742 542
imp 1741 1743
imp 536 1744
+ 1651 1072
= 1746 8
+ 51 1651
+ 1748 1169
= 1749 551
imp 1747 1750
imp 536 1751
all 1752
+ 1664 1084
= 1754 8
+ 51 1664
+ 1756 1177
= 1757 213
imp 1755 1758
imp 556 1759
all 1760
all 1761
+ 1678 96
= 1763 8
+ 51 1678
+ 1765 496
= 1766 213
imp 1764 1767
imp 556 1768
all 1769
all 1770
all 1771
spec 584 328 585
spec 1772 1053 1773
spec 1762 1 1774
spec 1753 328 1775
spec 1745 20 1776
mp 536 1777 591
+ 327 715
= 1779 327
+ 361 725
= 1781 361
+ 600 1200
= 1783 600
imp 1782 1784
imp 463 1785
+ 1650 738
= 1787 8
+ 55 1650
+ 1789 1205
= 1790 387
imp 1788 1791
imp 463 1792
all 1793
+ 1663 752
= 1795 8
+ 55 1663
+ 1797 1211
= 1798 213
imp 1796 1799
imp 482 1800
all 1801
all 1802
+ 1677 96
= 1804 8
+ 55 1677
+ 1806 496
= 1807 213
imp 1805 1808
imp 482 1809
all 1810
all 1811
all 1812
spec 512 327 525
spec 1813 715 1814
spec 1803 54 1815
spec 1794 327 1816
spec 1786 96 1817
mp 463 1818 531
+ 326 1
= 1820 326
+ 643 916
= 1822 643
imp 1821 1823
imp 536 1824
= 1820 8
= 1822 551
imp 1826 1827
imp 536 1828
all 1829
= 1822 213
imp 1826 1831
imp 556 1832
all 1833
all 1834
+ 326 96
= 1836 8
+ 643 496
= 1838 213
imp 1837 1839
imp 556 1840
all 1841
all 1842
all 1843
spec 584 326 585
spec 1844 1 1845
spec 1835 1 1846
spec 1830 326 1847
spec 1825 111 1848
mp 536 1849 591
spec 3 326 245
mp 1821 1850 1851
mp 1780 1819 1852
mp 1739 1778 1853
mp 1698 1737 1854
mp 1642 1696 1855
= 1 1639
= 314 331
+ 323 364
= 253 1859
= 1 0
+ 1859 0
= 321 1862
imp 1861 1863
imp 1860 1864
= 277 8
+ 277 1
= 1867 11
imp 1861 1868
imp 1866 1869
all 1870
= 299 8
+ 299 20
= 1873 11
imp 183 1874
imp 1872 1875
all 1876
all 1877
spec 190 314 245
spec 1878 1 1879
spec 1871 331 1880
spec 1865 1639 1881
= 253 0
+ 54 261
+ 54 252
= 1885 0
+ 55 337
+ 1057 1887
+ 343 337
= 1889 330
+ 359 356
= 1891 364
+ 55 356
+ 1067 1893
= 1894 369
imp 1892 1895
imp 349 1896
+ 381 378
= 1898 8
+ 55 378
+ 1078 1900
= 1901 387
imp 1899 1902
imp 349 1903
all 1904
+ 402 399
= 1906 8
+ 55 399
+ 1090 1908
= 1909 213
imp 1907 1910
imp 392 1911
all 1912
all 1913
spec 1429 337 1430
spec 1914 54 1915
spec 1905 330 1916
spec 1897 0 1917
mp 349 1918 458
+ 342 336
= 1920 329
+ 358 355
= 1922 363
+ 467 466
= 1924 469
imp 1923 1925
imp 349 1926
+ 380 377
= 1928 8
+ 476 475
= 1930 387
imp 1929 1931
imp 349 1932
all 1933
+ 401 398
= 1935 8
+ 486 485
= 1937 213
imp 1936 1938
imp 392 1939
all 1940
all 1941
+ 1464 423
= 1943 213
imp 1463 1944
imp 392 1945
all 1946
all 1947
all 1948
spec 439 342 452
spec 1949 336 1950
spec 1942 54 1951
spec 1934 329 1952
spec 1927 8 1953
mp 349 1954 458
+ 341 335
= 1956 328
+ 357 354
= 1958 362
+ 540 539
= 1960 542
imp 1959 1961
imp 536 1962
+ 379 376
= 1964 8
+ 549 548
= 1966 551
imp 1965 1967
imp 536 1968
all 1969
+ 400 397
= 1971 8
+ 560 559
= 1973 213
imp 1972 1974
imp 556 1975
all 1976
all 1977
spec 1510 335 1511
spec 1978 1 1979
spec 1970 328 1980
spec 1963 20 1981
mp 536 1982 591
+ 598 597
= 1984 600
imp 596 1985
imp 349 1986
+ 607 606
= 1988 387
imp 605 1989
imp 349 1990
all 1991
+ 616 615
= 1993 213
imp 614 1994
imp 392 1995
all 1996
all 1997
+ 1540 423
= 1999 213
imp 624 2000
imp 392 2001
all 2002
all 2003
all 2004
spec 439 334 452
spec 2005 334 2006
spec 1998 54 2007
spec 1992 327 2008
spec 1987 96 2009
mp 349 2010 458
mp 594 2011 681
mp 1957 1983 2012
mp 1921 1955 2013
mp 1890 1919 2014
= 261 1887
= 252 0
= 1885 1581
imp 2017 2018
imp 1580 2019
= 276 0
+ 54 276
= 2022 11
imp 2021 2023
imp 1585 2024
all 2025
spec 1591 261 1592
spec 2026 1057 2027
spec 2020 1887 2028
mp 1236 2029 1377
+ 339 336
+ 55 2031
+ 2032 1056
+ 2031 1055
= 2034 337
+ 195 355
+ 2036 1063
= 2037 356
+ 55 2036
+ 2039 1066
= 2040 1893
imp 2038 2041
imp 463 2042
+ 340 377
+ 2044 1074
= 2045 8
+ 55 2044
+ 2047 1077
= 2048 387
imp 2046 2049
imp 463 2050
all 2051
+ 325 398
+ 2053 1086
= 2054 8
+ 55 2053
+ 2056 1089
= 2057 213
imp 2055 2058
imp 482 2059
all 2060
all 2061
+ 352 418
+ 2063 96
= 2064 8
+ 55 2063
+ 2066 496
= 2067 213
imp 2065 2068
imp 482 2069
all 2070
all 2071
all 2072
spec 512 2031 525
spec 2073 1055 2074
spec 2062 54 2075
spec 2052 337 2076
spec 2043 0 2077
mp 463 2078 531
+ 336 1054
= 2080 336
+ 355 1062
= 2082 355
+ 51 355
+ 2084 1120
= 2085 466
imp 2083 2086
imp 349 2087
+ 377 1073
= 2089 8
+ 51 377
+ 2091 1127
= 2092 387
imp 2090 2093
imp 349 2094
all 2095
+ 398 1085
= 2097 8
+ 51 398
+ 2099 1135
= 2100 213
imp 2098 2101
imp 392 2102
all 2103
all 2104
+ 51 418
+ 2106 423
= 2107 213
imp 494 2108
imp 392 2109
all 2110
all 2111
all 2112
spec 439 336 452
spec 2113 1054 2114
spec 2105 54 2115
spec 2096 336 2116
spec 2088 8 2117
mp 349 2118 458
+ 335 1053
= 2120 335
+ 354 1061
= 2122 354
+ 539 1162
= 2124 539
imp 2123 2125
imp 536 2126
+ 376 1072
= 2128 8
+ 548 1169
= 2130 551
imp 2129 2131
imp 536 2132
all 2133
+ 397 1084
= 2135 8
+ 559 1177
= 2137 213
imp 2136 2138
imp 556 2139
all 2140
all 2141
spec 576 1053 586
spec 2142 1 2143
spec 2134 335 2144
spec 2127 20 2145
mp 536 2146 591
+ 597 1200
= 2148 597
imp 1520 2149
imp 463 2150
+ 606 1205
= 2152 387
imp 1526 2153
imp 463 2154
all 2155
+ 615 1211
= 2157 213
imp 1533 2158
imp 482 2159
all 2160
all 2161
spec 632 715 633
spec 2162 54 2163
spec 2156 334 2164
spec 2151 96 2165
mp 463 2166 531
mp 1518 2167 1573
mp 2121 2147 2168
mp 2081 2119 2169
mp 2035 2079 2170
= 260 2032
+ 323 2036
= 251 2173
+ 2173 0
= 252 2175
imp 183 2176
imp 2174 2177
= 275 8
= 96 0
= 276 11
imp 2180 2181
imp 2179 2182
all 2183
= 297 8
+ 297 20
= 2186 11
imp 183 2187
imp 2185 2188
all 2189
all 2190
spec 190 260 245
spec 2191 8 2192
spec 2184 2032 2193
spec 2178 1056 2194
= 251 0
+ 344 719
+ 343 718
= 2198 2031
+ 359 728
= 2200 2036
+ 367 732
= 2202 2039
imp 2201 2203
imp 463 2204
+ 381 741
= 2206 8
+ 385 745
= 2208 387
imp 2207 2209
imp 463 2210
all 2211
+ 402 755
= 2213 8
+ 406 759
= 2215 213
imp 2214 2216
imp 482 2217
all 2218
all 2219
+ 55 1419
+ 2221 496
= 2222 213
imp 1421 2223
imp 482 2224
all 2225
all 2226
all 2227
spec 512 343 525
spec 2228 718 2229
spec 2220 54 2230
spec 2212 2031 2231
spec 2205 0 2232
mp 463 2233 531
+ 342 717
= 2235 336
+ 358 727
= 2237 355
+ 467 791
= 2239 2084
imp 2238 2240
imp 536 2241
+ 380 740
= 2243 8
+ 476 799
= 2245 551
imp 2244 2246
imp 536 2247
all 2248
+ 401 754
= 2250 8
+ 486 808
= 2252 213
imp 2251 2253
imp 556 2254
all 2255
all 2256
spec 1471 717 1472
spec 2257 1 2258
spec 2249 336 2259
spec 2242 8 2260
mp 536 2261 591
+ 341 716
= 2263 335
+ 357 726
= 2265 354
+ 540 836
= 2267 539
imp 2266 2268
imp 536 2269
+ 379 739
= 2271 8
+ 549 843
= 2273 551
imp 2272 2274
imp 536 2275
all 2276
+ 400 753
= 2278 8
+ 560 851
= 2280 213
imp 2279 2281
imp 556 2282
all 2283
all 2284
spec 1510 716 1511
spec 2285 1 2286
spec 2277 335 2287
spec 2270 20 2288
mp 536 2289 591
+ 598 878
= 2291 597
imp 1520 2292
imp 349 2293
+ 607 885
= 2295 387
imp 1526 2296
imp 349 2297
all 2298
+ 616 893
= 2300 213
imp 1533 2301
imp 392 2302
all 2303
all 2304
spec 2005 715 2006
spec 2305 54 2306
spec 2299 334 2307
spec 2294 96 2308
mp 349 2309 458
mp 1518 2310 1573
mp 2264 2290 2311
mp 2236 2262 2312
mp 2199 2234 2313
= 259 344
+ 323 359
= 234 2316
= 111 0
+ 2316 0
= 251 2319
imp 2318 2320
imp 2317 2321
= 263 8
= 203 0
= 275 11
imp 2324 2325
imp 2323 2326
all 2327
= 279 8
+ 279 20
= 2330 11
imp 183 2331
imp 2329 2332
all 2333
all 2334
spec 190 259 245
spec 2335 96 2336
spec 2328 344 2337
spec 2322 719 2338
= 234 0
+ 1386 1057
+ 1385 343
= 2342 343
+ 1390 359
= 2344 359
+ 1393 1067
= 2346 367
imp 2345 2347
imp 463 2348
+ 1398 381
= 2350 8
+ 1401 1078
= 2352 387
imp 2351 2353
imp 463 2354
all 2355
+ 1407 402
= 2357 8
+ 1410 1090
= 2359 213
imp 2358 2360
imp 482 2361
all 2362
all 2363
+ 352 1098
+ 2365 96
= 2366 8
+ 55 2365
+ 2368 496
= 2369 213
imp 2367 2370
imp 482 2371
all 2372
all 2373
all 2374
spec 512 1385 525
spec 2375 343 2376
spec 2364 54 2377
spec 2356 343 2378
spec 2349 0 2379
mp 463 2380 531
+ 1440 467
= 2382 467
imp 1119 2383
imp 536 2384
+ 1447 476
= 2386 551
imp 1126 2387
imp 536 2388
all 2389
+ 1455 486
= 2391 213
imp 1134 2392
imp 556 2393
all 2394
all 2395
+ 51 1098
+ 2397 496
= 2398 213
imp 1143 2399
imp 556 2400
all 2401
all 2402
all 2403
spec 584 1054 585
spec 2404 342 2405
spec 2396 1 2406
spec 2390 342 2407
spec 2385 8 2408
mp 536 2409 591
mp 1117 2410 1233
mp 2343 2381 2411
= 8 1597
+ 1597 0
= 234 2414
imp 1240 2415
imp 2413 2416
= 263 11
imp 1240 2418
imp 40 2419
all 2420
spec 190 0 245
spec 189 54 2422
spec 2421 1386 2423
spec 2417 1057 2424
mp 1578 2425 1629
mp 1236 2426 1377
subst 2340 2341 344 2412 2427
mp 2315 2339 2428
mp 952 2429 1051
subst 2196 2197 2032 2314 2430
mp 2172 2195 2431
mp 1237 2432 1322
subst 2017 2033 1887 2171 2433
mp 2016 2030 2434
subst 1886 1888 331 2015 2435
spec 193 261 245
subst 1883 1884 331 2436 2437
mp 1858 1882 2438
= 1 1385
= 1 1325
imp 1861 2441
spec 199 1 1328
spec 2442 1385 2443
= 1 1054
= 1 196
imp 1861 2446
spec 1337 1 1338
spec 2447 1054 2448
= 1 1053
= 1 1334
imp 1861 2451
spec 1347 1 1348
spec 2452 1053 2453
= 1 715
= 1 1344
imp 1861 2456
spec 1357 1 1358
spec 2457 715 2458
= 1 1
= 1 1354
imp 1861 2461
spec 1367 1 1368
spec 2462 1 2463
refl 1
law 2465
mp 2460 2464 2466
mp 2455 2459 2467
mp 2450 2454 2468
mp 2445 2449 2469
mp 2440 2444 2470
mp 1857 2439 2471
subst 322 1640 331 1856 2472
subst 322 331 313 1638 2473
mp 319 320 2474
intro 2475
mp 274 317 2476
+ 264 0
= 2478 251
imp 2479 83
all 2480
imp 2481 83
+ 280 0
= 2483 275
imp 2484 83
all 2485
imp 2486 83
+ 275 8
= 286 2488
imp 2489 83
all 2490
imp 2491 83
imp 166 2492
imp 2487 2493
+ 702 0
= 2495 297
imp 2496 83
all 2497
imp 2498 83
+ 704 0
+ 297 8
= 2500 2501
imp 2502 83
all 2503
imp 2504 83
imp 92 2505
imp 2499 2506
all 2507
+ 203 54
+ 394 2509
+ 2510 0
= 2511 96
imp 2512 83
all 2513
imp 2514 83
+ 2510 20
+ 2516 0
= 2517 119
imp 2518 83
all 2519
imp 2520 83
imp 92 2521
imp 2515 2522
all 2523
all 2524
spec 128 312 245
spec 2525 260 2526
spec 2508 147 2527
spec 2494 8 2528
+ 263 0
= 2530 111
imp 2531 83
all 2532
imp 2533 83
= 112 234
imp 2535 83
all 2536
imp 2537 83
+ 203 0
= 2539 263
imp 2540 83
all 2541
imp 2542 83
+ 279 0
= 2544 8
imp 2545 83
all 2546
imp 2547 83
+ 263 8
= 2483 2549
imp 2550 83
all 2551
imp 2552 83
imp 2548 2553
imp 2543 2554
+ 202 0
= 2556 279
imp 2557 83
all 2558
imp 2559 83
+ 967 0
+ 279 8
= 2561 2562
imp 2563 83
all 2564
imp 2565 83
imp 92 2566
imp 2560 2567
all 2568
+ 394 0
= 2570 96
imp 2571 83
all 2572
imp 2573 83
+ 394 20
+ 2575 0
= 2576 119
imp 2577 83
all 2578
imp 2579 83
imp 92 2580
imp 2574 2581
all 2582
all 2583
spec 128 96 245
spec 2584 259 2585
spec 2569 234 2586
spec 2555 96 2587
= 96 259
= 2539 8
imp 2590 83
all 2591
imp 2592 83
imp 2318 2593
spec 94 96 245
spec 2594 259 2595
= 0 234
refl 259
law 2598
subst 2597 259 96 245 2599
mp 2589 2596 2600
mp 2538 2588 2601
imp 955 2548
spec 94 234 245
spec 2603 96 2604
mp 235 2605 245
mp 2534 2602 2606
mp 2482 2529 2607
mp 178 2608 245
mp 270 2477 2609
mp 258 262 2610
intro 2611
mp 248 250 2612
mp 92 247 2613
= 229 8
imp 2615 83
all 2616
imp 2617 83
imp 2618 83
imp 2619 242
spec 226 8 245
spec 2620 0 2621
+ 264 8
s 2623
+ 2624 0
= 2625 2623
imp 2626 83
all 2627
imp 2628 83
+ 312 0
spec 143 2630 245
+ 251 130
+ 2632 0
= 2633 2623
imp 2634 83
all 2635
imp 2636 83
= 2625 2632
imp 2638 83
all 2639
imp 2640 83
+ 280 20
s 2642
+ 2643 0
+ 275 228
= 2644 2645
imp 2646 83
all 2647
imp 2648 83
+ 2645 0
= 2650 8
imp 2651 83
all 2652
imp 2653 83
= 2644 8
imp 2655 83
all 2656
imp 2657 83
imp 2654 2658
imp 2649 2659
+ 702 96
s 2661
+ 2662 0
= 2663 20
imp 2664 83
all 2665
imp 2666 83
= 2663 8
imp 2668 83
all 2669
imp 2670 83
imp 92 2671
imp 2667 2672
all 2673
+ 260 9
s 2630
spec 109 2676 245
spec 2674 2675 2677
spec 2660 2630 2678
+ 2676 1
= 2680 2675
spec 2639 1 245
+ 2624 1
= 2683 0
= 0 2632
= 2632 0
+ 2032 721
+ 2031 720
= 2688 330
+ 2036 729
= 2690 364
+ 2039 733
= 2692 369
imp 2691 2693
imp 463 2694
+ 2044 742
= 2696 8
+ 2047 746
= 2698 387
imp 2697 2699
imp 463 2700
all 2701
+ 2053 756
= 2703 8
+ 2056 760
= 2705 213
imp 2704 2706
imp 482 2707
all 2708
all 2709
spec 2073 720 2074
spec 2710 54 2711
spec 2702 330 2712
spec 2695 0 2713
mp 463 2714 531
+ 2084 792
= 2716 469
imp 465 2717
imp 349 2718
+ 2091 800
= 2720 387
imp 474 2721
imp 349 2722
all 2723
+ 2099 809
= 2725 213
imp 484 2726
imp 392 2727
all 2728
all 2729
spec 2113 342 2114
spec 2730 54 2731
spec 2724 329 2732
spec 2719 8 2733
mp 349 2734 458
mp 461 2735 683
mp 2689 2715 2736
= 9 721
= 2632 2175
imp 696 2739
imp 2174 2740
= 228 0
= 2645 11
imp 2742 2743
imp 2179 2744
all 2745
spec 2191 9 2192
spec 2746 2032 2747
spec 2741 721 2748
mp 2172 2749 2431
= 1586 0
+ 1057 1056
+ 343 1055
= 2753 720
+ 359 1063
= 2755 729
+ 1067 1066
= 2757 733
imp 2756 2758
imp 536 2759
+ 381 1074
= 2761 8
+ 1078 1077
= 2763 551
imp 2762 2764
imp 536 2765
all 2766
+ 402 1086
= 2768 8
+ 1090 1089
= 2770 213
imp 2769 2771
imp 556 2772
all 2773
all 2774
+ 1422 496
= 2776 213
imp 1421 2777
imp 556 2778
all 2779
all 2780
all 2781
spec 584 343 585
spec 2782 1055 2783
spec 2775 1 2784
spec 2767 720 2785
spec 2760 0 2786
mp 536 2787 591
+ 467 1120
= 2789 792
imp 1439 2790
imp 349 2791
+ 476 1127
= 2793 387
imp 1446 2794
imp 349 2795
all 2796
+ 486 1135
= 2798 213
imp 1454 2799
imp 392 2800
all 2801
all 2802
spec 1949 1054 1950
spec 2803 54 2804
spec 2797 342 2805
spec 2792 8 2806
mp 349 2807 458
mp 1437 2808 1575
mp 2754 2788 2809
= 1586 1581
imp 183 2811
imp 1580 2812
= 657 11
imp 2180 2814
imp 1585 2815
all 2816
spec 1591 8 1592
spec 2817 1057 2818
spec 2813 1056 2819
mp 1236 2820 1377
mp 1237 2821 1322
subst 2751 2752 721 2810 2822
spec 193 8 245
subst 696 1383 721 2823 2824
mp 2738 2750 2825
subst 2686 2687 331 2737 2826
refl 2675
law 2828
subst 2685 2675 331 2827 2829
= 2676 331
= 2624 1859
= 2683 1862
imp 1861 2833
imp 2832 2834
= 2643 8
+ 2643 1
= 2837 11
imp 1861 2838
imp 2836 2839
all 2840
= 2662 8
+ 2662 20
= 2843 11
imp 183 2844
imp 2842 2845
all 2846
all 2847
spec 190 2676 245
spec 2848 1 2849
spec 2841 331 2850
spec 2835 1639 2851
= 2624 0
+ 54 2630
+ 54 2623
= 2855 0
= 2630 1887
= 2623 0
= 2855 1581
imp 2858 2859
imp 1580 2860
= 2642 0
+ 54 2642
= 2863 11
imp 2862 2864
imp 1585 2865
all 2866
spec 1591 2630 1592
spec 2867 1057 2868
spec 2861 1887 2869
mp 1236 2870 1377
+ 338 1386
+ 337 1385
= 2873 337
+ 356 1390
= 2875 356
+ 366 1393
= 2877 1893
imp 2876 2878
imp 349 2879
+ 378 1398
= 2881 8
+ 384 1401
= 2883 387
imp 2882 2884
imp 349 2885
all 2886
+ 399 1407
= 2888 8
+ 405 1410
= 2890 213
imp 2889 2891
imp 392 2892
all 2893
all 2894
spec 430 1385 453
spec 2895 54 2896
spec 2887 337 2897
spec 2880 0 2898
mp 349 2899 458
+ 466 1440
= 2901 466
imp 2083 2902
imp 463 2903
+ 475 1447
= 2905 387
imp 2090 2906
imp 463 2907
all 2908
+ 485 1455
= 2910 213
imp 2098 2911
imp 482 2912
all 2913
all 2914
spec 503 1054 526
spec 2915 54 2916
spec 2909 336 2917
spec 2904 8 2918
mp 463 2919 531
mp 2081 2920 2169
mp 2874 2900 2921
= 2623 691
imp 88 2923
imp 689 2924
= 2642 11
imp 183 2926
imp 695 2927
all 2928
spec 709 0 710
spec 2929 338 2930
spec 2925 1386 2931
mp 687 2932 1381
mp 1578 2933 1629
subst 2858 2872 1887 2922 2934
mp 2857 2871 2935
subst 2856 1888 331 2015 2936
spec 193 2630 245
subst 2853 2854 331 2937 2938
mp 2831 2852 2939
mp 1857 2940 2471
subst 2684 1640 331 1856 2941
subst 2684 331 2675 2830 2942
mp 2681 2682 2943
intro 2944
mp 2641 2679 2945
+ 251 0
= 2947 264
imp 2948 83
all 2949
imp 2950 83
+ 275 0
= 2952 280
imp 2953 83
all 2954
imp 2955 83
+ 280 8
= 2650 2957
imp 2958 83
all 2959
imp 2960 83
imp 2618 2961
imp 2956 2962
+ 297 0
= 2964 702
imp 2965 83
all 2966
imp 2967 83
+ 2186 0
+ 702 8
= 2969 2970
imp 2971 83
all 2972
imp 2973 83
imp 92 2974
imp 2968 2975
all 2976
+ 701 394
+ 2978 0
= 2979 96
imp 2980 83
all 2981
imp 2982 83
+ 2978 20
+ 2984 0
= 2985 119
imp 2986 83
all 2987
imp 2988 83
imp 92 2989
imp 2983 2990
all 2991
all 2992
spec 128 260 245
spec 2993 312 2994
spec 2977 9 2995
spec 2963 0 2996
= 112 263
imp 2998 83
all 2999
imp 3000 83
+ 234 0
= 3002 111
imp 3003 83
all 3004
imp 3005 83
= 2530 203
imp 3007 83
all 3008
imp 3009 83
+ 203 8
= 2952 3011
imp 3012 83
all 3013
imp 3014 83
imp 2593 3015
imp 3010 3016
= 2544 202
imp 3018 83
all 3019
imp 3020 83
+ 2330 0
+ 202 8
= 3022 3023
imp 3024 83
all 3025
imp 3026 83
imp 92 3027
imp 3021 3028
all 3029
+ 701 0
= 3031 96
imp 3032 83
all 3033
imp 3034 83
+ 701 20
+ 3036 0
= 3037 119
imp 3038 83
all 3039
imp 3040 83
imp 92 3041
imp 3035 3042
all 3043
all 3044
spec 128 259 245
spec 3045 96 3046
spec 3030 96 3047
spec 3017 234 3048
= 259 96
= 2530 8
imp 3051 83
all 3052
imp 3053 83
imp 2340 3054
spec 94 259 245
spec 3055 96 3056
mp 3050 3057 245
mp 3006 3049 3058
= 96 234
spec 2594 234 2595
= 0 263
refl 234
law 3063
subst 3062 234 96 245 3064
mp 3060 3061 3065
mp 3001 3059 3066
mp 2951 2997 3067
mp 166 3068 245
mp 2637 2946 3069
mp 2629 2631 3070
intro 3071
mp 224 2622 3072
mp 158 2614 3073
intro 3074
imp 116 83
imp 2593 83
= 10 203
imp 3078 83
all 3079
imp 3080 83
imp 3077 3081
spec 180 96 245
spec 3082 20 3083
+ 203 111
+ 3085 96
s 3086
+ 3087 0
= 3088 3086
imp 3089 83
all 3090
imp 3091 83
+ 206 20
spec 143 3093 245
+ 279 203
+ 3095 111
+ 3096 0
= 3097 3086
imp 3098 83
all 3099
imp 3100 83
= 3088 3096
imp 3102 83
all 3103
imp 3104 83
+ 204 111
s 3106
+ 3107 0
+ 701 202
+ 3109 203
= 3108 3110
imp 3111 83
all 3112
imp 3113 83
+ 3110 0
= 3115 8
imp 3116 83
all 3117
imp 3118 83
= 3108 8
imp 3120 83
all 3121
imp 3122 83
imp 3119 3123
imp 3114 3124
+ 394 202
+ 3126 203
s 3127
+ 3128 0
= 3129 20
imp 3130 83
all 3131
imp 3132 83
= 3129 8
imp 3134 83
all 3135
imp 3136 83
imp 92 3137
imp 3133 3138
all 3139
+ 263 111
+ 3141 96
s 3093
spec 109 3143 245
spec 3140 3142 3144
spec 3125 3093 3145
+ 3143 1
= 3147 3142
spec 3103 1 245
+ 3087 1
= 3150 0
+ 351 54
+ 324 3152
+ 350 3153
+ 339 3154
+ 51 3155
= 0 3096
= 3096 0
+ 340 3152
+ 350 3159
+ 339 3160
+ 51 3161
+ 3162 719
+ 3161 718
= 3164 3155
+ 373 54
+ 325 3166
+ 324 3167
+ 195 3168
+ 3169 728
+ 351 3166
+ 324 3171
+ 195 3172
= 3170 3173
+ 51 3169
+ 3175 732
+ 51 3173
= 3176 3177
imp 3174 3178
imp 536 3179
+ 393 54
+ 352 3181
+ 351 3182
+ 340 3183
+ 3184 741
= 3185 8
+ 51 3184
+ 3187 745
= 3188 551
imp 3186 3189
imp 536 3190
all 3191
+ 413 54
+ 374 3193
+ 373 3194
+ 325 3195
+ 3196 755
= 3197 8
+ 51 3196
+ 3199 759
= 3200 213
imp 3198 3201
imp 556 3202
all 3203
all 3204
* 54 414
+ 3206 54
+ 395 3207
+ 393 3208
+ 352 3209
+ 3210 96
= 3211 8
+ 51 3210
+ 3213 496
= 3214 213
imp 3212 3215
imp 556 3216
all 3217
all 3218
all 3219
spec 584 3161 585
spec 3220 718 3221
spec 3205 1 3222
spec 3192 3155 3223
spec 3180 0 3224
mp 536 3225 591
+ 3160 717
= 3227 3154
+ 3168 727
= 3229 3172
+ 51 3168
+ 3231 791
+ 51 3172
= 3232 3233
imp 3230 3234
imp 536 3235
+ 3183 740
= 3237 8
+ 51 3183
+ 3239 799
= 3240 551
imp 3238 3241
imp 536 3242
all 3243
+ 3195 754
= 3245 8
+ 51 3195
+ 3247 808
= 3248 213
imp 3246 3249
imp 556 3250
all 3251
all 3252
+ 3209 96
= 3254 8
+ 51 3209
+ 3256 496
= 3257 213
imp 3255 3258
imp 556 3259
all 3260
all 3261
all 3262
spec 584 3160 585
spec 3263 717 3264
spec 3253 1 3265
spec 3244 3154 3266
spec 3236 8 3267
mp 536 3268 591
+ 3159 716
= 3270 3153
+ 3167 726
= 3272 3171
+ 55 3167
+ 3274 836
+ 55 3171
= 3275 3276
imp 3273 3277
imp 463 3278
+ 3182 739
= 3280 8
+ 55 3182
+ 3282 843
= 3283 387
imp 3281 3284
imp 463 3285
all 3286
+ 3194 753
= 3288 8
+ 55 3194
+ 3290 851
= 3291 213
imp 3289 3292
imp 482 3293
all 3294
all 3295
+ 3208 96
= 3297 8
+ 55 3208
+ 3299 496
= 3300 213
imp 3298 3301
imp 482 3302
all 3303
all 3304
all 3305
spec 512 3159 525
spec 3306 716 3307
spec 3296 54 3308
spec 3287 3153 3309
spec 3279 20 3310
mp 463 3311 531
+ 3152 715
= 3313 3152
+ 3166 725
= 3315 3166
+ 51 3166
+ 3317 878
+ 55 3166
= 3318 3319
imp 3316 3320
imp 349 3321
+ 3181 738
= 3323 8
+ 51 3181
+ 3325 885
= 3326 387
imp 3324 3327
imp 349 3328
all 3329
+ 3193 752
= 3331 8
+ 51 3193
+ 3333 893
= 3334 213
imp 3332 3335
imp 392 3336
all 3337
all 3338
+ 3207 96
= 3340 8
+ 51 3207
+ 3342 423
= 3343 213
imp 3341 3344
imp 392 3345
all 3346
all 3347
all 3348
spec 439 3152 452
spec 3349 715 3350
spec 3339 54 3351
spec 3330 3152 3352
spec 3322 96 3353
mp 349 3354 458
+ 55 54
+ 3356 916
= 3357 3356
imp 463 3358
imp 463 3359
= 3357 387
imp 1558 3361
imp 463 3362
all 3363
= 3357 213
imp 1558 3365
imp 482 3366
all 3367
all 3368
+ 3356 496
= 3370 213
imp 658 3371
imp 482 3372
all 3373
all 3374
all 3375
spec 512 54 525
spec 3376 1 3377
spec 3369 54 3378
spec 3364 54 3379
spec 3360 111 3380
mp 463 3381 531
mp 463 3382 531
mp 3314 3355 3383
mp 3271 3312 3384
mp 3228 3269 3385
mp 3165 3226 3386
= 3141 3162
+ 339 3169
= 3095 3389
+ 3389 0
= 3096 3391
imp 2318 3392
imp 3390 3393
= 3109 8
= 3110 11
imp 2324 3396
imp 3395 3397
all 3398
+ 2509 394
= 3400 8
+ 3400 20
= 3402 11
imp 183 3403
imp 3401 3404
all 3405
all 3406
spec 190 3141 245
spec 3407 96 3408
spec 3399 3162 3409
spec 3394 719 3410
= 3095 0
+ 350 341
+ 339 3413
+ 51 3414
+ 351 1
+ 340 3416
+ 195 3417
+ 339 3418
+ 51 3419
+ 3415 3420
+ 3414 3419
= 3422 3161
+ 324 357
+ 195 3424
+ 373 1
+ 325 3426
+ 340 3427
+ 195 3428
+ 3425 3429
= 3430 3169
+ 51 3425
+ 51 3429
+ 3432 3433
= 3434 3175
imp 3431 3435
imp 536 3436
+ 351 379
+ 340 3438
+ 393 1
+ 352 3440
+ 325 3441
+ 340 3442
+ 3439 3443
= 3444 8
+ 51 3439
+ 51 3443
+ 3446 3447
= 3448 551
imp 3445 3449
imp 536 3450
all 3451
+ 373 400
+ 325 3453
+ 413 1
+ 374 3455
+ 352 3456
+ 325 3457
+ 3454 3458
= 3459 8
+ 51 3454
+ 51 3458
+ 3461 3462
= 3463 213
imp 3460 3464
imp 556 3465
all 3466
all 3467
+ 393 1417
+ 352 3469
+ 3470 96
= 3471 8
+ 51 3470
+ 3473 496
= 3474 213
imp 3472 3475
imp 556 3476
all 3477
all 3478
all 3479
spec 584 3414 585
spec 3480 3419 3481
spec 3468 1 3482
spec 3452 3161 3483
spec 3437 0 3484
mp 536 3485 591
+ 3413 3418
= 3487 3160
+ 3424 3428
= 3489 3168
+ 51 3424
+ 51 3428
+ 3491 3492
= 3493 3231
imp 3490 3494
imp 536 3495
+ 3438 3442
= 3497 8
+ 51 3438
+ 51 3442
+ 3499 3500
= 3501 551
imp 3498 3502
imp 536 3503
all 3504
+ 3453 3457
= 3506 8
+ 51 3453
+ 51 3457
+ 3508 3509
= 3510 213
imp 3507 3511
imp 556 3512
all 3513
all 3514
+ 3469 96
= 3516 8
+ 51 3469
+ 3518 496
= 3519 213
imp 3517 3520
imp 556 3521
all 3522
all 3523
all 3524
spec 584 3413 585
spec 3525 3418 3526
spec 3515 1 3527
spec 3505 3160 3528
spec 3496 8 3529
mp 536 3530 591
+ 341 3417
= 3532 3159
+ 357 3427
= 3534 3167
+ 55 357
+ 51 3427
+ 3536 3537
= 3538 3274
imp 3535 3539
imp 463 3540
+ 379 3441
= 3542 8
+ 55 379
+ 51 3441
+ 3544 3545
= 3546 387
imp 3543 3547
imp 463 3548
all 3549
+ 400 3456
= 3551 8
+ 55 400
+ 51 3456
+ 3553 3554
= 3555 213
imp 3552 3556
imp 482 3557
all 3558
all 3559
+ 55 1417
+ 3561 496
= 3562 213
imp 1502 3563
imp 482 3564
all 3565
all 3566
all 3567
spec 512 341 525
spec 3568 3417 3569
spec 3560 54 3570
spec 3550 3159 3571
spec 3541 20 3572
mp 463 3573 531
+ 334 3416
= 3575 3152
+ 353 3426
= 3577 3166
+ 51 3426
+ 598 3579
= 3580 3317
imp 3578 3581
imp 536 3582
+ 375 3440
= 3584 8
+ 51 3440
+ 607 3586
= 3587 551
imp 3585 3588
imp 536 3589
all 3590
+ 396 3455
= 3592 8
+ 51 3455
+ 616 3594
= 3595 213
imp 3593 3596
imp 556 3597
all 3598
all 3599
spec 1547 3416 1548
spec 3600 1 3601
spec 3591 3152 3602
spec 3583 96 3603
mp 536 3604 591
+ 55 1
+ 641 3606
= 3607 3356
imp 463 3608
imp 349 3609
= 3607 387
imp 1558 3611
imp 349 3612
all 3613
= 3607 213
imp 1558 3615
imp 392 3616
all 3617
all 3618
+ 641 423
= 3620 213
imp 658 3621
imp 392 3622
all 3623
all 3624
all 3625
spec 439 54 452
spec 3626 1 3627
spec 3619 54 3628
spec 3614 54 3629
spec 3610 111 3630
mp 349 3631 458
mp 463 3632 531
mp 3576 3605 3633
mp 3533 3574 3634
mp 3488 3531 3635
mp 3423 3486 3636
= 111 3420
= 263 3415
+ 339 3425
= 279 3640
+ 3640 0
= 3095 3642
imp 2324 3643
imp 3641 3644
= 701 8
= 202 0
= 3109 11
imp 3647 3648
imp 3646 3649
all 3650
= 2509 8
+ 2509 20
= 3653 11
imp 183 3654
imp 3652 3655
all 3656
all 3657
spec 190 263 245
spec 3658 111 3659
spec 3651 3415 3660
spec 3645 3420 3661
+ 350 1053
+ 339 3663
+ 51 3664
+ 3665 1057
+ 3664 343
= 3667 3414
+ 324 1061
+ 195 3669
+ 3670 359
= 3671 3425
+ 51 3670
+ 3673 1067
= 3674 3432
imp 3672 3675
imp 536 3676
+ 351 1072
+ 340 3678
+ 3679 381
= 3680 8
+ 51 3679
+ 3682 1078
= 3683 551
imp 3681 3684
imp 536 3685
all 3686
+ 373 1084
+ 325 3688
+ 3689 402
= 3690 8
+ 51 3689
+ 3692 1090
= 3693 213
imp 3691 3694
imp 556 3695
all 3696
all 3697
+ 393 1097
+ 352 3699
+ 3700 96
= 3701 8
+ 51 3700
+ 3703 496
= 3704 213
imp 3702 3705
imp 556 3706
all 3707
all 3708
all 3709
spec 584 3664 585
spec 3710 343 3711
spec 3698 1 3712
spec 3687 3414 3713
spec 3677 0 3714
mp 536 3715 591
+ 3663 342
= 3717 3413
+ 3669 358
= 3719 3424
+ 51 3669
+ 3721 467
= 3722 3491
imp 3720 3723
imp 536 3724
+ 3678 380
= 3726 8
+ 51 3678
+ 3728 476
= 3729 551
imp 3727 3730
imp 536 3731
all 3732
+ 3688 401
= 3734 8
+ 51 3688
+ 3736 486
= 3737 213
imp 3735 3738
imp 556 3739
all 3740
all 3741
+ 3699 96
= 3743 8
+ 51 3699
+ 3745 496
= 3746 213
imp 3744 3747
imp 556 3748
all 3749
all 3750
all 3751
spec 584 3663 585
spec 3752 342 3753
spec 3742 1 3754
spec 3733 3413 3755
spec 3725 8 3756
mp 536 3757 591
+ 55 1061
+ 3759 540
= 3760 3536
imp 1161 3761
imp 463 3762
+ 55 1072
+ 3764 549
= 3765 387
imp 1168 3766
imp 463 3767
all 3768
+ 55 1084
+ 3770 560
= 3771 213
imp 1176 3772
imp 482 3773
all 3774
all 3775
+ 55 1097
+ 3777 496
= 3778 213
imp 1185 3779
imp 482 3780
all 3781
all 3782
all 3783
spec 512 1053 525
spec 3784 341 3785
spec 3776 54 3786
spec 3769 341 3787
spec 3763 20 3788
mp 463 3789 531
mp 1159 3790 1232
mp 3718 3758 3791
mp 3668 3716 3792
= 20 3665
+ 339 3670
= 96 3795
+ 3795 0
= 279 3797
imp 1240 3798
imp 3796 3799
= 701 11
imp 1240 3801
imp 1249 3802
all 3803
+ 203 20
= 3805 11
imp 183 3806
imp 960 3807
all 3808
all 3809
spec 190 20 245
spec 3810 54 3811
spec 3804 3665 3812
spec 3800 1057 3813
= 0 3795
= 3795 0
+ 1 20
spec 6 20 245
+ 1 3664
+ 1 3670
= 3820 5
= 3670 0
+ 1 3663
+ 1 3669
= 3824 5
= 3669 0
+ 20 1
add0 20
law 3828
+ 20 1053
+ 96 1061
= 3831 97
refl 3830
law 3833
subst 3832 1053 1 1290 3834
= 3669 1294
spec 56 20 245
refl 3663
law 3838
subst 3836 350 20 3837 3839
subst 3826 3830 3827 3835 3840
subst 3826 3827 20 3829 3841
refl 3823
law 3843
subst 3825 3663 20 3842 3844
+ 0 3669
= 3670 3846
refl 3664
law 3848
subst 3847 339 1 1034 3849
subst 3822 3823 3817 3845 3850
subst 3822 3817 20 3818 3851
refl 3819
law 3853
subst 3821 3664 20 3852 3854
+ 0 3670
= 3795 3856
refl 3665
law 3858
subst 3857 51 1 1045 3859
subst 3816 3819 3817 3855 3860
subst 3816 3817 20 3818 3861
subst 3815 3665 20 3862 3859
mp 3794 3814 3863
mp 1236 3864 1377
subst 961 3666 3415 3793 3865
mp 3639 3662 3866
+ 339 3429
= 0 3868
= 3868 0
+ 1 111
spec 6 111 245
+ 1 3419
+ 1 3429
= 3874 5
= 3429 0
+ 1 3418
+ 1 3428
= 3878 5
= 3428 0
+ 1 3417
+ 1 3427
= 3882 5
= 3427 0
+ 1 3416
+ 1 3426
= 3886 5
= 3426 0
+ 111 1
add0 111
law 3890
= 3426 2
spec 56 111 245
refl 3416
law 3894
subst 3892 351 111 3893 3895
subst 3888 3889 111 3891 3896
refl 3885
law 3898
subst 3887 3416 111 3897 3899
+ 0 3426
= 3427 3901
refl 3417
law 3903
subst 3902 340 1 1285 3904
subst 3884 3885 3871 3900 3905
subst 3884 3871 111 3872 3906
refl 3881
law 3908
subst 3883 3417 111 3907 3909
+ 0 3427
= 3428 3911
refl 3418
law 3913
subst 3912 195 1 1023 3914
subst 3880 3881 3871 3910 3915
subst 3880 3871 111 3872 3916
refl 3877
law 3918
subst 3879 3418 111 3917 3919
+ 0 3428
= 3429 3921
refl 3419
law 3923
subst 3922 339 1 1034 3924
subst 3876 3877 3871 3920 3925
subst 3876 3871 111 3872 3926
refl 3873
law 3928
subst 3875 3419 111 3927 3929
+ 0 3429
= 3868 3931
refl 3420
law 3933
subst 3932 51 1 1045 3934
subst 3870 3873 3871 3930 3935
subst 3870 3871 111 3872 3936
subst 3869 3420 111 3937 3934
mp 3638 3867 3938
subst 3412 3421 3162 3637 3939
mp 3388 3411 3940
mp 952 3941 1051
subst 3158 3163 3156 3387 3942
refl 3142
law 3944
subst 3157 3142 3156 3943 3945
+ 3156 1639
+ 3155 1385
= 3948 3155
+ 3173 1390
= 3950 3173
+ 3177 1645
= 3952 3177
imp 3951 3953
imp 536 3954
+ 373 3181
+ 351 3956
+ 340 3957
+ 3958 1398
= 3959 8
+ 51 3958
+ 3961 1657
= 3962 551
imp 3960 3963
imp 536 3964
all 3965
+ 393 3193
+ 373 3967
+ 325 3968
+ 3969 1407
= 3970 8
+ 51 3969
+ 3972 1670
= 3973 213
imp 3971 3974
imp 556 3975
all 3976
all 3977
+ 413 3207
+ 393 3979
+ 352 3980
+ 3981 96
= 3982 8
+ 51 3981
+ 3984 496
= 3985 213
imp 3983 3986
imp 556 3987
all 3988
all 3989
all 3990
spec 584 3155 585
spec 3991 1385 3992
spec 3978 1 3993
spec 3966 3155 3994
spec 3955 0 3995
mp 536 3996 591
+ 3154 1054
= 3998 3154
+ 3172 1062
= 4000 3172
+ 3233 1440
= 4002 3233
imp 4001 4003
imp 536 4004
+ 3957 1073
= 4006 8
+ 51 3957
+ 4008 1447
= 4009 551
imp 4007 4010
imp 536 4011
all 4012
+ 3968 1085
= 4014 8
+ 51 3968
+ 4016 1455
= 4017 213
imp 4015 4018
imp 556 4019
all 4020
all 4021
+ 3980 96
= 4023 8
+ 51 3980
+ 4025 496
= 4026 213
imp 4024 4027
imp 556 4028
all 4029
all 4030
all 4031
spec 584 3154 585
spec 4032 1054 4033
spec 4022 1 4034
spec 4013 3154 4035
spec 4005 8 4036
mp 536 4037 591
+ 3153 1053
= 4039 3153
+ 3171 1061
= 4041 3171
+ 3276 1162
= 4043 3276
imp 4042 4044
imp 463 4045
+ 3956 1072
= 4047 8
+ 55 3956
+ 4049 1169
= 4050 387
imp 4048 4051
imp 463 4052
all 4053
+ 3967 1084
= 4055 8
+ 55 3967
+ 4057 1177
= 4058 213
imp 4056 4059
imp 482 4060
all 4061
all 4062
+ 3979 96
= 4064 8
+ 55 3979
+ 4066 496
= 4067 213
imp 4065 4068
imp 482 4069
all 4070
all 4071
all 4072
spec 512 3153 525
spec 4073 1053 4074
spec 4063 54 4075
spec 4054 3153 4076
spec 4046 20 4077
mp 463 4078 531
+ 3319 1200
= 4080 3319
imp 3316 4081
imp 463 4082
+ 55 3181
+ 4084 1205
= 4085 387
imp 3324 4086
imp 463 4087
all 4088
+ 55 3193
+ 4090 1211
= 4091 213
imp 3332 4092
imp 482 4093
all 4094
all 4095
+ 55 3207
+ 4097 496
= 4098 213
imp 3341 4099
imp 482 4100
all 4101
all 4102
all 4103
spec 512 3152 525
spec 4104 715 4105
spec 4096 54 4106
spec 4089 3152 4107
spec 4083 96 4108
mp 463 4109 531
mp 3314 4110 3383
mp 4040 4079 4111
mp 3999 4038 4112
mp 3949 3997 4113
= 3143 3156
+ 339 3173
= 3087 4116
+ 4116 0
= 3150 4118
imp 1861 4119
imp 4117 4120
= 3107 8
+ 3107 1
= 4123 11
imp 1861 4124
imp 4122 4125
all 4126
= 3128 8
+ 3128 20
= 4129 11
imp 183 4130
imp 4128 4131
all 4132
all 4133
spec 190 3143 245
spec 4134 1 4135
spec 4127 3156 4136
spec 4121 1639 4137
= 3087 0
+ 54 3093
+ 54 3086
= 4141 0
+ 324 3416
+ 350 4143
+ 339 4144
+ 51 4145
+ 1057 4146
+ 343 4145
= 4148 3155
+ 351 3426
+ 324 4150
+ 195 4151
+ 359 4152
= 4153 3173
+ 51 4152
+ 1067 4155
= 4156 3177
imp 4154 4157
imp 536 4158
+ 373 3440
+ 351 4160
+ 340 4161
+ 381 4162
= 4163 8
+ 51 4162
+ 1078 4165
= 4166 551
imp 4164 4167
imp 536 4168
all 4169
+ 393 3455
+ 373 4171
+ 325 4172
+ 402 4173
= 4174 8
+ 51 4173
+ 1090 4176
= 4177 213
imp 4175 4178
imp 556 4179
all 4180
all 4181
spec 2782 4145 2783
spec 4182 1 4183
spec 4170 3155 4184
spec 4159 0 4185
mp 536 4186 591
+ 342 4144
= 4188 3154
+ 358 4151
= 4190 3172
+ 51 4151
+ 467 4192
= 4193 3233
imp 4191 4194
imp 536 4195
+ 380 4161
= 4197 8
+ 51 4161
+ 476 4199
= 4200 551
imp 4198 4201
imp 536 4202
all 4203
+ 401 4172
= 4205 8
+ 51 4172
+ 486 4207
= 4208 213
imp 4206 4209
imp 556 4210
all 4211
all 4212
spec 1471 4144 1472
spec 4213 1 4214
spec 4204 3154 4215
spec 4196 8 4216
mp 536 4217 591
+ 341 4143
= 4219 3153
+ 357 4150
= 4221 3171
+ 55 4150
+ 540 4223
= 4224 3276
imp 4222 4225
imp 349 4226
+ 379 4160
= 4228 8
+ 55 4160
+ 549 4230
= 4231 387
imp 4229 4232
imp 349 4233
all 4234
+ 400 4171
= 4236 8
+ 55 4171
+ 560 4238
= 4239 213
imp 4237 4240
imp 392 4241
all 4242
all 4243
+ 1503 423
= 4245 213
imp 1502 4246
imp 392 4247
all 4248
all 4249
all 4250
spec 439 341 452
spec 4251 4143 4252
spec 4244 54 4253
spec 4235 3153 4254
spec 4227 20 4255
mp 349 4256 458
+ 55 3426
+ 598 4258
= 4259 3319
imp 3578 4260
imp 349 4261
+ 55 3440
+ 607 4263
= 4264 387
imp 3585 4265
imp 349 4266
all 4267
+ 55 3455
+ 616 4269
= 4270 213
imp 3593 4271
imp 392 4272
all 4273
all 4274
spec 2005 3416 2006
spec 4275 54 4276
spec 4268 3152 4277
spec 4262 96 4278
mp 349 4279 458
mp 3576 4280 3633
mp 4220 4257 4281
mp 4189 4218 4282
mp 4149 4187 4283
= 3093 4146
= 3086 0
= 4141 1581
imp 4286 4287
imp 1580 4288
= 3106 0
+ 54 3106
= 4291 11
imp 4290 4292
imp 1585 4293
all 4294
spec 1591 3093 1592
spec 4295 1057 4296
spec 4289 4146 4297
mp 1236 4298 1377
+ 195 4143
+ 339 4300
+ 51 4301
+ 4302 3665
+ 4301 3664
= 4304 4145
+ 340 4150
+ 195 4306
+ 4307 3670
= 4308 4152
+ 51 4307
+ 4310 3673
= 4311 4155
imp 4309 4312
imp 536 4313
+ 325 4160
+ 340 4315
+ 4316 3679
= 4317 8
+ 51 4316
+ 4319 3682
= 4320 551
imp 4318 4321
imp 536 4322
all 4323
+ 352 4171
+ 325 4325
+ 4326 3689
= 4327 8
+ 51 4326
+ 4329 3692
= 4330 213
imp 4328 4331
imp 556 4332
all 4333
all 4334
+ 3206 1
+ 413 4336
+ 374 4337
+ 352 4338
+ 4339 96
= 4340 8
+ 51 4339
+ 4342 496
= 4343 213
imp 4341 4344
imp 556 4345
all 4346
all 4347
all 4348
spec 584 4301 585
spec 4349 3664 4350
spec 4335 1 4351
spec 4324 4145 4352
spec 4314 0 4353
mp 536 4354 591
+ 4300 3663
= 4356 4144
+ 4306 3669
= 4358 4151
+ 51 4306
+ 4360 3721
= 4361 4192
imp 4359 4362
imp 536 4363
+ 4315 3678
= 4365 8
+ 51 4315
+ 4367 3728
= 4368 551
imp 4366 4369
imp 536 4370
all 4371
+ 4325 3688
= 4373 8
+ 51 4325
+ 4375 3736
= 4376 213
imp 4374 4377
imp 556 4378
all 4379
all 4380
+ 4338 96
= 4382 8
+ 51 4338
+ 4384 496
= 4385 213
imp 4383 4386
imp 556 4387
all 4388
all 4389
all 4390
spec 584 4300 585
spec 4391 3663 4392
spec 4381 1 4393
spec 4372 4144 4394
spec 4364 8 4395
mp 536 4396 591
+ 4143 1053
= 4398 4143
+ 4150 1061
= 4400 4150
+ 51 4150
+ 4402 3759
= 4403 4223
imp 4401 4404
imp 349 4405
+ 4160 1072
= 4407 8
+ 51 4160
+ 4409 3764
= 4410 387
imp 4408 4411
imp 349 4412
all 4413
+ 4171 1084
= 4415 8
+ 51 4171
+ 4417 3770
= 4418 213
imp 4416 4419
imp 392 4420
all 4421
all 4422
+ 4337 96
= 4424 8
+ 51 4337
+ 4426 423
= 4427 213
imp 4425 4428
imp 392 4429
all 4430
all 4431
all 4432
spec 439 4143 452
spec 4433 1053 4434
spec 4423 54 4435
spec 4414 4143 4436
spec 4406 20 4437
mp 349 4438 458
+ 3416 715
= 4440 3416
+ 3426 725
= 4442 3426
+ 4258 1200
= 4444 4258
imp 4443 4445
imp 463 4446
+ 3440 738
= 4448 8
+ 4263 1205
= 4450 387
imp 4449 4451
imp 463 4452
all 4453
+ 3455 752
= 4455 8
+ 4269 1211
= 4457 213
imp 4456 4458
imp 482 4459
all 4460
all 4461
+ 4336 96
= 4463 8
+ 55 4336
+ 4465 496
= 4466 213
imp 4464 4467
imp 482 4468
all 4469
all 4470
all 4471
spec 512 3416 525
spec 4472 715 4473
spec 4462 54 4474
spec 4454 3416 4475
spec 4447 96 4476
mp 463 4477 531
+ 3606 916
= 4479 3606
imp 536 4480
imp 463 4481
= 535 8
= 4479 387
imp 4483 4484
imp 463 4485
all 4486
= 4479 213
imp 4483 4488
imp 482 4489
all 4490
all 4491
+ 3606 496
= 4493 213
imp 932 4494
imp 482 4495
all 4496
all 4497
all 4498
spec 512 1 525
spec 4499 1 4500
spec 4492 54 4501
spec 4487 1 4502
spec 4482 111 4503
mp 463 4504 531
mp 536 4505 591
mp 4441 4478 4506
mp 4399 4439 4507
mp 4357 4397 4508
mp 4305 4355 4509
= 206 4302
+ 339 4307
= 3085 4512
+ 4512 0
= 3086 4514
imp 2180 4515
imp 4513 4516
= 204 8
= 3106 11
imp 2318 4519
imp 4518 4520
all 4521
= 3126 8
+ 3126 20
= 4524 11
imp 183 4525
imp 4523 4526
all 4527
all 4528
spec 190 206 245
spec 4529 20 4530
spec 4522 4302 4531
spec 4517 3665 4532
= 3085 0
+ 3420 719
+ 3419 718
= 4536 4301
+ 3429 728
= 4538 4307
+ 3433 732
= 4540 4310
imp 4539 4541
imp 536 4542
+ 3443 741
= 4544 8
+ 3447 745
= 4546 551
imp 4545 4547
imp 536 4548
all 4549
+ 3458 755
= 4551 8
+ 3462 759
= 4553 213
imp 4552 4554
imp 556 4555
all 4556
all 4557
+ 395 4336
+ 374 4559
+ 352 4560
+ 4561 96
= 4562 8
+ 51 4561
+ 4564 496
= 4565 213
imp 4563 4566
imp 556 4567
all 4568
all 4569
all 4570
spec 584 3419 585
spec 4571 718 4572
spec 4558 1 4573
spec 4550 4301 4574
spec 4543 0 4575
mp 536 4576 591
+ 3418 717
= 4578 4300
+ 3428 727
= 4580 4306
+ 3492 791
= 4582 4360
imp 4581 4583
imp 536 4584
+ 3442 740
= 4586 8
+ 3500 799
= 4588 551
imp 4587 4589
imp 536 4590
all 4591
+ 3457 754
= 4593 8
+ 3509 808
= 4595 213
imp 4594 4596
imp 556 4597
all 4598
all 4599
+ 4560 96
= 4601 8
+ 51 4560
+ 4603 496
= 4604 213
imp 4602 4605
imp 556 4606
all 4607
all 4608
all 4609
spec 584 3418 585
spec 4610 717 4611
spec 4600 1 4612
spec 4592 4300 4613
spec 4585 8 4614
mp 536 4615 591
+ 3417 716
= 4617 4143
+ 3427 726
= 4619 4150
+ 3537 836
= 4621 4402
imp 4620 4622
imp 536 4623
+ 3441 739
= 4625 8
+ 3545 843
= 4627 551
imp 4626 4628
imp 536 4629
all 4630
+ 3456 753
= 4632 8
+ 3554 851
= 4634 213
imp 4633 4635
imp 556 4636
all 4637
all 4638
+ 4559 96
= 4640 8
+ 51 4559
+ 4642 496
= 4643 213
imp 4641 4644
imp 556 4645
all 4646
all 4647
all 4648
spec 584 3417 585
spec 4649 716 4650
spec 4639 1 4651
spec 4631 4143 4652
spec 4624 20 4653
mp 536 4654 591
+ 3579 878
= 4656 4258
imp 4443 4657
imp 349 4658
+ 3586 885
= 4660 387
imp 4449 4661
imp 349 4662
all 4663
+ 3594 893
= 4665 213
imp 4456 4666
imp 392 4667
all 4668
all 4669
+ 51 4336
+ 4671 423
= 4672 213
imp 4464 4673
imp 392 4674
all 4675
all 4676
all 4677
spec 439 3416 452
spec 4678 715 4679
spec 4670 54 4680
spec 4664 3416 4681
spec 4659 96 4682
mp 349 4683 458
mp 4441 4684 4506
mp 4618 4655 4685
mp 4579 4616 4686
mp 4537 4577 4687
= 203 3868
+ 3868 0
= 3085 4690
imp 2318 4691
imp 4689 4692
= 204 11
imp 2324 4694
imp 966 4695
all 4696
= 394 8
= 2575 11
imp 183 4699
imp 4698 4700
all 4701
all 4702
spec 190 111 245
spec 4703 96 4704
spec 4697 3420 4705
spec 4693 719 4706
mp 3638 4707 3938
mp 952 4708 1051
subst 4534 4535 4302 4688 4709
mp 4511 4533 4710
mp 3794 4711 3863
subst 4286 4303 4146 4510 4712
mp 4285 4299 4713
subst 4142 4147 3156 4284 4714
spec 193 3093 245
subst 4139 4140 3156 4715 4716
mp 4115 4138 4717
mp 1857 4718 2471
subst 3151 3947 3156 4114 4719
subst 3151 3156 3142 3946 4720
mp 3148 3149 4721
intro 4722
mp 3105 3146 4723
+ 3095 0
= 4725 3085
imp 4726 83
all 4727
imp 4728 83
+ 3109 0
= 4730 204
imp 4731 83
all 4732
imp 4733 83
+ 204 8
= 3115 4735
imp 4736 83
all 4737
imp 4738 83
imp 2593 4739
imp 4734 4740
+ 3400 0
= 4742 3126
imp 4743 83
all 4744
imp 4745 83
+ 3402 0
+ 3126 8
= 4747 4748
imp 4749 83
all 4750
imp 4751 83
imp 92 4752
imp 4746 4753
all 4754
+ 202 54
+ 4756 414
+ 4757 0
= 4758 96
imp 4759 83
all 4760
imp 4761 83
+ 4757 20
+ 4763 0
= 4764 119
imp 4765 83
all 4766
imp 4767 83
imp 92 4768
imp 4762 4769
all 4770
all 4771
spec 128 3141 245
spec 4772 206 4773
spec 4755 96 4774
spec 4741 20 4775
= 2539 111
imp 4777 83
all 4778
imp 4779 83
= 2544 203
imp 4781 83
all 4782
imp 4783 83
= 3031 202
imp 4785 83
all 4786
imp 4787 83
= 2556 8
imp 4789 83
all 4790
imp 4791 83
= 4730 3023
imp 4793 83
all 4794
imp 4795 83
imp 4792 4796
imp 4788 4797
+ 2509 0
= 4799 394
imp 4800 83
all 4801
imp 4802 83
+ 3653 0
+ 394 8
= 4804 4805
imp 4806 83
all 4807
imp 4808 83
imp 92 4809
imp 4803 4810
all 4811
+ 4756 0
= 4813 96
imp 4814 83
all 4815
imp 4816 83
+ 4756 20
+ 4818 0
= 4819 119
imp 4820 83
all 4821
imp 4822 83
imp 92 4823
imp 4817 4824
all 4825
all 4826
spec 128 263 245
spec 4827 111 4828
spec 4812 111 4829
spec 4798 96 4830
= 263 111
= 3031 8
imp 4833 83
all 4834
imp 4835 83
imp 961 4836
spec 94 263 245
spec 4837 111 4838
mp 4832 4839 245
mp 4784 4831 4840
mp 4780 4841 245
mp 4729 4776 4842
mp 116 4843 245
mp 3101 4724 4844
mp 3092 3094 4845
intro 4846
mp 3076 3084 4847
mp 233 245 4848
mp 235 3075 4849
intro 4850
imp 238 83
imp 236 4852
mp 238 245 245
intro 4854
intro 4855
mp 4853 245 4856
intro 4857
dne 4858
mp 238 4851 4859
intro 4860
mp 236 245 245
intro 4862
intro 4863
mp 4853 245 4864
intro 4865
dne 4866
mp 236 4861 4867
intro 4868
intro 4869
intro 4870
intro 4871
gen 4872
gen 4873
gen 4874
gen 4875
gen 4876
intro 4877
imp 158 83
spec 180 0 245
spec 179 8 4880
mp 4879 4881 245
mp 166 245 4882
intro 4883
dne 4884
intro 4885
gen 4886
gen 4887
mp 227 4878 4888
intro 4889
* 394 8
+ 4891 203
* 202 8
+ 4893 111
+ 4892 4894
= 4895 0
* 204 0
+ 4897 206
* 3126 8
+ 4899 3085
= 4900 0
+ 70 206
* 96 8
+ 4903 3085
+ 4903 0
= 4904 4905
refl 4902
law 4907
subst 4906 206 8 245 4908
+ 64 3085
= 4900 4910
refl 4898
law 4912
subst 4911 204 20 245 4913
subst 4901 4902 213 4909 4914
* 0 203
* 0 202
+ 96 111
+ 4917 4918
+ 4916 4919
= 0 4900
+ 4916 4917
+ 4922 4918
* 8 202
* 8 394
+ 4924 4925
+ 4926 0
+ 4925 0
+ 4924 4928
= 4927 4929
* 20 394
+ 4931 8
+ 4932 0
+ 4931 11
= 4933 4934
all 4935
spec 26 4916 245
spec 4936 4917 4937
spec 4930 4918 4938
+ 4922 206
+ 4926 3085
= 4941 4927
+ 0 203
= 2539 4943
spec 18 111 245
spec 4944 96 4945
refl 4940
law 4947
subst 4942 206 4918 4946 4948
+ 0 3085
= 4900 4950
= 4899 0
+ 203 202
* 4953 0
+ 202 394
* 4955 8
= 4956 0
+ 210 208
+ 4893 4891
= 4959 0
+ 4916 208
+ 4924 4891
+ 4924 0
= 4962 4963
* 394 0
* 0 394
= 4965 4966
spec 66 202 245
spec 4967 0 4968
refl 4961
law 4970
subst 4964 208 4917 4969 4971
+ 0 4891
= 4959 4973
= 208 4917
spec 66 203 245
spec 4975 0 4976
refl 4958
law 4978
subst 4974 210 4916 4977 4979
subst 4960 4961 4922 4972 4980
* 4955 0
+ 208 4965
= 4982 4983
* 4805 0
+ 4965 59
= 4985 4986
all 4987
spec 80 203 245
spec 4988 202 4989
spec 4984 0 4990
subst 4957 4958 4922 4981 4991
= 4899 64
+ 0 394
= 2570 4994
spec 18 202 245
spec 4995 203 4996
refl 4897
law 4998
subst 4993 204 4953 4997 4999
subst 4952 4954 4922 4992 5000
subst 4951 4897 4922 5001 4913
subst 4901 4940 4923 4949 5002
subst 4901 4923 4920 4939 5003
subst 4921 4898 4920 5004 4913
+ 4917 111
+ 4916 96
+ 5006 5007
+ 4925 203
+ 4924 111
+ 5009 5010
= 5011 0
+ 4916 4918
+ 4917 5013
+ 4925 4963
= 5015 4929
* 20 414
+ 5017 11
+ 5017 0
+ 8 5019
= 5018 5020
all 5021
spec 37 4917 245
spec 5022 4916 5023
spec 5016 4918 5024
+ 111 5007
+ 4917 5026
+ 203 5010
+ 4925 5028
= 5029 4928
= 5028 0
+ 4916 206
+ 4924 3085
= 5033 4963
refl 5032
law 5035
subst 5034 206 4918 4946 5036
+ 203 4963
+ 4924 2539
= 5038 5039
+ 202 11
+ 8 2556
= 5041 5042
all 5043
spec 37 111 245
spec 5044 4916 5045
spec 5040 96 5046
subst 5031 5032 5013 5037 5047
refl 5027
law 5049
subst 5030 5026 5013 5048 5050
+ 5009 0
+ 4925 2539
= 5052 5053
+ 5017 8
+ 5055 0
= 5056 5018
all 5057
spec 26 4917 245
spec 5058 111 5059
spec 5054 5007 5060
subst 5012 5027 5014 5051 5061
subst 5012 5014 4920 5025 5062
+ 5006 211
+ 5009 4894
= 5065 5052
+ 0 111
= 4894 5067
refl 211
law 5069
subst 5068 210 4916 4977 5070
refl 5064
law 5072
subst 5066 211 5007 5071 5073
+ 0 4894
= 4895 5075
= 4892 4943
refl 209
law 5078
subst 5077 208 4917 4969 5079
refl 212
law 5081
subst 5076 209 5006 5080 5082
subst 4896 5064 5008 5074 5083
subst 4896 5008 4920 5063 5084
subst 4896 4920 4898 5005 5085
subst 4896 4898 213 4915 5086
intro 5087
intro 5088
gen 5089
gen 5090
gen 5091
gen 5092
gen 5093
gen 5094
gen 5095
mp 223 4890 5096
intro 5097
+ 340 8
= 0 5099
= 5099 0
spec 6 0 245
= 5099 16
refl 196
law 5104
subst 5103 195 1 1023 5105
subst 5101 5 0 5102 5106
subst 5100 196 0 5107 5105
subst 183 0 196 5108 245
intro 5109
gen 5110
gen 5111
gen 5112
mp 201 5098 5113
intro 5114
spec 18 0 245
spec 17 54 5116
s 2
s 1267
= 5119 147
refl 5118
law 5121
subst 5120 2 0 1601 5122
addS 0 1
law 5124
subst 2340 5118 147 5123 5125
subst 2597 259 147 5126 2599
subst 690 259 192 5117 5127
gen 5128
mp 194 5115 5129
intro 5130
= 206 0
+ 8 20
+ 20 96
= 5134 28
refl 5133
law 5136
subst 5135 20 0 245 5137
+ 0 96
= 206 5139
refl 184
law 5141
subst 5140 96 8 245 5142
subst 5132 5133 11 5138 5143
intro 5144
intro 5145
gen 5146
gen 5147
gen 5148
gen 5149
mp 191 5131 5150
intro 5151
= 0 8
imp 5153 83
spec 169 0 245
spec 168 8 5155
imp 105 83
imp 5157 242
spec 160 8 245
spec 5158 0 5159
mp 154 5160 245
mp 158 5156 5161
imp 183 105
spec 94 8 245
spec 5163 0 5164
refl 0
law 5166
subst 5153 0 8 245 5167
mp 88 5165 5168
mp 92 245 5169
intro 5170
mp 5154 5162 5171
intro 5172
gen 5173
gen 5174
mp 181 5152 5175
intro 5176
= 131 20
imp 5178 83
all 5179
imp 5180 83
spec 143 8 245
= 229 20
imp 5183 83
all 5184
imp 5185 83
imp 92 2618
imp 5186 5187
s 111
+ 5189 0
= 5190 20
imp 5191 83
all 5192
imp 5193 83
= 5190 8
imp 5195 83
all 5196
imp 5197 83
imp 92 5198
imp 5194 5199
all 5200
spec 109 9 245
spec 5201 0 5202
spec 5188 8 5203
imp 183 83
imp 5205 2618
imp 105 5206
spec 169 8 245
spec 5207 0 5208
mp 92 5209 245
mp 162 5210 245
mp 166 5204 5211
mp 158 5212 245
mp 5181 5182 5213
intro 5214
dne 5215
intro 5216
intro 5217
gen 5218
gen 5219
mp 174 5177 5220
intro 5221
spec 152 0 245
mp 146 5223 245
= 5190 96
imp 5225 83
all 5226
imp 5227 83
spec 5226 0 245
+ 5189 8
= 5230 0
= 0 96
= 0 117
refl 119
law 5234
subst 5233 119 20 245 5235
refl 20
law 5237
subst 5232 20 119 5236 5238
= 5230 112
= 0 20
refl 8
law 5242
subst 5241 8 147 245 5243
+ 54 5139
+ 96 147
+ 111 9
= 0 5247
= 5247 0
+ 96 192
+ 111 1383
= 5251 0
+ 54 97
+ 111 8
+ 54 5254
= 5255 192
= 112 5067
spec 18 96 245
spec 5257 0 5258
refl 5253
law 5260
subst 5256 97 5139 5259 5261
+ 111 192
+ 54 112
= 5263 5264
+ 203 11
+ 8 2539
= 5266 5267
all 5268
spec 37 96 245
spec 5269 54 5270
spec 5265 0 5271
subst 5252 5253 5245 5262 5272
= 5247 112
refl 5246
law 5275
subst 5274 147 192 5128 5276
subst 5249 5250 5245 5273 5277
subst 5248 5246 5245 5278 5276
+ 657 0
+ 54 111
+ 5281 8
= 5282 0
+ 5281 0
= 5284 5264
+ 1383 0
+ 54 11
= 5286 5287
all 5288
spec 26 54 245
spec 5289 96 5290
spec 5285 0 5291
subst 5283 5253 5245 5262 5292
= 5230 16
= 5189 0
spec 5257 54 5258
= 0 701
= 701 0
s 992
s 3889
= 5300 147
refl 5299
law 5302
subst 5301 992 96 994 5303
addS 96 1
law 5305
subst 5298 5299 228 5304 5306
refl 279
law 5308
subst 5297 279 228 5307 5309
subst 5295 279 657 5296 5310
refl 229
law 5312
subst 5294 228 657 5311 5313
subst 5231 5280 5245 5293 5314
subst 5231 5245 5246 5279 5315
subst 5240 147 8 5244 5316
subst 5231 119 20 5239 5317
mp 5183 5229 5318
intro 5319
mp 5228 245 5320
intro 5321
gen 5322
mp 150 5224 5323
intro 5324
dne 5325
mp 5186 245 5326
intro 5327
= 96 97
subst 5153 0 1 245 5167
= 0 992
refl 3827
law 5332
subst 5331 3827 20 3829 5333
subst 5329 1 0 5330 5334
subst 2180 28 8 245 5335
mp 40 245 5336
intro 5337
dne 5338
mp 5186 245 5339
intro 5340
mp 146 5328 5341
intro 5342
dne 5343
mp 5186 245 5344
intro 5345
gen 5346
mp 91 245 5347
intro 5348
dne 5349
intro 5350
intro 5351
gen 5352
gen 5353
mp 170 5222 5354
intro 5355
= 11 130
imp 5357 83
all 5358
imp 5359 83
imp 224 5360
all 5361
imp 160 5362
all 5363
imp 86 83
= 11 1
imp 5366 83
all 5367
imp 5368 83
imp 5365 5369
all 5370
ind 160
spec 86 0 245
mp 86 245 5373
intro 5374
dne 5375
intro 5376
gen 5377
mp 5371 5372 5378
= 28 228
imp 5380 83
all 5381
imp 5382 83
= 11 5189
imp 5384 83
all 5385
imp 5386 83
spec 137 0 245
spec 136 20 5388
= 112 8
imp 5390 83
all 5391
imp 5392 83
imp 5393 83
= 11 111
imp 5395 83
all 5396
imp 5397 83
imp 5394 5398
spec 5399 0 245
= 5190 9
imp 5401 83
all 5402
imp 5403 83
imp 5393 5404
spec 137 20 245
spec 5405 0 5406
mp 105 5407 245
subst 5198 147 8 5244 5408
mp 5186 245 5409
intro 5410
mp 5157 5400 5411
mp 242 5389 5412
subst 5387 147 8 5244 5413
mp 5383 245 5414
intro 5415
gen 5416
mp 150 5224 5417
intro 5418
dne 5419
mp 5360 245 5420
intro 5421
= 11 228
imp 5423 83
all 5424
imp 5425 83
spec 86 9 245
subst 5426 1 0 5330 5427
mp 5360 245 5428
intro 5429
mp 146 5422 5430
intro 5431
dne 5432
intro 5433
gen 5434
intro 5435
gen 5436
mp 5364 5379 5437
mp 161 5356 5438
intro 5439
= 147 1
imp 5441 83
= 9 147
imp 5443 83
all 5444
imp 5445 83
imp 5442 5446
imp 152 5447
all 5448
imp 2460 83
= 1 147
imp 5451 83
all 5452
imp 5453 83
imp 5450 5454
ind 152
mp 2460 245 2466
intro 5457
dne 5458
intro 5459
mp 5455 5456 5460
= 147 147
spec 5444 0 245
refl 147
law 5464
mp 5462 5463 5465
intro 5466
intro 5467
intro 5468
gen 5469
mp 5449 5461 5470
mp 153 5440 5471
intro 5472
nz 0
law 5474
+ 8 147
= 5476 1267
+ 0 9
= 5478 2
= 9 1
imp 5479 5480
+ 0 130
= 5482 16
= 130 8
imp 5483 5484
all 5485
spec 49 147 245
spec 5486 1 5487
spec 5481 8 5488
+ 20 9
= 5490 0
+ 130 8
= 5492 0
= 0 3827
refl 1267
law 5495
subst 5494 1267 8 1269 5496
subst 5493 8 1267 5497 245
+ 54 16
= 0 5492
+ 1586 8
= 5501 0
+ 54 21
= 5503 192
= 28 45
spec 18 8 245
spec 5505 0 5506
refl 5287
law 5508
subst 5504 11 16 5507 5509
+ 1586 0
+ 54 28
= 5511 5512
spec 5289 8 5290
spec 5513 0 5514
subst 5502 5287 5499 5510 5515
= 5492 16
spec 5505 54 5506
s 3827
= 5519 147
refl 5119
law 5521
subst 5520 1267 8 1269 5522
addS 8 1
law 5524
subst 955 5119 9 5523 5525
subst 3062 234 9 5526 3064
subst 696 234 1383 5518 5527
refl 10
law 5529
subst 5517 9 1383 5528 5530
subst 5493 5286 5499 5516 5531
subst 5500 10 5499 5532 5530
+ 8 192
+ 20 1383
= 5535 0
+ 20 192
= 5537 5512
+ 96 11
+ 8 97
= 5539 5540
all 5541
spec 37 8 245
spec 5542 54 5543
spec 5538 0 5544
subst 5536 5287 5499 5510 5545
= 5490 28
refl 5476
law 5548
subst 5547 147 192 5128 5549
subst 5491 5534 5499 5546 5550
subst 5491 5499 10 5533 5551
subst 5491 10 1267 5498 5552
mp 5477 5489 5553
mp 5441 5475 5554
mp 83 245 5555
intro 5556
gen 5557
mp 141 245 5558
intro 5559
dne 5560
intro 5561
gen 5562
mp 144 5473 5563
intro 5564
= 229 130
imp 5566 83
all 5567
imp 5568 83
spec 5567 0 245
+ 228 8
= 5571 147
= 0 119
refl 28
law 5574
subst 5573 28 8 245 5575
subst 5241 8 28 5576 5243
= 5571 0
+ 54 45
s 28
s 119
= 0 5581
= 5581 0
+ 45 54
+ 8 96
+ 5585 54
= 5586 0
+ 0 1586
= 5534 5287
spec 37 0 245
spec 36 54 5590
spec 5589 20 5591
+ 0 263
+ 8 279
= 5594 11
= 97 5139
spec 18 20 245
spec 5596 54 5597
refl 5593
law 5599
subst 5595 263 1586 5598 5600
+ 5585 0
= 5602 5540
spec 26 0 245
spec 25 20 5604
spec 5603 54 5605
subst 5587 5593 5588 5601 5606
subst 5587 5588 5579 5592 5607
s 45
= 0 5586
+ 45 1
s 5611
+ 5585 1
s 5613
= 5614 147
add0 45
law 5616
refl 5612
law 5618
subst 5615 5611 45 5617 5619
addS 45 1
law 5621
subst 5587 5612 5609 5620 5622
refl 5584
law 5624
subst 5610 5584 5609 5623 5625
= 5581 147
spec 5596 0 5597
refl 5580
law 5629
subst 5627 28 45 5628 5630
subst 5583 5609 5584 5626 5631
subst 5583 5584 5579 5608 5632
subst 5582 5580 5579 5633 5630
+ 657 8
= 5635 0
+ 54 119
= 5637 192
refl 5512
law 5639
subst 5638 28 45 5628 5640
= 5280 5253
spec 5289 20 5290
spec 5642 0 5643
subst 5636 5512 5579 5641 5644
= 5571 16
= 0 279
= 5299 147
refl 5519
law 5649
subst 5648 3827 20 3829 5650
addS 20 1
law 5652
subst 961 5519 130 5651 5653
refl 263
law 5655
subst 5647 263 130 5654 5656
subst 2742 263 1586 5598 5657
refl 131
law 5659
subst 5646 130 1586 5658 5660
subst 5578 5511 5579 5645 5661
subst 5578 5579 5580 5634 5662
subst 5572 28 8 5577 5663
mp 132 5570 5664
intro 5665
mp 5569 245 5666
intro 5667
gen 5668
mp 91 245 5669
intro 5670
dne 5671
intro 5672
gen 5673
gen 5674
mp 138 5565 5675
intro 5676
+ 203 96
+ 5678 0
= 5679 117
imp 5680 83
all 5681
imp 5682 83
+ 202 111
+ 5684 0
= 5685 5678
imp 5686 83
all 5687
imp 5688 83
+ 5678 11
= 5690 117
spec 5687 11 245
+ 5684 21
= 5693 5139
= 0 203
= 0 967
refl 3011
law 5697
subst 5696 3011 111 245 5698
refl 111
law 5700
subst 5695 111 3011 5699 5701
= 5693 2561
= 0 5254
refl 97
law 5705
subst 5704 97 20 245 5706
subst 5232 20 97 5707 5238
= 5693 0
+ 96 203
+ 8 5710
+ 0 5711
+ 3011 97
+ 967 5254
= 0 5714
= 5714 0
+ 8 203
+ 5717 5139
+ 20 202
+ 8 111
+ 5719 5720
= 5721 0
+ 0 5710
+ 8 5723
spec 5542 0 5543
spec 35 5710 5725
+ 203 5139
+ 8 5727
+ 202 5720
+ 20 5729
= 5730 28
= 5729 0
+ 0 5678
+ 8 5684
= 5734 11
+ 0 202
= 2556 5736
spec 18 203 245
spec 5737 96 5738
refl 5733
law 5740
subst 5735 5678 5710 5739 5741
+ 394 11
+ 8 2570
= 5743 5744
all 5745
spec 37 203 245
spec 5746 0 5747
spec 5043 96 5748
subst 5732 5733 5723 5742 5749
refl 5728
law 5751
subst 5731 5727 5723 5750 5752
+ 5719 0
+ 20 2556
= 5754 5755
+ 119 0
= 5757 5539
all 5758
spec 26 8 245
spec 5759 203 5760
spec 5756 5139 5761
subst 5722 5728 5724 5753 5762
subst 5722 5724 5712 5726 5763
+ 5717 97
+ 5719 5254
= 5766 5754
refl 5765
law 5768
subst 5767 97 5139 5259 5769
+ 0 5254
= 5714 5771
spec 5737 8 5738
refl 5713
law 5774
subst 5772 3011 5717 5773 5775
subst 5716 5765 5718 5770 5776
subst 5716 5718 5712 5764 5777
subst 5715 5713 5712 5778 5775
+ 5710 16
+ 111 202
+ 5781 5133
= 5782 0
+ 0 5717
+ 96 5784
+ 8 5719
+ 111 5786
= 5787 0
+ 96 5717
+ 0 5789
+ 111 5719
+ 8 5791
= 5792 11
+ 111 28
+ 20 112
= 5794 5795
spec 5269 8 5270
spec 5796 203 5797
refl 5790
law 5799
subst 5793 5789 5711 5798 5800
+ 111 11
+ 8 112
= 5802 5803
spec 5269 0 5270
spec 5804 5717 5805
subst 5788 5790 5712 5801 5806
+ 203 16
+ 96 5808
+ 202 5133
+ 111 5810
= 5811 112
= 5810 0
+ 0 3011
+ 8 967
= 5815 11
refl 5814
law 5817
subst 5816 3011 5717 5773 5818
spec 5043 8 5748
subst 5813 5814 5784 5819 5820
refl 5809
law 5822
subst 5812 5808 5784 5821 5823
+ 5781 0
+ 111 2556
= 5825 5826
+ 3011 0
= 5828 5266
all 5829
spec 26 96 245
spec 5830 203 5831
spec 5827 16 5832
subst 5783 5809 5785 5824 5833
subst 5783 5785 5712 5807 5834
+ 5710 11
+ 5781 21
= 5837 5825
refl 5836
law 5839
subst 5838 11 16 5507 5840
+ 0 21
= 5693 5842
refl 5690
law 5844
subst 5843 5678 5710 5739 5845
subst 5709 5836 5780 5841 5846
subst 5709 5780 5712 5835 5847
subst 5709 5712 5713 5779 5848
subst 5703 97 20 5708 5849
subst 5694 3011 111 5702 5850
mp 5691 5692 5851
intro 5852
mp 5689 245 5853
intro 5854
gen 5855
mp 100 245 5856
intro 5857
dne 5858
mp 5683 245 5859
intro 5860
gen 5861
mp 115 245 5862
intro 5863
dne 5864
intro 5865
intro 5866
gen 5867
gen 5868
gen 5869
gen 5870
mp 129 5677 5871
intro 5872
= 112 20
imp 5874 83
all 5875
imp 5876 83
= 2539 96
imp 5878 83
all 5879
imp 5880 83
= 5802 20
spec 5879 11 245
+ 203 21
= 5884 0
= 5884 16
= 0 111
= 0 3805
refl 5254
law 5889
subst 5888 5254 96 245 5890
refl 96
law 5892
subst 5887 96 5254 5891 5893
+ 0 5720
+ 5254 0
+ 3805 8
= 0 5897
= 5897 0
+ 5720 0
+ 20 203
+ 5901 8
= 5902 0
+ 8 5067
spec 35 111 5725
+ 20 3011
= 5906 28
spec 4944 0 4945
refl 5803
law 5909
subst 5907 112 5067 5908 5910
+ 5901 0
+ 20 2539
= 5912 5913
spec 5759 111 5760
spec 5914 0 5915
subst 5903 5803 5904 5911 5916
subst 5903 5904 5895 5905 5917
= 5897 16
spec 4944 8 4945
refl 5896
law 5921
subst 5919 5254 5720 5920 5922
subst 5899 5900 5895 5918 5923
subst 5898 5896 5895 5924 5922
+ 111 16
+ 203 5133
= 5927 0
+ 8 3805
= 5929 11
refl 5771
law 5931
subst 5930 5254 5720 5920 5932
spec 5044 0 5045
spec 5268 8 5934
subst 5928 5771 5895 5933 5935
= 5884 2539
refl 5802
law 5938
subst 5937 11 16 5507 5939
subst 5885 5926 5895 5936 5940
subst 5885 5895 5896 5925 5941
subst 5886 5254 96 5894 5942
subst 5885 97 20 5708 5943
mp 5882 5883 5944
intro 5945
mp 5881 245 5946
intro 5947
gen 5948
mp 100 245 5949
intro 5950
dne 5951
mp 5877 245 5952
intro 5953
gen 5954
mp 100 245 5955
intro 5956
dne 5957
intro 5958
intro 5959
gen 5960
gen 5961
gen 5962
mp 110 5873 5963
intro 5964
= 1267 0
spec 90 1 245
= 3827 0
subst 5968 8 0 245 1269
mp 5966 5967 5969
intro 5970
intro 5971
gen 5972
gen 5973
mp 95 5965 5974
intro 5975
spec 84 0 245
mp 6 5977 5102
intro 5978
gen 5979
mp 87 5976 5980
intro 5981
* 184 8
= 5983 0
* 0 21
* 8 184
= 5986 0
* 0 20
+ 5988 64
* 8 96
* 8 20
+ 5990 5991
= 5992 0
+ 70 64
+ 4903 5991
= 5995 4905
spec 66 0 245
spec 65 8 5997
refl 5994
law 5999
subst 5996 64 59 5998 6000
+ 0 5991
= 5992 6002
spec 65 20 5997
refl 5989
law 6005
subst 6003 5988 70 6004 6006
subst 5993 5994 77 6001 6007
* 8 97
+ 5990 59
= 6009 6010
spec 74 0 245
spec 73 20 6012
spec 6011 8 6013
subst 5987 5989 77 6008 6014
* 184 0
* 0 184
= 6016 6017
spec 66 21 245
spec 6018 0 6019
subst 5984 5985 77 6015 6020
gen 6021
gen 6022
gen 6023
mp 81 5982 6024
intro 6025
* 20 5476
* 20 147
+ 69 6028
= 6027 6029
imp 72 6030
all 6031
* 8 2
* 8 1
+ 59 6034
= 6033 6035
ind 72
* 20 1267
= 6038 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6042 6043
* 20 1
= 0 6045
mul0 8
law 6047
refl 6034
law 6049
subst 6046 6034 1 6048 6050
refl 6041
law 6052
subst 6044 1 6034 6051 6053
= 0 6042
add0 59
law 6056
subst 6055 6041 59 6057 6053
subst 6040 6041 6035 6054 6058
= 6038 70
refl 6033
law 6061
subst 6060 2 0 1601 6062
subst 6039 59 6035 6059 6063
mp 6036 6037 6064
* 96 5490
= 6066 0
* 20 12
s 21
* 96 6069
= 6070 0
+ 68 20
* 96 21
+ 6073 96
= 6074 0
+ 71 20
* 96 20
+ 6077 4903
+ 6078 96
= 6079 0
+ 70 20
+ 69 6081
+ 4903 96
+ 6077 6083
+ 6077 0
= 6084 6085
* 96 9
= 0 6087
mulS 20 0
law 6089
refl 6028
law 6091
subst 6088 6028 6081 6090 6092
refl 6082
law 6094
subst 6086 6081 6028 6093 6095
+ 6078 0
+ 6077 4905
= 6097 6098
* 111 96
+ 6100 8
+ 6101 0
+ 6100 11
= 6102 6103
all 6104
spec 26 69 245
spec 6105 70 6106
spec 6099 20 6107
subst 6080 6082 6029 6096 6108
= 6074 5139
refl 6072
law 6111
subst 6110 68 71 245 6112
subst 6075 6076 6029 6109 6113
mulS 20 11
law 6115
subst 6071 6072 6029 6114 6116
* 96 0
= 6066 6118
addS 8 0
law 6120
refl 6027
law 6122
subst 6119 5476 12 6121 6123
subst 6067 6068 6029 6117 6124
intro 6125
gen 6126
mp 6032 6065 6127
gen 6128
gen 6129
mp 75 6026 6130
intro 6131
* 8 147
* 147 8
= 6133 6134
imp 65 6135
all 6136
* 0 1
= 6138 51
ind 65
= 6034 0
= 0 339
refl 51
law 6143
subst 6142 51 1 1045 6144
mul0 0
law 6146
subst 6141 1 51 6145 6147
mp 6139 6140 6148
* 20 9
= 6150 0
+ 59 8
+ 69 20
= 6153 0
+ 64 8
* 9 20
= 0 6156
spec 62 0 245
spec 61 8 6158
refl 6134
law 6160
subst 6157 6134 6155 6159 6161
= 6153 45
refl 6152
law 6164
subst 6163 59 64 245 6165
subst 6154 6155 6134 6162 6166
mulS 8 0
law 6168
subst 6151 6152 6134 6167 6169
intro 6170
gen 6171
mp 6137 6149 6172
gen 6173
mp 67 6132 6174
intro 6175
* 9 147
+ 6133 147
= 6177 6178
imp 61 6179
all 6180
* 147 1
+ 6138 1
= 6182 6183
ind 61
* 9 1
= 6186 0
+ 6034 1
= 0 6188
add0 6138
law 6190
refl 6183
law 6192
subst 6189 6183 6138 6191 6193
= 0 6034
refl 6138
law 6196
subst 6195 6138 1 6147 6197
subst 1861 6138 6183 6194 6198
mul0 147
law 6200
subst 6187 1 6183 6199 6201
mp 6184 6185 6202
* 130 9
= 6204 0
+ 58 9
* 130 8
+ 6207 130
= 6208 0
+ 60 9
+ 69 8
+ 6211 130
= 6212 0
+ 60 8
s 6214
+ 6211 20
s 6216
= 6217 0
+ 6152 0
s 6219
+ 6153 8
s 6221
= 6222 0
+ 6152 147
+ 6153 9
= 6225 5478
= 0 6150
refl 6133
law 6228
subst 6227 6133 6152 6169 6229
refl 6224
law 6231
subst 6226 6152 6133 6230 6232
= 0 6225
addS 6152 0
law 6235
subst 6234 6224 6220 6236 6232
subst 6223 6224 6178 6233 6237
= 6217 147
+ 6211 0
+ 6043 8
= 6240 6241
+ 6077 8
+ 6243 0
+ 6085 8
= 6244 6245
all 6246
spec 32 59 245
spec 6247 0 6248
spec 6242 8 6249
refl 6215
law 6251
subst 6239 6214 6219 6250 6252
subst 6218 6220 6178 6238 6253
addS 60 8
law 6255
subst 6213 6215 6178 6254 6256
= 6208 5482
refl 6206
law 6259
subst 6258 58 60 245 6260
subst 6209 6210 6178 6257 6261
mulS 9 0
law 6263
subst 6205 6206 6178 6262 6264
intro 6265
gen 6266
mp 6181 6203 6267
gen 6268
mp 63 6176 6269
intro 6270
* 54 147
= 6272 147
imp 56 6273
all 6274
* 54 1
= 6276 1
ind 56
mul0 54
law 6279
mp 6277 6278 6280
* 54 9
= 6282 0
+ 323 54
= 6284 0
s 3606
+ 323 1
s 6287
= 6288 0
s 55
s 323
= 6291 147
refl 6290
law 6293
subst 6292 55 0 245 6294
= 6288 147
add0 55
law 6297
refl 6286
law 6299
subst 6296 3606 55 6298 6300
subst 6289 6290 147 6295 6301
addS 55 1
law 6303
subst 6285 6286 147 6302 6304
mulS 54 0
law 6306
subst 6283 3356 147 6305 6307
intro 6308
gen 6309
mp 6275 6281 6310
mp 57 6271 6311
intro 6312
* 1 147
= 6314 1
imp 52 6315
all 6316
* 1 1
= 6318 1
ind 52
mul0 1
law 6321
mp 6319 6320 6322
* 1 9
= 6324 0
+ 339 1
= 6326 0
add0 51
law 6328
subst 6327 51 1 245 6329
mulS 1 0
law 6331
subst 6325 916 1 6330 6332
intro 6333
gen 6334
mp 6317 6323 6335
mp 53 6313 6336
intro 6337
= 97 28
= 96 20
imp 6339 6340
= 112 11
imp 6342 1249
all 6343
spec 43 20 245
spec 6344 8 6345
spec 6341 0 6346
= 119 0
= 5585 0
spec 17 8 5116
subst 6349 16 11 6350 245
subst 6348 45 11 6351 5628
mp 39 6347 6352
intro 6353
gen 6354
gen 6355
gen 6356
mp 50 6338 6357
intro 6358
+ 20 147
= 6360 5476
imp 6361 40
imp 41 6362
all 6363
= 1267 2
imp 6365 88
ind 41
subst 5968 2 0 1601 245
subst 183 1267 0 6368 5497
intro 6369
mp 6366 6367 6370
= 5580 12
inj 28 11
law 6373
+ 96 9
= 6375 0
subst 6376 5476 12 6121 245
= 0 6375
addS 20 0
law 6379
refl 6360
law 6381
subst 6378 6360 5580 6380 6382
subst 5583 6360 12 6377 6383
mp 6372 6374 6384
mp 39 245 6385
intro 6386
intro 6387
gen 6388
mp 6364 6371 6389
gen 6390
gen 6391
mp 44 6359 6392
intro 6393
+ 96 21
= 6395 0
+ 184 8
= 6397 0
+ 5133 0
+ 5134 0
+ 20 97
= 6400 6401
spec 5759 20 5760
spec 6402 0 6403
= 6397 16
spec 5596 8 5597
refl 22
law 6407
subst 6405 21 5133 6406 6408
subst 6398 6399 34 6404 6409
= 0 6397
+ 184 0
+ 96 28
= 6412 6413
= 5896 5802
all 6415
spec 26 20 245
spec 6416 8 6417
spec 6414 0 6418
subst 6411 22 23 6419 6408
subst 6396 22 34 6410 6420
gen 6421
gen 6422
gen 6423
mp 38 6394 6424
intro 6425
+ 20 16
+ 119 20
= 0 6428
spec 6416 0 6417
spec 5758 8 6430
refl 29
law 6432
subst 6429 29 6427 6431 6433
= 6395 97
refl 23
law 6436
subst 6435 11 16 5507 6437
subst 6396 6427 29 6434 6438
subst 6398 23 29 6439 6419
gen 6440
gen 6441
gen 6442
mp 33 6426 6443
intro 6444
+ 21 147
+ 20 5476
= 6446 6447
imp 24 6448
all 6449
+ 11 1
+ 8 2
= 6451 6452
ind 24
+ 21 1
= 6455 0
= 21 28
= 0 1267
refl 2
law 6459
subst 6458 2 0 1601 6460
refl 11
law 6462
subst 6457 0 2 6461 6463
add0 11
law 6465
subst 6456 11 6452 6464 6466
mp 6453 6454 6467
+ 184 9
= 6469 0
s 22
s 6397
= 6472 0
s 23
s 6395
= 6475 0
+ 20 12
+ 96 6069
= 6478 97
= 0 5490
subst 6480 5476 12 6121 5549
refl 6477
law 6482
subst 6479 12 5476 6481 6483
= 0 6478
addS 20 11
law 6486
subst 6485 6477 6474 6487 6483
subst 6476 6477 6447 6484 6488
= 6472 147
refl 6471
law 6491
subst 6490 22 23 245 6492
subst 6473 6474 6447 6489 6493
addS 21 0
law 6495
subst 6470 6471 6447 6494 6496
intro 6497
gen 6498
mp 6450 6468 6499
gen 6500
gen 6501
mp 27 6445 6502
intro 6503
+ 147 8
= 5476 6505
imp 17 6506
all 6507
= 2 5
ind 17
= 0 1261
refl 5
law 6512
subst 6511 5 0 5102 6513
subst 5966 0 5 6514 1601
mp 6509 6510 6515
= 6069 0
s 16
+ 9 20
= 0 6519
spec 14 0 245
spec 13 8 6521
refl 6505
law 6523
subst 6520 6505 6518 6522 6524
= 6069 147
refl 12
law 6527
subst 6526 11 16 245 6528
subst 6517 6518 6505 6525 6529
subst 5491 12 6505 6530 6121
intro 6531
gen 6532
mp 6508 6516 6533
gen 6534
mp 19 6504 6535
intro 6536
+ 9 147
s 5476
= 6538 6539
imp 13 6540
all 6541
+ 147 1
= 6543 5118
ind 13
+ 9 1
= 6546 0
subst 5443 0 2 6461 5465
add0 147
law 6549
subst 6547 147 5118 6548 6550
mp 6544 6545 6551
+ 130 9
= 6553 0
s 10
s 5492
= 6556 0
s 12
s 6069
= 6559 147
refl 6558
law 6561
subst 6560 12 5476 6481 6562
= 6556 147
refl 6555
law 6565
subst 6564 10 12 245 6566
subst 6557 6558 6539 6563 6567
addS 9 0
law 6569
subst 6554 6555 6539 6568 6570
intro 6571
gen 6572
mp 6542 6552 6573
gen 6574
mp 15 6537 6575
intro 6576
+ 1 147
= 6578 147
imp 6 6579
all 6580
ind 6
mp 536 6582 1000
+ 1 9
= 6584 0
s 5
s 1261
= 6587 147
refl 6586
law 6589
subst 6588 5 0 245 6590
addS 1 0
law 6592
subst 6585 6586 147 6591 6593
intro 6594
gen 6595
mp 6581 6583 6596
mp 7 6577 6597
intro 6598
gen 1601
mp 4 6599 6600"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (Nat.succ 0)) = n0) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n1) → False)) → False) → ((n3 + (Nat.succ 0)) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = n2) → False)) → False) → (n3 = n1)) → False)) → False) → (((n4 + (Nat.succ 0)) = n1) → (((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((n2 + (Nat.succ 0)) = n0) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = n1)) → ((n3 + (Nat.succ 0)) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n2)) → (n3 = n1))) → (((n4 + (Nat.succ 0)) = n1) → ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = n4)))))))))) :=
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
