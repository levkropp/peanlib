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
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
s 11
+ 10 12
v n2
= 13 14
imp 9 15
+ 4 2
= 17 0
imp 18 6
all 19
imp 20 6
= 10 14
imp 21 22
imp 23 6
imp 16 24
imp 25 6
s 14
+ 27 2
= 28 1
imp 29 6
all 30
imp 31 6
= 2 10
imp 32 33
= 3 14
imp 35 6
all 36
imp 37 6
s 10
= 2 39
imp 38 40
imp 41 6
imp 34 42
imp 43 6
s 4
= 14 45
imp 46 6
= 2 14
imp 47 48
imp 44 49
imp 26 50
all 51
all 52
all 53
all 54"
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
s 111
+ 228 0
= 229 96
imp 230 83
all 231
imp 232 83
+ 8 54
= 234 20
imp 233 235
= 97 111
imp 237 83
all 238
imp 239 83
= 8 20
imp 240 241
= 131 228
imp 243 83
all 244
imp 245 83
= 0 8
imp 246 247
= 229 20
imp 249 83
all 250
imp 251 83
= 0 9
imp 252 253
imp 233 83
= 0 20
hyp
= 11 96
imp 258 83
all 259
imp 260 83
spec 173 0 257
spec 172 20 262
s 96
+ 264 0
= 265 8
imp 266 83
all 267
imp 268 83
imp 269 83
= 229 8
imp 271 83
all 272
imp 273 83
imp 274 83
= 11 111
imp 276 83
all 277
imp 278 83
imp 275 279
spec 184 20 257
spec 280 0 281
+ 188 8
s 283
+ 284 0
= 285 283
imp 286 83
all 287
imp 288 83
spec 143 22 257
+ 21 264
+ 291 0
= 292 283
imp 293 83
all 294
imp 295 83
= 285 291
imp 297 83
all 298
imp 299 83
+ 210 20
s 301
+ 302 0
+ 188 228
= 303 304
imp 305 83
all 306
imp 307 83
+ 304 0
= 309 8
imp 310 83
all 311
imp 312 83
= 303 8
imp 314 83
all 315
imp 316 83
imp 313 317
imp 308 318
+ 207 111
+ 320 96
s 321
+ 322 0
= 323 20
imp 324 83
all 325
imp 326 83
= 323 8
imp 328 83
all 329
imp 330 83
imp 92 331
imp 327 332
all 333
+ 11 130
s 22
spec 109 336 257
spec 334 335 337
spec 319 22 338
+ 336 1
= 340 335
spec 298 1 257
+ 284 1
= 343 0
* 54 8
* 54 20
* 1 96
+ 347 54
+ 346 348
+ 345 349
+ 55 350
= 0 291
= 291 0
+ 347 1
+ 199 354
+ 345 355
+ 55 356
* 1 8
+ 358 349
+ 51 359
+ 357 360
+ 356 359
= 362 350
+ 54 1
= 364 54
* 1 111
+ 366 1
+ 347 367
+ 346 368
* 54 96
+ 366 54
+ 370 371
+ 199 372
+ 369 373
+ 346 372
= 374 375
+ 55 369
+ 51 373
+ 377 378
+ 55 375
= 379 380
imp 376 381
imp 365 382
* 1 207
+ 384 1
+ 366 385
+ 370 386
* 54 111
+ 384 54
+ 388 389
+ 347 390
+ 387 391
= 392 8
+ 55 387
+ 51 391
+ 394 395
+ 55 8
= 396 397
imp 393 398
imp 365 399
all 400
= 364 20
* 1 206
+ 403 1
+ 384 404
+ 388 405
* 54 207
+ 403 54
+ 407 408
+ 366 409
+ 406 410
= 411 8
+ 55 406
+ 51 410
+ 413 414
= 415 217
imp 412 416
imp 402 417
all 418
all 419
v n7
* 1 421
+ 422 1
+ 403 423
+ 407 424
+ 425 96
= 426 8
+ 55 425
+ 51 96
+ 428 429
= 430 217
imp 427 431
imp 402 432
all 433
all 434
all 435
+ 55 111
+ 437 429
= 438 217
imp 211 439
imp 402 440
all 441
all 442
all 443
all 444
+ 54 207
= 446 20
+ 437 215
= 448 217
imp 211 449
imp 447 450
all 451
all 452
all 453
all 454
all 455
spec 226 54 257
spec 456 1 457
spec 445 356 458
spec 436 359 459
spec 420 54 460
spec 401 350 461
spec 383 0 462
spec 3 54 257
mp 365 463 464
+ 355 349
= 466 349
+ 368 372
= 468 372
+ 55 368
+ 51 372
+ 470 471
+ 55 372
= 472 473
imp 469 474
imp 365 475
+ 386 390
= 477 8
+ 55 386
+ 51 390
+ 479 480
= 481 397
imp 478 482
imp 365 483
all 484
+ 405 409
= 486 8
+ 55 405
+ 51 409
+ 488 489
= 490 217
imp 487 491
imp 402 492
all 493
all 494
+ 424 96
= 496 8
+ 55 424
+ 498 429
= 499 217
imp 497 500
imp 402 501
all 502
all 503
all 504
spec 445 355 458
spec 505 349 506
spec 495 54 507
spec 485 349 508
spec 476 8 509
mp 365 510 464
+ 354 348
= 512 348
+ 1 54
= 514 54
+ 367 371
= 516 371
+ 51 367
+ 55 371
+ 518 519
= 520 519
imp 517 521
imp 515 522
+ 385 389
= 524 8
+ 51 385
+ 55 389
+ 526 527
= 528 397
imp 525 529
imp 515 530
all 531
= 514 20
+ 404 408
= 534 8
+ 51 404
+ 55 408
+ 536 537
= 538 217
imp 535 539
imp 533 540
all 541
all 542
+ 423 96
= 544 8
+ 51 423
+ 55 96
+ 546 547
= 548 217
imp 545 549
imp 533 550
all 551
all 552
all 553
+ 51 111
+ 555 547
= 556 217
imp 211 557
imp 533 558
all 559
all 560
all 561
all 562
+ 1 207
= 564 20
+ 555 215
= 566 217
imp 211 567
imp 565 568
all 569
all 570
all 571
all 572
all 573
spec 226 1 257
spec 574 54 575
spec 563 354 576
spec 554 348 577
spec 543 54 578
spec 532 348 579
spec 523 20 580
spec 6 54 257
mp 515 581 582
+ 1 1
= 584 1
+ 51 1
+ 51 54
+ 586 587
= 588 587
imp 515 589
imp 585 590
= 514 8
+ 51 8
= 588 593
imp 592 594
imp 585 595
all 596
= 584 20
= 588 217
imp 592 599
imp 598 600
all 601
all 602
+ 1 96
= 604 8
+ 586 429
= 606 217
imp 605 607
imp 598 608
all 609
all 610
all 611
+ 555 429
= 613 217
imp 211 614
imp 598 615
all 616
all 617
all 618
all 619
spec 574 1 575
spec 620 1 621
spec 612 54 622
spec 603 1 623
spec 597 54 624
spec 591 96 625
spec 3 1 257
mp 585 626 627
mp 515 628 582
mp 513 583 629
mp 467 511 630
mp 363 465 631
= 130 360
= 11 357
+ 345 369
= 21 635
= 264 0
+ 635 0
= 291 638
imp 637 639
imp 636 640
= 188 8
= 228 0
= 304 11
imp 643 644
imp 642 645
all 646
= 301 11
imp 187 648
imp 211 649
all 650
all 651
spec 194 11 257
spec 652 130 653
spec 647 357 654
spec 641 360 655
= 21 0
+ 51 356
+ 358 355
+ 55 659
+ 658 660
+ 356 659
= 662 356
+ 199 368
+ 369 664
= 665 369
+ 51 369
+ 55 664
+ 667 668
= 669 377
imp 666 670
imp 515 671
+ 347 386
+ 387 673
= 674 8
+ 51 387
+ 55 673
+ 676 677
= 678 397
imp 675 679
imp 515 680
all 681
+ 366 405
+ 406 683
= 684 8
+ 51 406
+ 55 683
+ 686 687
= 688 217
imp 685 689
imp 533 690
all 691
all 692
+ 51 425
+ 694 547
= 695 217
imp 427 696
imp 533 697
all 698
all 699
all 700
spec 563 356 576
spec 701 659 702
spec 693 54 703
spec 682 356 704
spec 672 0 705
mp 515 706 582
+ 355 355
= 708 355
+ 368 368
= 710 368
+ 51 368
+ 470 712
= 713 470
imp 711 714
imp 365 715
+ 386 386
= 717 8
+ 51 386
+ 479 719
= 720 397
imp 718 721
imp 365 722
all 723
+ 405 405
= 725 8
+ 51 405
+ 488 727
= 728 217
imp 726 729
imp 402 730
all 731
all 732
spec 505 355 506
spec 733 54 734
spec 724 355 735
spec 716 8 736
mp 365 737 464
+ 354 354
= 739 354
+ 367 367
= 741 367
+ 518 518
= 743 518
imp 742 744
imp 585 745
+ 385 385
= 747 8
+ 526 526
= 749 593
imp 748 750
imp 585 751
all 752
+ 404 404
= 754 8
+ 536 536
= 756 217
imp 755 757
imp 598 758
all 759
all 760
+ 546 429
= 762 217
imp 545 763
imp 598 764
all 765
all 766
all 767
spec 620 354 621
spec 768 354 769
spec 761 1 770
spec 753 354 771
spec 746 20 772
mp 585 773 627
+ 586 586
= 775 586
imp 585 776
imp 585 777
= 584 8
= 775 593
imp 779 780
imp 585 781
all 782
= 775 217
imp 779 784
imp 598 785
all 786
all 787
spec 612 1 622
spec 788 1 789
spec 783 1 790
spec 778 96 791
mp 585 792 627
mp 585 793 627
mp 740 774 794
mp 709 738 795
mp 663 707 796
= 0 660
= 8 658
+ 358 369
= 20 800
+ 800 0
= 21 802
imp 88 803
imp 801 804
= 111 8
= 117 11
imp 187 807
imp 806 808
all 809
all 810
spec 194 8 257
spec 811 0 812
spec 192 658 813
spec 805 660 814
= 0 800
= 800 0
+ 1 8
spec 6 8 257
+ 1 356
+ 1 369
= 821 5
= 369 0
+ 8 1
add0 8
law 825
+ 8 355
+ 20 368
= 828 28
= 368 0
add0 1
law 831
+ 1 354
+ 1 367
= 834 5
= 367 0
= 367 2
spec 52 96 257
refl 354
law 839
subst 837 347 1 838 840
subst 836 584 1 832 841
refl 833
law 843
subst 835 354 1 842 844
+ 0 367
= 368 846
spec 52 20 257
refl 355
law 849
subst 847 199 1 848 850
subst 830 833 584 845 851
subst 830 584 1 832 852
refl 827
law 854
subst 829 355 1 853 855
+ 0 368
= 369 857
spec 56 8 257
refl 356
law 860
subst 858 345 8 859 861
subst 823 827 824 856 862
subst 823 824 8 826 863
refl 820
law 865
subst 822 356 8 864 866
+ 0 369
= 800 868
spec 52 0 257
refl 658
law 871
subst 869 51 1 870 872
subst 817 820 818 867 873
subst 817 818 8 819 874
subst 816 658 8 875 872
mp 799 815 876
+ 345 664
= 0 878
= 878 0
add0 0
law 881
+ 0 659
+ 8 664
= 884 11
= 664 0
+ 1 355
+ 1 368
= 888 5
refl 887
law 890
subst 889 355 1 853 891
= 664 857
spec 52 8 257
refl 659
law 895
subst 893 358 1 894 896
subst 886 887 584 892 897
subst 886 584 1 832 898
refl 883
law 900
subst 885 659 1 899 901
+ 0 664
= 878 903
spec 56 0 257
refl 660
law 906
subst 904 55 0 905 907
subst 880 883 2 902 908
subst 880 2 0 882 909
subst 879 660 0 910 907
mp 798 877 911
subst 657 661 357 797 912
mp 634 656 913
+ 54 20
+ 54 96
= 916 0
+ 199 348
+ 358 918
+ 51 919
+ 346 354
+ 358 921
+ 51 922
+ 920 923
+ 919 922
= 925 359
+ 347 371
+ 199 927
+ 370 367
+ 199 929
+ 928 930
= 931 373
+ 51 928
+ 51 930
+ 933 934
= 935 378
imp 932 936
imp 585 937
+ 366 389
+ 347 939
+ 388 385
+ 347 941
+ 940 942
= 943 8
+ 51 940
+ 51 942
+ 945 946
= 947 593
imp 944 948
imp 585 949
all 950
+ 384 408
+ 366 952
+ 407 404
+ 366 954
+ 953 955
= 956 8
+ 51 953
+ 51 955
+ 958 959
= 960 217
imp 957 961
imp 598 962
all 963
all 964
+ 422 54
+ 403 966
+ 384 967
+ 968 96
= 969 8
+ 51 968
+ 971 429
= 972 217
imp 970 973
imp 598 974
all 975
all 976
all 977
spec 620 919 621
spec 978 922 979
spec 965 1 980
spec 951 359 981
spec 938 0 982
mp 585 983 627
+ 918 921
= 985 349
+ 927 929
= 987 372
+ 51 927
+ 51 929
+ 989 990
= 991 471
imp 988 992
imp 585 993
+ 939 941
= 995 8
+ 51 939
+ 51 941
+ 997 998
= 999 593
imp 996 1000
imp 585 1001
all 1002
+ 952 954
= 1004 8
+ 51 952
+ 51 954
+ 1006 1007
= 1008 217
imp 1005 1009
imp 598 1010
all 1011
all 1012
+ 967 96
= 1014 8
+ 51 967
+ 1016 429
= 1017 217
imp 1015 1018
imp 598 1019
all 1020
all 1021
all 1022
spec 620 918 621
spec 1023 921 1024
spec 1013 1 1025
spec 1003 349 1026
spec 994 8 1027
mp 585 1028 627
+ 348 354
= 1030 348
+ 371 367
= 1032 371
+ 51 371
+ 55 367
+ 1034 1035
= 1036 519
imp 1033 1037
imp 515 1038
+ 389 385
= 1040 8
+ 51 389
+ 55 385
+ 1042 1043
= 1044 397
imp 1041 1045
imp 515 1046
all 1047
+ 408 404
= 1049 8
+ 51 408
+ 55 404
+ 1051 1052
= 1053 217
imp 1050 1054
imp 533 1055
all 1056
all 1057
+ 966 96
= 1059 8
+ 51 966
+ 1061 547
= 1062 217
imp 1060 1063
imp 533 1064
all 1065
all 1066
all 1067
spec 563 348 576
spec 1068 354 1069
spec 1058 54 1070
spec 1048 348 1071
spec 1039 20 1072
mp 515 1073 582
+ 587 586
= 1075 587
imp 365 1076
imp 585 1077
= 364 8
= 1075 593
imp 1079 1080
imp 585 1081
all 1082
= 1075 217
imp 1079 1084
imp 598 1085
all 1086
all 1087
= 916 8
+ 587 429
= 1090 217
imp 1089 1091
imp 598 1092
all 1093
all 1094
all 1095
spec 620 54 621
spec 1096 1 1097
spec 1088 1 1098
spec 1083 54 1099
spec 1078 96 1100
mp 585 1101 627
mp 365 1102 464
mp 1031 1074 1103
mp 986 1029 1104
mp 926 984 1105
= 20 923
= 54 920
+ 358 928
= 54 1109
= 96 0
+ 1109 0
= 916 1112
imp 1111 1113
imp 1110 1114
= 54 8
= 111 0
+ 54 111
= 1118 11
imp 1117 1119
imp 1116 1120
all 1121
= 915 11
imp 187 1123
imp 1116 1124
all 1125
all 1126
spec 194 54 257
spec 1127 20 1128
spec 1122 920 1129
spec 1115 923 1130
= 54 919
= 54 0
+ 358 0
= 54 1134
imp 1133 1135
spec 204 0 257
spec 203 54 1137
spec 1136 919 1138
= 54 918
= 54 200
imp 1133 1141
+ 347 0
= 8 1143
imp 88 1144
all 1145
spec 204 8 257
spec 1146 54 1147
spec 1142 918 1148
= 54 348
= 54 1143
imp 1133 1151
+ 366 0
= 8 1153
imp 88 1154
all 1155
spec 204 20 257
spec 1156 54 1157
spec 1152 348 1158
= 54 54
= 54 1153
imp 1133 1161
+ 384 0
= 8 1163
imp 88 1164
all 1165
spec 204 96 257
spec 1166 54 1167
spec 1162 54 1168
refl 54
law 1170
mp 1160 1169 1171
mp 1150 1159 1172
mp 1140 1149 1173
mp 1132 1139 1174
mp 1108 1131 1175
+ 358 930
= 0 1177
= 1177 0
+ 1 20
spec 6 20 257
+ 1 922
+ 1 930
= 1183 5
= 930 0
+ 1 921
+ 1 929
= 1187 5
= 929 0
+ 20 1
add0 20
law 1191
+ 20 354
+ 96 367
= 1194 97
refl 1193
law 1196
subst 1195 354 1 842 1197
= 929 846
spec 56 20 257
refl 921
law 1201
subst 1199 346 20 1200 1202
subst 1189 1193 1190 1198 1203
subst 1189 1190 20 1192 1204
refl 1186
law 1206
subst 1188 921 20 1205 1207
+ 0 929
= 930 1209
refl 922
law 1211
subst 1210 358 1 894 1212
subst 1185 1186 1180 1208 1213
subst 1185 1180 20 1181 1214
refl 1182
law 1216
subst 1184 922 20 1215 1217
+ 0 930
= 1177 1219
refl 923
law 1221
subst 1220 51 1 870 1222
subst 1179 1182 1180 1218 1223
subst 1179 1180 20 1181 1224
subst 1178 923 20 1225 1222
mp 1107 1176 1226
subst 917 924 360 1106 1227
spec 197 20 257
subst 637 915 360 1228 1229
mp 633 914 1230
subst 353 361 351 632 1231
refl 335
law 1233
subst 352 335 351 1232 1234
+ 51 659
+ 351 1236
+ 350 659
= 1238 350
+ 375 664
= 1240 375
+ 51 664
+ 380 1242
= 1243 380
imp 1241 1244
imp 365 1245
+ 370 390
+ 1247 673
= 1248 8
+ 55 1247
+ 51 673
+ 1250 1251
= 1252 397
imp 1249 1253
imp 365 1254
all 1255
+ 388 409
+ 1257 683
= 1258 8
+ 55 1257
+ 51 683
+ 1260 1261
= 1262 217
imp 1259 1263
imp 402 1264
all 1265
all 1266
* 54 206
+ 1268 966
+ 407 1269
+ 1270 96
= 1271 8
+ 55 1270
+ 1273 429
= 1274 217
imp 1272 1275
imp 402 1276
all 1277
all 1278
all 1279
spec 445 350 458
spec 1280 659 1281
spec 1267 54 1282
spec 1256 350 1283
spec 1246 0 1284
mp 365 1285 464
+ 349 355
= 1287 349
+ 372 368
= 1289 372
+ 473 712
= 1291 473
imp 1290 1292
imp 365 1293
+ 390 386
= 1295 8
+ 55 390
+ 1297 719
= 1298 397
imp 1296 1299
imp 365 1300
all 1301
+ 409 405
= 1303 8
+ 55 409
+ 1305 727
= 1306 217
imp 1304 1307
imp 402 1308
all 1309
all 1310
+ 1269 96
= 1312 8
+ 55 1269
+ 1314 429
= 1315 217
imp 1313 1316
imp 402 1317
all 1318
all 1319
all 1320
spec 445 349 458
spec 1321 355 1322
spec 1311 54 1323
spec 1302 349 1324
spec 1294 8 1325
mp 365 1326 464
+ 519 518
= 1328 519
imp 1033 1329
imp 365 1330
+ 527 526
= 1332 397
imp 1041 1333
imp 365 1334
all 1335
+ 537 536
= 1337 217
imp 1050 1338
imp 402 1339
all 1340
all 1341
+ 55 966
+ 1343 429
= 1344 217
imp 1060 1345
imp 402 1346
all 1347
all 1348
all 1349
spec 445 348 458
spec 1350 354 1351
spec 1342 54 1352
spec 1336 348 1353
spec 1331 20 1354
mp 365 1355 464
mp 1031 1356 1103
mp 1288 1327 1357
mp 1239 1286 1358
= 1 1236
= 336 351
+ 345 375
= 284 1362
= 1 0
+ 1362 0
= 343 1365
imp 1364 1366
imp 1363 1367
= 302 8
+ 302 1
= 1370 11
imp 1364 1371
imp 1369 1372
all 1373
= 322 8
+ 322 20
= 1376 11
imp 187 1377
imp 1375 1378
all 1379
all 1380
spec 194 336 257
spec 1381 1 1382
spec 1374 351 1383
spec 1368 1236 1384
= 284 0
+ 54 22
+ 54 283
= 1388 0
+ 345 921
+ 55 1390
+ 920 1391
+ 919 1390
= 1393 350
+ 346 929
+ 928 1395
= 1396 375
+ 55 1395
+ 933 1398
= 1399 380
imp 1397 1400
imp 515 1401
+ 370 941
+ 940 1403
= 1404 8
+ 55 1403
+ 945 1406
= 1407 397
imp 1405 1408
imp 515 1409
all 1410
+ 388 954
+ 953 1412
= 1413 8
+ 55 1412
+ 958 1415
= 1416 217
imp 1414 1417
imp 533 1418
all 1419
all 1420
+ 971 547
= 1422 217
imp 970 1423
imp 533 1424
all 1425
all 1426
all 1427
spec 563 919 576
spec 1428 1390 1429
spec 1421 54 1430
spec 1411 350 1431
spec 1402 0 1432
mp 515 1433 582
+ 55 929
+ 989 1435
= 1436 473
imp 988 1437
imp 515 1438
+ 55 941
+ 997 1440
= 1441 397
imp 996 1442
imp 515 1443
all 1444
+ 55 954
+ 1006 1446
= 1447 217
imp 1005 1448
imp 533 1449
all 1450
all 1451
+ 1016 547
= 1453 217
imp 1015 1454
imp 533 1455
all 1456
all 1457
all 1458
spec 563 918 576
spec 1459 921 1460
spec 1452 54 1461
spec 1445 349 1462
spec 1439 8 1463
mp 515 1464 582
mp 986 1465 1104
mp 1394 1434 1466
= 22 1391
= 283 0
= 1388 1112
imp 1469 1470
imp 1110 1471
= 301 0
+ 54 301
= 1474 11
imp 1473 1475
imp 1116 1476
all 1477
spec 1127 22 1128
spec 1478 920 1479
spec 1472 1391 1480
mp 1108 1481 1175
+ 51 1390
+ 1483 660
+ 1390 659
= 1485 1390
+ 1395 664
= 1487 1395
+ 51 1395
+ 1489 668
= 1490 1398
imp 1488 1491
imp 515 1492
+ 1403 673
= 1494 8
+ 51 1403
+ 1496 677
= 1497 397
imp 1495 1498
imp 515 1499
all 1500
+ 1412 683
= 1502 8
+ 51 1412
+ 1504 687
= 1505 217
imp 1503 1506
imp 533 1507
all 1508
all 1509
+ 1268 423
+ 407 1511
+ 1512 96
= 1513 8
+ 51 1512
+ 1515 547
= 1516 217
imp 1514 1517
imp 533 1518
all 1519
all 1520
all 1521
spec 563 1390 576
spec 1522 659 1523
spec 1510 54 1524
spec 1501 1390 1525
spec 1493 0 1526
mp 515 1527 582
+ 921 355
= 1529 921
+ 929 368
= 1531 929
+ 1435 712
= 1533 1435
imp 1532 1534
imp 365 1535
+ 941 386
= 1537 8
+ 1440 719
= 1539 397
imp 1538 1540
imp 365 1541
all 1542
+ 954 405
= 1544 8
+ 1446 727
= 1546 217
imp 1545 1547
imp 402 1548
all 1549
all 1550
+ 1511 96
= 1552 8
+ 55 1511
+ 1554 429
= 1555 217
imp 1553 1556
imp 402 1557
all 1558
all 1559
all 1560
spec 445 921 458
spec 1561 355 1562
spec 1551 54 1563
spec 1543 921 1564
spec 1536 8 1565
mp 365 1566 464
+ 1035 518
= 1568 1035
imp 742 1569
imp 365 1570
+ 1043 526
= 1572 397
imp 748 1573
imp 365 1574
all 1575
+ 1052 536
= 1577 217
imp 755 1578
imp 402 1579
all 1580
all 1581
+ 55 423
+ 1583 429
= 1584 217
imp 545 1585
imp 402 1586
all 1587
all 1588
all 1589
spec 445 354 458
spec 1590 354 1591
spec 1582 54 1592
spec 1576 354 1593
spec 1571 20 1594
mp 365 1595 464
mp 740 1596 794
mp 1530 1567 1597
mp 1486 1528 1598
= 21 1483
+ 358 1395
= 188 1601
+ 1601 0
= 283 1603
imp 88 1604
imp 1602 1605
= 320 8
+ 320 20
= 1608 11
imp 187 1609
imp 1607 1610
all 1611
all 1612
spec 194 21 257
spec 1613 0 1614
spec 651 1483 1615
spec 1606 660 1616
= 188 0
+ 923 658
+ 922 356
= 1620 1390
+ 930 369
= 1622 1395
+ 934 667
= 1624 1489
imp 1623 1625
imp 585 1626
+ 942 387
= 1628 8
+ 946 676
= 1630 593
imp 1629 1631
imp 585 1632
all 1633
+ 955 406
= 1635 8
+ 959 686
= 1637 217
imp 1636 1638
imp 598 1639
all 1640
all 1641
+ 384 1511
+ 1643 96
= 1644 8
+ 51 1643
+ 1646 429
= 1647 217
imp 1645 1648
imp 598 1649
all 1650
all 1651
all 1652
spec 620 922 621
spec 1653 356 1654
spec 1642 1 1655
spec 1634 1390 1656
spec 1627 0 1657
mp 585 1658 627
+ 990 470
= 1660 1435
imp 1532 1661
imp 515 1662
+ 998 479
= 1664 397
imp 1538 1665
imp 515 1666
all 1667
+ 1007 488
= 1669 217
imp 1545 1670
imp 533 1671
all 1672
all 1673
+ 51 1511
+ 1675 547
= 1676 217
imp 1553 1677
imp 533 1678
all 1679
all 1680
all 1681
spec 563 921 576
spec 1682 355 1683
spec 1674 54 1684
spec 1668 921 1685
spec 1663 8 1686
mp 515 1687 582
mp 1530 1688 1597
mp 1621 1659 1689
= 96 1177
+ 1177 0
= 188 1692
imp 187 1693
imp 1691 1694
= 210 11
imp 1111 1696
imp 806 1697
all 1698
= 207 8
+ 207 20
= 1701 11
imp 187 1702
imp 1700 1703
all 1704
all 1705
spec 194 20 257
spec 1706 8 1707
spec 1699 923 1708
spec 1695 658 1709
mp 1107 1710 1226
mp 799 1711 876
subst 1618 1619 1483 1690 1712
mp 1600 1617 1713
mp 798 1714 911
subst 1469 1484 1391 1599 1715
mp 1468 1482 1716
subst 1389 1392 351 1467 1717
spec 197 22 257
subst 1386 1387 351 1718 1719
mp 1361 1385 1720
= 1 659
= 1 1134
imp 1364 1723
spec 203 1 1137
spec 1724 659 1725
= 1 355
= 1 200
imp 1364 1728
spec 1146 1 1147
spec 1729 355 1730
= 1 354
= 1 1143
imp 1364 1733
spec 1156 1 1157
spec 1734 354 1735
= 1 1
= 1 1153
imp 1364 1738
spec 1166 1 1167
spec 1739 1 1740
refl 1
law 1742
mp 1737 1741 1743
mp 1732 1736 1744
mp 1727 1731 1745
mp 1722 1726 1746
mp 1360 1721 1747
subst 344 1237 351 1359 1748
subst 344 351 335 1235 1749
mp 341 342 1750
intro 1751
mp 300 339 1752
= 22 188
imp 1754 83
all 1755
imp 1756 83
+ 188 0
= 1758 210
imp 1759 83
all 1760
imp 1761 83
+ 210 8
= 309 1763
imp 1764 83
all 1765
imp 1766 83
imp 274 1767
imp 1762 1768
+ 210 0
= 1770 320
imp 1771 83
all 1772
imp 1773 83
+ 301 0
+ 320 8
= 1775 1776
imp 1777 83
all 1778
imp 1779 83
imp 92 1780
imp 1774 1781
all 1782
+ 320 0
= 1784 96
imp 1785 83
all 1786
imp 1787 83
+ 1608 0
= 1789 119
imp 1790 83
all 1791
imp 1792 83
imp 92 1793
imp 1788 1794
all 1795
all 1796
spec 128 11 257
spec 1797 21 1798
spec 1783 130 1799
spec 1769 0 1800
= 28 96
imp 1802 83
all 1803
imp 1804 83
+ 111 8
= 1758 1806
imp 1807 83
all 1808
imp 1809 83
imp 92 1810
imp 240 1811
= 112 207
imp 1813 83
all 1814
imp 1815 83
+ 207 8
= 118 1817
imp 1818 83
all 1819
imp 1820 83
imp 92 1821
imp 1816 1822
all 1823
+ 207 0
= 1825 96
imp 1826 83
all 1827
imp 1828 83
+ 1701 0
= 1830 119
imp 1831 83
all 1832
imp 1833 83
imp 92 1834
imp 1829 1835
all 1836
all 1837
spec 128 8 257
spec 1838 20 1839
spec 1824 0 1840
spec 1812 8 1841
imp 187 105
spec 94 8 257
spec 1843 20 1844
mp 241 1845 257
mp 1805 1842 1846
spec 94 0 257
spec 93 8 1848
mp 247 1849 257
mp 158 1847 1850
mp 1757 1801 1851
mp 269 1852 257
mp 296 1753 1853
mp 289 290 1854
intro 1855
mp 270 282 1856
mp 261 263 1857
= 10 96
imp 1859 83
all 1860
imp 1861 83
imp 1862 83
spec 184 0 257
spec 183 20 1864
+ 21 96
s 1866
+ 1867 0
= 1868 1866
imp 1869 83
all 1870
imp 1871 83
+ 11 20
spec 143 1873 257
+ 188 9
+ 1875 0
= 1876 1866
imp 1877 83
all 1878
imp 1879 83
= 1868 1875
imp 1881 83
all 1882
imp 1883 83
+ 188 111
s 1885
+ 1886 0
+ 210 130
= 1887 1888
imp 1889 83
all 1890
imp 1891 83
+ 1888 0
= 1893 8
imp 1894 83
all 1895
imp 1896 83
= 1887 8
imp 1898 83
all 1899
imp 1900 83
imp 1897 1901
imp 1892 1902
+ 210 207
s 1904
+ 1905 0
= 1906 20
imp 1907 83
all 1908
imp 1909 83
= 1906 8
imp 1911 83
all 1912
imp 1913 83
imp 92 1914
imp 1910 1915
all 1916
+ 21 147
s 1873
spec 109 1919 257
spec 1917 1918 1920
spec 1903 1873 1921
+ 1919 1
= 1923 1918
spec 1882 1 257
+ 1867 1
= 1926 0
= 0 1875
= 1875 0
+ 55 919
+ 1483 1930
+ 1390 919
= 1932 350
+ 1395 928
= 1934 375
+ 55 928
+ 1489 1936
= 1937 380
imp 1935 1938
imp 515 1939
+ 1403 940
= 1941 8
+ 55 940
+ 1496 1943
= 1944 397
imp 1942 1945
imp 515 1946
all 1947
+ 1412 953
= 1949 8
+ 55 953
+ 1504 1951
= 1952 217
imp 1950 1953
imp 533 1954
all 1955
all 1956
spec 1522 919 1523
spec 1957 54 1958
spec 1948 350 1959
spec 1940 0 1960
mp 515 1961 582
+ 921 918
= 1963 349
+ 929 927
= 1965 372
+ 1435 989
= 1967 473
imp 1966 1968
imp 365 1969
+ 941 939
= 1971 8
+ 1440 997
= 1973 397
imp 1972 1974
imp 365 1975
all 1976
+ 954 952
= 1978 8
+ 1446 1006
= 1980 217
imp 1979 1981
imp 402 1982
all 1983
all 1984
spec 1561 918 1562
spec 1985 54 1986
spec 1977 349 1987
spec 1970 8 1988
mp 365 1989 464
+ 1035 1034
= 1991 519
imp 517 1992
imp 365 1993
+ 1043 1042
= 1995 397
imp 525 1996
imp 365 1997
all 1998
+ 1052 1051
= 2000 217
imp 535 2001
imp 402 2002
all 2003
all 2004
spec 1590 348 1591
spec 2005 54 2006
spec 1999 348 2007
spec 1994 20 2008
mp 365 2009 464
mp 513 2010 629
mp 1964 1990 2011
mp 1933 1962 2012
= 147 1930
= 9 0
= 1875 1603
imp 2015 2016
imp 1602 2017
= 130 0
= 1888 11
imp 2019 2020
imp 211 2021
all 2022
spec 1613 147 1614
spec 2023 1483 2024
spec 2018 1930 2025
mp 1600 2026 1713
+ 54 8
= 2028 0
+ 920 660
+ 919 659
= 2031 919
+ 928 664
= 2033 928
+ 933 668
= 2035 1936
imp 2034 2036
imp 515 2037
+ 940 673
= 2039 8
+ 945 677
= 2041 397
imp 2040 2042
imp 515 2043
all 2044
+ 953 683
= 2046 8
+ 958 687
= 2048 217
imp 2047 2049
imp 533 2050
all 2051
all 2052
spec 1428 659 1429
spec 2053 54 2054
spec 2045 919 2055
spec 2038 0 2056
mp 515 2057 582
+ 918 355
= 2059 918
+ 927 368
= 2061 927
+ 989 712
= 2063 989
imp 2062 2064
imp 585 2065
+ 939 386
= 2067 8
+ 997 719
= 2069 593
imp 2068 2070
imp 585 2071
all 2072
+ 952 405
= 2074 8
+ 1006 727
= 2076 217
imp 2075 2077
imp 598 2078
all 2079
all 2080
spec 1023 355 1024
spec 2081 1 2082
spec 2073 918 2083
spec 2066 8 2084
mp 585 2085 627
+ 1034 518
= 2087 1034
imp 1033 2088
imp 585 2089
+ 1042 526
= 2091 593
imp 1041 2092
imp 585 2093
all 2094
+ 1051 536
= 2096 217
imp 1050 2097
imp 598 2098
all 2099
all 2100
+ 1061 429
= 2102 217
imp 1060 2103
imp 598 2104
all 2105
all 2106
all 2107
spec 620 348 621
spec 2108 354 2109
spec 2101 1 2110
spec 2095 348 2111
spec 2090 20 2112
mp 585 2113 627
mp 1031 2114 1103
mp 2060 2086 2115
mp 2032 2058 2116
= 2028 1112
imp 88 2118
imp 1110 2119
spec 1127 0 1128
spec 1126 920 2121
spec 2120 660 2122
mp 1108 2123 1175
mp 798 2124 911
subst 2029 2030 1930 2117 2125
spec 197 0 257
subst 2015 196 1930 2126 2127
mp 2014 2027 2128
subst 1929 1931 351 2013 2129
refl 1918
law 2131
subst 1928 1918 351 2130 2132
= 1919 351
= 1867 1362
= 1926 1365
imp 1364 2136
imp 2135 2137
= 1886 8
+ 1886 1
= 2140 11
imp 1364 2141
imp 2139 2142
all 2143
= 1905 8
+ 1905 20
= 2146 11
imp 187 2147
imp 2145 2148
all 2149
all 2150
spec 194 1919 257
spec 2151 1 2152
spec 2144 351 2153
spec 2138 1236 2154
= 1867 0
+ 54 1873
+ 54 1866
= 2158 0
= 1873 1391
= 1866 0
= 2158 1112
imp 2161 2162
imp 1110 2163
= 1885 0
+ 54 1885
= 2166 11
imp 2165 2167
imp 1116 2168
all 2169
spec 1127 1873 1128
spec 2170 920 2171
spec 2164 1391 2172
mp 1108 2173 1175
+ 357 923
+ 356 922
= 2176 1390
+ 369 930
= 2178 1395
+ 377 934
= 2180 1398
imp 2179 2181
imp 365 2182
+ 387 942
= 2184 8
+ 394 946
= 2186 397
imp 2185 2187
imp 365 2188
all 2189
+ 406 955
= 2191 8
+ 413 959
= 2193 217
imp 2192 2194
imp 402 2195
all 2196
all 2197
spec 436 922 459
spec 2198 54 2199
spec 2190 1390 2200
spec 2183 0 2201
mp 365 2202 464
+ 355 921
= 2204 921
+ 368 929
= 2206 929
+ 470 990
= 2208 1435
imp 2207 2209
imp 365 2210
+ 386 941
= 2212 8
+ 479 998
= 2214 397
imp 2213 2215
imp 365 2216
all 2217
+ 405 954
= 2219 8
+ 488 1007
= 2221 217
imp 2220 2222
imp 402 2223
all 2224
all 2225
spec 505 921 506
spec 2226 54 2227
spec 2218 921 2228
spec 2211 8 2229
mp 365 2230 464
+ 518 1035
= 2232 1035
imp 742 2233
imp 515 2234
+ 526 1043
= 2236 397
imp 748 2237
imp 515 2238
all 2239
+ 536 1052
= 2241 217
imp 755 2242
imp 533 2243
all 2244
all 2245
spec 554 354 577
spec 2246 54 2247
spec 2240 354 2248
spec 2235 20 2249
mp 515 2250 582
mp 740 2251 794
mp 2205 2231 2252
mp 2177 2203 2253
= 1866 638
imp 1111 2255
imp 636 2256
= 1885 11
imp 1117 2258
imp 642 2259
all 2260
spec 652 20 653
spec 2261 357 2262
spec 2257 923 2263
mp 634 2264 913
mp 1107 2265 1226
subst 2161 2175 1391 2254 2266
mp 2160 2174 2267
subst 2159 1392 351 1467 2268
spec 197 1873 257
subst 2156 2157 351 2269 2270
mp 2134 2155 2271
mp 1360 2272 1747
subst 1927 1237 351 1359 2273
subst 1927 351 1918 2133 2274
mp 1924 1925 2275
intro 2276
mp 1884 1922 2277
= 1758 21
imp 2279 83
all 2280
imp 2281 83
= 1770 188
imp 2283 83
all 2284
imp 2285 83
= 1893 283
imp 2287 83
all 2288
imp 2289 83
imp 166 2290
imp 2286 2291
= 1784 210
imp 2293 83
all 2294
imp 2295 83
= 1789 1763
imp 2297 83
all 2298
imp 2299 83
imp 92 2300
imp 2296 2301
all 2302
+ 208 0
= 2304 96
imp 2305 83
all 2306
imp 2307 83
+ 208 20
+ 2309 0
= 2310 119
imp 2311 83
all 2312
imp 2313 83
imp 92 2314
imp 2308 2315
all 2316
all 2317
spec 128 21 257
spec 2318 11 2319
spec 2303 147 2320
spec 2292 20 2321
= 1770 119
imp 2323 83
all 2324
imp 2325 83
imp 105 2326
imp 116 2327
= 1825 111
imp 2329 83
all 2330
imp 2331 83
= 1830 1806
imp 2333 83
all 2334
imp 2335 83
imp 92 2336
imp 2332 2337
all 2338
+ 206 0
= 2340 96
imp 2341 83
all 2342
imp 2343 83
+ 206 20
+ 2345 0
= 2346 119
imp 2347 83
all 2348
imp 2349 83
imp 92 2350
imp 2344 2351
all 2352
all 2353
spec 128 20 257
spec 2354 8 2355
spec 2339 8 2356
spec 2328 0 2357
= 112 8
imp 2359 83
all 2360
imp 2361 83
imp 1111 2362
spec 94 20 257
spec 2363 8 2364
refl 8
law 2366
subst 256 8 20 257 2367
mp 40 2365 2368
mp 101 2358 2369
spec 1843 0 1844
refl 0
law 2372
subst 247 0 8 257 2373
mp 88 2371 2374
mp 92 2370 2375
mp 2282 2322 2376
mp 1862 2377 257
mp 1880 2278 2378
mp 1872 1874 2379
intro 2380
mp 1863 1865 2381
mp 105 1858 2382
intro 2383
imp 252 83
s 207
+ 2386 0
= 2387 8
imp 2388 83
all 2389
imp 2390 83
imp 2391 83
= 10 2386
imp 2393 83
all 2394
imp 2395 83
imp 2392 2396
spec 180 264 257
spec 2397 8 2398
= 303 301
imp 2400 83
all 2401
imp 2402 83
spec 143 283 257
= 309 301
imp 2405 83
all 2406
imp 2407 83
+ 210 2386
= 323 2409
imp 2410 83
all 2411
imp 2412 83
+ 2409 0
= 2414 8
imp 2415 83
all 2416
imp 2417 83
imp 2418 331
imp 2413 2419
+ 208 111
s 2421
+ 2422 0
= 2423 20
imp 2424 83
all 2425
imp 2426 83
= 2423 8
imp 2428 83
all 2429
imp 2430 83
imp 92 2431
imp 2427 2432
all 2433
spec 109 284 257
spec 2434 291 2435
spec 2420 283 2436
= 343 291
spec 306 1 257
= 1370 0
+ 370 54
+ 346 2441
+ 345 2442
+ 51 2443
= 0 304
= 304 0
+ 199 2441
+ 358 2447
+ 51 2448
+ 1483 2449
+ 1390 2448
= 2451 2443
+ 388 54
+ 347 2453
+ 199 2454
+ 1395 2455
+ 370 2453
+ 346 2457
= 2456 2458
+ 51 2455
+ 1489 2460
+ 51 2458
= 2461 2462
imp 2459 2463
imp 585 2464
+ 407 54
+ 366 2466
+ 347 2467
+ 1403 2468
= 2469 8
+ 51 2468
+ 1496 2471
= 2472 593
imp 2470 2473
imp 585 2474
all 2475
+ 1268 54
+ 384 2477
+ 366 2478
+ 1412 2479
= 2480 8
+ 51 2479
+ 1504 2482
= 2483 217
imp 2481 2484
imp 598 2485
all 2486
all 2487
+ 1515 429
= 2489 217
imp 1514 2490
imp 598 2491
all 2492
all 2493
all 2494
spec 620 1390 621
spec 2495 2448 2496
spec 2488 1 2497
spec 2476 2443 2498
spec 2465 0 2499
mp 585 2500 627
+ 921 2447
= 2502 2442
+ 929 2454
= 2504 2457
+ 51 2454
+ 1435 2506
+ 55 2457
= 2507 2508
imp 2505 2509
imp 365 2510
+ 941 2467
= 2512 8
+ 51 2467
+ 1440 2514
= 2515 397
imp 2513 2516
imp 365 2517
all 2518
+ 954 2478
= 2520 8
+ 51 2478
+ 1446 2522
= 2523 217
imp 2521 2524
imp 402 2525
all 2526
all 2527
spec 1561 2447 1562
spec 2528 54 2529
spec 2519 2442 2530
spec 2511 8 2531
mp 365 2532 464
+ 354 2441
= 2534 2441
+ 367 2453
= 2536 2453
+ 51 2453
+ 1035 2538
+ 55 2453
= 2539 2540
imp 2537 2541
imp 365 2542
+ 385 2466
= 2544 8
+ 51 2466
+ 1043 2546
= 2547 397
imp 2545 2548
imp 365 2549
all 2550
+ 404 2477
= 2552 8
+ 51 2477
+ 1052 2554
= 2555 217
imp 2553 2556
imp 402 2557
all 2558
all 2559
spec 1590 2441 1591
spec 2560 54 2561
spec 2551 2441 2562
spec 2543 20 2563
mp 365 2564 464
+ 55 54
+ 586 2566
= 2567 2566
imp 515 2568
imp 515 2569
= 2567 397
imp 592 2571
imp 515 2572
all 2573
= 2567 217
imp 592 2575
imp 533 2576
all 2577
all 2578
+ 586 547
= 2580 217
imp 605 2581
imp 533 2582
all 2583
all 2584
all 2585
spec 563 1 576
spec 2586 54 2587
spec 2579 54 2588
spec 2574 54 2589
spec 2570 96 2590
mp 515 2591 582
mp 515 2592 582
mp 2535 2565 2593
mp 2503 2533 2594
mp 2452 2501 2595
= 264 2449
= 304 1603
imp 643 2598
imp 1602 2599
= 2386 0
= 2409 11
imp 2601 2602
imp 211 2603
all 2604
spec 1613 264 1614
spec 2605 1483 2606
spec 2600 2449 2607
mp 1600 2608 1713
= 1118 0
+ 370 1
+ 199 2611
+ 358 2612
+ 51 2613
+ 920 2614
+ 919 2613
= 2616 2448
+ 388 1
+ 347 2618
+ 199 2619
+ 928 2620
= 2621 2455
+ 51 2620
+ 933 2623
= 2624 2460
imp 2622 2625
imp 585 2626
+ 407 1
+ 366 2628
+ 347 2629
+ 940 2630
= 2631 8
+ 51 2630
+ 945 2633
= 2634 593
imp 2632 2635
imp 585 2636
all 2637
+ 1268 1
+ 384 2639
+ 366 2640
+ 953 2641
= 2642 8
+ 51 2641
+ 958 2644
= 2645 217
imp 2643 2646
imp 598 2647
all 2648
all 2649
spec 978 2613 979
spec 2650 1 2651
spec 2638 2448 2652
spec 2627 0 2653
mp 585 2654 627
+ 918 2612
= 2656 2447
+ 927 2619
= 2658 2454
+ 51 2619
+ 989 2660
= 2661 2506
imp 2659 2662
imp 585 2663
+ 939 2629
= 2665 8
+ 51 2629
+ 997 2667
= 2668 593
imp 2666 2669
imp 585 2670
all 2671
+ 952 2640
= 2673 8
+ 51 2640
+ 1006 2675
= 2676 217
imp 2674 2677
imp 598 2678
all 2679
all 2680
spec 1023 2612 1024
spec 2681 1 2682
spec 2672 2447 2683
spec 2664 8 2684
mp 585 2685 627
+ 348 2611
= 2687 2441
+ 371 2618
= 2689 2453
+ 51 2618
+ 1034 2691
= 2692 2538
imp 2690 2693
imp 585 2694
+ 389 2628
= 2696 8
+ 51 2628
+ 1042 2698
= 2699 593
imp 2697 2700
imp 585 2701
all 2702
+ 408 2639
= 2704 8
+ 51 2639
+ 1051 2706
= 2707 217
imp 2705 2708
imp 598 2709
all 2710
all 2711
spec 2108 2611 2109
spec 2712 1 2713
spec 2703 2441 2714
spec 2695 20 2715
mp 585 2716 627
+ 55 1
+ 587 2718
= 2719 2566
imp 365 2720
imp 515 2721
= 2719 397
imp 1079 2723
imp 515 2724
all 2725
= 2719 217
imp 1079 2727
imp 533 2728
all 2729
all 2730
+ 587 547
= 2732 217
imp 1089 2733
imp 533 2734
all 2735
all 2736
all 2737
spec 563 54 576
spec 2738 1 2739
spec 2731 54 2740
spec 2726 54 2741
spec 2722 96 2742
mp 515 2743 582
mp 365 2744 464
mp 2688 2717 2745
mp 2657 2686 2746
mp 2617 2655 2747
= 96 2614
= 1118 1112
imp 1117 2750
imp 1110 2751
= 207 0
= 446 11
imp 2753 2754
imp 1116 2755
all 2756
spec 1127 96 1128
spec 2757 920 2758
spec 2752 2614 2759
mp 1108 2760 1175
+ 358 2620
= 0 2762
= 2762 0
spec 6 96 257
+ 1 2613
+ 1 2620
= 2767 5
= 2620 0
+ 1 2612
+ 1 2619
= 2771 5
= 2619 0
+ 1 2611
+ 1 2618
= 2775 5
= 2618 0
+ 96 1
add0 96
law 2779
= 2618 2
spec 56 96 257
refl 2611
law 2783
subst 2781 370 96 2782 2784
subst 2777 2778 96 2780 2785
refl 2774
law 2787
subst 2776 2611 96 2786 2788
+ 0 2618
= 2619 2790
refl 2612
law 2792
subst 2791 199 1 848 2793
subst 2773 2774 604 2789 2794
subst 2773 604 96 2765 2795
refl 2770
law 2797
subst 2772 2612 96 2796 2798
+ 0 2619
= 2620 2800
refl 2613
law 2802
subst 2801 358 1 894 2803
subst 2769 2770 604 2799 2804
subst 2769 604 96 2765 2805
refl 2766
law 2807
subst 2768 2613 96 2806 2808
+ 0 2620
= 2762 2810
refl 2614
law 2812
subst 2811 51 1 870 2813
subst 2764 2766 604 2809 2814
subst 2764 604 96 2765 2815
subst 2763 2614 96 2816 2813
mp 2749 2761 2817
subst 2610 2615 2449 2748 2818
spec 197 96 257
subst 643 916 2449 2819 2820
mp 2597 2609 2821
subst 2446 2450 2444 2596 2822
refl 291
law 2824
subst 2445 291 2444 2823 2825
+ 2444 1236
+ 2443 659
= 2828 2443
+ 2458 664
= 2830 2458
+ 2462 1242
= 2832 2462
imp 2831 2833
imp 585 2834
+ 388 2466
+ 370 2836
+ 2837 673
= 2838 8
+ 51 2837
+ 2840 1251
= 2841 593
imp 2839 2842
imp 585 2843
all 2844
+ 407 2477
+ 388 2846
+ 2847 683
= 2848 8
+ 51 2847
+ 2850 1261
= 2851 217
imp 2849 2852
imp 598 2853
all 2854
all 2855
* 54 421
+ 2857 54
+ 1268 2858
+ 407 2859
+ 2860 96
= 2861 8
+ 51 2860
+ 2863 429
= 2864 217
imp 2862 2865
imp 598 2866
all 2867
all 2868
all 2869
spec 620 2443 621
spec 2870 659 2871
spec 2856 1 2872
spec 2845 2443 2873
spec 2835 0 2874
mp 585 2875 627
+ 2442 355
= 2877 2442
+ 2457 368
= 2879 2457
+ 2508 712
= 2881 2508
imp 2880 2882
imp 365 2883
+ 2836 386
= 2885 8
+ 55 2836
+ 2887 719
= 2888 397
imp 2886 2889
imp 365 2890
all 2891
+ 2846 405
= 2893 8
+ 55 2846
+ 2895 727
= 2896 217
imp 2894 2897
imp 402 2898
all 2899
all 2900
+ 2859 96
= 2902 8
+ 55 2859
+ 2904 429
= 2905 217
imp 2903 2906
imp 402 2907
all 2908
all 2909
all 2910
spec 445 2442 458
spec 2911 355 2912
spec 2901 54 2913
spec 2892 2442 2914
spec 2884 8 2915
mp 365 2916 464
+ 2441 354
= 2918 2441
+ 2453 367
= 2920 2453
+ 2540 518
= 2922 2540
imp 2921 2923
imp 365 2924
+ 2466 385
= 2926 8
+ 55 2466
+ 2928 526
= 2929 397
imp 2927 2930
imp 365 2931
all 2932
+ 2477 404
= 2934 8
+ 55 2477
+ 2936 536
= 2937 217
imp 2935 2938
imp 402 2939
all 2940
all 2941
+ 2858 96
= 2943 8
+ 55 2858
+ 2945 429
= 2946 217
imp 2944 2947
imp 402 2948
all 2949
all 2950
all 2951
spec 445 2441 458
spec 2952 354 2953
spec 2942 54 2954
spec 2933 2441 2955
spec 2925 20 2956
mp 365 2957 464
+ 2566 586
= 2959 2566
imp 365 2960
imp 365 2961
= 2959 397
imp 1079 2963
imp 365 2964
all 2965
= 2959 217
imp 1079 2967
imp 402 2968
all 2969
all 2970
+ 2566 429
= 2972 217
imp 1089 2973
imp 402 2974
all 2975
all 2976
all 2977
spec 445 54 458
spec 2978 1 2979
spec 2971 54 2980
spec 2966 54 2981
spec 2962 96 2982
mp 365 2983 464
mp 365 2984 464
mp 2919 2958 2985
mp 2878 2917 2986
mp 2829 2876 2987
= 284 2444
+ 358 2458
= 302 2990
+ 2990 0
= 1370 2992
imp 1364 2993
imp 2991 2994
+ 322 1
= 2996 11
imp 1364 2997
imp 1375 2998
all 2999
= 2422 8
+ 2422 20
= 3002 11
imp 187 3003
imp 3001 3004
all 3005
all 3006
spec 194 284 257
spec 3007 1 3008
spec 3000 2444 3009
spec 2995 1236 3010
= 302 0
= 1474 0
+ 346 2611
+ 345 3014
+ 51 3015
+ 920 3016
+ 919 3015
= 3018 2443
+ 370 2618
+ 346 3020
+ 928 3021
= 3022 2458
+ 51 3021
+ 933 3024
= 3025 2462
imp 3023 3026
imp 585 3027
+ 388 2628
+ 370 3029
+ 940 3030
= 3031 8
+ 51 3030
+ 945 3033
= 3034 593
imp 3032 3035
imp 585 3036
all 3037
+ 407 2639
+ 388 3039
+ 953 3040
= 3041 8
+ 51 3040
+ 958 3043
= 3044 217
imp 3042 3045
imp 598 3046
all 3047
all 3048
spec 978 3015 979
spec 3049 1 3050
spec 3038 2443 3051
spec 3028 0 3052
mp 585 3053 627
+ 918 3014
= 3055 2442
+ 927 3020
= 3057 2457
+ 55 3020
+ 989 3059
= 3060 2508
imp 3058 3061
imp 515 3062
+ 939 3029
= 3064 8
+ 55 3029
+ 997 3066
= 3067 397
imp 3065 3068
imp 515 3069
all 3070
+ 952 3039
= 3072 8
+ 55 3039
+ 1006 3074
= 3075 217
imp 3073 3076
imp 533 3077
all 3078
all 3079
spec 1459 3014 1460
spec 3080 54 3081
spec 3071 2442 3082
spec 3063 8 3083
mp 515 3084 582
+ 55 2618
+ 1034 3086
= 3087 2540
imp 2690 3088
imp 515 3089
+ 55 2628
+ 1042 3091
= 3092 397
imp 2697 3093
imp 515 3094
all 3095
+ 55 2639
+ 1051 3097
= 3098 217
imp 2705 3099
imp 533 3100
all 3101
all 3102
spec 1068 2611 1069
spec 3103 54 3104
spec 3096 2441 3105
spec 3090 20 3106
mp 515 3107 582
mp 2688 3108 2745
mp 3056 3085 3109
mp 3019 3054 3110
= 283 3016
= 1474 1112
imp 1473 3113
imp 1110 3114
= 321 0
+ 54 321
= 3117 11
imp 3116 3118
imp 1116 3119
all 3120
spec 1127 283 1128
spec 3121 920 3122
spec 3115 3016 3123
mp 1108 3124 1175
+ 358 3014
+ 51 3126
+ 3127 658
+ 3126 356
= 3129 3015
+ 199 3020
+ 3131 369
= 3132 3021
+ 51 3131
+ 3134 667
= 3135 3024
imp 3133 3136
imp 585 3137
+ 347 3029
+ 3139 387
= 3140 8
+ 51 3139
+ 3142 676
= 3143 593
imp 3141 3144
imp 585 3145
all 3146
+ 366 3039
+ 3148 406
= 3149 8
+ 51 3148
+ 3151 686
= 3152 217
imp 3150 3153
imp 598 3154
all 3155
all 3156
+ 2857 1
+ 1268 3158
+ 384 3159
+ 3160 96
= 3161 8
+ 51 3160
+ 3163 429
= 3164 217
imp 3162 3165
imp 598 3166
all 3167
all 3168
all 3169
spec 620 3126 621
spec 3170 356 3171
spec 3157 1 3172
spec 3147 3015 3173
spec 3138 0 3174
mp 585 3175 627
+ 3014 355
= 3177 3014
+ 3020 368
= 3179 3020
+ 51 3020
+ 3181 470
= 3182 3059
imp 3180 3183
imp 515 3184
+ 3029 386
= 3186 8
+ 51 3029
+ 3188 479
= 3189 397
imp 3187 3190
imp 515 3191
all 3192
+ 3039 405
= 3194 8
+ 51 3039
+ 3196 488
= 3197 217
imp 3195 3198
imp 533 3199
all 3200
all 3201
+ 3159 96
= 3203 8
+ 51 3159
+ 3205 547
= 3206 217
imp 3204 3207
imp 533 3208
all 3209
all 3210
all 3211
spec 563 3014 576
spec 3212 355 3213
spec 3202 54 3214
spec 3193 3014 3215
spec 3185 8 3216
mp 515 3217 582
+ 2611 354
= 3219 2611
+ 2618 367
= 3221 2618
+ 3086 518
= 3223 3086
imp 3222 3224
imp 365 3225
+ 2628 385
= 3227 8
+ 3091 526
= 3229 397
imp 3228 3230
imp 365 3231
all 3232
+ 2639 404
= 3234 8
+ 3097 536
= 3236 217
imp 3235 3237
imp 402 3238
all 3239
all 3240
+ 3158 96
= 3242 8
+ 55 3158
+ 3244 429
= 3245 217
imp 3243 3246
imp 402 3247
all 3248
all 3249
all 3250
spec 445 2611 458
spec 3251 354 3252
spec 3241 54 3253
spec 3233 2611 3254
spec 3226 20 3255
mp 365 3256 464
+ 2718 586
= 3258 2718
imp 585 3259
imp 365 3260
= 3258 397
imp 779 3262
imp 365 3263
all 3264
= 3258 217
imp 779 3266
imp 402 3267
all 3268
all 3269
+ 2718 429
= 3271 217
imp 605 3272
imp 402 3273
all 3274
all 3275
all 3276
spec 445 1 458
spec 3277 1 3278
spec 3270 54 3279
spec 3265 1 3280
spec 3261 96 3281
mp 365 3282 464
mp 585 3283 627
mp 3220 3257 3284
mp 3178 3218 3285
mp 3130 3176 3286
= 188 3127
+ 358 3131
= 210 3289
+ 3289 0
= 301 3291
imp 187 3292
imp 3290 3293
= 321 11
imp 1111 3295
imp 1607 3296
all 3297
= 208 8
= 2309 11
imp 187 3300
imp 3299 3301
all 3302
all 3303
spec 194 188 257
spec 3304 8 3305
spec 3298 3127 3306
spec 3294 658 3307
= 210 0
+ 2614 923
+ 2613 922
= 3311 3126
+ 2620 930
= 3313 3131
+ 2623 934
= 3315 3134
imp 3314 3316
imp 585 3317
+ 2630 942
= 3319 8
+ 2633 946
= 3321 593
imp 3320 3322
imp 585 3323
all 3324
+ 2641 955
= 3326 8
+ 2644 959
= 3328 217
imp 3327 3329
imp 598 3330
all 3331
all 3332
+ 403 3158
+ 384 3334
+ 3335 96
= 3336 8
+ 51 3335
+ 3338 429
= 3339 217
imp 3337 3340
imp 598 3341
all 3342
all 3343
all 3344
spec 620 2613 621
spec 3345 922 3346
spec 3333 1 3347
spec 3325 3126 3348
spec 3318 0 3349
mp 585 3350 627
+ 2612 921
= 3352 3014
+ 2619 929
= 3354 3020
+ 2660 990
= 3356 3181
imp 3355 3357
imp 585 3358
+ 2629 941
= 3360 8
+ 2667 998
= 3362 593
imp 3361 3363
imp 585 3364
all 3365
+ 2640 954
= 3367 8
+ 2675 1007
= 3369 217
imp 3368 3370
imp 598 3371
all 3372
all 3373
+ 3334 96
= 3375 8
+ 51 3334
+ 3377 429
= 3378 217
imp 3376 3379
imp 598 3380
all 3381
all 3382
all 3383
spec 620 2612 621
spec 3384 921 3385
spec 3374 1 3386
spec 3366 3014 3387
spec 3359 8 3388
mp 585 3389 627
+ 2691 1035
= 3391 3086
imp 3222 3392
imp 515 3393
+ 2698 1043
= 3395 397
imp 3228 3396
imp 515 3397
all 3398
+ 2706 1052
= 3400 217
imp 3235 3401
imp 533 3402
all 3403
all 3404
+ 51 3158
+ 3406 547
= 3407 217
imp 3243 3408
imp 533 3409
all 3410
all 3411
all 3412
spec 563 2611 576
spec 3413 354 3414
spec 3405 54 3415
spec 3399 2611 3416
spec 3394 20 3417
mp 515 3418 582
mp 3220 3419 3284
mp 3353 3390 3420
mp 3312 3351 3421
= 111 2762
+ 2762 0
= 210 3424
imp 1111 3425
imp 3423 3426
= 320 11
imp 1117 3428
imp 1700 3429
all 3430
= 206 8
= 2345 11
imp 187 3433
imp 3432 3434
all 3435
all 3436
spec 194 96 257
spec 3437 20 3438
spec 3431 2614 3439
spec 3427 923 3440
mp 2749 3441 2817
mp 1107 3442 1226
subst 3309 3310 3127 3422 3443
mp 3288 3308 3444
mp 799 3445 876
subst 1473 3128 3016 3287 3446
mp 3112 3125 3447
subst 3013 3017 2444 3111 3448
spec 197 283 257
subst 3012 1388 2444 3449 3450
mp 2989 3011 3451
mp 1360 3452 1747
subst 2440 2827 2444 2988 3453
subst 2440 2444 291 2826 3454
mp 2438 2439 3455
intro 3456
mp 308 2437 3457
= 2414 1776
imp 3459 83
all 3460
imp 3461 83
imp 2391 3462
imp 1774 3463
= 1784 208
imp 3465 83
all 3466
imp 3467 83
+ 208 8
= 1789 3469
imp 3470 83
all 3471
imp 3472 83
imp 92 3473
imp 3468 3474
all 3475
spec 2318 188 2319
spec 3476 264 3477
spec 3464 8 3478
= 1770 1817
imp 3480 83
all 3481
imp 3482 83
imp 105 3483
imp 1816 3484
= 1825 206
imp 3486 83
all 3487
imp 3488 83
+ 206 8
= 1830 3490
imp 3491 83
all 3492
imp 3493 83
imp 92 3494
imp 3489 3495
all 3496
spec 2354 96 2355
spec 3497 8 3498
spec 3485 20 3499
mp 240 3500 257
mp 1805 3501 1846
mp 1762 3479 3502
mp 252 3503 257
mp 2408 3458 3504
mp 2403 2404 3505
intro 3506
mp 2385 2399 3507
mp 246 257 3508
mp 247 2384 3509
intro 3510
= 11 207
imp 3512 83
all 3513
imp 3514 83
imp 2392 3515
spec 184 96 257
spec 3516 20 3517
s 210
+ 3519 0
= 3520 210
imp 3521 83
all 3522
imp 3523 83
spec 143 188 257
+ 96 228
+ 3526 0
= 3527 210
imp 3528 83
all 3529
imp 3530 83
= 3520 3526
imp 3532 83
all 3533
imp 3534 83
s 320
+ 3536 0
+ 111 2386
= 3537 3538
imp 3539 83
all 3540
imp 3541 83
+ 3538 0
= 3543 8
imp 3544 83
all 3545
imp 3546 83
= 3537 8
imp 3548 83
all 3549
imp 3550 83
imp 3547 3551
imp 3542 3552
s 208
+ 3554 0
= 3555 20
imp 3556 83
all 3557
imp 3558 83
= 3555 8
imp 3560 83
all 3561
imp 3562 83
imp 92 3563
imp 3559 3564
all 3565
+ 20 264
s 188
spec 109 3568 257
spec 3566 3567 3569
spec 3553 188 3570
+ 3568 1
= 3572 3567
spec 3533 1 257
+ 3519 1
= 3575 0
+ 358 2442
+ 51 3577
= 0 3526
= 3526 0
+ 923 2449
+ 922 2448
= 3582 3577
+ 930 2455
+ 199 2457
= 3584 3585
+ 934 2460
+ 51 3585
= 3587 3588
imp 3586 3589
imp 585 3590
+ 942 2468
= 3592 8
+ 946 2471
= 3594 593
imp 3593 3595
imp 585 3596
all 3597
+ 955 2479
= 3599 8
+ 959 2482
= 3601 217
imp 3600 3602
imp 598 3603
all 3604
all 3605
spec 1653 2448 1654
spec 3606 1 3607
spec 3598 3577 3608
spec 3591 0 3609
mp 585 3610 627
+ 990 2506
+ 51 2457
= 3612 3613
imp 2505 3614
imp 585 3615
+ 998 2514
= 3617 593
imp 2513 3618
imp 585 3619
all 3620
+ 1007 2522
= 3622 217
imp 2521 3623
imp 598 3624
all 3625
all 3626
+ 1675 429
= 3628 217
imp 1553 3629
imp 598 3630
all 3631
all 3632
all 3633
spec 620 921 621
spec 3634 2447 3635
spec 3627 1 3636
spec 3621 2442 3637
spec 3616 8 3638
mp 585 3639 627
mp 2503 3640 2594
mp 3583 3611 3641
= 3526 1692
imp 643 3643
imp 1691 3644
= 3538 11
imp 2601 3646
imp 806 3647
all 3648
spec 1706 264 1707
spec 3649 923 3650
spec 3645 2449 3651
mp 1107 3652 1226
mp 2597 3653 2821
subst 3580 3581 3578 3642 3654
refl 3567
law 3656
subst 3579 3567 3578 3655 3657
+ 3578 1236
+ 3577 659
= 3660 3577
+ 3585 664
= 3662 3585
+ 3588 1242
= 3664 3588
imp 3663 3665
imp 585 3666
+ 347 2836
+ 3668 673
= 3669 8
+ 51 3668
+ 3671 1251
= 3672 593
imp 3670 3673
imp 585 3674
all 3675
+ 366 2846
+ 3677 683
= 3678 8
+ 51 3677
+ 3680 1261
= 3681 217
imp 3679 3682
imp 598 3683
all 3684
all 3685
+ 384 2859
+ 3687 96
= 3688 8
+ 51 3687
+ 3690 429
= 3691 217
imp 3689 3692
imp 598 3693
all 3694
all 3695
all 3696
spec 620 3577 621
spec 3697 659 3698
spec 3686 1 3699
spec 3676 3577 3700
spec 3667 0 3701
mp 585 3702 627
+ 3613 712
= 3704 3613
imp 2880 3705
imp 585 3706
+ 51 2836
+ 3708 719
= 3709 593
imp 2886 3710
imp 585 3711
all 3712
+ 51 2846
+ 3714 727
= 3715 217
imp 2894 3716
imp 598 3717
all 3718
all 3719
+ 51 2859
+ 3721 429
= 3722 217
imp 2903 3723
imp 598 3724
all 3725
all 3726
all 3727
spec 620 2442 621
spec 3728 355 3729
spec 3720 1 3730
spec 3713 2442 3731
spec 3707 8 3732
mp 585 3733 627
mp 2878 3734 2986
mp 3661 3703 3735
= 3568 3578
+ 358 3585
= 3519 3738
+ 3738 0
= 3575 3740
imp 1364 3741
imp 3739 3742
= 3536 8
+ 3536 1
= 3745 11
imp 1364 3746
imp 3744 3747
all 3748
= 3554 8
+ 3554 20
= 3751 11
imp 187 3752
imp 3750 3753
all 3754
all 3755
spec 194 3568 257
spec 3756 1 3757
spec 3749 3578 3758
spec 3743 1236 3759
= 3519 0
+ 54 188
+ 54 210
= 3763 0
+ 920 3127
+ 919 3126
= 3766 3577
+ 928 3131
= 3768 3585
+ 933 3134
= 3770 3588
imp 3769 3771
imp 585 3772
+ 940 3139
= 3774 8
+ 945 3142
= 3776 593
imp 3775 3777
imp 585 3778
all 3779
+ 953 3148
= 3781 8
+ 958 3151
= 3783 217
imp 3782 3784
imp 598 3785
all 3786
all 3787
spec 978 3126 979
spec 3788 1 3789
spec 3780 3577 3790
spec 3773 0 3791
mp 585 3792 627
+ 989 3181
= 3794 3613
imp 3058 3795
imp 585 3796
+ 997 3188
= 3798 593
imp 3065 3799
imp 585 3800
all 3801
+ 1006 3196
= 3803 217
imp 3073 3804
imp 598 3805
all 3806
all 3807
spec 1023 3014 1024
spec 3808 1 3809
spec 3802 2442 3810
spec 3797 8 3811
mp 585 3812 627
mp 3056 3813 3109
mp 3767 3793 3814
= 3763 1112
imp 3309 3816
imp 1110 3817
= 320 0
+ 54 320
= 3820 11
imp 3819 3821
imp 1116 3822
all 3823
spec 1127 188 1128
spec 3824 920 3825
spec 3818 3127 3826
mp 1108 3827 1175
mp 3288 3828 3444
subst 3764 3765 3578 3815 3829
spec 197 188 257
subst 3761 3762 3578 3830 3831
mp 3737 3760 3832
mp 1360 3833 1747
subst 3576 3659 3578 3736 3834
subst 3576 3578 3567 3658 3835
mp 3573 3574 3836
intro 3837
mp 3535 3571 3838
= 3543 1817
imp 3840 83
all 3841
imp 3842 83
imp 2391 3843
imp 1816 3844
spec 3497 264 3498
spec 3845 20 3846
mp 240 3847 257
mp 233 3848 257
mp 3531 3839 3849
mp 3524 3525 3850
intro 3851
mp 255 3518 3852
mp 240 257 3853
mp 241 3511 3854
intro 3855
mp 255 3518 257
mp 240 3856 3857
mp 256 257 3858
intro 3859
imp 246 83
+ 96 130
+ 3862 8
s 3863
+ 3864 0
= 3865 3863
imp 3866 83
all 3867
imp 3868 83
+ 20 9
+ 3870 0
spec 143 3871 257
+ 20 54
+ 3873 8
+ 3874 264
+ 3875 0
= 3876 3863
imp 3877 83
all 3878
imp 3879 83
= 3865 3875
imp 3881 83
all 3882
imp 3883 83
+ 111 264
+ 3885 20
s 3886
+ 3887 0
+ 96 54
+ 3889 20
+ 3890 228
= 3888 3891
imp 3892 83
all 3893
imp 3894 83
+ 3891 0
= 3896 8
imp 3897 83
all 3898
imp 3899 83
= 3888 8
imp 3901 83
all 3902
imp 3903 83
imp 3900 3904
imp 3895 3905
+ 207 228
+ 3907 96
s 3908
+ 3909 0
= 3910 20
imp 3911 83
all 3912
imp 3913 83
= 3910 8
imp 3915 83
all 3916
imp 3917 83
imp 92 3918
imp 3914 3919
all 3920
+ 234 0
+ 3922 130
s 3871
spec 109 3924 257
spec 3921 3923 3925
spec 3906 3871 3926
+ 3924 1
= 3928 3923
spec 3882 1 257
+ 3864 1
= 3931 0
s 54
+ 347 3933
+ 346 3934
+ 345 3935
+ 55 3936
= 0 3875
= 3875 0
+ 345 918
+ 55 3940
+ 3941 360
+ 3940 359
= 3943 3936
+ 346 927
+ 3945 373
+ 366 3933
+ 370 3947
+ 346 3948
= 3946 3949
+ 55 3945
+ 3951 378
+ 55 3949
= 3952 3953
imp 3950 3954
imp 365 3955
+ 370 939
+ 3957 391
= 3958 8
+ 55 3957
+ 3960 395
= 3961 397
imp 3959 3962
imp 365 3963
all 3964
+ 388 952
+ 3966 410
= 3967 8
+ 55 3966
+ 3969 414
= 3970 217
imp 3968 3971
imp 402 3972
all 3973
all 3974
+ 407 967
+ 3976 96
= 3977 8
+ 55 3976
+ 3979 429
= 3980 217
imp 3978 3981
imp 402 3982
all 3983
all 3984
all 3985
spec 445 3940 458
spec 3986 359 3987
spec 3975 54 3988
spec 3965 3936 3989
spec 3956 0 3990
mp 365 3991 464
+ 918 349
= 3993 3935
+ 927 372
= 3995 3948
+ 55 927
+ 3997 471
+ 55 3948
= 3998 3999
imp 3996 4000
imp 365 4001
+ 939 390
= 4003 8
+ 55 939
+ 4005 480
= 4006 397
imp 4004 4007
imp 365 4008
all 4009
+ 952 409
= 4011 8
+ 55 952
+ 4013 489
= 4014 217
imp 4012 4015
imp 402 4016
all 4017
all 4018
+ 55 967
+ 4020 429
= 4021 217
imp 1015 4022
imp 402 4023
all 4024
all 4025
all 4026
spec 445 918 458
spec 4027 349 4028
spec 4019 54 4029
spec 4010 3935 4030
spec 4002 8 4031
mp 365 4032 464
+ 348 348
= 4034 3934
+ 371 371
= 4036 3947
+ 1034 519
+ 55 3947
= 4038 4039
imp 4037 4040
imp 515 4041
+ 389 389
= 4043 8
+ 1042 527
= 4045 397
imp 4044 4046
imp 515 4047
all 4048
+ 408 408
= 4050 8
+ 1051 537
= 4052 217
imp 4051 4053
imp 533 4054
all 4055
all 4056
spec 1068 348 1069
spec 4057 54 4058
spec 4049 3934 4059
spec 4042 20 4060
mp 515 4061 582
+ 54 54
= 4063 3933
+ 587 587
+ 51 3933
= 4065 4066
imp 4064 4067
imp 585 4068
= 4063 8
= 4065 593
imp 4070 4071
imp 585 4072
all 4073
= 4065 217
imp 4070 4075
imp 598 4076
all 4077
all 4078
spec 1096 54 1097
spec 4079 1 4080
spec 4074 3933 4081
spec 4069 96 4082
mp 585 4083 627
= 4063 0
s 364
= 4086 147
refl 4086
law 4088
subst 4087 364 54 464 4089
addS 54 1
law 4091
subst 4085 4086 3933 4090 4092
mp 4064 4084 4093
mp 4035 4062 4094
mp 3994 4033 4095
mp 3944 3992 4096
= 3922 3941
+ 345 3945
= 3874 4099
+ 4099 0
= 3875 4101
imp 637 4102
imp 4100 4103
= 3890 8
= 3891 11
imp 643 4106
imp 4105 4107
all 4108
+ 111 54
+ 4110 96
= 4111 8
+ 4111 20
= 4113 11
imp 187 4114
imp 4112 4115
all 4116
all 4117
spec 194 3922 257
spec 4118 130 4119
spec 4109 3941 4120
spec 4104 360 4121
= 3874 0
+ 51 3940
+ 4124 660
+ 3940 659
= 4126 3940
+ 3945 664
= 4128 3945
+ 51 3945
+ 4130 668
= 4131 3951
imp 4129 4132
imp 515 4133
+ 3957 673
= 4135 8
+ 51 3957
+ 4137 677
= 4138 397
imp 4136 4139
imp 515 4140
all 4141
+ 3966 683
= 4143 8
+ 51 3966
+ 4145 687
= 4146 217
imp 4144 4147
imp 533 4148
all 4149
all 4150
+ 51 3976
+ 4152 547
= 4153 217
imp 3978 4154
imp 533 4155
all 4156
all 4157
all 4158
spec 563 3940 576
spec 4159 659 4160
spec 4151 54 4161
spec 4142 3940 4162
spec 4134 0 4163
mp 515 4164 582
+ 3997 712
= 4166 3997
imp 2062 4167
imp 365 4168
+ 4005 719
= 4170 397
imp 2068 4171
imp 365 4172
all 4173
+ 4013 727
= 4175 217
imp 2075 4176
imp 402 4177
all 4178
all 4179
spec 4027 355 4028
spec 4180 54 4181
spec 4174 918 4182
spec 4169 8 4183
mp 365 4184 464
mp 2060 4185 2115
mp 4127 4165 4186
= 234 4124
+ 358 3945
= 3873 4189
+ 4189 0
= 3874 4191
imp 88 4192
imp 4190 4193
= 3889 8
= 3890 11
imp 187 4196
imp 4195 4197
all 4198
= 4110 8
+ 4110 20
= 4201 11
imp 187 4202
imp 4200 4203
all 4204
all 4205
spec 194 234 257
spec 4206 0 4207
spec 4199 4124 4208
spec 4194 660 4209
= 3873 0
+ 658 920
+ 356 919
= 4213 3940
+ 369 928
= 4215 3945
+ 667 933
= 4217 4130
imp 4216 4218
imp 585 4219
+ 387 940
= 4221 8
+ 676 945
= 4223 593
imp 4222 4224
imp 585 4225
all 4226
+ 406 953
= 4228 8
+ 686 958
= 4230 217
imp 4229 4231
imp 598 4232
all 4233
all 4234
+ 694 429
= 4236 217
imp 427 4237
imp 598 4238
all 4239
all 4240
all 4241
spec 620 356 621
spec 4242 919 4243
spec 4235 1 4244
spec 4227 3940 4245
spec 4220 0 4246
mp 585 4247 627
+ 355 918
= 4249 918
+ 368 927
= 4251 927
+ 470 989
= 4253 3997
imp 4252 4254
imp 365 4255
+ 386 939
= 4257 8
+ 479 997
= 4259 397
imp 4258 4260
imp 365 4261
all 4262
+ 405 952
= 4264 8
+ 488 1006
= 4266 217
imp 4265 4267
imp 402 4268
all 4269
all 4270
spec 505 918 506
spec 4271 54 4272
spec 4263 918 4273
spec 4256 8 4274
mp 365 4275 464
+ 518 1034
= 4277 1034
imp 517 4278
imp 585 4279
+ 526 1042
= 4281 593
imp 525 4282
imp 585 4283
all 4284
+ 536 1051
= 4286 217
imp 535 4287
imp 598 4288
all 4289
all 4290
spec 768 348 769
spec 4291 1 4292
spec 4285 348 4293
spec 4280 20 4294
mp 585 4295 627
mp 513 4296 629
mp 4250 4276 4297
mp 4214 4248 4298
= 3873 802
imp 1133 4300
imp 801 4301
= 3889 11
imp 1133 4303
imp 186 4304
all 4305
spec 811 54 812
spec 4306 658 4307
spec 4302 920 4308
mp 799 4309 876
mp 1108 4310 1175
subst 4211 4212 4124 4299 4311
mp 4188 4210 4312
mp 798 4313 911
subst 4123 4125 3941 4187 4314
mp 4098 4122 4315
mp 633 4316 1230
subst 3939 3942 3937 4097 4317
refl 3923
law 4319
subst 3938 3923 3937 4318 4320
+ 3937 1236
+ 3936 659
= 4323 3936
+ 3949 664
= 4325 3949
+ 3953 1242
= 4327 3953
imp 4326 4328
imp 365 4329
+ 384 3933
+ 388 4331
+ 370 4332
+ 4333 673
= 4334 8
+ 55 4333
+ 4336 1251
= 4337 397
imp 4335 4338
imp 365 4339
all 4340
+ 403 3933
+ 407 4342
+ 388 4343
+ 4344 683
= 4345 8
+ 55 4344
+ 4347 1261
= 4348 217
imp 4346 4349
imp 402 4350
all 4351
all 4352
+ 422 3933
+ 1268 4354
+ 407 4355
+ 4356 96
= 4357 8
+ 55 4356
+ 4359 429
= 4360 217
imp 4358 4361
imp 402 4362
all 4363
all 4364
all 4365
spec 445 3936 458
spec 4366 659 4367
spec 4353 54 4368
spec 4341 3936 4369
spec 4330 0 4370
mp 365 4371 464
+ 3935 355
= 4373 3935
+ 3948 368
= 4375 3948
+ 3999 712
= 4377 3999
imp 4376 4378
imp 365 4379
+ 4332 386
= 4381 8
+ 55 4332
+ 4383 719
= 4384 397
imp 4382 4385
imp 365 4386
all 4387
+ 4343 405
= 4389 8
+ 55 4343
+ 4391 727
= 4392 217
imp 4390 4393
imp 402 4394
all 4395
all 4396
+ 4355 96
= 4398 8
+ 55 4355
+ 4400 429
= 4401 217
imp 4399 4402
imp 402 4403
all 4404
all 4405
all 4406
spec 445 3935 458
spec 4407 355 4408
spec 4397 54 4409
spec 4388 3935 4410
spec 4380 8 4411
mp 365 4412 464
+ 3934 354
= 4414 3934
+ 3947 367
= 4416 3947
+ 4039 518
= 4418 4039
imp 4417 4419
imp 365 4420
+ 4331 385
= 4422 8
+ 55 4331
+ 4424 526
= 4425 397
imp 4423 4426
imp 365 4427
all 4428
+ 4342 404
= 4430 8
+ 55 4342
+ 4432 536
= 4433 217
imp 4431 4434
imp 402 4435
all 4436
all 4437
+ 4354 96
= 4439 8
+ 55 4354
+ 4441 429
= 4442 217
imp 4440 4443
imp 402 4444
all 4445
all 4446
all 4447
spec 445 3934 458
spec 4448 354 4449
spec 4438 54 4450
spec 4429 3934 4451
spec 4421 20 4452
mp 365 4453 464
+ 3933 1
= 4455 3933
+ 4066 586
= 4457 4066
imp 4456 4458
imp 585 4459
= 4455 8
= 4457 593
imp 4461 4462
imp 585 4463
all 4464
= 4457 217
imp 4461 4466
imp 598 4467
all 4468
all 4469
+ 3933 96
= 4471 8
+ 4066 429
= 4473 217
imp 4472 4474
imp 598 4475
all 4476
all 4477
all 4478
spec 620 3933 621
spec 4479 1 4480
spec 4470 1 4481
spec 4465 3933 4482
spec 4460 96 4483
mp 585 4484 627
spec 3 3933 257
mp 4456 4485 4486
mp 4415 4454 4487
mp 4374 4413 4488
mp 4324 4372 4489
= 3924 3937
+ 345 3949
= 3864 4492
+ 4492 0
= 3931 4494
imp 1364 4495
imp 4493 4496
= 3887 8
+ 3887 1
= 4499 11
imp 1364 4500
imp 4498 4501
all 4502
= 3909 8
+ 3909 20
= 4505 11
imp 187 4506
imp 4504 4507
all 4508
all 4509
spec 194 3924 257
spec 4510 1 4511
spec 4503 3937 4512
spec 4497 1236 4513
= 3864 0
+ 54 3871
+ 54 3863
= 4517 0
+ 920 351
+ 919 350
= 4520 3936
+ 928 375
= 4522 3949
+ 933 380
= 4524 3953
imp 4523 4525
imp 515 4526
+ 940 1247
= 4528 8
+ 945 1250
= 4530 397
imp 4529 4531
imp 515 4532
all 4533
+ 953 1257
= 4535 8
+ 958 1260
= 4537 217
imp 4536 4538
imp 533 4539
all 4540
all 4541
spec 1428 350 1429
spec 4542 54 4543
spec 4534 3936 4544
spec 4527 0 4545
mp 515 4546 582
+ 989 473
= 4548 3999
imp 3996 4549
imp 515 4550
+ 997 1297
= 4552 397
imp 4004 4553
imp 515 4554
all 4555
+ 1006 1305
= 4557 217
imp 4012 4558
imp 533 4559
all 4560
all 4561
spec 1459 349 1460
spec 4562 54 4563
spec 4556 3935 4564
spec 4551 8 4565
mp 515 4566 582
mp 3994 4567 4095
mp 4521 4547 4568
= 3871 351
= 3863 0
= 4517 1112
imp 4571 4572
imp 1110 4573
= 3886 0
+ 54 3886
= 4576 11
imp 4575 4577
imp 1116 4578
all 4579
spec 1127 3871 1128
spec 4580 920 4581
spec 4574 351 4582
mp 1108 4583 1175
+ 51 350
+ 4585 660
+ 51 375
+ 4587 668
= 4588 380
imp 1241 4589
imp 515 4590
+ 51 1247
+ 4592 677
= 4593 397
imp 1249 4594
imp 515 4595
all 4596
+ 51 1257
+ 4598 687
= 4599 217
imp 1259 4600
imp 533 4601
all 4602
all 4603
+ 51 1270
+ 4605 547
= 4606 217
imp 1272 4607
imp 533 4608
all 4609
all 4610
all 4611
spec 563 350 576
spec 4612 659 4613
spec 4604 54 4614
spec 4597 350 4615
spec 4591 0 4616
mp 515 4617 582
mp 1239 4618 1358
= 3870 4585
+ 358 375
= 3862 4621
+ 4621 0
= 3863 4623
imp 88 4624
imp 4622 4625
= 3885 8
= 3886 11
imp 187 4628
imp 4627 4629
all 4630
= 3907 8
+ 3907 20
= 4633 11
imp 187 4634
imp 4632 4635
all 4636
all 4637
spec 194 3870 257
spec 4638 0 4639
spec 4631 4585 4640
spec 4626 660 4641
= 3862 0
+ 923 4124
+ 922 3940
= 4645 350
+ 930 3945
= 4647 375
+ 934 4130
= 4649 4587
imp 4648 4650
imp 585 4651
+ 942 3957
= 4653 8
+ 946 4137
= 4655 593
imp 4654 4656
imp 585 4657
all 4658
+ 955 3966
= 4660 8
+ 959 4145
= 4662 217
imp 4661 4663
imp 598 4664
all 4665
all 4666
spec 1653 3940 1654
spec 4667 1 4668
spec 4659 350 4669
spec 4652 0 4670
mp 585 4671 627
+ 990 3997
= 4673 473
imp 1966 4674
imp 515 4675
+ 998 4005
= 4677 397
imp 1972 4678
imp 515 4679
all 4680
+ 1007 4013
= 4682 217
imp 1979 4683
imp 533 4684
all 4685
all 4686
spec 1682 918 1683
spec 4687 54 4688
spec 4681 349 4689
spec 4676 8 4690
mp 515 4691 582
mp 1964 4692 2011
mp 4646 4672 4693
= 9 4124
= 3862 1692
imp 2019 4696
imp 1691 4697
= 3885 11
imp 637 4699
imp 806 4700
all 4701
spec 1706 9 1707
spec 4702 923 4703
spec 4698 4124 4704
mp 1107 4705 1226
= 915 0
+ 920 658
+ 919 356
= 4709 3940
+ 928 369
= 4711 3945
+ 933 667
= 4713 4130
imp 4712 4714
imp 585 4715
+ 940 387
= 4717 8
+ 945 676
= 4719 593
imp 4718 4720
imp 585 4721
all 4722
+ 953 406
= 4724 8
+ 958 686
= 4726 217
imp 4725 4727
imp 598 4728
all 4729
all 4730
spec 978 356 979
spec 4731 1 4732
spec 4723 3940 4733
spec 4716 0 4734
mp 585 4735 627
+ 989 470
= 4737 3997
imp 2062 4738
imp 515 4739
+ 997 479
= 4741 397
imp 2068 4742
imp 515 4743
all 4744
+ 1006 488
= 4746 217
imp 2075 4747
imp 533 4748
all 4749
all 4750
spec 1459 355 1460
spec 4751 54 4752
spec 4745 918 4753
spec 4740 8 4754
mp 515 4755 582
mp 2060 4756 2115
mp 4710 4736 4757
= 915 1112
imp 187 4759
imp 1110 4760
= 916 11
imp 1111 4762
imp 1116 4763
all 4764
spec 1127 8 1128
spec 4765 920 4766
spec 4761 658 4767
mp 1108 4768 1175
mp 799 4769 876
subst 4707 4708 4124 4758 4770
spec 197 8 257
subst 2019 2028 4124 4771 4772
mp 4695 4706 4773
subst 4643 4644 4585 4694 4774
mp 4620 4642 4775
mp 798 4776 911
subst 4571 4586 351 4619 4777
mp 4570 4584 4778
subst 4518 4519 3937 4569 4779
spec 197 3871 257
subst 4515 4516 3937 4780 4781
mp 4491 4514 4782
mp 1360 4783 1747
subst 3932 4322 3937 4490 4784
subst 3932 3937 3923 4321 4785
mp 3929 3930 4786
intro 4787
mp 3884 3927 4788
+ 3874 0
= 4790 3862
imp 4791 83
all 4792
imp 4793 83
+ 3890 0
= 4795 3885
imp 4796 83
all 4797
imp 4798 83
+ 3885 8
= 3896 4800
imp 4801 83
all 4802
imp 4803 83
imp 274 4804
imp 4799 4805
+ 4111 0
= 4807 3907
imp 4808 83
all 4809
imp 4810 83
+ 4113 0
+ 3907 8
= 4812 4813
imp 4814 83
all 4815
imp 4816 83
imp 92 4817
imp 4811 4818
all 4819
+ 207 54
+ 4821 111
+ 4822 0
= 4823 96
imp 4824 83
all 4825
imp 4826 83
+ 4822 20
+ 4828 0
= 4829 119
imp 4830 83
all 4831
imp 4832 83
imp 92 4833
imp 4827 4834
all 4835
all 4836
spec 128 3922 257
spec 4837 3870 4838
spec 4820 130 4839
spec 4806 0 4840
= 11 130
imp 4842 83
all 4843
imp 4844 83
+ 3873 0
= 4846 96
imp 4847 83
all 4848
imp 4849 83
+ 3889 0
= 4851 111
imp 4852 83
all 4853
imp 4854 83
= 4795 1806
imp 4856 83
all 4857
imp 4858 83
imp 92 4859
imp 4855 4860
+ 4110 0
= 4862 207
imp 4863 83
all 4864
imp 4865 83
+ 4201 0
= 4867 1817
imp 4868 83
all 4869
imp 4870 83
imp 92 4871
imp 4866 4872
all 4873
+ 4821 0
= 4875 96
imp 4876 83
all 4877
imp 4878 83
+ 4821 20
+ 4880 0
= 4881 119
imp 4882 83
all 4883
imp 4884 83
imp 92 4885
imp 4879 4886
all 4887
all 4888
spec 128 234 257
spec 4889 20 4890
spec 4874 0 4891
spec 4861 9 4892
= 4851 8
imp 4894 83
all 4895
imp 4896 83
imp 4211 4897
spec 94 234 257
spec 4898 20 4899
mp 235 4900 257
mp 4850 4893 4901
spec 93 9 1848
mp 253 4903 257
mp 4845 4902 4904
mp 4794 4841 4905
mp 269 4906 257
mp 3880 4789 4907
mp 3869 3872 4908
intro 4909
mp 270 282 4910
mp 261 263 4911
+ 3874 96
s 4913
+ 4914 0
= 4915 4913
imp 4916 83
all 4917
imp 4918 83
+ 3922 20
spec 143 4920 257
+ 3862 9
+ 4922 0
= 4923 4913
imp 4924 83
all 4925
imp 4926 83
= 4915 4922
imp 4928 83
all 4929
imp 4930 83
+ 3890 111
s 4932
+ 4933 0
+ 3885 130
= 4934 4935
imp 4936 83
all 4937
imp 4938 83
+ 4935 0
= 4940 8
imp 4941 83
all 4942
imp 4943 83
= 4934 8
imp 4945 83
all 4946
imp 4947 83
imp 4944 4948
imp 4939 4949
+ 4111 207
s 4951
+ 4952 0
= 4953 20
imp 4954 83
all 4955
imp 4956 83
= 4953 8
imp 4958 83
all 4959
imp 4960 83
imp 92 4961
imp 4957 4962
all 4963
+ 3870 147
s 4920
spec 109 4966 257
spec 4964 4965 4967
spec 4950 4920 4968
+ 4966 1
= 4970 4965
spec 4929 1 257
+ 4914 1
= 4973 0
= 0 4922
= 4922 0
+ 4585 1930
+ 350 919
= 4978 3936
+ 375 928
= 4980 3949
+ 4587 1936
= 4982 3953
imp 4981 4983
imp 515 4984
+ 1247 940
= 4986 8
+ 4592 1943
= 4988 397
imp 4987 4989
imp 515 4990
all 4991
+ 1257 953
= 4993 8
+ 4598 1951
= 4995 217
imp 4994 4996
imp 533 4997
all 4998
all 4999
spec 4612 919 4613
spec 5000 54 5001
spec 4992 3936 5002
spec 4985 0 5003
mp 515 5004 582
+ 349 918
= 5006 3935
+ 372 927
= 5008 3948
+ 473 989
= 5010 3999
imp 5009 5011
imp 365 5012
+ 390 939
= 5014 8
+ 1297 997
= 5016 397
imp 5015 5017
imp 365 5018
all 5019
+ 409 952
= 5021 8
+ 1305 1006
= 5023 217
imp 5022 5024
imp 402 5025
all 5026
all 5027
spec 1321 918 1322
spec 5028 54 5029
spec 5020 3935 5030
spec 5013 8 5031
mp 365 5032 464
+ 519 1034
= 5034 4039
imp 4037 5035
imp 365 5036
+ 527 1042
= 5038 397
imp 4044 5039
imp 365 5040
all 5041
+ 537 1051
= 5043 217
imp 4051 5044
imp 402 5045
all 5046
all 5047
spec 1350 348 1351
spec 5048 54 5049
spec 5042 3934 5050
spec 5037 20 5051
mp 365 5052 464
mp 4035 5053 4094
mp 5007 5033 5054
mp 4979 5005 5055
= 4922 4623
imp 2015 5057
imp 4622 5058
= 4935 11
imp 2019 5060
imp 4627 5061
all 5062
spec 4638 147 4639
spec 5063 4585 5064
spec 5059 1930 5065
mp 4620 5066 4775
mp 2014 5067 2128
subst 4976 4977 3937 5056 5068
refl 4965
law 5070
subst 4975 4965 3937 5069 5071
= 4966 3937
= 4914 4492
= 4973 4494
imp 1364 5075
imp 5074 5076
= 4933 8
+ 4933 1
= 5079 11
imp 1364 5080
imp 5078 5081
all 5082
= 4952 8
+ 4952 20
= 5085 11
imp 187 5086
imp 5084 5087
all 5088
all 5089
spec 194 4966 257
spec 5090 1 5091
spec 5083 3937 5092
spec 5077 1236 5093
= 4914 0
+ 54 4920
+ 54 4913
= 5097 0
= 4920 351
= 4913 0
= 5097 1112
imp 5100 5101
imp 1110 5102
= 4932 0
+ 54 4932
= 5105 11
imp 5104 5106
imp 1116 5107
all 5108
spec 1127 4920 1128
spec 5109 920 5110
spec 5103 351 5111
mp 1108 5112 1175
+ 3941 923
+ 3940 922
= 5115 350
+ 3945 930
= 5117 375
+ 3951 934
= 5119 380
imp 5118 5120
imp 365 5121
+ 3957 942
= 5123 8
+ 3960 946
= 5125 397
imp 5124 5126
imp 365 5127
all 5128
+ 3966 955
= 5130 8
+ 3969 959
= 5132 217
imp 5131 5133
imp 402 5134
all 5135
all 5136
spec 3986 922 3987
spec 5137 54 5138
spec 5129 350 5139
spec 5122 0 5140
mp 365 5141 464
+ 3997 990
= 5143 473
imp 988 5144
imp 365 5145
+ 4005 998
= 5147 397
imp 996 5148
imp 365 5149
all 5150
+ 4013 1007
= 5152 217
imp 1005 5153
imp 402 5154
all 5155
all 5156
spec 4027 921 4028
spec 5157 54 5158
spec 5151 349 5159
spec 5146 8 5160
mp 365 5161 464
mp 986 5162 1104
mp 5116 5142 5163
= 4913 4101
imp 1111 5165
imp 4100 5166
= 4932 11
imp 1117 5168
imp 4105 5169
all 5170
spec 4118 20 4119
spec 5171 3941 5172
spec 5167 923 5173
mp 4098 5174 4315
mp 1107 5175 1226
subst 5100 5114 351 5164 5176
mp 5099 5113 5177
subst 5098 4519 3937 4569 5178
spec 197 4920 257
subst 5095 5096 3937 5179 5180
mp 5073 5094 5181
mp 1360 5182 1747
subst 4974 4322 3937 4490 5183
subst 4974 3937 4965 5072 5184
mp 4971 4972 5185
intro 5186
mp 4931 4969 5187
+ 3862 0
= 5189 3874
imp 5190 83
all 5191
imp 5192 83
+ 3885 0
= 5194 3890
imp 5195 83
all 5196
imp 5197 83
+ 3890 8
= 4940 5199
imp 5200 83
all 5201
imp 5202 83
imp 166 5203
imp 5198 5204
+ 3907 0
= 5206 4111
imp 5207 83
all 5208
imp 5209 83
+ 4633 0
+ 4111 8
= 5211 5212
imp 5213 83
all 5214
imp 5215 83
imp 92 5216
imp 5210 5217
all 5218
+ 206 2386
+ 5220 0
= 5221 96
imp 5222 83
all 5223
imp 5224 83
+ 5220 20
+ 5226 0
= 5227 119
imp 5228 83
all 5229
imp 5230 83
imp 92 5231
imp 5225 5232
all 5233
all 5234
spec 128 3870 257
spec 5235 3922 5236
spec 5219 147 5237
spec 5205 20 5238
= 97 3873
imp 5240 83
all 5241
imp 5242 83
= 112 3889
imp 5244 83
all 5245
imp 5246 83
+ 3889 8
= 5194 5248
imp 5249 83
all 5250
imp 5251 83
imp 269 5252
imp 5247 5253
= 1825 4110
imp 5255 83
all 5256
imp 5257 83
+ 4110 8
= 1830 5259
imp 5260 83
all 5261
imp 5262 83
imp 92 5263
imp 5258 5264
all 5265
spec 2354 234 2355
spec 5266 9 5267
spec 5254 0 5268
= 20 234
spec 2363 234 2364
= 0 3873
refl 234
law 5273
subst 5272 234 20 257 5274
mp 5270 5271 5275
mp 5243 5269 5276
imp 2019 269
spec 94 9 257
spec 5278 0 5279
subst 247 0 9 257 2373
mp 2015 5280 5281
mp 166 5277 5282
mp 5193 5239 5283
mp 1862 5284 257
mp 4927 5188 5285
mp 4919 4921 5286
intro 5287
mp 1863 1865 5288
mp 105 4912 5289
intro 5290
imp 270 261
spec 184 8 257
spec 5292 264 5293
+ 20 228
s 5295
+ 5296 0
= 5297 5295
imp 5298 83
all 5299
imp 5300 83
+ 8 264
spec 143 5302 257
+ 228 130
+ 5304 0
= 5305 5295
imp 5306 83
all 5307
imp 5308 83
= 5297 5304
imp 5310 83
all 5311
imp 5312 83
+ 96 2386
s 5314
+ 5315 0
+ 2386 264
= 5316 5317
imp 5318 83
all 5319
imp 5320 83
+ 5317 0
= 5322 8
imp 5323 83
all 5324
imp 5325 83
= 5316 8
imp 5327 83
all 5328
imp 5329 83
imp 5326 5330
imp 5321 5331
s 206
+ 111 5333
s 5334
+ 5335 0
= 5336 20
imp 5337 83
all 5338
imp 5339 83
= 5336 8
imp 5341 83
all 5342
imp 5343 83
imp 92 5344
imp 5340 5345
all 5346
+ 264 9
s 5302
spec 109 5349 257
spec 5347 5348 5350
spec 5332 5302 5351
+ 5349 1
= 5353 5348
spec 5311 1 257
+ 5296 1
= 5356 0
+ 370 3933
+ 199 5358
+ 345 5359
+ 51 5360
= 0 5304
= 5304 0
+ 2449 4124
+ 2448 3940
= 5365 5360
+ 2455 3945
+ 388 3933
+ 347 5368
+ 346 5369
= 5367 5370
+ 2460 4130
+ 51 5370
= 5372 5373
imp 5371 5374
imp 585 5375
+ 2468 3957
= 5377 8
+ 2471 4137
= 5379 593
imp 5378 5380
imp 585 5381
all 5382
+ 2479 3966
= 5384 8
+ 2482 4145
= 5386 217
imp 5385 5387
imp 598 5388
all 5389
all 5390
+ 403 2858
+ 384 5392
+ 5393 96
= 5394 8
+ 51 5393
+ 5396 429
= 5397 217
imp 5395 5398
imp 598 5399
all 5400
all 5401
all 5402
spec 620 2448 621
spec 5403 3940 5404
spec 5391 1 5405
spec 5383 5360 5406
spec 5376 0 5407
mp 585 5408 627
+ 2447 918
= 5410 5359
+ 2454 927
= 5412 5369
+ 2506 3997
+ 55 5369
= 5414 5415
imp 5413 5416
imp 515 5417
+ 2467 939
= 5419 8
+ 2514 4005
= 5421 397
imp 5420 5422
imp 515 5423
all 5424
+ 2478 952
= 5426 8
+ 2522 4013
= 5428 217
imp 5427 5429
imp 533 5430
all 5431
all 5432
+ 5392 96
= 5434 8
+ 51 5392
+ 5436 547
= 5437 217
imp 5435 5438
imp 533 5439
all 5440
all 5441
all 5442
spec 563 2447 576
spec 5443 918 5444
spec 5433 54 5445
spec 5425 5359 5446
spec 5418 8 5447
mp 515 5448 582
+ 2441 348
= 5450 5358
+ 2453 371
= 5452 5368
+ 2538 1034
+ 51 5368
= 5454 5455
imp 5453 5456
imp 585 5457
+ 2466 389
= 5459 8
+ 2546 1042
= 5461 593
imp 5460 5462
imp 585 5463
all 5464
+ 2477 408
= 5466 8
+ 2554 1051
= 5468 217
imp 5467 5469
imp 598 5470
all 5471
all 5472
+ 51 2858
+ 5474 429
= 5475 217
imp 2944 5476
imp 598 5477
all 5478
all 5479
all 5480
spec 620 2441 621
spec 5481 348 5482
spec 5473 1 5483
spec 5465 5358 5484
spec 5458 20 5485
mp 585 5486 627
+ 2566 587
+ 55 3933
= 5488 5489
imp 4064 5490
imp 365 5491
= 5488 397
imp 4070 5493
imp 365 5494
all 5495
= 5488 217
imp 4070 5497
imp 402 5498
all 5499
all 5500
spec 2978 54 2979
spec 5501 54 5502
spec 5496 3933 5503
spec 5492 96 5504
mp 365 5505 464
mp 4064 5506 4093
mp 5451 5487 5507
mp 5411 5449 5508
mp 5366 5409 5509
+ 358 2455
= 228 5511
+ 5511 0
= 5304 5513
imp 2019 5514
imp 5512 5515
= 2386 8
= 5317 11
imp 637 5518
imp 5517 5519
all 5520
= 5333 8
+ 5333 20
= 5523 11
imp 187 5524
imp 5522 5525
all 5526
all 5527
spec 194 264 257
spec 5528 9 5529
spec 5521 2449 5530
spec 5516 4124 5531
mp 2597 5532 2821
mp 4695 5533 4773
subst 5363 5364 5361 5510 5534
refl 5348
law 5536
subst 5362 5348 5361 5535 5537
+ 5361 1236
+ 5360 659
= 5540 5360
+ 5370 664
= 5542 5370
+ 5373 1242
= 5544 5373
imp 5543 5545
imp 585 5546
+ 407 3933
+ 366 5548
+ 370 5549
+ 5550 673
= 5551 8
+ 51 5550
+ 5553 1251
= 5554 593
imp 5552 5555
imp 585 5556
all 5557
+ 1268 3933
+ 384 5559
+ 388 5560
+ 5561 683
= 5562 8
+ 51 5561
+ 5564 1261
= 5565 217
imp 5563 5566
imp 598 5567
all 5568
all 5569
+ 2857 3933
+ 403 5571
+ 407 5572
+ 5573 96
= 5574 8
+ 51 5573
+ 5576 429
= 5577 217
imp 5575 5578
imp 598 5579
all 5580
all 5581
all 5582
spec 620 5360 621
spec 5583 659 5584
spec 5570 1 5585
spec 5558 5360 5586
spec 5547 0 5587
mp 585 5588 627
+ 5359 355
= 5590 5359
+ 5369 368
= 5592 5369
+ 5415 712
= 5594 5415
imp 5593 5595
imp 365 5596
+ 5549 386
= 5598 8
+ 55 5549
+ 5600 719
= 5601 397
imp 5599 5602
imp 365 5603
all 5604
+ 5560 405
= 5606 8
+ 55 5560
+ 5608 727
= 5609 217
imp 5607 5610
imp 402 5611
all 5612
all 5613
+ 5572 96
= 5615 8
+ 55 5572
+ 5617 429
= 5618 217
imp 5616 5619
imp 402 5620
all 5621
all 5622
all 5623
spec 445 5359 458
spec 5624 355 5625
spec 5614 54 5626
spec 5605 5359 5627
spec 5597 8 5628
mp 365 5629 464
+ 5358 354
= 5631 5358
+ 5368 367
= 5633 5368
+ 5455 518
= 5635 5455
imp 5634 5636
imp 585 5637
+ 5548 385
= 5639 8
+ 51 5548
+ 5641 526
= 5642 593
imp 5640 5643
imp 585 5644
all 5645
+ 5559 404
= 5647 8
+ 51 5559
+ 5649 536
= 5650 217
imp 5648 5651
imp 598 5652
all 5653
all 5654
+ 5571 96
= 5656 8
+ 51 5571
+ 5658 429
= 5659 217
imp 5657 5660
imp 598 5661
all 5662
all 5663
all 5664
spec 620 5358 621
spec 5665 354 5666
spec 5655 1 5667
spec 5646 5358 5668
spec 5638 20 5669
mp 585 5670 627
+ 5489 586
= 5672 5489
imp 4456 5673
imp 365 5674
= 5672 397
imp 4461 5676
imp 365 5677
all 5678
= 5672 217
imp 4461 5680
imp 402 5681
all 5682
all 5683
+ 5489 429
= 5685 217
imp 4472 5686
imp 402 5687
all 5688
all 5689
all 5690
spec 445 3933 458
spec 5691 1 5692
spec 5684 54 5693
spec 5679 3933 5694
spec 5675 96 5695
mp 365 5696 464
mp 4456 5697 4486
mp 5632 5671 5698
mp 5591 5630 5699
mp 5541 5589 5700
= 5349 5361
+ 358 5370
= 5296 5703
+ 5703 0
= 5356 5705
imp 1364 5706
imp 5704 5707
= 5315 8
+ 5315 1
= 5710 11
imp 1364 5711
imp 5709 5712
all 5713
= 5335 8
+ 5335 20
= 5716 11
imp 187 5717
imp 5715 5718
all 5719
all 5720
spec 194 5349 257
spec 5721 1 5722
spec 5714 5361 5723
spec 5708 1236 5724
= 5296 0
+ 54 5302
+ 54 5295
= 5728 0
+ 345 2447
+ 51 5730
+ 920 5731
+ 919 5730
= 5733 5360
+ 346 2454
+ 928 5735
= 5736 5370
+ 51 5735
+ 933 5738
= 5739 5373
imp 5737 5740
imp 585 5741
+ 370 2467
+ 940 5743
= 5744 8
+ 51 5743
+ 945 5746
= 5747 593
imp 5745 5748
imp 585 5749
all 5750
+ 388 2478
+ 953 5752
= 5753 8
+ 51 5752
+ 958 5755
= 5756 217
imp 5754 5757
imp 598 5758
all 5759
all 5760
spec 978 5730 979
spec 5761 1 5762
spec 5751 5360 5763
spec 5742 0 5764
mp 585 5765 627
+ 918 2447
= 5767 5359
+ 927 2454
= 5769 5369
+ 55 2454
+ 989 5771
= 5772 5415
imp 5770 5773
imp 515 5774
+ 939 2467
= 5776 8
+ 55 2467
+ 997 5778
= 5779 397
imp 5777 5780
imp 515 5781
all 5782
+ 952 2478
= 5784 8
+ 55 2478
+ 1006 5786
= 5787 217
imp 5785 5788
imp 533 5789
all 5790
all 5791
spec 1459 2447 1460
spec 5792 54 5793
spec 5783 5359 5794
spec 5775 8 5795
mp 515 5796 582
+ 348 2441
= 5798 5358
+ 371 2453
= 5800 5368
+ 1034 2538
= 5802 5455
imp 5801 5803
imp 585 5804
+ 389 2466
= 5806 8
+ 1042 2546
= 5808 593
imp 5807 5809
imp 585 5810
all 5811
+ 408 2477
= 5813 8
+ 1051 2554
= 5815 217
imp 5814 5816
imp 598 5817
all 5818
all 5819
spec 2108 2441 2109
spec 5820 1 5821
spec 5812 5358 5822
spec 5805 20 5823
mp 585 5824 627
+ 587 2566
= 5826 5489
imp 4064 5827
imp 515 5828
= 5826 397
imp 4070 5830
imp 515 5831
all 5832
= 5826 217
imp 4070 5834
imp 533 5835
all 5836
all 5837
spec 2738 54 2739
spec 5838 54 5839
spec 5833 3933 5840
spec 5829 96 5841
mp 515 5842 582
mp 4064 5843 4093
mp 5799 5825 5844
mp 5768 5797 5845
mp 5734 5766 5846
= 5302 5731
= 5295 0
= 5728 1112
imp 5849 5850
imp 1110 5851
= 5314 0
+ 54 5314
= 5854 11
imp 5853 5855
imp 1116 5856
all 5857
spec 1127 5302 1128
spec 5858 920 5859
spec 5852 5731 5860
mp 1108 5861 1175
+ 658 2449
+ 356 2448
= 5864 5730
+ 369 2455
= 5866 5735
+ 667 2460
= 5868 5738
imp 5867 5869
imp 585 5870
+ 387 2468
= 5872 8
+ 676 2471
= 5874 593
imp 5873 5875
imp 585 5876
all 5877
+ 406 2479
= 5879 8
+ 686 2482
= 5881 217
imp 5880 5882
imp 598 5883
all 5884
all 5885
spec 4242 2448 4243
spec 5886 1 5887
spec 5878 5730 5888
spec 5871 0 5889
mp 585 5890 627
+ 355 2447
= 5892 2447
+ 368 2454
= 5894 2454
+ 470 2506
= 5896 5771
imp 5895 5897
imp 365 5898
+ 386 2467
= 5900 8
+ 479 2514
= 5902 397
imp 5901 5903
imp 365 5904
all 5905
+ 405 2478
= 5907 8
+ 488 2522
= 5909 217
imp 5908 5910
imp 402 5911
all 5912
all 5913
spec 505 2447 506
spec 5914 54 5915
spec 5906 2447 5916
spec 5899 8 5917
mp 365 5918 464
+ 518 2538
= 5920 2538
imp 2537 5921
imp 585 5922
+ 526 2546
= 5924 593
imp 2545 5925
imp 585 5926
all 5927
+ 536 2554
= 5929 217
imp 2553 5930
imp 598 5931
all 5932
all 5933
spec 768 2441 769
spec 5934 1 5935
spec 5928 2441 5936
spec 5923 20 5937
mp 585 5938 627
mp 2535 5939 2593
mp 5893 5919 5940
mp 5865 5891 5941
= 5295 802
imp 643 5943
imp 801 5944
= 5314 11
imp 2601 5946
imp 186 5947
all 5948
spec 811 264 812
spec 5949 658 5950
spec 5945 2449 5951
mp 799 5952 876
mp 2597 5953 2821
subst 5849 5863 5731 5942 5954
mp 5848 5862 5955
subst 5729 5732 5361 5847 5956
spec 197 5302 257
subst 5726 5727 5361 5957 5958
mp 5702 5725 5959
mp 1360 5960 1747
subst 5357 5539 5361 5701 5961
subst 5357 5361 5348 5538 5962
mp 5354 5355 5963
intro 5964
mp 5313 5352 5965
= 2387 96
imp 5967 83
all 5968
imp 5969 83
= 5322 119
imp 5971 83
all 5972
imp 5973 83
imp 269 5974
imp 5970 5975
+ 5333 0
= 5977 111
imp 5978 83
all 5979
imp 5980 83
+ 5523 0
= 5982 1806
imp 5983 83
all 5984
imp 5985 83
imp 92 5986
imp 5981 5987
all 5988
s 421
+ 5990 0
= 5991 96
imp 5992 83
all 5993
imp 5994 83
+ 5990 20
+ 5996 0
= 5997 119
imp 5998 83
all 5999
imp 6000 83
imp 92 6001
imp 5995 6002
all 6003
all 6004
spec 128 264 257
spec 6005 8 6006
spec 5989 9 6007
spec 5976 264 6008
mp 252 6009 257
mp 246 6010 257
mp 5309 5966 6011
mp 5301 5303 6012
intro 6013
mp 3861 5294 6014
mp 252 257 6015
mp 253 5291 6016
intro 6017
mp 3861 5294 257
mp 252 6018 6019
mp 256 257 6020
intro 6021
= 20 264
= 97 228
imp 6024 83
all 6025
imp 6026 83
imp 279 1111
imp 2362 6028
spec 173 20 257
spec 6029 264 6030
s 228
+ 6032 0
= 6033 96
imp 6034 83
all 6035
imp 6036 83
imp 6037 83
s 2386
+ 6039 0
= 6040 8
imp 6041 83
all 6042
imp 6043 83
imp 6044 83
= 11 2386
imp 6046 83
all 6047
imp 6048 83
imp 6045 6049
spec 184 264 257
spec 6050 20 6051
+ 3873 228
+ 6053 96
s 6054
+ 6055 0
= 6056 6054
imp 6057 83
all 6058
imp 6059 83
+ 234 264
+ 6061 20
spec 143 6062 257
+ 3862 6032
+ 6064 0
= 6065 6054
imp 6066 83
all 6067
imp 6068 83
= 6056 6064
imp 6070 83
all 6071
imp 6072 83
+ 3889 2386
+ 6074 111
s 6075
+ 6076 0
+ 3885 6039
= 6077 6078
imp 6079 83
all 6080
imp 6081 83
+ 6078 0
= 6083 8
imp 6084 83
all 6085
imp 6086 83
= 6077 8
imp 6088 83
all 6089
imp 6090 83
imp 6087 6091
imp 6082 6092
+ 4110 5333
+ 6094 207
s 6095
+ 6096 0
= 6097 20
imp 6098 83
all 6099
imp 6100 83
= 6097 8
imp 6102 83
all 6103
imp 6104 83
imp 92 6105
imp 6101 6106
all 6107
s 264
+ 3870 6109
s 6062
spec 109 6111 257
spec 6108 6110 6112
spec 6093 6062 6113
+ 6111 1
= 6115 6110
spec 6071 1 257
+ 6055 1
= 6118 0
s 3933
+ 370 6120
+ 346 6121
+ 345 6122
+ 51 6123
= 0 6064
= 6064 0
+ 358 5359
+ 51 6127
+ 4585 6128
+ 350 6127
= 6130 6123
+ 199 5369
+ 375 6132
+ 388 6120
+ 370 6134
+ 346 6135
= 6133 6136
+ 51 6132
+ 4587 6138
+ 51 6136
= 6139 6140
imp 6137 6141
imp 585 6142
+ 347 5549
+ 1247 6144
= 6145 8
+ 51 6144
+ 4592 6147
= 6148 593
imp 6146 6149
imp 585 6150
all 6151
+ 366 5560
+ 1257 6153
= 6154 8
+ 51 6153
+ 4598 6156
= 6157 217
imp 6155 6158
imp 598 6159
all 6160
all 6161
+ 4605 429
= 6163 217
imp 1272 6164
imp 598 6165
all 6166
all 6167
all 6168
spec 620 350 621
spec 6169 6127 6170
spec 6162 1 6171
spec 6152 6123 6172
spec 6143 0 6173
mp 585 6174 627
+ 349 5359
= 6176 6122
+ 372 5369
= 6178 6135
+ 51 5369
+ 473 6180
+ 55 6135
= 6181 6182
imp 6179 6183
imp 365 6184
+ 390 5549
= 6186 8
+ 51 5549
+ 1297 6188
= 6189 397
imp 6187 6190
imp 365 6191
all 6192
+ 409 5560
= 6194 8
+ 51 5560
+ 1305 6196
= 6197 217
imp 6195 6198
imp 402 6199
all 6200
all 6201
spec 1321 5359 1322
spec 6202 54 6203
spec 6193 6122 6204
spec 6185 8 6205
mp 365 6206 464
+ 348 5358
= 6208 6121
+ 371 5368
= 6210 6134
+ 519 5455
+ 55 6134
= 6212 6213
imp 6211 6214
imp 365 6215
+ 389 5548
= 6217 8
+ 527 5641
= 6219 397
imp 6218 6220
imp 365 6221
all 6222
+ 408 5559
= 6224 8
+ 537 5649
= 6226 217
imp 6225 6227
imp 402 6228
all 6229
all 6230
spec 1350 5358 1351
spec 6231 54 6232
spec 6223 6121 6233
spec 6216 20 6234
mp 365 6235 464
+ 54 3933
= 6237 6120
+ 587 5489
+ 55 6120
= 6239 6240
imp 6238 6241
imp 515 6242
= 6237 8
= 6239 397
imp 6244 6245
imp 515 6246
all 6247
= 6239 217
imp 6244 6249
imp 533 6250
all 6251
all 6252
spec 2738 3933 2739
spec 6253 54 6254
spec 6248 6120 6255
spec 6243 96 6256
mp 515 6257 582
= 6237 0
+ 3933 54
= 6260 0
s 4455
= 6262 147
refl 6262
law 6264
subst 6263 4455 3933 4486 6265
addS 3933 1
law 6267
subst 6261 6262 6120 6266 6268
+ 0 54
= 196 6270
spec 18 54 257
spec 6271 3933 6272
subst 6259 6260 6120 6269 6273
mp 6238 6258 6274
mp 6209 6236 6275
mp 6177 6207 6276
mp 6131 6175 6277
= 6109 6128
= 6032 0
= 6064 4623
imp 6280 6281
imp 4622 6282
= 6039 0
= 6078 11
imp 6284 6285
imp 4627 6286
all 6287
spec 4638 6109 4639
spec 6288 4585 6289
spec 6283 6128 6290
mp 4620 6291 4775
+ 54 264
+ 54 228
= 6294 0
+ 920 2449
+ 919 2448
= 6297 6127
+ 928 2455
= 6299 6132
+ 933 2460
= 6301 6138
imp 6300 6302
imp 585 6303
+ 940 2468
= 6305 8
+ 945 2471
= 6307 593
imp 6306 6308
imp 585 6309
all 6310
+ 953 2479
= 6312 8
+ 958 2482
= 6314 217
imp 6313 6315
imp 598 6316
all 6317
all 6318
spec 978 2448 979
spec 6319 1 6320
spec 6311 6127 6321
spec 6304 0 6322
mp 585 6323 627
+ 989 2506
= 6325 6180
imp 5770 6326
imp 585 6327
+ 997 2514
= 6329 593
imp 5777 6330
imp 585 6331
all 6332
+ 1006 2522
= 6334 217
imp 5785 6335
imp 598 6336
all 6337
all 6338
spec 1023 2447 1024
spec 6339 1 6340
spec 6333 5359 6341
spec 6328 8 6342
mp 585 6343 627
mp 5768 6344 5845
mp 6298 6324 6345
= 6294 1112
imp 643 6347
imp 1110 6348
+ 54 2386
= 6350 11
imp 2601 6351
imp 1116 6352
all 6353
spec 1127 264 1128
spec 6354 920 6355
spec 6349 2449 6356
mp 1108 6357 1175
mp 2597 6358 2821
subst 6295 6296 6128 6346 6359
spec 197 264 257
subst 6280 6293 6128 6360 6361
mp 6279 6292 6362
subst 6126 6129 6124 6278 6363
refl 6110
law 6365
subst 6125 6110 6124 6364 6366
+ 6124 1236
+ 6123 659
= 6369 6123
+ 6136 664
= 6371 6136
+ 6140 1242
= 6373 6140
imp 6372 6374
imp 585 6375
+ 407 6120
+ 388 6377
+ 370 6378
+ 6379 673
= 6380 8
+ 51 6379
+ 6382 1251
= 6383 593
imp 6381 6384
imp 585 6385
all 6386
+ 1268 6120
+ 407 6388
+ 388 6389
+ 6390 683
= 6391 8
+ 51 6390
+ 6393 1261
= 6394 217
imp 6392 6395
imp 598 6396
all 6397
all 6398
+ 2857 6120
+ 1268 6400
+ 407 6401
+ 6402 96
= 6403 8
+ 51 6402
+ 6405 429
= 6406 217
imp 6404 6407
imp 598 6408
all 6409
all 6410
all 6411
spec 620 6123 621
spec 6412 659 6413
spec 6399 1 6414
spec 6387 6123 6415
spec 6376 0 6416
mp 585 6417 627
+ 6122 355
= 6419 6122
+ 6135 368
= 6421 6135
+ 6182 712
= 6423 6182
imp 6422 6424
imp 365 6425
+ 6378 386
= 6427 8
+ 55 6378
+ 6429 719
= 6430 397
imp 6428 6431
imp 365 6432
all 6433
+ 6389 405
= 6435 8
+ 55 6389
+ 6437 727
= 6438 217
imp 6436 6439
imp 402 6440
all 6441
all 6442
+ 6401 96
= 6444 8
+ 55 6401
+ 6446 429
= 6447 217
imp 6445 6448
imp 402 6449
all 6450
all 6451
all 6452
spec 445 6122 458
spec 6453 355 6454
spec 6443 54 6455
spec 6434 6122 6456
spec 6426 8 6457
mp 365 6458 464
+ 6121 354
= 6460 6121
+ 6134 367
= 6462 6134
+ 6213 518
= 6464 6213
imp 6463 6465
imp 365 6466
+ 6377 385
= 6468 8
+ 55 6377
+ 6470 526
= 6471 397
imp 6469 6472
imp 365 6473
all 6474
+ 6388 404
= 6476 8
+ 55 6388
+ 6478 536
= 6479 217
imp 6477 6480
imp 402 6481
all 6482
all 6483
+ 6400 96
= 6485 8
+ 55 6400
+ 6487 429
= 6488 217
imp 6486 6489
imp 402 6490
all 6491
all 6492
all 6493
spec 445 6121 458
spec 6494 354 6495
spec 6484 54 6496
spec 6475 6121 6497
spec 6467 20 6498
mp 365 6499 464
+ 6120 1
= 6501 6120
+ 6240 586
= 6503 6240
imp 6502 6504
imp 365 6505
= 6501 8
= 6503 397
imp 6507 6508
imp 365 6509
all 6510
= 6503 217
imp 6507 6512
imp 402 6513
all 6514
all 6515
+ 6120 96
= 6517 8
+ 6240 429
= 6519 217
imp 6518 6520
imp 402 6521
all 6522
all 6523
all 6524
spec 445 6120 458
spec 6525 1 6526
spec 6516 54 6527
spec 6511 6120 6528
spec 6506 96 6529
mp 365 6530 464
spec 3 6120 257
mp 6502 6531 6532
mp 6461 6500 6533
mp 6420 6459 6534
mp 6370 6418 6535
= 6111 6124
+ 358 6136
= 6055 6538
+ 6538 0
= 6118 6540
imp 1364 6541
imp 6539 6542
= 6076 8
+ 6076 1
= 6545 11
imp 1364 6546
imp 6544 6547
all 6548
= 6096 8
+ 6096 20
= 6551 11
imp 187 6552
imp 6550 6553
all 6554
all 6555
spec 194 6111 257
spec 6556 1 6557
spec 6549 6124 6558
spec 6543 1236 6559
= 6055 0
+ 54 6062
+ 54 6054
= 6563 0
+ 346 5358
+ 345 6565
+ 51 6566
+ 920 6567
+ 919 6566
= 6569 6123
+ 370 5368
+ 346 6571
+ 928 6572
= 6573 6136
+ 51 6572
+ 933 6575
= 6576 6140
imp 6574 6577
imp 585 6578
+ 388 5548
+ 370 6580
+ 940 6581
= 6582 8
+ 51 6581
+ 945 6584
= 6585 593
imp 6583 6586
imp 585 6587
all 6588
+ 407 5559
+ 388 6590
+ 953 6591
= 6592 8
+ 51 6591
+ 958 6594
= 6595 217
imp 6593 6596
imp 598 6597
all 6598
all 6599
spec 978 6566 979
spec 6600 1 6601
spec 6589 6123 6602
spec 6579 0 6603
mp 585 6604 627
+ 918 6565
= 6606 6122
+ 927 6571
= 6608 6135
+ 55 6571
+ 989 6610
= 6611 6182
imp 6609 6612
imp 515 6613
+ 939 6580
= 6615 8
+ 55 6580
+ 997 6617
= 6618 397
imp 6616 6619
imp 515 6620
all 6621
+ 952 6590
= 6623 8
+ 55 6590
+ 1006 6625
= 6626 217
imp 6624 6627
imp 533 6628
all 6629
all 6630
spec 1459 6565 1460
spec 6631 54 6632
spec 6622 6122 6633
spec 6614 8 6634
mp 515 6635 582
+ 55 5368
+ 1034 6637
= 6638 6213
imp 6211 6639
imp 515 6640
+ 55 5548
+ 1042 6642
= 6643 397
imp 6218 6644
imp 515 6645
all 6646
+ 55 5559
+ 1051 6648
= 6649 217
imp 6225 6650
imp 533 6651
all 6652
all 6653
spec 1068 5358 1069
spec 6654 54 6655
spec 6647 6121 6656
spec 6641 20 6657
mp 515 6658 582
mp 6209 6659 6275
mp 6607 6636 6660
mp 6570 6605 6661
= 6062 6567
= 6054 0
= 6563 1112
imp 6664 6665
imp 1110 6666
= 6075 0
+ 54 6075
= 6669 11
imp 6668 6670
imp 1116 6671
all 6672
spec 1127 6062 1128
spec 6673 920 6674
spec 6667 6567 6675
mp 1108 6676 1175
+ 5361 923
+ 5360 922
= 6679 6566
+ 5370 930
= 6681 6572
+ 5373 934
= 6683 6575
imp 6682 6684
imp 585 6685
+ 5550 942
= 6687 8
+ 5553 946
= 6689 593
imp 6688 6690
imp 585 6691
all 6692
+ 5561 955
= 6694 8
+ 5564 959
= 6696 217
imp 6695 6697
imp 598 6698
all 6699
all 6700
spec 5583 922 5584
spec 6701 1 6702
spec 6693 6566 6703
spec 6686 0 6704
mp 585 6705 627
+ 5359 921
= 6707 6565
+ 5369 929
= 6709 6571
+ 5415 990
= 6711 6610
imp 6710 6712
imp 365 6713
+ 5549 941
= 6715 8
+ 5600 998
= 6717 397
imp 6716 6718
imp 365 6719
all 6720
+ 5560 954
= 6722 8
+ 5608 1007
= 6724 217
imp 6723 6725
imp 402 6726
all 6727
all 6728
spec 5624 921 5625
spec 6729 54 6730
spec 6721 6565 6731
spec 6714 8 6732
mp 365 6733 464
+ 5455 1035
= 6735 6637
imp 5634 6736
imp 515 6737
+ 5641 1043
= 6739 397
imp 5640 6740
imp 515 6741
all 6742
+ 5649 1052
= 6744 217
imp 5648 6745
imp 533 6746
all 6747
all 6748
+ 5658 547
= 6750 217
imp 5657 6751
imp 533 6752
all 6753
all 6754
all 6755
spec 563 5358 576
spec 6756 354 6757
spec 6749 54 6758
spec 6743 5358 6759
spec 6738 20 6760
mp 515 6761 582
mp 5632 6762 5698
mp 6708 6734 6763
mp 6680 6706 6764
= 6061 5361
= 6053 5703
= 6054 5705
imp 1111 6768
imp 6767 6769
= 6074 8
= 6075 11
imp 1117 6772
imp 6771 6773
all 6774
= 6094 8
+ 6094 20
= 6777 11
imp 187 6778
imp 6776 6779
all 6780
all 6781
spec 194 6061 257
spec 6782 20 6783
spec 6775 5361 6784
spec 6770 923 6785
= 6053 0
+ 4124 2449
+ 3940 2448
= 6789 5360
+ 3945 2455
= 6791 5370
+ 4130 2460
= 6793 5373
imp 6792 6794
imp 585 6795
+ 3957 2468
= 6797 8
+ 4137 2471
= 6799 593
imp 6798 6800
imp 585 6801
all 6802
+ 3966 2479
= 6804 8
+ 4145 2482
= 6806 217
imp 6805 6807
imp 598 6808
all 6809
all 6810
+ 4152 429
= 6812 217
imp 3978 6813
imp 598 6814
all 6815
all 6816
all 6817
spec 620 3940 621
spec 6818 2448 6819
spec 6811 1 6820
spec 6803 5360 6821
spec 6796 0 6822
mp 585 6823 627
+ 3997 2506
= 6825 5415
imp 5770 6826
imp 365 6827
+ 4005 2514
= 6829 397
imp 5777 6830
imp 365 6831
all 6832
+ 4013 2522
= 6834 217
imp 5785 6835
imp 402 6836
all 6837
all 6838
spec 4027 2447 4028
spec 6839 54 6840
spec 6833 5359 6841
spec 6828 8 6842
mp 365 6843 464
mp 5768 6844 5845
mp 6790 6824 6845
= 6053 4191
imp 643 6847
imp 4190 6848
= 6074 11
imp 2601 6850
imp 4195 6851
all 6852
spec 4206 264 4207
spec 6853 4124 6854
spec 6849 2449 6855
mp 4188 6856 4312
mp 2597 6857 2821
subst 6787 6788 5361 6846 6858
mp 6766 6786 6859
mp 1107 6860 1226
subst 6664 6678 6567 6765 6861
mp 6663 6677 6862
subst 6564 6568 6124 6662 6863
spec 197 6062 257
subst 6561 6562 6124 6864 6865
mp 6537 6560 6866
mp 1360 6867 1747
subst 6119 6368 6124 6536 6868
subst 6119 6124 6110 6367 6869
mp 6116 6117 6870
intro 6871
mp 6073 6114 6872
= 5189 6053
imp 6874 83
all 6875
imp 6876 83
= 5194 6074
imp 6878 83
all 6879
imp 6880 83
+ 6074 8
= 6083 6882
imp 6883 83
all 6884
imp 6885 83
imp 6044 6886
imp 6881 6887
= 5206 6094
imp 6889 83
all 6890
imp 6891 83
+ 6094 8
= 5211 6893
imp 6894 83
all 6895
imp 6896 83
imp 92 6897
imp 6892 6898
all 6899
spec 5235 6061 5236
spec 6900 6109 6901
spec 6888 20 6902
spec 5254 264 5268
mp 5243 6904 5276
mp 246 6905 257
mp 6877 6903 6906
mp 6037 6907 257
mp 6069 6873 6908
mp 6060 6063 6909
intro 6910
mp 6038 6052 6911
mp 6027 6031 6912
= 265 228
imp 6914 83
all 6915
imp 6916 83
imp 6917 83
spec 280 264 281
s 3526
+ 6920 0
= 6921 3526
imp 6922 83
all 6923
imp 6924 83
spec 143 3567 257
+ 228 264
+ 6927 0
= 6928 3526
imp 6929 83
all 6930
imp 6931 83
= 6921 6927
imp 6933 83
all 6934
imp 6935 83
s 3538
+ 6937 0
+ 2386 228
= 6938 6939
imp 6940 83
all 6941
imp 6942 83
+ 6939 0
= 6944 8
imp 6945 83
all 6946
imp 6947 83
= 6938 8
imp 6949 83
all 6950
imp 6951 83
imp 6948 6952
imp 6943 6953
+ 207 5333
s 6955
+ 6956 0
= 6957 20
imp 6958 83
all 6959
imp 6960 83
= 6957 8
imp 6962 83
all 6963
imp 6964 83
imp 92 6965
imp 6961 6966
all 6967
+ 264 130
s 3567
spec 109 6970 257
spec 6968 6969 6971
spec 6954 3567 6972
+ 6970 1
= 6974 6969
spec 6934 1 257
+ 6920 1
= 6977 0
+ 358 6565
+ 51 6979
= 0 6927
= 6927 0
+ 2449 360
+ 2448 359
= 6984 6979
+ 2455 373
+ 199 6571
= 6986 6987
+ 2460 378
+ 51 6987
= 6989 6990
imp 6988 6991
imp 585 6992
+ 2468 391
= 6994 8
+ 2471 395
= 6996 593
imp 6995 6997
imp 585 6998
all 6999
+ 2479 410
= 7001 8
+ 2482 414
= 7003 217
imp 7002 7004
imp 598 7005
all 7006
all 7007
spec 5403 359 5404
spec 7008 1 7009
spec 7000 6979 7010
spec 6993 0 7011
mp 585 7012 627
+ 2447 349
= 7014 6565
+ 2454 372
= 7016 6571
+ 2506 471
+ 51 6571
= 7018 7019
imp 7017 7020
imp 585 7021
+ 2467 390
= 7023 8
+ 2514 480
= 7025 593
imp 7024 7026
imp 585 7027
all 7028
+ 2478 409
= 7030 8
+ 2522 489
= 7032 217
imp 7031 7033
imp 598 7034
all 7035
all 7036
+ 5436 429
= 7038 217
imp 5435 7039
imp 598 7040
all 7041
all 7042
all 7043
spec 620 2447 621
spec 7044 349 7045
spec 7037 1 7046
spec 7029 6565 7047
spec 7022 8 7048
mp 585 7049 627
+ 2538 519
= 7051 6637
imp 5453 7052
imp 515 7053
+ 2546 527
= 7055 397
imp 5460 7056
imp 515 7057
all 7058
+ 2554 537
= 7060 217
imp 5467 7061
imp 533 7062
all 7063
all 7064
+ 5474 547
= 7066 217
imp 2944 7067
imp 533 7068
all 7069
all 7070
all 7071
spec 563 2441 576
spec 7072 348 7073
spec 7065 54 7074
spec 7059 5358 7075
spec 7054 20 7076
mp 515 7077 582
mp 5451 7078 5507
mp 7015 7050 7079
mp 6985 7013 7080
= 6927 5513
imp 637 7082
imp 5512 7083
= 6939 11
imp 643 7085
imp 5517 7086
all 7087
spec 5528 130 5529
spec 7088 2449 7089
spec 7084 360 7090
mp 2597 7091 2821
mp 633 7092 1230
subst 6982 6983 6980 7081 7093
refl 6969
law 7095
subst 6981 6969 6980 7094 7096
+ 6980 1236
+ 6979 659
= 7099 6979
+ 6987 664
= 7101 6987
+ 6990 1242
= 7103 6990
imp 7102 7104
imp 585 7105
+ 347 6580
+ 7107 673
= 7108 8
+ 51 7107
+ 7110 1251
= 7111 593
imp 7109 7112
imp 585 7113
all 7114
+ 366 6590
+ 7116 683
= 7117 8
+ 51 7116
+ 7119 1261
= 7120 217
imp 7118 7121
imp 598 7122
all 7123
all 7124
+ 1268 5571
+ 384 7126
+ 7127 96
= 7128 8
+ 51 7127
+ 7130 429
= 7131 217
imp 7129 7132
imp 598 7133
all 7134
all 7135
all 7136
spec 620 6979 621
spec 7137 659 7138
spec 7125 1 7139
spec 7115 6979 7140
spec 7106 0 7141
mp 585 7142 627
+ 6565 355
= 7144 6565
+ 6571 368
= 7146 6571
+ 7019 712
= 7148 7019
imp 7147 7149
imp 585 7150
+ 6580 386
= 7152 8
+ 51 6580
+ 7154 719
= 7155 593
imp 7153 7156
imp 585 7157
all 7158
+ 6590 405
= 7160 8
+ 51 6590
+ 7162 727
= 7163 217
imp 7161 7164
imp 598 7165
all 7166
all 7167
+ 7126 96
= 7169 8
+ 51 7126
+ 7171 429
= 7172 217
imp 7170 7173
imp 598 7174
all 7175
all 7176
all 7177
spec 620 6565 621
spec 7178 355 7179
spec 7168 1 7180
spec 7159 6565 7181
spec 7151 8 7182
mp 585 7183 627
+ 6637 518
= 7185 6637
imp 5634 7186
imp 365 7187
+ 6642 526
= 7189 397
imp 5640 7190
imp 365 7191
all 7192
+ 6648 536
= 7194 217
imp 5648 7195
imp 402 7196
all 7197
all 7198
+ 55 5571
+ 7200 429
= 7201 217
imp 5657 7202
imp 402 7203
all 7204
all 7205
all 7206
spec 445 5358 458
spec 7207 354 7208
spec 7199 54 7209
spec 7193 5358 7210
spec 7188 20 7211
mp 365 7212 464
mp 5632 7213 5698
mp 7145 7184 7214
mp 7100 7143 7215
= 6970 6980
+ 358 6987
= 6920 7218
+ 7218 0
= 6977 7220
imp 1364 7221
imp 7219 7222
= 6937 8
+ 6937 1
= 7225 11
imp 1364 7226
imp 7224 7227
all 7228
= 6956 8
+ 6956 20
= 7231 11
imp 187 7232
imp 7230 7233
all 7234
all 7235
spec 194 6970 257
spec 7236 1 7237
spec 7229 6980 7238
spec 7223 1236 7239
= 6920 0
+ 54 3567
+ 54 3526
= 7243 0
+ 920 3578
+ 919 3577
= 7246 6979
+ 928 3585
= 7248 6987
+ 933 3588
= 7250 6990
imp 7249 7251
imp 585 7252
+ 940 3668
= 7254 8
+ 945 3671
= 7256 593
imp 7255 7257
imp 585 7258
all 7259
+ 953 3677
= 7261 8
+ 958 3680
= 7263 217
imp 7262 7264
imp 598 7265
all 7266
all 7267
spec 978 3577 979
spec 7268 1 7269
spec 7260 6979 7270
spec 7253 0 7271
mp 585 7272 627
+ 918 2442
= 7274 6565
+ 927 2457
= 7276 6571
+ 989 3613
= 7278 7019
imp 7277 7279
imp 585 7280
+ 939 2836
= 7282 8
+ 997 3708
= 7284 593
imp 7283 7285
imp 585 7286
all 7287
+ 952 2846
= 7289 8
+ 1006 3714
= 7291 217
imp 7290 7292
imp 598 7293
all 7294
all 7295
spec 1023 2442 1024
spec 7296 1 7297
spec 7288 6565 7298
spec 7281 8 7299
mp 585 7300 627
+ 1034 2540
= 7302 6637
imp 5801 7303
imp 515 7304
+ 1042 2928
= 7306 397
imp 5807 7307
imp 515 7308
all 7309
+ 1051 2936
= 7311 217
imp 5814 7312
imp 533 7313
all 7314
all 7315
spec 1068 2441 1069
spec 7316 54 7317
spec 7310 5358 7318
spec 7305 20 7319
mp 515 7320 582
mp 5799 7321 5844
mp 7275 7301 7322
mp 7247 7273 7323
= 3567 3578
= 7243 1112
imp 3580 7326
imp 1110 7327
= 3538 0
+ 54 3538
= 7330 11
imp 7329 7331
imp 1116 7332
all 7333
spec 1127 3567 1128
spec 7334 920 7335
spec 7328 3578 7336
mp 1108 7337 1175
mp 7325 7338 3655
subst 7244 7245 6980 7324 7339
spec 197 3567 257
subst 7241 7242 6980 7340 7341
mp 7217 7240 7342
mp 1360 7343 1747
subst 6978 7098 6980 7216 7344
subst 6978 6980 6969 7097 7345
mp 6975 6976 7346
intro 7347
mp 6936 6973 7348
= 2387 111
imp 7350 83
all 7351
imp 7352 83
= 6944 1806
imp 7354 83
all 7355
imp 7356 83
imp 274 7357
imp 7353 7358
= 5977 207
imp 7360 83
all 7361
imp 7362 83
= 5982 1817
imp 7364 83
all 7365
imp 7366 83
imp 92 7367
imp 7363 7368
all 7369
spec 6005 20 6006
spec 7370 130 7371
spec 7359 264 7372
mp 233 7373 257
mp 6917 7374 257
mp 6932 7349 7375
mp 6925 6926 7376
intro 7377
mp 6918 6919 7378
mp 233 6913 7379
mp 6023 257 7380
intro 7381
dne 7382
mp 256 257 7383
intro 7384
mp 3861 6022 7385
intro 7386
dne 7387
intro 7388
imp 240 83
imp 2362 83
= 10 111
imp 7392 83
all 7393
imp 7394 83
imp 7391 7395
spec 180 20 257
spec 7396 96 7397
+ 96 111
s 7399
+ 7400 0
= 7401 7399
imp 7402 83
all 7403
imp 7404 83
+ 20 96
spec 143 7406 257
+ 228 96
+ 7408 0
= 7409 7399
imp 7410 83
all 7411
imp 7412 83
= 7401 7408
imp 7414 83
all 7415
imp 7416 83
+ 111 207
s 7418
+ 7419 0
+ 2386 111
= 7420 7421
imp 7422 83
all 7423
imp 7424 83
+ 7421 0
= 7426 8
imp 7427 83
all 7428
imp 7429 83
= 7420 8
imp 7431 83
all 7432
imp 7433 83
imp 7430 7434
imp 7425 7435
+ 207 206
s 7437
+ 7438 0
= 7439 20
imp 7440 83
all 7441
imp 7442 83
= 7439 8
imp 7444 83
all 7445
imp 7446 83
imp 92 7447
imp 7443 7448
all 7449
+ 264 20
s 7406
spec 109 7452 257
spec 7450 7451 7453
spec 7436 7406 7454
+ 7452 1
= 7456 7451
spec 7415 1 257
+ 7400 1
= 7459 0
= 0 7408
= 7408 0
+ 2449 923
+ 2448 922
= 7464 3577
+ 2455 930
= 7466 3585
+ 2460 934
= 7468 3588
imp 7467 7469
imp 585 7470
+ 2468 942
= 7472 8
+ 2471 946
= 7474 593
imp 7473 7475
imp 585 7476
all 7477
+ 2479 955
= 7479 8
+ 2482 959
= 7481 217
imp 7480 7482
imp 598 7483
all 7484
all 7485
spec 5403 922 5404
spec 7486 1 7487
spec 7478 3577 7488
spec 7471 0 7489
mp 585 7490 627
+ 2447 921
= 7492 2442
+ 2454 929
= 7494 2457
+ 2506 990
= 7496 3613
imp 7495 7497
imp 585 7498
+ 2467 941
= 7500 8
+ 2514 998
= 7502 593
imp 7501 7503
imp 585 7504
all 7505
+ 2478 954
= 7507 8
+ 2522 1007
= 7509 217
imp 7508 7510
imp 598 7511
all 7512
all 7513
spec 7044 921 7045
spec 7514 1 7515
spec 7506 2442 7516
spec 7499 8 7517
mp 585 7518 627
+ 2538 1035
= 7520 2540
imp 2921 7521
imp 515 7522
+ 2546 1043
= 7524 397
imp 2927 7525
imp 515 7526
all 7527
+ 2554 1052
= 7529 217
imp 2935 7530
imp 533 7531
all 7532
all 7533
spec 7072 354 7073
spec 7534 54 7535
spec 7528 2441 7536
spec 7523 20 7537
mp 515 7538 582
mp 2919 7539 2985
mp 7493 7519 7540
mp 7465 7491 7541
= 7408 5513
imp 1111 7543
imp 5512 7544
= 7421 11
imp 1117 7546
imp 5517 7547
all 7548
spec 5528 20 5529
spec 7549 2449 7550
spec 7545 923 7551
mp 2597 7552 2821
mp 1107 7553 1226
subst 7462 7463 3578 7542 7554
refl 7451
law 7556
subst 7461 7451 3578 7555 7557
= 7452 3578
= 7400 3738
= 7459 3740
imp 1364 7561
imp 7560 7562
= 7419 8
+ 7419 1
= 7565 11
imp 1364 7566
imp 7564 7567
all 7568
= 7438 8
+ 7438 20
= 7571 11
imp 187 7572
imp 7570 7573
all 7574
all 7575
spec 194 7452 257
spec 7576 1 7577
spec 7569 3578 7578
spec 7563 1236 7579
= 7400 0
+ 54 7406
+ 54 7399
= 7583 0
= 7406 3127
= 7399 0
= 7583 1112
imp 7586 7587
imp 1110 7588
= 7418 0
+ 54 7418
= 7591 11
imp 7590 7592
imp 1116 7593
all 7594
spec 1127 7406 1128
spec 7595 920 7596
spec 7589 3127 7597
mp 1108 7598 1175
+ 923 2614
+ 922 2613
= 7601 3126
+ 930 2620
= 7603 3131
+ 934 2623
= 7605 3134
imp 7604 7606
imp 585 7607
+ 942 2630
= 7609 8
+ 946 2633
= 7611 593
imp 7610 7612
imp 585 7613
all 7614
+ 955 2641
= 7616 8
+ 959 2644
= 7618 217
imp 7617 7619
imp 598 7620
all 7621
all 7622
spec 1653 2613 1654
spec 7623 1 7624
spec 7615 3126 7625
spec 7608 0 7626
mp 585 7627 627
+ 921 2612
= 7629 3014
+ 929 2619
= 7631 3020
+ 990 2660
= 7633 3181
imp 7632 7634
imp 585 7635
+ 941 2629
= 7637 8
+ 998 2667
= 7639 593
imp 7638 7640
imp 585 7641
all 7642
+ 954 2640
= 7644 8
+ 1007 2675
= 7646 217
imp 7645 7647
imp 598 7648
all 7649
all 7650
spec 3634 2612 3635
spec 7651 1 7652
spec 7643 3014 7653
spec 7636 8 7654
mp 585 7655 627
+ 354 2611
= 7657 2611
+ 367 2618
= 7659 2618
+ 1035 2691
= 7661 3086
imp 7660 7662
imp 365 7663
+ 385 2628
= 7665 8
+ 1043 2698
= 7667 397
imp 7666 7668
imp 365 7669
all 7670
+ 404 2639
= 7672 8
+ 1052 2706
= 7674 217
imp 7673 7675
imp 402 7676
all 7677
all 7678
spec 1590 2611 1591
spec 7679 54 7680
spec 7671 2611 7681
spec 7664 20 7682
mp 365 7683 464
+ 586 2718
= 7685 2718
imp 585 7686
imp 515 7687
= 7685 397
imp 779 7689
imp 515 7690
all 7691
= 7685 217
imp 779 7693
imp 533 7694
all 7695
all 7696
spec 2586 1 2587
spec 7697 54 7698
spec 7692 1 7699
spec 7688 96 7700
mp 515 7701 582
mp 585 7702 627
mp 7658 7684 7703
mp 7630 7656 7704
mp 7602 7628 7705
= 7399 1692
imp 1117 7707
imp 1691 7708
= 7418 11
imp 2753 7710
imp 806 7711
all 7712
spec 1706 96 1707
spec 7713 923 7714
spec 7709 2614 7715
mp 1107 7716 1226
mp 2749 7717 2817
subst 7586 7600 3127 7706 7718
mp 7585 7599 7719
subst 7584 3765 3578 3815 7720
spec 197 7406 257
subst 7581 7582 3578 7721 7722
mp 7559 7580 7723
mp 1360 7724 1747
subst 7460 3659 3578 3736 7725
subst 7460 3578 7451 7558 7726
mp 7457 7458 7727
intro 7728
mp 7417 7455 7729
= 7426 1806
imp 7731 83
all 7732
imp 7733 83
imp 2362 7734
imp 7353 7735
spec 7370 20 7371
spec 7736 96 7737
mp 233 7738 257
mp 240 7739 257
mp 7413 7730 7740
mp 7405 7407 7741
intro 7742
mp 7390 7398 7743
mp 233 257 7744
mp 235 7389 7745
mp 256 257 7746
intro 7747
mp 255 3860 7748
intro 7749
dne 7750
intro 7751
imp 254 83
imp 248 7753
mp 254 257 257
intro 7755
intro 7756
mp 7754 257 7757
intro 7758
dne 7759
mp 254 7752 7760
intro 7761
mp 248 257 257
intro 7763
intro 7764
mp 7754 257 7765
intro 7766
dne 7767
mp 248 7762 7768
intro 7769
imp 242 83
imp 236 7771
mp 242 257 257
intro 7773
intro 7774
mp 7772 257 7775
intro 7776
dne 7777
mp 242 7770 7778
intro 7779
mp 236 257 257
intro 7781
intro 7782
mp 7772 257 7783
intro 7784
dne 7785
mp 236 7780 7786
intro 7787
intro 7788
intro 7789
gen 7790
gen 7791
gen 7792
gen 7793
intro 7794
* 421 8
+ 7796 207
* 206 8
+ 7798 111
+ 7797 7799
= 7800 0
* 208 0
+ 7802 210
+ 421 206
* 7804 8
+ 7805 320
= 7806 0
+ 70 210
* 96 8
+ 7809 320
+ 7809 0
= 7810 7811
refl 7808
law 7813
subst 7812 210 8 257 7814
+ 64 320
= 7806 7816
refl 7803
law 7818
subst 7817 208 20 257 7819
subst 7807 7808 217 7815 7820
* 0 207
* 0 206
+ 7823 7399
+ 7822 7824
= 0 7806
+ 7822 7823
+ 7827 7399
* 8 206
* 8 421
+ 7829 7830
+ 7831 0
+ 7830 0
+ 7829 7833
= 7832 7834
* 20 421
+ 7836 8
+ 7837 0
+ 7836 11
= 7838 7839
all 7840
spec 26 7822 257
spec 7841 7823 7842
spec 7835 7399 7843
+ 7827 210
+ 7831 320
= 7846 7832
+ 0 207
= 1825 7848
spec 18 111 257
spec 7849 96 7850
refl 7845
law 7852
subst 7847 210 7399 7851 7853
+ 0 320
= 7806 7855
= 7805 0
* 7437 0
+ 206 421
* 7859 8
= 7860 0
+ 214 212
+ 7798 7796
= 7863 0
+ 7822 212
+ 7829 7796
+ 7829 0
= 7866 7867
* 421 0
* 0 421
= 7869 7870
spec 66 206 257
spec 7871 0 7872
refl 7865
law 7874
subst 7868 212 7823 7873 7875
+ 0 7796
= 7863 7877
= 212 7823
spec 66 207 257
spec 7879 0 7880
refl 7862
law 7882
subst 7878 214 7822 7881 7883
subst 7864 7865 7827 7876 7884
* 7859 0
+ 212 7869
= 7886 7887
+ 421 8
* 7889 0
+ 7869 59
= 7890 7891
all 7892
spec 80 207 257
spec 7893 206 7894
spec 7888 0 7895
subst 7861 7862 7827 7885 7896
= 7805 64
+ 421 0
+ 0 421
= 7899 7900
spec 18 206 257
spec 7901 207 7902
refl 7802
law 7904
subst 7898 208 7437 7903 7905
subst 7857 7858 7827 7897 7906
subst 7856 7802 7827 7907 7819
subst 7807 7845 7828 7854 7908
subst 7807 7828 7825 7844 7909
subst 7826 7803 7825 7910 7819
+ 7823 111
+ 7822 96
+ 7912 7913
+ 7830 207
+ 7829 111
+ 7915 7916
= 7917 0
+ 7822 7399
+ 7823 7919
+ 7830 7867
= 7921 7834
v n8
* 20 7923
+ 7924 11
+ 7924 0
+ 8 7926
= 7925 7927
all 7928
spec 37 7823 257
spec 7929 7822 7930
spec 7922 7399 7931
+ 111 7913
+ 7823 7933
+ 207 7916
+ 7830 7935
= 7936 7833
= 7935 0
+ 7822 210
+ 7829 320
= 7940 7867
refl 7939
law 7942
subst 7941 210 7399 7851 7943
+ 207 7867
+ 7829 1825
= 7945 7946
+ 206 11
+ 8 2340
= 7948 7949
all 7950
spec 37 111 257
spec 7951 7822 7952
spec 7947 96 7953
subst 7938 7939 7919 7944 7954
refl 7934
law 7956
subst 7937 7933 7919 7955 7957
+ 7915 0
+ 7830 1825
= 7959 7960
+ 7924 8
+ 7962 0
= 7963 7925
all 7964
spec 26 7823 257
spec 7965 111 7966
spec 7961 7913 7967
subst 7918 7934 7920 7958 7968
subst 7918 7920 7825 7932 7969
+ 7912 215
+ 7915 7799
= 7972 7959
+ 0 111
= 7799 7974
refl 215
law 7976
subst 7975 214 7822 7881 7977
refl 7971
law 7979
subst 7973 215 7913 7978 7980
+ 0 7799
= 7800 7982
= 7797 7848
refl 213
law 7985
subst 7984 212 7823 7873 7986
refl 216
law 7988
subst 7983 213 7912 7987 7989
subst 7801 7971 7914 7981 7990
subst 7801 7914 7825 7970 7991
subst 7801 7825 7803 7911 7992
subst 7801 7803 217 7821 7993
intro 7994
intro 7995
gen 7996
gen 7997
gen 7998
gen 7999
gen 8000
gen 8001
gen 8002
mp 227 7795 8003
intro 8004
+ 347 8
= 0 8006
= 8006 0
spec 6 0 257
= 8006 16
refl 200
law 8011
subst 8010 199 1 848 8012
subst 8008 5 0 8009 8013
subst 8007 200 0 8014 8012
subst 187 0 200 8015 257
intro 8016
gen 8017
gen 8018
gen 8019
mp 205 8005 8020
intro 8021
spec 18 0 257
spec 17 54 8023
= 0 234
= 234 0
s 2
s 824
= 8028 147
refl 8027
law 8030
subst 8029 2 0 882 8031
addS 0 1
law 8033
subst 8026 8027 147 8032 8034
refl 6270
law 8036
subst 8025 6270 147 8035 8037
subst 2015 6270 196 8024 8038
gen 8039
mp 198 8022 8040
intro 8041
+ 8 20
= 7406 28
refl 8043
law 8045
subst 8044 20 0 257 8046
+ 0 96
= 210 8048
refl 188
law 8050
subst 8049 96 8 257 8051
subst 3309 8043 11 8047 8052
intro 8053
intro 8054
gen 8055
gen 8056
gen 8057
gen 8058
mp 195 8042 8059
intro 8060
imp 158 83
spec 180 0 257
spec 179 8 8063
mp 8062 8064 257
mp 166 257 8065
intro 8066
dne 8067
intro 8068
gen 8069
gen 8070
mp 185 8061 8071
intro 8072
imp 247 83
spec 169 0 257
spec 168 8 8075
imp 105 83
imp 8077 261
spec 160 8 257
spec 8078 0 8079
mp 154 8080 257
mp 158 8076 8081
mp 92 257 2375
intro 8083
mp 8074 8082 8084
intro 8085
gen 8086
gen 8087
mp 181 8073 8088
intro 8089
= 131 20
imp 8091 83
all 8092
imp 8093 83
spec 143 8 257
= 265 20
imp 8096 83
all 8097
imp 8098 83
imp 92 269
imp 8099 8100
imp 92 274
imp 252 8102
all 8103
spec 109 9 257
spec 8104 0 8105
spec 8101 8 8106
imp 187 83
imp 8108 269
imp 105 8109
spec 169 8 257
spec 8110 0 8111
mp 92 8112 257
mp 162 8113 257
mp 166 8107 8114
mp 158 8115 257
mp 8094 8095 8116
intro 8117
dne 8118
intro 8119
intro 8120
gen 8121
gen 8122
mp 174 8090 8123
intro 8124
spec 152 0 257
mp 146 8126 257
spec 231 0 257
+ 228 8
= 8129 0
= 0 96
= 0 117
refl 119
law 8133
subst 8132 119 20 257 8134
refl 20
law 8136
subst 8131 20 119 8135 8137
= 8129 112
subst 256 8 147 257 2367
+ 54 8048
+ 96 147
+ 111 9
= 0 8143
= 8143 0
+ 96 196
+ 111 2028
= 8147 0
+ 54 97
+ 54 1806
= 8150 196
= 112 7974
spec 18 96 257
spec 8152 0 8153
refl 8149
law 8155
subst 8151 97 8048 8154 8156
+ 111 196
+ 54 112
= 8158 8159
+ 207 11
+ 8 1825
= 8161 8162
all 8163
spec 37 96 257
spec 8164 54 8165
spec 8160 0 8166
subst 8148 8149 8141 8157 8167
= 8143 112
refl 8142
law 8170
subst 8169 147 196 8039 8171
subst 8145 8146 8141 8168 8172
subst 8144 8142 8141 8173 8171
+ 916 0
+ 1118 8
= 8176 0
+ 1118 0
= 8178 8159
+ 2028 0
+ 54 11
= 8180 8181
all 8182
spec 26 54 257
spec 8183 96 8184
spec 8179 0 8185
subst 8177 8149 8141 8157 8186
= 8129 16
spec 8152 54 8153
= 0 4110
= 4110 0
s 2778
+ 111 1
s 8193
= 8194 147
refl 8192
law 8196
subst 8195 2778 96 2780 8197
addS 96 1
law 8199
subst 8191 8192 264 8198 8200
refl 3889
law 8202
subst 8190 3889 264 8201 8203
subst 643 3889 916 8189 8204
refl 265
law 8206
subst 8188 264 916 8205 8207
subst 8130 8175 8141 8187 8208
subst 8130 8141 8142 8174 8209
subst 8139 147 8 8140 8210
subst 8130 119 20 8138 8211
mp 8096 8128 8212
intro 8213
mp 233 257 8214
intro 8215
gen 8216
mp 150 8127 8217
intro 8218
dne 8219
mp 8099 257 8220
intro 8221
= 96 97
subst 247 0 1 257 2373
= 0 2778
refl 1190
law 8226
subst 8225 1190 20 1192 8227
subst 8223 1 0 8224 8228
subst 1111 28 8 257 8229
mp 40 257 8230
intro 8231
dne 8232
mp 8099 257 8233
intro 8234
mp 146 8222 8235
intro 8236
dne 8237
mp 8099 257 8238
intro 8239
gen 8240
mp 91 257 8241
intro 8242
dne 8243
intro 8244
intro 8245
gen 8246
gen 8247
mp 170 8125 8248
intro 8249
imp 182 4845
all 8251
imp 160 8252
all 8253
imp 86 83
= 11 1
imp 8256 83
all 8257
imp 8258 83
imp 8255 8259
all 8260
ind 160
spec 86 0 257
mp 86 257 8263
intro 8264
dne 8265
intro 8266
gen 8267
mp 8261 8262 8268
= 28 264
imp 8270 83
all 8271
imp 8272 83
= 11 228
imp 8274 83
all 8275
imp 8276 83
spec 137 0 257
spec 136 20 8278
imp 7391 279
spec 8280 0 257
= 229 9
imp 8282 83
all 8283
imp 8284 83
imp 2362 8285
spec 137 20 257
spec 8286 0 8287
mp 105 8288 257
subst 274 147 8 8140 8289
mp 8099 257 8290
intro 8291
mp 8077 8281 8292
mp 261 8279 8293
subst 8277 147 8 8140 8294
mp 8273 257 8295
intro 8296
gen 8297
mp 150 8127 8298
intro 8299
dne 8300
mp 4845 257 8301
intro 8302
= 11 264
imp 8304 83
all 8305
imp 8306 83
spec 86 9 257
subst 8307 1 0 8224 8308
mp 4845 257 8309
intro 8310
mp 146 8303 8311
intro 8312
dne 8313
intro 8314
gen 8315
intro 8316
gen 8317
mp 8254 8269 8318
mp 161 8250 8319
intro 8320
= 147 1
imp 8322 83
= 9 147
imp 8324 83
all 8325
imp 8326 83
imp 8323 8327
imp 152 8328
all 8329
imp 1737 83
= 1 147
imp 8332 83
all 8333
imp 8334 83
imp 8331 8335
ind 152
mp 1737 257 1743
intro 8338
dne 8339
intro 8340
mp 8336 8337 8341
= 147 147
spec 8325 0 257
refl 147
law 8345
mp 8343 8344 8346
intro 8347
intro 8348
intro 8349
gen 8350
mp 8330 8342 8351
mp 153 8321 8352
intro 8353
nz 0
law 8355
+ 8 147
= 8357 824
+ 0 9
= 8359 2
= 9 1
imp 8360 8361
+ 0 130
= 8363 16
= 130 8
imp 8364 8365
all 8366
spec 49 147 257
spec 8367 1 8368
spec 8362 8 8369
= 3870 0
+ 130 8
= 8372 0
= 0 1190
refl 824
law 8375
subst 8374 824 8 826 8376
subst 8373 8 824 8377 257
+ 54 16
= 0 8372
+ 915 8
= 8381 0
+ 54 21
= 8383 196
= 28 45
spec 18 8 257
spec 8385 0 8386
refl 8181
law 8388
subst 8384 11 16 8387 8389
+ 915 0
+ 54 28
= 8391 8392
spec 8183 8 8184
spec 8393 0 8394
subst 8382 8181 8379 8390 8395
= 8372 16
spec 8385 54 8386
s 1190
= 8399 147
refl 8028
law 8401
subst 8400 824 8 826 8402
addS 8 1
law 8404
subst 4211 8028 9 8403 8405
subst 5272 234 9 8406 5274
subst 2019 234 2028 8398 8407
refl 10
law 8409
subst 8397 9 2028 8408 8410
subst 8373 8180 8379 8396 8411
subst 8380 10 8379 8412 8410
+ 8 196
+ 20 2028
= 8415 0
+ 20 196
= 8417 8392
+ 96 11
+ 8 97
= 8419 8420
all 8421
spec 37 8 257
spec 8422 54 8423
spec 8418 0 8424
subst 8416 8181 8379 8390 8425
= 3870 28
refl 8357
law 8428
subst 8427 147 196 8039 8429
subst 8371 8414 8379 8426 8430
subst 8371 8379 10 8413 8431
subst 8371 10 824 8378 8432
mp 8358 8370 8433
mp 8322 8356 8434
mp 83 257 8435
intro 8436
gen 8437
mp 141 257 8438
intro 8439
dne 8440
intro 8441
gen 8442
mp 144 8354 8443
intro 8444
= 265 130
imp 8446 83
all 8447
imp 8448 83
spec 8447 0 257
+ 264 8
= 8451 147
= 0 119
refl 28
law 8454
subst 8453 28 8 257 8455
subst 256 8 28 8456 2367
= 8451 0
+ 54 45
s 28
s 119
= 0 8461
= 8461 0
+ 45 54
+ 8 96
+ 8465 54
= 8466 0
+ 0 915
= 8414 8181
spec 37 0 257
spec 36 54 8470
spec 8469 20 8471
+ 0 3873
+ 8 3889
= 8474 11
= 97 8048
spec 18 20 257
spec 8476 54 8477
refl 8473
law 8479
subst 8475 3873 915 8478 8480
+ 8465 0
= 8482 8420
spec 26 0 257
spec 25 20 8484
spec 8483 54 8485
subst 8467 8473 8468 8481 8486
subst 8467 8468 8459 8472 8487
s 45
= 0 8466
+ 45 1
s 8491
+ 8465 1
s 8493
= 8494 147
add0 45
law 8496
refl 8492
law 8498
subst 8495 8491 45 8497 8499
addS 45 1
law 8501
subst 8467 8492 8489 8500 8502
refl 8464
law 8504
subst 8490 8464 8489 8503 8505
= 8461 147
spec 8476 0 8477
refl 8460
law 8509
subst 8507 28 45 8508 8510
subst 8463 8489 8464 8506 8511
subst 8463 8464 8459 8488 8512
subst 8462 8460 8459 8513 8510
+ 916 8
= 8515 0
+ 54 119
= 8517 196
refl 8392
law 8519
subst 8518 28 45 8508 8520
= 8175 8149
spec 8183 20 8184
spec 8522 0 8523
subst 8516 8392 8459 8521 8524
= 8451 16
= 0 3889
= 3889 0
= 8192 147
refl 8399
law 8530
subst 8529 1190 20 1192 8531
addS 20 1
law 8533
subst 8528 8399 130 8532 8534
refl 3873
law 8536
subst 8527 3873 130 8535 8537
subst 637 3873 915 8478 8538
refl 131
law 8540
subst 8526 130 915 8539 8541
subst 8458 8391 8459 8525 8542
subst 8458 8459 8460 8514 8543
subst 8452 28 8 8457 8544
mp 132 8450 8545
intro 8546
mp 8449 257 8547
intro 8548
gen 8549
mp 91 257 8550
intro 8551
dne 8552
intro 8553
gen 8554
gen 8555
mp 138 8445 8556
intro 8557
+ 207 96
+ 8559 0
= 8560 117
imp 8561 83
all 8562
imp 8563 83
+ 206 111
+ 8565 0
= 8566 8559
imp 8567 83
all 8568
imp 8569 83
+ 8559 11
= 8571 117
spec 8568 11 257
+ 8565 21
= 8574 8048
= 0 207
= 0 2345
refl 1817
law 8578
subst 8577 1817 111 257 8579
refl 111
law 8581
subst 8576 111 1817 8580 8582
= 8574 2346
= 0 1806
refl 97
law 8586
subst 8585 97 20 257 8587
subst 8131 20 97 8588 8137
= 8574 0
+ 96 207
+ 8 8591
+ 0 8592
+ 1817 97
+ 2345 1806
= 0 8595
= 8595 0
+ 8 207
+ 8598 8048
+ 20 206
+ 8 111
+ 8600 8601
= 8602 0
+ 0 8591
+ 8 8604
spec 8422 0 8423
spec 35 8591 8606
+ 207 8048
+ 8 8608
+ 206 8601
+ 20 8610
= 8611 28
= 8610 0
+ 0 8559
+ 8 8565
= 8615 11
+ 0 206
= 2340 8617
spec 18 207 257
spec 8618 96 8619
refl 8614
law 8621
subst 8616 8559 8591 8620 8622
+ 421 11
+ 8 7899
= 8624 8625
all 8626
spec 37 207 257
spec 8627 0 8628
spec 7950 96 8629
subst 8613 8614 8604 8623 8630
refl 8609
law 8632
subst 8612 8608 8604 8631 8633
+ 8600 0
+ 20 2340
= 8635 8636
+ 119 0
= 8638 8419
all 8639
spec 26 8 257
spec 8640 207 8641
spec 8637 8048 8642
subst 8603 8609 8605 8634 8643
subst 8603 8605 8593 8607 8644
+ 8598 97
+ 8600 1806
= 8647 8635
refl 8646
law 8649
subst 8648 97 8048 8154 8650
+ 0 1806
= 8595 8652
spec 8618 8 8619
refl 8594
law 8655
subst 8653 1817 8598 8654 8656
subst 8597 8646 8599 8651 8657
subst 8597 8599 8593 8645 8658
subst 8596 8594 8593 8659 8656
+ 8591 16
+ 111 206
+ 8662 8043
= 8663 0
+ 0 8598
+ 96 8665
+ 8 8600
+ 111 8667
= 8668 0
+ 96 8598
+ 0 8670
+ 111 8600
+ 8 8672
= 8673 11
+ 111 28
+ 20 112
= 8675 8676
spec 8164 8 8165
spec 8677 207 8678
refl 8671
law 8680
subst 8674 8670 8592 8679 8681
+ 111 11
+ 8 112
= 8683 8684
spec 8164 0 8165
spec 8685 8598 8686
subst 8669 8671 8593 8682 8687
+ 207 16
+ 96 8689
+ 206 8043
+ 111 8691
= 8692 112
= 8691 0
+ 0 1817
+ 8 2345
= 8696 11
refl 8695
law 8698
subst 8697 1817 8598 8654 8699
spec 7950 8 8629
subst 8694 8695 8665 8700 8701
refl 8690
law 8703
subst 8693 8689 8665 8702 8704
+ 8662 0
+ 111 2340
= 8706 8707
+ 1817 0
= 8709 8161
all 8710
spec 26 96 257
spec 8711 207 8712
spec 8708 16 8713
subst 8664 8690 8666 8705 8714
subst 8664 8666 8593 8688 8715
+ 8591 11
+ 8662 21
= 8718 8706
refl 8717
law 8720
subst 8719 11 16 8387 8721
+ 0 21
= 8574 8723
refl 8571
law 8725
subst 8724 8559 8591 8620 8726
subst 8590 8717 8661 8722 8727
subst 8590 8661 8593 8716 8728
subst 8590 8593 8594 8660 8729
subst 8584 97 20 8589 8730
subst 8575 1817 111 8583 8731
mp 8572 8573 8732
intro 8733
mp 8570 257 8734
intro 8735
gen 8736
mp 100 257 8737
intro 8738
dne 8739
mp 8564 257 8740
intro 8741
gen 8742
mp 115 257 8743
intro 8744
dne 8745
intro 8746
intro 8747
gen 8748
gen 8749
gen 8750
gen 8751
mp 129 8558 8752
intro 8753
= 112 20
imp 8755 83
all 8756
imp 8757 83
= 8683 20
spec 1827 11 257
+ 207 21
= 8761 0
= 8761 16
= 0 111
= 0 1701
refl 1806
law 8766
subst 8765 1806 96 257 8767
refl 96
law 8769
subst 8764 96 1806 8768 8770
+ 0 8601
+ 1806 0
+ 1701 8
= 0 8774
= 8774 0
+ 8601 0
+ 20 207
+ 8778 8
= 8779 0
+ 8 7974
spec 35 111 8606
+ 20 1817
= 8783 28
spec 7849 0 7850
refl 8684
law 8786
subst 8784 112 7974 8785 8787
+ 8778 0
+ 20 1825
= 8789 8790
spec 8640 111 8641
spec 8791 0 8792
subst 8780 8684 8781 8788 8793
subst 8780 8781 8772 8782 8794
= 8774 16
spec 7849 8 7850
refl 8773
law 8798
subst 8796 1806 8601 8797 8799
subst 8776 8777 8772 8795 8800
subst 8775 8773 8772 8801 8799
+ 111 16
+ 207 8043
= 8804 0
+ 8 1701
= 8806 11
refl 8652
law 8808
subst 8807 1806 8601 8797 8809
spec 7951 0 7952
spec 8163 8 8811
subst 8805 8652 8772 8810 8812
= 8761 1825
refl 8683
law 8815
subst 8814 11 16 8387 8816
subst 8762 8803 8772 8813 8817
subst 8762 8772 8773 8802 8818
subst 8763 1806 96 8771 8819
subst 8762 97 20 8589 8820
mp 8759 8760 8821
intro 8822
mp 1829 257 8823
intro 8824
gen 8825
mp 100 257 8826
intro 8827
dne 8828
mp 8758 257 8829
intro 8830
gen 8831
mp 100 257 8832
intro 8833
dne 8834
intro 8835
intro 8836
gen 8837
gen 8838
gen 8839
mp 110 8754 8840
intro 8841
= 824 0
spec 90 1 257
= 1190 0
subst 8845 8 0 257 826
mp 8843 8844 8846
intro 8847
intro 8848
gen 8849
gen 8850
mp 95 8842 8851
intro 8852
spec 84 0 257
mp 6 8854 8009
intro 8855
gen 8856
mp 87 8853 8857
intro 8858
* 188 8
= 8860 0
* 0 21
* 8 188
= 8863 0
* 0 20
+ 8865 64
* 8 96
* 8 20
+ 8867 8868
= 8869 0
+ 70 64
+ 7809 8868
= 8872 7811
spec 66 0 257
spec 65 8 8874
refl 8871
law 8876
subst 8873 64 59 8875 8877
+ 0 8868
= 8869 8879
spec 65 20 8874
refl 8866
law 8882
subst 8880 8865 70 8881 8883
subst 8870 8871 77 8878 8884
* 8 97
+ 8867 59
= 8886 8887
spec 74 0 257
spec 73 20 8889
spec 8888 8 8890
subst 8864 8866 77 8885 8891
* 188 0
* 0 188
= 8893 8894
spec 66 21 257
spec 8895 0 8896
subst 8861 8862 77 8892 8897
gen 8898
gen 8899
gen 8900
mp 81 8859 8901
intro 8902
* 20 8357
* 20 147
+ 69 8905
= 8904 8906
imp 72 8907
all 8908
* 8 2
* 8 1
+ 59 8911
= 8910 8912
ind 72
* 20 824
= 8915 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8919 8920
* 20 1
= 0 8922
mul0 8
law 8924
refl 8911
law 8926
subst 8923 8911 1 8925 8927
refl 8918
law 8929
subst 8921 1 8911 8928 8930
= 0 8919
add0 59
law 8933
subst 8932 8918 59 8934 8930
subst 8917 8918 8912 8931 8935
= 8915 70
refl 8910
law 8938
subst 8937 2 0 882 8939
subst 8916 59 8912 8936 8940
mp 8913 8914 8941
* 96 3870
= 8943 0
* 20 12
s 21
* 96 8946
= 8947 0
+ 68 20
* 96 21
+ 8950 96
= 8951 0
+ 71 20
* 96 20
+ 8954 7809
+ 8955 96
= 8956 0
+ 70 20
+ 69 8958
+ 7809 96
+ 8954 8960
+ 8954 0
= 8961 8962
* 96 9
= 0 8964
mulS 20 0
law 8966
refl 8905
law 8968
subst 8965 8905 8958 8967 8969
refl 8959
law 8971
subst 8963 8958 8905 8970 8972
+ 8955 0
+ 8954 7811
= 8974 8975
* 111 96
+ 8977 8
+ 8978 0
+ 8977 11
= 8979 8980
all 8981
spec 26 69 257
spec 8982 70 8983
spec 8976 20 8984
subst 8957 8959 8906 8973 8985
= 8951 8048
refl 8949
law 8988
subst 8987 68 71 257 8989
subst 8952 8953 8906 8986 8990
mulS 20 11
law 8992
subst 8948 8949 8906 8991 8993
* 96 0
= 8943 8995
addS 8 0
law 8997
refl 8904
law 8999
subst 8996 8357 12 8998 9000
subst 8944 8945 8906 8994 9001
intro 9002
gen 9003
mp 8909 8942 9004
gen 9005
gen 9006
mp 75 8903 9007
intro 9008
* 8 147
* 147 8
= 9010 9011
imp 65 9012
all 9013
* 0 1
= 9015 51
ind 65
= 8911 0
= 0 358
refl 51
law 9020
subst 9019 51 1 870 9021
mul0 0
law 9023
subst 9018 1 51 9022 9024
mp 9016 9017 9025
* 20 9
= 9027 0
+ 59 8
+ 69 20
= 9030 0
+ 64 8
* 9 20
= 0 9033
spec 62 0 257
spec 61 8 9035
refl 9011
law 9037
subst 9034 9011 9032 9036 9038
= 9030 45
refl 9029
law 9041
subst 9040 59 64 257 9042
subst 9031 9032 9011 9039 9043
mulS 8 0
law 9045
subst 9028 9029 9011 9044 9046
intro 9047
gen 9048
mp 9014 9026 9049
gen 9050
mp 67 9009 9051
intro 9052
* 9 147
+ 9010 147
= 9054 9055
imp 61 9056
all 9057
* 147 1
+ 9015 1
= 9059 9060
ind 61
* 9 1
= 9063 0
+ 8911 1
= 0 9065
add0 9015
law 9067
refl 9060
law 9069
subst 9066 9060 9015 9068 9070
= 0 8911
refl 9015
law 9073
subst 9072 9015 1 9024 9074
subst 1364 9015 9060 9071 9075
mul0 147
law 9077
subst 9064 1 9060 9076 9078
mp 9061 9062 9079
* 130 9
= 9081 0
+ 58 9
* 130 8
+ 9084 130
= 9085 0
+ 60 9
+ 69 8
+ 9088 130
= 9089 0
+ 60 8
s 9091
+ 9088 20
s 9093
= 9094 0
+ 9029 0
s 9096
+ 9030 8
s 9098
= 9099 0
+ 9029 147
+ 9030 9
= 9102 8359
= 0 9027
refl 9010
law 9105
subst 9104 9010 9029 9046 9106
refl 9101
law 9108
subst 9103 9029 9010 9107 9109
= 0 9102
addS 9029 0
law 9112
subst 9111 9101 9097 9113 9109
subst 9100 9101 9055 9110 9114
= 9094 147
+ 9088 0
+ 8920 8
= 9117 9118
+ 8954 8
+ 9120 0
+ 8962 8
= 9121 9122
all 9123
spec 32 59 257
spec 9124 0 9125
spec 9119 8 9126
refl 9092
law 9128
subst 9116 9091 9096 9127 9129
subst 9095 9097 9055 9115 9130
addS 60 8
law 9132
subst 9090 9092 9055 9131 9133
= 9085 8363
refl 9083
law 9136
subst 9135 58 60 257 9137
subst 9086 9087 9055 9134 9138
mulS 9 0
law 9140
subst 9082 9083 9055 9139 9141
intro 9142
gen 9143
mp 9058 9080 9144
gen 9145
mp 63 9053 9146
intro 9147
* 54 147
= 9149 147
imp 56 9150
all 9151
* 54 1
= 9153 1
ind 56
mul0 54
law 9156
mp 9154 9155 9157
* 54 9
= 9159 0
+ 345 54
= 9161 0
s 2718
+ 345 1
s 9164
= 9165 0
s 55
s 345
= 9168 147
refl 9167
law 9170
subst 9169 55 0 257 9171
= 9165 147
add0 55
law 9174
refl 9163
law 9176
subst 9173 2718 55 9175 9177
subst 9166 9167 147 9172 9178
addS 55 1
law 9180
subst 9162 9163 147 9179 9181
mulS 54 0
law 9183
subst 9160 2566 147 9182 9184
intro 9185
gen 9186
mp 9152 9158 9187
mp 57 9148 9188
intro 9189
* 1 147
= 9191 1
imp 52 9192
all 9193
* 1 1
= 9195 1
ind 52
mul0 1
law 9198
mp 9196 9197 9199
* 1 9
= 9201 0
+ 358 1
= 9203 0
add0 51
law 9205
subst 9204 51 1 257 9206
mulS 1 0
law 9208
subst 9202 586 1 9207 9209
intro 9210
gen 9211
mp 9194 9200 9212
mp 53 9190 9213
intro 9214
= 97 28
= 96 20
imp 9216 9217
= 112 11
imp 9219 806
all 9220
spec 43 20 257
spec 9221 8 9222
spec 9218 0 9223
= 119 0
= 8465 0
spec 17 8 8023
subst 9226 16 11 9227 257
subst 9225 45 11 9228 8508
mp 39 9224 9229
intro 9230
gen 9231
gen 9232
gen 9233
mp 50 9215 9234
intro 9235
+ 20 147
= 9237 8357
imp 9238 40
imp 41 9239
all 9240
= 824 2
imp 9242 88
ind 41
subst 8845 2 0 882 257
subst 187 824 0 9245 8377
intro 9246
mp 9243 9244 9247
= 8460 12
inj 28 11
law 9250
+ 96 9
= 9252 0
subst 9253 8357 12 8998 257
= 0 9252
addS 20 0
law 9256
refl 9237
law 9258
subst 9255 9237 8460 9257 9259
subst 8463 9237 12 9254 9260
mp 9249 9251 9261
mp 39 257 9262
intro 9263
intro 9264
gen 9265
mp 9241 9248 9266
gen 9267
gen 9268
mp 44 9236 9269
intro 9270
+ 96 21
= 9272 0
+ 8043 0
+ 7406 0
+ 20 97
= 9275 9276
spec 8640 20 8641
spec 9277 0 9278
= 283 16
spec 8476 8 8477
refl 22
law 9282
subst 9280 21 8043 9281 9283
subst 1469 9274 34 9279 9284
= 0 283
+ 96 28
= 1758 9287
= 8773 8683
all 9289
spec 26 20 257
spec 9290 8 9291
spec 9288 0 9292
subst 9286 22 23 9293 9283
subst 9273 22 34 9285 9294
gen 9295
gen 9296
gen 9297
mp 38 9271 9298
intro 9299
+ 20 16
+ 119 20
= 0 9302
spec 9290 0 9291
spec 8639 8 9304
refl 29
law 9306
subst 9303 29 9301 9305 9307
= 9272 97
refl 23
law 9310
subst 9309 11 16 8387 9311
subst 9273 9301 29 9308 9312
subst 1469 23 29 9313 9293
gen 9314
gen 9315
gen 9316
mp 33 9300 9317
intro 9318
+ 20 8357
= 1918 9320
imp 24 9321
all 9322
+ 11 1
+ 8 2
= 9324 9325
ind 24
+ 21 1
= 9328 0
= 21 28
= 0 824
refl 2
law 9332
subst 9331 2 0 882 9333
refl 11
law 9335
subst 9330 0 2 9334 9336
add0 11
law 9338
subst 9329 11 9325 9337 9339
mp 9326 9327 9340
s 23
s 9272
= 9343 0
+ 20 12
+ 96 8946
= 9346 97
= 0 3870
subst 9348 8357 12 8998 8429
refl 9345
law 9350
subst 9347 12 8357 9349 9351
= 0 9346
addS 20 11
law 9354
subst 9353 9345 9342 9355 9351
subst 9344 9345 9320 9352 9356
= 284 147
refl 336
law 9359
subst 9358 22 23 257 9360
subst 1386 9342 9320 9357 9361
addS 21 0
law 9363
subst 1929 336 9320 9362 9364
intro 9365
gen 9366
mp 9323 9341 9367
gen 9368
gen 9369
mp 27 9319 9370
intro 9371
+ 147 8
= 8357 9373
imp 17 9374
all 9375
= 2 5
ind 17
= 0 818
refl 5
law 9380
subst 9379 5 0 8009 9381
subst 8843 0 5 9382 882
mp 9377 9378 9383
= 8946 0
s 16
+ 9 20
= 0 9387
spec 14 0 257
spec 13 8 9389
refl 9373
law 9391
subst 9388 9373 9386 9390 9392
= 8946 147
refl 12
law 9395
subst 9394 11 16 257 9396
subst 9385 9386 9373 9393 9397
subst 8371 12 9373 9398 8998
intro 9399
gen 9400
mp 9376 9384 9401
gen 9402
mp 19 9372 9403
intro 9404
+ 9 147
s 8357
= 9406 9407
imp 13 9408
all 9409
+ 147 1
= 9411 8027
ind 13
+ 9 1
= 9414 0
subst 8324 0 2 9334 8346
add0 147
law 9417
subst 9415 147 8027 9416 9418
mp 9412 9413 9419
+ 130 9
= 9421 0
s 10
s 8372
= 9424 0
s 12
s 8946
= 9427 147
refl 9426
law 9429
subst 9428 12 8357 9349 9430
= 9424 147
refl 9423
law 9433
subst 9432 10 12 257 9434
subst 9425 9426 9407 9431 9435
addS 9 0
law 9437
subst 9422 9423 9407 9436 9438
intro 9439
gen 9440
mp 9410 9420 9441
gen 9442
mp 15 9405 9443
intro 9444
+ 1 147
= 9446 147
imp 6 9447
all 9448
ind 6
mp 585 9450 832
+ 1 9
= 9452 0
s 5
s 818
= 9455 147
refl 9454
law 9457
subst 9456 5 0 257 9458
addS 1 0
law 9460
subst 9453 9454 147 9459 9461
intro 9462
gen 9463
mp 9449 9451 9464
mp 7 9445 9465
intro 9466
gen 882
mp 4 9467 9468"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = (Nat.succ n0)) → False)) → False) → (n3 = n2)) → ((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n2) → False)) → False) → (n3 = (Nat.succ n2))) → False)) → False) → (((n1 = (Nat.succ n0)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = n1))) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = (Nat.succ n0))) → (n3 = n2)) ∧ ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n2)) → (n3 = (Nat.succ n2)))) → (((n1 = (Nat.succ n0)) → False) → (n3 = n1)))))))) :=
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
