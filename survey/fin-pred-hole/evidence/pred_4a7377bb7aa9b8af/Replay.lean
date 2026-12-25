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
v n4
s 27
+ 28 2
= 29 4
imp 30 6
all 31
imp 32 6
+ 2 12
= 34 14
imp 33 35
= 17 27
imp 37 6
all 38
imp 39 6
= 2 14
imp 40 41
imp 42 6
imp 36 43
imp 44 6
+ 0 2
= 46 27
imp 47 6
all 48
imp 49 6
+ 14 2
= 51 10
imp 52 6
all 53
imp 54 6
imp 50 55
imp 45 56
imp 26 57
all 58
all 59
all 60
all 61
all 62"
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
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
imp 166 83
imp 178 158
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
s 203
+ 224 0
= 225 96
imp 226 83
all 227
imp 228 83
+ 8 54
= 230 20
imp 229 231
= 97 203
imp 233 83
all 234
imp 235 83
= 8 20
imp 236 237
s 111
+ 239 0
= 240 96
imp 241 83
all 242
imp 243 83
+ 0 54
= 245 20
imp 244 246
= 97 111
imp 248 83
all 249
imp 250 83
= 0 20
imp 251 252
imp 229 83
hyp
imp 174 83
spec 180 0 255
spec 179 8 257
+ 119 20
s 259
+ 260 0
= 261 259
imp 262 83
all 263
imp 264 83
spec 143 29 255
+ 20 96
+ 267 9
+ 268 0
= 269 259
imp 270 83
all 271
imp 272 83
= 261 268
imp 274 83
all 275
imp 276 83
+ 117 96
s 278
+ 279 0
+ 96 111
+ 281 130
= 280 282
imp 283 83
all 284
imp 285 83
+ 282 0
= 287 8
imp 288 83
all 289
imp 290 83
= 280 8
imp 292 83
all 293
imp 294 83
imp 291 295
imp 286 296
+ 203 96
+ 298 111
s 299
+ 300 0
= 301 20
imp 302 83
all 303
imp 304 83
= 301 8
imp 306 83
all 307
imp 308 83
imp 92 309
imp 305 310
all 311
+ 8 20
+ 313 147
s 29
spec 109 315 255
spec 312 314 316
spec 297 29 317
+ 315 1
= 319 314
spec 275 1 255
+ 260 1
= 322 0
* 54 8
* 54 20
* 1 96
* 1 111
+ 327 54
+ 326 328
+ 325 329
+ 324 330
+ 55 331
= 0 268
= 268 0
+ 327 1
+ 326 335
+ 325 336
+ 324 337
+ 51 338
* 1 8
+ 195 329
+ 340 341
+ 55 342
+ 339 343
+ 338 342
= 345 331
+ 1 54
= 347 54
* 54 96
* 1 203
+ 350 1
+ 327 351
+ 349 352
+ 325 353
+ 350 54
+ 327 355
+ 326 356
+ 195 357
+ 354 358
+ 349 356
+ 325 360
= 359 361
+ 51 354
+ 55 358
+ 363 364
+ 55 361
= 365 366
imp 362 367
imp 348 368
* 54 111
* 1 202
+ 371 1
+ 350 372
+ 370 373
+ 349 374
+ 371 54
+ 350 376
+ 327 377
+ 326 378
+ 375 379
= 380 8
+ 51 375
+ 55 379
+ 382 383
+ 55 8
= 384 385
imp 381 386
imp 348 387
all 388
= 347 20
* 54 203
v n7
* 1 392
+ 393 1
+ 371 394
+ 391 395
+ 370 396
+ 393 54
+ 371 398
+ 350 399
+ 327 400
+ 397 401
= 402 8
+ 51 397
+ 55 401
+ 404 405
= 406 213
imp 403 407
imp 390 408
all 409
all 410
* 54 202
v n8
* 1 413
+ 414 1
+ 393 415
+ 412 416
+ 391 417
+ 418 96
= 419 8
+ 51 418
+ 55 96
+ 421 422
= 423 213
imp 420 424
imp 390 425
all 426
all 427
all 428
+ 51 111
+ 430 422
= 431 213
imp 207 432
imp 390 433
all 434
all 435
all 436
all 437
+ 1 203
= 439 20
+ 430 211
= 441 213
imp 207 442
imp 440 443
all 444
all 445
all 446
all 447
all 448
spec 222 1 255
spec 449 54 450
spec 438 338 451
spec 429 342 452
spec 411 54 453
spec 389 331 454
spec 369 0 455
spec 6 54 255
mp 348 456 457
+ 337 341
= 459 330
+ 54 1
= 461 54
+ 353 357
= 463 360
+ 55 353
+ 51 357
+ 465 466
+ 55 360
= 467 468
imp 464 469
imp 462 470
+ 374 378
= 472 8
+ 55 374
+ 51 378
+ 474 475
= 476 385
imp 473 477
imp 462 478
all 479
= 461 20
+ 396 400
= 482 8
+ 55 396
+ 51 400
+ 484 485
= 486 213
imp 483 487
imp 481 488
all 489
all 490
+ 417 96
= 492 8
+ 55 417
+ 51 96
+ 494 495
= 496 213
imp 493 497
imp 481 498
all 499
all 500
all 501
+ 55 111
+ 503 495
= 504 213
imp 207 505
imp 481 506
all 507
all 508
all 509
all 510
+ 54 203
= 512 20
+ 503 211
= 514 213
imp 207 515
imp 513 516
all 517
all 518
all 519
all 520
all 521
spec 222 54 255
spec 522 1 523
spec 511 337 524
spec 502 341 525
spec 491 54 526
spec 480 330 527
spec 471 8 528
spec 3 54 255
mp 462 529 530
+ 336 329
= 532 329
+ 352 356
= 534 356
+ 55 352
+ 51 356
+ 536 537
+ 55 356
= 538 539
imp 535 540
imp 462 541
+ 373 377
= 543 8
+ 55 373
+ 51 377
+ 545 546
= 547 385
imp 544 548
imp 462 549
all 550
+ 395 399
= 552 8
+ 55 395
+ 51 399
+ 554 555
= 556 213
imp 553 557
imp 481 558
all 559
all 560
+ 416 96
= 562 8
+ 55 416
+ 564 495
= 565 213
imp 563 566
imp 481 567
all 568
all 569
all 570
spec 511 336 524
spec 571 329 572
spec 561 54 573
spec 551 329 574
spec 542 20 575
mp 462 576 530
+ 335 328
= 578 328
+ 1 1
= 580 1
+ 351 355
= 582 355
+ 51 351
+ 51 355
+ 584 585
= 586 585
imp 583 587
imp 581 588
+ 372 376
= 590 8
+ 51 372
+ 51 376
+ 592 593
+ 51 8
= 594 595
imp 591 596
imp 581 597
all 598
= 580 20
+ 394 398
= 601 8
+ 51 394
+ 51 398
+ 603 604
= 605 213
imp 602 606
imp 600 607
all 608
all 609
+ 415 96
= 611 8
+ 51 415
+ 613 495
= 614 213
imp 612 615
imp 600 616
all 617
all 618
all 619
+ 430 495
= 621 213
imp 207 622
imp 600 623
all 624
all 625
all 626
all 627
spec 449 1 450
spec 628 335 629
spec 620 328 630
spec 610 1 631
spec 599 328 632
spec 589 96 633
spec 3 1 255
mp 581 634 635
+ 51 1
+ 51 54
+ 637 638
= 639 638
imp 348 640
imp 581 641
= 347 8
= 639 595
imp 643 644
imp 581 645
all 646
= 639 213
imp 643 648
imp 600 649
all 650
all 651
+ 1 96
= 653 8
+ 637 495
= 655 213
imp 654 656
imp 600 657
all 658
all 659
all 660
spec 628 1 629
spec 661 54 662
spec 652 1 663
spec 647 54 664
spec 642 111 665
mp 581 666 635
mp 348 667 457
mp 579 636 668
mp 533 577 669
mp 460 531 670
mp 346 458 671
= 147 343
= 313 339
+ 340 354
= 267 675
= 9 0
+ 675 0
= 268 678
imp 677 679
imp 676 680
= 281 8
= 130 0
= 282 11
imp 683 684
imp 682 685
all 686
+ 111 203
= 688 8
+ 688 20
= 690 11
imp 183 691
imp 689 692
all 693
all 694
spec 190 313 255
spec 695 147 696
spec 687 339 697
spec 681 343 698
= 267 0
+ 195 336
+ 324 701
+ 51 702
+ 340 337
+ 51 704
+ 703 705
+ 702 704
= 707 338
+ 326 352
+ 325 709
+ 195 353
+ 710 711
= 712 354
+ 51 710
+ 51 711
+ 714 715
= 716 363
imp 713 717
imp 581 718
+ 327 373
+ 349 720
+ 326 374
+ 721 722
= 723 8
+ 51 721
+ 51 722
+ 725 726
= 727 595
imp 724 728
imp 581 729
all 730
+ 350 395
+ 370 732
+ 327 396
+ 733 734
= 735 8
+ 51 733
+ 51 734
+ 737 738
= 739 213
imp 736 740
imp 600 741
all 742
all 743
+ 371 416
+ 391 745
+ 746 96
= 747 8
+ 51 746
+ 749 495
= 750 213
imp 748 751
imp 600 752
all 753
all 754
all 755
spec 628 702 629
spec 756 704 757
spec 744 1 758
spec 731 338 759
spec 719 0 760
mp 581 761 635
+ 701 337
= 763 337
+ 709 353
= 765 353
+ 55 709
+ 51 353
+ 767 768
= 769 465
imp 766 770
imp 462 771
+ 720 374
= 773 8
+ 55 720
+ 51 374
+ 775 776
= 777 385
imp 774 778
imp 462 779
all 780
+ 732 396
= 782 8
+ 55 732
+ 51 396
+ 784 785
= 786 213
imp 783 787
imp 481 788
all 789
all 790
+ 745 96
= 792 8
+ 55 745
+ 794 495
= 795 213
imp 793 796
imp 481 797
all 798
all 799
all 800
spec 511 701 524
spec 801 337 802
spec 791 54 803
spec 781 337 804
spec 772 8 805
mp 462 806 530
+ 336 336
= 808 336
+ 352 352
= 810 352
+ 51 352
+ 812 536
= 813 536
imp 811 814
imp 348 815
+ 373 373
= 817 8
+ 51 373
+ 819 545
= 820 385
imp 818 821
imp 348 822
all 823
+ 395 395
= 825 8
+ 51 395
+ 827 554
= 828 213
imp 826 829
imp 390 830
all 831
all 832
+ 51 416
+ 834 422
= 835 213
imp 563 836
imp 390 837
all 838
all 839
all 840
spec 438 336 451
spec 841 336 842
spec 833 54 843
spec 824 336 844
spec 816 20 845
mp 348 846 457
+ 335 335
= 848 335
+ 351 351
= 850 351
+ 584 584
= 852 584
imp 851 853
imp 581 854
+ 372 372
= 856 8
+ 592 592
= 858 595
imp 857 859
imp 581 860
all 861
+ 394 394
= 863 8
+ 603 603
= 865 213
imp 864 866
imp 600 867
all 868
all 869
spec 620 335 630
spec 870 1 871
spec 862 335 872
spec 855 96 873
mp 581 874 635
+ 637 637
= 876 637
imp 581 877
imp 581 878
= 580 8
= 876 595
imp 880 881
imp 581 882
all 883
= 876 213
imp 880 885
imp 600 886
all 887
all 888
spec 661 1 662
spec 889 1 890
spec 884 1 891
spec 879 111 892
mp 581 893 635
mp 581 894 635
mp 849 875 895
mp 809 847 896
mp 764 807 897
mp 708 762 898
= 20 705
= 8 703
+ 340 710
= 20 902
= 96 0
+ 902 0
= 267 905
imp 904 906
imp 903 907
= 111 0
= 281 11
imp 909 910
imp 182 911
all 912
= 111 8
= 117 11
imp 183 915
imp 914 916
all 917
all 918
spec 190 8 255
spec 919 20 920
spec 913 703 921
spec 908 705 922
= 0 902
= 902 0
+ 1 8
spec 6 8 255
+ 1 702
+ 1 710
= 929 5
= 710 0
+ 8 1
add0 8
law 933
+ 8 701
+ 20 709
= 936 28
= 709 0
add0 1
law 939
+ 1 336
+ 1 352
= 942 5
= 352 0
+ 1 335
+ 1 351
= 946 5
= 351 0
= 351 2
spec 52 111 255
refl 335
law 951
subst 949 327 1 950 952
subst 948 580 1 940 953
refl 945
law 955
subst 947 335 1 954 956
+ 0 351
= 352 958
spec 52 96 255
refl 336
law 961
subst 959 326 1 960 962
subst 944 945 580 957 963
subst 944 580 1 940 964
refl 941
law 966
subst 943 336 1 965 967
+ 0 352
= 709 969
spec 52 20 255
refl 701
law 972
subst 970 195 1 971 973
subst 938 941 580 968 974
subst 938 580 1 940 975
refl 935
law 977
subst 937 701 1 976 978
+ 0 709
= 710 980
spec 56 8 255
refl 702
law 983
subst 981 324 8 982 984
subst 931 935 932 979 985
subst 931 932 8 934 986
refl 928
law 988
subst 930 702 8 987 989
+ 0 710
= 902 991
spec 52 0 255
refl 703
law 994
subst 992 51 1 993 995
subst 925 928 926 990 996
subst 925 926 8 927 997
subst 924 703 8 998 995
mp 901 923 999
+ 340 711
= 0 1001
= 1001 0
+ 1 20
spec 6 20 255
+ 1 704
+ 1 711
= 1007 5
= 711 0
+ 1 337
+ 1 353
= 1011 5
= 353 0
+ 20 1
add0 20
law 1015
+ 20 336
+ 96 352
= 1018 97
refl 1017
law 1020
subst 1019 336 1 965 1021
= 353 969
spec 56 20 255
refl 337
law 1025
subst 1023 325 20 1024 1026
subst 1013 1017 1014 1022 1027
subst 1013 1014 20 1016 1028
refl 1010
law 1030
subst 1012 337 20 1029 1031
+ 0 353
= 711 1033
spec 52 8 255
refl 704
law 1036
subst 1034 340 1 1035 1037
subst 1009 1010 1004 1032 1038
subst 1009 1004 20 1005 1039
refl 1006
law 1041
subst 1008 704 20 1040 1042
+ 0 711
= 1001 1044
refl 705
law 1046
subst 1045 51 1 993 1047
subst 1003 1006 1004 1043 1048
subst 1003 1004 20 1005 1049
subst 1002 705 20 1050 1047
mp 900 1000 1051
subst 700 706 339 899 1052
mp 674 699 1053
+ 54 8
= 1055 0
+ 51 342
+ 340 701
+ 55 1058
+ 1057 1059
+ 342 1058
= 1061 342
+ 195 709
+ 358 1063
= 1064 358
+ 51 358
+ 55 1063
+ 1066 1067
= 1068 364
imp 1065 1069
imp 348 1070
+ 326 720
+ 379 1072
= 1073 8
+ 51 379
+ 55 1072
+ 1075 1076
= 1077 385
imp 1074 1078
imp 348 1079
all 1080
+ 327 732
+ 401 1082
= 1083 8
+ 51 401
+ 55 1082
+ 1085 1086
= 1087 213
imp 1084 1088
imp 390 1089
all 1090
all 1091
+ 414 54
+ 393 1093
+ 371 1094
+ 350 1095
+ 1096 96
= 1097 8
+ 51 1096
+ 1099 422
= 1100 213
imp 1098 1101
imp 390 1102
all 1103
all 1104
all 1105
spec 438 342 451
spec 1106 1058 1107
spec 1092 54 1108
spec 1081 342 1109
spec 1071 0 1110
mp 348 1111 457
+ 341 701
= 1113 341
+ 357 709
= 1115 357
+ 51 709
+ 466 1117
= 1118 466
imp 1116 1119
imp 581 1120
+ 378 720
= 1122 8
+ 51 720
+ 475 1124
= 1125 595
imp 1123 1126
imp 581 1127
all 1128
+ 400 732
= 1130 8
+ 51 732
+ 485 1132
= 1133 213
imp 1131 1134
imp 600 1135
all 1136
all 1137
+ 1095 96
= 1139 8
+ 51 1095
+ 1141 495
= 1142 213
imp 1140 1143
imp 600 1144
all 1145
all 1146
all 1147
spec 628 341 629
spec 1148 701 1149
spec 1138 1 1150
spec 1129 341 1151
spec 1121 8 1152
mp 581 1153 635
+ 329 336
= 1155 329
+ 356 352
= 1157 356
+ 537 812
= 1159 537
imp 1158 1160
imp 581 1161
+ 377 373
= 1163 8
+ 546 819
= 1165 595
imp 1164 1166
imp 581 1167
all 1168
+ 399 395
= 1170 8
+ 555 827
= 1172 213
imp 1171 1173
imp 600 1174
all 1175
all 1176
+ 1094 96
= 1178 8
+ 51 1094
+ 1180 495
= 1181 213
imp 1179 1182
imp 600 1183
all 1184
all 1185
all 1186
spec 628 329 629
spec 1187 336 1188
spec 1177 1 1189
spec 1169 329 1190
spec 1162 20 1191
mp 581 1192 635
+ 328 335
= 1194 328
+ 355 351
= 1196 355
+ 585 584
= 1198 585
imp 1197 1199
imp 581 1200
+ 376 372
= 1202 8
+ 593 592
= 1204 595
imp 1203 1205
imp 581 1206
all 1207
+ 398 394
= 1209 8
+ 604 603
= 1211 213
imp 1210 1212
imp 600 1213
all 1214
all 1215
+ 1093 96
= 1217 8
+ 51 1093
+ 1219 495
= 1220 213
imp 1218 1221
imp 600 1222
all 1223
all 1224
all 1225
spec 628 328 629
spec 1226 335 1227
spec 1216 1 1228
spec 1208 328 1229
spec 1201 96 1230
mp 581 1231 635
+ 638 637
= 1233 638
imp 462 1234
imp 581 1235
= 461 8
= 1233 595
imp 1237 1238
imp 581 1239
all 1240
= 1233 213
imp 1237 1242
imp 600 1243
all 1244
all 1245
+ 54 96
= 1247 8
+ 638 495
= 1249 213
imp 1248 1250
imp 600 1251
all 1252
all 1253
all 1254
spec 628 54 629
spec 1255 1 1256
spec 1246 1 1257
spec 1241 54 1258
spec 1236 111 1259
mp 581 1260 635
mp 462 1261 530
mp 1195 1232 1262
mp 1156 1193 1263
mp 1114 1154 1264
mp 1062 1112 1265
= 0 1059
= 54 1057
+ 340 358
= 54 1269
+ 1269 0
= 1055 1271
imp 88 1272
imp 1270 1273
= 54 8
+ 54 20
= 1276 11
imp 183 1277
imp 1275 1278
all 1279
all 1280
spec 190 54 255
spec 1281 0 1282
spec 1280 1057 1283
spec 1274 1059 1284
= 54 342
= 54 0
+ 340 0
= 54 1288
imp 1287 1289
spec 200 0 255
spec 199 54 1291
spec 1290 342 1292
= 54 341
= 54 196
imp 1287 1295
+ 326 0
= 8 1297
imp 88 1298
all 1299
spec 200 8 255
spec 1300 54 1301
spec 1296 341 1302
= 54 329
= 54 1297
imp 1287 1305
+ 327 0
= 8 1307
imp 88 1308
all 1309
spec 200 20 255
spec 1310 54 1311
spec 1306 329 1312
= 54 328
= 54 1307
imp 1287 1315
+ 350 0
= 8 1317
imp 88 1318
all 1319
spec 200 96 255
spec 1320 54 1321
spec 1316 328 1322
= 54 54
= 54 1317
imp 1287 1325
+ 371 0
= 8 1327
imp 88 1328
all 1329
spec 200 111 255
spec 1330 54 1331
spec 1326 54 1332
refl 54
law 1334
mp 1324 1333 1335
mp 1314 1323 1336
mp 1304 1313 1337
mp 1294 1303 1338
mp 1286 1293 1339
mp 1268 1285 1340
+ 324 1063
= 0 1342
= 1342 0
add0 0
law 1345
+ 0 1058
+ 8 1063
= 1348 11
= 1063 0
+ 1 701
+ 1 709
= 1352 5
refl 1351
law 1354
subst 1353 701 1 976 1355
= 1063 980
refl 1058
law 1358
subst 1357 340 1 1035 1359
subst 1350 1351 580 1356 1360
subst 1350 580 1 940 1361
refl 1347
law 1363
subst 1349 1058 1 1362 1364
+ 0 1063
= 1342 1366
spec 56 0 255
refl 1059
law 1369
subst 1367 55 0 1368 1370
subst 1344 1347 2 1365 1371
subst 1344 2 0 1346 1372
subst 1343 1059 0 1373 1370
mp 1267 1341 1374
subst 1056 1060 343 1266 1375
spec 193 0 255
subst 677 192 343 1376 1377
mp 673 1054 1378
subst 334 344 332 672 1379
refl 314
law 1381
subst 333 314 332 1380 1382
+ 51 1058
+ 332 1384
+ 331 1058
= 1386 331
+ 361 1063
= 1388 361
+ 51 1063
+ 366 1390
= 1391 366
imp 1389 1392
imp 462 1393
+ 370 377
+ 349 1395
+ 1396 1072
= 1397 8
+ 55 1396
+ 51 1072
+ 1399 1400
= 1401 385
imp 1398 1402
imp 462 1403
all 1404
+ 391 399
+ 370 1406
+ 1407 1082
= 1408 8
+ 55 1407
+ 51 1082
+ 1410 1411
= 1412 213
imp 1409 1413
imp 481 1414
all 1415
all 1416
+ 412 1094
+ 391 1418
+ 1419 96
= 1420 8
+ 55 1419
+ 1422 495
= 1423 213
imp 1421 1424
imp 481 1425
all 1426
all 1427
all 1428
spec 511 331 524
spec 1429 1058 1430
spec 1417 54 1431
spec 1405 331 1432
spec 1394 0 1433
mp 462 1434 530
+ 330 701
= 1436 330
+ 360 709
= 1438 360
+ 468 1117
= 1440 468
imp 1439 1441
imp 462 1442
+ 1395 720
= 1444 8
+ 55 1395
+ 1446 1124
= 1447 385
imp 1445 1448
imp 462 1449
all 1450
+ 1406 732
= 1452 8
+ 55 1406
+ 1454 1132
= 1455 213
imp 1453 1456
imp 481 1457
all 1458
all 1459
+ 1418 96
= 1461 8
+ 55 1418
+ 1463 495
= 1464 213
imp 1462 1465
imp 481 1466
all 1467
all 1468
all 1469
spec 511 330 524
spec 1470 701 1471
spec 1460 54 1472
spec 1451 330 1473
spec 1443 8 1474
mp 462 1475 530
+ 539 812
= 1477 539
imp 1158 1478
imp 462 1479
+ 55 377
+ 1481 819
= 1482 385
imp 1164 1483
imp 462 1484
all 1485
+ 55 399
+ 1487 827
= 1488 213
imp 1171 1489
imp 481 1490
all 1491
all 1492
+ 55 1094
+ 1494 495
= 1495 213
imp 1179 1496
imp 481 1497
all 1498
all 1499
all 1500
spec 511 329 524
spec 1501 336 1502
spec 1493 54 1503
spec 1486 329 1504
spec 1480 20 1505
mp 462 1506 530
mp 1156 1507 1263
mp 1437 1476 1508
mp 1387 1435 1509
= 1 1384
= 315 332
+ 324 361
= 260 1513
= 1 0
+ 1513 0
= 322 1516
imp 1515 1517
imp 1514 1518
= 279 8
+ 279 1
= 1521 11
imp 1515 1522
imp 1520 1523
all 1524
= 300 8
+ 300 20
= 1527 11
imp 183 1528
imp 1526 1529
all 1530
all 1531
spec 190 315 255
spec 1532 1 1533
spec 1525 332 1534
spec 1519 1384 1535
= 260 0
+ 54 29
+ 54 259
= 1539 0
+ 55 338
+ 1057 1541
+ 342 338
= 1543 331
+ 358 354
= 1545 361
+ 55 354
+ 1066 1547
= 1548 366
imp 1546 1549
imp 348 1550
+ 379 375
= 1552 8
+ 55 375
+ 1075 1554
= 1555 385
imp 1553 1556
imp 348 1557
all 1558
+ 401 397
= 1560 8
+ 55 397
+ 1085 1562
= 1563 213
imp 1561 1564
imp 390 1565
all 1566
all 1567
spec 1106 338 1107
spec 1568 54 1569
spec 1559 331 1570
spec 1551 0 1571
mp 348 1572 457
+ 341 337
= 1574 330
+ 357 353
= 1576 360
+ 466 465
= 1578 468
imp 1577 1579
imp 348 1580
+ 378 374
= 1582 8
+ 475 474
= 1584 385
imp 1583 1585
imp 348 1586
all 1587
+ 400 396
= 1589 8
+ 485 484
= 1591 213
imp 1590 1592
imp 390 1593
all 1594
all 1595
+ 1141 422
= 1597 213
imp 1140 1598
imp 390 1599
all 1600
all 1601
all 1602
spec 438 341 451
spec 1603 337 1604
spec 1596 54 1605
spec 1588 330 1606
spec 1581 8 1607
mp 348 1608 457
+ 537 536
= 1610 539
imp 1158 1611
imp 348 1612
+ 546 545
= 1614 385
imp 1164 1615
imp 348 1616
all 1617
+ 555 554
= 1619 213
imp 1171 1620
imp 390 1621
all 1622
all 1623
+ 1180 422
= 1625 213
imp 1179 1626
imp 390 1627
all 1628
all 1629
all 1630
spec 438 329 451
spec 1631 336 1632
spec 1624 54 1633
spec 1618 329 1634
spec 1613 20 1635
mp 348 1636 457
mp 1156 1637 1263
mp 1575 1609 1638
mp 1544 1573 1639
= 29 1541
= 259 0
= 1539 1271
imp 1642 1643
imp 1270 1644
= 278 0
+ 54 278
= 1647 11
imp 1646 1648
imp 1275 1649
all 1650
spec 1281 29 1282
spec 1651 1057 1652
spec 1645 1541 1653
mp 1268 1654 1340
+ 55 704
+ 1656 703
+ 704 702
= 1658 338
+ 711 710
= 1660 354
+ 55 711
+ 1662 714
= 1663 1547
imp 1661 1664
imp 462 1665
+ 722 721
= 1667 8
+ 55 722
+ 1669 725
= 1670 385
imp 1668 1671
imp 462 1672
all 1673
+ 734 733
= 1675 8
+ 55 734
+ 1677 737
= 1678 213
imp 1676 1679
imp 481 1680
all 1681
all 1682
+ 350 417
+ 1684 96
= 1685 8
+ 55 1684
+ 1687 495
= 1688 213
imp 1686 1689
imp 481 1690
all 1691
all 1692
all 1693
spec 511 704 524
spec 1694 702 1695
spec 1683 54 1696
spec 1674 338 1697
spec 1666 0 1698
mp 462 1699 530
+ 337 701
= 1701 337
+ 353 709
= 1703 353
+ 768 767
= 1705 465
imp 1704 1706
imp 348 1707
+ 374 720
= 1709 8
+ 776 775
= 1711 385
imp 1710 1712
imp 348 1713
all 1714
+ 396 732
= 1716 8
+ 785 784
= 1718 213
imp 1717 1719
imp 390 1720
all 1721
all 1722
+ 51 417
+ 1724 422
= 1725 213
imp 493 1726
imp 390 1727
all 1728
all 1729
all 1730
spec 438 337 451
spec 1731 701 1732
spec 1723 54 1733
spec 1715 337 1734
spec 1708 8 1735
mp 348 1736 457
+ 536 812
= 1738 536
imp 811 1739
imp 462 1740
+ 545 819
= 1742 385
imp 818 1743
imp 462 1744
all 1745
+ 554 827
= 1747 213
imp 826 1748
imp 481 1749
all 1750
all 1751
spec 571 336 572
spec 1752 54 1753
spec 1746 336 1754
spec 1741 20 1755
mp 462 1756 530
mp 809 1757 896
mp 1702 1737 1758
mp 1659 1700 1759
= 28 1656
+ 324 711
= 119 1762
+ 1762 0
= 259 1764
imp 183 1765
imp 1763 1766
= 117 8
= 278 11
imp 904 1769
imp 1768 1770
all 1771
= 298 8
+ 298 20
= 1774 11
imp 183 1775
imp 1773 1776
all 1777
all 1778
spec 190 28 255
spec 1779 8 1780
spec 1772 1656 1781
spec 1767 703 1782
= 119 0
+ 705 1059
+ 704 1058
= 1786 704
+ 711 1063
= 1788 711
+ 715 1067
= 1790 1662
imp 1789 1791
imp 348 1792
+ 722 1072
= 1794 8
+ 726 1076
= 1796 385
imp 1795 1797
imp 348 1798
all 1799
+ 734 1082
= 1801 8
+ 738 1086
= 1803 213
imp 1802 1804
imp 390 1805
all 1806
all 1807
+ 51 1684
+ 1809 422
= 1810 213
imp 1686 1811
imp 390 1812
all 1813
all 1814
all 1815
spec 438 704 451
spec 1816 1058 1817
spec 1808 54 1818
spec 1800 704 1819
spec 1793 0 1820
mp 348 1821 457
+ 768 1117
= 1823 768
imp 1704 1824
imp 581 1825
+ 776 1124
= 1827 595
imp 1710 1828
imp 581 1829
all 1830
+ 785 1132
= 1832 213
imp 1717 1833
imp 600 1834
all 1835
all 1836
+ 1724 495
= 1838 213
imp 493 1839
imp 600 1840
all 1841
all 1842
all 1843
spec 628 337 629
spec 1844 701 1845
spec 1837 1 1846
spec 1831 337 1847
spec 1826 8 1848
mp 581 1849 635
mp 1702 1850 1758
mp 1787 1822 1851
= 96 1001
+ 1001 0
= 119 1854
imp 88 1855
imp 1853 1856
= 203 8
+ 203 20
= 1859 11
imp 183 1860
imp 1858 1861
all 1862
all 1863
spec 190 20 255
spec 1864 0 1865
spec 918 705 1866
spec 1857 1059 1867
mp 900 1868 1051
mp 1267 1869 1374
subst 1784 1785 1656 1852 1870
mp 1761 1783 1871
mp 901 1872 999
subst 1642 1657 1541 1760 1873
mp 1641 1655 1874
subst 1540 1542 332 1640 1875
spec 193 29 255
subst 1537 1538 332 1876 1877
mp 1512 1536 1878
= 1 1058
= 1 1288
imp 1515 1881
spec 199 1 1291
spec 1882 1058 1883
= 1 701
= 1 196
imp 1515 1886
spec 1300 1 1301
spec 1887 701 1888
= 1 336
= 1 1297
imp 1515 1891
spec 1310 1 1311
spec 1892 336 1893
= 1 335
= 1 1307
imp 1515 1896
spec 1320 1 1321
spec 1897 335 1898
= 1 1
= 1 1317
imp 1515 1901
spec 1330 1 1331
spec 1902 1 1903
refl 1
law 1905
mp 1900 1904 1906
mp 1895 1899 1907
mp 1890 1894 1908
mp 1885 1889 1909
mp 1880 1884 1910
mp 1511 1879 1911
subst 323 1385 332 1510 1912
subst 323 332 314 1383 1913
mp 320 321 1914
intro 1915
mp 277 318 1916
+ 267 0
= 1918 119
imp 1919 83
all 1920
imp 1921 83
+ 281 0
= 1923 117
imp 1924 83
all 1925
imp 1926 83
+ 117 8
= 287 1928
imp 1929 83
all 1930
imp 1931 83
imp 166 1932
imp 1927 1933
+ 688 0
= 1935 298
imp 1936 83
all 1937
imp 1938 83
+ 690 0
+ 298 8
= 1940 1941
imp 1942 83
all 1943
imp 1944 83
imp 92 1945
imp 1939 1946
all 1947
+ 203 202
+ 1949 0
= 1950 96
imp 1951 83
all 1952
imp 1953 83
+ 1949 20
+ 1955 0
= 1956 119
imp 1957 83
all 1958
imp 1959 83
imp 92 1960
imp 1954 1961
all 1962
all 1963
spec 128 313 255
spec 1964 28 1965
spec 1948 147 1966
spec 1934 8 1967
= 28 96
imp 1969 83
all 1970
imp 1971 83
= 112 8
imp 1973 83
all 1974
imp 1975 83
+ 111 8
= 1923 1977
imp 1978 83
all 1979
imp 1980 83
imp 1976 1981
imp 251 1982
= 112 203
imp 1984 83
all 1985
imp 1986 83
+ 203 8
= 118 1988
imp 1989 83
all 1990
imp 1991 83
imp 92 1992
imp 1987 1993
all 1994
+ 203 0
= 1996 96
imp 1997 83
all 1998
imp 1999 83
+ 1859 0
= 2001 119
imp 2002 83
all 2003
imp 2004 83
imp 92 2005
imp 2000 2006
all 2007
all 2008
spec 128 8 255
spec 2009 20 2010
spec 1995 20 2011
spec 1983 0 2012
imp 183 105
spec 94 8 255
spec 2014 20 2015
mp 237 2016 255
mp 1972 2013 2017
imp 904 1976
spec 94 20 255
spec 2019 0 2020
= 0 8
refl 0
law 2023
subst 2022 0 20 255 2024
mp 183 2021 2025
mp 105 2018 2026
mp 1922 1968 2027
mp 174 2028 255
mp 273 1917 2029
mp 265 266 2030
intro 2031
mp 256 258 2032
intro 2033
imp 244 83
= 225 8
imp 2036 83
all 2037
imp 2038 83
imp 2039 83
= 11 203
imp 2041 83
all 2042
imp 2043 83
imp 2040 2044
spec 180 96 255
spec 2045 20 2046
+ 688 96
s 2048
+ 2049 0
= 2050 2048
imp 2051 83
all 2052
imp 2053 83
+ 281 20
spec 143 2055 255
+ 298 239
+ 2057 0
= 2058 2048
imp 2059 83
all 2060
imp 2061 83
= 2050 2057
imp 2063 83
all 2064
imp 2065 83
+ 1949 111
s 2067
+ 2068 0
+ 202 111
+ 2070 224
= 2069 2071
imp 2072 83
all 2073
imp 2074 83
+ 2071 0
= 2076 8
imp 2077 83
all 2078
imp 2079 83
= 2069 8
imp 2081 83
all 2082
imp 2083 83
imp 2080 2084
imp 2075 2085
+ 202 392
+ 2087 203
s 2088
+ 2089 0
= 2090 20
imp 2091 83
all 2092
imp 2093 83
= 2090 8
imp 2095 83
all 2096
imp 2097 83
imp 92 2098
imp 2094 2099
all 2100
s 96
+ 117 2102
s 2055
spec 109 2104 255
spec 2101 2103 2105
spec 2086 2055 2106
+ 2104 1
= 2108 2103
spec 2064 1 255
+ 2049 1
= 2111 0
+ 370 54
+ 349 2113
+ 325 2114
+ 340 2115
+ 51 2116
= 0 2057
= 2057 0
+ 370 1
+ 326 2120
+ 325 2121
+ 340 2122
+ 51 2123
+ 349 328
+ 195 2125
+ 340 2126
+ 51 2127
+ 2124 2128
+ 2123 2127
= 2130 2116
+ 391 1
+ 327 2132
+ 349 2133
+ 195 2134
+ 370 355
+ 326 2136
+ 195 2137
+ 2135 2138
+ 391 54
+ 370 2140
+ 349 2141
+ 195 2142
= 2139 2143
+ 51 2135
+ 51 2138
+ 2145 2146
+ 51 2143
= 2147 2148
imp 2144 2149
imp 581 2150
+ 412 1
+ 350 2152
+ 370 2153
+ 326 2154
+ 391 376
+ 327 2156
+ 326 2157
+ 2155 2158
= 2159 8
+ 51 2155
+ 51 2158
+ 2161 2162
= 2163 595
imp 2160 2164
imp 581 2165
all 2166
* 54 392
+ 2168 1
+ 371 2169
+ 391 2170
+ 327 2171
+ 412 398
+ 350 2173
+ 327 2174
+ 2172 2175
= 2176 8
+ 51 2172
+ 51 2175
+ 2178 2179
= 2180 213
imp 2177 2181
imp 600 2182
all 2183
all 2184
* 54 413
+ 2186 1
+ 393 2187
+ 412 2188
+ 350 2189
+ 2190 96
= 2191 8
+ 51 2190
+ 2193 495
= 2194 213
imp 2192 2195
imp 600 2196
all 2197
all 2198
all 2199
spec 628 2123 629
spec 2200 2127 2201
spec 2185 1 2202
spec 2167 2116 2203
spec 2151 0 2204
mp 581 2205 635
+ 2122 2126
= 2207 2115
+ 2134 2137
= 2209 2142
+ 51 2134
+ 51 2137
+ 2211 2212
+ 51 2142
= 2213 2214
imp 2210 2215
imp 581 2216
+ 2154 2157
= 2218 8
+ 51 2154
+ 51 2157
+ 2220 2221
= 2222 595
imp 2219 2223
imp 581 2224
all 2225
+ 2171 2174
= 2227 8
+ 51 2171
+ 51 2174
+ 2229 2230
= 2231 213
imp 2228 2232
imp 600 2233
all 2234
all 2235
+ 2189 96
= 2237 8
+ 51 2189
+ 2239 495
= 2240 213
imp 2238 2241
imp 600 2242
all 2243
all 2244
all 2245
spec 628 2122 629
spec 2246 2126 2247
spec 2236 1 2248
spec 2226 2115 2249
spec 2217 8 2250
mp 581 2251 635
+ 2121 2125
= 2253 2114
+ 2133 2136
= 2255 2141
+ 55 2133
+ 51 2136
+ 2257 2258
+ 55 2141
= 2259 2260
imp 2256 2261
imp 462 2262
+ 2153 2156
= 2264 8
+ 55 2153
+ 51 2156
+ 2266 2267
= 2268 385
imp 2265 2269
imp 462 2270
all 2271
+ 2170 2173
= 2273 8
+ 55 2170
+ 51 2173
+ 2275 2276
= 2277 213
imp 2274 2278
imp 481 2279
all 2280
all 2281
+ 2188 96
= 2283 8
+ 55 2188
+ 2285 495
= 2286 213
imp 2284 2287
imp 481 2288
all 2289
all 2290
all 2291
spec 511 2121 524
spec 2292 2125 2293
spec 2282 54 2294
spec 2272 2114 2295
spec 2263 20 2296
mp 462 2297 530
+ 2120 328
= 2299 2113
+ 2132 355
= 2301 2140
+ 51 2132
+ 55 355
+ 2303 2304
+ 55 2140
= 2305 2306
imp 2302 2307
imp 348 2308
+ 2152 376
= 2310 8
+ 51 2152
+ 55 376
+ 2312 2313
= 2314 385
imp 2311 2315
imp 348 2316
all 2317
+ 2169 398
= 2319 8
+ 51 2169
+ 55 398
+ 2321 2322
= 2323 213
imp 2320 2324
imp 390 2325
all 2326
all 2327
+ 2187 96
= 2329 8
+ 51 2187
+ 2331 422
= 2332 213
imp 2330 2333
imp 390 2334
all 2335
all 2336
all 2337
spec 438 2120 451
spec 2338 328 2339
spec 2328 54 2340
spec 2318 2113 2341
spec 2309 96 2342
mp 348 2343 457
+ 55 1
+ 2345 638
+ 55 54
= 2346 2347
imp 348 2348
imp 462 2349
= 2346 385
imp 643 2351
imp 462 2352
all 2353
= 2346 213
imp 643 2355
imp 481 2356
all 2357
all 2358
+ 2345 495
= 2360 213
imp 654 2361
imp 481 2362
all 2363
all 2364
all 2365
spec 511 1 524
spec 2366 54 2367
spec 2359 54 2368
spec 2354 54 2369
spec 2350 111 2370
mp 462 2371 530
mp 348 2372 457
mp 2300 2344 2373
mp 2254 2298 2374
mp 2208 2252 2375
mp 2131 2206 2376
= 2102 2128
= 117 2124
+ 340 2135
= 298 2380
= 239 0
+ 2380 0
= 2057 2383
imp 2382 2384
imp 2381 2385
= 2070 8
= 224 0
= 2071 11
imp 2388 2389
imp 2387 2390
all 2391
+ 392 203
= 2393 8
+ 2393 20
= 2395 11
imp 183 2396
imp 2394 2397
all 2398
all 2399
spec 190 117 255
spec 2400 2102 2401
spec 2392 2124 2402
spec 2386 2128 2403
= 298 0
+ 195 2121
+ 340 2406
+ 51 2407
+ 2408 705
+ 2407 704
= 2410 2123
+ 326 2133
+ 195 2412
+ 2413 711
= 2414 2135
+ 51 2413
+ 2416 715
= 2417 2145
imp 2415 2418
imp 581 2419
+ 327 2153
+ 326 2421
+ 2422 722
= 2423 8
+ 51 2422
+ 2425 726
= 2426 595
imp 2424 2427
imp 581 2428
all 2429
+ 350 2170
+ 327 2431
+ 2432 734
= 2433 8
+ 51 2432
+ 2435 738
= 2436 213
imp 2434 2437
imp 600 2438
all 2439
all 2440
+ 371 2188
+ 350 2442
+ 2443 96
= 2444 8
+ 51 2443
+ 2446 495
= 2447 213
imp 2445 2448
imp 600 2449
all 2450
all 2451
all 2452
spec 628 2407 629
spec 2453 704 2454
spec 2441 1 2455
spec 2430 2123 2456
spec 2420 0 2457
mp 581 2458 635
+ 2406 337
= 2460 2122
+ 2412 353
= 2462 2134
+ 51 2412
+ 2464 768
= 2465 2211
imp 2463 2466
imp 581 2467
+ 2421 374
= 2469 8
+ 51 2421
+ 2471 776
= 2472 595
imp 2470 2473
imp 581 2474
all 2475
+ 2431 396
= 2477 8
+ 51 2431
+ 2479 785
= 2480 213
imp 2478 2481
imp 600 2482
all 2483
all 2484
+ 2442 96
= 2486 8
+ 51 2442
+ 2488 495
= 2489 213
imp 2487 2490
imp 600 2491
all 2492
all 2493
all 2494
spec 628 2406 629
spec 2495 337 2496
spec 2485 1 2497
spec 2476 2122 2498
spec 2468 8 2499
mp 581 2500 635
+ 2121 336
= 2502 2121
+ 2133 352
= 2504 2133
+ 51 2133
+ 2506 536
= 2507 2257
imp 2505 2508
imp 348 2509
+ 2153 373
= 2511 8
+ 51 2153
+ 2513 545
= 2514 385
imp 2512 2515
imp 348 2516
all 2517
+ 2170 395
= 2519 8
+ 51 2170
+ 2521 554
= 2522 213
imp 2520 2523
imp 390 2524
all 2525
all 2526
+ 51 2188
+ 2528 422
= 2529 213
imp 2284 2530
imp 390 2531
all 2532
all 2533
all 2534
spec 438 2121 451
spec 2535 336 2536
spec 2527 54 2537
spec 2518 2121 2538
spec 2510 20 2539
mp 348 2540 457
+ 2120 335
= 2542 2120
+ 2132 351
= 2544 2132
+ 2303 584
= 2546 2303
imp 2545 2547
imp 581 2548
+ 2152 372
= 2550 8
+ 2312 592
= 2552 595
imp 2551 2553
imp 581 2554
all 2555
+ 2169 394
= 2557 8
+ 2321 603
= 2559 213
imp 2558 2560
imp 600 2561
all 2562
all 2563
+ 2331 495
= 2565 213
imp 2330 2566
imp 600 2567
all 2568
all 2569
all 2570
spec 628 2120 629
spec 2571 335 2572
spec 2564 1 2573
spec 2556 2120 2574
spec 2549 96 2575
mp 581 2576 635
+ 2345 637
= 2578 2345
imp 581 2579
imp 462 2580
= 2578 385
imp 880 2582
imp 462 2583
all 2584
= 2578 213
imp 880 2586
imp 481 2587
all 2588
all 2589
spec 2366 1 2367
spec 2590 54 2591
spec 2585 1 2592
spec 2581 111 2593
mp 462 2594 530
mp 581 2595 635
mp 2543 2577 2596
mp 2503 2541 2597
mp 2461 2501 2598
mp 2411 2459 2599
= 111 2408
+ 340 2413
= 203 2602
+ 2602 0
= 298 2604
imp 904 2605
imp 2603 2606
= 202 8
= 2070 11
imp 909 2609
imp 2608 2610
all 2611
= 392 8
+ 392 20
= 2614 11
imp 183 2615
imp 2613 2616
all 2617
all 2618
spec 190 111 255
spec 2619 20 2620
spec 2612 2408 2621
spec 2607 705 2622
= 0 2602
= 2602 0
+ 1 111
spec 6 111 255
+ 1 2407
+ 1 2413
= 2629 5
= 2413 0
+ 1 2406
+ 1 2412
= 2633 5
= 2412 0
+ 1 2121
+ 1 2133
= 2637 5
= 2133 0
+ 1 2120
+ 1 2132
= 2641 5
= 2132 0
+ 111 1
add0 111
law 2645
= 2132 2
spec 56 111 255
refl 2120
law 2649
subst 2647 370 111 2648 2650
subst 2643 2644 111 2646 2651
refl 2640
law 2653
subst 2642 2120 111 2652 2654
+ 0 2132
= 2133 2656
refl 2121
law 2658
subst 2657 326 1 960 2659
subst 2639 2640 2626 2655 2660
subst 2639 2626 111 2627 2661
refl 2636
law 2663
subst 2638 2121 111 2662 2664
+ 0 2133
= 2412 2666
refl 2406
law 2668
subst 2667 195 1 971 2669
subst 2635 2636 2626 2665 2670
subst 2635 2626 111 2627 2671
refl 2632
law 2673
subst 2634 2406 111 2672 2674
+ 0 2412
= 2413 2676
refl 2407
law 2678
subst 2677 340 1 1035 2679
subst 2631 2632 2626 2675 2680
subst 2631 2626 111 2627 2681
refl 2628
law 2683
subst 2630 2407 111 2682 2684
+ 0 2413
= 2602 2686
refl 2408
law 2688
subst 2687 51 1 993 2689
subst 2625 2628 2626 2685 2690
subst 2625 2626 111 2627 2691
subst 2624 2408 111 2692 2689
mp 2601 2623 2693
mp 900 2694 1051
subst 2405 2409 2124 2600 2695
mp 2379 2404 2696
+ 54 111
= 2698 0
+ 349 335
+ 195 2700
+ 340 2701
+ 51 2702
+ 1057 2703
+ 342 2702
= 2705 2127
+ 370 351
+ 326 2707
+ 195 2708
+ 358 2709
= 2710 2138
+ 51 2709
+ 1066 2712
= 2713 2146
imp 2711 2714
imp 581 2715
+ 391 372
+ 327 2717
+ 326 2718
+ 379 2719
= 2720 8
+ 51 2719
+ 1075 2722
= 2723 595
imp 2721 2724
imp 581 2725
all 2726
+ 412 394
+ 350 2728
+ 327 2729
+ 401 2730
= 2731 8
+ 51 2730
+ 1085 2733
= 2734 213
imp 2732 2735
imp 600 2736
all 2737
all 2738
+ 1099 495
= 2740 213
imp 1098 2741
imp 600 2742
all 2743
all 2744
all 2745
spec 628 342 629
spec 2746 2702 2747
spec 2739 1 2748
spec 2727 2127 2749
spec 2716 0 2750
mp 581 2751 635
+ 341 2701
= 2753 2126
+ 357 2708
= 2755 2137
+ 51 2708
+ 466 2757
= 2758 2212
imp 2756 2759
imp 581 2760
+ 378 2718
= 2762 8
+ 51 2718
+ 475 2764
= 2765 595
imp 2763 2766
imp 581 2767
all 2768
+ 400 2729
= 2770 8
+ 51 2729
+ 485 2772
= 2773 213
imp 2771 2774
imp 600 2775
all 2776
all 2777
spec 1148 2701 1149
spec 2778 1 2779
spec 2769 2126 2780
spec 2761 8 2781
mp 581 2782 635
+ 329 2700
= 2784 2125
+ 356 2707
= 2786 2136
+ 51 2707
+ 537 2788
= 2789 2258
imp 2787 2790
imp 581 2791
+ 377 2717
= 2793 8
+ 51 2717
+ 546 2795
= 2796 595
imp 2794 2797
imp 581 2798
all 2799
+ 399 2728
= 2801 8
+ 51 2728
+ 555 2803
= 2804 213
imp 2802 2805
imp 600 2806
all 2807
all 2808
spec 1187 2700 1188
spec 2809 1 2810
spec 2800 2125 2811
spec 2792 20 2812
mp 581 2813 635
+ 55 351
+ 585 2815
= 2816 2304
imp 1197 2817
imp 348 2818
+ 55 372
+ 593 2820
= 2821 385
imp 1203 2822
imp 348 2823
all 2824
+ 55 394
+ 604 2826
= 2827 213
imp 1210 2828
imp 390 2829
all 2830
all 2831
+ 1219 422
= 2833 213
imp 1218 2834
imp 390 2835
all 2836
all 2837
all 2838
spec 438 328 451
spec 2839 335 2840
spec 2832 54 2841
spec 2825 328 2842
spec 2819 96 2843
mp 348 2844 457
mp 1195 2845 1262
mp 2785 2814 2846
mp 2754 2783 2847
mp 2706 2752 2848
= 96 2703
= 2698 1271
imp 909 2851
imp 1270 2852
= 203 0
= 512 11
imp 2854 2855
imp 1275 2856
all 2857
spec 1281 96 1282
spec 2858 1057 2859
spec 2853 2703 2860
mp 1268 2861 1340
+ 340 2709
= 0 2863
= 2863 0
spec 6 96 255
+ 1 2702
+ 1 2709
= 2868 5
= 2709 0
+ 1 2701
+ 1 2708
= 2872 5
= 2708 0
+ 1 2700
+ 1 2707
= 2876 5
= 2707 0
+ 96 1
add0 96
law 2880
+ 96 335
+ 111 351
= 2883 112
refl 2882
law 2885
subst 2884 335 1 954 2886
= 2707 958
spec 56 96 255
refl 2700
law 2890
subst 2888 349 96 2889 2891
subst 2878 2882 2879 2887 2892
subst 2878 2879 96 2881 2893
refl 2875
law 2895
subst 2877 2700 96 2894 2896
+ 0 2707
= 2708 2898
refl 2701
law 2900
subst 2899 195 1 971 2901
subst 2874 2875 653 2897 2902
subst 2874 653 96 2866 2903
refl 2871
law 2905
subst 2873 2701 96 2904 2906
+ 0 2708
= 2709 2908
refl 2702
law 2910
subst 2909 340 1 1035 2911
subst 2870 2871 653 2907 2912
subst 2870 653 96 2866 2913
refl 2867
law 2915
subst 2869 2702 96 2914 2916
+ 0 2709
= 2863 2918
refl 2703
law 2920
subst 2919 51 1 993 2921
subst 2865 2867 653 2917 2922
subst 2865 653 96 2866 2923
subst 2864 2703 96 2924 2921
mp 2850 2862 2925
subst 2699 2704 2128 2849 2926
spec 193 96 255
subst 2382 1247 2128 2927 2928
mp 2378 2697 2929
subst 2119 2129 2117 2377 2930
refl 2103
law 2932
subst 2118 2103 2117 2931 2933
+ 2117 1384
+ 2116 1058
= 2936 2116
+ 2143 1063
= 2938 2143
+ 2148 1390
= 2940 2148
imp 2939 2941
imp 581 2942
+ 412 54
+ 391 2944
+ 370 2945
+ 326 2946
+ 2947 1072
= 2948 8
+ 51 2947
+ 2950 1400
= 2951 595
imp 2949 2952
imp 581 2953
all 2954
+ 2168 54
+ 412 2956
+ 391 2957
+ 327 2958
+ 2959 1082
= 2960 8
+ 51 2959
+ 2962 1411
= 2963 213
imp 2961 2964
imp 600 2965
all 2966
all 2967
+ 2186 54
+ 2168 2969
+ 412 2970
+ 350 2971
+ 2972 96
= 2973 8
+ 51 2972
+ 2975 495
= 2976 213
imp 2974 2977
imp 600 2978
all 2979
all 2980
all 2981
spec 628 2116 629
spec 2982 1058 2983
spec 2968 1 2984
spec 2955 2116 2985
spec 2943 0 2986
mp 581 2987 635
+ 2115 701
= 2989 2115
+ 2142 709
= 2991 2142
+ 2214 1117
= 2993 2214
imp 2992 2994
imp 581 2995
+ 2946 720
= 2997 8
+ 51 2946
+ 2999 1124
= 3000 595
imp 2998 3001
imp 581 3002
all 3003
+ 2958 732
= 3005 8
+ 51 2958
+ 3007 1132
= 3008 213
imp 3006 3009
imp 600 3010
all 3011
all 3012
+ 2971 96
= 3014 8
+ 51 2971
+ 3016 495
= 3017 213
imp 3015 3018
imp 600 3019
all 3020
all 3021
all 3022
spec 628 2115 629
spec 3023 701 3024
spec 3013 1 3025
spec 3004 2115 3026
spec 2996 8 3027
mp 581 3028 635
+ 2114 336
= 3030 2114
+ 2141 352
= 3032 2141
+ 2260 812
= 3034 2260
imp 3033 3035
imp 462 3036
+ 2945 373
= 3038 8
+ 55 2945
+ 3040 819
= 3041 385
imp 3039 3042
imp 462 3043
all 3044
+ 2957 395
= 3046 8
+ 55 2957
+ 3048 827
= 3049 213
imp 3047 3050
imp 481 3051
all 3052
all 3053
+ 2970 96
= 3055 8
+ 55 2970
+ 3057 495
= 3058 213
imp 3056 3059
imp 481 3060
all 3061
all 3062
all 3063
spec 511 2114 524
spec 3064 336 3065
spec 3054 54 3066
spec 3045 2114 3067
spec 3037 20 3068
mp 462 3069 530
+ 2113 335
= 3071 2113
+ 2140 351
= 3073 2140
+ 2306 584
= 3075 2306
imp 3074 3076
imp 462 3077
+ 2944 372
= 3079 8
+ 55 2944
+ 3081 592
= 3082 385
imp 3080 3083
imp 462 3084
all 3085
+ 2956 394
= 3087 8
+ 55 2956
+ 3089 603
= 3090 213
imp 3088 3091
imp 481 3092
all 3093
all 3094
+ 2969 96
= 3096 8
+ 55 2969
+ 3098 495
= 3099 213
imp 3097 3100
imp 481 3101
all 3102
all 3103
all 3104
spec 511 2113 524
spec 3105 335 3106
spec 3095 54 3107
spec 3086 2113 3108
spec 3078 96 3109
mp 462 3110 530
+ 2347 637
= 3112 2347
imp 462 3113
imp 462 3114
= 3112 385
imp 1237 3116
imp 462 3117
all 3118
= 3112 213
imp 1237 3120
imp 481 3121
all 3122
all 3123
+ 2347 495
= 3125 213
imp 1248 3126
imp 481 3127
all 3128
all 3129
all 3130
spec 511 54 524
spec 3131 1 3132
spec 3124 54 3133
spec 3119 54 3134
spec 3115 111 3135
mp 462 3136 530
mp 462 3137 530
mp 3072 3111 3138
mp 3031 3070 3139
mp 2990 3029 3140
mp 2937 2988 3141
= 2104 2117
+ 340 2143
= 2049 3144
+ 3144 0
= 2111 3146
imp 1515 3147
imp 3145 3148
= 2068 8
+ 2068 1
= 3151 11
imp 1515 3152
imp 3150 3153
all 3154
= 2089 8
+ 2089 20
= 3157 11
imp 183 3158
imp 3156 3159
all 3160
all 3161
spec 190 2104 255
spec 3162 1 3163
spec 3155 2117 3164
spec 3149 1384 3165
= 2049 0
+ 54 2055
+ 54 2048
= 3169 0
+ 349 2120
+ 325 3171
+ 340 3172
+ 51 3173
+ 1057 3174
+ 342 3173
= 3176 2116
+ 370 2132
+ 349 3178
+ 195 3179
+ 358 3180
= 3181 2143
+ 51 3180
+ 1066 3183
= 3184 2148
imp 3182 3185
imp 581 3186
+ 391 2152
+ 370 3188
+ 326 3189
+ 379 3190
= 3191 8
+ 51 3190
+ 1075 3193
= 3194 595
imp 3192 3195
imp 581 3196
all 3197
+ 412 2169
+ 391 3199
+ 327 3200
+ 401 3201
= 3202 8
+ 51 3201
+ 1085 3204
= 3205 213
imp 3203 3206
imp 600 3207
all 3208
all 3209
spec 2746 3173 2747
spec 3210 1 3211
spec 3198 2116 3212
spec 3187 0 3213
mp 581 3214 635
+ 341 3172
= 3216 2115
+ 357 3179
= 3218 2142
+ 51 3179
+ 466 3220
= 3221 2214
imp 3219 3222
imp 581 3223
+ 378 3189
= 3225 8
+ 51 3189
+ 475 3227
= 3228 595
imp 3226 3229
imp 581 3230
all 3231
+ 400 3200
= 3233 8
+ 51 3200
+ 485 3235
= 3236 213
imp 3234 3237
imp 600 3238
all 3239
all 3240
spec 1148 3172 1149
spec 3241 1 3242
spec 3232 2115 3243
spec 3224 8 3244
mp 581 3245 635
+ 329 3171
= 3247 2114
+ 356 3178
= 3249 2141
+ 55 3178
+ 537 3251
= 3252 2260
imp 3250 3253
imp 348 3254
+ 377 3188
= 3256 8
+ 55 3188
+ 546 3258
= 3259 385
imp 3257 3260
imp 348 3261
all 3262
+ 399 3199
= 3264 8
+ 55 3199
+ 555 3266
= 3267 213
imp 3265 3268
imp 390 3269
all 3270
all 3271
spec 1631 3171 1632
spec 3272 54 3273
spec 3263 2114 3274
spec 3255 20 3275
mp 348 3276 457
+ 328 2120
= 3278 2113
+ 355 2132
= 3280 2140
+ 55 2132
+ 585 3282
= 3283 2306
imp 3281 3284
imp 348 3285
+ 376 2152
= 3287 8
+ 55 2152
+ 593 3289
= 3290 385
imp 3288 3291
imp 348 3292
all 3293
+ 398 2169
= 3295 8
+ 55 2169
+ 604 3297
= 3298 213
imp 3296 3299
imp 390 3300
all 3301
all 3302
spec 2839 2120 2840
spec 3303 54 3304
spec 3294 2113 3305
spec 3286 96 3306
mp 348 3307 457
+ 638 2345
= 3309 2347
imp 462 3310
imp 348 3311
= 3309 385
imp 1237 3313
imp 348 3314
all 3315
= 3309 213
imp 1237 3317
imp 390 3318
all 3319
all 3320
+ 638 422
= 3322 213
imp 1248 3323
imp 390 3324
all 3325
all 3326
all 3327
spec 438 54 451
spec 3328 1 3329
spec 3321 54 3330
spec 3316 54 3331
spec 3312 111 3332
mp 348 3333 457
mp 462 3334 530
mp 3279 3308 3335
mp 3248 3277 3336
mp 3217 3246 3337
mp 3177 3215 3338
= 2055 3174
= 2048 0
= 3169 1271
imp 3341 3342
imp 1270 3343
= 2067 0
+ 54 2067
= 3346 11
imp 3345 3347
imp 1275 3348
all 3349
spec 1281 2055 1282
spec 3350 1057 3351
spec 3344 3174 3352
mp 1268 3353 1340
+ 195 3171
+ 340 3355
+ 51 3356
+ 3357 705
+ 3356 704
= 3359 3173
+ 326 3178
+ 195 3361
+ 3362 711
= 3363 3180
+ 51 3362
+ 3365 715
= 3366 3183
imp 3364 3367
imp 581 3368
+ 327 3188
+ 326 3370
+ 3371 722
= 3372 8
+ 51 3371
+ 3374 726
= 3375 595
imp 3373 3376
imp 581 3377
all 3378
+ 350 3199
+ 327 3380
+ 3381 734
= 3382 8
+ 51 3381
+ 3384 738
= 3385 213
imp 3383 3386
imp 600 3387
all 3388
all 3389
+ 2168 2187
+ 371 3391
+ 350 3392
+ 3393 96
= 3394 8
+ 51 3393
+ 3396 495
= 3397 213
imp 3395 3398
imp 600 3399
all 3400
all 3401
all 3402
spec 628 3356 629
spec 3403 704 3404
spec 3390 1 3405
spec 3379 3173 3406
spec 3369 0 3407
mp 581 3408 635
+ 3355 337
= 3410 3172
+ 3361 353
= 3412 3179
+ 51 3361
+ 3414 768
= 3415 3220
imp 3413 3416
imp 581 3417
+ 3370 374
= 3419 8
+ 51 3370
+ 3421 776
= 3422 595
imp 3420 3423
imp 581 3424
all 3425
+ 3380 396
= 3427 8
+ 51 3380
+ 3429 785
= 3430 213
imp 3428 3431
imp 600 3432
all 3433
all 3434
+ 3392 96
= 3436 8
+ 51 3392
+ 3438 495
= 3439 213
imp 3437 3440
imp 600 3441
all 3442
all 3443
all 3444
spec 628 3355 629
spec 3445 337 3446
spec 3435 1 3447
spec 3426 3172 3448
spec 3418 8 3449
mp 581 3450 635
+ 3171 336
= 3452 3171
+ 3178 352
= 3454 3178
+ 51 3178
+ 3456 536
= 3457 3251
imp 3455 3458
imp 348 3459
+ 3188 373
= 3461 8
+ 51 3188
+ 3463 545
= 3464 385
imp 3462 3465
imp 348 3466
all 3467
+ 3199 395
= 3469 8
+ 51 3199
+ 3471 554
= 3472 213
imp 3470 3473
imp 390 3474
all 3475
all 3476
+ 3391 96
= 3478 8
+ 51 3391
+ 3480 422
= 3481 213
imp 3479 3482
imp 390 3483
all 3484
all 3485
all 3486
spec 438 3171 451
spec 3487 336 3488
spec 3477 54 3489
spec 3468 3171 3490
spec 3460 20 3491
mp 348 3492 457
+ 3282 584
= 3494 3282
imp 2545 3495
imp 462 3496
+ 3289 592
= 3498 385
imp 2551 3499
imp 462 3500
all 3501
+ 3297 603
= 3503 213
imp 2558 3504
imp 481 3505
all 3506
all 3507
+ 55 2187
+ 3509 495
= 3510 213
imp 2330 3511
imp 481 3512
all 3513
all 3514
all 3515
spec 511 2120 524
spec 3516 335 3517
spec 3508 54 3518
spec 3502 2120 3519
spec 3497 96 3520
mp 462 3521 530
mp 2543 3522 2596
mp 3453 3493 3523
mp 3411 3451 3524
mp 3360 3409 3525
= 281 3357
+ 340 3362
= 688 3528
+ 3528 0
= 2048 3530
imp 904 3531
imp 3529 3532
= 1949 8
= 2067 11
imp 909 3535
imp 3534 3536
all 3537
= 2087 8
+ 2087 20
= 3540 11
imp 183 3541
imp 3539 3542
all 3543
all 3544
spec 190 281 255
spec 3545 20 3546
spec 3538 3357 3547
spec 3533 705 3548
= 688 0
+ 2703 2408
+ 2702 2407
= 3552 3356
+ 2709 2413
= 3554 3362
+ 2712 2416
= 3556 3365
imp 3555 3557
imp 581 3558
+ 2719 2422
= 3560 8
+ 2722 2425
= 3562 595
imp 3561 3563
imp 581 3564
all 3565
+ 2730 2432
= 3567 8
+ 2733 2435
= 3569 213
imp 3568 3570
imp 600 3571
all 3572
all 3573
+ 2168 415
+ 371 3575
+ 350 3576
+ 3577 96
= 3578 8
+ 51 3577
+ 3580 495
= 3581 213
imp 3579 3582
imp 600 3583
all 3584
all 3585
all 3586
spec 628 2702 629
spec 3587 2407 3588
spec 3574 1 3589
spec 3566 3356 3590
spec 3559 0 3591
mp 581 3592 635
+ 2701 2406
= 3594 3355
+ 2708 2412
= 3596 3361
+ 2757 2464
= 3598 3414
imp 3597 3599
imp 581 3600
+ 2718 2421
= 3602 8
+ 2764 2471
= 3604 595
imp 3603 3605
imp 581 3606
all 3607
+ 2729 2431
= 3609 8
+ 2772 2479
= 3611 213
imp 3610 3612
imp 600 3613
all 3614
all 3615
+ 3576 96
= 3617 8
+ 51 3576
+ 3619 495
= 3620 213
imp 3618 3621
imp 600 3622
all 3623
all 3624
all 3625
spec 628 2701 629
spec 3626 2406 3627
spec 3616 1 3628
spec 3608 3355 3629
spec 3601 8 3630
mp 581 3631 635
+ 2700 2121
= 3633 3171
+ 2707 2133
= 3635 3178
+ 2788 2506
= 3637 3456
imp 3636 3638
imp 581 3639
+ 2717 2153
= 3641 8
+ 2795 2513
= 3643 595
imp 3642 3644
imp 581 3645
all 3646
+ 2728 2170
= 3648 8
+ 2803 2521
= 3650 213
imp 3649 3651
imp 600 3652
all 3653
all 3654
+ 3575 96
= 3656 8
+ 51 3575
+ 3658 495
= 3659 213
imp 3657 3660
imp 600 3661
all 3662
all 3663
all 3664
spec 628 2700 629
spec 3665 2121 3666
spec 3655 1 3667
spec 3647 3171 3668
spec 3640 20 3669
mp 581 3670 635
+ 335 2120
= 3672 2120
+ 351 2132
= 3674 2132
+ 2815 2303
= 3676 3282
imp 3675 3677
imp 462 3678
+ 372 2152
= 3680 8
+ 2820 2312
= 3682 385
imp 3681 3683
imp 462 3684
all 3685
+ 394 2169
= 3687 8
+ 2826 2321
= 3689 213
imp 3688 3690
imp 481 3691
all 3692
all 3693
+ 55 415
+ 3695 495
= 3696 213
imp 612 3697
imp 481 3698
all 3699
all 3700
all 3701
spec 511 335 524
spec 3702 2120 3703
spec 3694 54 3704
spec 3686 2120 3705
spec 3679 96 3706
mp 462 3707 530
+ 637 2345
= 3709 2345
imp 581 3710
imp 348 3711
= 3709 385
imp 880 3713
imp 348 3714
all 3715
= 3709 213
imp 880 3717
imp 390 3718
all 3719
all 3720
+ 637 422
= 3722 213
imp 654 3723
imp 390 3724
all 3725
all 3726
all 3727
spec 438 1 451
spec 3728 1 3729
spec 3721 54 3730
spec 3716 1 3731
spec 3712 111 3732
mp 348 3733 457
mp 581 3734 635
mp 3673 3708 3735
mp 3634 3671 3736
mp 3595 3632 3737
mp 3553 3593 3738
= 111 2863
+ 2863 0
= 688 3741
imp 2854 3742
imp 3740 3743
= 202 0
= 1949 11
imp 3745 3746
imp 1858 3747
all 3748
+ 202 20
= 3750 11
imp 183 3751
imp 2608 3752
all 3753
all 3754
spec 190 96 255
spec 3755 111 3756
spec 3749 2703 3757
spec 3744 2408 3758
mp 2850 3759 2925
mp 2601 3760 2693
subst 3550 3551 3357 3739 3761
mp 3527 3549 3762
mp 900 3763 1051
subst 3341 3358 3174 3526 3764
mp 3340 3354 3765
subst 3170 3175 2117 3339 3766
spec 193 2055 255
subst 3167 3168 2117 3767 3768
mp 3143 3166 3769
mp 1511 3770 1911
subst 2112 2935 2117 3142 3771
subst 2112 2117 2103 2934 3772
mp 2109 2110 3773
intro 3774
mp 2066 2107 3775
+ 298 0
= 3777 688
imp 3778 83
all 3779
imp 3780 83
+ 2070 0
= 3782 1949
imp 3783 83
all 3784
imp 3785 83
+ 1949 8
= 2076 3787
imp 3788 83
all 3789
imp 3790 83
imp 2039 3791
imp 3786 3792
+ 2393 0
= 3794 2087
imp 3795 83
all 3796
imp 3797 83
+ 2395 0
+ 2087 8
= 3799 3800
imp 3801 83
all 3802
imp 3803 83
imp 92 3804
imp 3798 3805
all 3806
+ 413 202
+ 3808 0
= 3809 96
imp 3810 83
all 3811
imp 3812 83
+ 3808 20
+ 3814 0
= 3815 119
imp 3816 83
all 3817
imp 3818 83
imp 92 3819
imp 3813 3820
all 3821
all 3822
spec 128 117 255
spec 3823 281 3824
spec 3807 2102 3825
spec 3793 20 3826
= 1996 111
imp 3828 83
all 3829
imp 3830 83
+ 202 0
= 3832 203
imp 3833 83
all 3834
imp 3835 83
= 3782 1988
imp 3837 83
all 3838
imp 3839 83
imp 1976 3840
imp 3836 3841
+ 392 0
= 3843 202
imp 3844 83
all 3845
imp 3846 83
+ 2614 0
+ 202 8
= 3848 3849
imp 3850 83
all 3851
imp 3852 83
imp 92 3853
imp 3847 3854
all 3855
+ 413 0
= 3857 96
imp 3858 83
all 3859
imp 3860 83
+ 413 20
+ 3862 0
= 3863 119
imp 3864 83
all 3865
imp 3866 83
imp 92 3867
imp 3861 3868
all 3869
all 3870
spec 128 111 255
spec 3871 96 3872
spec 3856 20 3873
spec 3842 111 3874
mp 3831 3875 255
mp 236 3876 255
mp 3781 3827 3877
mp 244 3878 255
mp 2062 3776 3879
mp 2054 2056 3880
intro 3881
mp 2035 2047 3882
mp 251 255 3883
mp 252 2034 3884
intro 3885
s 202
+ 3887 0
= 3888 8
imp 3889 83
all 3890
imp 3891 83
imp 3892 83
= 11 202
imp 3894 83
all 3895
imp 3896 83
imp 3893 3897
spec 180 111 255
spec 3898 20 3899
s 298
+ 3901 0
= 3902 298
imp 3903 83
all 3904
imp 3905 83
spec 143 117 255
+ 96 224
+ 3908 0
= 3909 298
imp 3910 83
all 3911
imp 3912 83
= 3902 3908
imp 3914 83
all 3915
imp 3916 83
s 2070
+ 3918 0
+ 111 3887
= 3919 3920
imp 3921 83
all 3922
imp 3923 83
+ 3920 0
= 3925 8
imp 3926 83
all 3927
imp 3928 83
= 3919 8
imp 3930 83
all 3931
imp 3932 83
imp 3929 3933
imp 3924 3934
s 2393
+ 3936 0
= 3937 20
imp 3938 83
all 3939
imp 3940 83
= 3937 8
imp 3942 83
all 3943
imp 3944 83
imp 92 3945
imp 3941 3946
all 3947
+ 20 239
s 117
spec 109 3950 255
spec 3948 3949 3951
spec 3935 117 3952
+ 3950 1
= 3954 3949
spec 3915 1 255
+ 3901 1
= 3957 0
+ 326 2113
+ 325 3959
+ 340 3960
+ 51 3961
= 0 3908
= 3908 0
+ 195 3959
+ 340 3965
+ 51 3966
+ 705 3967
+ 704 3966
= 3969 3961
+ 327 2140
+ 326 3971
+ 195 3972
+ 711 3973
+ 349 3971
+ 195 3975
= 3974 3976
+ 51 3973
+ 715 3978
+ 51 3976
= 3979 3980
imp 3977 3981
imp 581 3982
+ 350 2944
+ 327 3984
+ 326 3985
+ 722 3986
= 3987 8
+ 51 3986
+ 726 3989
= 3990 595
imp 3988 3991
imp 581 3992
all 3993
+ 371 2956
+ 350 3995
+ 327 3996
+ 734 3997
= 3998 8
+ 51 3997
+ 738 4000
= 4001 213
imp 3999 4002
imp 600 4003
all 4004
all 4005
+ 1809 495
= 4007 213
imp 1686 4008
imp 600 4009
all 4010
all 4011
all 4012
spec 628 704 629
spec 4013 3966 4014
spec 4006 1 4015
spec 3994 3961 4016
spec 3983 0 4017
mp 581 4018 635
+ 337 3965
= 4020 3960
+ 353 3972
= 4022 3975
+ 51 3972
+ 768 4024
+ 51 3975
= 4025 4026
imp 4023 4027
imp 581 4028
+ 374 3985
= 4030 8
+ 51 3985
+ 776 4032
= 4033 595
imp 4031 4034
imp 581 4035
all 4036
+ 396 3996
= 4038 8
+ 51 3996
+ 785 4040
= 4041 213
imp 4039 4042
imp 600 4043
all 4044
all 4045
spec 1844 3965 1845
spec 4046 1 4047
spec 4037 3960 4048
spec 4029 8 4049
mp 581 4050 635
+ 336 3959
= 4052 3959
+ 352 3971
= 4054 3971
+ 51 3971
+ 536 4056
+ 55 3971
= 4057 4058
imp 4055 4059
imp 462 4060
+ 373 3984
= 4062 8
+ 51 3984
+ 545 4064
= 4065 385
imp 4063 4066
imp 462 4067
all 4068
+ 395 3995
= 4070 8
+ 51 3995
+ 554 4072
= 4073 213
imp 4071 4074
imp 481 4075
all 4076
all 4077
spec 571 3959 572
spec 4078 54 4079
spec 4069 3959 4080
spec 4061 20 4081
mp 462 4082 530
+ 335 2113
= 4084 2113
+ 351 2140
= 4086 2140
+ 51 2140
+ 584 4088
= 4089 4088
imp 4087 4090
imp 581 4091
+ 372 2944
= 4093 8
+ 51 2944
+ 592 4095
= 4096 595
imp 4094 4097
imp 581 4098
all 4099
+ 394 2956
= 4101 8
+ 51 2956
+ 603 4103
= 4104 213
imp 4102 4105
imp 600 4106
all 4107
all 4108
spec 620 2113 630
spec 4109 1 4110
spec 4100 2113 4111
spec 4092 96 4112
mp 581 4113 635
+ 637 2347
= 4115 2347
imp 348 4116
imp 348 4117
= 4115 385
imp 643 4119
imp 348 4120
all 4121
= 4115 213
imp 643 4123
imp 390 4124
all 4125
all 4126
spec 3728 54 3729
spec 4127 54 4128
spec 4122 54 4129
spec 4118 111 4130
mp 348 4131 457
mp 348 4132 457
mp 4085 4114 4133
mp 4053 4083 4134
mp 4021 4051 4135
mp 3970 4019 4136
= 239 3967
= 3908 1854
imp 2388 4139
imp 1853 4140
= 3887 0
= 3920 11
imp 4142 4143
imp 914 4144
all 4145
spec 1864 239 1865
spec 4146 705 4147
spec 4141 3967 4148
mp 900 4149 1051
= 512 0
+ 1057 2408
+ 342 2407
= 4153 3966
+ 358 2413
= 4155 3973
+ 1066 2416
= 4157 3978
imp 4156 4158
imp 581 4159
+ 379 2422
= 4161 8
+ 1075 2425
= 4163 595
imp 4162 4164
imp 581 4165
all 4166
+ 401 2432
= 4168 8
+ 1085 2435
= 4170 213
imp 4169 4171
imp 600 4172
all 4173
all 4174
spec 2746 2407 2747
spec 4175 1 4176
spec 4167 3966 4177
spec 4160 0 4178
mp 581 4179 635
+ 341 2406
= 4181 3965
+ 357 2412
= 4183 3972
+ 466 2464
= 4185 4024
imp 4184 4186
imp 581 4187
+ 378 2421
= 4189 8
+ 475 2471
= 4191 595
imp 4190 4192
imp 581 4193
all 4194
+ 400 2431
= 4196 8
+ 485 2479
= 4198 213
imp 4197 4199
imp 600 4200
all 4201
all 4202
spec 1148 2406 1149
spec 4203 1 4204
spec 4195 3965 4205
spec 4188 8 4206
mp 581 4207 635
+ 329 2121
= 4209 3959
+ 356 2133
= 4211 3971
+ 537 2506
= 4213 4056
imp 4212 4214
imp 581 4215
+ 377 2153
= 4217 8
+ 546 2513
= 4219 595
imp 4218 4220
imp 581 4221
all 4222
+ 399 2170
= 4224 8
+ 555 2521
= 4226 213
imp 4225 4227
imp 600 4228
all 4229
all 4230
spec 1187 2121 1188
spec 4231 1 4232
spec 4223 3959 4233
spec 4216 20 4234
mp 581 4235 635
+ 585 2303
= 4237 4088
imp 3281 4238
imp 581 4239
+ 593 2312
= 4241 595
imp 3288 4242
imp 581 4243
all 4244
+ 604 2321
= 4246 213
imp 3296 4247
imp 600 4248
all 4249
all 4250
spec 1226 2120 1227
spec 4251 1 4252
spec 4245 2113 4253
spec 4240 96 4254
mp 581 4255 635
mp 3279 4256 3335
mp 4210 4236 4257
mp 4182 4208 4258
mp 4154 4180 4259
= 512 1271
imp 2854 4261
imp 1270 4262
+ 54 202
= 4264 11
imp 3745 4265
imp 1275 4266
all 4267
spec 1281 111 1282
spec 4268 1057 4269
spec 4263 2408 4270
mp 1268 4271 1340
mp 2601 4272 2693
subst 4151 4152 3967 4260 4273
spec 193 111 255
subst 2388 2698 3967 4274 4275
mp 4138 4150 4276
subst 3964 3968 3962 4137 4277
refl 3949
law 4279
subst 3963 3949 3962 4278 4280
+ 3962 1384
+ 3961 1058
= 4283 3961
+ 3976 1063
= 4285 3976
+ 3980 1390
= 4287 3980
imp 4286 4288
imp 581 4289
+ 370 3984
+ 326 4291
+ 4292 1072
= 4293 8
+ 51 4292
+ 4295 1400
= 4296 595
imp 4294 4297
imp 581 4298
all 4299
+ 391 3995
+ 327 4301
+ 4302 1082
= 4303 8
+ 51 4302
+ 4305 1411
= 4306 213
imp 4304 4307
imp 600 4308
all 4309
all 4310
+ 393 2969
+ 412 4312
+ 350 4313
+ 4314 96
= 4315 8
+ 51 4314
+ 4317 495
= 4318 213
imp 4316 4319
imp 600 4320
all 4321
all 4322
all 4323
spec 628 3961 629
spec 4324 1058 4325
spec 4311 1 4326
spec 4300 3961 4327
spec 4290 0 4328
mp 581 4329 635
+ 3960 701
= 4331 3960
+ 3975 709
= 4333 3975
+ 4026 1117
= 4335 4026
imp 4334 4336
imp 581 4337
+ 4291 720
= 4339 8
+ 51 4291
+ 4341 1124
= 4342 595
imp 4340 4343
imp 581 4344
all 4345
+ 4301 732
= 4347 8
+ 51 4301
+ 4349 1132
= 4350 213
imp 4348 4351
imp 600 4352
all 4353
all 4354
+ 4313 96
= 4356 8
+ 51 4313
+ 4358 495
= 4359 213
imp 4357 4360
imp 600 4361
all 4362
all 4363
all 4364
spec 628 3960 629
spec 4365 701 4366
spec 4355 1 4367
spec 4346 3960 4368
spec 4338 8 4369
mp 581 4370 635
+ 3959 336
= 4372 3959
+ 3971 352
= 4374 3971
+ 4058 812
= 4376 4058
imp 4375 4377
imp 462 4378
+ 3984 373
= 4380 8
+ 55 3984
+ 4382 819
= 4383 385
imp 4381 4384
imp 462 4385
all 4386
+ 3995 395
= 4388 8
+ 55 3995
+ 4390 827
= 4391 213
imp 4389 4392
imp 481 4393
all 4394
all 4395
+ 4312 96
= 4397 8
+ 55 4312
+ 4399 495
= 4400 213
imp 4398 4401
imp 481 4402
all 4403
all 4404
all 4405
spec 511 3959 524
spec 4406 336 4407
spec 4396 54 4408
spec 4387 3959 4409
spec 4379 20 4410
mp 462 4411 530
+ 4088 584
= 4413 4088
imp 3074 4414
imp 581 4415
+ 4095 592
= 4417 595
imp 3080 4418
imp 581 4419
all 4420
+ 4103 603
= 4422 213
imp 3088 4423
imp 600 4424
all 4425
all 4426
+ 51 2969
+ 4428 495
= 4429 213
imp 3097 4430
imp 600 4431
all 4432
all 4433
all 4434
spec 628 2113 629
spec 4435 335 4436
spec 4427 1 4437
spec 4421 2113 4438
spec 4416 96 4439
mp 581 4440 635
mp 3072 4441 3138
mp 4373 4412 4442
mp 4332 4371 4443
mp 4284 4330 4444
= 3950 3962
+ 340 3976
= 3901 4447
+ 4447 0
= 3957 4449
imp 1515 4450
imp 4448 4451
= 3918 8
+ 3918 1
= 4454 11
imp 1515 4455
imp 4453 4456
all 4457
= 3936 8
+ 3936 20
= 4460 11
imp 183 4461
imp 4459 4462
all 4463
all 4464
spec 190 3950 255
spec 4465 1 4466
spec 4458 3962 4467
spec 4452 1384 4468
= 3901 0
+ 54 117
+ 54 298
= 4472 0
+ 1057 2124
+ 342 2123
= 4475 3961
+ 358 2135
= 4477 3976
+ 1066 2145
= 4479 3980
imp 4478 4480
imp 581 4481
+ 379 2155
= 4483 8
+ 1075 2161
= 4485 595
imp 4484 4486
imp 581 4487
all 4488
+ 401 2172
= 4490 8
+ 1085 2178
= 4492 213
imp 4491 4493
imp 600 4494
all 4495
all 4496
spec 2746 2123 2747
spec 4497 1 4498
spec 4489 3961 4499
spec 4482 0 4500
mp 581 4501 635
+ 341 2122
= 4503 3960
+ 357 2134
= 4505 3975
+ 466 2211
= 4507 4026
imp 4506 4508
imp 581 4509
+ 378 2154
= 4511 8
+ 475 2220
= 4513 595
imp 4512 4514
imp 581 4515
all 4516
+ 400 2171
= 4518 8
+ 485 2229
= 4520 213
imp 4519 4521
imp 600 4522
all 4523
all 4524
spec 1148 2122 1149
spec 4525 1 4526
spec 4517 3960 4527
spec 4510 8 4528
mp 581 4529 635
+ 537 2257
= 4531 4058
imp 4212 4532
imp 348 4533
+ 546 2266
= 4535 385
imp 4218 4536
imp 348 4537
all 4538
+ 555 2275
= 4540 213
imp 4225 4541
imp 390 4542
all 4543
all 4544
spec 1631 2121 1632
spec 4545 54 4546
spec 4539 3959 4547
spec 4534 20 4548
mp 348 4549 457
mp 4210 4550 4257
mp 4504 4530 4551
mp 4476 4502 4552
= 4472 1271
imp 2405 4554
imp 1270 4555
= 2070 0
+ 54 2070
= 4558 11
imp 4557 4559
imp 1275 4560
all 4561
spec 1281 117 1282
spec 4562 1057 4563
spec 4556 2124 4564
mp 1268 4565 1340
mp 2379 4566 2696
subst 4473 4474 3962 4553 4567
spec 193 117 255
subst 4470 4471 3962 4568 4569
mp 4446 4469 4570
mp 1511 4571 1911
subst 3958 4282 3962 4445 4572
subst 3958 3962 3949 4281 4573
mp 3955 3956 4574
intro 4575
mp 3917 3953 4576
= 112 202
imp 4578 83
all 4579
imp 4580 83
= 3925 3849
imp 4582 83
all 4583
imp 4584 83
imp 3892 4585
imp 4581 4586
= 1996 392
imp 4588 83
all 4589
imp 4590 83
+ 392 8
= 2001 4592
imp 4593 83
all 4594
imp 4595 83
imp 92 4596
imp 4591 4597
all 4598
= 3832 96
imp 4600 83
all 4601
imp 4602 83
+ 3750 0
= 4604 119
imp 4605 83
all 4606
imp 4607 83
imp 92 4608
imp 4603 4609
all 4610
all 4611
spec 128 20 255
spec 4612 111 4613
spec 4599 239 4614
spec 4587 20 4615
mp 236 4616 255
mp 229 4617 255
mp 3913 4577 4618
mp 3906 3907 4619
intro 4620
mp 254 3900 4621
mp 236 255 4622
mp 237 3886 4623
intro 4624
mp 254 3900 255
mp 236 4625 4626
mp 92 255 4627
intro 4628
+ 20 54
+ 4630 96
+ 4631 9
+ 4632 0
= 4633 259
imp 4634 83
all 4635
imp 4636 83
= 261 4632
imp 4638 83
all 4639
imp 4640 83
+ 96 54
+ 4642 111
+ 4643 130
= 280 4644
imp 4645 83
all 4646
imp 4647 83
+ 4644 0
= 4649 8
imp 4650 83
all 4651
imp 4652 83
imp 4653 295
imp 4648 4654
+ 230 20
+ 4656 147
spec 312 4657 316
spec 4655 29 4658
+ 315 54
= 4660 4657
spec 4639 54 255
+ 260 54
= 4663 0
s 54
+ 327 4665
+ 326 4666
+ 325 4667
+ 324 4668
+ 55 4669
= 0 4632
= 4632 0
+ 51 331
+ 4673 343
+ 331 342
= 4675 4669
+ 361 358
+ 350 4665
+ 327 4678
+ 349 4679
+ 325 4680
= 4677 4681
+ 51 361
+ 4683 364
+ 55 4681
= 4684 4685
imp 4682 4686
imp 348 4687
+ 1396 379
= 4689 8
+ 51 1396
+ 4691 383
= 4692 385
imp 4690 4693
imp 348 4694
all 4695
+ 1407 401
= 4697 8
+ 51 1407
+ 4699 405
= 4700 213
imp 4698 4701
imp 390 4702
all 4703
all 4704
+ 51 1419
+ 4706 422
= 4707 213
imp 1421 4708
imp 390 4709
all 4710
all 4711
all 4712
spec 438 331 451
spec 4713 342 4714
spec 4705 54 4715
spec 4696 4669 4716
spec 4688 0 4717
mp 348 4718 457
+ 330 341
= 4720 4668
+ 360 357
= 4722 4680
+ 468 466
+ 55 4680
= 4724 4725
imp 4723 4726
imp 462 4727
+ 1395 378
= 4729 8
+ 1446 475
= 4731 385
imp 4730 4732
imp 462 4733
all 4734
+ 1406 400
= 4736 8
+ 1454 485
= 4738 213
imp 4737 4739
imp 481 4740
all 4741
all 4742
spec 1470 341 1471
spec 4743 54 4744
spec 4735 4668 4745
spec 4728 8 4746
mp 462 4747 530
+ 329 329
= 4749 4667
+ 356 356
= 4751 4679
+ 539 537
+ 55 4679
= 4753 4754
imp 4752 4755
imp 462 4756
+ 377 377
= 4758 8
+ 1481 546
= 4760 385
imp 4759 4761
imp 462 4762
all 4763
+ 399 399
= 4765 8
+ 1487 555
= 4767 213
imp 4766 4768
imp 481 4769
all 4770
all 4771
spec 1501 329 1502
spec 4772 54 4773
spec 4764 4667 4774
spec 4757 20 4775
mp 462 4776 530
+ 328 328
= 4778 4666
+ 355 355
= 4780 4678
+ 585 585
+ 51 4678
= 4782 4783
imp 4781 4784
imp 581 4785
+ 376 376
= 4787 8
+ 593 593
= 4789 595
imp 4788 4790
imp 581 4791
all 4792
+ 398 398
= 4794 8
+ 604 604
= 4796 213
imp 4795 4797
imp 600 4798
all 4799
all 4800
spec 1226 328 1227
spec 4801 1 4802
spec 4793 4666 4803
spec 4786 96 4804
mp 581 4805 635
+ 54 54
= 4807 4665
+ 638 638
+ 51 4665
= 4809 4810
imp 4808 4811
imp 581 4812
= 4807 8
= 4809 595
imp 4814 4815
imp 581 4816
all 4817
= 4809 213
imp 4814 4819
imp 600 4820
all 4821
all 4822
spec 1255 54 1256
spec 4823 1 4824
spec 4818 4665 4825
spec 4813 111 4826
mp 581 4827 635
= 4807 0
s 461
= 4830 147
refl 4830
law 4832
subst 4831 461 54 530 4833
addS 54 1
law 4835
subst 4829 4830 4665 4834 4836
mp 4808 4828 4837
mp 4779 4806 4838
mp 4750 4777 4839
mp 4721 4748 4840
mp 4676 4719 4841
= 4656 4673
+ 340 361
= 4631 4844
+ 4844 0
= 4632 4846
imp 677 4847
imp 4845 4848
= 4643 8
= 4644 11
imp 683 4851
imp 4850 4852
all 4853
+ 111 54
+ 4855 203
= 4856 8
+ 4856 20
= 4858 11
imp 183 4859
imp 4857 4860
all 4861
all 4862
spec 190 4656 255
spec 4863 147 4864
spec 4854 4673 4865
spec 4849 343 4866
= 4631 0
+ 324 341
+ 51 4869
+ 4870 705
+ 4869 704
= 4872 331
+ 325 357
+ 4874 711
= 4875 361
+ 51 4874
+ 4877 715
= 4878 4683
imp 4876 4879
imp 581 4880
+ 349 378
+ 4882 722
= 4883 8
+ 51 4882
+ 4885 726
= 4886 595
imp 4884 4887
imp 581 4888
all 4889
+ 370 400
+ 4891 734
= 4892 8
+ 51 4891
+ 4894 738
= 4895 213
imp 4893 4896
imp 600 4897
all 4898
all 4899
+ 391 1095
+ 4901 96
= 4902 8
+ 51 4901
+ 4904 495
= 4905 213
imp 4903 4906
imp 600 4907
all 4908
all 4909
all 4910
spec 628 4869 629
spec 4911 704 4912
spec 4900 1 4913
spec 4890 331 4914
spec 4881 0 4915
mp 581 4916 635
+ 55 357
+ 4918 768
= 4919 468
imp 1577 4920
imp 462 4921
+ 55 378
+ 4923 776
= 4924 385
imp 1583 4925
imp 462 4926
all 4927
+ 55 400
+ 4929 785
= 4930 213
imp 1590 4931
imp 481 4932
all 4933
all 4934
+ 55 1095
+ 4936 495
= 4937 213
imp 1140 4938
imp 481 4939
all 4940
all 4941
all 4942
spec 511 341 524
spec 4943 337 4944
spec 4935 54 4945
spec 4928 330 4946
spec 4922 8 4947
mp 462 4948 530
mp 1575 4949 1638
mp 4873 4917 4950
= 230 4870
+ 340 4874
= 4630 4953
+ 4953 0
= 4631 4955
imp 904 4956
imp 4954 4957
= 4642 8
= 4643 11
imp 909 4960
imp 4959 4961
all 4962
= 4855 8
+ 4855 20
= 4965 11
imp 183 4966
imp 4964 4967
all 4968
all 4969
spec 190 230 255
spec 4970 20 4971
spec 4963 4870 4972
spec 4958 705 4973
= 4630 0
+ 703 1057
+ 702 342
= 4977 4869
+ 710 358
= 4979 4874
+ 714 1066
= 4981 4877
imp 4980 4982
imp 581 4983
+ 721 379
= 4985 8
+ 725 1075
= 4987 595
imp 4986 4988
imp 581 4989
all 4990
+ 733 401
= 4992 8
+ 737 1085
= 4994 213
imp 4993 4995
imp 600 4996
all 4997
all 4998
spec 756 342 757
spec 4999 1 5000
spec 4991 4869 5001
spec 4984 0 5002
mp 581 5003 635
+ 701 341
= 5005 341
+ 709 357
= 5007 357
+ 767 466
= 5009 4918
imp 5008 5010
imp 462 5011
+ 720 378
= 5013 8
+ 775 475
= 5015 385
imp 5014 5016
imp 462 5017
all 5018
+ 732 400
= 5020 8
+ 784 485
= 5022 213
imp 5021 5023
imp 481 5024
all 5025
all 5026
spec 801 341 802
spec 5027 54 5028
spec 5019 341 5029
spec 5012 8 5030
mp 462 5031 530
+ 812 537
= 5033 537
imp 535 5034
imp 581 5035
+ 819 546
= 5037 595
imp 544 5038
imp 581 5039
all 5040
+ 827 555
= 5042 213
imp 553 5043
imp 600 5044
all 5045
all 5046
+ 834 495
= 5048 213
imp 563 5049
imp 600 5050
all 5051
all 5052
all 5053
spec 628 336 629
spec 5054 329 5055
spec 5047 1 5056
spec 5041 329 5057
spec 5036 20 5058
mp 581 5059 635
mp 533 5060 669
mp 5006 5032 5061
mp 4978 5004 5062
= 4630 905
imp 1287 5064
imp 903 5065
= 4642 11
imp 1287 5067
imp 182 5068
all 5069
spec 919 54 920
spec 5070 703 5071
spec 5066 1057 5072
mp 901 5073 999
mp 1268 5074 1340
subst 4975 4976 4870 5063 5075
mp 4952 4974 5076
mp 900 5077 1051
subst 4868 4871 4673 4951 5078
mp 4843 4867 5079
mp 673 5080 1378
subst 4672 4674 4670 4842 5081
refl 4657
law 5083
subst 4671 4657 4670 5082 5084
+ 332 1057
+ 366 1066
= 5087 4685
imp 4682 5088
imp 462 5089
+ 1399 1075
= 5091 385
imp 4690 5092
imp 462 5093
all 5094
+ 1410 1085
= 5096 213
imp 4698 5097
imp 481 5098
all 5099
all 5100
spec 1429 342 1430
spec 5101 54 5102
spec 5095 4669 5103
spec 5090 0 5104
mp 462 5105 530
mp 4676 5106 4841
= 4663 1516
imp 1287 5108
imp 1514 5109
+ 279 54
= 5111 11
imp 1287 5112
imp 1520 5113
all 5114
spec 1532 54 1533
spec 5115 332 5116
spec 5110 1057 5117
mp 1512 5118 1878
mp 1268 5119 1340
subst 4664 5086 4670 5107 5120
subst 4664 4670 4657 5085 5121
mp 4661 4662 5122
intro 5123
mp 4641 4659 5124
+ 4631 0
= 5126 119
imp 5127 83
all 5128
imp 5129 83
+ 4643 0
= 5131 117
imp 5132 83
all 5133
imp 5134 83
= 4649 1928
imp 5136 83
all 5137
imp 5138 83
imp 166 5139
imp 5135 5140
+ 4856 0
= 5142 298
imp 5143 83
all 5144
imp 5145 83
+ 4858 0
= 5147 1941
imp 5148 83
all 5149
imp 5150 83
imp 92 5151
imp 5146 5152
all 5153
+ 203 54
+ 5155 202
+ 5156 0
= 5157 96
imp 5158 83
all 5159
imp 5160 83
+ 5156 20
+ 5162 0
= 5163 119
imp 5164 83
all 5165
imp 5166 83
imp 92 5167
imp 5161 5168
all 5169
all 5170
spec 128 4656 255
spec 5171 28 5172
spec 5154 147 5173
spec 5141 8 5174
+ 4630 0
= 5176 96
imp 5177 83
all 5178
imp 5179 83
+ 4642 0
= 5181 111
imp 5182 83
all 5183
imp 5184 83
= 5131 1977
imp 5186 83
all 5187
imp 5188 83
imp 1976 5189
imp 5185 5190
+ 4855 0
= 5192 203
imp 5193 83
all 5194
imp 5195 83
+ 4965 0
= 5197 1988
imp 5198 83
all 5199
imp 5200 83
imp 92 5201
imp 5196 5202
all 5203
+ 5155 0
= 5205 96
imp 5206 83
all 5207
imp 5208 83
+ 5155 20
+ 5210 0
= 5211 119
imp 5212 83
all 5213
imp 5214 83
imp 92 5215
imp 5209 5216
all 5217
all 5218
spec 128 230 255
spec 5219 20 5220
spec 5204 20 5221
spec 5191 0 5222
= 5181 8
imp 5224 83
all 5225
imp 5226 83
imp 4975 5227
spec 94 230 255
spec 5228 20 5229
mp 231 5230 255
mp 5180 5223 5231
mp 105 5232 2026
mp 5130 5175 5233
mp 174 5234 255
mp 4637 5125 5235
mp 265 266 5236
intro 5237
mp 256 258 5238
intro 5239
s 206
+ 5241 0
= 5242 206
imp 5243 83
all 5244
imp 5245 83
spec 143 184 255
+ 96 239
+ 5248 0
= 5249 206
imp 5250 83
all 5251
imp 5252 83
= 5242 5248
imp 5254 83
all 5255
imp 5256 83
+ 203 111
s 5258
+ 5259 0
+ 111 224
= 5260 5261
imp 5262 83
all 5263
imp 5264 83
+ 5261 0
= 5266 8
imp 5267 83
all 5268
imp 5269 83
= 5260 8
imp 5271 83
all 5272
imp 5273 83
imp 5270 5274
imp 5265 5275
s 204
+ 5277 0
= 5278 20
imp 5279 83
all 5280
imp 5281 83
= 5278 8
imp 5283 83
all 5284
imp 5285 83
imp 92 5286
imp 5282 5287
all 5288
+ 20 2102
s 184
spec 109 5291 255
spec 5289 5290 5292
spec 5276 184 5293
+ 5291 1
= 5295 5290
spec 5255 1 255
+ 5241 1
= 5298 0
+ 325 2125
+ 340 5300
+ 51 5301
= 0 5248
= 5248 0
+ 705 2128
+ 704 2127
= 5306 5301
+ 711 2138
+ 349 2136
+ 195 5309
= 5308 5310
+ 715 2146
+ 51 5310
= 5312 5313
imp 5311 5314
imp 581 5315
+ 722 2158
= 5317 8
+ 726 2162
= 5319 595
imp 5318 5320
imp 581 5321
all 5322
+ 734 2175
= 5324 8
+ 738 2179
= 5326 213
imp 5325 5327
imp 600 5328
all 5329
all 5330
spec 4013 2127 4014
spec 5331 1 5332
spec 5323 5301 5333
spec 5316 0 5334
mp 581 5335 635
+ 337 2126
= 5337 5300
+ 353 2137
= 5339 5309
+ 768 2212
+ 51 5309
= 5341 5342
imp 5340 5343
imp 581 5344
+ 374 2157
= 5346 8
+ 776 2221
= 5348 595
imp 5347 5349
imp 581 5350
all 5351
+ 396 2174
= 5353 8
+ 785 2230
= 5355 213
imp 5354 5356
imp 600 5357
all 5358
all 5359
spec 1844 2126 1845
spec 5360 1 5361
spec 5352 5300 5362
spec 5345 8 5363
mp 581 5364 635
+ 336 2125
= 5366 2125
+ 352 2136
= 5368 2136
+ 536 2258
+ 55 2136
= 5370 5371
imp 5369 5372
imp 462 5373
+ 373 2156
= 5375 8
+ 545 2267
= 5377 385
imp 5376 5378
imp 462 5379
all 5380
+ 395 2173
= 5382 8
+ 554 2276
= 5384 213
imp 5383 5385
imp 481 5386
all 5387
all 5388
spec 571 2125 572
spec 5389 54 5390
spec 5381 2125 5391
spec 5374 20 5392
mp 462 5393 530
+ 584 2304
= 5395 2304
imp 583 5396
imp 348 5397
+ 592 2313
= 5399 385
imp 591 5400
imp 348 5401
all 5402
+ 603 2322
= 5404 213
imp 602 5405
imp 390 5406
all 5407
all 5408
+ 613 422
= 5410 213
imp 612 5411
imp 390 5412
all 5413
all 5414
all 5415
spec 438 335 451
spec 5416 328 5417
spec 5409 54 5418
spec 5403 328 5419
spec 5398 96 5420
mp 348 5421 457
mp 579 5422 668
mp 5367 5394 5423
mp 5338 5365 5424
mp 5307 5336 5425
= 5248 1854
imp 2382 5427
imp 1853 5428
= 5261 11
imp 2388 5430
imp 914 5431
all 5432
spec 1864 2102 1865
spec 5433 705 5434
spec 5429 2128 5435
mp 900 5436 1051
mp 2378 5437 2929
subst 5304 5305 5302 5426 5438
refl 5290
law 5440
subst 5303 5290 5302 5439 5441
+ 5302 1384
+ 5301 1058
= 5444 5301
+ 5310 1063
= 5446 5310
+ 5313 1390
= 5448 5313
imp 5447 5449
imp 581 5450
+ 370 2156
+ 326 5452
+ 5453 1072
= 5454 8
+ 51 5453
+ 5456 1400
= 5457 595
imp 5455 5458
imp 581 5459
all 5460
+ 391 2173
+ 327 5462
+ 5463 1082
= 5464 8
+ 51 5463
+ 5466 1411
= 5467 213
imp 5465 5468
imp 600 5469
all 5470
all 5471
+ 2168 1093
+ 412 5473
+ 350 5474
+ 5475 96
= 5476 8
+ 51 5475
+ 5478 495
= 5479 213
imp 5477 5480
imp 600 5481
all 5482
all 5483
all 5484
spec 628 5301 629
spec 5485 1058 5486
spec 5472 1 5487
spec 5461 5301 5488
spec 5451 0 5489
mp 581 5490 635
+ 5300 701
= 5492 5300
+ 5309 709
= 5494 5309
+ 5342 1117
= 5496 5342
imp 5495 5497
imp 581 5498
+ 5452 720
= 5500 8
+ 51 5452
+ 5502 1124
= 5503 595
imp 5501 5504
imp 581 5505
all 5506
+ 5462 732
= 5508 8
+ 51 5462
+ 5510 1132
= 5511 213
imp 5509 5512
imp 600 5513
all 5514
all 5515
+ 5474 96
= 5517 8
+ 51 5474
+ 5519 495
= 5520 213
imp 5518 5521
imp 600 5522
all 5523
all 5524
all 5525
spec 628 5300 629
spec 5526 701 5527
spec 5516 1 5528
spec 5507 5300 5529
spec 5499 8 5530
mp 581 5531 635
+ 2125 336
= 5533 2125
+ 2136 352
= 5535 2136
+ 5371 812
= 5537 5371
imp 5536 5538
imp 462 5539
+ 2156 373
= 5541 8
+ 55 2156
+ 5543 819
= 5544 385
imp 5542 5545
imp 462 5546
all 5547
+ 2173 395
= 5549 8
+ 55 2173
+ 5551 827
= 5552 213
imp 5550 5553
imp 481 5554
all 5555
all 5556
+ 5473 96
= 5558 8
+ 55 5473
+ 5560 495
= 5561 213
imp 5559 5562
imp 481 5563
all 5564
all 5565
all 5566
spec 511 2125 524
spec 5567 336 5568
spec 5557 54 5569
spec 5548 2125 5570
spec 5540 20 5571
mp 462 5572 530
+ 2304 584
= 5574 2304
imp 1197 5575
imp 462 5576
+ 2313 592
= 5578 385
imp 1203 5579
imp 462 5580
all 5581
+ 2322 603
= 5583 213
imp 1210 5584
imp 481 5585
all 5586
all 5587
+ 55 1093
+ 5589 495
= 5590 213
imp 1218 5591
imp 481 5592
all 5593
all 5594
all 5595
spec 511 328 524
spec 5596 335 5597
spec 5588 54 5598
spec 5582 328 5599
spec 5577 96 5600
mp 462 5601 530
mp 1195 5602 1262
mp 5534 5573 5603
mp 5493 5532 5604
mp 5445 5491 5605
= 5291 5302
+ 340 5310
= 5241 5608
+ 5608 0
= 5298 5610
imp 1515 5611
imp 5609 5612
= 5259 8
+ 5259 1
= 5615 11
imp 1515 5616
imp 5614 5617
all 5618
= 5277 8
+ 5277 20
= 5621 11
imp 183 5622
imp 5620 5623
all 5624
all 5625
spec 190 5291 255
spec 5626 1 5627
spec 5619 5302 5628
spec 5613 1384 5629
= 5241 0
+ 54 184
+ 54 206
= 5633 0
+ 325 2700
+ 340 5635
+ 51 5636
+ 1057 5637
+ 342 5636
= 5639 5301
+ 349 2707
+ 195 5641
+ 358 5642
= 5643 5310
+ 51 5642
+ 1066 5645
= 5646 5313
imp 5644 5647
imp 581 5648
+ 370 2717
+ 326 5650
+ 379 5651
= 5652 8
+ 51 5651
+ 1075 5654
= 5655 595
imp 5653 5656
imp 581 5657
all 5658
+ 391 2728
+ 327 5660
+ 401 5661
= 5662 8
+ 51 5661
+ 1085 5664
= 5665 213
imp 5663 5666
imp 600 5667
all 5668
all 5669
spec 2746 5636 2747
spec 5670 1 5671
spec 5659 5301 5672
spec 5649 0 5673
mp 581 5674 635
+ 341 5635
= 5676 5300
+ 357 5641
= 5678 5309
+ 51 5641
+ 466 5680
= 5681 5342
imp 5679 5682
imp 581 5683
+ 378 5650
= 5685 8
+ 51 5650
+ 475 5687
= 5688 595
imp 5686 5689
imp 581 5690
all 5691
+ 400 5660
= 5693 8
+ 51 5660
+ 485 5695
= 5696 213
imp 5694 5697
imp 600 5698
all 5699
all 5700
spec 1148 5635 1149
spec 5701 1 5702
spec 5692 5300 5703
spec 5684 8 5704
mp 581 5705 635
+ 55 2707
+ 537 5707
= 5708 5371
imp 2787 5709
imp 348 5710
+ 55 2717
+ 546 5712
= 5713 385
imp 2794 5714
imp 348 5715
all 5716
+ 55 2728
+ 555 5718
= 5719 213
imp 2802 5720
imp 390 5721
all 5722
all 5723
spec 1631 2700 1632
spec 5724 54 5725
spec 5717 2125 5726
spec 5711 20 5727
mp 348 5728 457
mp 2785 5729 2846
mp 5677 5706 5730
mp 5640 5675 5731
= 184 5637
= 206 0
= 5633 1271
imp 5734 5735
imp 1270 5736
= 5258 0
+ 54 5258
= 5739 11
imp 5738 5740
imp 1275 5741
all 5742
spec 1281 184 1282
spec 5743 1057 5744
spec 5737 5637 5745
mp 1268 5746 1340
+ 2703 705
+ 2702 704
= 5749 5636
+ 2709 711
= 5751 5642
+ 2712 715
= 5753 5645
imp 5752 5754
imp 581 5755
+ 2719 722
= 5757 8
+ 2722 726
= 5759 595
imp 5758 5760
imp 581 5761
all 5762
+ 2730 734
= 5764 8
+ 2733 738
= 5766 213
imp 5765 5767
imp 600 5768
all 5769
all 5770
spec 3587 704 3588
spec 5771 1 5772
spec 5763 5636 5773
spec 5756 0 5774
mp 581 5775 635
+ 2701 337
= 5777 5635
+ 2708 353
= 5779 5641
+ 2757 768
= 5781 5680
imp 5780 5782
imp 581 5783
+ 2718 374
= 5785 8
+ 2764 776
= 5787 595
imp 5786 5788
imp 581 5789
all 5790
+ 2729 396
= 5792 8
+ 2772 785
= 5794 213
imp 5793 5795
imp 600 5796
all 5797
all 5798
spec 3626 337 3627
spec 5799 1 5800
spec 5791 5635 5801
spec 5784 8 5802
mp 581 5803 635
+ 2700 336
= 5805 2700
+ 2707 352
= 5807 2707
+ 2788 536
= 5809 5707
imp 5808 5810
imp 348 5811
+ 2717 373
= 5813 8
+ 2795 545
= 5815 385
imp 5814 5816
imp 348 5817
all 5818
+ 2728 395
= 5820 8
+ 2803 554
= 5822 213
imp 5821 5823
imp 390 5824
all 5825
all 5826
+ 3658 422
= 5828 213
imp 3657 5829
imp 390 5830
all 5831
all 5832
all 5833
spec 438 2700 451
spec 5834 336 5835
spec 5827 54 5836
spec 5819 2700 5837
spec 5812 20 5838
mp 348 5839 457
+ 2815 584
= 5841 2815
imp 851 5842
imp 462 5843
+ 2820 592
= 5845 385
imp 857 5846
imp 462 5847
all 5848
+ 2826 603
= 5850 213
imp 864 5851
imp 481 5852
all 5853
all 5854
spec 3702 335 3703
spec 5855 54 5856
spec 5849 335 5857
spec 5844 96 5858
mp 462 5859 530
mp 849 5860 895
mp 5806 5840 5861
mp 5778 5804 5862
mp 5750 5776 5863
= 206 3741
imp 904 5865
imp 3740 5866
= 5258 11
imp 909 5868
imp 1858 5869
all 5870
spec 3755 20 3756
spec 5871 2703 5872
spec 5867 705 5873
mp 2850 5874 2925
mp 900 5875 1051
subst 5734 5748 5637 5864 5876
mp 5733 5747 5877
subst 5634 5638 5302 5732 5878
spec 193 184 255
subst 5631 5632 5302 5879 5880
mp 5607 5630 5881
mp 1511 5882 1911
subst 5299 5443 5302 5606 5883
subst 5299 5302 5290 5442 5884
mp 5296 5297 5885
intro 5886
mp 5257 5294 5887
= 5266 1988
imp 5889 83
all 5890
imp 5891 83
imp 2039 5892
imp 1987 5893
= 1996 202
imp 5895 83
all 5896
imp 5897 83
= 2001 3849
imp 5899 83
all 5900
imp 5901 83
imp 92 5902
imp 5898 5903
all 5904
spec 4612 96 4613
spec 5905 2102 5906
spec 5894 20 5907
mp 251 5908 255
mp 244 5909 255
mp 5253 5888 5910
mp 5246 5247 5911
intro 5912
mp 2035 2047 5913
mp 251 255 5914
mp 252 5240 5915
intro 5916
mp 2035 2047 255
mp 251 5917 5918
mp 92 255 5919
intro 5920
+ 96 230
+ 5922 20
s 5923
+ 5924 0
= 5925 5923
imp 5926 83
all 5927
imp 5928 83
+ 20 245
+ 5930 8
spec 143 5931 255
= 4633 5923
imp 5933 83
all 5934
imp 5935 83
= 5925 4632
imp 5937 83
all 5938
imp 5939 83
+ 111 4630
+ 5941 96
s 5942
+ 5943 0
= 5944 4644
imp 5945 83
all 5946
imp 5947 83
= 5944 8
imp 5949 83
all 5950
imp 5951 83
imp 4653 5952
imp 5948 5953
+ 203 4642
+ 5955 111
s 5956
+ 5957 0
= 5958 20
imp 5959 83
all 5960
imp 5961 83
= 5958 8
imp 5963 83
all 5964
imp 5965 83
imp 92 5966
imp 5962 5967
all 5968
s 5931
spec 109 5970 255
spec 5969 4657 5971
spec 5954 5931 5972
+ 5970 1
= 5974 4657
spec 5938 1 255
+ 5924 1
= 5977 0
+ 4670 1384
+ 4669 1058
= 5980 4669
+ 4681 1063
= 5982 4681
+ 4685 1390
= 5984 4685
imp 5983 5985
imp 462 5986
+ 371 4665
+ 350 5988
+ 370 5989
+ 349 5990
+ 5991 1072
= 5992 8
+ 55 5991
+ 5994 1400
= 5995 385
imp 5993 5996
imp 462 5997
all 5998
+ 393 4665
+ 371 6000
+ 391 6001
+ 370 6002
+ 6003 1082
= 6004 8
+ 55 6003
+ 6006 1411
= 6007 213
imp 6005 6008
imp 481 6009
all 6010
all 6011
+ 414 4665
+ 393 6013
+ 412 6014
+ 391 6015
+ 6016 96
= 6017 8
+ 55 6016
+ 6019 495
= 6020 213
imp 6018 6021
imp 481 6022
all 6023
all 6024
all 6025
spec 511 4669 524
spec 6026 1058 6027
spec 6012 54 6028
spec 5999 4669 6029
spec 5987 0 6030
mp 462 6031 530
+ 4668 701
= 6033 4668
+ 4680 709
= 6035 4680
+ 4725 1117
= 6037 4725
imp 6036 6038
imp 462 6039
+ 5990 720
= 6041 8
+ 55 5990
+ 6043 1124
= 6044 385
imp 6042 6045
imp 462 6046
all 6047
+ 6002 732
= 6049 8
+ 55 6002
+ 6051 1132
= 6052 213
imp 6050 6053
imp 481 6054
all 6055
all 6056
+ 6015 96
= 6058 8
+ 55 6015
+ 6060 495
= 6061 213
imp 6059 6062
imp 481 6063
all 6064
all 6065
all 6066
spec 511 4668 524
spec 6067 701 6068
spec 6057 54 6069
spec 6048 4668 6070
spec 6040 8 6071
mp 462 6072 530
+ 4667 336
= 6074 4667
+ 4679 352
= 6076 4679
+ 4754 812
= 6078 4754
imp 6077 6079
imp 462 6080
+ 5989 373
= 6082 8
+ 55 5989
+ 6084 819
= 6085 385
imp 6083 6086
imp 462 6087
all 6088
+ 6001 395
= 6090 8
+ 55 6001
+ 6092 827
= 6093 213
imp 6091 6094
imp 481 6095
all 6096
all 6097
+ 6014 96
= 6099 8
+ 55 6014
+ 6101 495
= 6102 213
imp 6100 6103
imp 481 6104
all 6105
all 6106
all 6107
spec 511 4667 524
spec 6108 336 6109
spec 6098 54 6110
spec 6089 4667 6111
spec 6081 20 6112
mp 462 6113 530
+ 4666 335
= 6115 4666
+ 4678 351
= 6117 4678
+ 4783 584
= 6119 4783
imp 6118 6120
imp 581 6121
+ 5988 372
= 6123 8
+ 51 5988
+ 6125 592
= 6126 595
imp 6124 6127
imp 581 6128
all 6129
+ 6000 394
= 6131 8
+ 51 6000
+ 6133 603
= 6134 213
imp 6132 6135
imp 600 6136
all 6137
all 6138
+ 6013 96
= 6140 8
+ 51 6013
+ 6142 495
= 6143 213
imp 6141 6144
imp 600 6145
all 6146
all 6147
all 6148
spec 628 4666 629
spec 6149 335 6150
spec 6139 1 6151
spec 6130 4666 6152
spec 6122 96 6153
mp 581 6154 635
+ 4665 1
= 6156 4665
+ 4810 637
= 6158 4810
imp 6157 6159
imp 581 6160
= 6156 8
= 6158 595
imp 6162 6163
imp 581 6164
all 6165
= 6158 213
imp 6162 6167
imp 600 6168
all 6169
all 6170
+ 4665 96
= 6172 8
+ 4810 495
= 6174 213
imp 6173 6175
imp 600 6176
all 6177
all 6178
all 6179
spec 628 4665 629
spec 6180 1 6181
spec 6171 1 6182
spec 6166 4665 6183
spec 6161 111 6184
mp 581 6185 635
spec 3 4665 255
mp 6157 6186 6187
mp 6116 6155 6188
mp 6075 6114 6189
mp 6034 6073 6190
mp 5981 6032 6191
= 5970 4670
+ 324 4681
= 5924 6194
+ 6194 0
= 5977 6196
imp 1515 6197
imp 6195 6198
= 5943 8
+ 5943 1
= 6201 11
imp 1515 6202
imp 6200 6203
all 6204
= 5957 8
+ 5957 20
= 6207 11
imp 183 6208
imp 6206 6209
all 6210
all 6211
spec 190 5970 255
spec 6212 1 6213
spec 6205 4670 6214
spec 6199 1384 6215
= 5924 0
+ 54 5931
+ 54 5923
= 6219 0
+ 1057 332
+ 342 331
= 6222 4669
+ 358 361
= 6224 4681
+ 1066 366
= 6226 4685
imp 6225 6227
imp 348 6228
+ 379 1396
= 6230 8
+ 1075 1399
= 6232 385
imp 6231 6233
imp 348 6234
all 6235
+ 401 1407
= 6237 8
+ 1085 1410
= 6239 213
imp 6238 6240
imp 390 6241
all 6242
all 6243
spec 1106 331 1107
spec 6244 54 6245
spec 6236 4669 6246
spec 6229 0 6247
mp 348 6248 457
+ 341 330
= 6250 4668
+ 357 360
= 6252 4680
+ 466 468
= 6254 4725
imp 6253 6255
imp 348 6256
+ 378 1395
= 6258 8
+ 475 1446
= 6260 385
imp 6259 6261
imp 348 6262
all 6263
+ 400 1406
= 6265 8
+ 485 1454
= 6267 213
imp 6266 6268
imp 390 6269
all 6270
all 6271
spec 1603 330 1604
spec 6272 54 6273
spec 6264 4668 6274
spec 6257 8 6275
mp 348 6276 457
+ 537 539
= 6278 4754
imp 4752 6279
imp 348 6280
+ 546 1481
= 6282 385
imp 4759 6283
imp 348 6284
all 6285
+ 555 1487
= 6287 213
imp 4766 6288
imp 390 6289
all 6290
all 6291
spec 1631 329 1632
spec 6292 54 6293
spec 6286 4667 6294
spec 6281 20 6295
mp 348 6296 457
mp 4750 6297 4839
mp 6251 6277 6298
mp 6223 6249 6299
= 5931 332
= 5923 0
= 6219 1271
imp 6302 6303
imp 1270 6304
= 5942 0
+ 54 5942
= 6307 11
imp 6306 6308
imp 1275 6309
all 6310
spec 1281 5931 1282
spec 6311 1057 6312
spec 6305 332 6313
mp 1268 6314 1340
+ 340 330
+ 55 6316
+ 6317 703
+ 6316 702
= 6319 331
+ 195 360
+ 6321 710
= 6322 361
+ 55 6321
+ 6324 714
= 6325 366
imp 6323 6326
imp 462 6327
+ 326 1395
+ 6329 721
= 6330 8
+ 55 6329
+ 6332 725
= 6333 385
imp 6331 6334
imp 462 6335
all 6336
+ 327 1406
+ 6338 733
= 6339 8
+ 55 6338
+ 6341 737
= 6342 213
imp 6340 6343
imp 481 6344
all 6345
all 6346
+ 350 1418
+ 6348 96
= 6349 8
+ 55 6348
+ 6351 495
= 6352 213
imp 6350 6353
imp 481 6354
all 6355
all 6356
all 6357
spec 511 6316 524
spec 6358 702 6359
spec 6347 54 6360
spec 6337 331 6361
spec 6328 0 6362
mp 462 6363 530
+ 51 360
+ 6365 767
= 6366 468
imp 1439 6367
imp 348 6368
+ 51 1395
+ 6370 775
= 6371 385
imp 1445 6372
imp 348 6373
all 6374
+ 51 1406
+ 6376 784
= 6377 213
imp 1453 6378
imp 390 6379
all 6380
all 6381
+ 51 1418
+ 6383 422
= 6384 213
imp 1462 6385
imp 390 6386
all 6387
all 6388
all 6389
spec 438 330 451
spec 6390 701 6391
spec 6382 54 6392
spec 6375 330 6393
spec 6369 8 6394
mp 348 6395 457
mp 1437 6396 1508
mp 6320 6364 6397
= 5930 6317
+ 324 6321
= 5922 6400
+ 6400 0
= 5923 6402
imp 183 6403
imp 6401 6404
= 5941 8
= 5942 11
imp 904 6407
imp 6406 6408
all 6409
= 5955 8
+ 5955 20
= 6412 11
imp 183 6413
imp 6411 6414
all 6415
all 6416
spec 190 5930 255
spec 6417 8 6418
spec 6410 6317 6419
spec 6405 703 6420
= 5922 0
+ 705 343
+ 704 342
= 6424 6316
+ 711 358
= 6426 6321
+ 715 364
= 6428 6324
imp 6427 6429
imp 348 6430
+ 722 379
= 6432 8
+ 726 383
= 6434 385
imp 6433 6435
imp 348 6436
all 6437
+ 734 401
= 6439 8
+ 738 405
= 6441 213
imp 6440 6442
imp 390 6443
all 6444
all 6445
spec 1816 342 1817
spec 6446 54 6447
spec 6438 6316 6448
spec 6431 0 6449
mp 348 6450 457
+ 768 466
= 6452 6365
imp 464 6453
imp 581 6454
+ 776 475
= 6456 595
imp 473 6457
imp 581 6458
all 6459
+ 785 485
= 6461 213
imp 483 6462
imp 600 6463
all 6464
all 6465
spec 1844 341 1845
spec 6466 1 6467
spec 6460 330 6468
spec 6455 8 6469
mp 581 6470 635
mp 460 6471 670
mp 6425 6451 6472
= 245 343
= 230 0
= 5922 1854
imp 6475 6476
imp 1853 6477
= 5941 11
imp 4975 6479
imp 914 6480
all 6481
spec 1864 245 1865
spec 6482 705 6483
spec 6478 343 6484
mp 900 6485 1051
+ 1059 1057
+ 1058 342
= 6488 342
+ 1063 358
= 6490 358
+ 1067 1066
= 6492 364
imp 6491 6493
imp 462 6494
+ 1072 379
= 6496 8
+ 1076 1075
= 6498 385
imp 6497 6499
imp 462 6500
all 6501
+ 1082 401
= 6503 8
+ 1086 1085
= 6505 213
imp 6504 6506
imp 481 6507
all 6508
all 6509
+ 350 745
+ 6511 96
= 6512 8
+ 55 6511
+ 6514 495
= 6515 213
imp 6513 6516
imp 481 6517
all 6518
all 6519
all 6520
spec 511 1058 524
spec 6521 342 6522
spec 6510 54 6523
spec 6502 342 6524
spec 6495 0 6525
mp 462 6526 530
+ 1117 466
= 6528 466
imp 5008 6529
imp 581 6530
+ 1124 475
= 6532 595
imp 5014 6533
imp 581 6534
all 6535
+ 1132 485
= 6537 213
imp 5021 6538
imp 600 6539
all 6540
all 6541
+ 51 745
+ 6543 495
= 6544 213
imp 793 6545
imp 600 6546
all 6547
all 6548
all 6549
spec 628 701 629
spec 6550 341 6551
spec 6542 1 6552
spec 6536 341 6553
spec 6531 8 6554
mp 581 6555 635
mp 5006 6556 5061
mp 6489 6527 6557
= 8 1342
+ 1342 0
= 230 6560
imp 1287 6561
imp 6559 6562
= 4630 11
imp 1287 6564
imp 40 6565
all 6566
spec 190 0 255
spec 189 54 6568
spec 6567 1059 6569
spec 6563 1057 6570
mp 1267 6571 1374
mp 1268 6572 1340
subst 6475 6487 343 6558 6573
mp 6474 6486 6574
subst 6422 6423 6317 6473 6575
mp 6399 6421 6576
mp 901 6577 999
subst 6302 6318 332 6398 6578
mp 6301 6315 6579
subst 6220 6221 4670 6300 6580
spec 193 5931 255
subst 6217 6218 4670 6581 6582
mp 6193 6216 6583
mp 1511 6584 1911
subst 5978 5979 4670 6192 6585
subst 5978 4670 4657 5085 6586
mp 5975 5976 6587
intro 6588
mp 5940 5973 6589
= 5126 5922
imp 6591 83
all 6592
imp 6593 83
= 5131 5941
imp 6595 83
all 6596
imp 6597 83
+ 5941 8
= 4649 6599
imp 6600 83
all 6601
imp 6602 83
imp 166 6603
imp 6598 6604
= 5142 5955
imp 6606 83
all 6607
imp 6608 83
+ 5955 8
= 5147 6610
imp 6611 83
all 6612
imp 6613 83
imp 92 6614
imp 6609 6615
all 6616
spec 5171 5930 5172
spec 6617 147 6618
spec 6605 8 6619
= 97 230
imp 6621 83
all 6622
imp 6623 83
spec 5191 245 5222
mp 5180 6625 5231
= 20 245
spec 2019 245 2020
= 0 230
refl 245
law 6630
subst 6629 245 20 255 6631
mp 6627 6628 6632
mp 6624 6626 6633
mp 6594 6620 6634
mp 174 6635 255
mp 5936 6590 6636
mp 5929 5932 6637
intro 6638
mp 256 258 6639
intro 6640
imp 251 83
imp 1976 83
= 10 111
imp 6644 83
all 6645
imp 6646 83
imp 6643 6647
spec 176 20 255
spec 6648 96 6649
s 281
+ 6651 0
= 6652 281
imp 6653 83
all 6654
imp 6655 83
spec 143 267 255
+ 239 96
+ 6658 0
= 6659 281
imp 6660 83
all 6661
imp 6662 83
= 6652 6658
imp 6664 83
all 6665
imp 6666 83
s 688
+ 6668 0
+ 224 111
= 6669 6670
imp 6671 83
all 6672
imp 6673 83
+ 6670 0
= 6675 8
imp 6676 83
all 6677
imp 6678 83
= 6669 8
imp 6680 83
all 6681
imp 6682 83
imp 6679 6683
imp 6674 6684
s 1949
+ 6686 0
= 6687 20
imp 6688 83
all 6689
imp 6690 83
= 6687 8
imp 6692 83
all 6693
imp 6694 83
imp 92 6695
imp 6691 6696
all 6697
+ 2102 20
s 267
spec 109 6700 255
spec 6698 6699 6701
spec 6685 267 6702
+ 6700 1
= 6704 6699
spec 6665 1 255
+ 6651 1
= 6707 0
= 0 6658
= 6658 0
+ 2128 705
+ 2127 704
= 6712 5301
+ 2138 711
= 6714 5310
+ 2146 715
= 6716 5313
imp 6715 6717
imp 581 6718
+ 2158 722
= 6720 8
+ 2162 726
= 6722 595
imp 6721 6723
imp 581 6724
all 6725
+ 2175 734
= 6727 8
+ 2179 738
= 6729 213
imp 6728 6730
imp 600 6731
all 6732
all 6733
+ 371 5473
+ 350 6735
+ 6736 96
= 6737 8
+ 51 6736
+ 6739 495
= 6740 213
imp 6738 6741
imp 600 6742
all 6743
all 6744
all 6745
spec 628 2127 629
spec 6746 704 6747
spec 6734 1 6748
spec 6726 5301 6749
spec 6719 0 6750
mp 581 6751 635
+ 2126 337
= 6753 5300
+ 2137 353
= 6755 5309
+ 2212 768
= 6757 5342
imp 6756 6758
imp 581 6759
+ 2157 374
= 6761 8
+ 2221 776
= 6763 595
imp 6762 6764
imp 581 6765
all 6766
+ 2174 396
= 6768 8
+ 2230 785
= 6770 213
imp 6769 6771
imp 600 6772
all 6773
all 6774
+ 6735 96
= 6776 8
+ 51 6735
+ 6778 495
= 6779 213
imp 6777 6780
imp 600 6781
all 6782
all 6783
all 6784
spec 628 2126 629
spec 6785 337 6786
spec 6775 1 6787
spec 6767 5300 6788
spec 6760 8 6789
mp 581 6790 635
+ 2258 536
= 6792 5371
imp 5536 6793
imp 348 6794
+ 2267 545
= 6796 385
imp 5542 6797
imp 348 6798
all 6799
+ 2276 554
= 6801 213
imp 5550 6802
imp 390 6803
all 6804
all 6805
+ 51 5473
+ 6807 422
= 6808 213
imp 5559 6809
imp 390 6810
all 6811
all 6812
all 6813
spec 438 2125 451
spec 6814 336 6815
spec 6806 54 6816
spec 6800 2125 6817
spec 6795 20 6818
mp 348 6819 457
mp 5534 6820 5603
mp 6754 6791 6821
mp 6713 6752 6822
+ 340 2138
= 239 6824
+ 6824 0
= 6658 6826
imp 904 6827
imp 6825 6828
= 224 8
= 6670 11
imp 909 6831
imp 6830 6832
all 6833
= 3887 8
+ 3887 20
= 6836 11
imp 183 6837
imp 6835 6838
all 6839
all 6840
spec 190 2102 255
spec 6841 20 6842
spec 6834 2128 6843
spec 6829 705 6844
mp 2378 6845 2929
mp 900 6846 1051
subst 6710 6711 5302 6823 6847
refl 6699
law 6849
subst 6709 6699 5302 6848 6850
= 6700 5302
= 6651 5608
= 6707 5610
imp 1515 6854
imp 6853 6855
= 6668 8
+ 6668 1
= 6858 11
imp 1515 6859
imp 6857 6860
all 6861
= 6686 8
+ 6686 20
= 6864 11
imp 183 6865
imp 6863 6866
all 6867
all 6868
spec 190 6700 255
spec 6869 1 6870
spec 6862 5302 6871
spec 6856 1384 6872
= 6651 0
+ 54 267
+ 54 281
= 6876 0
= 267 5637
= 281 0
= 6876 1271
imp 6879 6880
imp 1270 6881
+ 54 688
= 6883 11
imp 3550 6884
imp 1275 6885
all 6886
spec 1281 267 1282
spec 6887 1057 6888
spec 6882 5637 6889
mp 1268 6890 1340
+ 705 2703
+ 704 2702
= 6893 5636
+ 711 2709
= 6895 5642
+ 715 2712
= 6897 5645
imp 6896 6898
imp 581 6899
+ 722 2719
= 6901 8
+ 726 2722
= 6903 595
imp 6902 6904
imp 581 6905
all 6906
+ 734 2730
= 6908 8
+ 738 2733
= 6910 213
imp 6909 6911
imp 600 6912
all 6913
all 6914
spec 4013 2702 4014
spec 6915 1 6916
spec 6907 5636 6917
spec 6900 0 6918
mp 581 6919 635
+ 337 2701
= 6921 5635
+ 353 2708
= 6923 5641
+ 768 2757
= 6925 5680
imp 6924 6926
imp 581 6927
+ 374 2718
= 6929 8
+ 776 2764
= 6931 595
imp 6930 6932
imp 581 6933
all 6934
+ 396 2729
= 6936 8
+ 785 2772
= 6938 213
imp 6937 6939
imp 600 6940
all 6941
all 6942
spec 1844 2701 1845
spec 6943 1 6944
spec 6935 5635 6945
spec 6928 8 6946
mp 581 6947 635
+ 336 2700
= 6949 2700
+ 352 2707
= 6951 2707
+ 536 2788
= 6953 5707
imp 6952 6954
imp 462 6955
+ 373 2717
= 6957 8
+ 545 2795
= 6959 385
imp 6958 6960
imp 462 6961
all 6962
+ 395 2728
= 6964 8
+ 554 2803
= 6966 213
imp 6965 6967
imp 481 6968
all 6969
all 6970
spec 571 2700 572
spec 6971 54 6972
spec 6963 2700 6973
spec 6956 20 6974
mp 462 6975 530
+ 584 2815
= 6977 2815
imp 851 6978
imp 348 6979
+ 592 2820
= 6981 385
imp 857 6982
imp 348 6983
all 6984
+ 603 2826
= 6986 213
imp 864 6987
imp 390 6988
all 6989
all 6990
spec 5416 335 5417
spec 6991 54 6992
spec 6985 335 6993
spec 6980 96 6994
mp 348 6995 457
mp 849 6996 895
mp 6950 6976 6997
mp 6922 6948 6998
mp 6894 6920 6999
= 281 1854
imp 909 7001
imp 1853 7002
= 688 11
imp 2854 7004
imp 914 7005
all 7006
spec 1864 96 1865
spec 7007 705 7008
spec 7003 2703 7009
mp 900 7010 1051
mp 2850 7011 2925
subst 6879 6892 5637 7000 7012
mp 6878 6891 7013
subst 6877 5638 5302 5732 7014
spec 193 267 255
subst 6874 6875 5302 7015 7016
mp 6852 6873 7017
mp 1511 7018 1911
subst 6708 5443 5302 5606 7019
subst 6708 5302 6699 6851 7020
mp 6705 6706 7021
intro 7022
mp 6667 6703 7023
= 225 111
imp 7025 83
all 7026
imp 7027 83
= 6675 1977
imp 7029 83
all 7030
imp 7031 83
imp 1976 7032
imp 7028 7033
= 3888 203
imp 7035 83
all 7036
imp 7037 83
+ 6836 0
= 7039 1988
imp 7040 83
all 7041
imp 7042 83
imp 92 7043
imp 7038 7044
all 7045
s 392
+ 7047 0
= 7048 96
imp 7049 83
all 7050
imp 7051 83
+ 7047 20
+ 7053 0
= 7054 119
imp 7055 83
all 7056
imp 7057 83
imp 92 7058
imp 7052 7059
all 7060
all 7061
spec 128 2102 255
spec 7062 20 7063
spec 7046 20 7064
spec 7034 96 7065
mp 244 7066 255
mp 251 7067 255
mp 6663 7024 7068
mp 6656 6657 7069
intro 7070
mp 6642 6650 7071
mp 244 255 7072
mp 246 6641 7073
mp 92 255 7074
intro 7075
mp 2035 5921 7076
intro 7077
dne 7078
intro 7079
imp 236 83
spec 6648 111 6649
+ 96 203
s 7083
+ 7084 0
= 7085 7083
imp 7086 83
all 7087
imp 7088 83
+ 20 111
spec 143 7090 255
+ 224 96
+ 7092 0
= 7093 7083
imp 7094 83
all 7095
imp 7096 83
= 7085 7092
imp 7098 83
all 7099
imp 7100 83
+ 111 202
s 7102
+ 7103 0
+ 3887 111
= 7104 7105
imp 7106 83
all 7107
imp 7108 83
+ 7105 0
= 7110 8
imp 7111 83
all 7112
imp 7113 83
= 7104 8
imp 7115 83
all 7116
imp 7117 83
imp 7114 7118
imp 7109 7119
+ 203 392
s 7121
+ 7122 0
= 7123 20
imp 7124 83
all 7125
imp 7126 83
= 7123 8
imp 7128 83
all 7129
imp 7130 83
imp 92 7131
imp 7127 7132
all 7133
+ 239 20
s 7090
spec 109 7136 255
spec 7134 7135 7137
spec 7120 7090 7138
+ 7136 1
= 7140 7135
spec 7099 1 255
+ 7084 1
= 7143 0
= 0 7092
= 7092 0
+ 3967 705
+ 3966 704
= 7148 3961
+ 3973 711
= 7150 3976
+ 3978 715
= 7152 3980
imp 7151 7153
imp 581 7154
+ 3986 722
= 7156 8
+ 3989 726
= 7158 595
imp 7157 7159
imp 581 7160
all 7161
+ 3997 734
= 7163 8
+ 4000 738
= 7165 213
imp 7164 7166
imp 600 7167
all 7168
all 7169
+ 371 4312
+ 350 7171
+ 7172 96
= 7173 8
+ 51 7172
+ 7175 495
= 7176 213
imp 7174 7177
imp 600 7178
all 7179
all 7180
all 7181
spec 628 3966 629
spec 7182 704 7183
spec 7170 1 7184
spec 7162 3961 7185
spec 7155 0 7186
mp 581 7187 635
+ 3965 337
= 7189 3960
+ 3972 353
= 7191 3975
+ 4024 768
= 7193 4026
imp 7192 7194
imp 581 7195
+ 3985 374
= 7197 8
+ 4032 776
= 7199 595
imp 7198 7200
imp 581 7201
all 7202
+ 3996 396
= 7204 8
+ 4040 785
= 7206 213
imp 7205 7207
imp 600 7208
all 7209
all 7210
+ 7171 96
= 7212 8
+ 51 7171
+ 7214 495
= 7215 213
imp 7213 7216
imp 600 7217
all 7218
all 7219
all 7220
spec 628 3965 629
spec 7221 337 7222
spec 7211 1 7223
spec 7203 3960 7224
spec 7196 8 7225
mp 581 7226 635
+ 4056 536
= 7228 4058
imp 4375 7229
imp 348 7230
+ 4064 545
= 7232 385
imp 4381 7233
imp 348 7234
all 7235
+ 4072 554
= 7237 213
imp 4389 7238
imp 390 7239
all 7240
all 7241
+ 51 4312
+ 7243 422
= 7244 213
imp 4398 7245
imp 390 7246
all 7247
all 7248
all 7249
spec 438 3959 451
spec 7250 336 7251
spec 7242 54 7252
spec 7236 3959 7253
spec 7231 20 7254
mp 348 7255 457
mp 4373 7256 4442
mp 7190 7227 7257
mp 7149 7188 7258
+ 340 3973
= 224 7260
+ 7260 0
= 7092 7262
imp 904 7263
imp 7261 7264
= 7105 11
imp 909 7266
imp 6835 7267
all 7268
= 7047 8
= 7053 11
imp 183 7271
imp 7270 7272
all 7273
all 7274
spec 190 239 255
spec 7275 20 7276
spec 7269 3967 7277
spec 7265 705 7278
mp 4138 7279 4276
mp 900 7280 1051
subst 7146 7147 3962 7259 7281
refl 7135
law 7283
subst 7145 7135 3962 7282 7284
= 7136 3962
= 7084 4447
= 7143 4449
imp 1515 7288
imp 7287 7289
= 7103 8
+ 7103 1
= 7292 11
imp 1515 7293
imp 7291 7294
all 7295
= 7122 8
+ 7122 20
= 7298 11
imp 183 7299
imp 7297 7300
all 7301
all 7302
spec 190 7136 255
spec 7303 1 7304
spec 7296 3962 7305
spec 7290 1384 7306
= 7084 0
+ 54 7090
+ 54 7083
= 7310 0
= 7090 2124
= 7083 0
= 7310 1271
imp 7313 7314
imp 1270 7315
= 7102 0
+ 54 7102
= 7318 11
imp 7317 7319
imp 1275 7320
all 7321
spec 1281 7090 1282
spec 7322 1057 7323
spec 7316 2124 7324
mp 1268 7325 1340
+ 705 2408
+ 704 2407
= 7328 2123
+ 711 2413
= 7330 2135
+ 715 2416
= 7332 2145
imp 7331 7333
imp 581 7334
+ 722 2422
= 7336 8
+ 726 2425
= 7338 595
imp 7337 7339
imp 581 7340
all 7341
+ 734 2432
= 7343 8
+ 738 2435
= 7345 213
imp 7344 7346
imp 600 7347
all 7348
all 7349
spec 4013 2407 4014
spec 7350 1 7351
spec 7342 2123 7352
spec 7335 0 7353
mp 581 7354 635
+ 337 2406
= 7356 2122
+ 353 2412
= 7358 2134
+ 768 2464
= 7360 2211
imp 7359 7361
imp 581 7362
+ 374 2421
= 7364 8
+ 776 2471
= 7366 595
imp 7365 7367
imp 581 7368
all 7369
+ 396 2431
= 7371 8
+ 785 2479
= 7373 213
imp 7372 7374
imp 600 7375
all 7376
all 7377
spec 1844 2406 1845
spec 7378 1 7379
spec 7370 2122 7380
spec 7363 8 7381
mp 581 7382 635
+ 336 2121
= 7384 2121
+ 352 2133
= 7386 2133
+ 536 2506
= 7388 2257
imp 7387 7389
imp 462 7390
+ 373 2153
= 7392 8
+ 545 2513
= 7394 385
imp 7393 7395
imp 462 7396
all 7397
+ 395 2170
= 7399 8
+ 554 2521
= 7401 213
imp 7400 7402
imp 481 7403
all 7404
all 7405
spec 571 2121 572
spec 7406 54 7407
spec 7398 2121 7408
spec 7391 20 7409
mp 462 7410 530
+ 584 2303
= 7412 2303
imp 3675 7413
imp 581 7414
+ 592 2312
= 7416 595
imp 3681 7417
imp 581 7418
all 7419
+ 603 2321
= 7421 213
imp 3688 7422
imp 600 7423
all 7424
all 7425
spec 620 2120 630
spec 7426 1 7427
spec 7420 2120 7428
spec 7415 96 7429
mp 581 7430 635
mp 3673 7431 3735
mp 7385 7411 7432
mp 7357 7383 7433
mp 7329 7355 7434
= 7083 1854
imp 2854 7436
imp 1853 7437
= 7102 11
imp 3745 7439
imp 914 7440
all 7441
spec 1864 111 1865
spec 7442 705 7443
spec 7438 2408 7444
mp 900 7445 1051
mp 2601 7446 2693
subst 7313 7327 2124 7435 7447
mp 7312 7326 7448
subst 7311 4474 3962 4553 7449
spec 193 7090 255
subst 7308 7309 3962 7450 7451
mp 7286 7307 7452
mp 1511 7453 1911
subst 7144 4282 3962 4445 7454
subst 7144 3962 7135 7285 7455
mp 7141 7142 7456
intro 7457
mp 7101 7139 7458
= 3888 111
imp 7460 83
all 7461
imp 7462 83
= 7110 1977
imp 7464 83
all 7465
imp 7466 83
imp 1976 7467
imp 7463 7468
= 7048 203
imp 7470 83
all 7471
imp 7472 83
= 7054 1988
imp 7474 83
all 7475
imp 7476 83
imp 92 7477
imp 7473 7478
all 7479
s 413
+ 7481 0
= 7482 96
imp 7483 83
all 7484
imp 7485 83
+ 7481 20
+ 7487 0
= 7488 119
imp 7489 83
all 7490
imp 7491 83
imp 92 7492
imp 7486 7493
all 7494
all 7495
spec 128 239 255
spec 7496 20 7497
spec 7480 20 7498
spec 7469 111 7499
mp 229 7500 255
mp 236 7501 255
mp 7097 7459 7502
mp 7089 7091 7503
intro 7504
mp 7081 7082 7505
mp 229 255 7506
mp 231 7080 7507
mp 92 255 7508
intro 7509
mp 254 4629 7510
intro 7511
dne 7512
intro 7513
imp 253 83
imp 247 7515
mp 253 255 255
intro 7517
intro 7518
mp 7516 255 7519
intro 7520
dne 7521
mp 253 7514 7522
intro 7523
mp 247 255 255
intro 7525
intro 7526
mp 7516 255 7527
intro 7528
dne 7529
mp 247 7524 7530
intro 7531
imp 238 83
imp 232 7533
mp 238 255 255
intro 7535
intro 7536
mp 7534 255 7537
intro 7538
dne 7539
mp 238 7532 7540
intro 7541
mp 232 255 255
intro 7543
intro 7544
mp 7534 255 7545
intro 7546
dne 7547
mp 232 7542 7548
intro 7549
intro 7550
intro 7551
gen 7552
gen 7553
gen 7554
gen 7555
gen 7556
intro 7557
* 392 8
+ 7559 203
* 202 8
+ 7561 111
+ 7560 7562
= 7563 0
* 204 0
+ 7565 206
+ 392 202
* 7567 8
+ 7568 5258
= 7569 0
+ 70 206
* 96 8
+ 7572 5258
+ 7572 0
= 7573 7574
refl 7571
law 7576
subst 7575 206 8 255 7577
+ 64 5258
= 7569 7579
refl 7566
law 7581
subst 7580 204 20 255 7582
subst 7570 7571 213 7578 7583
* 0 203
* 0 202
+ 7586 281
+ 7585 7587
= 0 7569
+ 7585 7586
+ 7590 281
* 8 202
* 8 392
+ 7592 7593
+ 7594 0
+ 7593 0
+ 7592 7596
= 7595 7597
* 20 392
+ 7599 8
+ 7600 0
+ 7599 11
= 7601 7602
all 7603
spec 26 7585 255
spec 7604 7586 7605
spec 7598 281 7606
+ 7590 206
+ 7594 5258
= 7609 7595
+ 0 203
= 1996 7611
spec 18 111 255
spec 7612 96 7613
refl 7608
law 7615
subst 7610 206 281 7614 7616
+ 0 5258
= 7569 7618
= 7568 0
* 1949 0
* 2087 8
= 7622 0
+ 210 208
+ 7561 7559
= 7625 0
+ 7585 208
+ 7592 7559
+ 7592 0
= 7628 7629
* 392 0
* 0 392
= 7631 7632
spec 66 202 255
spec 7633 0 7634
refl 7627
law 7636
subst 7630 208 7586 7635 7637
+ 0 7559
= 7625 7639
= 208 7586
spec 66 203 255
spec 7641 0 7642
refl 7624
law 7644
subst 7640 210 7585 7643 7645
subst 7626 7627 7590 7638 7646
* 2087 0
+ 208 7631
= 7648 7649
* 4592 0
+ 7631 59
= 7651 7652
all 7653
spec 80 203 255
spec 7654 202 7655
spec 7650 0 7656
subst 7623 7624 7590 7647 7657
= 7568 64
+ 0 392
= 3843 7660
spec 18 202 255
spec 7661 203 7662
refl 7565
law 7664
subst 7659 204 1949 7663 7665
subst 7620 7621 7590 7658 7666
subst 7619 7565 7590 7667 7582
subst 7570 7608 7591 7617 7668
subst 7570 7591 7588 7607 7669
subst 7589 7566 7588 7670 7582
+ 7586 111
+ 7585 96
+ 7672 7673
+ 7593 203
+ 7592 111
+ 7675 7676
= 7677 0
+ 7585 281
+ 7586 7679
+ 7593 7629
= 7681 7597
* 20 413
+ 7683 11
+ 7683 0
+ 8 7685
= 7684 7686
all 7687
spec 37 7586 255
spec 7688 7585 7689
spec 7682 281 7690
+ 111 7673
+ 7586 7692
+ 203 7676
+ 7593 7694
= 7695 7596
= 7694 0
+ 7585 206
+ 7592 5258
= 7699 7629
refl 7698
law 7701
subst 7700 206 281 7614 7702
+ 203 7629
+ 7592 1996
= 7704 7705
+ 202 11
+ 8 3832
= 7707 7708
all 7709
spec 37 111 255
spec 7710 7585 7711
spec 7706 96 7712
subst 7697 7698 7679 7703 7713
refl 7693
law 7715
subst 7696 7692 7679 7714 7716
+ 7675 0
+ 7593 1996
= 7718 7719
+ 7683 8
+ 7721 0
= 7722 7684
all 7723
spec 26 7586 255
spec 7724 111 7725
spec 7720 7673 7726
subst 7678 7693 7680 7717 7727
subst 7678 7680 7588 7691 7728
+ 7672 211
+ 7675 7562
= 7731 7718
+ 0 111
= 7562 7733
refl 211
law 7735
subst 7734 210 7585 7643 7736
refl 7730
law 7738
subst 7732 211 7673 7737 7739
+ 0 7562
= 7563 7741
= 7560 7611
refl 209
law 7744
subst 7743 208 7586 7635 7745
refl 212
law 7747
subst 7742 209 7672 7746 7748
subst 7564 7730 7674 7740 7749
subst 7564 7674 7588 7729 7750
subst 7564 7588 7566 7671 7751
subst 7564 7566 213 7584 7752
intro 7753
intro 7754
gen 7755
gen 7756
gen 7757
gen 7758
gen 7759
gen 7760
gen 7761
mp 223 7558 7762
intro 7763
+ 326 8
= 0 7765
= 7765 0
spec 6 0 255
= 7765 16
refl 196
law 7770
subst 7769 195 1 971 7771
subst 7767 5 0 7768 7772
subst 7766 196 0 7773 7771
subst 183 0 196 7774 255
intro 7775
gen 7776
gen 7777
gen 7778
mp 201 7764 7779
intro 7780
spec 18 0 255
spec 17 54 7782
s 2
s 932
= 7785 147
refl 7784
law 7787
subst 7786 2 0 1346 7788
addS 0 1
law 7790
subst 6475 7784 147 7789 7791
subst 6629 245 147 7792 6631
subst 677 245 192 7783 7793
gen 7794
mp 194 7781 7795
intro 7796
= 267 28
refl 313
law 7799
subst 7798 20 0 255 7800
+ 0 96
= 206 7802
refl 184
law 7804
subst 7803 96 8 255 7805
subst 5734 313 11 7801 7806
intro 7807
intro 7808
gen 7809
gen 7810
gen 7811
gen 7812
mp 191 7797 7813
intro 7814
imp 158 83
spec 176 0 255
spec 175 8 7817
mp 7816 7818 255
mp 166 255 7819
intro 7820
dne 7821
intro 7822
gen 7823
gen 7824
mp 181 7815 7825
intro 7826
imp 2022 83
spec 169 0 255
spec 168 8 7829
imp 105 83
= 11 96
imp 7832 83
all 7833
imp 7834 83
imp 7831 7835
spec 160 8 255
spec 7836 0 7837
mp 154 7838 255
mp 158 7830 7839
spec 2014 0 2015
subst 2022 0 8 255 2024
mp 88 7841 7842
mp 92 255 7843
intro 7844
mp 7828 7840 7845
intro 7846
gen 7847
gen 7848
mp 177 7827 7849
intro 7850
+ 2102 0
= 7852 20
imp 7853 83
all 7854
imp 7855 83
spec 152 0 255
mp 146 7857 255
spec 242 0 255
+ 239 8
= 7860 0
= 0 96
= 0 117
refl 119
law 7864
subst 7863 119 20 255 7865
refl 20
law 7867
subst 7862 20 119 7866 7868
= 7860 112
refl 8
law 7871
subst 252 8 147 255 7872
+ 54 7802
+ 96 147
+ 111 9
= 0 7876
= 7876 0
+ 96 192
+ 111 1055
= 7880 0
+ 54 97
+ 54 1977
= 7883 192
= 112 7733
spec 18 96 255
spec 7885 0 7886
refl 7882
law 7888
subst 7884 97 7802 7887 7889
+ 111 192
+ 54 112
= 7891 7892
+ 203 11
+ 8 1996
= 7894 7895
all 7896
spec 37 96 255
spec 7897 54 7898
spec 7893 0 7899
subst 7881 7882 7874 7890 7900
= 7876 112
refl 7875
law 7903
subst 7902 147 192 7794 7904
subst 7878 7879 7874 7901 7905
subst 7877 7875 7874 7906 7904
+ 1247 0
+ 2698 8
= 7909 0
+ 2698 0
= 7911 7892
+ 1055 0
+ 54 11
= 7913 7914
all 7915
spec 26 54 255
spec 7916 96 7917
spec 7912 0 7918
subst 7910 7882 7874 7890 7919
= 7860 16
spec 7885 54 7886
= 0 4855
= 4855 0
s 2879
s 2644
= 7926 147
refl 7925
law 7928
subst 7927 2879 96 2881 7929
addS 96 1
law 7931
subst 7924 7925 2102 7930 7932
refl 4642
law 7934
subst 7923 4642 2102 7933 7935
subst 2382 4642 1247 7922 7936
refl 7852
law 7938
subst 7921 2102 1247 7937 7939
subst 7861 7908 7874 7920 7940
subst 7861 7874 7875 7907 7941
subst 7870 147 8 7873 7942
subst 7861 119 20 7869 7943
mp 7853 7859 7944
intro 7945
mp 244 255 7946
intro 7947
gen 7948
mp 150 7858 7949
intro 7950
dne 7951
mp 7856 255 7952
intro 7953
= 96 97
subst 2022 0 1 255 2024
= 0 2879
refl 1014
law 7958
subst 7957 1014 20 1016 7959
subst 7955 1 0 7956 7960
subst 904 28 8 255 7961
mp 40 255 7962
intro 7963
dne 7964
mp 7856 255 7965
intro 7966
mp 146 7954 7967
intro 7968
dne 7969
mp 7856 255 7970
intro 7971
gen 7972
mp 91 255 7973
intro 7974
dne 7975
intro 7976
intro 7977
gen 7978
gen 7979
mp 170 7851 7980
intro 7981
= 11 130
imp 7983 83
all 7984
imp 7985 83
imp 178 7986
all 7987
imp 160 7988
all 7989
imp 86 83
= 11 1
imp 7992 83
all 7993
imp 7994 83
imp 7991 7995
all 7996
ind 160
spec 86 0 255
mp 86 255 7999
intro 8000
dne 8001
intro 8002
gen 8003
mp 7997 7998 8004
= 28 2102
imp 8006 83
all 8007
imp 8008 83
= 11 239
imp 8010 83
all 8011
imp 8012 83
spec 137 0 255
spec 136 20 8014
= 11 111
imp 8016 83
all 8017
imp 8018 83
imp 6643 8019
spec 8020 0 255
= 240 8
imp 8022 83
all 8023
imp 8024 83
= 240 9
imp 8026 83
all 8027
imp 8028 83
imp 1976 8029
spec 137 20 255
spec 8030 0 8031
mp 105 8032 255
subst 8025 147 8 7873 8033
mp 7856 255 8034
intro 8035
mp 7831 8021 8036
mp 7835 8015 8037
subst 8013 147 8 7873 8038
mp 8009 255 8039
intro 8040
gen 8041
mp 150 7858 8042
intro 8043
dne 8044
mp 7986 255 8045
intro 8046
= 11 2102
imp 8048 83
all 8049
imp 8050 83
spec 86 9 255
subst 8051 1 0 7956 8052
mp 7986 255 8053
intro 8054
mp 146 8047 8055
intro 8056
dne 8057
intro 8058
gen 8059
intro 8060
gen 8061
mp 7990 8005 8062
mp 161 7982 8063
intro 8064
= 147 1
imp 8066 83
= 9 147
imp 8068 83
all 8069
imp 8070 83
imp 8067 8071
imp 152 8072
all 8073
imp 1900 83
= 1 147
imp 8076 83
all 8077
imp 8078 83
imp 8075 8079
ind 152
mp 1900 255 1906
intro 8082
dne 8083
intro 8084
mp 8080 8081 8085
= 147 147
spec 8069 0 255
refl 147
law 8089
mp 8087 8088 8090
intro 8091
intro 8092
intro 8093
gen 8094
mp 8074 8086 8095
mp 153 8065 8096
intro 8097
nz 0
law 8099
+ 8 147
= 8101 932
+ 0 9
= 8103 2
= 9 1
imp 8104 8105
+ 0 130
= 8107 16
= 130 8
imp 8108 8109
all 8110
spec 49 147 255
spec 8111 1 8112
spec 8106 8 8113
+ 20 9
= 8115 0
+ 130 8
= 8117 0
= 0 1014
refl 932
law 8120
subst 8119 932 8 934 8121
subst 8118 8 932 8122 255
+ 54 16
= 0 8117
+ 1276 8
= 8126 0
+ 54 21
= 8128 192
= 28 45
spec 18 8 255
spec 8130 0 8131
refl 7914
law 8133
subst 8129 11 16 8132 8134
+ 1276 0
+ 54 28
= 8136 8137
spec 7916 8 7917
spec 8138 0 8139
subst 8127 7914 8124 8135 8140
= 8117 16
spec 8130 54 8131
= 0 4630
s 1014
= 8145 147
refl 7785
law 8147
subst 8146 932 8 934 8148
addS 8 1
law 8150
subst 4975 7785 9 8149 8151
refl 230
law 8153
subst 8144 230 9 8152 8154
subst 683 230 1055 8143 8155
refl 10
law 8157
subst 8142 9 1055 8156 8158
subst 8118 7913 8124 8141 8159
subst 8125 10 8124 8160 8158
+ 8 192
+ 20 1055
= 8163 0
+ 20 192
= 8165 8137
+ 96 11
+ 8 97
= 8167 8168
all 8169
spec 37 8 255
spec 8170 54 8171
spec 8166 0 8172
subst 8164 7914 8124 8135 8173
= 8115 28
refl 8101
law 8176
subst 8175 147 192 7794 8177
subst 8116 8162 8124 8174 8178
subst 8116 8124 10 8161 8179
subst 8116 10 932 8123 8180
mp 8102 8114 8181
mp 8066 8100 8182
mp 83 255 8183
intro 8184
gen 8185
mp 141 255 8186
intro 8187
dne 8188
intro 8189
gen 8190
mp 144 8098 8191
intro 8192
= 7852 130
imp 8194 83
all 8195
imp 8196 83
spec 8195 0 255
+ 2102 8
= 8199 147
= 0 119
refl 28
law 8202
subst 8201 28 8 255 8203
subst 252 8 28 8204 7872
= 8199 0
+ 54 45
s 28
s 119
= 0 8209
= 8209 0
+ 45 54
+ 8 96
+ 8213 54
= 8214 0
+ 0 1276
= 8162 7914
spec 37 0 255
spec 36 54 8218
spec 8217 20 8219
+ 0 4630
+ 8 4642
= 8222 11
= 97 7802
spec 18 20 255
spec 8224 54 8225
refl 8221
law 8227
subst 8223 4630 1276 8226 8228
+ 8213 0
= 8230 8168
spec 26 0 255
spec 25 20 8232
spec 8231 54 8233
subst 8215 8221 8216 8229 8234
subst 8215 8216 8207 8220 8235
s 45
= 0 8214
+ 45 1
s 8239
+ 8213 1
s 8241
= 8242 147
add0 45
law 8244
refl 8240
law 8246
subst 8243 8239 45 8245 8247
addS 45 1
law 8249
subst 8215 8240 8237 8248 8250
refl 8212
law 8252
subst 8238 8212 8237 8251 8253
= 8209 147
spec 8224 0 8225
refl 8208
law 8257
subst 8255 28 45 8256 8258
subst 8211 8237 8212 8254 8259
subst 8211 8212 8207 8236 8260
subst 8210 8208 8207 8261 8258
+ 1247 8
= 8263 0
+ 54 119
= 8265 192
refl 8137
law 8267
subst 8266 28 45 8256 8268
= 7908 7882
spec 7916 20 7917
spec 8270 0 8271
subst 8264 8137 8207 8269 8272
= 8199 16
= 2102 0
= 0 4642
= 4642 0
= 7925 147
refl 8145
law 8279
subst 8278 1014 20 1016 8280
addS 20 1
law 8282
subst 8277 8145 130 8281 8283
refl 4630
law 8285
subst 8276 4630 130 8284 8286
subst 8275 4630 1276 8226 8287
refl 131
law 8289
subst 8274 130 1276 8288 8290
subst 8206 8136 8207 8273 8291
subst 8206 8207 8208 8262 8292
subst 8200 28 8 8205 8293
mp 132 8198 8294
intro 8295
mp 8197 255 8296
intro 8297
gen 8298
mp 91 255 8299
intro 8300
dne 8301
intro 8302
gen 8303
gen 8304
mp 138 8193 8305
intro 8306
= 3777 117
imp 8308 83
all 8309
imp 8310 83
= 3782 298
imp 8312 83
all 8313
imp 8314 83
+ 298 11
= 8316 117
spec 8313 11 255
+ 2070 21
= 8319 7802
= 0 203
= 0 3750
refl 1988
law 8323
subst 8322 1988 111 255 8324
refl 111
law 8326
subst 8321 111 1988 8325 8327
= 8319 4604
= 0 1977
refl 97
law 8331
subst 8330 97 20 255 8332
subst 7862 20 97 8333 7868
= 8319 0
+ 8 7083
+ 0 8336
+ 1988 97
+ 3750 1977
= 0 8339
= 8339 0
+ 8 203
+ 8342 7802
+ 20 202
+ 8 111
+ 8344 8345
= 8346 0
+ 0 7083
+ 8 8348
spec 8170 0 8171
spec 35 7083 8350
+ 203 7802
+ 8 8352
+ 202 8345
+ 20 8354
= 8355 28
= 8354 0
+ 0 298
+ 8 2070
= 8359 11
+ 0 202
= 3832 8361
spec 18 203 255
spec 8362 96 8363
refl 8358
law 8365
subst 8360 298 7083 8364 8366
+ 392 11
+ 8 3843
= 8368 8369
all 8370
spec 37 203 255
spec 8371 0 8372
spec 7709 96 8373
subst 8357 8358 8348 8367 8374
refl 8353
law 8376
subst 8356 8352 8348 8375 8377
+ 8344 0
+ 20 3832
= 8379 8380
+ 119 0
= 8382 8167
all 8383
spec 26 8 255
spec 8384 203 8385
spec 8381 7802 8386
subst 8347 8353 8349 8378 8387
subst 8347 8349 8337 8351 8388
+ 8342 97
+ 8344 1977
= 8391 8379
refl 8390
law 8393
subst 8392 97 7802 7887 8394
+ 0 1977
= 8339 8396
spec 8362 8 8363
refl 8338
law 8399
subst 8397 1988 8342 8398 8400
subst 8341 8390 8343 8395 8401
subst 8341 8343 8337 8389 8402
subst 8340 8338 8337 8403 8400
+ 7083 16
+ 7102 313
= 8406 0
+ 0 8342
+ 96 8408
+ 8 8344
+ 111 8410
= 8411 0
+ 96 8342
+ 0 8413
+ 111 8344
+ 8 8415
= 8416 11
+ 111 28
+ 20 112
= 8418 8419
spec 7897 8 7898
spec 8420 203 8421
refl 8414
law 8423
subst 8417 8413 8336 8422 8424
+ 111 11
+ 8 112
= 8426 8427
spec 7897 0 7898
spec 8428 8342 8429
subst 8412 8414 8337 8425 8430
+ 203 16
+ 96 8432
+ 202 313
+ 111 8434
= 8435 112
= 8434 0
+ 0 1988
+ 8 3750
= 8439 11
refl 8438
law 8441
subst 8440 1988 8342 8398 8442
spec 7709 8 8373
subst 8437 8438 8408 8443 8444
refl 8433
law 8446
subst 8436 8432 8408 8445 8447
+ 7102 0
+ 111 3832
= 8449 8450
+ 1988 0
= 8452 7894
all 8453
spec 26 96 255
spec 8454 203 8455
spec 8451 16 8456
subst 8407 8433 8409 8448 8457
subst 8407 8409 8337 8431 8458
+ 7083 11
+ 7102 21
= 8461 8449
refl 8460
law 8463
subst 8462 11 16 8132 8464
+ 0 21
= 8319 8466
refl 8316
law 8468
subst 8467 298 7083 8364 8469
subst 8335 8460 8405 8465 8470
subst 8335 8405 8337 8459 8471
subst 8335 8337 8338 8404 8472
subst 8329 97 20 8334 8473
subst 8320 1988 111 8328 8474
mp 8317 8318 8475
intro 8476
mp 8315 255 8477
intro 8478
gen 8479
mp 100 255 8480
intro 8481
dne 8482
mp 8311 255 8483
intro 8484
gen 8485
mp 115 255 8486
intro 8487
dne 8488
intro 8489
intro 8490
gen 8491
gen 8492
gen 8493
gen 8494
mp 129 8307 8495
intro 8496
= 112 20
imp 8498 83
all 8499
imp 8500 83
= 8426 20
spec 1998 11 255
+ 203 21
= 8504 0
= 8504 16
= 0 111
= 0 1859
refl 1977
law 8509
subst 8508 1977 96 255 8510
refl 96
law 8512
subst 8507 96 1977 8511 8513
+ 0 8345
+ 1977 0
+ 1859 8
= 0 8517
= 8517 0
+ 8345 0
+ 20 203
+ 8521 8
= 8522 0
+ 8 7733
spec 35 111 8350
+ 20 1988
= 8526 28
spec 7612 0 7613
refl 8427
law 8529
subst 8527 112 7733 8528 8530
+ 8521 0
+ 20 1996
= 8532 8533
spec 8384 111 8385
spec 8534 0 8535
subst 8523 8427 8524 8531 8536
subst 8523 8524 8515 8525 8537
= 8517 16
spec 7612 8 7613
refl 8516
law 8541
subst 8539 1977 8345 8540 8542
subst 8519 8520 8515 8538 8543
subst 8518 8516 8515 8544 8542
+ 111 16
+ 203 313
= 8547 0
+ 8 1859
= 8549 11
refl 8396
law 8551
subst 8550 1977 8345 8540 8552
spec 7710 0 7711
spec 7896 8 8554
subst 8548 8396 8515 8553 8555
= 8504 1996
refl 8426
law 8558
subst 8557 11 16 8132 8559
subst 8505 8546 8515 8556 8560
subst 8505 8515 8516 8545 8561
subst 8506 1977 96 8514 8562
subst 8505 97 20 8334 8563
mp 8502 8503 8564
intro 8565
mp 2000 255 8566
intro 8567
gen 8568
mp 100 255 8569
intro 8570
dne 8571
mp 8501 255 8572
intro 8573
gen 8574
mp 100 255 8575
intro 8576
dne 8577
intro 8578
intro 8579
gen 8580
gen 8581
gen 8582
mp 110 8497 8583
intro 8584
= 932 0
spec 90 1 255
= 1014 0
subst 8588 8 0 255 934
mp 8586 8587 8589
intro 8590
intro 8591
gen 8592
gen 8593
mp 95 8585 8594
intro 8595
spec 84 0 255
mp 6 8597 7768
intro 8598
gen 8599
mp 87 8596 8600
intro 8601
* 184 8
= 8603 0
* 0 21
* 8 184
= 8606 0
* 0 20
+ 8608 64
* 8 96
* 8 20
+ 8610 8611
= 8612 0
+ 70 64
+ 7572 8611
= 8615 7574
spec 66 0 255
spec 65 8 8617
refl 8614
law 8619
subst 8616 64 59 8618 8620
+ 0 8611
= 8612 8622
spec 65 20 8617
refl 8609
law 8625
subst 8623 8608 70 8624 8626
subst 8613 8614 77 8621 8627
* 8 97
+ 8610 59
= 8629 8630
spec 74 0 255
spec 73 20 8632
spec 8631 8 8633
subst 8607 8609 77 8628 8634
* 184 0
* 0 184
= 8636 8637
spec 66 21 255
spec 8638 0 8639
subst 8604 8605 77 8635 8640
gen 8641
gen 8642
gen 8643
mp 81 8602 8644
intro 8645
* 20 8101
* 20 147
+ 69 8648
= 8647 8649
imp 72 8650
all 8651
* 8 2
* 8 1
+ 59 8654
= 8653 8655
ind 72
* 20 932
= 8658 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8662 8663
* 20 1
= 0 8665
mul0 8
law 8667
refl 8654
law 8669
subst 8666 8654 1 8668 8670
refl 8661
law 8672
subst 8664 1 8654 8671 8673
= 0 8662
add0 59
law 8676
subst 8675 8661 59 8677 8673
subst 8660 8661 8655 8674 8678
= 8658 70
refl 8653
law 8681
subst 8680 2 0 1346 8682
subst 8659 59 8655 8679 8683
mp 8656 8657 8684
* 96 8115
= 8686 0
* 20 12
s 21
* 96 8689
= 8690 0
+ 68 20
* 96 21
+ 8693 96
= 8694 0
+ 71 20
* 96 20
+ 8697 7572
+ 8698 96
= 8699 0
+ 70 20
+ 69 8701
+ 7572 96
+ 8697 8703
+ 8697 0
= 8704 8705
* 96 9
= 0 8707
mulS 20 0
law 8709
refl 8648
law 8711
subst 8708 8648 8701 8710 8712
refl 8702
law 8714
subst 8706 8701 8648 8713 8715
+ 8698 0
+ 8697 7574
= 8717 8718
* 111 96
+ 8720 8
+ 8721 0
+ 8720 11
= 8722 8723
all 8724
spec 26 69 255
spec 8725 70 8726
spec 8719 20 8727
subst 8700 8702 8649 8716 8728
= 8694 7802
refl 8692
law 8731
subst 8730 68 71 255 8732
subst 8695 8696 8649 8729 8733
mulS 20 11
law 8735
subst 8691 8692 8649 8734 8736
* 96 0
= 8686 8738
addS 8 0
law 8740
refl 8647
law 8742
subst 8739 8101 12 8741 8743
subst 8687 8688 8649 8737 8744
intro 8745
gen 8746
mp 8652 8685 8747
gen 8748
gen 8749
mp 75 8646 8750
intro 8751
* 8 147
* 147 8
= 8753 8754
imp 65 8755
all 8756
* 0 1
= 8758 51
ind 65
= 8654 0
= 0 340
refl 51
law 8763
subst 8762 51 1 993 8764
mul0 0
law 8766
subst 8761 1 51 8765 8767
mp 8759 8760 8768
* 20 9
= 8770 0
+ 59 8
+ 69 20
= 8773 0
+ 64 8
* 9 20
= 0 8776
spec 62 0 255
spec 61 8 8778
refl 8754
law 8780
subst 8777 8754 8775 8779 8781
= 8773 45
refl 8772
law 8784
subst 8783 59 64 255 8785
subst 8774 8775 8754 8782 8786
mulS 8 0
law 8788
subst 8771 8772 8754 8787 8789
intro 8790
gen 8791
mp 8757 8769 8792
gen 8793
mp 67 8752 8794
intro 8795
* 9 147
+ 8753 147
= 8797 8798
imp 61 8799
all 8800
* 147 1
+ 8758 1
= 8802 8803
ind 61
* 9 1
= 8806 0
+ 8654 1
= 0 8808
add0 8758
law 8810
refl 8803
law 8812
subst 8809 8803 8758 8811 8813
= 0 8654
refl 8758
law 8816
subst 8815 8758 1 8767 8817
subst 1515 8758 8803 8814 8818
mul0 147
law 8820
subst 8807 1 8803 8819 8821
mp 8804 8805 8822
* 130 9
= 8824 0
+ 58 9
* 130 8
+ 8827 130
= 8828 0
+ 60 9
+ 69 8
+ 8831 130
= 8832 0
+ 60 8
s 8834
+ 8831 20
s 8836
= 8837 0
+ 8772 0
s 8839
+ 8773 8
s 8841
= 8842 0
+ 8772 147
+ 8773 9
= 8845 8103
= 0 8770
refl 8753
law 8848
subst 8847 8753 8772 8789 8849
refl 8844
law 8851
subst 8846 8772 8753 8850 8852
= 0 8845
addS 8772 0
law 8855
subst 8854 8844 8840 8856 8852
subst 8843 8844 8798 8853 8857
= 8837 147
+ 8831 0
+ 8663 8
= 8860 8861
+ 8697 8
+ 8863 0
+ 8705 8
= 8864 8865
all 8866
spec 32 59 255
spec 8867 0 8868
spec 8862 8 8869
refl 8835
law 8871
subst 8859 8834 8839 8870 8872
subst 8838 8840 8798 8858 8873
addS 60 8
law 8875
subst 8833 8835 8798 8874 8876
= 8828 8107
refl 8826
law 8879
subst 8878 58 60 255 8880
subst 8829 8830 8798 8877 8881
mulS 9 0
law 8883
subst 8825 8826 8798 8882 8884
intro 8885
gen 8886
mp 8801 8823 8887
gen 8888
mp 63 8796 8889
intro 8890
* 54 147
= 8892 147
imp 56 8893
all 8894
* 54 1
= 8896 1
ind 56
mul0 54
law 8899
mp 8897 8898 8900
* 54 9
= 8902 0
+ 324 54
= 8904 0
s 2345
+ 324 1
s 8907
= 8908 0
s 55
s 324
= 8911 147
refl 8910
law 8913
subst 8912 55 0 255 8914
= 8908 147
add0 55
law 8917
refl 8906
law 8919
subst 8916 2345 55 8918 8920
subst 8909 8910 147 8915 8921
addS 55 1
law 8923
subst 8905 8906 147 8922 8924
mulS 54 0
law 8926
subst 8903 2347 147 8925 8927
intro 8928
gen 8929
mp 8895 8901 8930
mp 57 8891 8931
intro 8932
* 1 147
= 8934 1
imp 52 8935
all 8936
* 1 1
= 8938 1
ind 52
mul0 1
law 8941
mp 8939 8940 8942
* 1 9
= 8944 0
+ 340 1
= 8946 0
add0 51
law 8948
subst 8947 51 1 255 8949
mulS 1 0
law 8951
subst 8945 637 1 8950 8952
intro 8953
gen 8954
mp 8937 8943 8955
mp 53 8933 8956
intro 8957
= 97 28
= 96 20
imp 8959 8960
= 112 11
imp 8962 914
all 8963
spec 43 20 255
spec 8964 8 8965
spec 8961 0 8966
= 8213 0
spec 17 8 7782
subst 8968 16 11 8969 255
subst 1784 45 11 8970 8256
mp 39 8967 8971
intro 8972
gen 8973
gen 8974
gen 8975
mp 50 8958 8976
intro 8977
+ 20 147
= 8979 8101
imp 8980 40
imp 41 8981
all 8982
= 932 2
imp 8984 88
ind 41
subst 8588 2 0 1346 255
subst 183 932 0 8987 8122
intro 8988
mp 8985 8986 8989
= 8208 12
inj 28 11
law 8992
+ 96 9
= 8994 0
subst 8995 8101 12 8741 255
= 0 8994
addS 20 0
law 8998
refl 8979
law 9000
subst 8997 8979 8208 8999 9001
subst 8211 8979 12 8996 9002
mp 8991 8993 9003
mp 39 255 9004
intro 9005
intro 9006
gen 9007
mp 8983 8990 9008
gen 9009
gen 9010
mp 44 8978 9011
intro 9012
+ 96 21
= 9014 0
+ 184 8
= 9016 0
+ 313 0
+ 20 97
= 1918 9019
spec 8384 20 8385
spec 9020 0 9021
= 9016 16
spec 8224 8 8225
refl 22
law 9025
subst 9023 21 313 9024 9026
subst 9017 9018 34 9022 9027
= 0 9016
+ 184 0
+ 96 28
= 9030 9031
= 8516 8426
all 9033
spec 26 20 255
spec 9034 8 9035
spec 9032 0 9036
subst 9029 22 23 9037 9026
subst 9015 22 34 9028 9038
gen 9039
gen 9040
gen 9041
mp 38 9013 9042
intro 9043
+ 20 16
= 0 259
spec 9034 0 9035
spec 8383 8 9047
refl 29
law 9049
subst 9046 29 9045 9048 9050
= 9014 97
refl 23
law 9053
subst 9052 11 16 8132 9054
subst 9015 9045 29 9051 9055
subst 9017 23 29 9056 9037
gen 9057
gen 9058
gen 9059
mp 33 9044 9060
intro 9061
+ 21 147
+ 20 8101
= 9063 9064
imp 24 9065
all 9066
+ 11 1
+ 8 2
= 9068 9069
ind 24
+ 21 1
= 9072 0
= 21 28
= 0 932
refl 2
law 9076
subst 9075 2 0 1346 9077
refl 11
law 9079
subst 9074 0 2 9078 9080
add0 11
law 9082
subst 9073 11 9069 9081 9083
mp 9070 9071 9084
+ 184 9
= 9086 0
s 22
s 9016
= 9089 0
s 23
s 9014
= 9092 0
+ 20 12
+ 96 8689
= 9095 97
= 0 8115
subst 9097 8101 12 8741 8177
refl 9094
law 9099
subst 9096 12 8101 9098 9100
= 0 9095
addS 20 11
law 9103
subst 9102 9094 9091 9104 9100
subst 9093 9094 9064 9101 9105
= 9089 147
refl 9088
law 9108
subst 9107 22 23 255 9109
subst 9090 9091 9064 9106 9110
addS 21 0
law 9112
subst 9087 9088 9064 9111 9113
intro 9114
gen 9115
mp 9067 9085 9116
gen 9117
gen 9118
mp 27 9062 9119
intro 9120
+ 147 8
= 8101 9122
imp 17 9123
all 9124
= 2 5
ind 17
= 0 926
refl 5
law 9129
subst 9128 5 0 7768 9130
subst 8586 0 5 9131 1346
mp 9126 9127 9132
= 8689 0
s 16
+ 9 20
= 0 9136
spec 14 0 255
spec 13 8 9138
refl 9122
law 9140
subst 9137 9122 9135 9139 9141
= 8689 147
refl 12
law 9144
subst 9143 11 16 255 9145
subst 9134 9135 9122 9142 9146
subst 8116 12 9122 9147 8741
intro 9148
gen 9149
mp 9125 9133 9150
gen 9151
mp 19 9121 9152
intro 9153
+ 9 147
s 8101
= 9155 9156
imp 13 9157
all 9158
+ 147 1
= 9160 7784
ind 13
+ 9 1
= 9163 0
subst 8068 0 2 9078 8090
add0 147
law 9166
subst 9164 147 7784 9165 9167
mp 9161 9162 9168
+ 130 9
= 9170 0
s 10
s 8117
= 9173 0
s 12
s 8689
= 9176 147
refl 9175
law 9178
subst 9177 12 8101 9098 9179
= 9173 147
refl 9172
law 9182
subst 9181 10 12 255 9183
subst 9174 9175 9156 9180 9184
addS 9 0
law 9186
subst 9171 9172 9156 9185 9187
intro 9188
gen 9189
mp 9159 9169 9190
gen 9191
mp 15 9154 9192
intro 9193
+ 1 147
= 9195 147
imp 6 9196
all 9197
ind 6
mp 581 9199 940
+ 1 9
= 9201 0
s 5
s 926
= 9204 147
refl 9203
law 9206
subst 9205 5 0 255 9207
addS 1 0
law 9209
subst 9202 9203 147 9208 9210
intro 9211
gen 9212
mp 9198 9200 9213
mp 7 9194 9214
intro 9215
gen 1346
mp 4 9216 9217"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 7
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 7 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → ((n3 + (Nat.succ 0)) = n2)) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → (n3 = n2)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((n4 + (Nat.succ 0)) = n2)) → ((((∀ n5 : Nat, (((n2 + n5) = n1) → False)) → False) → (n4 = n2)) → False)) → False) → (((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → ((n3 + (Nat.succ 0)) = n2)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (n3 = n2))) → ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → ((n4 + (Nat.succ 0)) = n2)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n1)) → (n4 = n2))) → ((∃ n5 : Nat, ((n0 + n5) = n1)) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
