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
s 0
v n0
+ 1 2
= 3 1
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 2 10
v n1
s 12
= 11 13
imp 8 14
= 3 0
imp 16 5
all 17
imp 18 5
= 2 13
imp 19 20
imp 21 5
imp 15 22
imp 23 5
= 2 12
imp 24 25
all 26
all 27"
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
= 131 130
imp 228 83
all 229
imp 230 83
+ 0 54
= 232 9
imp 231 233
= 131 20
imp 235 83
all 236
imp 237 83
= 0 9
imp 238 239
hyp
spec 173 0 241
spec 172 8 242
s 96
+ 244 0
= 245 8
imp 246 83
all 247
imp 248 83
imp 249 83
= 11 96
imp 251 83
all 252
imp 253 83
imp 250 254
spec 226 8 241
spec 255 0 256
+ 130 8
s 258
+ 259 0
= 260 258
imp 261 83
all 262
imp 263 83
spec 143 10 241
+ 8 54
+ 266 130
+ 267 0
= 268 258
imp 269 83
all 270
imp 271 83
= 260 267
imp 273 83
all 274
imp 275 83
+ 244 20
s 277
+ 278 0
+ 20 54
+ 280 244
= 279 281
imp 282 83
all 283
imp 284 83
+ 281 0
= 286 8
imp 287 83
all 288
imp 289 83
= 279 8
imp 291 83
all 292
imp 293 83
imp 290 294
imp 285 295
s 111
+ 297 96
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
+ 232 9
s 10
spec 109 313 241
spec 311 312 314
spec 296 10 315
+ 313 1
= 317 312
spec 274 1 241
+ 259 1
= 320 0
* 54 8
s 54
+ 322 323
+ 55 324
= 0 267
= 267 0
* 1 8
+ 328 54
+ 55 329
+ 322 54
+ 51 331
+ 330 332
+ 329 331
= 334 324
+ 54 1
= 336 54
+ 195 54
* 54 20
+ 339 54
+ 338 340
+ 339 323
= 341 342
+ 55 338
+ 51 340
+ 344 345
+ 55 342
= 346 347
imp 343 348
imp 337 349
* 1 96
+ 351 54
* 54 96
+ 353 54
+ 352 354
= 355 8
+ 55 352
+ 51 354
+ 357 358
+ 55 8
= 359 360
imp 356 361
imp 337 362
all 363
= 336 20
* 1 111
+ 366 54
* 54 111
+ 368 54
+ 367 369
= 370 8
+ 55 367
+ 51 369
+ 372 373
= 374 213
imp 371 375
imp 365 376
all 377
all 378
* 1 203
+ 380 54
+ 381 96
= 382 8
+ 55 381
+ 51 96
+ 384 385
= 386 213
imp 383 387
imp 365 388
all 389
all 390
all 391
+ 55 111
+ 393 385
= 394 213
imp 207 395
imp 365 396
all 397
all 398
all 399
all 400
+ 54 203
= 402 20
+ 393 211
= 404 213
imp 207 405
imp 403 406
all 407
all 408
all 409
all 410
all 411
spec 222 54 241
spec 412 1 413
spec 401 329 414
spec 392 331 415
spec 379 54 416
spec 364 324 417
spec 350 0 418
spec 3 54 241
mp 337 419 420
+ 54 54
= 422 323
+ 1 54
= 424 54
+ 51 54
+ 55 54
+ 426 427
+ 55 323
= 428 429
imp 423 430
imp 425 431
= 422 8
= 428 360
imp 433 434
imp 425 435
all 436
= 424 20
= 428 213
imp 433 439
imp 438 440
all 441
all 442
+ 54 96
= 444 8
+ 55 96
+ 426 446
= 447 213
imp 445 448
imp 438 449
all 450
all 451
all 452
+ 51 111
+ 454 446
= 455 213
imp 207 456
imp 438 457
all 458
all 459
all 460
all 461
+ 1 203
= 463 20
+ 454 211
= 465 213
imp 207 466
imp 464 467
all 468
all 469
all 470
all 471
all 472
spec 222 1 241
spec 473 54 474
spec 462 54 475
spec 453 54 476
spec 443 54 477
spec 437 323 478
spec 432 8 479
spec 6 54 241
mp 425 480 481
= 422 0
s 336
= 484 147
refl 484
law 486
subst 485 336 54 420 487
addS 54 1
law 489
subst 483 484 323 488 490
mp 423 482 491
mp 335 421 492
= 9 332
= 232 330
+ 322 338
= 266 496
= 130 0
+ 496 0
= 267 499
imp 498 500
imp 497 501
= 280 8
= 244 0
= 281 11
imp 504 505
imp 503 506
all 507
+ 96 54
= 509 8
+ 509 20
= 511 11
imp 183 512
imp 510 513
all 514
all 515
spec 190 232 241
spec 516 9 517
spec 508 330 518
spec 502 332 519
= 266 0
+ 328 1
+ 55 522
+ 51 329
+ 523 524
+ 522 329
= 526 329
+ 195 1
+ 528 338
= 529 338
+ 55 528
+ 51 338
+ 531 532
= 533 344
imp 530 534
imp 337 535
+ 351 1
+ 537 352
= 538 8
+ 55 537
+ 51 352
+ 540 541
= 542 360
imp 539 543
imp 337 544
all 545
+ 366 1
+ 547 367
= 548 8
+ 55 547
+ 51 367
+ 550 551
= 552 213
imp 549 553
imp 365 554
all 555
all 556
+ 380 1
+ 558 96
= 559 8
+ 55 558
+ 561 385
= 562 213
imp 560 563
imp 365 564
all 565
all 566
all 567
spec 401 522 414
spec 568 329 569
spec 557 54 570
spec 546 329 571
spec 536 0 572
mp 337 573 420
+ 1 1
= 575 1
+ 51 1
+ 577 426
= 578 426
imp 425 579
imp 576 580
= 424 8
+ 51 8
= 578 583
imp 582 584
imp 576 585
all 586
= 575 20
= 578 213
imp 582 589
imp 588 590
all 591
all 592
+ 1 96
= 594 8
+ 577 385
= 596 213
imp 595 597
imp 588 598
all 599
all 600
all 601
+ 454 385
= 603 213
imp 207 604
imp 588 605
all 606
all 607
all 608
all 609
spec 473 1 474
spec 610 1 611
spec 602 54 612
spec 593 1 613
spec 587 54 614
spec 581 8 615
spec 3 1 241
mp 576 616 617
mp 425 618 481
mp 527 574 619
= 54 524
= 0 523
+ 322 528
= 8 623
= 54 0
+ 623 0
= 266 626
imp 625 627
imp 624 628
= 280 11
imp 625 630
imp 40 631
all 632
spec 190 0 241
spec 189 54 634
spec 633 523 635
spec 629 524 636
= 0 623
= 623 0
add0 0
law 640
+ 0 522
+ 8 528
= 643 11
= 528 0
add0 1
law 646
= 528 2
spec 52 8 241
refl 522
law 650
subst 648 328 1 649 651
subst 645 575 1 647 652
refl 642
law 654
subst 644 522 1 653 655
+ 0 528
= 623 657
spec 56 0 241
refl 523
law 660
subst 658 55 0 659 661
subst 639 642 2 656 662
subst 639 2 0 641 663
subst 638 523 0 664 661
mp 622 637 665
= 54 329
+ 328 0
= 54 668
imp 625 669
spec 200 0 241
spec 199 54 671
spec 670 329 672
= 54 54
= 54 196
imp 625 675
+ 351 0
= 8 677
imp 88 678
all 679
spec 200 8 241
spec 680 54 681
spec 676 54 682
refl 54
law 684
mp 674 683 685
mp 667 673 686
mp 621 666 687
subst 521 525 330 620 688
mp 495 520 689
+ 54 8
+ 54 20
= 692 0
+ 322 1
+ 51 694
+ 524 695
+ 329 694
= 697 331
+ 339 1
+ 338 699
= 700 340
+ 51 699
+ 532 702
= 703 345
imp 701 704
imp 576 705
+ 353 1
+ 352 707
= 708 8
+ 51 707
+ 541 710
= 711 583
imp 709 712
imp 576 713
all 714
+ 368 1
+ 367 716
= 717 8
+ 51 716
+ 551 719
= 720 213
imp 718 721
imp 588 722
all 723
all 724
+ 51 381
+ 726 385
= 727 213
imp 383 728
imp 588 729
all 730
all 731
all 732
spec 610 329 611
spec 733 694 734
spec 725 1 735
spec 715 331 736
spec 706 0 737
mp 576 738 617
+ 55 1
+ 426 740
= 741 427
imp 337 742
imp 425 743
= 336 8
= 741 360
imp 745 746
imp 425 747
all 748
= 741 213
imp 745 750
imp 438 751
all 752
all 753
spec 453 1 476
spec 754 54 755
spec 749 54 756
spec 744 8 757
mp 425 758 481
mp 337 759 420
mp 698 739 760
= 8 695
+ 328 338
= 54 763
+ 763 0
= 692 765
imp 183 766
imp 764 767
= 54 8
= 96 0
= 444 11
imp 770 771
imp 769 772
all 773
= 692 11
imp 183 775
imp 769 776
all 777
all 778
spec 190 54 241
spec 779 8 780
spec 774 524 781
spec 768 695 782
mp 621 783 687
+ 328 699
= 0 785
= 785 0
+ 1 8
spec 6 8 241
+ 1 694
+ 1 699
= 791 5
= 699 0
+ 8 1
add0 8
law 795
= 699 2
spec 56 8 241
refl 694
law 799
subst 797 322 8 798 800
subst 793 794 8 796 801
refl 790
law 803
subst 792 694 8 802 804
+ 0 699
= 785 806
spec 52 0 241
refl 695
law 809
subst 807 51 1 808 810
subst 787 790 788 805 811
subst 787 788 8 789 812
subst 786 695 8 813 810
mp 762 784 814
subst 693 696 332 761 815
spec 193 8 241
subst 498 691 332 816 817
mp 494 690 818
subst 327 333 325 493 819
refl 312
law 821
subst 326 312 325 820 822
+ 51 522
+ 325 824
+ 324 522
= 826 324
+ 342 528
= 828 342
+ 51 528
+ 347 830
= 831 347
imp 829 832
imp 337 833
+ 353 323
+ 835 537
= 836 8
+ 55 835
+ 51 537
+ 838 839
= 840 360
imp 837 841
imp 337 842
all 843
+ 368 323
+ 845 547
= 846 8
+ 55 845
+ 51 547
+ 848 849
= 850 213
imp 847 851
imp 365 852
all 853
all 854
* 54 203
+ 856 323
+ 857 96
= 858 8
+ 55 857
+ 860 385
= 861 213
imp 859 862
imp 365 863
all 864
all 865
all 866
spec 401 324 414
spec 867 522 868
spec 855 54 869
spec 844 324 870
spec 834 0 871
mp 337 872 420
+ 323 1
= 874 323
+ 429 577
= 876 429
imp 875 877
imp 337 878
= 874 8
= 876 360
imp 880 881
imp 337 882
all 883
= 876 213
imp 880 885
imp 365 886
all 887
all 888
+ 323 96
= 890 8
+ 429 385
= 892 213
imp 891 893
imp 365 894
all 895
all 896
all 897
spec 401 323 414
spec 898 1 899
spec 889 54 900
spec 884 323 901
spec 879 8 902
mp 337 903 420
spec 3 323 241
mp 875 904 905
mp 827 873 906
= 1 824
= 313 325
+ 322 342
= 259 910
= 1 0
+ 910 0
= 320 913
imp 912 914
imp 911 915
= 278 8
+ 278 1
= 918 11
imp 912 919
imp 917 920
all 921
= 299 8
+ 299 20
= 924 11
imp 183 925
imp 923 926
all 927
all 928
spec 190 313 241
spec 929 1 930
spec 922 325 931
spec 916 824 932
= 259 0
+ 54 10
+ 54 258
= 936 0
+ 55 331
+ 524 938
+ 55 340
+ 532 940
= 941 347
imp 343 942
imp 425 943
+ 55 354
+ 541 945
= 946 360
imp 356 947
imp 425 948
all 949
+ 55 369
+ 551 951
= 952 213
imp 371 953
imp 438 954
all 955
all 956
+ 726 446
= 958 213
imp 383 959
imp 438 960
all 961
all 962
all 963
spec 462 329 475
spec 964 331 965
spec 957 54 966
spec 950 324 967
spec 944 0 968
mp 425 969 481
mp 335 970 492
= 10 938
= 258 0
= 936 765
imp 973 974
imp 764 975
= 277 0
+ 54 277
= 978 11
imp 977 979
imp 769 980
all 981
spec 779 10 780
spec 982 524 983
spec 976 938 984
mp 621 985 687
+ 332 523
+ 331 522
= 988 331
+ 340 528
= 990 340
+ 345 531
= 992 940
imp 991 993
imp 425 994
+ 354 537
= 996 8
+ 358 540
= 998 360
imp 997 999
imp 425 1000
all 1001
+ 369 547
= 1003 8
+ 373 550
= 1005 213
imp 1004 1006
imp 438 1007
all 1008
all 1009
+ 856 54
+ 1011 96
= 1012 8
+ 51 1011
+ 1014 446
= 1015 213
imp 1013 1016
imp 438 1017
all 1018
all 1019
all 1020
spec 462 331 475
spec 1021 522 1022
spec 1010 54 1023
spec 1002 331 1024
spec 995 0 1025
mp 425 1026 481
+ 427 577
= 1028 427
imp 337 1029
imp 337 1030
= 1028 360
imp 745 1032
imp 337 1033
all 1034
= 1028 213
imp 745 1036
imp 365 1037
all 1038
all 1039
+ 427 385
= 1041 213
imp 445 1042
imp 365 1043
all 1044
all 1045
all 1046
spec 401 54 414
spec 1047 1 1048
spec 1040 54 1049
spec 1035 54 1050
spec 1031 8 1051
mp 337 1052 420
mp 337 1053 420
mp 989 1027 1054
+ 328 340
= 130 1056
+ 1056 0
= 258 1058
imp 88 1059
imp 1057 1060
= 244 8
= 277 11
imp 183 1063
imp 1062 1064
all 1065
= 297 8
+ 297 20
= 1068 11
imp 183 1069
imp 1067 1070
all 1071
all 1072
spec 190 9 241
spec 1073 0 1074
spec 1066 332 1075
spec 1061 523 1076
mp 494 1077 818
mp 622 1078 665
subst 973 987 938 1055 1079
mp 972 986 1080
subst 937 939 325 971 1081
spec 193 10 241
subst 934 935 325 1082 1083
mp 909 933 1084
= 1 522
= 1 668
imp 912 1087
spec 199 1 671
spec 1088 522 1089
= 1 1
= 1 196
imp 912 1092
spec 680 1 681
spec 1093 1 1094
refl 1
law 1096
mp 1091 1095 1097
mp 1086 1090 1098
mp 908 1085 1099
subst 321 825 325 907 1100
subst 321 325 312 823 1101
mp 318 319 1102
intro 1103
mp 276 316 1104
+ 266 0
= 1106 130
imp 1107 83
all 1108
imp 1109 83
+ 280 0
= 1111 244
imp 1112 83
all 1113
imp 1114 83
+ 244 8
= 286 1116
imp 1117 83
all 1118
imp 1119 83
imp 249 1120
imp 1115 1121
+ 509 0
= 1123 297
imp 1124 83
all 1125
imp 1126 83
+ 511 0
+ 297 8
= 1128 1129
imp 1130 83
all 1131
imp 1132 83
imp 92 1133
imp 1127 1134
all 1135
+ 111 54
+ 1137 0
= 1138 96
imp 1139 83
all 1140
imp 1141 83
+ 1137 20
+ 1143 0
= 1144 119
imp 1145 83
all 1146
imp 1147 83
imp 92 1148
imp 1142 1149
all 1150
all 1151
spec 128 232 241
spec 1152 9 1153
spec 1136 9 1154
spec 1122 0 1155
= 1111 8
imp 1157 83
all 1158
imp 1159 83
imp 521 1160
spec 94 232 241
spec 1161 9 1162
mp 233 1163 241
mp 1110 1156 1164
mp 166 1165 241
mp 272 1105 1166
mp 264 265 1167
intro 1168
mp 224 257 1169
mp 158 243 1170
imp 178 83
spec 226 0 241
spec 225 8 1173
+ 266 20
s 1175
+ 1176 0
= 1177 1175
imp 1178 83
all 1179
imp 1180 83
+ 232 8
spec 143 1182 241
+ 130 9
+ 1184 0
= 1185 1175
imp 1186 83
all 1187
imp 1188 83
= 1177 1184
imp 1190 83
all 1191
imp 1192 83
+ 280 96
s 1194
+ 1195 0
+ 244 130
= 1196 1197
imp 1198 83
all 1199
imp 1200 83
+ 1197 0
= 1202 8
imp 1203 83
all 1204
imp 1205 83
= 1196 8
imp 1207 83
all 1208
imp 1209 83
imp 1206 1210
imp 1201 1211
+ 509 111
s 1213
+ 1214 0
= 1215 20
imp 1216 83
all 1217
imp 1218 83
= 1215 8
imp 1220 83
all 1221
imp 1222 83
imp 92 1223
imp 1219 1224
all 1225
+ 9 147
s 1182
spec 109 1228 241
spec 1226 1227 1229
spec 1212 1182 1230
+ 1228 1
= 1232 1227
spec 1191 1 241
+ 1176 1
= 1235 0
= 0 1184
= 1184 0
+ 332 330
+ 331 329
= 1240 324
+ 340 338
= 1242 342
+ 345 344
= 1244 347
imp 1243 1245
imp 425 1246
+ 354 352
= 1248 8
+ 358 357
= 1250 360
imp 1249 1251
imp 425 1252
all 1253
+ 369 367
= 1255 8
+ 373 372
= 1257 213
imp 1256 1258
imp 438 1259
all 1260
all 1261
spec 1021 329 1022
spec 1262 54 1263
spec 1254 324 1264
spec 1247 0 1265
mp 425 1266 481
+ 427 426
= 1268 429
imp 423 1269
imp 337 1270
= 1268 360
imp 433 1272
imp 337 1273
all 1274
= 1268 213
imp 433 1276
imp 365 1277
all 1278
all 1279
spec 1047 54 1048
spec 1280 54 1281
spec 1275 323 1282
spec 1271 8 1283
mp 337 1284 420
mp 423 1285 491
mp 1241 1267 1286
= 147 330
= 9 0
= 1184 1058
imp 1289 1290
imp 1057 1291
= 1197 11
imp 498 1293
imp 1062 1294
all 1295
spec 1073 147 1074
spec 1296 332 1297
spec 1292 330 1298
mp 494 1299 818
= 691 0
+ 524 523
+ 329 522
= 1303 329
+ 338 528
= 1305 338
+ 532 531
= 1307 344
imp 1306 1308
imp 425 1309
+ 352 537
= 1311 8
+ 541 540
= 1313 360
imp 1312 1314
imp 425 1315
all 1316
+ 367 547
= 1318 8
+ 551 550
= 1320 213
imp 1319 1321
imp 438 1322
all 1323
all 1324
spec 964 522 965
spec 1325 54 1326
spec 1317 329 1327
spec 1310 0 1328
mp 425 1329 481
+ 426 577
= 1331 426
imp 337 1332
imp 576 1333
= 1331 583
imp 745 1335
imp 576 1336
all 1337
= 1331 213
imp 745 1339
imp 588 1340
all 1341
all 1342
+ 426 385
= 1344 213
imp 445 1345
imp 588 1346
all 1347
all 1348
all 1349
spec 610 54 611
spec 1350 1 1351
spec 1343 1 1352
spec 1338 54 1353
spec 1334 8 1354
mp 576 1355 617
mp 337 1356 420
mp 1304 1330 1357
= 691 765
imp 88 1359
imp 764 1360
spec 779 0 780
spec 778 524 1362
spec 1361 523 1363
mp 621 1364 687
mp 622 1365 665
subst 1301 1302 330 1358 1366
spec 193 0 241
subst 1289 192 330 1367 1368
mp 1288 1300 1369
subst 1238 1239 325 1287 1370
refl 1227
law 1372
subst 1237 1227 325 1371 1373
= 1228 325
= 1176 910
= 1235 913
imp 912 1377
imp 1376 1378
= 1195 8
+ 1195 1
= 1381 11
imp 912 1382
imp 1380 1383
all 1384
= 1214 8
+ 1214 20
= 1387 11
imp 183 1388
imp 1386 1389
all 1390
all 1391
spec 190 1228 241
spec 1392 1 1393
spec 1385 325 1394
spec 1379 824 1395
= 1176 0
+ 54 1182
+ 54 1175
= 1399 0
= 1182 938
= 1175 0
= 1399 765
imp 1402 1403
imp 764 1404
= 1194 0
+ 54 1194
= 1407 11
imp 1406 1408
imp 769 1409
all 1410
spec 779 1182 780
spec 1411 524 1412
spec 1405 938 1413
mp 621 1414 687
+ 330 695
+ 344 702
= 1417 940
imp 701 1418
imp 337 1419
+ 357 710
= 1421 360
imp 709 1422
imp 337 1423
all 1424
+ 372 719
= 1426 213
imp 718 1427
imp 365 1428
all 1429
all 1430
spec 392 694 415
spec 1431 54 1432
spec 1425 331 1433
spec 1420 0 1434
mp 337 1435 420
mp 698 1436 760
= 1175 499
imp 183 1438
imp 497 1439
= 1194 11
imp 770 1441
imp 503 1442
all 1443
spec 516 8 517
spec 1444 330 1445
spec 1440 695 1446
mp 495 1447 689
mp 762 1448 814
subst 1402 1416 938 1437 1449
mp 1401 1415 1450
subst 1400 939 325 971 1451
spec 193 1182 241
subst 1397 1398 325 1452 1453
mp 1375 1396 1454
mp 908 1455 1099
subst 1236 825 325 907 1456
subst 1236 325 1227 1374 1457
mp 1233 1234 1458
intro 1459
mp 1193 1231 1460
= 131 266
imp 1462 83
all 1463
imp 1464 83
= 245 280
imp 1466 83
all 1467
imp 1468 83
+ 280 8
= 1202 1470
imp 1471 83
all 1472
imp 1473 83
imp 166 1474
imp 1469 1475
+ 297 0
= 1477 509
imp 1478 83
all 1479
imp 1480 83
+ 1068 0
+ 509 8
= 1482 1483
imp 1484 83
all 1485
imp 1486 83
imp 92 1487
imp 1481 1488
all 1489
s 203
+ 1491 0
= 1492 96
imp 1493 83
all 1494
imp 1495 83
+ 1491 20
+ 1497 0
= 1498 119
imp 1499 83
all 1500
imp 1501 83
imp 92 1502
imp 1496 1503
all 1504
all 1505
spec 128 9 241
spec 1506 232 1507
spec 1490 147 1508
spec 1476 8 1509
= 9 232
imp 498 249
spec 94 9 241
spec 1512 232 1513
= 0 266
refl 232
law 1516
subst 1515 232 9 241 1517
mp 1511 1514 1518
mp 1465 1510 1519
mp 178 1520 241
mp 1189 1461 1521
mp 1181 1183 1522
intro 1523
mp 1172 1174 1524
mp 92 1171 1525
intro 1526
imp 238 83
= 10 244
imp 1529 83
all 1530
imp 1531 83
imp 250 1532
spec 180 9 241
spec 1533 8 1534
spec 143 8 241
= 245 244
imp 1537 83
all 1538
imp 1539 83
imp 249 249
imp 1540 1541
= 1477 20
imp 1543 83
all 1544
imp 1545 83
= 1477 8
imp 1547 83
all 1548
imp 1549 83
imp 92 1550
imp 1546 1551
all 1552
spec 109 9 241
spec 1553 9 1554
spec 1542 8 1555
+ 9 1
= 1557 9
spec 229 1 241
+ 130 1
= 1560 0
= 0 130
refl 9
law 1563
subst 1562 9 332 818 1564
+ 332 824
+ 345 830
= 1567 345
imp 991 1568
imp 576 1569
+ 358 839
= 1571 583
imp 997 1572
imp 576 1573
all 1574
+ 373 849
= 1576 213
imp 1004 1577
imp 588 1578
all 1579
all 1580
+ 1014 385
= 1582 213
imp 1013 1583
imp 588 1584
all 1585
all 1586
all 1587
spec 610 331 611
spec 1588 522 1589
spec 1581 1 1590
spec 1575 331 1591
spec 1570 0 1592
mp 576 1593 617
mp 989 1594 1054
= 1560 1058
imp 912 1596
imp 1057 1597
+ 244 1
= 1599 11
imp 912 1600
imp 1062 1601
all 1602
spec 1073 1 1074
spec 1603 332 1604
spec 1598 824 1605
mp 494 1606 818
mp 908 1607 1099
subst 1561 1566 332 1595 1608
subst 1561 332 9 1565 1609
mp 1558 1559 1610
intro 1611
mp 231 1556 1612
mp 238 1613 241
mp 238 1536 1614
intro 1615
mp 1528 1535 1616
mp 231 241 1617
mp 233 1527 1618
intro 1619
imp 240 83
imp 234 1621
mp 240 241 241
intro 1623
intro 1624
mp 1622 241 1625
intro 1626
dne 1627
mp 240 1620 1628
intro 1629
mp 234 241 241
intro 1631
intro 1632
mp 1622 241 1633
intro 1634
dne 1635
mp 234 1630 1636
intro 1637
gen 1638
gen 1639
intro 1640
imp 158 83
spec 180 0 241
spec 179 8 1643
mp 1642 1644 241
mp 166 241 1645
intro 1646
dne 1647
intro 1648
gen 1649
gen 1650
mp 227 1641 1651
intro 1652
v n7
* 1654 8
+ 1655 203
* 202 8
+ 1657 111
+ 1656 1658
= 1659 0
* 204 0
+ 1661 206
+ 1654 202
* 1663 8
+ 203 111
+ 1664 1665
= 1666 0
+ 70 206
* 96 8
+ 1669 1665
+ 1669 0
= 1670 1671
refl 1668
law 1673
subst 1672 206 8 241 1674
+ 64 1665
= 1666 1676
refl 1662
law 1678
subst 1677 204 20 241 1679
subst 1667 1668 213 1675 1680
* 0 203
* 0 202
+ 96 111
+ 1683 1684
+ 1682 1685
= 0 1666
+ 1682 1683
+ 1688 1684
* 8 202
* 8 1654
+ 1690 1691
+ 1692 0
+ 1691 0
+ 1690 1694
= 1693 1695
* 20 1654
+ 1697 8
+ 1698 0
+ 1697 11
= 1699 1700
all 1701
spec 26 1682 241
spec 1702 1683 1703
spec 1696 1684 1704
+ 1688 206
+ 1692 1665
= 1707 1693
+ 203 0
+ 0 203
= 1709 1710
spec 18 111 241
spec 1711 96 1712
refl 1706
law 1714
subst 1708 206 1684 1713 1715
+ 0 1665
= 1666 1717
= 1664 0
+ 203 202
* 1720 0
+ 202 1654
* 1722 8
= 1723 0
+ 210 208
+ 1657 1655
= 1726 0
+ 1682 208
+ 1690 1655
+ 1690 0
= 1729 1730
* 1654 0
* 0 1654
= 1732 1733
spec 66 202 241
spec 1734 0 1735
refl 1728
law 1737
subst 1731 208 1683 1736 1738
+ 0 1655
= 1726 1740
= 208 1683
spec 66 203 241
spec 1742 0 1743
refl 1725
law 1745
subst 1741 210 1682 1744 1746
subst 1727 1728 1688 1739 1747
* 1722 0
+ 208 1732
= 1749 1750
+ 1654 8
* 1752 0
+ 1732 59
= 1753 1754
all 1755
spec 80 203 241
spec 1756 202 1757
spec 1751 0 1758
subst 1724 1725 1688 1748 1759
= 1664 64
+ 1654 0
+ 0 1654
= 1762 1763
spec 18 202 241
spec 1764 203 1765
refl 1661
law 1767
subst 1761 204 1720 1766 1768
subst 1719 1721 1688 1760 1769
subst 1718 1661 1688 1770 1679
subst 1667 1706 1689 1716 1771
subst 1667 1689 1686 1705 1772
subst 1687 1662 1686 1773 1679
+ 1683 111
+ 1682 96
+ 1775 1776
+ 1691 203
+ 1690 111
+ 1778 1779
= 1780 0
+ 1682 1684
+ 1683 1782
+ 1691 1730
= 1784 1695
v n8
* 20 1786
+ 1787 11
+ 1787 0
+ 8 1789
= 1788 1790
all 1791
spec 37 1683 241
spec 1792 1682 1793
spec 1785 1684 1794
+ 111 1776
+ 1683 1796
+ 203 1779
+ 1691 1798
= 1799 1694
= 1798 0
+ 1682 206
+ 1690 1665
= 1803 1730
refl 1802
law 1805
subst 1804 206 1684 1713 1806
+ 203 1730
+ 1690 1709
= 1808 1809
+ 202 11
+ 202 0
+ 8 1812
= 1811 1813
all 1814
spec 37 111 241
spec 1815 1682 1816
spec 1810 96 1817
subst 1801 1802 1782 1807 1818
refl 1797
law 1820
subst 1800 1796 1782 1819 1821
+ 1778 0
+ 1691 1709
= 1823 1824
+ 1787 8
+ 1826 0
= 1827 1788
all 1828
spec 26 1683 241
spec 1829 111 1830
spec 1825 1776 1831
subst 1781 1797 1783 1822 1832
subst 1781 1783 1686 1795 1833
+ 1775 211
+ 1778 1658
= 1836 1823
+ 0 111
= 1658 1838
refl 211
law 1840
subst 1839 210 1682 1744 1841
refl 1835
law 1843
subst 1837 211 1776 1842 1844
+ 0 1658
= 1659 1846
= 1656 1710
refl 209
law 1849
subst 1848 208 1683 1736 1850
refl 212
law 1852
subst 1847 209 1775 1851 1853
subst 1660 1835 1777 1845 1854
subst 1660 1777 1686 1834 1855
subst 1660 1686 1662 1774 1856
subst 1660 1662 213 1681 1857
intro 1858
intro 1859
gen 1860
gen 1861
gen 1862
gen 1863
gen 1864
gen 1865
gen 1866
mp 223 1653 1867
intro 1868
+ 351 8
= 0 1870
= 1870 0
spec 6 0 241
= 1870 16
spec 52 20 241
refl 196
law 1876
subst 1874 195 1 1875 1877
subst 1872 5 0 1873 1878
subst 1871 196 0 1879 1877
subst 183 0 196 1880 241
intro 1881
gen 1882
gen 1883
gen 1884
mp 201 1869 1885
intro 1886
spec 18 0 241
spec 17 54 1888
s 2
s 794
= 1891 147
refl 1890
law 1893
subst 1892 2 0 641 1894
addS 0 1
law 1896
subst 521 1890 147 1895 1897
subst 1515 232 147 1898 1517
subst 1289 232 192 1889 1899
gen 1900
mp 194 1887 1901
intro 1902
= 206 0
+ 8 20
+ 20 96
= 1906 28
refl 1905
law 1908
subst 1907 20 0 241 1909
+ 0 96
= 206 1911
refl 184
law 1913
subst 1912 96 8 241 1914
subst 1904 1905 11 1910 1915
intro 1916
intro 1917
gen 1918
gen 1919
gen 1920
gen 1921
mp 191 1903 1922
intro 1923
= 0 8
imp 1925 83
spec 169 0 241
spec 168 8 1927
imp 105 83
imp 1929 254
spec 160 8 241
spec 1930 0 1931
mp 154 1932 241
mp 158 1928 1933
imp 183 105
spec 94 8 241
spec 1935 0 1936
refl 0
law 1938
subst 1925 0 8 241 1939
mp 88 1937 1940
mp 92 241 1941
intro 1942
mp 1926 1934 1943
intro 1944
gen 1945
gen 1946
mp 181 1924 1947
intro 1948
= 245 20
imp 1950 83
all 1951
imp 1952 83
imp 92 249
imp 1953 1954
spec 1553 0 1554
spec 1955 8 1956
imp 183 83
imp 1958 249
imp 105 1959
spec 169 8 241
spec 1960 0 1961
mp 92 1962 241
mp 162 1963 241
mp 166 1957 1964
mp 158 1965 241
mp 238 1536 1966
intro 1967
dne 1968
intro 1969
intro 1970
gen 1971
gen 1972
mp 174 1949 1973
intro 1974
spec 152 0 241
mp 146 1976 241
= 1477 96
imp 1978 83
all 1979
imp 1980 83
spec 1979 0 241
= 1129 0
= 0 96
= 0 117
refl 119
law 1986
subst 1985 119 20 241 1987
refl 20
law 1989
subst 1984 20 119 1988 1990
= 1129 112
= 0 20
refl 8
law 1994
subst 1993 8 147 241 1995
+ 54 1911
+ 96 147
+ 111 9
= 0 1999
= 1999 0
+ 96 192
+ 111 691
= 2003 0
+ 54 97
+ 111 8
+ 54 2006
= 2007 192
= 112 1838
spec 18 96 241
spec 2009 0 2010
refl 2005
law 2012
subst 2008 97 1911 2011 2013
+ 111 192
+ 54 112
= 2015 2016
+ 203 11
+ 8 1709
= 2018 2019
all 2020
spec 37 96 241
spec 2021 54 2022
spec 2017 0 2023
subst 2004 2005 1997 2014 2024
= 1999 112
refl 1998
law 2027
subst 2026 147 192 1900 2028
subst 2001 2002 1997 2025 2029
subst 2000 1998 1997 2030 2028
+ 444 0
+ 54 111
+ 2033 8
= 2034 0
+ 2033 0
= 2036 2016
+ 691 0
+ 54 11
= 2038 2039
all 2040
spec 26 54 241
spec 2041 96 2042
spec 2037 0 2043
subst 2035 2005 1997 2014 2044
= 1129 16
= 297 0
spec 2009 54 2010
= 0 1137
= 1137 0
+ 96 1
s 2051
+ 111 1
s 2053
= 2054 147
add0 96
law 2056
refl 2052
law 2058
subst 2055 2051 96 2057 2059
addS 96 1
law 2061
subst 2050 2052 244 2060 2062
refl 509
law 2064
subst 2049 509 244 2063 2065
subst 2047 509 444 2048 2066
refl 245
law 2068
subst 2046 244 444 2067 2069
subst 1983 2032 1997 2045 2070
subst 1983 1997 1998 2031 2071
subst 1992 147 8 1996 2072
subst 1983 119 20 1991 2073
mp 1950 1982 2074
intro 2075
mp 1981 241 2076
intro 2077
gen 2078
mp 150 1977 2079
intro 2080
dne 2081
mp 1953 241 2082
intro 2083
= 96 97
subst 1925 0 1 241 1939
= 0 2051
+ 20 1
add0 20
law 2089
refl 2088
law 2091
subst 2087 2088 20 2090 2092
subst 2085 1 0 2086 2093
subst 770 28 8 241 2094
mp 40 241 2095
intro 2096
dne 2097
mp 1953 241 2098
intro 2099
mp 146 2084 2100
intro 2101
dne 2102
mp 1953 241 2103
intro 2104
gen 2105
mp 91 241 2106
intro 2107
dne 2108
intro 2109
intro 2110
gen 2111
gen 2112
mp 170 1975 2113
intro 2114
= 11 130
imp 2116 83
all 2117
imp 2118 83
imp 224 2119
all 2120
imp 160 2121
all 2122
imp 86 83
= 11 1
imp 2125 83
all 2126
imp 2127 83
imp 2124 2128
all 2129
ind 160
spec 86 0 241
mp 86 241 2132
intro 2133
dne 2134
intro 2135
gen 2136
mp 2130 2131 2137
= 28 244
imp 2139 83
all 2140
imp 2141 83
= 11 297
imp 2143 83
all 2144
imp 2145 83
spec 137 0 241
spec 136 20 2147
= 112 8
imp 2149 83
all 2150
imp 2151 83
imp 2152 83
= 11 111
imp 2154 83
all 2155
imp 2156 83
imp 2153 2157
spec 2158 0 241
= 1477 9
imp 2160 83
all 2161
imp 2162 83
imp 2152 2163
spec 137 20 241
spec 2164 0 2165
mp 105 2166 241
subst 1550 147 8 1996 2167
mp 1953 241 2168
intro 2169
mp 1929 2159 2170
mp 254 2148 2171
subst 2146 147 8 1996 2172
mp 2142 241 2173
intro 2174
gen 2175
mp 150 1977 2176
intro 2177
dne 2178
mp 2119 241 2179
intro 2180
= 11 244
imp 2182 83
all 2183
imp 2184 83
spec 86 9 241
subst 2185 1 0 2086 2186
mp 2119 241 2187
intro 2188
mp 146 2181 2189
intro 2190
dne 2191
intro 2192
gen 2193
intro 2194
gen 2195
mp 2123 2138 2196
mp 161 2115 2197
intro 2198
= 147 1
imp 2200 83
= 9 147
imp 2202 83
all 2203
imp 2204 83
imp 2201 2205
imp 152 2206
all 2207
imp 1091 83
= 1 147
imp 2210 83
all 2211
imp 2212 83
imp 2209 2213
ind 152
mp 1091 241 1097
intro 2216
dne 2217
intro 2218
mp 2214 2215 2219
= 147 147
spec 2203 0 241
refl 147
law 2223
mp 2221 2222 2224
intro 2225
intro 2226
intro 2227
gen 2228
mp 2208 2220 2229
mp 153 2199 2230
intro 2231
nz 0
law 2233
+ 8 147
= 2235 794
+ 0 9
= 2237 2
= 9 1
imp 2238 2239
+ 0 130
= 2241 16
= 130 8
imp 2242 2243
all 2244
spec 49 147 241
spec 2245 1 2246
spec 2240 8 2247
+ 20 9
= 2249 0
= 0 2088
refl 794
law 2252
subst 2251 794 8 796 2253
subst 973 8 794 2254 241
+ 54 16
= 0 258
+ 692 8
= 2258 0
+ 54 21
= 2260 192
= 28 45
spec 18 8 241
spec 2262 0 2263
refl 2039
law 2265
subst 2261 11 16 2264 2266
+ 692 0
+ 54 28
= 2268 2269
spec 2041 8 2042
spec 2270 0 2271
subst 2259 2039 2256 2267 2272
= 258 16
spec 2262 54 2263
= 0 280
= 280 0
s 2088
= 2278 147
refl 1891
law 2280
subst 2279 794 8 796 2281
addS 8 1
law 2283
subst 2277 1891 9 2282 2284
refl 266
law 2286
subst 2276 266 9 2285 2287
subst 498 266 691 2275 2288
refl 10
law 2290
subst 2274 9 691 2289 2291
subst 973 2038 2256 2273 2292
subst 2257 10 2256 2293 2291
+ 8 192
+ 20 691
= 2296 0
+ 20 192
= 2298 2269
+ 96 11
+ 8 97
= 2300 2301
all 2302
spec 37 8 241
spec 2303 54 2304
spec 2299 0 2305
subst 2297 2039 2256 2267 2306
= 2249 28
refl 2235
law 2309
subst 2308 147 192 1900 2310
subst 2250 2295 2256 2307 2311
subst 2250 2256 10 2294 2312
subst 2250 10 794 2255 2313
mp 2236 2248 2314
mp 2200 2234 2315
mp 83 241 2316
intro 2317
gen 2318
mp 141 241 2319
intro 2320
dne 2321
intro 2322
gen 2323
mp 144 2232 2324
intro 2325
= 245 130
imp 2327 83
all 2328
imp 2329 83
spec 2328 0 241
= 1116 147
= 0 119
refl 28
law 2334
subst 2333 28 8 241 2335
subst 1993 8 28 2336 1995
= 1116 0
+ 54 45
s 28
s 119
= 0 2341
= 2341 0
+ 45 54
+ 8 96
+ 2345 54
= 2346 0
+ 0 692
= 2295 2039
spec 37 0 241
spec 36 54 2350
spec 2349 20 2351
+ 0 280
+ 8 509
= 2354 11
= 97 1911
spec 18 20 241
spec 2356 54 2357
refl 2353
law 2359
subst 2355 280 692 2358 2360
+ 2345 0
= 2362 2301
spec 26 0 241
spec 25 20 2364
spec 2363 54 2365
subst 2347 2353 2348 2361 2366
subst 2347 2348 2339 2352 2367
s 45
= 0 2346
+ 45 1
s 2371
+ 2345 1
s 2373
= 2374 147
add0 45
law 2376
refl 2372
law 2378
subst 2375 2371 45 2377 2379
addS 45 1
law 2381
subst 2347 2372 2369 2380 2382
refl 2344
law 2384
subst 2370 2344 2369 2383 2385
= 2341 147
spec 2356 0 2357
refl 2340
law 2389
subst 2387 28 45 2388 2390
subst 2343 2369 2344 2386 2391
subst 2343 2344 2339 2368 2392
subst 2342 2340 2339 2393 2390
+ 444 8
= 2395 0
+ 54 119
= 2397 192
refl 2269
law 2399
subst 2398 28 45 2388 2400
= 2032 2005
spec 2041 20 2042
spec 2402 0 2403
subst 2396 2269 2339 2401 2404
= 1116 16
= 0 509
= 509 0
= 2052 147
refl 2278
law 2410
subst 2409 2088 20 2090 2411
addS 20 1
law 2413
subst 2408 2278 130 2412 2414
refl 280
law 2416
subst 2407 280 130 2415 2417
subst 504 280 692 2358 2418
refl 131
law 2420
subst 2406 130 692 2419 2421
subst 2338 2268 2339 2405 2422
subst 2338 2339 2340 2394 2423
subst 2332 28 8 2337 2424
mp 132 2331 2425
intro 2426
mp 2330 241 2427
intro 2428
gen 2429
mp 91 241 2430
intro 2431
dne 2432
intro 2433
gen 2434
gen 2435
mp 138 2326 2436
intro 2437
+ 203 96
+ 2439 0
= 2440 117
imp 2441 83
all 2442
imp 2443 83
+ 202 111
+ 2445 0
= 2446 2439
imp 2447 83
all 2448
imp 2449 83
+ 2439 11
= 2451 117
spec 2448 11 241
+ 2445 21
= 2454 1911
+ 203 8
= 0 203
+ 202 20
= 0 2458
refl 2456
law 2460
subst 2459 2456 111 241 2461
refl 111
law 2463
subst 2457 111 2456 2462 2464
+ 2458 0
= 2454 2466
= 0 2006
refl 97
law 2469
subst 2468 97 20 241 2470
subst 1984 20 97 2471 1990
= 2454 0
+ 96 203
+ 8 2474
+ 0 2475
+ 2456 97
+ 2458 2006
= 0 2478
= 2478 0
+ 8 203
+ 2481 1911
+ 20 202
+ 8 111
+ 2483 2484
= 2485 0
+ 0 2474
+ 8 2487
spec 2303 0 2304
spec 35 2474 2489
+ 203 1911
+ 8 2491
+ 202 2484
+ 20 2493
= 2494 28
= 2493 0
+ 0 2439
+ 8 2445
= 2498 11
+ 0 202
= 1812 2500
spec 18 203 241
spec 2501 96 2502
refl 2497
law 2504
subst 2499 2439 2474 2503 2505
+ 1654 11
+ 8 1762
= 2507 2508
all 2509
spec 37 203 241
spec 2510 0 2511
spec 1814 96 2512
subst 2496 2497 2487 2506 2513
refl 2492
law 2515
subst 2495 2491 2487 2514 2516
+ 2483 0
+ 20 1812
= 2518 2519
+ 119 0
= 2521 2300
all 2522
spec 26 8 241
spec 2523 203 2524
spec 2520 1911 2525
subst 2486 2492 2488 2517 2526
subst 2486 2488 2476 2490 2527
+ 2481 97
+ 2483 2006
= 2530 2518
refl 2529
law 2532
subst 2531 97 1911 2011 2533
+ 0 2006
= 2478 2535
spec 2501 8 2502
refl 2477
law 2538
subst 2536 2456 2481 2537 2539
subst 2480 2529 2482 2534 2540
subst 2480 2482 2476 2528 2541
subst 2479 2477 2476 2542 2539
+ 2474 16
+ 111 202
+ 2545 1905
= 2546 0
+ 0 2481
+ 96 2548
+ 8 2483
+ 111 2550
= 2551 0
+ 96 2481
+ 0 2553
+ 111 2483
+ 8 2555
= 2556 11
+ 111 28
+ 20 112
= 2558 2559
spec 2021 8 2022
spec 2560 203 2561
refl 2554
law 2563
subst 2557 2553 2475 2562 2564
+ 111 11
+ 8 112
= 2566 2567
spec 2021 0 2022
spec 2568 2481 2569
subst 2552 2554 2476 2565 2570
+ 203 16
+ 96 2572
+ 202 1905
+ 111 2574
= 2575 112
= 2574 0
+ 0 2456
+ 8 2458
= 2579 11
refl 2578
law 2581
subst 2580 2456 2481 2537 2582
spec 1814 8 2512
subst 2577 2578 2548 2583 2584
refl 2573
law 2586
subst 2576 2572 2548 2585 2587
+ 2545 0
+ 111 1812
= 2589 2590
+ 2456 0
= 2592 2018
all 2593
spec 26 96 241
spec 2594 203 2595
spec 2591 16 2596
subst 2547 2573 2549 2588 2597
subst 2547 2549 2476 2571 2598
+ 2474 11
+ 2545 21
= 2601 2589
refl 2600
law 2603
subst 2602 11 16 2264 2604
+ 0 21
= 2454 2606
refl 2451
law 2608
subst 2607 2439 2474 2503 2609
subst 2473 2600 2544 2605 2610
subst 2473 2544 2476 2599 2611
subst 2473 2476 2477 2543 2612
subst 2467 97 20 2472 2613
subst 2455 2456 111 2465 2614
mp 2452 2453 2615
intro 2616
mp 2450 241 2617
intro 2618
gen 2619
mp 100 241 2620
intro 2621
dne 2622
mp 2444 241 2623
intro 2624
gen 2625
mp 115 241 2626
intro 2627
dne 2628
intro 2629
intro 2630
gen 2631
gen 2632
gen 2633
gen 2634
mp 129 2438 2635
intro 2636
= 112 20
imp 2638 83
all 2639
imp 2640 83
= 1709 96
imp 2642 83
all 2643
imp 2644 83
= 2566 20
spec 2643 11 241
+ 203 21
= 2648 0
= 2648 16
= 0 111
+ 203 20
= 0 2652
refl 2006
law 2654
subst 2653 2006 96 241 2655
refl 96
law 2657
subst 2651 96 2006 2656 2658
+ 0 2484
+ 2006 0
+ 2652 8
= 0 2662
= 2662 0
+ 2484 0
+ 20 203
+ 2666 8
= 2667 0
+ 8 1838
spec 35 111 2489
+ 20 2456
= 2671 28
spec 1711 0 1712
refl 2567
law 2674
subst 2672 112 1838 2673 2675
+ 2666 0
+ 20 1709
= 2677 2678
spec 2523 111 2524
spec 2679 0 2680
subst 2668 2567 2669 2676 2681
subst 2668 2669 2660 2670 2682
= 2662 16
spec 1711 8 1712
refl 2661
law 2686
subst 2684 2006 2484 2685 2687
subst 2664 2665 2660 2683 2688
subst 2663 2661 2660 2689 2687
+ 111 16
+ 203 1905
= 2692 0
+ 8 2652
= 2694 11
refl 2535
law 2696
subst 2695 2006 2484 2685 2697
spec 1815 0 1816
spec 2020 8 2699
subst 2693 2535 2660 2698 2700
= 2648 1709
refl 2566
law 2703
subst 2702 11 16 2264 2704
subst 2649 2691 2660 2701 2705
subst 2649 2660 2661 2690 2706
subst 2650 2006 96 2659 2707
subst 2649 97 20 2472 2708
mp 2646 2647 2709
intro 2710
mp 2645 241 2711
intro 2712
gen 2713
mp 100 241 2714
intro 2715
dne 2716
mp 2641 241 2717
intro 2718
gen 2719
mp 100 241 2720
intro 2721
dne 2722
intro 2723
intro 2724
gen 2725
gen 2726
gen 2727
mp 110 2637 2728
intro 2729
= 794 0
spec 90 1 241
= 2088 0
subst 2733 8 0 241 796
mp 2731 2732 2734
intro 2735
intro 2736
gen 2737
gen 2738
mp 95 2730 2739
intro 2740
spec 84 0 241
mp 6 2742 1873
intro 2743
gen 2744
mp 87 2741 2745
intro 2746
* 184 8
= 2748 0
* 0 21
* 8 184
= 2751 0
* 0 20
+ 2753 64
* 8 96
* 8 20
+ 2755 2756
= 2757 0
+ 70 64
+ 1669 2756
= 2760 1671
spec 66 0 241
spec 65 8 2762
refl 2759
law 2764
subst 2761 64 59 2763 2765
+ 0 2756
= 2757 2767
spec 65 20 2762
refl 2754
law 2770
subst 2768 2753 70 2769 2771
subst 2758 2759 77 2766 2772
* 8 97
+ 2755 59
= 2774 2775
spec 74 0 241
spec 73 20 2777
spec 2776 8 2778
subst 2752 2754 77 2773 2779
* 184 0
* 0 184
= 2781 2782
spec 66 21 241
spec 2783 0 2784
subst 2749 2750 77 2780 2785
gen 2786
gen 2787
gen 2788
mp 81 2747 2789
intro 2790
* 20 2235
* 20 147
+ 69 2793
= 2792 2794
imp 72 2795
all 2796
* 8 2
* 8 1
+ 59 2799
= 2798 2800
ind 72
* 20 794
= 2803 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2807 2808
* 20 1
= 0 2810
mul0 8
law 2812
refl 2799
law 2814
subst 2811 2799 1 2813 2815
refl 2806
law 2817
subst 2809 1 2799 2816 2818
= 0 2807
add0 59
law 2821
subst 2820 2806 59 2822 2818
subst 2805 2806 2800 2819 2823
= 2803 70
refl 2798
law 2826
subst 2825 2 0 641 2827
subst 2804 59 2800 2824 2828
mp 2801 2802 2829
* 96 2249
= 2831 0
* 20 12
s 21
* 96 2834
= 2835 0
+ 68 20
* 96 21
+ 2838 96
= 2839 0
+ 71 20
* 96 20
+ 2842 1669
+ 2843 96
= 2844 0
+ 70 20
+ 69 2846
+ 1669 96
+ 2842 2848
+ 2842 0
= 2849 2850
* 96 9
= 0 2852
mulS 20 0
law 2854
refl 2793
law 2856
subst 2853 2793 2846 2855 2857
refl 2847
law 2859
subst 2851 2846 2793 2858 2860
+ 2843 0
+ 2842 1671
= 2862 2863
* 111 96
+ 2865 8
+ 2866 0
+ 2865 11
= 2867 2868
all 2869
spec 26 69 241
spec 2870 70 2871
spec 2864 20 2872
subst 2845 2847 2794 2861 2873
= 2839 1911
refl 2837
law 2876
subst 2875 68 71 241 2877
subst 2840 2841 2794 2874 2878
mulS 20 11
law 2880
subst 2836 2837 2794 2879 2881
* 96 0
= 2831 2883
addS 8 0
law 2885
refl 2792
law 2887
subst 2884 2235 12 2886 2888
subst 2832 2833 2794 2882 2889
intro 2890
gen 2891
mp 2797 2830 2892
gen 2893
gen 2894
mp 75 2791 2895
intro 2896
* 8 147
* 147 8
= 2898 2899
imp 65 2900
all 2901
* 0 1
= 2903 51
ind 65
= 2799 0
= 0 328
refl 51
law 2908
subst 2907 51 1 808 2909
mul0 0
law 2911
subst 2906 1 51 2910 2912
mp 2904 2905 2913
* 20 9
= 2915 0
+ 59 8
+ 69 20
= 2918 0
+ 64 8
* 9 20
= 0 2921
spec 62 0 241
spec 61 8 2923
refl 2899
law 2925
subst 2922 2899 2920 2924 2926
= 2918 45
refl 2917
law 2929
subst 2928 59 64 241 2930
subst 2919 2920 2899 2927 2931
mulS 8 0
law 2933
subst 2916 2917 2899 2932 2934
intro 2935
gen 2936
mp 2902 2914 2937
gen 2938
mp 67 2897 2939
intro 2940
* 9 147
+ 2898 147
= 2942 2943
imp 61 2944
all 2945
* 147 1
+ 2903 1
= 2947 2948
ind 61
* 9 1
= 2951 0
+ 2799 1
= 0 2953
add0 2903
law 2955
refl 2948
law 2957
subst 2954 2948 2903 2956 2958
= 0 2799
refl 2903
law 2961
subst 2960 2903 1 2912 2962
subst 912 2903 2948 2959 2963
mul0 147
law 2965
subst 2952 1 2948 2964 2966
mp 2949 2950 2967
* 130 9
= 2969 0
+ 58 9
* 130 8
+ 2972 130
= 2973 0
+ 60 9
+ 69 8
+ 2976 130
= 2977 0
+ 60 8
s 2979
+ 2976 20
s 2981
= 2982 0
+ 2917 0
s 2984
+ 2918 8
s 2986
= 2987 0
+ 2917 147
+ 2918 9
= 2990 2237
= 0 2915
refl 2898
law 2993
subst 2992 2898 2917 2934 2994
refl 2989
law 2996
subst 2991 2917 2898 2995 2997
= 0 2990
addS 2917 0
law 3000
subst 2999 2989 2985 3001 2997
subst 2988 2989 2943 2998 3002
= 2982 147
+ 2976 0
+ 2808 8
= 3005 3006
+ 2842 8
+ 3008 0
+ 2850 8
= 3009 3010
all 3011
spec 32 59 241
spec 3012 0 3013
spec 3007 8 3014
refl 2980
law 3016
subst 3004 2979 2984 3015 3017
subst 2983 2985 2943 3003 3018
addS 60 8
law 3020
subst 2978 2980 2943 3019 3021
= 2973 2241
refl 2971
law 3024
subst 3023 58 60 241 3025
subst 2974 2975 2943 3022 3026
mulS 9 0
law 3028
subst 2970 2971 2943 3027 3029
intro 3030
gen 3031
mp 2946 2968 3032
gen 3033
mp 63 2941 3034
intro 3035
* 54 147
= 3037 147
imp 56 3038
all 3039
* 54 1
= 3041 1
ind 56
mul0 54
law 3044
mp 3042 3043 3045
* 54 9
= 3047 0
= 331 0
s 740
s 694
= 3051 0
s 55
s 322
= 3054 147
refl 3053
law 3056
subst 3055 55 0 241 3057
= 3051 147
add0 55
law 3060
refl 3050
law 3062
subst 3059 740 55 3061 3063
subst 3052 3053 147 3058 3064
addS 55 1
law 3066
subst 3049 3050 147 3065 3067
mulS 54 0
law 3069
subst 3048 427 147 3068 3070
intro 3071
gen 3072
mp 3040 3046 3073
mp 57 3036 3074
intro 3075
* 1 147
= 3077 1
imp 52 3078
all 3079
* 1 1
= 3081 1
ind 52
mul0 1
law 3084
mp 3082 3083 3085
* 1 9
= 3087 0
= 522 0
add0 51
law 3090
subst 3089 51 1 241 3091
mulS 1 0
law 3093
subst 3088 577 1 3092 3094
intro 3095
gen 3096
mp 3080 3086 3097
mp 53 3076 3098
intro 3099
= 97 28
= 96 20
imp 3101 3102
= 112 11
= 111 8
imp 3104 3105
all 3106
spec 43 20 241
spec 3107 8 3108
spec 3103 0 3109
= 119 0
= 2345 0
spec 17 8 1888
subst 3112 16 11 3113 241
subst 3111 45 11 3114 2388
mp 39 3110 3115
intro 3116
gen 3117
gen 3118
gen 3119
mp 50 3100 3120
intro 3121
+ 20 147
= 3123 2235
imp 3124 40
imp 41 3125
all 3126
= 794 2
imp 3128 88
ind 41
subst 2733 2 0 641 241
subst 183 794 0 3131 2254
intro 3132
mp 3129 3130 3133
= 2340 12
inj 28 11
law 3136
+ 96 9
= 3138 0
subst 3139 2235 12 2886 241
= 0 3138
addS 20 0
law 3142
refl 3123
law 3144
subst 3141 3123 2340 3143 3145
subst 2343 3123 12 3140 3146
mp 3135 3137 3147
mp 39 241 3148
intro 3149
intro 3150
gen 3151
mp 3127 3134 3152
gen 3153
gen 3154
mp 44 3122 3155
intro 3156
+ 96 21
= 3158 0
+ 184 8
= 3160 0
+ 1905 0
+ 1906 0
+ 20 97
= 3163 3164
spec 2523 20 2524
spec 3165 0 3166
= 3160 16
spec 2356 8 2357
refl 22
law 3170
subst 3168 21 1905 3169 3171
subst 3161 3162 34 3167 3172
= 0 3160
+ 184 0
+ 96 28
= 3175 3176
= 2661 2566
all 3178
spec 26 20 241
spec 3179 8 3180
spec 3177 0 3181
subst 3174 22 23 3182 3171
subst 3159 22 34 3173 3183
gen 3184
gen 3185
gen 3186
mp 38 3157 3187
intro 3188
+ 20 16
+ 119 20
= 0 3191
spec 3179 0 3180
spec 2522 8 3193
refl 29
law 3195
subst 3192 29 3190 3194 3196
= 3158 97
refl 23
law 3199
subst 3198 11 16 2264 3200
subst 3159 3190 29 3197 3201
subst 3161 23 29 3202 3182
gen 3203
gen 3204
gen 3205
mp 33 3189 3206
intro 3207
+ 21 147
+ 20 2235
= 3209 3210
imp 24 3211
all 3212
+ 11 1
+ 8 2
= 3214 3215
ind 24
+ 21 1
= 3218 0
= 21 28
= 0 794
refl 2
law 3222
subst 3221 2 0 641 3223
refl 11
law 3225
subst 3220 0 2 3224 3226
add0 11
law 3228
subst 3219 11 3215 3227 3229
mp 3216 3217 3230
+ 184 9
= 3232 0
s 22
s 3160
= 3235 0
s 23
s 3158
= 3238 0
+ 20 12
+ 96 2834
= 3241 97
= 0 2249
subst 3243 2235 12 2886 2310
refl 3240
law 3245
subst 3242 12 2235 3244 3246
= 0 3241
addS 20 11
law 3249
subst 3248 3240 3237 3250 3246
subst 3239 3240 3210 3247 3251
= 3235 147
refl 3234
law 3254
subst 3253 22 23 241 3255
subst 3236 3237 3210 3252 3256
addS 21 0
law 3258
subst 3233 3234 3210 3257 3259
intro 3260
gen 3261
mp 3213 3231 3262
gen 3263
gen 3264
mp 27 3208 3265
intro 3266
+ 147 8
= 2235 3268
imp 17 3269
all 3270
= 2 5
ind 17
= 0 788
refl 5
law 3275
subst 3274 5 0 1873 3276
subst 2731 0 5 3277 641
mp 3272 3273 3278
= 2834 0
s 16
+ 9 20
= 0 3282
spec 14 0 241
spec 13 8 3284
refl 3268
law 3286
subst 3283 3268 3281 3285 3287
= 2834 147
refl 12
law 3290
subst 3289 11 16 241 3291
subst 3280 3281 3268 3288 3292
subst 2250 12 3268 3293 2886
intro 3294
gen 3295
mp 3271 3279 3296
gen 3297
mp 19 3267 3298
intro 3299
s 2235
= 1227 3301
imp 13 3302
all 3303
+ 147 1
= 3305 1890
ind 13
= 1557 0
subst 2202 0 2 3224 2224
add0 147
law 3310
subst 3308 147 1890 3309 3311
mp 3306 3307 3312
s 12
s 2834
= 3315 147
refl 3314
law 3317
subst 3316 12 2235 3244 3318
= 259 147
refl 313
law 3321
subst 3320 10 12 241 3322
subst 934 3314 3301 3319 3323
addS 9 0
law 3325
subst 1238 313 3301 3324 3326
intro 3327
gen 3328
mp 3304 3313 3329
gen 3330
mp 15 3300 3331
intro 3332
+ 1 147
= 3334 147
imp 6 3335
all 3336
ind 6
mp 576 3338 647
+ 1 9
= 3340 0
s 5
s 788
= 3343 147
refl 3342
law 3345
subst 3344 5 0 241 3346
addS 1 0
law 3348
subst 3341 3342 147 3347 3349
intro 3350
gen 3351
mp 3337 3339 3352
mp 7 3333 3353
intro 3354
gen 641
mp 4 3355 3356"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ n0)) → False)) → False) → ((n1 + (Nat.succ 0)) = (Nat.succ n0))) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = (Nat.succ n0))) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ n0))) → ((n1 + (Nat.succ 0)) = (Nat.succ n0))) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = (Nat.succ n0)))) → (n1 = n0)))) :=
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
