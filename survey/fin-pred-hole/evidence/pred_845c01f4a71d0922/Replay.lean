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
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
z
s 11
+ 10 12
v n3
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
v n5
s 27
+ 28 2
= 29 14
imp 30 6
all 31
imp 32 6
+ 2 12
v n2
= 34 35
imp 33 36
+ 14 2
= 38 27
imp 39 6
all 40
imp 41 6
= 2 35
imp 42 43
imp 44 6
imp 37 45
imp 46 6
+ 0 2
= 48 27
imp 49 6
all 50
imp 51 6
= 17 14
imp 53 6
all 54
imp 55 6
+ 35 2
= 57 10
imp 58 6
all 59
imp 60 6
imp 56 61
imp 52 62
imp 47 63
imp 26 64
all 65
all 66
all 67
all 68
all 69
all 70"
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
s 202
+ 224 0
= 225 111
imp 226 83
all 227
imp 228 83
+ 8 54
= 230 96
imp 229 231
= 112 202
imp 233 83
all 234
imp 235 83
= 8 96
imp 236 237
s 203
+ 239 0
= 240 96
imp 241 83
all 242
imp 243 83
+ 0 54
= 245 20
imp 244 246
= 97 203
imp 248 83
all 249
imp 250 83
= 0 20
imp 251 252
imp 229 83
hyp
imp 244 83
imp 174 83
spec 180 0 255
spec 179 8 258
+ 96 111
+ 260 8
+ 261 20
s 262
+ 263 0
= 264 262
imp 265 83
all 266
imp 267 83
+ 20 96
+ 269 0
+ 270 8
spec 143 271 255
+ 117 96
+ 273 9
+ 274 0
= 275 262
imp 276 83
all 277
imp 278 83
= 264 274
imp 280 83
all 281
imp 282 83
+ 111 203
+ 284 20
+ 285 96
s 286
+ 287 0
+ 203 96
+ 289 111
+ 290 130
= 288 291
imp 292 83
all 293
imp 294 83
+ 291 0
= 296 8
imp 297 83
all 298
imp 299 83
= 288 8
imp 301 83
all 302
imp 303 83
imp 300 304
imp 295 305
+ 203 202
+ 307 96
+ 308 111
s 309
+ 310 0
= 311 20
imp 312 83
all 313
imp 314 83
= 311 8
imp 316 83
all 317
imp 318 83
imp 92 319
imp 315 320
all 321
+ 119 20
+ 323 147
s 271
spec 109 325 255
spec 322 324 326
spec 306 271 327
+ 325 1
= 329 324
spec 281 1 255
+ 263 1
= 332 0
* 54 8
* 54 20
* 54 96
* 1 111
* 1 203
+ 338 54
+ 337 339
+ 336 340
+ 335 341
+ 334 342
+ 55 343
= 0 274
= 274 0
+ 338 1
+ 337 347
+ 336 348
+ 335 349
+ 334 350
+ 51 351
* 1 8
* 1 96
+ 354 340
+ 195 355
+ 353 356
+ 55 357
+ 352 358
+ 351 357
= 360 343
+ 1 54
= 362 54
* 54 111
* 1 202
+ 365 1
+ 338 366
+ 364 367
+ 336 368
+ 335 369
+ 365 54
+ 338 371
+ 337 372
+ 354 373
+ 195 374
+ 370 375
+ 364 372
+ 336 377
+ 335 378
= 376 379
+ 51 370
+ 55 375
+ 381 382
+ 55 379
= 383 384
imp 380 385
imp 363 386
* 54 203
v n7
* 1 389
+ 390 1
+ 365 391
+ 388 392
+ 364 393
+ 336 394
+ 390 54
+ 365 396
+ 338 397
+ 337 398
+ 354 399
+ 395 400
= 401 8
+ 51 395
+ 55 400
+ 403 404
+ 55 8
= 405 406
imp 402 407
imp 363 408
all 409
= 362 20
* 54 202
v n8
* 1 413
+ 414 1
+ 390 415
+ 412 416
+ 388 417
+ 364 418
+ 414 54
+ 390 420
+ 365 421
+ 338 422
+ 337 423
+ 419 424
= 425 8
+ 51 419
+ 55 424
+ 427 428
= 429 213
imp 426 430
imp 411 431
all 432
all 433
* 54 389
v n9
* 1 436
+ 437 1
+ 414 438
+ 435 439
+ 412 440
+ 388 441
+ 442 96
= 443 8
+ 51 442
+ 55 96
+ 445 446
= 447 213
imp 444 448
imp 411 449
all 450
all 451
all 452
+ 51 111
+ 454 446
= 455 213
imp 207 456
imp 411 457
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
spec 222 1 255
spec 473 54 474
spec 462 351 475
spec 453 357 476
spec 434 54 477
spec 410 343 478
spec 387 0 479
spec 6 54 255
mp 363 480 481
+ 350 356
= 483 342
+ 54 1
= 485 54
+ 369 374
= 487 378
+ 55 369
+ 51 374
+ 489 490
+ 55 378
= 491 492
imp 488 493
imp 486 494
+ 394 399
= 496 8
+ 55 394
+ 51 399
+ 498 499
= 500 406
imp 497 501
imp 486 502
all 503
= 485 20
+ 418 423
= 506 8
+ 55 418
+ 51 423
+ 508 509
= 510 213
imp 507 511
imp 505 512
all 513
all 514
+ 441 96
= 516 8
+ 55 441
+ 51 96
+ 518 519
= 520 213
imp 517 521
imp 505 522
all 523
all 524
all 525
+ 55 111
+ 527 519
= 528 213
imp 207 529
imp 505 530
all 531
all 532
all 533
all 534
+ 54 203
= 536 20
+ 527 211
= 538 213
imp 207 539
imp 537 540
all 541
all 542
all 543
all 544
all 545
spec 222 54 255
spec 546 1 547
spec 535 350 548
spec 526 356 549
spec 515 54 550
spec 504 342 551
spec 495 8 552
spec 3 54 255
mp 486 553 554
+ 349 355
= 556 341
+ 368 373
= 558 377
+ 55 368
+ 51 373
+ 560 561
+ 55 377
= 562 563
imp 559 564
imp 486 565
+ 393 398
= 567 8
+ 55 393
+ 51 398
+ 569 570
= 571 406
imp 568 572
imp 486 573
all 574
+ 417 422
= 576 8
+ 55 417
+ 51 422
+ 578 579
= 580 213
imp 577 581
imp 505 582
all 583
all 584
+ 440 96
= 586 8
+ 55 440
+ 588 519
= 589 213
imp 587 590
imp 505 591
all 592
all 593
all 594
spec 535 349 548
spec 595 355 596
spec 585 54 597
spec 575 341 598
spec 566 20 599
mp 486 600 554
+ 348 340
= 602 340
+ 367 372
= 604 372
+ 55 367
+ 51 372
+ 606 607
+ 55 372
= 608 609
imp 605 610
imp 486 611
+ 392 397
= 613 8
+ 55 392
+ 51 397
+ 615 616
= 617 406
imp 614 618
imp 486 619
all 620
+ 416 421
= 622 8
+ 55 416
+ 51 421
+ 624 625
= 626 213
imp 623 627
imp 505 628
all 629
all 630
+ 439 96
= 632 8
+ 55 439
+ 634 519
= 635 213
imp 633 636
imp 505 637
all 638
all 639
all 640
spec 535 348 548
spec 641 340 642
spec 631 54 643
spec 621 340 644
spec 612 96 645
mp 486 646 554
+ 347 339
= 648 339
+ 1 1
= 650 1
+ 366 371
= 652 371
+ 51 366
+ 51 371
+ 654 655
= 656 655
imp 653 657
imp 651 658
+ 391 396
= 660 8
+ 51 391
+ 51 396
+ 662 663
+ 51 8
= 664 665
imp 661 666
imp 651 667
all 668
= 650 20
+ 415 420
= 671 8
+ 51 415
+ 51 420
+ 673 674
= 675 213
imp 672 676
imp 670 677
all 678
all 679
+ 438 96
= 681 8
+ 51 438
+ 683 519
= 684 213
imp 682 685
imp 670 686
all 687
all 688
all 689
+ 454 519
= 691 213
imp 207 692
imp 670 693
all 694
all 695
all 696
all 697
spec 473 1 474
spec 698 347 699
spec 690 339 700
spec 680 1 701
spec 669 339 702
spec 659 111 703
spec 3 1 255
mp 651 704 705
+ 51 1
+ 51 54
+ 707 708
= 709 708
imp 363 710
imp 651 711
= 362 8
= 709 665
imp 713 714
imp 651 715
all 716
= 709 213
imp 713 718
imp 670 719
all 720
all 721
+ 1 96
= 723 8
+ 707 519
= 725 213
imp 724 726
imp 670 727
all 728
all 729
all 730
spec 698 1 699
spec 731 54 732
spec 722 1 733
spec 717 54 734
spec 712 203 735
mp 651 736 705
mp 363 737 481
mp 649 706 738
mp 603 647 739
mp 557 601 740
mp 484 555 741
mp 361 482 742
= 147 358
= 323 352
+ 353 370
= 273 746
= 9 0
+ 746 0
= 274 749
imp 748 750
imp 747 751
= 290 8
= 130 0
= 291 11
imp 754 755
imp 753 756
all 757
+ 202 111
+ 759 203
= 760 8
+ 760 20
= 762 11
imp 183 763
imp 761 764
all 765
all 766
spec 190 323 255
spec 767 147 768
spec 758 352 769
spec 752 358 770
= 273 0
+ 195 349
+ 334 773
+ 51 774
+ 354 348
+ 335 776
+ 353 777
+ 51 778
+ 775 779
+ 774 778
= 781 351
+ 354 368
+ 335 783
+ 337 367
+ 336 785
+ 195 786
+ 784 787
= 788 370
+ 51 784
+ 51 787
+ 790 791
= 792 381
imp 789 793
imp 651 794
+ 337 393
+ 336 796
+ 338 392
+ 364 798
+ 354 799
+ 797 800
= 801 8
+ 51 797
+ 51 800
+ 803 804
= 805 665
imp 802 806
imp 651 807
all 808
+ 338 417
+ 364 810
+ 365 416
+ 388 812
+ 337 813
+ 811 814
= 815 8
+ 51 811
+ 51 814
+ 817 818
= 819 213
imp 816 820
imp 670 821
all 822
all 823
+ 365 440
+ 388 825
+ 826 96
= 827 8
+ 51 826
+ 829 519
= 830 213
imp 828 831
imp 670 832
all 833
all 834
all 835
spec 698 774 699
spec 836 778 837
spec 824 1 838
spec 809 351 839
spec 795 0 840
mp 651 841 705
+ 773 777
= 843 350
+ 783 786
= 845 369
+ 55 783
+ 51 786
+ 847 848
= 849 489
imp 846 850
imp 486 851
+ 796 799
= 853 8
+ 55 796
+ 51 799
+ 855 856
= 857 406
imp 854 858
imp 486 859
all 860
+ 810 813
= 862 8
+ 55 810
+ 51 813
+ 864 865
= 866 213
imp 863 867
imp 505 868
all 869
all 870
+ 825 96
= 872 8
+ 55 825
+ 874 519
= 875 213
imp 873 876
imp 505 877
all 878
all 879
all 880
spec 535 773 548
spec 881 777 882
spec 871 54 883
spec 861 350 884
spec 852 8 885
mp 486 886 554
+ 349 776
= 888 349
+ 368 785
= 890 368
+ 51 368
+ 55 785
+ 892 893
= 894 560
imp 891 895
imp 363 896
+ 393 798
= 898 8
+ 51 393
+ 55 798
+ 900 901
= 902 406
imp 899 903
imp 363 904
all 905
+ 417 812
= 907 8
+ 51 417
+ 55 812
+ 909 910
= 911 213
imp 908 912
imp 411 913
all 914
all 915
+ 51 440
+ 917 446
= 918 213
imp 587 919
imp 411 920
all 921
all 922
all 923
spec 462 349 475
spec 924 776 925
spec 916 54 926
spec 906 349 927
spec 897 20 928
mp 363 929 481
+ 348 348
= 931 348
+ 367 367
= 933 367
+ 51 367
+ 606 935
= 936 606
imp 934 937
imp 486 938
+ 392 392
= 940 8
+ 51 392
+ 615 942
= 943 406
imp 941 944
imp 486 945
all 946
+ 416 416
= 948 8
+ 51 416
+ 624 950
= 951 213
imp 949 952
imp 505 953
all 954
all 955
spec 641 348 642
spec 956 54 957
spec 947 348 958
spec 939 96 959
mp 486 960 554
+ 347 347
= 962 347
+ 366 366
= 964 366
+ 654 654
= 966 654
imp 965 967
imp 651 968
+ 391 391
= 970 8
+ 662 662
= 972 665
imp 971 973
imp 651 974
all 975
+ 415 415
= 977 8
+ 673 673
= 979 213
imp 978 980
imp 670 981
all 982
all 983
spec 690 347 700
spec 984 1 985
spec 976 347 986
spec 969 111 987
mp 651 988 705
+ 707 707
= 990 707
imp 651 991
imp 651 992
= 650 8
= 990 665
imp 994 995
imp 651 996
all 997
= 990 213
imp 994 999
imp 670 1000
all 1001
all 1002
spec 731 1 732
spec 1003 1 1004
spec 998 1 1005
spec 993 203 1006
mp 651 1007 705
mp 651 1008 705
mp 963 989 1009
mp 932 961 1010
mp 889 930 1011
mp 844 887 1012
mp 782 842 1013
= 20 779
= 119 775
+ 353 784
= 117 1017
= 96 0
+ 1017 0
= 273 1020
imp 1019 1021
imp 1018 1022
= 289 8
= 111 0
= 290 11
imp 1025 1026
imp 1024 1027
all 1028
= 759 8
+ 759 20
= 1031 11
imp 183 1032
imp 1030 1033
all 1034
all 1035
spec 190 119 255
spec 1036 20 1037
spec 1029 775 1038
spec 1023 779 1039
= 117 0
+ 353 773
+ 51 1042
+ 195 776
+ 334 1044
+ 51 1045
+ 1043 1046
+ 1042 1045
= 1048 774
+ 195 783
+ 354 785
+ 335 1051
+ 1050 1052
= 1053 784
+ 51 1050
+ 51 1052
+ 1055 1056
= 1057 790
imp 1054 1058
imp 651 1059
+ 354 796
+ 337 798
+ 336 1062
+ 1061 1063
= 1064 8
+ 51 1061
+ 51 1063
+ 1066 1067
= 1068 665
imp 1065 1069
imp 651 1070
all 1071
+ 337 810
+ 338 812
+ 364 1074
+ 1073 1075
= 1076 8
+ 51 1073
+ 51 1075
+ 1078 1079
= 1080 213
imp 1077 1081
imp 670 1082
all 1083
all 1084
+ 338 825
+ 1086 96
= 1087 8
+ 51 1086
+ 1089 519
= 1090 213
imp 1088 1091
imp 670 1092
all 1093
all 1094
all 1095
spec 698 1042 699
spec 1096 1045 1097
spec 1085 1 1098
spec 1072 774 1099
spec 1060 0 1100
mp 651 1101 705
+ 773 1044
= 1103 773
+ 783 1051
= 1105 783
+ 51 783
+ 55 1051
+ 1107 1108
= 1109 847
imp 1106 1110
imp 363 1111
+ 796 1062
= 1113 8
+ 51 796
+ 55 1062
+ 1115 1116
= 1117 406
imp 1114 1118
imp 363 1119
all 1120
+ 810 1074
= 1122 8
+ 51 810
+ 55 1074
+ 1124 1125
= 1126 213
imp 1123 1127
imp 411 1128
all 1129
all 1130
+ 51 825
+ 1132 446
= 1133 213
imp 873 1134
imp 411 1135
all 1136
all 1137
all 1138
spec 462 773 475
spec 1139 1044 1140
spec 1131 54 1141
spec 1121 773 1142
spec 1112 8 1143
mp 363 1144 481
+ 51 785
+ 892 1146
= 1147 892
imp 891 1148
imp 651 1149
+ 51 798
+ 900 1151
= 1152 665
imp 899 1153
imp 651 1154
all 1155
+ 51 812
+ 909 1157
= 1158 213
imp 908 1159
imp 670 1160
all 1161
all 1162
+ 917 519
= 1164 213
imp 587 1165
imp 670 1166
all 1167
all 1168
all 1169
spec 698 349 699
spec 1170 776 1171
spec 1163 1 1172
spec 1156 349 1173
spec 1150 20 1174
mp 651 1175 705
mp 889 1176 1011
mp 1104 1145 1177
mp 1049 1102 1178
= 8 1046
= 96 1043
+ 353 1050
= 111 1182
+ 1182 0
= 117 1184
imp 183 1185
imp 1183 1186
= 203 8
= 289 11
imp 1019 1189
imp 1188 1190
all 1191
= 202 8
+ 202 20
= 1194 11
imp 183 1195
imp 1193 1196
all 1197
all 1198
spec 190 96 255
spec 1199 8 1200
spec 1192 1043 1201
spec 1187 1046 1202
= 0 1182
= 1182 0
spec 6 96 255
+ 1 1042
+ 1 1050
= 1208 5
= 1050 0
+ 1 773
+ 1 783
= 1212 5
= 783 0
+ 1 349
+ 1 368
= 1216 5
= 368 0
+ 96 1
add0 96
law 1220
+ 96 348
+ 111 367
= 1223 112
= 367 0
add0 1
law 1226
+ 1 347
+ 1 366
= 1229 5
= 366 0
= 366 2
spec 52 203 255
refl 347
law 1234
subst 1232 338 1 1233 1235
subst 1231 650 1 1227 1236
refl 1228
law 1238
subst 1230 347 1 1237 1239
+ 0 366
= 367 1241
spec 52 111 255
refl 348
law 1244
subst 1242 337 1 1243 1245
subst 1225 1228 650 1240 1246
subst 1225 650 1 1227 1247
refl 1222
law 1249
subst 1224 348 1 1248 1250
+ 0 367
= 368 1252
spec 56 96 255
refl 349
law 1255
subst 1253 336 96 1254 1256
subst 1218 1222 1219 1251 1257
subst 1218 1219 96 1221 1258
refl 1215
law 1260
subst 1217 349 96 1259 1261
+ 0 368
= 783 1263
spec 52 20 255
refl 773
law 1266
subst 1264 195 1 1265 1267
subst 1214 1215 723 1262 1268
subst 1214 723 96 1206 1269
refl 1211
law 1271
subst 1213 773 96 1270 1272
+ 0 783
= 1050 1274
spec 52 8 255
refl 1042
law 1277
subst 1275 353 1 1276 1278
subst 1210 1211 723 1273 1279
subst 1210 723 96 1206 1280
refl 1207
law 1282
subst 1209 1042 96 1281 1283
+ 0 1050
= 1182 1285
spec 52 0 255
refl 1043
law 1288
subst 1286 51 1 1287 1289
subst 1205 1207 723 1284 1290
subst 1205 723 96 1206 1291
subst 1204 1043 96 1292 1289
mp 1181 1203 1293
+ 353 1052
= 0 1295
= 1295 0
+ 1 8
spec 6 8 255
+ 1 1045
+ 1 1052
= 1301 5
= 1052 0
+ 8 1
add0 8
law 1305
+ 8 1044
+ 20 1051
= 1308 28
= 1051 0
+ 1 776
+ 1 785
= 1312 5
= 785 0
+ 1 348
+ 1 367
= 1316 5
refl 1315
law 1318
subst 1317 348 1 1248 1319
= 785 1252
spec 52 96 255
refl 776
law 1323
subst 1321 354 1 1322 1324
subst 1314 1315 650 1320 1325
subst 1314 650 1 1227 1326
refl 1311
law 1328
subst 1313 776 1 1327 1329
+ 0 785
= 1051 1331
refl 1044
law 1333
subst 1332 195 1 1265 1334
subst 1310 1311 650 1330 1335
subst 1310 650 1 1227 1336
refl 1307
law 1338
subst 1309 1044 1 1337 1339
+ 0 1051
= 1052 1341
spec 56 8 255
refl 1045
law 1344
subst 1342 334 8 1343 1345
subst 1303 1307 1304 1340 1346
subst 1303 1304 8 1306 1347
refl 1300
law 1349
subst 1302 1045 8 1348 1350
+ 0 1052
= 1295 1352
refl 1046
law 1354
subst 1353 51 1 1287 1355
subst 1297 1300 1298 1351 1356
subst 1297 1298 8 1299 1357
subst 1296 1046 8 1358 1355
mp 1180 1294 1359
subst 1041 1047 775 1179 1360
mp 1016 1040 1361
+ 353 787
= 0 1363
= 1363 0
+ 1 20
spec 6 20 255
+ 1 778
+ 1 787
= 1369 5
= 787 0
+ 1 777
+ 1 786
= 1373 5
= 786 0
+ 20 1
add0 20
law 1377
+ 20 776
+ 96 785
= 1380 97
refl 1379
law 1382
subst 1381 776 1 1327 1383
= 786 1331
spec 56 20 255
refl 777
law 1387
subst 1385 335 20 1386 1388
subst 1375 1379 1376 1384 1389
subst 1375 1376 20 1378 1390
refl 1372
law 1392
subst 1374 777 20 1391 1393
+ 0 786
= 787 1395
refl 778
law 1397
subst 1396 353 1 1276 1398
subst 1371 1372 1366 1394 1399
subst 1371 1366 20 1367 1400
refl 1368
law 1402
subst 1370 778 20 1401 1403
+ 0 787
= 1363 1405
refl 779
law 1407
subst 1406 51 1 1287 1408
subst 1365 1368 1366 1404 1409
subst 1365 1366 20 1367 1410
subst 1364 779 20 1411 1408
mp 1015 1362 1412
subst 772 780 352 1014 1413
mp 745 771 1414
+ 54 8
= 1416 0
+ 51 357
+ 353 1044
+ 55 1419
+ 1418 1420
+ 357 1419
= 1422 357
+ 195 1051
+ 375 1424
= 1425 375
+ 51 375
+ 55 1424
+ 1427 1428
= 1429 382
imp 1426 1430
imp 363 1431
+ 354 1062
+ 400 1433
= 1434 8
+ 51 400
+ 55 1433
+ 1436 1437
= 1438 406
imp 1435 1439
imp 363 1440
all 1441
+ 337 1074
+ 424 1443
= 1444 8
+ 51 424
+ 55 1443
+ 1446 1447
= 1448 213
imp 1445 1449
imp 411 1450
all 1451
all 1452
+ 437 54
+ 414 1454
+ 390 1455
+ 365 1456
+ 338 1457
+ 1458 96
= 1459 8
+ 51 1458
+ 1461 446
= 1462 213
imp 1460 1463
imp 411 1464
all 1465
all 1466
all 1467
spec 462 357 475
spec 1468 1419 1469
spec 1453 54 1470
spec 1442 357 1471
spec 1432 0 1472
mp 363 1473 481
+ 356 1044
= 1475 356
+ 374 1051
= 1477 374
+ 51 1051
+ 490 1479
= 1480 490
imp 1478 1481
imp 651 1482
+ 399 1062
= 1484 8
+ 51 1062
+ 499 1486
= 1487 665
imp 1485 1488
imp 651 1489
all 1490
+ 423 1074
= 1492 8
+ 51 1074
+ 509 1494
= 1495 213
imp 1493 1496
imp 670 1497
all 1498
all 1499
+ 1457 96
= 1501 8
+ 51 1457
+ 1503 519
= 1504 213
imp 1502 1505
imp 670 1506
all 1507
all 1508
all 1509
spec 698 356 699
spec 1510 1044 1511
spec 1500 1 1512
spec 1491 356 1513
spec 1483 8 1514
mp 651 1515 705
+ 355 776
= 1517 355
+ 373 785
= 1519 373
+ 561 1146
= 1521 561
imp 1520 1522
imp 651 1523
+ 398 798
= 1525 8
+ 570 1151
= 1527 665
imp 1526 1528
imp 651 1529
all 1530
+ 422 812
= 1532 8
+ 579 1157
= 1534 213
imp 1533 1535
imp 670 1536
all 1537
all 1538
+ 1456 96
= 1540 8
+ 51 1456
+ 1542 519
= 1543 213
imp 1541 1544
imp 670 1545
all 1546
all 1547
all 1548
spec 698 355 699
spec 1549 776 1550
spec 1539 1 1551
spec 1531 355 1552
spec 1524 20 1553
mp 651 1554 705
+ 340 348
= 1556 340
+ 372 367
= 1558 372
+ 607 935
= 1560 607
imp 1559 1561
imp 651 1562
+ 397 392
= 1564 8
+ 616 942
= 1566 665
imp 1565 1567
imp 651 1568
all 1569
+ 421 416
= 1571 8
+ 625 950
= 1573 213
imp 1572 1574
imp 670 1575
all 1576
all 1577
+ 1455 96
= 1579 8
+ 51 1455
+ 1581 519
= 1582 213
imp 1580 1583
imp 670 1584
all 1585
all 1586
all 1587
spec 698 340 699
spec 1588 348 1589
spec 1578 1 1590
spec 1570 340 1591
spec 1563 96 1592
mp 651 1593 705
+ 339 347
= 1595 339
+ 371 366
= 1597 371
+ 655 654
= 1599 655
imp 1598 1600
imp 651 1601
+ 396 391
= 1603 8
+ 663 662
= 1605 665
imp 1604 1606
imp 651 1607
all 1608
+ 420 415
= 1610 8
+ 674 673
= 1612 213
imp 1611 1613
imp 670 1614
all 1615
all 1616
+ 1454 96
= 1618 8
+ 51 1454
+ 1620 519
= 1621 213
imp 1619 1622
imp 670 1623
all 1624
all 1625
all 1626
spec 698 339 699
spec 1627 347 1628
spec 1617 1 1629
spec 1609 339 1630
spec 1602 111 1631
mp 651 1632 705
+ 708 707
= 1634 708
imp 486 1635
imp 651 1636
= 485 8
= 1634 665
imp 1638 1639
imp 651 1640
all 1641
= 1634 213
imp 1638 1643
imp 670 1644
all 1645
all 1646
+ 54 96
= 1648 8
+ 708 519
= 1650 213
imp 1649 1651
imp 670 1652
all 1653
all 1654
all 1655
spec 698 54 699
spec 1656 1 1657
spec 1647 1 1658
spec 1642 54 1659
spec 1637 203 1660
mp 651 1661 705
mp 486 1662 554
mp 1596 1633 1663
mp 1557 1594 1664
mp 1518 1555 1665
mp 1476 1516 1666
mp 1423 1474 1667
= 0 1420
= 54 1418
+ 353 375
= 54 1671
+ 1671 0
= 1416 1673
imp 88 1674
imp 1672 1675
= 54 8
+ 54 20
= 1678 11
imp 183 1679
imp 1677 1680
all 1681
all 1682
spec 190 54 255
spec 1683 0 1684
spec 1682 1418 1685
spec 1676 1420 1686
= 54 357
= 54 0
+ 353 0
= 54 1690
imp 1689 1691
spec 200 0 255
spec 199 54 1693
spec 1692 357 1694
= 54 356
= 54 196
imp 1689 1697
+ 354 0
= 8 1699
imp 88 1700
all 1701
spec 200 8 255
spec 1702 54 1703
spec 1698 356 1704
= 54 355
= 54 1699
imp 1689 1707
+ 337 0
= 8 1709
imp 88 1710
all 1711
spec 200 20 255
spec 1712 54 1713
spec 1708 355 1714
= 54 340
= 54 1709
imp 1689 1717
+ 338 0
= 8 1719
imp 88 1720
all 1721
spec 200 96 255
spec 1722 54 1723
spec 1718 340 1724
= 54 339
= 54 1719
imp 1689 1727
+ 365 0
= 8 1729
imp 88 1730
all 1731
spec 200 111 255
spec 1732 54 1733
spec 1728 339 1734
= 54 54
= 54 1729
imp 1689 1737
+ 390 0
= 8 1739
imp 88 1740
all 1741
spec 200 203 255
spec 1742 54 1743
spec 1738 54 1744
refl 54
law 1746
mp 1736 1745 1747
mp 1726 1735 1748
mp 1716 1725 1749
mp 1706 1715 1750
mp 1696 1705 1751
mp 1688 1695 1752
mp 1670 1687 1753
+ 334 1424
= 0 1755
= 1755 0
add0 0
law 1758
+ 0 1419
+ 8 1424
= 1761 11
= 1424 0
+ 1 1044
+ 1 1051
= 1765 5
refl 1764
law 1767
subst 1766 1044 1 1337 1768
= 1424 1341
refl 1419
law 1771
subst 1770 353 1 1276 1772
subst 1763 1764 650 1769 1773
subst 1763 650 1 1227 1774
refl 1760
law 1776
subst 1762 1419 1 1775 1777
+ 0 1424
= 1755 1779
spec 56 0 255
refl 1420
law 1782
subst 1780 55 0 1781 1783
subst 1757 1760 2 1778 1784
subst 1757 2 0 1759 1785
subst 1756 1420 0 1786 1783
mp 1669 1754 1787
subst 1417 1421 358 1668 1788
spec 193 0 255
subst 748 192 358 1789 1790
mp 744 1415 1791
subst 346 359 344 743 1792
refl 324
law 1794
subst 345 324 344 1793 1795
+ 51 1419
+ 344 1797
+ 343 1419
= 1799 343
+ 379 1424
= 1801 379
+ 51 1424
+ 384 1803
= 1804 384
imp 1802 1805
imp 486 1806
+ 388 397
+ 364 1808
+ 336 1809
+ 1810 1433
= 1811 8
+ 55 1810
+ 51 1433
+ 1813 1814
= 1815 406
imp 1812 1816
imp 486 1817
all 1818
+ 412 421
+ 388 1820
+ 364 1821
+ 1822 1443
= 1823 8
+ 55 1822
+ 51 1443
+ 1825 1826
= 1827 213
imp 1824 1828
imp 505 1829
all 1830
all 1831
+ 435 1455
+ 412 1833
+ 388 1834
+ 1835 96
= 1836 8
+ 55 1835
+ 1838 519
= 1839 213
imp 1837 1840
imp 505 1841
all 1842
all 1843
all 1844
spec 535 343 548
spec 1845 1419 1846
spec 1832 54 1847
spec 1819 343 1848
spec 1807 0 1849
mp 486 1850 554
+ 342 1044
= 1852 342
+ 378 1051
= 1854 378
+ 492 1479
= 1856 492
imp 1855 1857
imp 486 1858
+ 1809 1062
= 1860 8
+ 55 1809
+ 1862 1486
= 1863 406
imp 1861 1864
imp 486 1865
all 1866
+ 1821 1074
= 1868 8
+ 55 1821
+ 1870 1494
= 1871 213
imp 1869 1872
imp 505 1873
all 1874
all 1875
+ 1834 96
= 1877 8
+ 55 1834
+ 1879 519
= 1880 213
imp 1878 1881
imp 505 1882
all 1883
all 1884
all 1885
spec 535 342 548
spec 1886 1044 1887
spec 1876 54 1888
spec 1867 342 1889
spec 1859 8 1890
mp 486 1891 554
+ 341 776
= 1893 341
+ 377 785
= 1895 377
+ 563 1146
= 1897 563
imp 1896 1898
imp 486 1899
+ 1808 798
= 1901 8
+ 55 1808
+ 1903 1151
= 1904 406
imp 1902 1905
imp 486 1906
all 1907
+ 1820 812
= 1909 8
+ 55 1820
+ 1911 1157
= 1912 213
imp 1910 1913
imp 505 1914
all 1915
all 1916
+ 1833 96
= 1918 8
+ 55 1833
+ 1920 519
= 1921 213
imp 1919 1922
imp 505 1923
all 1924
all 1925
all 1926
spec 535 341 548
spec 1927 776 1928
spec 1917 54 1929
spec 1908 341 1930
spec 1900 20 1931
mp 486 1932 554
+ 609 935
= 1934 609
imp 1559 1935
imp 486 1936
+ 55 397
+ 1938 942
= 1939 406
imp 1565 1940
imp 486 1941
all 1942
+ 55 421
+ 1944 950
= 1945 213
imp 1572 1946
imp 505 1947
all 1948
all 1949
+ 55 1455
+ 1951 519
= 1952 213
imp 1580 1953
imp 505 1954
all 1955
all 1956
all 1957
spec 535 340 548
spec 1958 348 1959
spec 1950 54 1960
spec 1943 340 1961
spec 1937 96 1962
mp 486 1963 554
mp 1557 1964 1664
mp 1894 1933 1965
mp 1853 1892 1966
mp 1800 1851 1967
= 1 1797
= 325 344
+ 334 379
= 263 1971
= 1 0
+ 1971 0
= 332 1974
imp 1973 1975
imp 1972 1976
= 287 8
+ 287 1
= 1979 11
imp 1973 1980
imp 1978 1981
all 1982
= 310 8
+ 310 20
= 1985 11
imp 183 1986
imp 1984 1987
all 1988
all 1989
spec 190 325 255
spec 1990 1 1991
spec 1983 344 1992
spec 1977 1797 1993
= 263 0
+ 54 271
+ 54 262
= 1997 0
+ 55 351
+ 1418 1999
+ 357 351
= 2001 343
+ 375 370
= 2003 379
+ 55 370
+ 1427 2005
= 2006 384
imp 2004 2007
imp 363 2008
+ 400 395
= 2010 8
+ 55 395
+ 1436 2012
= 2013 406
imp 2011 2014
imp 363 2015
all 2016
+ 424 419
= 2018 8
+ 55 419
+ 1446 2020
= 2021 213
imp 2019 2022
imp 411 2023
all 2024
all 2025
spec 1468 351 1469
spec 2026 54 2027
spec 2017 343 2028
spec 2009 0 2029
mp 363 2030 481
+ 356 350
= 2032 342
+ 374 369
= 2034 378
+ 490 489
= 2036 492
imp 2035 2037
imp 363 2038
+ 399 394
= 2040 8
+ 499 498
= 2042 406
imp 2041 2043
imp 363 2044
all 2045
+ 423 418
= 2047 8
+ 509 508
= 2049 213
imp 2048 2050
imp 411 2051
all 2052
all 2053
+ 1503 446
= 2055 213
imp 1502 2056
imp 411 2057
all 2058
all 2059
all 2060
spec 462 356 475
spec 2061 350 2062
spec 2054 54 2063
spec 2046 342 2064
spec 2039 8 2065
mp 363 2066 481
+ 355 349
= 2068 341
+ 373 368
= 2070 377
+ 561 560
= 2072 563
imp 2071 2073
imp 363 2074
+ 398 393
= 2076 8
+ 570 569
= 2078 406
imp 2077 2079
imp 363 2080
all 2081
+ 422 417
= 2083 8
+ 579 578
= 2085 213
imp 2084 2086
imp 411 2087
all 2088
all 2089
+ 1542 446
= 2091 213
imp 1541 2092
imp 411 2093
all 2094
all 2095
all 2096
spec 462 355 475
spec 2097 349 2098
spec 2090 54 2099
spec 2082 341 2100
spec 2075 20 2101
mp 363 2102 481
+ 607 606
= 2104 609
imp 1559 2105
imp 363 2106
+ 616 615
= 2108 406
imp 1565 2109
imp 363 2110
all 2111
+ 625 624
= 2113 213
imp 1572 2114
imp 411 2115
all 2116
all 2117
+ 1581 446
= 2119 213
imp 1580 2120
imp 411 2121
all 2122
all 2123
all 2124
spec 462 340 475
spec 2125 348 2126
spec 2118 54 2127
spec 2112 340 2128
spec 2107 96 2129
mp 363 2130 481
mp 1557 2131 1664
mp 2069 2103 2132
mp 2033 2067 2133
mp 2002 2031 2134
= 271 1999
= 262 0
= 1997 1673
imp 2137 2138
imp 1672 2139
= 286 0
+ 54 286
= 2142 11
imp 2141 2143
imp 1677 2144
all 2145
spec 1683 271 1684
spec 2146 1418 2147
spec 2140 1999 2148
mp 1670 2149 1753
+ 353 350
+ 55 2151
+ 2152 1046
+ 2151 1045
= 2154 351
+ 195 369
+ 2156 1052
= 2157 370
+ 55 2156
+ 2159 1056
= 2160 2005
imp 2158 2161
imp 486 2162
+ 354 394
+ 2164 1063
= 2165 8
+ 55 2164
+ 2167 1067
= 2168 406
imp 2166 2169
imp 486 2170
all 2171
+ 337 418
+ 2173 1075
= 2174 8
+ 55 2173
+ 2176 1079
= 2177 213
imp 2175 2178
imp 505 2179
all 2180
all 2181
+ 338 441
+ 2183 96
= 2184 8
+ 55 2183
+ 2186 519
= 2187 213
imp 2185 2188
imp 505 2189
all 2190
all 2191
all 2192
spec 535 2151 548
spec 2193 1045 2194
spec 2182 54 2195
spec 2172 351 2196
spec 2163 0 2197
mp 486 2198 554
+ 350 1044
= 2200 350
+ 369 1051
= 2202 369
+ 51 369
+ 2204 1108
= 2205 489
imp 2203 2206
imp 363 2207
+ 394 1062
= 2209 8
+ 51 394
+ 2211 1116
= 2212 406
imp 2210 2213
imp 363 2214
all 2215
+ 418 1074
= 2217 8
+ 51 418
+ 2219 1125
= 2220 213
imp 2218 2221
imp 411 2222
all 2223
all 2224
+ 51 441
+ 2226 446
= 2227 213
imp 517 2228
imp 411 2229
all 2230
all 2231
all 2232
spec 462 350 475
spec 2233 1044 2234
spec 2225 54 2235
spec 2216 350 2236
spec 2208 8 2237
mp 363 2238 481
+ 560 1146
= 2240 560
imp 891 2241
imp 486 2242
+ 569 1151
= 2244 406
imp 899 2245
imp 486 2246
all 2247
+ 578 1157
= 2249 213
imp 908 2250
imp 505 2251
all 2252
all 2253
spec 595 776 596
spec 2254 54 2255
spec 2248 349 2256
spec 2243 20 2257
mp 486 2258 554
mp 889 2259 1011
mp 2201 2239 2260
mp 2155 2199 2261
= 270 2152
+ 334 2156
= 261 2264
+ 2264 0
= 262 2266
imp 183 2267
imp 2265 2268
= 285 8
= 286 11
imp 1019 2271
imp 2270 2272
all 2273
= 308 8
+ 308 20
= 2276 11
imp 183 2277
imp 2275 2278
all 2279
all 2280
spec 190 270 255
spec 2281 8 2282
spec 2274 2152 2283
spec 2269 1046 2284
= 261 0
+ 51 2151
+ 2287 1420
+ 2151 1419
= 2289 2151
+ 2156 1424
= 2291 2156
+ 51 2156
+ 2293 1428
= 2294 2159
imp 2292 2295
imp 363 2296
+ 2164 1433
= 2298 8
+ 51 2164
+ 2300 1437
= 2301 406
imp 2299 2302
imp 363 2303
all 2304
+ 2173 1443
= 2306 8
+ 51 2173
+ 2308 1447
= 2309 213
imp 2307 2310
imp 411 2311
all 2312
all 2313
+ 51 2183
+ 2315 446
= 2316 213
imp 2185 2317
imp 411 2318
all 2319
all 2320
all 2321
spec 462 2151 475
spec 2322 1419 2323
spec 2314 54 2324
spec 2305 2151 2325
spec 2297 0 2326
mp 363 2327 481
+ 2204 1479
= 2329 2204
imp 2203 2330
imp 651 2331
+ 2211 1486
= 2333 665
imp 2210 2334
imp 651 2335
all 2336
+ 2219 1494
= 2338 213
imp 2218 2339
imp 670 2340
all 2341
all 2342
+ 2226 519
= 2344 213
imp 517 2345
imp 670 2346
all 2347
all 2348
all 2349
spec 698 350 699
spec 2350 1044 2351
spec 2343 1 2352
spec 2337 350 2353
spec 2332 8 2354
mp 651 2355 705
mp 2201 2356 2260
mp 2290 2328 2357
= 269 2287
+ 353 2156
= 260 2360
+ 2360 0
= 261 2362
imp 88 2363
imp 2361 2364
= 284 8
= 285 11
imp 183 2367
imp 2366 2368
all 2369
= 307 8
+ 307 20
= 2372 11
imp 183 2373
imp 2371 2374
all 2375
all 2376
spec 190 269 255
spec 2377 0 2378
spec 2370 2287 2379
spec 2365 1420 2380
= 260 0
+ 779 1043
+ 778 1042
= 2384 2151
+ 787 1050
= 2386 2156
+ 791 1055
= 2388 2293
imp 2387 2389
imp 651 2390
+ 800 1061
= 2392 8
+ 804 1066
= 2394 665
imp 2393 2395
imp 651 2396
all 2397
+ 814 1073
= 2399 8
+ 818 1078
= 2401 213
imp 2400 2402
imp 670 2403
all 2404
all 2405
+ 390 439
+ 412 2407
+ 338 2408
+ 2409 96
= 2410 8
+ 51 2409
+ 2412 519
= 2413 213
imp 2411 2414
imp 670 2415
all 2416
all 2417
all 2418
spec 698 778 699
spec 2419 1042 2420
spec 2406 1 2421
spec 2398 2151 2422
spec 2391 0 2423
mp 651 2424 705
+ 777 773
= 2426 350
+ 786 783
= 2428 369
+ 848 1107
= 2430 2204
imp 2429 2431
imp 651 2432
+ 799 796
= 2434 8
+ 856 1115
= 2436 665
imp 2435 2437
imp 651 2438
all 2439
+ 813 810
= 2441 8
+ 865 1124
= 2443 213
imp 2442 2444
imp 670 2445
all 2446
all 2447
+ 2408 96
= 2449 8
+ 51 2408
+ 2451 519
= 2452 213
imp 2450 2453
imp 670 2454
all 2455
all 2456
all 2457
spec 698 777 699
spec 2458 773 2459
spec 2448 1 2460
spec 2440 350 2461
spec 2433 8 2462
mp 651 2463 705
+ 776 349
= 2465 349
+ 785 368
= 2467 368
+ 893 892
= 2469 560
imp 2468 2470
imp 486 2471
+ 798 393
= 2473 8
+ 901 900
= 2475 406
imp 2474 2476
imp 486 2477
all 2478
+ 812 417
= 2480 8
+ 910 909
= 2482 213
imp 2481 2483
imp 505 2484
all 2485
all 2486
+ 2407 96
= 2488 8
+ 55 2407
+ 2490 519
= 2491 213
imp 2489 2492
imp 505 2493
all 2494
all 2495
all 2496
spec 535 776 548
spec 2497 349 2498
spec 2487 54 2499
spec 2479 349 2500
spec 2472 20 2501
mp 486 2502 554
+ 935 606
= 2504 606
imp 934 2505
imp 363 2506
+ 942 615
= 2508 406
imp 941 2509
imp 363 2510
all 2511
+ 950 624
= 2513 213
imp 949 2514
imp 411 2515
all 2516
all 2517
+ 51 439
+ 2519 446
= 2520 213
imp 633 2521
imp 411 2522
all 2523
all 2524
all 2525
spec 462 348 475
spec 2526 348 2527
spec 2518 54 2528
spec 2512 348 2529
spec 2507 96 2530
mp 363 2531 481
mp 932 2532 1010
mp 2466 2503 2533
mp 2427 2464 2534
mp 2385 2425 2535
= 96 1363
+ 1363 0
= 260 2538
imp 1025 2539
imp 2537 2540
= 111 8
= 203 0
= 284 11
imp 2543 2544
imp 2542 2545
all 2546
+ 203 20
= 2548 11
imp 183 2549
imp 1188 2550
all 2551
all 2552
spec 190 20 255
spec 2553 96 2554
spec 2547 779 2555
spec 2541 1043 2556
mp 1015 2557 1412
mp 1181 2558 1293
subst 2382 2383 2287 2536 2559
mp 2359 2381 2560
mp 1669 2561 1787
subst 2286 2288 2152 2358 2562
mp 2263 2285 2563
mp 1180 2564 1359
subst 2137 2153 1999 2262 2565
mp 2136 2150 2566
subst 1998 2000 344 2135 2567
spec 193 271 255
subst 1995 1996 344 2568 2569
mp 1970 1994 2570
= 1 1419
= 1 1690
imp 1973 2573
spec 199 1 1693
spec 2574 1419 2575
= 1 1044
= 1 196
imp 1973 2578
spec 1702 1 1703
spec 2579 1044 2580
= 1 776
= 1 1699
imp 1973 2583
spec 1712 1 1713
spec 2584 776 2585
= 1 348
= 1 1709
imp 1973 2588
spec 1722 1 1723
spec 2589 348 2590
= 1 347
= 1 1719
imp 1973 2593
spec 1732 1 1733
spec 2594 347 2595
= 1 1
= 1 1729
imp 1973 2598
spec 1742 1 1743
spec 2599 1 2600
refl 1
law 2602
mp 2597 2601 2603
mp 2592 2596 2604
mp 2587 2591 2605
mp 2582 2586 2606
mp 2577 2581 2607
mp 2572 2576 2608
mp 1969 2571 2609
subst 333 1798 344 1968 2610
subst 333 344 324 1796 2611
mp 330 331 2612
intro 2613
mp 283 328 2614
+ 273 0
= 2616 261
imp 2617 83
all 2618
imp 2619 83
+ 290 0
= 2621 285
imp 2622 83
all 2623
imp 2624 83
+ 285 8
= 296 2626
imp 2627 83
all 2628
imp 2629 83
imp 166 2630
imp 2625 2631
+ 760 0
= 2633 308
imp 2634 83
all 2635
imp 2636 83
+ 762 0
+ 308 8
= 2638 2639
imp 2640 83
all 2641
imp 2642 83
imp 92 2643
imp 2637 2644
all 2645
+ 389 203
+ 2647 202
+ 2648 0
= 2649 96
imp 2650 83
all 2651
imp 2652 83
+ 2648 20
+ 2654 0
= 2655 119
imp 2656 83
all 2657
imp 2658 83
imp 92 2659
imp 2653 2660
all 2661
all 2662
spec 128 323 255
spec 2663 270 2664
spec 2646 147 2665
spec 2632 8 2666
= 118 260
imp 2668 83
all 2669
imp 2670 83
+ 289 0
= 2672 284
imp 2673 83
all 2674
imp 2675 83
= 112 8
imp 2677 83
all 2678
imp 2679 83
+ 284 8
= 2621 2681
imp 2682 83
all 2683
imp 2684 83
imp 2680 2685
imp 2676 2686
+ 759 0
= 2688 307
imp 2689 83
all 2690
imp 2691 83
+ 1031 0
+ 307 8
= 2693 2694
imp 2695 83
all 2696
imp 2697 83
imp 92 2698
imp 2692 2699
all 2700
+ 2647 0
= 2702 96
imp 2703 83
all 2704
imp 2705 83
+ 2647 20
+ 2707 0
= 2708 119
imp 2709 83
all 2710
imp 2711 83
imp 92 2712
imp 2706 2713
all 2714
all 2715
spec 128 119 255
spec 2716 269 2717
spec 2701 20 2718
spec 2687 0 2719
= 28 111
imp 2721 83
all 2722
imp 2723 83
+ 203 0
= 2725 111
imp 2726 83
all 2727
imp 2728 83
+ 111 8
= 2672 2730
imp 2731 83
all 2732
imp 2733 83
imp 105 2734
imp 2729 2735
+ 202 0
= 2737 203
imp 2738 83
all 2739
imp 2740 83
+ 1194 0
+ 203 8
= 2742 2743
imp 2744 83
all 2745
imp 2746 83
imp 92 2747
imp 2741 2748
all 2749
+ 389 0
= 2751 96
imp 2752 83
all 2753
imp 2754 83
+ 389 20
+ 2756 0
= 2757 119
imp 2758 83
all 2759
imp 2760 83
imp 92 2761
imp 2755 2762
all 2763
all 2764
spec 128 96 255
spec 2765 20 2766
spec 2750 8 2767
spec 2736 96 2768
mp 116 2769 255
imp 183 105
spec 94 8 255
spec 2771 96 2772
mp 237 2773 255
mp 2724 2770 2774
mp 2671 2720 2775
imp 1019 2680
spec 94 20 255
spec 2777 0 2778
= 0 8
refl 0
law 2781
subst 2780 0 20 255 2782
mp 183 2779 2783
mp 105 2776 2784
mp 2620 2667 2785
mp 174 2786 255
mp 279 2615 2787
mp 268 272 2788
intro 2789
mp 257 259 2790
intro 2791
= 225 8
imp 2793 83
all 2794
imp 2795 83
imp 2796 83
= 11 202
imp 2798 83
all 2799
imp 2800 83
imp 2797 2801
spec 180 111 255
spec 2802 20 2803
s 289
+ 2805 0
= 2806 289
imp 2807 83
all 2808
imp 2809 83
spec 143 117 255
+ 96 239
+ 2812 0
= 2813 289
imp 2814 83
all 2815
imp 2816 83
= 2806 2812
imp 2818 83
all 2819
imp 2820 83
s 759
+ 2822 0
+ 111 224
= 2823 2824
imp 2825 83
all 2826
imp 2827 83
+ 2824 0
= 2829 8
imp 2830 83
all 2831
imp 2832 83
= 2823 8
imp 2834 83
all 2835
imp 2836 83
imp 2833 2837
imp 2828 2838
s 2647
+ 2840 0
= 2841 20
imp 2842 83
all 2843
imp 2844 83
= 2841 8
imp 2846 83
all 2847
imp 2848 83
imp 92 2849
imp 2845 2850
all 2851
s 111
+ 20 2853
s 117
spec 109 2855 255
spec 2852 2854 2856
spec 2839 117 2857
+ 2855 1
= 2859 2854
spec 2819 1 255
+ 2805 1
= 2862 0
+ 364 339
+ 354 2864
+ 335 2865
+ 353 2866
+ 51 2867
= 0 2812
= 2812 0
+ 195 2865
+ 353 2871
+ 51 2872
+ 779 2873
+ 778 2872
= 2875 2867
+ 388 371
+ 337 2877
+ 354 2878
+ 195 2879
+ 787 2880
+ 336 2878
+ 195 2882
= 2881 2883
+ 51 2880
+ 791 2885
+ 51 2883
= 2886 2887
imp 2884 2888
imp 651 2889
+ 412 396
+ 338 2891
+ 337 2892
+ 354 2893
+ 800 2894
= 2895 8
+ 51 2894
+ 804 2897
= 2898 665
imp 2896 2899
imp 651 2900
all 2901
+ 435 420
+ 365 2903
+ 338 2904
+ 337 2905
+ 814 2906
= 2907 8
+ 51 2906
+ 818 2909
= 2910 213
imp 2908 2911
imp 670 2912
all 2913
all 2914
spec 2419 2872 2420
spec 2915 1 2916
spec 2902 2867 2917
spec 2890 0 2918
mp 651 2919 705
+ 777 2871
= 2921 2866
+ 786 2879
= 2923 2882
+ 51 2879
+ 848 2925
+ 51 2882
= 2926 2927
imp 2924 2928
imp 651 2929
+ 799 2893
= 2931 8
+ 51 2893
+ 856 2933
= 2934 665
imp 2932 2935
imp 651 2936
all 2937
+ 813 2905
= 2939 8
+ 51 2905
+ 865 2941
= 2942 213
imp 2940 2943
imp 670 2944
all 2945
all 2946
spec 2458 2871 2459
spec 2947 1 2948
spec 2938 2866 2949
spec 2930 8 2950
mp 651 2951 705
+ 776 2865
= 2953 2865
+ 785 2878
= 2955 2878
+ 51 2878
+ 893 2957
+ 55 2878
= 2958 2959
imp 2956 2960
imp 486 2961
+ 798 2892
= 2963 8
+ 51 2892
+ 901 2965
= 2966 406
imp 2964 2967
imp 486 2968
all 2969
+ 812 2904
= 2971 8
+ 51 2904
+ 910 2973
= 2974 213
imp 2972 2975
imp 505 2976
all 2977
all 2978
spec 2497 2865 2498
spec 2979 54 2980
spec 2970 2865 2981
spec 2962 20 2982
mp 486 2983 554
+ 348 2864
= 2985 2864
+ 367 2877
= 2987 2877
+ 51 2877
+ 935 2989
= 2990 2989
imp 2988 2991
imp 651 2992
+ 392 2891
= 2994 8
+ 51 2891
+ 942 2996
= 2997 665
imp 2995 2998
imp 651 2999
all 3000
+ 416 2903
= 3002 8
+ 51 2903
+ 950 3004
= 3005 213
imp 3003 3006
imp 670 3007
all 3008
all 3009
+ 2519 519
= 3011 213
imp 633 3012
imp 670 3013
all 3014
all 3015
all 3016
spec 698 348 699
spec 3017 2864 3018
spec 3010 1 3019
spec 3001 2864 3020
spec 2993 96 3021
mp 651 3022 705
+ 55 371
+ 654 3024
= 3025 3024
imp 653 3026
imp 363 3027
+ 55 396
+ 662 3029
= 3030 406
imp 661 3031
imp 363 3032
all 3033
+ 55 420
+ 673 3035
= 3036 213
imp 672 3037
imp 411 3038
all 3039
all 3040
+ 683 446
= 3042 213
imp 682 3043
imp 411 3044
all 3045
all 3046
all 3047
spec 462 347 475
spec 3048 339 3049
spec 3041 54 3050
spec 3034 339 3051
spec 3028 111 3052
mp 363 3053 481
mp 649 3054 738
mp 2986 3023 3055
mp 2954 2984 3056
mp 2922 2952 3057
mp 2876 2920 3058
= 2853 2873
= 239 0
= 2812 2538
imp 3061 3062
imp 2537 3063
= 224 0
= 2824 11
imp 3065 3066
imp 2542 3067
all 3068
spec 2553 2853 2554
spec 3069 779 3070
spec 3064 2873 3071
mp 1015 3072 1412
+ 54 111
= 536 0
+ 364 347
+ 354 3076
+ 195 3077
+ 353 3078
+ 51 3079
+ 1418 3080
+ 357 3079
= 3082 2872
+ 388 366
+ 337 3084
+ 354 3085
+ 195 3086
+ 375 3087
= 3088 2880
+ 51 3087
+ 1427 3090
= 3091 2885
imp 3089 3092
imp 651 3093
+ 412 391
+ 338 3095
+ 337 3096
+ 354 3097
+ 400 3098
= 3099 8
+ 51 3098
+ 1436 3101
= 3102 665
imp 3100 3103
imp 651 3104
all 3105
+ 435 415
+ 365 3107
+ 338 3108
+ 337 3109
+ 424 3110
= 3111 8
+ 51 3110
+ 1446 3113
= 3114 213
imp 3112 3115
imp 670 3116
all 3117
all 3118
+ 1461 519
= 3120 213
imp 1460 3121
imp 670 3122
all 3123
all 3124
all 3125
spec 698 357 699
spec 3126 3079 3127
spec 3119 1 3128
spec 3106 2872 3129
spec 3094 0 3130
mp 651 3131 705
+ 356 3078
= 3133 2871
+ 374 3086
= 3135 2879
+ 51 3086
+ 490 3137
= 3138 2925
imp 3136 3139
imp 651 3140
+ 399 3097
= 3142 8
+ 51 3097
+ 499 3144
= 3145 665
imp 3143 3146
imp 651 3147
all 3148
+ 423 3109
= 3150 8
+ 51 3109
+ 509 3152
= 3153 213
imp 3151 3154
imp 670 3155
all 3156
all 3157
spec 1510 3078 1511
spec 3158 1 3159
spec 3149 2871 3160
spec 3141 8 3161
mp 651 3162 705
+ 355 3077
= 3164 2865
+ 373 3085
= 3166 2878
+ 51 3085
+ 561 3168
= 3169 2957
imp 3167 3170
imp 651 3171
+ 398 3096
= 3173 8
+ 51 3096
+ 570 3175
= 3176 665
imp 3174 3177
imp 651 3178
all 3179
+ 422 3108
= 3181 8
+ 51 3108
+ 579 3183
= 3184 213
imp 3182 3185
imp 670 3186
all 3187
all 3188
spec 1549 3077 1550
spec 3189 1 3190
spec 3180 2865 3191
spec 3172 20 3192
mp 651 3193 705
+ 340 3076
= 3195 2864
+ 372 3084
= 3197 2877
+ 51 3084
+ 607 3199
= 3200 2989
imp 3198 3201
imp 651 3202
+ 397 3095
= 3204 8
+ 51 3095
+ 616 3206
= 3207 665
imp 3205 3208
imp 651 3209
all 3210
+ 421 3107
= 3212 8
+ 51 3107
+ 625 3214
= 3215 213
imp 3213 3216
imp 670 3217
all 3218
all 3219
spec 1588 3076 1589
spec 3220 1 3221
spec 3211 2864 3222
spec 3203 96 3223
mp 651 3224 705
+ 55 366
+ 655 3226
= 3227 3024
imp 1598 3228
imp 363 3229
+ 55 391
+ 663 3231
= 3232 406
imp 1604 3233
imp 363 3234
all 3235
+ 55 415
+ 674 3237
= 3238 213
imp 1611 3239
imp 411 3240
all 3241
all 3242
+ 1620 446
= 3244 213
imp 1619 3245
imp 411 3246
all 3247
all 3248
all 3249
spec 462 339 475
spec 3250 347 3251
spec 3243 54 3252
spec 3236 339 3253
spec 3230 111 3254
mp 363 3255 481
mp 1596 3256 1663
mp 3196 3225 3257
mp 3165 3194 3258
mp 3134 3163 3259
mp 3083 3132 3260
= 111 3080
= 536 1673
imp 2543 3263
imp 1672 3264
= 202 0
+ 54 202
= 3267 11
imp 3266 3268
imp 1677 3269
all 3270
spec 1683 111 1684
spec 3271 1418 3272
spec 3265 3080 3273
mp 1670 3274 1753
+ 353 3087
= 0 3276
= 3276 0
+ 1 111
spec 6 111 255
+ 1 3079
+ 1 3087
= 3282 5
= 3087 0
+ 1 3078
+ 1 3086
= 3286 5
= 3086 0
+ 1 3077
+ 1 3085
= 3290 5
= 3085 0
+ 1 3076
+ 1 3084
= 3294 5
= 3084 0
+ 111 1
add0 111
law 3298
+ 111 347
+ 203 366
= 3301 2725
refl 3300
law 3303
subst 3302 347 1 1237 3304
= 3084 1241
spec 56 111 255
refl 3076
law 3308
subst 3306 364 111 3307 3309
subst 3296 3300 3297 3305 3310
subst 3296 3297 111 3299 3311
refl 3293
law 3313
subst 3295 3076 111 3312 3314
+ 0 3084
= 3085 3316
refl 3077
law 3318
subst 3317 354 1 1322 3319
subst 3292 3293 3279 3315 3320
subst 3292 3279 111 3280 3321
refl 3289
law 3323
subst 3291 3077 111 3322 3324
+ 0 3085
= 3086 3326
refl 3078
law 3328
subst 3327 195 1 1265 3329
subst 3288 3289 3279 3325 3330
subst 3288 3279 111 3280 3331
refl 3285
law 3333
subst 3287 3078 111 3332 3334
+ 0 3086
= 3087 3336
refl 3079
law 3338
subst 3337 353 1 1276 3339
subst 3284 3285 3279 3335 3340
subst 3284 3279 111 3280 3341
refl 3281
law 3343
subst 3283 3079 111 3342 3344
+ 0 3087
= 3276 3346
refl 3080
law 3348
subst 3347 51 1 1287 3349
subst 3278 3281 3279 3345 3350
subst 3278 3279 111 3280 3351
subst 3277 3080 111 3352 3349
mp 3262 3275 3353
subst 3075 3081 2873 3261 3354
spec 193 111 255
subst 3061 3074 2873 3355 3356
mp 3060 3073 3357
subst 2870 2874 2868 3059 3358
refl 2854
law 3360
subst 2869 2854 2868 3359 3361
+ 2868 1797
+ 2867 1419
= 3364 2867
+ 2883 1424
= 3366 2883
+ 2887 1803
= 3368 2887
imp 3367 3369
imp 651 3370
+ 364 2892
+ 354 3372
+ 3373 1433
= 3374 8
+ 51 3373
+ 3376 1814
= 3377 665
imp 3375 3378
imp 651 3379
all 3380
+ 388 2904
+ 337 3382
+ 3383 1443
= 3384 8
+ 51 3383
+ 3386 1826
= 3387 213
imp 3385 3388
imp 670 3389
all 3390
all 3391
* 54 413
+ 3393 1454
+ 390 3394
+ 412 3395
+ 338 3396
+ 3397 96
= 3398 8
+ 51 3397
+ 3400 519
= 3401 213
imp 3399 3402
imp 670 3403
all 3404
all 3405
all 3406
spec 698 2867 699
spec 3407 1419 3408
spec 3392 1 3409
spec 3381 2867 3410
spec 3371 0 3411
mp 651 3412 705
+ 2866 1044
= 3414 2866
+ 2882 1051
= 3416 2882
+ 2927 1479
= 3418 2927
imp 3417 3419
imp 651 3420
+ 3372 1062
= 3422 8
+ 51 3372
+ 3424 1486
= 3425 665
imp 3423 3426
imp 651 3427
all 3428
+ 3382 1074
= 3430 8
+ 51 3382
+ 3432 1494
= 3433 213
imp 3431 3434
imp 670 3435
all 3436
all 3437
+ 3396 96
= 3439 8
+ 51 3396
+ 3441 519
= 3442 213
imp 3440 3443
imp 670 3444
all 3445
all 3446
all 3447
spec 698 2866 699
spec 3448 1044 3449
spec 3438 1 3450
spec 3429 2866 3451
spec 3421 8 3452
mp 651 3453 705
+ 2865 776
= 3455 2865
+ 2878 785
= 3457 2878
+ 2959 1146
= 3459 2959
imp 3458 3460
imp 486 3461
+ 2892 798
= 3463 8
+ 55 2892
+ 3465 1151
= 3466 406
imp 3464 3467
imp 486 3468
all 3469
+ 2904 812
= 3471 8
+ 55 2904
+ 3473 1157
= 3474 213
imp 3472 3475
imp 505 3476
all 3477
all 3478
+ 3395 96
= 3480 8
+ 55 3395
+ 3482 519
= 3483 213
imp 3481 3484
imp 505 3485
all 3486
all 3487
all 3488
spec 535 2865 548
spec 3489 776 3490
spec 3479 54 3491
spec 3470 2865 3492
spec 3462 20 3493
mp 486 3494 554
+ 2864 348
= 3496 2864
+ 2877 367
= 3498 2877
+ 2989 935
= 3500 2989
imp 3499 3501
imp 651 3502
+ 2891 392
= 3504 8
+ 2996 942
= 3506 665
imp 3505 3507
imp 651 3508
all 3509
+ 2903 416
= 3511 8
+ 3004 950
= 3513 213
imp 3512 3514
imp 670 3515
all 3516
all 3517
+ 3394 96
= 3519 8
+ 51 3394
+ 3521 519
= 3522 213
imp 3520 3523
imp 670 3524
all 3525
all 3526
all 3527
spec 698 2864 699
spec 3528 348 3529
spec 3518 1 3530
spec 3510 2864 3531
spec 3503 96 3532
mp 651 3533 705
+ 3024 654
= 3535 3024
imp 1598 3536
imp 486 3537
+ 3029 662
= 3539 406
imp 1604 3540
imp 486 3541
all 3542
+ 3035 673
= 3544 213
imp 1611 3545
imp 505 3546
all 3547
all 3548
+ 55 1454
+ 3550 519
= 3551 213
imp 1619 3552
imp 505 3553
all 3554
all 3555
all 3556
spec 535 339 548
spec 3557 347 3558
spec 3549 54 3559
spec 3543 339 3560
spec 3538 111 3561
mp 486 3562 554
mp 1596 3563 1663
mp 3497 3534 3564
mp 3456 3495 3565
mp 3415 3454 3566
mp 3365 3413 3567
= 2855 2868
+ 353 2883
= 2805 3570
+ 3570 0
= 2862 3572
imp 1973 3573
imp 3571 3574
= 2822 8
+ 2822 1
= 3577 11
imp 1973 3578
imp 3576 3579
all 3580
= 2840 8
+ 2840 20
= 3583 11
imp 183 3584
imp 3582 3585
all 3586
all 3587
spec 190 2855 255
spec 3588 1 3589
spec 3581 2868 3590
spec 3575 1797 3591
= 2805 0
+ 54 117
+ 54 289
= 3595 0
+ 335 3077
+ 353 3597
+ 51 3598
+ 1418 3599
+ 357 3598
= 3601 2867
+ 336 3085
+ 195 3603
+ 375 3604
= 3605 2883
+ 51 3604
+ 1427 3607
= 3608 2887
imp 3606 3609
imp 651 3610
+ 364 3096
+ 354 3612
+ 400 3613
= 3614 8
+ 51 3613
+ 1436 3616
= 3617 665
imp 3615 3618
imp 651 3619
all 3620
+ 388 3108
+ 337 3622
+ 424 3623
= 3624 8
+ 51 3623
+ 1446 3626
= 3627 213
imp 3625 3628
imp 670 3629
all 3630
all 3631
spec 3126 3598 3127
spec 3632 1 3633
spec 3621 2867 3634
spec 3611 0 3635
mp 651 3636 705
+ 356 3597
= 3638 2866
+ 374 3603
= 3640 2882
+ 51 3603
+ 490 3642
= 3643 2927
imp 3641 3644
imp 651 3645
+ 399 3612
= 3647 8
+ 51 3612
+ 499 3649
= 3650 665
imp 3648 3651
imp 651 3652
all 3653
+ 423 3622
= 3655 8
+ 51 3622
+ 509 3657
= 3658 213
imp 3656 3659
imp 670 3660
all 3661
all 3662
spec 1510 3597 1511
spec 3663 1 3664
spec 3654 2866 3665
spec 3646 8 3666
mp 651 3667 705
+ 55 3085
+ 561 3669
= 3670 2959
imp 3167 3671
imp 363 3672
+ 55 3096
+ 570 3674
= 3675 406
imp 3174 3676
imp 363 3677
all 3678
+ 55 3108
+ 579 3680
= 3681 213
imp 3182 3682
imp 411 3683
all 3684
all 3685
spec 2097 3077 2098
spec 3686 54 3687
spec 3679 2865 3688
spec 3673 20 3689
mp 363 3690 481
mp 3165 3691 3258
mp 3639 3668 3692
mp 3602 3637 3693
= 117 3599
= 289 0
= 3595 1673
imp 3696 3697
imp 1672 3698
= 759 0
+ 54 759
= 3701 11
imp 3700 3702
imp 1677 3703
all 3704
spec 1683 117 1684
spec 3705 1418 3706
spec 3699 3599 3707
mp 1670 3708 1753
+ 3080 779
+ 3079 778
= 3711 3598
+ 3087 787
= 3713 3604
+ 3090 791
= 3715 3607
imp 3714 3716
imp 651 3717
+ 3098 800
= 3719 8
+ 3101 804
= 3721 665
imp 3720 3722
imp 651 3723
all 3724
+ 3110 814
= 3726 8
+ 3113 818
= 3728 213
imp 3727 3729
imp 670 3730
all 3731
all 3732
+ 3393 438
+ 390 3734
+ 365 3735
+ 338 3736
+ 3737 96
= 3738 8
+ 51 3737
+ 3740 519
= 3741 213
imp 3739 3742
imp 670 3743
all 3744
all 3745
all 3746
spec 698 3079 699
spec 3747 778 3748
spec 3733 1 3749
spec 3725 3598 3750
spec 3718 0 3751
mp 651 3752 705
+ 3078 777
= 3754 3597
+ 3086 786
= 3756 3603
+ 3137 848
= 3758 3642
imp 3757 3759
imp 651 3760
+ 3097 799
= 3762 8
+ 3144 856
= 3764 665
imp 3763 3765
imp 651 3766
all 3767
+ 3109 813
= 3769 8
+ 3152 865
= 3771 213
imp 3770 3772
imp 670 3773
all 3774
all 3775
+ 3736 96
= 3777 8
+ 51 3736
+ 3779 519
= 3780 213
imp 3778 3781
imp 670 3782
all 3783
all 3784
all 3785
spec 698 3078 699
spec 3786 777 3787
spec 3776 1 3788
spec 3768 3597 3789
spec 3761 8 3790
mp 651 3791 705
+ 3077 776
= 3793 3077
+ 3085 785
= 3795 3085
+ 3168 893
= 3797 3669
imp 3796 3798
imp 363 3799
+ 3096 798
= 3801 8
+ 3175 901
= 3803 406
imp 3802 3804
imp 363 3805
all 3806
+ 3108 812
= 3808 8
+ 3183 910
= 3810 213
imp 3809 3811
imp 411 3812
all 3813
all 3814
+ 3735 96
= 3816 8
+ 51 3735
+ 3818 446
= 3819 213
imp 3817 3820
imp 411 3821
all 3822
all 3823
all 3824
spec 462 3077 475
spec 3825 776 3826
spec 3815 54 3827
spec 3807 3077 3828
spec 3800 20 3829
mp 363 3830 481
+ 3076 348
= 3832 3076
+ 3084 367
= 3834 3084
+ 3199 935
= 3836 3199
imp 3835 3837
imp 651 3838
+ 3095 392
= 3840 8
+ 3206 942
= 3842 665
imp 3841 3843
imp 651 3844
all 3845
+ 3107 416
= 3847 8
+ 3214 950
= 3849 213
imp 3848 3850
imp 670 3851
all 3852
all 3853
+ 3734 96
= 3855 8
+ 51 3734
+ 3857 519
= 3858 213
imp 3856 3859
imp 670 3860
all 3861
all 3862
all 3863
spec 698 3076 699
spec 3864 348 3865
spec 3854 1 3866
spec 3846 3076 3867
spec 3839 96 3868
mp 651 3869 705
+ 3226 654
= 3871 3226
imp 965 3872
imp 486 3873
+ 3231 662
= 3875 406
imp 971 3876
imp 486 3877
all 3878
+ 3237 673
= 3880 213
imp 978 3881
imp 505 3882
all 3883
all 3884
+ 55 438
+ 3886 519
= 3887 213
imp 682 3888
imp 505 3889
all 3890
all 3891
all 3892
spec 535 347 548
spec 3893 347 3894
spec 3885 54 3895
spec 3879 347 3896
spec 3874 111 3897
mp 486 3898 554
mp 963 3899 1009
mp 3833 3870 3900
mp 3794 3831 3901
mp 3755 3792 3902
mp 3712 3753 3903
= 203 3276
+ 3276 0
= 289 3906
imp 1019 3907
imp 3905 3908
= 759 11
imp 1025 3910
imp 1193 3911
all 3912
= 389 8
= 2756 11
imp 183 3915
imp 3914 3916
all 3917
all 3918
spec 190 111 255
spec 3919 20 3920
spec 3913 3080 3921
spec 3909 779 3922
mp 3262 3923 3353
mp 1015 3924 1412
subst 3696 3710 3599 3904 3925
mp 3695 3709 3926
subst 3596 3600 2868 3694 3927
spec 193 117 255
subst 3593 3594 2868 3928 3929
mp 3569 3592 3930
mp 1969 3931 2609
subst 2863 3363 2868 3568 3932
subst 2863 2868 2854 3362 3933
mp 2860 2861 3934
intro 3935
mp 2821 2858 3936
+ 202 8
= 2829 3938
imp 3939 83
all 3940
imp 3941 83
imp 2796 3942
imp 236 3943
= 2725 389
imp 3945 83
all 3946
imp 3947 83
+ 2548 0
+ 389 8
= 3949 3950
imp 3951 83
all 3952
imp 3953 83
imp 92 3954
imp 3948 3955
all 3956
= 2737 96
imp 3958 83
all 3959
imp 3960 83
= 2742 119
imp 3962 83
all 3963
imp 3964 83
imp 92 3965
imp 3961 3966
all 3967
all 3968
spec 128 20 255
spec 3969 111 3970
spec 3957 2853 3971
spec 3944 20 3972
mp 251 3973 255
mp 244 3974 255
mp 2817 3937 3975
mp 2810 2811 3976
intro 3977
mp 256 2804 3978
mp 251 255 3979
mp 252 2792 3980
intro 3981
mp 256 2804 255
mp 251 3982 3983
mp 92 255 3984
intro 3985
+ 307 111
+ 3987 96
+ 3988 230
+ 3989 20
s 3990
+ 3991 0
= 3992 3990
imp 3993 83
all 3994
imp 3995 83
+ 284 96
+ 3997 20
+ 3998 245
+ 3999 8
spec 143 4000 255
+ 1031 239
+ 4002 96
+ 4003 9
+ 4004 0
= 4005 3990
imp 4006 83
all 4007
imp 4008 83
= 3992 4004
imp 4010 83
all 4011
imp 4012 83
+ 202 389
+ 4014 203
+ 4015 111
+ 20 54
+ 4016 4017
+ 4018 96
s 4019
+ 4020 0
+ 2647 96
+ 4022 224
+ 4023 111
+ 4024 130
= 4021 4025
imp 4026 83
all 4027
imp 4028 83
+ 4025 0
= 4030 8
imp 4031 83
all 4032
imp 4033 83
= 4021 8
imp 4035 83
all 4036
imp 4037 83
imp 4034 4038
imp 4029 4039
+ 389 413
+ 4041 202
+ 4042 203
+ 96 54
+ 4043 4044
+ 4045 111
s 4046
+ 4047 0
= 4048 20
imp 4049 83
all 4050
imp 4051 83
= 4048 8
imp 4053 83
all 4054
imp 4055 83
imp 92 4056
imp 4052 4057
all 4058
+ 289 8
+ 4060 2853
+ 4061 20
+ 4062 147
s 4000
spec 109 4064 255
spec 4059 4063 4065
spec 4040 4000 4066
+ 4064 1
= 4068 4063
spec 4011 1 255
+ 3991 1
= 4071 0
s 54
+ 388 4073
+ 364 4074
+ 336 4075
+ 335 4076
+ 334 4077
+ 55 4078
= 0 4004
= 4004 0
+ 388 54
+ 364 4082
+ 336 4083
+ 335 4084
+ 334 4085
+ 51 4086
+ 4087 358
+ 4086 357
= 4089 4078
+ 412 54
+ 388 4091
+ 364 4092
+ 336 4093
+ 335 4094
+ 4095 375
+ 412 4073
+ 388 4097
+ 364 4098
+ 336 4099
+ 335 4100
= 4096 4101
+ 51 4095
+ 4103 382
+ 55 4101
= 4104 4105
imp 4102 4106
imp 363 4107
+ 435 54
+ 412 4109
+ 388 4110
+ 364 4111
+ 336 4112
+ 4113 400
= 4114 8
+ 51 4113
+ 4116 404
= 4117 406
imp 4115 4118
imp 363 4119
all 4120
+ 3393 54
+ 435 4122
+ 412 4123
+ 388 4124
+ 364 4125
+ 4126 424
= 4127 8
+ 51 4126
+ 4129 428
= 4130 213
imp 4128 4131
imp 411 4132
all 4133
all 4134
* 54 436
+ 4136 54
+ 3393 4137
+ 435 4138
+ 412 4139
+ 388 4140
+ 4141 96
= 4142 8
+ 51 4141
+ 4144 446
= 4145 213
imp 4143 4146
imp 411 4147
all 4148
all 4149
all 4150
spec 462 4086 475
spec 4151 357 4152
spec 4135 54 4153
spec 4121 4078 4154
spec 4108 0 4155
mp 363 4156 481
+ 4085 356
= 4158 4077
+ 4094 374
= 4160 4100
+ 55 4094
+ 4162 490
+ 55 4100
= 4163 4164
imp 4161 4165
imp 486 4166
+ 4112 399
= 4168 8
+ 55 4112
+ 4170 499
= 4171 406
imp 4169 4172
imp 486 4173
all 4174
+ 4125 423
= 4176 8
+ 55 4125
+ 4178 509
= 4179 213
imp 4177 4180
imp 505 4181
all 4182
all 4183
+ 4140 96
= 4185 8
+ 55 4140
+ 4187 519
= 4188 213
imp 4186 4189
imp 505 4190
all 4191
all 4192
all 4193
spec 535 4085 548
spec 4194 356 4195
spec 4184 54 4196
spec 4175 4077 4197
spec 4167 8 4198
mp 486 4199 554
+ 4084 355
= 4201 4076
+ 4093 373
= 4203 4099
+ 55 4093
+ 4205 561
+ 55 4099
= 4206 4207
imp 4204 4208
imp 486 4209
+ 4111 398
= 4211 8
+ 55 4111
+ 4213 570
= 4214 406
imp 4212 4215
imp 486 4216
all 4217
+ 4124 422
= 4219 8
+ 55 4124
+ 4221 579
= 4222 213
imp 4220 4223
imp 505 4224
all 4225
all 4226
+ 4139 96
= 4228 8
+ 55 4139
+ 4230 519
= 4231 213
imp 4229 4232
imp 505 4233
all 4234
all 4235
all 4236
spec 535 4084 548
spec 4237 355 4238
spec 4227 54 4239
spec 4218 4076 4240
spec 4210 20 4241
mp 486 4242 554
+ 4083 340
= 4244 4075
+ 4092 372
= 4246 4098
+ 55 4092
+ 4248 607
+ 55 4098
= 4249 4250
imp 4247 4251
imp 486 4252
+ 4110 397
= 4254 8
+ 55 4110
+ 4256 616
= 4257 406
imp 4255 4258
imp 486 4259
all 4260
+ 4123 421
= 4262 8
+ 55 4123
+ 4264 625
= 4265 213
imp 4263 4266
imp 505 4267
all 4268
all 4269
+ 4138 96
= 4271 8
+ 55 4138
+ 4273 519
= 4274 213
imp 4272 4275
imp 505 4276
all 4277
all 4278
all 4279
spec 535 4083 548
spec 4280 340 4281
spec 4270 54 4282
spec 4261 4075 4283
spec 4253 96 4284
mp 486 4285 554
+ 4082 339
= 4287 4074
+ 4091 371
= 4289 4097
+ 55 4091
+ 4291 655
+ 55 4097
= 4292 4293
imp 4290 4294
imp 486 4295
+ 4109 396
= 4297 8
+ 55 4109
+ 4299 663
= 4300 406
imp 4298 4301
imp 486 4302
all 4303
+ 4122 420
= 4305 8
+ 55 4122
+ 4307 674
= 4308 213
imp 4306 4309
imp 505 4310
all 4311
all 4312
+ 4137 96
= 4314 8
+ 55 4137
+ 4316 519
= 4317 213
imp 4315 4318
imp 505 4319
all 4320
all 4321
all 4322
spec 535 4082 548
spec 4323 339 4324
spec 4313 54 4325
spec 4304 4074 4326
spec 4296 111 4327
mp 486 4328 554
+ 54 54
= 4330 4073
+ 55 54
+ 4332 708
+ 55 4073
= 4333 4334
imp 4331 4335
imp 486 4336
= 4330 8
= 4333 406
imp 4338 4339
imp 486 4340
all 4341
= 4333 213
imp 4338 4343
imp 505 4344
all 4345
all 4346
+ 4332 519
= 4348 213
imp 1649 4349
imp 505 4350
all 4351
all 4352
all 4353
spec 535 54 548
spec 4354 54 4355
spec 4347 54 4356
spec 4342 4073 4357
spec 4337 203 4358
mp 486 4359 554
= 4330 0
s 485
= 4362 147
refl 4362
law 4364
subst 4363 485 54 554 4365
addS 54 1
law 4367
subst 4361 4362 4073 4366 4368
mp 4331 4360 4369
mp 4288 4329 4370
mp 4245 4286 4371
mp 4202 4243 4372
mp 4159 4200 4373
mp 4090 4157 4374
= 4062 4087
+ 353 4095
= 4003 4377
+ 4377 0
= 4004 4379
imp 748 4380
imp 4378 4381
= 4024 8
= 4025 11
imp 754 4384
imp 4383 4385
all 4386
+ 413 202
+ 4388 111
s 389
+ 4389 4390
+ 4391 203
= 4392 8
+ 4392 20
= 4394 11
imp 183 4395
imp 4393 4396
all 4397
all 4398
spec 190 4062 255
spec 4399 147 4400
spec 4387 4087 4401
spec 4382 358 4402
= 4003 0
+ 195 4084
+ 334 4405
+ 51 4406
+ 4407 779
+ 4406 778
= 4409 4086
+ 354 4093
+ 335 4411
+ 4412 787
= 4413 4095
+ 51 4412
+ 4415 791
= 4416 4103
imp 4414 4417
imp 651 4418
+ 337 4111
+ 336 4420
+ 4421 800
= 4422 8
+ 51 4421
+ 4424 804
= 4425 665
imp 4423 4426
imp 651 4427
all 4428
+ 338 4124
+ 364 4430
+ 4431 814
= 4432 8
+ 51 4431
+ 4434 818
= 4435 213
imp 4433 4436
imp 670 4437
all 4438
all 4439
+ 365 4139
+ 388 4441
+ 4442 96
= 4443 8
+ 51 4442
+ 4445 519
= 4446 213
imp 4444 4447
imp 670 4448
all 4449
all 4450
all 4451
spec 698 4406 699
spec 4452 778 4453
spec 4440 1 4454
spec 4429 4086 4455
spec 4419 0 4456
mp 651 4457 705
+ 4405 777
= 4459 4085
+ 4411 786
= 4461 4094
+ 55 4411
+ 4463 848
= 4464 4162
imp 4462 4465
imp 486 4466
+ 4420 799
= 4468 8
+ 55 4420
+ 4470 856
= 4471 406
imp 4469 4472
imp 486 4473
all 4474
+ 4430 813
= 4476 8
+ 55 4430
+ 4478 865
= 4479 213
imp 4477 4480
imp 505 4481
all 4482
all 4483
+ 4441 96
= 4485 8
+ 55 4441
+ 4487 519
= 4488 213
imp 4486 4489
imp 505 4490
all 4491
all 4492
all 4493
spec 535 4405 548
spec 4494 777 4495
spec 4484 54 4496
spec 4475 4085 4497
spec 4467 8 4498
mp 486 4499 554
+ 4084 776
= 4501 4084
+ 4093 785
= 4503 4093
+ 51 4093
+ 4505 893
= 4506 4205
imp 4504 4507
imp 363 4508
+ 4111 798
= 4510 8
+ 51 4111
+ 4512 901
= 4513 406
imp 4511 4514
imp 363 4515
all 4516
+ 4124 812
= 4518 8
+ 51 4124
+ 4520 910
= 4521 213
imp 4519 4522
imp 411 4523
all 4524
all 4525
+ 51 4139
+ 4527 446
= 4528 213
imp 4229 4529
imp 411 4530
all 4531
all 4532
all 4533
spec 462 4084 475
spec 4534 776 4535
spec 4526 54 4536
spec 4517 4084 4537
spec 4509 20 4538
mp 363 4539 481
+ 4083 348
= 4541 4083
+ 4092 367
= 4543 4092
+ 4248 935
= 4545 4248
imp 4544 4546
imp 486 4547
+ 4110 392
= 4549 8
+ 4256 942
= 4551 406
imp 4550 4552
imp 486 4553
all 4554
+ 4123 416
= 4556 8
+ 4264 950
= 4558 213
imp 4557 4559
imp 505 4560
all 4561
all 4562
spec 4280 348 4281
spec 4563 54 4564
spec 4555 4083 4565
spec 4548 96 4566
mp 486 4567 554
+ 4082 347
= 4569 4082
+ 4091 366
= 4571 4091
+ 4291 654
= 4573 4291
imp 4572 4574
imp 486 4575
+ 4109 391
= 4577 8
+ 4299 662
= 4579 406
imp 4578 4580
imp 486 4581
all 4582
+ 4122 415
= 4584 8
+ 4307 673
= 4586 213
imp 4585 4587
imp 505 4588
all 4589
all 4590
spec 4323 347 4324
spec 4591 54 4592
spec 4583 4082 4593
spec 4576 111 4594
mp 486 4595 554
+ 4332 707
= 4597 4332
imp 486 4598
imp 486 4599
= 4597 406
imp 1638 4601
imp 486 4602
all 4603
= 4597 213
imp 1638 4605
imp 505 4606
all 4607
all 4608
spec 4354 1 4355
spec 4609 54 4610
spec 4604 54 4611
spec 4600 203 4612
mp 486 4613 554
mp 486 4614 554
mp 4570 4596 4615
mp 4542 4568 4616
mp 4502 4540 4617
mp 4460 4500 4618
mp 4410 4458 4619
= 4061 4407
+ 353 4412
= 4002 4622
+ 4622 0
= 4003 4624
imp 1019 4625
imp 4623 4626
= 4023 8
= 4024 11
imp 1025 4629
imp 4628 4630
all 4631
= 4391 8
+ 4391 20
= 4634 11
imp 183 4635
imp 4633 4636
all 4637
all 4638
spec 190 4061 255
spec 4639 20 4640
spec 4632 4407 4641
spec 4627 779 4642
= 4002 0
+ 388 1
+ 337 4645
+ 336 4646
+ 195 4647
+ 334 4648
+ 51 4649
+ 4650 2873
+ 4649 2872
= 4652 4406
+ 412 1
+ 338 4654
+ 364 4655
+ 354 4656
+ 335 4657
+ 4658 2880
= 4659 4412
+ 51 4658
+ 4661 2885
= 4662 4415
imp 4660 4663
imp 651 4664
+ 435 1
+ 365 4666
+ 388 4667
+ 337 4668
+ 336 4669
+ 4670 2894
= 4671 8
+ 51 4670
+ 4673 2897
= 4674 665
imp 4672 4675
imp 651 4676
all 4677
+ 3393 1
+ 390 4679
+ 412 4680
+ 338 4681
+ 364 4682
+ 4683 2906
= 4684 8
+ 51 4683
+ 4686 2909
= 4687 213
imp 4685 4688
imp 670 4689
all 4690
all 4691
+ 4136 1
+ 414 4693
+ 435 4694
+ 365 4695
+ 388 4696
+ 4697 96
= 4698 8
+ 51 4697
+ 4700 519
= 4701 213
imp 4699 4702
imp 670 4703
all 4704
all 4705
all 4706
spec 698 4649 699
spec 4707 2872 4708
spec 4692 1 4709
spec 4678 4406 4710
spec 4665 0 4711
mp 651 4712 705
+ 4648 2871
= 4714 4405
+ 4657 2879
= 4716 4411
+ 55 4657
+ 4718 2925
= 4719 4463
imp 4717 4720
imp 486 4721
+ 4669 2893
= 4723 8
+ 55 4669
+ 4725 2933
= 4726 406
imp 4724 4727
imp 486 4728
all 4729
+ 4682 2905
= 4731 8
+ 55 4682
+ 4733 2941
= 4734 213
imp 4732 4735
imp 505 4736
all 4737
all 4738
+ 4696 96
= 4740 8
+ 55 4696
+ 4742 519
= 4743 213
imp 4741 4744
imp 505 4745
all 4746
all 4747
all 4748
spec 535 4648 548
spec 4749 2871 4750
spec 4739 54 4751
spec 4730 4405 4752
spec 4722 8 4753
mp 486 4754 554
+ 4647 2865
= 4756 4084
+ 4656 2878
= 4758 4093
+ 51 4656
+ 4760 2957
= 4761 4505
imp 4759 4762
imp 651 4763
+ 4668 2892
= 4765 8
+ 51 4668
+ 4767 2965
= 4768 665
imp 4766 4769
imp 651 4770
all 4771
+ 4681 2904
= 4773 8
+ 51 4681
+ 4775 2973
= 4776 213
imp 4774 4777
imp 670 4778
all 4779
all 4780
+ 4695 96
= 4782 8
+ 51 4695
+ 4784 519
= 4785 213
imp 4783 4786
imp 670 4787
all 4788
all 4789
all 4790
spec 698 4647 699
spec 4791 2865 4792
spec 4781 1 4793
spec 4772 4084 4794
spec 4764 20 4795
mp 651 4796 705
+ 4646 2864
= 4798 4083
+ 4655 2877
= 4800 4092
+ 55 4655
+ 4802 2989
= 4803 4248
imp 4801 4804
imp 486 4805
+ 4667 2891
= 4807 8
+ 55 4667
+ 4809 2996
= 4810 406
imp 4808 4811
imp 486 4812
all 4813
+ 4680 2903
= 4815 8
+ 55 4680
+ 4817 3004
= 4818 213
imp 4816 4819
imp 505 4820
all 4821
all 4822
+ 4694 96
= 4824 8
+ 55 4694
+ 4826 519
= 4827 213
imp 4825 4828
imp 505 4829
all 4830
all 4831
all 4832
spec 535 4646 548
spec 4833 2864 4834
spec 4823 54 4835
spec 4814 4083 4836
spec 4806 96 4837
mp 486 4838 554
+ 4645 339
= 4840 4082
+ 4654 371
= 4842 4091
+ 51 4654
+ 4844 3024
= 4845 4291
imp 4843 4846
imp 363 4847
+ 4666 396
= 4849 8
+ 51 4666
+ 4851 3029
= 4852 406
imp 4850 4853
imp 363 4854
all 4855
+ 4679 420
= 4857 8
+ 51 4679
+ 4859 3035
= 4860 213
imp 4858 4861
imp 411 4862
all 4863
all 4864
+ 4693 96
= 4866 8
+ 51 4693
+ 4868 446
= 4869 213
imp 4867 4870
imp 411 4871
all 4872
all 4873
all 4874
spec 462 4645 475
spec 4875 339 4876
spec 4865 54 4877
spec 4856 4082 4878
spec 4848 111 4879
mp 363 4880 481
+ 55 1
+ 4882 708
= 4883 4332
imp 363 4884
imp 486 4885
= 4883 406
imp 713 4887
imp 486 4888
all 4889
= 4883 213
imp 713 4891
imp 505 4892
all 4893
all 4894
+ 4882 519
= 4896 213
imp 724 4897
imp 505 4898
all 4899
all 4900
all 4901
spec 535 1 548
spec 4902 54 4903
spec 4895 54 4904
spec 4890 54 4905
spec 4886 203 4906
mp 486 4907 554
mp 363 4908 481
mp 4841 4881 4909
mp 4799 4839 4910
mp 4757 4797 4911
mp 4715 4755 4912
mp 4653 4713 4913
= 4060 4650
+ 353 4658
= 1031 4916
+ 4916 0
= 4002 4918
imp 3061 4919
imp 4917 4920
= 4022 8
= 4023 11
imp 3065 4923
imp 4922 4924
all 4925
= 4389 8
+ 4389 20
= 4928 11
imp 183 4929
imp 4927 4930
all 4931
all 4932
spec 190 4060 255
spec 4933 2853 4934
spec 4926 4650 4935
spec 4921 2873 4936
= 1031 0
+ 353 4648
+ 51 4939
+ 4940 1046
+ 4939 1045
= 4942 4649
+ 195 4657
+ 4944 1052
= 4945 4658
+ 51 4944
+ 4947 1056
= 4948 4661
imp 4946 4949
imp 651 4950
+ 354 4669
+ 4952 1063
= 4953 8
+ 51 4952
+ 4955 1067
= 4956 665
imp 4954 4957
imp 651 4958
all 4959
+ 337 4682
+ 4961 1075
= 4962 8
+ 51 4961
+ 4964 1079
= 4965 213
imp 4963 4966
imp 670 4967
all 4968
all 4969
+ 338 4696
+ 4971 96
= 4972 8
+ 51 4971
+ 4974 519
= 4975 213
imp 4973 4976
imp 670 4977
all 4978
all 4979
all 4980
spec 698 4939 699
spec 4981 1045 4982
spec 4970 1 4983
spec 4960 4649 4984
spec 4951 0 4985
mp 651 4986 705
+ 4648 1044
= 4988 4648
+ 4657 1051
= 4990 4657
+ 51 4657
+ 4992 1108
= 4993 4718
imp 4991 4994
imp 363 4995
+ 4669 1062
= 4997 8
+ 51 4669
+ 4999 1116
= 5000 406
imp 4998 5001
imp 363 5002
all 5003
+ 4682 1074
= 5005 8
+ 51 4682
+ 5007 1125
= 5008 213
imp 5006 5009
imp 411 5010
all 5011
all 5012
+ 51 4696
+ 5014 446
= 5015 213
imp 4741 5016
imp 411 5017
all 5018
all 5019
all 5020
spec 462 4648 475
spec 5021 1044 5022
spec 5013 54 5023
spec 5004 4648 5024
spec 4996 8 5025
mp 363 5026 481
+ 4647 776
= 5028 4647
+ 4656 785
= 5030 4656
+ 4760 1146
= 5032 4760
imp 5031 5033
imp 651 5034
+ 4668 798
= 5036 8
+ 4767 1151
= 5038 665
imp 5037 5039
imp 651 5040
all 5041
+ 4681 812
= 5043 8
+ 4775 1157
= 5045 213
imp 5044 5046
imp 670 5047
all 5048
all 5049
spec 4791 776 4792
spec 5050 1 5051
spec 5042 4647 5052
spec 5035 20 5053
mp 651 5054 705
+ 4646 348
= 5056 4646
+ 4655 367
= 5058 4655
+ 4802 935
= 5060 4802
imp 5059 5061
imp 486 5062
+ 4667 392
= 5064 8
+ 4809 942
= 5066 406
imp 5065 5067
imp 486 5068
all 5069
+ 4680 416
= 5071 8
+ 4817 950
= 5073 213
imp 5072 5074
imp 505 5075
all 5076
all 5077
spec 4833 348 4834
spec 5078 54 5079
spec 5070 4646 5080
spec 5063 96 5081
mp 486 5082 554
+ 4645 347
= 5084 4645
+ 4654 366
= 5086 4654
+ 4844 654
= 5088 4844
imp 5087 5089
imp 651 5090
+ 4666 391
= 5092 8
+ 4851 662
= 5094 665
imp 5093 5095
imp 651 5096
all 5097
+ 4679 415
= 5099 8
+ 4859 673
= 5101 213
imp 5100 5102
imp 670 5103
all 5104
all 5105
+ 4868 519
= 5107 213
imp 4867 5108
imp 670 5109
all 5110
all 5111
all 5112
spec 698 4645 699
spec 5113 347 5114
spec 5106 1 5115
spec 5098 4645 5116
spec 5091 111 5117
mp 651 5118 705
+ 4882 707
= 5120 4882
imp 651 5121
imp 486 5122
= 5120 406
imp 994 5124
imp 486 5125
all 5126
= 5120 213
imp 994 5128
imp 505 5129
all 5130
all 5131
spec 4902 1 4903
spec 5132 54 5133
spec 5127 1 5134
spec 5123 203 5135
mp 486 5136 554
mp 651 5137 705
mp 5085 5119 5138
mp 5057 5083 5139
mp 5029 5055 5140
mp 4989 5027 5141
mp 4943 4987 5142
= 289 4940
+ 353 4944
= 759 5145
+ 5145 0
= 1031 5147
imp 183 5148
imp 5146 5149
= 2647 8
= 4022 11
imp 1019 5152
imp 5151 5153
all 5154
= 4388 8
+ 4388 20
= 5157 11
imp 183 5158
imp 5156 5159
all 5160
all 5161
spec 190 289 255
spec 5162 8 5163
spec 5155 4940 5164
spec 5150 1046 5165
+ 354 4646
+ 195 5167
+ 353 5168
+ 51 5169
+ 5170 1043
+ 5169 1042
= 5172 4939
+ 337 4655
+ 354 5174
+ 195 5175
+ 5176 1050
= 5177 4944
+ 51 5176
+ 5179 1055
= 5180 4947
imp 5178 5181
imp 651 5182
+ 338 4667
+ 337 5184
+ 354 5185
+ 5186 1061
= 5187 8
+ 51 5186
+ 5189 1066
= 5190 665
imp 5188 5191
imp 651 5192
all 5193
+ 365 4680
+ 338 5195
+ 337 5196
+ 5197 1073
= 5198 8
+ 51 5197
+ 5200 1078
= 5201 213
imp 5199 5202
imp 670 5203
all 5204
all 5205
+ 390 4694
+ 365 5207
+ 338 5208
+ 5209 96
= 5210 8
+ 51 5209
+ 5212 519
= 5213 213
imp 5211 5214
imp 670 5215
all 5216
all 5217
all 5218
spec 698 5169 699
spec 5219 1042 5220
spec 5206 1 5221
spec 5194 4939 5222
spec 5183 0 5223
mp 651 5224 705
+ 5168 773
= 5226 4648
+ 5175 783
= 5228 4657
+ 51 5175
+ 5230 1107
= 5231 4992
imp 5229 5232
imp 651 5233
+ 5185 796
= 5235 8
+ 51 5185
+ 5237 1115
= 5238 665
imp 5236 5239
imp 651 5240
all 5241
+ 5196 810
= 5243 8
+ 51 5196
+ 5245 1124
= 5246 213
imp 5244 5247
imp 670 5248
all 5249
all 5250
+ 5208 96
= 5252 8
+ 51 5208
+ 5254 519
= 5255 213
imp 5253 5256
imp 670 5257
all 5258
all 5259
all 5260
spec 698 5168 699
spec 5261 773 5262
spec 5251 1 5263
spec 5242 4648 5264
spec 5234 8 5265
mp 651 5266 705
+ 5167 349
= 5268 4647
+ 5174 368
= 5270 4656
+ 51 5174
+ 5272 892
= 5273 4760
imp 5271 5274
imp 651 5275
+ 5184 393
= 5277 8
+ 51 5184
+ 5279 900
= 5280 665
imp 5278 5281
imp 651 5282
all 5283
+ 5195 417
= 5285 8
+ 51 5195
+ 5287 909
= 5288 213
imp 5286 5289
imp 670 5290
all 5291
all 5292
+ 5207 96
= 5294 8
+ 51 5207
+ 5296 519
= 5297 213
imp 5295 5298
imp 670 5299
all 5300
all 5301
all 5302
spec 698 5167 699
spec 5303 349 5304
spec 5293 1 5305
spec 5284 4647 5306
spec 5276 20 5307
mp 651 5308 705
+ 51 4655
+ 5310 606
= 5311 4802
imp 5059 5312
imp 363 5313
+ 51 4667
+ 5315 615
= 5316 406
imp 5065 5317
imp 363 5318
all 5319
+ 51 4680
+ 5321 624
= 5322 213
imp 5072 5323
imp 411 5324
all 5325
all 5326
+ 51 4694
+ 5328 446
= 5329 213
imp 4825 5330
imp 411 5331
all 5332
all 5333
all 5334
spec 462 4646 475
spec 5335 348 5336
spec 5327 54 5337
spec 5320 4646 5338
spec 5314 96 5339
mp 363 5340 481
mp 5057 5341 5139
mp 5269 5309 5342
mp 5227 5267 5343
mp 5173 5225 5344
= 203 5170
+ 353 5176
= 202 5347
+ 5347 0
= 759 5349
imp 1025 5350
imp 5348 5351
= 2647 11
imp 2543 5353
imp 3914 5354
all 5355
= 413 8
+ 413 20
= 5358 11
imp 183 5359
imp 5357 5360
all 5361
all 5362
spec 190 203 255
spec 5363 96 5364
spec 5356 5170 5365
spec 5352 1043 5366
= 0 5347
= 5347 0
spec 6 203 255
+ 1 5169
+ 1 5176
= 5372 5
= 5176 0
+ 1 5168
+ 1 5175
= 5376 5
= 5175 0
+ 1 5167
+ 1 5174
= 5380 5
= 5174 0
+ 1 4646
+ 1 4655
= 5384 5
= 4655 0
+ 1 4645
+ 1 4654
= 5388 5
= 4654 0
+ 203 1
add0 203
law 5392
= 4654 2
spec 56 203 255
refl 4645
law 5396
subst 5394 388 203 5395 5397
subst 5390 5391 203 5393 5398
refl 5387
law 5400
subst 5389 4645 203 5399 5401
+ 0 4654
= 4655 5403
refl 4646
law 5405
subst 5404 337 1 1243 5406
subst 5386 5387 463 5402 5407
subst 5386 463 203 5370 5408
refl 5383
law 5410
subst 5385 4646 203 5409 5411
+ 0 4655
= 5174 5413
refl 5167
law 5415
subst 5414 354 1 1322 5416
subst 5382 5383 463 5412 5417
subst 5382 463 203 5370 5418
refl 5379
law 5420
subst 5381 5167 203 5419 5421
+ 0 5174
= 5175 5423
refl 5168
law 5425
subst 5424 195 1 1265 5426
subst 5378 5379 463 5422 5427
subst 5378 463 203 5370 5428
refl 5375
law 5430
subst 5377 5168 203 5429 5431
+ 0 5175
= 5176 5433
refl 5169
law 5435
subst 5434 353 1 1276 5436
subst 5374 5375 463 5432 5437
subst 5374 463 203 5370 5438
refl 5371
law 5440
subst 5373 5169 203 5439 5441
+ 0 5176
= 5347 5443
refl 5170
law 5445
subst 5444 51 1 1287 5446
subst 5369 5371 463 5442 5447
subst 5369 463 203 5370 5448
subst 5368 5170 203 5449 5446
mp 5346 5367 5450
mp 1181 5451 1293
subst 3700 5171 4940 5345 5452
mp 5144 5166 5453
mp 1180 5454 1359
subst 4938 4941 4650 5143 5455
mp 4915 4937 5456
mp 3060 5457 3357
subst 4644 4651 4407 4914 5458
mp 4621 4643 5459
mp 1015 5460 1412
subst 4404 4408 4087 4620 5461
mp 4376 4403 5462
mp 744 5463 1791
subst 4081 4088 4079 4375 5464
refl 4063
law 5466
subst 4080 4063 4079 5465 5467
+ 4079 1797
+ 4078 1419
= 5470 4078
+ 4101 1424
= 5472 4101
+ 4105 1803
= 5474 4105
imp 5473 5475
imp 486 5476
+ 435 4073
+ 412 5478
+ 388 5479
+ 364 5480
+ 336 5481
+ 5482 1433
= 5483 8
+ 55 5482
+ 5485 1814
= 5486 406
imp 5484 5487
imp 486 5488
all 5489
+ 3393 4073
+ 435 5491
+ 412 5492
+ 388 5493
+ 364 5494
+ 5495 1443
= 5496 8
+ 55 5495
+ 5498 1826
= 5499 213
imp 5497 5500
imp 505 5501
all 5502
all 5503
+ 4136 4073
+ 3393 5505
+ 435 5506
+ 412 5507
+ 388 5508
+ 5509 96
= 5510 8
+ 55 5509
+ 5512 519
= 5513 213
imp 5511 5514
imp 505 5515
all 5516
all 5517
all 5518
spec 535 4078 548
spec 5519 1419 5520
spec 5504 54 5521
spec 5490 4078 5522
spec 5477 0 5523
mp 486 5524 554
+ 4077 1044
= 5526 4077
+ 4100 1051
= 5528 4100
+ 4164 1479
= 5530 4164
imp 5529 5531
imp 486 5532
+ 5481 1062
= 5534 8
+ 55 5481
+ 5536 1486
= 5537 406
imp 5535 5538
imp 486 5539
all 5540
+ 5494 1074
= 5542 8
+ 55 5494
+ 5544 1494
= 5545 213
imp 5543 5546
imp 505 5547
all 5548
all 5549
+ 5508 96
= 5551 8
+ 55 5508
+ 5553 519
= 5554 213
imp 5552 5555
imp 505 5556
all 5557
all 5558
all 5559
spec 535 4077 548
spec 5560 1044 5561
spec 5550 54 5562
spec 5541 4077 5563
spec 5533 8 5564
mp 486 5565 554
+ 4076 776
= 5567 4076
+ 4099 785
= 5569 4099
+ 4207 1146
= 5571 4207
imp 5570 5572
imp 486 5573
+ 5480 798
= 5575 8
+ 55 5480
+ 5577 1151
= 5578 406
imp 5576 5579
imp 486 5580
all 5581
+ 5493 812
= 5583 8
+ 55 5493
+ 5585 1157
= 5586 213
imp 5584 5587
imp 505 5588
all 5589
all 5590
+ 5507 96
= 5592 8
+ 55 5507
+ 5594 519
= 5595 213
imp 5593 5596
imp 505 5597
all 5598
all 5599
all 5600
spec 535 4076 548
spec 5601 776 5602
spec 5591 54 5603
spec 5582 4076 5604
spec 5574 20 5605
mp 486 5606 554
+ 4075 348
= 5608 4075
+ 4098 367
= 5610 4098
+ 4250 935
= 5612 4250
imp 5611 5613
imp 486 5614
+ 5479 392
= 5616 8
+ 55 5479
+ 5618 942
= 5619 406
imp 5617 5620
imp 486 5621
all 5622
+ 5492 416
= 5624 8
+ 55 5492
+ 5626 950
= 5627 213
imp 5625 5628
imp 505 5629
all 5630
all 5631
+ 5506 96
= 5633 8
+ 55 5506
+ 5635 519
= 5636 213
imp 5634 5637
imp 505 5638
all 5639
all 5640
all 5641
spec 535 4075 548
spec 5642 348 5643
spec 5632 54 5644
spec 5623 4075 5645
spec 5615 96 5646
mp 486 5647 554
+ 4074 347
= 5649 4074
+ 4097 366
= 5651 4097
+ 4293 654
= 5653 4293
imp 5652 5654
imp 486 5655
+ 5478 391
= 5657 8
+ 55 5478
+ 5659 662
= 5660 406
imp 5658 5661
imp 486 5662
all 5663
+ 5491 415
= 5665 8
+ 55 5491
+ 5667 673
= 5668 213
imp 5666 5669
imp 505 5670
all 5671
all 5672
+ 5505 96
= 5674 8
+ 55 5505
+ 5676 519
= 5677 213
imp 5675 5678
imp 505 5679
all 5680
all 5681
all 5682
spec 535 4074 548
spec 5683 347 5684
spec 5673 54 5685
spec 5664 4074 5686
spec 5656 111 5687
mp 486 5688 554
+ 4073 1
= 5690 4073
+ 4334 707
= 5692 4334
imp 5691 5693
imp 486 5694
= 5690 8
= 5692 406
imp 5696 5697
imp 486 5698
all 5699
= 5692 213
imp 5696 5701
imp 505 5702
all 5703
all 5704
+ 4073 96
= 5706 8
+ 4334 519
= 5708 213
imp 5707 5709
imp 505 5710
all 5711
all 5712
all 5713
spec 535 4073 548
spec 5714 1 5715
spec 5705 54 5716
spec 5700 4073 5717
spec 5695 203 5718
mp 486 5719 554
spec 3 4073 255
mp 5691 5720 5721
mp 5650 5689 5722
mp 5609 5648 5723
mp 5568 5607 5724
mp 5527 5566 5725
mp 5471 5525 5726
= 4064 4079
+ 334 4101
= 3991 5729
+ 5729 0
= 4071 5731
imp 1973 5732
imp 5730 5733
= 4020 8
+ 4020 1
= 5736 11
imp 1973 5737
imp 5735 5738
all 5739
= 4047 8
+ 4047 20
= 5742 11
imp 183 5743
imp 5741 5744
all 5745
all 5746
spec 190 4064 255
spec 5747 1 5748
spec 5740 4079 5749
spec 5734 1797 5750
= 3991 0
+ 54 4000
+ 54 3990
= 5754 0
+ 55 4086
+ 1418 5756
+ 357 4086
= 5758 4078
+ 375 4095
= 5760 4101
+ 55 4095
+ 1427 5762
= 5763 4105
imp 5761 5764
imp 363 5765
+ 400 4113
= 5767 8
+ 55 4113
+ 1436 5769
= 5770 406
imp 5768 5771
imp 363 5772
all 5773
+ 424 4126
= 5775 8
+ 55 4126
+ 1446 5777
= 5778 213
imp 5776 5779
imp 411 5780
all 5781
all 5782
spec 1468 4086 1469
spec 5783 54 5784
spec 5774 4078 5785
spec 5766 0 5786
mp 363 5787 481
+ 356 4085
= 5789 4077
+ 374 4094
= 5791 4100
+ 490 4162
= 5793 4164
imp 5792 5794
imp 363 5795
+ 399 4112
= 5797 8
+ 499 4170
= 5799 406
imp 5798 5800
imp 363 5801
all 5802
+ 423 4125
= 5804 8
+ 509 4178
= 5806 213
imp 5805 5807
imp 411 5808
all 5809
all 5810
spec 2061 4085 2062
spec 5811 54 5812
spec 5803 4077 5813
spec 5796 8 5814
mp 363 5815 481
+ 355 4084
= 5817 4076
+ 373 4093
= 5819 4099
+ 561 4205
= 5821 4207
imp 5820 5822
imp 363 5823
+ 398 4111
= 5825 8
+ 570 4213
= 5827 406
imp 5826 5828
imp 363 5829
all 5830
+ 422 4124
= 5832 8
+ 579 4221
= 5834 213
imp 5833 5835
imp 411 5836
all 5837
all 5838
spec 2097 4084 2098
spec 5839 54 5840
spec 5831 4076 5841
spec 5824 20 5842
mp 363 5843 481
+ 340 4083
= 5845 4075
+ 372 4092
= 5847 4098
+ 607 4248
= 5849 4250
imp 5848 5850
imp 363 5851
+ 397 4110
= 5853 8
+ 616 4256
= 5855 406
imp 5854 5856
imp 363 5857
all 5858
+ 421 4123
= 5860 8
+ 625 4264
= 5862 213
imp 5861 5863
imp 411 5864
all 5865
all 5866
spec 2125 4083 2126
spec 5867 54 5868
spec 5859 4075 5869
spec 5852 96 5870
mp 363 5871 481
+ 339 4082
= 5873 4074
+ 371 4091
= 5875 4097
+ 655 4291
= 5877 4293
imp 5876 5878
imp 363 5879
+ 396 4109
= 5881 8
+ 663 4299
= 5883 406
imp 5882 5884
imp 363 5885
all 5886
+ 420 4122
= 5888 8
+ 674 4307
= 5890 213
imp 5889 5891
imp 411 5892
all 5893
all 5894
spec 3250 4082 3251
spec 5895 54 5896
spec 5887 4074 5897
spec 5880 111 5898
mp 363 5899 481
+ 708 4332
= 5901 4334
imp 4331 5902
imp 363 5903
= 5901 406
imp 4338 5905
imp 363 5906
all 5907
= 5901 213
imp 4338 5909
imp 411 5910
all 5911
all 5912
+ 708 446
= 5914 213
imp 1649 5915
imp 411 5916
all 5917
all 5918
all 5919
spec 462 54 475
spec 5920 54 5921
spec 5913 54 5922
spec 5908 4073 5923
spec 5904 203 5924
mp 363 5925 481
mp 4331 5926 4369
mp 5874 5900 5927
mp 5846 5872 5928
mp 5818 5844 5929
mp 5790 5816 5930
mp 5759 5788 5931
= 4000 5756
= 3990 0
= 5754 1673
imp 5934 5935
imp 1672 5936
= 4019 0
+ 54 4019
= 5939 11
imp 5938 5940
imp 1677 5941
all 5942
spec 1683 4000 1684
spec 5943 1418 5944
spec 5937 5756 5945
mp 1670 5946 1753
+ 353 4085
+ 55 5948
+ 5949 1046
+ 5948 1045
= 5951 4086
+ 195 4094
+ 5953 1052
= 5954 4095
+ 55 5953
+ 5956 1056
= 5957 5762
imp 5955 5958
imp 486 5959
+ 354 4112
+ 5961 1063
= 5962 8
+ 55 5961
+ 5964 1067
= 5965 406
imp 5963 5966
imp 486 5967
all 5968
+ 337 4125
+ 5970 1075
= 5971 8
+ 55 5970
+ 5973 1079
= 5974 213
imp 5972 5975
imp 505 5976
all 5977
all 5978
+ 338 4140
+ 5980 96
= 5981 8
+ 55 5980
+ 5983 519
= 5984 213
imp 5982 5985
imp 505 5986
all 5987
all 5988
all 5989
spec 535 5948 548
spec 5990 1045 5991
spec 5979 54 5992
spec 5969 4086 5993
spec 5960 0 5994
mp 486 5995 554
+ 4085 1044
= 5997 4085
+ 4094 1051
= 5999 4094
+ 51 4094
+ 6001 1108
= 6002 4162
imp 6000 6003
imp 363 6004
+ 4112 1062
= 6006 8
+ 51 4112
+ 6008 1116
= 6009 406
imp 6007 6010
imp 363 6011
all 6012
+ 4125 1074
= 6014 8
+ 51 4125
+ 6016 1125
= 6017 213
imp 6015 6018
imp 411 6019
all 6020
all 6021
+ 51 4140
+ 6023 446
= 6024 213
imp 4186 6025
imp 411 6026
all 6027
all 6028
all 6029
spec 462 4085 475
spec 6030 1044 6031
spec 6022 54 6032
spec 6013 4085 6033
spec 6005 8 6034
mp 363 6035 481
+ 4205 1146
= 6037 4205
imp 4504 6038
imp 486 6039
+ 4213 1151
= 6041 406
imp 4511 6042
imp 486 6043
all 6044
+ 4221 1157
= 6046 213
imp 4519 6047
imp 505 6048
all 6049
all 6050
spec 4237 776 4238
spec 6051 54 6052
spec 6045 4084 6053
spec 6040 20 6054
mp 486 6055 554
mp 4502 6056 4617
mp 5998 6036 6057
mp 5952 5996 6058
= 3999 5949
+ 334 5953
= 3989 6061
+ 6061 0
= 3990 6063
imp 183 6064
imp 6062 6065
= 4018 8
= 4019 11
imp 1019 6068
imp 6067 6069
all 6070
= 4045 8
+ 4045 20
= 6073 11
imp 183 6074
imp 6072 6075
all 6076
all 6077
spec 190 3999 255
spec 6078 8 6079
spec 6071 5949 6080
spec 6066 1046 6081
= 3989 0
+ 364 4645
+ 336 6084
+ 335 6085
+ 353 6086
+ 51 6087
+ 6088 358
+ 6087 357
= 6090 5948
+ 388 4654
+ 364 6092
+ 336 6093
+ 195 6094
+ 6095 375
= 6096 5953
+ 51 6095
+ 6098 382
= 6099 5956
imp 6097 6100
imp 363 6101
+ 412 4666
+ 388 6103
+ 364 6104
+ 354 6105
+ 6106 400
= 6107 8
+ 51 6106
+ 6109 404
= 6110 406
imp 6108 6111
imp 363 6112
all 6113
+ 435 4679
+ 412 6115
+ 388 6116
+ 337 6117
+ 6118 424
= 6119 8
+ 51 6118
+ 6121 428
= 6122 213
imp 6120 6123
imp 411 6124
all 6125
all 6126
+ 3393 4693
+ 435 6128
+ 412 6129
+ 338 6130
+ 6131 96
= 6132 8
+ 51 6131
+ 6134 446
= 6135 213
imp 6133 6136
imp 411 6137
all 6138
all 6139
all 6140
spec 462 6087 475
spec 6141 357 6142
spec 6127 54 6143
spec 6114 5948 6144
spec 6102 0 6145
mp 363 6146 481
+ 6086 356
= 6148 4085
+ 6094 374
= 6150 4094
+ 51 6094
+ 6152 490
= 6153 6001
imp 6151 6154
imp 651 6155
+ 6105 399
= 6157 8
+ 51 6105
+ 6159 499
= 6160 665
imp 6158 6161
imp 651 6162
all 6163
+ 6117 423
= 6165 8
+ 51 6117
+ 6167 509
= 6168 213
imp 6166 6169
imp 670 6170
all 6171
all 6172
+ 6130 96
= 6174 8
+ 51 6130
+ 6176 519
= 6177 213
imp 6175 6178
imp 670 6179
all 6180
all 6181
all 6182
spec 698 6086 699
spec 6183 356 6184
spec 6173 1 6185
spec 6164 4085 6186
spec 6156 8 6187
mp 651 6188 705
+ 6085 355
= 6190 4084
+ 6093 373
= 6192 4093
+ 55 6093
+ 6194 561
= 6195 4205
imp 6193 6196
imp 486 6197
+ 6104 398
= 6199 8
+ 55 6104
+ 6201 570
= 6202 406
imp 6200 6203
imp 486 6204
all 6205
+ 6116 422
= 6207 8
+ 55 6116
+ 6209 579
= 6210 213
imp 6208 6211
imp 505 6212
all 6213
all 6214
+ 6129 96
= 6216 8
+ 55 6129
+ 6218 519
= 6219 213
imp 6217 6220
imp 505 6221
all 6222
all 6223
all 6224
spec 535 6085 548
spec 6225 355 6226
spec 6215 54 6227
spec 6206 4084 6228
spec 6198 20 6229
mp 486 6230 554
+ 6084 340
= 6232 4083
+ 6092 372
= 6234 4092
+ 55 6092
+ 6236 607
= 6237 4248
imp 6235 6238
imp 486 6239
+ 6103 397
= 6241 8
+ 55 6103
+ 6243 616
= 6244 406
imp 6242 6245
imp 486 6246
all 6247
+ 6115 421
= 6249 8
+ 55 6115
+ 6251 625
= 6252 213
imp 6250 6253
imp 505 6254
all 6255
all 6256
+ 6128 96
= 6258 8
+ 55 6128
+ 6260 519
= 6261 213
imp 6259 6262
imp 505 6263
all 6264
all 6265
all 6266
spec 535 6084 548
spec 6267 340 6268
spec 6257 54 6269
spec 6248 4083 6270
spec 6240 96 6271
mp 486 6272 554
+ 55 4654
+ 6274 655
= 6275 4291
imp 4843 6276
imp 486 6277
+ 55 4666
+ 6279 663
= 6280 406
imp 4850 6281
imp 486 6282
all 6283
+ 55 4679
+ 6285 674
= 6286 213
imp 4858 6287
imp 505 6288
all 6289
all 6290
+ 55 4693
+ 6292 519
= 6293 213
imp 4867 6294
imp 505 6295
all 6296
all 6297
all 6298
spec 535 4645 548
spec 6299 339 6300
spec 6291 54 6301
spec 6284 4082 6302
spec 6278 111 6303
mp 486 6304 554
mp 4841 6305 4909
mp 6233 6273 6306
mp 6191 6231 6307
mp 6149 6189 6308
mp 6091 6147 6309
= 245 358
= 3998 6088
+ 353 6095
= 3988 6313
= 230 0
+ 6313 0
= 3989 6316
imp 6315 6317
imp 6314 6318
= 4016 8
= 4017 0
= 4018 11
imp 6321 6322
imp 6320 6323
all 6324
= 4043 8
+ 4043 20
= 6327 11
imp 183 6328
imp 6326 6329
all 6330
all 6331
spec 190 3998 255
spec 6332 245 6333
spec 6325 6088 6334
spec 6319 358 6335
= 3988 0
+ 195 6085
+ 353 6338
+ 51 6339
+ 6340 779
+ 6339 778
= 6342 6087
+ 354 6093
+ 195 6344
+ 6345 787
= 6346 6095
+ 51 6345
+ 6348 791
= 6349 6098
imp 6347 6350
imp 651 6351
+ 337 6104
+ 354 6353
+ 6354 800
= 6355 8
+ 51 6354
+ 6357 804
= 6358 665
imp 6356 6359
imp 651 6360
all 6361
+ 338 6116
+ 337 6363
+ 6364 814
= 6365 8
+ 51 6364
+ 6367 818
= 6368 213
imp 6366 6369
imp 670 6370
all 6371
all 6372
+ 365 6129
+ 338 6374
+ 6375 96
= 6376 8
+ 51 6375
+ 6378 519
= 6379 213
imp 6377 6380
imp 670 6381
all 6382
all 6383
all 6384
spec 698 6339 699
spec 6385 778 6386
spec 6373 1 6387
spec 6362 6087 6388
spec 6352 0 6389
mp 651 6390 705
+ 6338 777
= 6392 6086
+ 6344 786
= 6394 6094
+ 51 6344
+ 6396 848
= 6397 6152
imp 6395 6398
imp 651 6399
+ 6353 799
= 6401 8
+ 51 6353
+ 6403 856
= 6404 665
imp 6402 6405
imp 651 6406
all 6407
+ 6363 813
= 6409 8
+ 51 6363
+ 6411 865
= 6412 213
imp 6410 6413
imp 670 6414
all 6415
all 6416
+ 6374 96
= 6418 8
+ 51 6374
+ 6420 519
= 6421 213
imp 6419 6422
imp 670 6423
all 6424
all 6425
all 6426
spec 698 6338 699
spec 6427 777 6428
spec 6417 1 6429
spec 6408 6086 6430
spec 6400 8 6431
mp 651 6432 705
+ 6085 776
= 6434 6085
+ 6093 785
= 6436 6093
+ 51 6093
+ 6438 893
= 6439 6194
imp 6437 6440
imp 363 6441
+ 6104 798
= 6443 8
+ 51 6104
+ 6445 901
= 6446 406
imp 6444 6447
imp 363 6448
all 6449
+ 6116 812
= 6451 8
+ 51 6116
+ 6453 910
= 6454 213
imp 6452 6455
imp 411 6456
all 6457
all 6458
+ 51 6129
+ 6460 446
= 6461 213
imp 6217 6462
imp 411 6463
all 6464
all 6465
all 6466
spec 462 6085 475
spec 6467 776 6468
spec 6459 54 6469
spec 6450 6085 6470
spec 6442 20 6471
mp 363 6472 481
+ 6084 348
= 6474 6084
+ 6092 367
= 6476 6092
+ 6236 935
= 6478 6236
imp 6477 6479
imp 486 6480
+ 6103 392
= 6482 8
+ 6243 942
= 6484 406
imp 6483 6485
imp 486 6486
all 6487
+ 6115 416
= 6489 8
+ 6251 950
= 6491 213
imp 6490 6492
imp 505 6493
all 6494
all 6495
spec 6267 348 6268
spec 6496 54 6497
spec 6488 6084 6498
spec 6481 96 6499
mp 486 6500 554
+ 6274 654
= 6502 6274
imp 5087 6503
imp 486 6504
+ 6279 662
= 6506 406
imp 5093 6507
imp 486 6508
all 6509
+ 6285 673
= 6511 213
imp 5100 6512
imp 505 6513
all 6514
all 6515
spec 6299 347 6300
spec 6516 54 6517
spec 6510 4645 6518
spec 6505 111 6519
mp 486 6520 554
mp 5085 6521 5138
mp 6475 6501 6522
mp 6435 6473 6523
mp 6393 6433 6524
mp 6343 6391 6525
= 3997 6340
+ 353 6345
= 3987 6528
+ 6528 0
= 3988 6530
imp 1019 6531
imp 6529 6532
= 4015 8
= 4016 11
imp 1025 6535
imp 6534 6536
all 6537
= 4042 8
+ 4042 20
= 6540 11
imp 183 6541
imp 6539 6542
all 6543
all 6544
spec 190 3997 255
spec 6545 20 6546
spec 6538 6340 6547
spec 6533 779 6548
= 3987 0
+ 354 6084
+ 195 6551
+ 353 6552
+ 51 6553
+ 6554 1043
+ 6553 1042
= 6556 6339
+ 337 6092
+ 354 6558
+ 195 6559
+ 6560 1050
= 6561 6345
+ 51 6560
+ 6563 1055
= 6564 6348
imp 6562 6565
imp 651 6566
+ 338 6103
+ 337 6568
+ 354 6569
+ 6570 1061
= 6571 8
+ 51 6570
+ 6573 1066
= 6574 665
imp 6572 6575
imp 651 6576
all 6577
+ 365 6115
+ 338 6579
+ 337 6580
+ 6581 1073
= 6582 8
+ 51 6581
+ 6584 1078
= 6585 213
imp 6583 6586
imp 670 6587
all 6588
all 6589
+ 390 6128
+ 365 6591
+ 338 6592
+ 6593 96
= 6594 8
+ 51 6593
+ 6596 519
= 6597 213
imp 6595 6598
imp 670 6599
all 6600
all 6601
all 6602
spec 698 6553 699
spec 6603 1042 6604
spec 6590 1 6605
spec 6578 6339 6606
spec 6567 0 6607
mp 651 6608 705
+ 6552 773
= 6610 6338
+ 6559 783
= 6612 6344
+ 51 6559
+ 6614 1107
= 6615 6396
imp 6613 6616
imp 651 6617
+ 6569 796
= 6619 8
+ 51 6569
+ 6621 1115
= 6622 665
imp 6620 6623
imp 651 6624
all 6625
+ 6580 810
= 6627 8
+ 51 6580
+ 6629 1124
= 6630 213
imp 6628 6631
imp 670 6632
all 6633
all 6634
+ 6592 96
= 6636 8
+ 51 6592
+ 6638 519
= 6639 213
imp 6637 6640
imp 670 6641
all 6642
all 6643
all 6644
spec 698 6552 699
spec 6645 773 6646
spec 6635 1 6647
spec 6626 6338 6648
spec 6618 8 6649
mp 651 6650 705
+ 6551 349
= 6652 6085
+ 6558 368
= 6654 6093
+ 51 6558
+ 6656 892
= 6657 6438
imp 6655 6658
imp 651 6659
+ 6568 393
= 6661 8
+ 51 6568
+ 6663 900
= 6664 665
imp 6662 6665
imp 651 6666
all 6667
+ 6579 417
= 6669 8
+ 51 6579
+ 6671 909
= 6672 213
imp 6670 6673
imp 670 6674
all 6675
all 6676
+ 6591 96
= 6678 8
+ 51 6591
+ 6680 519
= 6681 213
imp 6679 6682
imp 670 6683
all 6684
all 6685
all 6686
spec 698 6551 699
spec 6687 349 6688
spec 6677 1 6689
spec 6668 6085 6690
spec 6660 20 6691
mp 651 6692 705
+ 51 6092
+ 6694 606
= 6695 6236
imp 6477 6696
imp 363 6697
+ 51 6103
+ 6699 615
= 6700 406
imp 6483 6701
imp 363 6702
all 6703
+ 51 6115
+ 6705 624
= 6706 213
imp 6490 6707
imp 411 6708
all 6709
all 6710
+ 51 6128
+ 6712 446
= 6713 213
imp 6259 6714
imp 411 6715
all 6716
all 6717
all 6718
spec 462 6084 475
spec 6719 348 6720
spec 6711 54 6721
spec 6704 6084 6722
spec 6698 96 6723
mp 363 6724 481
mp 6475 6725 6522
mp 6653 6693 6726
mp 6611 6651 6727
mp 6557 6609 6728
= 284 6554
+ 353 6560
= 307 6731
+ 6731 0
= 3987 6733
imp 1025 6734
imp 6732 6735
= 4014 8
= 4015 11
imp 2543 6738
imp 6737 6739
all 6740
= 4041 8
+ 4041 20
= 6743 11
imp 183 6744
imp 6742 6745
all 6746
all 6747
spec 190 284 255
spec 6748 96 6749
spec 6741 6554 6750
spec 6736 1043 6751
= 307 0
+ 3080 5170
+ 3079 5169
= 6755 6553
+ 3087 5176
= 6757 6560
+ 3090 5179
= 6759 6563
imp 6758 6760
imp 651 6761
+ 3098 5186
= 6763 8
+ 3101 5189
= 6765 665
imp 6764 6766
imp 651 6767
all 6768
+ 3110 5197
= 6770 8
+ 3113 5200
= 6772 213
imp 6771 6773
imp 670 6774
all 6775
all 6776
spec 3747 5169 3748
spec 6777 1 6778
spec 6769 6553 6779
spec 6762 0 6780
mp 651 6781 705
+ 3078 5168
= 6783 6552
+ 3086 5175
= 6785 6559
+ 3137 5230
= 6787 6614
imp 6786 6788
imp 651 6789
+ 3097 5185
= 6791 8
+ 3144 5237
= 6793 665
imp 6792 6794
imp 651 6795
all 6796
+ 3109 5196
= 6798 8
+ 3152 5245
= 6800 213
imp 6799 6801
imp 670 6802
all 6803
all 6804
spec 3786 5168 3787
spec 6805 1 6806
spec 6797 6552 6807
spec 6790 8 6808
mp 651 6809 705
+ 3077 5167
= 6811 6551
+ 3085 5174
= 6813 6558
+ 3168 5272
= 6815 6656
imp 6814 6816
imp 651 6817
+ 3096 5184
= 6819 8
+ 3175 5279
= 6821 665
imp 6820 6822
imp 651 6823
all 6824
+ 3108 5195
= 6826 8
+ 3183 5287
= 6828 213
imp 6827 6829
imp 670 6830
all 6831
all 6832
+ 3818 519
= 6834 213
imp 3817 6835
imp 670 6836
all 6837
all 6838
all 6839
spec 698 3077 699
spec 6840 5167 6841
spec 6833 1 6842
spec 6825 6551 6843
spec 6818 20 6844
mp 651 6845 705
+ 3076 4646
= 6847 6084
+ 3084 4655
= 6849 6092
+ 3199 5310
= 6851 6694
imp 6850 6852
imp 651 6853
+ 3095 4667
= 6855 8
+ 3206 5315
= 6857 665
imp 6856 6858
imp 651 6859
all 6860
+ 3107 4680
= 6862 8
+ 3214 5321
= 6864 213
imp 6863 6865
imp 670 6866
all 6867
all 6868
spec 3864 4646 3865
spec 6869 1 6870
spec 6861 6084 6871
spec 6854 96 6872
mp 651 6873 705
+ 347 4645
= 6875 4645
+ 366 4654
= 6877 4654
+ 3226 4844
= 6879 6274
imp 6878 6880
imp 486 6881
+ 391 4666
= 6883 8
+ 3231 4851
= 6885 406
imp 6884 6886
imp 486 6887
all 6888
+ 415 4679
= 6890 8
+ 3237 4859
= 6892 213
imp 6891 6893
imp 505 6894
all 6895
all 6896
spec 3893 4645 3894
spec 6897 54 6898
spec 6889 4645 6899
spec 6882 111 6900
mp 486 6901 554
+ 707 4882
= 6903 4882
imp 651 6904
imp 363 6905
= 6903 406
imp 994 6907
imp 363 6908
all 6909
= 6903 213
imp 994 6911
imp 411 6912
all 6913
all 6914
+ 707 446
= 6916 213
imp 724 6917
imp 411 6918
all 6919
all 6920
all 6921
spec 462 1 475
spec 6922 1 6923
spec 6915 54 6924
spec 6910 1 6925
spec 6906 203 6926
mp 363 6927 481
mp 651 6928 705
mp 6876 6902 6929
mp 6848 6874 6930
mp 6812 6846 6931
mp 6784 6810 6932
mp 6756 6782 6933
= 307 3906
imp 3266 6935
imp 3905 6936
= 389 0
= 4014 11
imp 6938 6939
imp 1193 6940
all 6941
spec 3919 203 3920
spec 6942 3080 6943
spec 6937 5170 6944
mp 3262 6945 3353
mp 5346 6946 5450
subst 6753 6754 6554 6934 6947
mp 6730 6752 6948
mp 1181 6949 1293
subst 6550 6555 6340 6729 6950
mp 6527 6549 6951
mp 1015 6952 1412
subst 6337 6341 6088 6526 6953
mp 6312 6336 6954
+ 1420 1418
+ 1419 357
= 6957 357
+ 1424 375
= 6959 375
+ 1428 1427
= 6961 382
imp 6960 6962
imp 486 6963
+ 1433 400
= 6965 8
+ 1437 1436
= 6967 406
imp 6966 6968
imp 486 6969
all 6970
+ 1443 424
= 6972 8
+ 1447 1446
= 6974 213
imp 6973 6975
imp 505 6976
all 6977
all 6978
+ 365 2407
+ 338 6980
+ 6981 96
= 6982 8
+ 55 6981
+ 6984 519
= 6985 213
imp 6983 6986
imp 505 6987
all 6988
all 6989
all 6990
spec 535 1419 548
spec 6991 357 6992
spec 6979 54 6993
spec 6971 357 6994
spec 6964 0 6995
mp 486 6996 554
+ 1044 356
= 6998 356
+ 1051 374
= 7000 374
+ 1479 490
= 7002 490
imp 7001 7003
imp 651 7004
+ 1062 399
= 7006 8
+ 1486 499
= 7008 665
imp 7007 7009
imp 651 7010
all 7011
+ 1074 423
= 7013 8
+ 1494 509
= 7015 213
imp 7014 7016
imp 670 7017
all 7018
all 7019
+ 6980 96
= 7021 8
+ 51 6980
+ 7023 519
= 7024 213
imp 7022 7025
imp 670 7026
all 7027
all 7028
all 7029
spec 698 1044 699
spec 7030 356 7031
spec 7020 1 7032
spec 7012 356 7033
spec 7005 8 7034
mp 651 7035 705
+ 776 355
= 7037 355
+ 785 373
= 7039 373
+ 1146 561
= 7041 561
imp 7040 7042
imp 651 7043
+ 798 398
= 7045 8
+ 1151 570
= 7047 665
imp 7046 7048
imp 651 7049
all 7050
+ 812 422
= 7052 8
+ 1157 579
= 7054 213
imp 7053 7055
imp 670 7056
all 7057
all 7058
+ 51 2407
+ 7060 519
= 7061 213
imp 2489 7062
imp 670 7063
all 7064
all 7065
all 7066
spec 698 776 699
spec 7067 355 7068
spec 7059 1 7069
spec 7051 355 7070
spec 7044 20 7071
mp 651 7072 705
+ 935 607
= 7074 607
imp 605 7075
imp 651 7076
+ 942 616
= 7078 665
imp 614 7079
imp 651 7080
all 7081
+ 950 625
= 7083 213
imp 623 7084
imp 670 7085
all 7086
all 7087
spec 3017 340 3018
spec 7088 1 7089
spec 7082 340 7090
spec 7077 96 7091
mp 651 7092 705
mp 603 7093 739
mp 7038 7073 7094
mp 6999 7036 7095
mp 6958 6997 7096
= 8 1755
+ 1755 0
= 230 7099
imp 1689 7100
imp 7098 7101
= 4017 11
imp 1689 7103
imp 40 7104
all 7105
spec 190 0 255
spec 189 54 7107
spec 7106 1420 7108
spec 7102 1418 7109
mp 1669 7110 1787
mp 1670 7111 1753
subst 6315 6956 358 7097 7112
mp 6311 6955 7113
subst 6083 6089 5949 6310 7114
mp 6060 6082 7115
mp 1180 7116 1359
subst 5934 5950 5756 6059 7117
mp 5933 5947 7118
subst 5755 5757 4079 5932 7119
spec 193 4000 255
subst 5752 5753 4079 7120 7121
mp 5728 5751 7122
mp 1969 7123 2609
subst 4072 5469 4079 5727 7124
subst 4072 4079 4063 5468 7125
mp 4069 4070 7126
intro 7127
mp 4013 4067 7128
+ 4003 0
= 7130 3989
imp 7131 83
all 7132
imp 7133 83
+ 4024 0
= 7135 4018
imp 7136 83
all 7137
imp 7138 83
+ 4018 8
= 4030 7140
imp 7141 83
all 7142
imp 7143 83
imp 166 7144
imp 7139 7145
+ 4392 0
= 7147 4045
imp 7148 83
all 7149
imp 7150 83
+ 4394 0
+ 4045 8
= 7152 7153
imp 7154 83
all 7155
imp 7156 83
imp 92 7157
imp 7151 7158
all 7159
+ 436 389
+ 7161 203
s 413
+ 7162 7163
+ 7164 202
+ 7165 0
= 7166 96
imp 7167 83
all 7168
imp 7169 83
+ 7165 20
+ 7171 0
= 7172 119
imp 7173 83
all 7174
imp 7175 83
imp 92 7176
imp 7170 7177
all 7178
all 7179
spec 128 4062 255
spec 7180 3999 7181
spec 7160 147 7182
spec 7146 8 7183
= 97 230
imp 7185 83
all 7186
imp 7187 83
+ 4002 0
= 7189 3988
imp 7190 83
all 7191
imp 7192 83
+ 4023 0
= 7194 4016
imp 7195 83
all 7196
imp 7197 83
+ 4016 8
= 7135 7199
imp 7200 83
all 7201
imp 7202 83
imp 2680 7203
imp 7198 7204
+ 4391 0
= 7206 4043
imp 7207 83
all 7208
imp 7209 83
+ 4634 0
+ 4043 8
= 7211 7212
imp 7213 83
all 7214
imp 7215 83
imp 92 7216
imp 7210 7217
all 7218
+ 7164 0
= 7220 96
imp 7221 83
all 7222
imp 7223 83
+ 7164 20
+ 7225 0
= 7226 119
imp 7227 83
all 7228
imp 7229 83
imp 92 7230
imp 7224 7231
all 7232
all 7233
spec 128 4061 255
spec 7234 3998 7235
spec 7219 20 7236
spec 7205 245 7237
= 2693 3987
imp 7239 83
all 7240
imp 7241 83
+ 4022 0
= 7243 4015
imp 7244 83
all 7245
imp 7246 83
+ 4015 8
= 7194 7248
imp 7249 83
all 7250
imp 7251 83
imp 2796 7252
imp 7247 7253
+ 4389 0
= 7255 4042
imp 7256 83
all 7257
imp 7258 83
+ 4928 0
+ 4042 8
= 7260 7261
imp 7262 83
all 7263
imp 7264 83
imp 92 7265
imp 7259 7266
all 7267
+ 7162 0
= 7269 96
imp 7270 83
all 7271
imp 7272 83
+ 7162 20
+ 7274 0
= 7275 119
imp 7276 83
all 7277
imp 7278 83
imp 92 7279
imp 7273 7280
all 7281
all 7282
spec 128 4060 255
spec 7283 3997 7284
spec 7268 2853 7285
spec 7254 20 7286
= 2702 4014
imp 7288 83
all 7289
imp 7290 83
+ 4014 8
= 7243 7292
imp 7293 83
all 7294
imp 7295 83
imp 105 7296
imp 7291 7297
+ 4388 0
= 7299 4041
imp 7300 83
all 7301
imp 7302 83
+ 5157 0
+ 4041 8
= 7304 7305
imp 7306 83
all 7307
imp 7308 83
imp 92 7309
imp 7303 7310
all 7311
+ 7161 0
= 7313 96
imp 7314 83
all 7315
imp 7316 83
+ 7161 20
+ 7318 0
= 7319 119
imp 7320 83
all 7321
imp 7322 83
imp 92 7323
imp 7317 7324
all 7325
all 7326
spec 128 289 255
spec 7327 284 7328
spec 7312 8 7329
spec 7298 96 7330
= 2751 202
imp 7332 83
all 7333
imp 7334 83
= 2725 8
imp 7336 83
all 7337
imp 7338 83
= 2702 3938
imp 7340 83
all 7341
imp 7342 83
imp 7339 7343
imp 7335 7344
+ 413 0
= 7346 389
imp 7347 83
all 7348
imp 7349 83
+ 5358 0
= 7351 3950
imp 7352 83
all 7353
imp 7354 83
imp 92 7355
imp 7350 7356
all 7357
+ 436 0
= 7359 96
imp 7360 83
all 7361
imp 7362 83
+ 436 20
+ 7364 0
= 7365 119
imp 7366 83
all 7367
imp 7368 83
imp 92 7369
imp 7363 7370
all 7371
all 7372
spec 128 203 255
spec 7373 111 7374
spec 7358 96 7375
spec 7345 203 7376
mp 2741 7377 255
mp 236 7378 255
mp 2692 7331 7379
mp 2724 7380 2774
mp 7242 7287 7381
mp 244 7382 255
mp 7193 7238 7383
= 20 245
spec 2777 245 2778
= 0 230
refl 245
law 7388
subst 7387 245 20 255 7389
mp 7385 7386 7390
mp 7188 7384 7391
mp 7134 7184 7392
mp 174 7393 255
mp 4009 7129 7394
mp 3996 4001 7395
intro 7396
mp 257 259 7397
intro 7398
imp 251 83
imp 2680 83
= 10 111
imp 7402 83
all 7403
imp 7404 83
imp 7401 7405
spec 176 20 255
spec 7406 111 7407
+ 96 203
s 7409
+ 7410 0
= 7411 7409
imp 7412 83
all 7413
imp 7414 83
+ 20 111
spec 143 7416 255
+ 239 96
+ 7418 0
= 7419 7409
imp 7420 83
all 7421
imp 7422 83
= 7411 7418
imp 7424 83
all 7425
imp 7426 83
+ 111 202
s 7428
+ 7429 0
+ 224 111
= 7430 7431
imp 7432 83
all 7433
imp 7434 83
+ 7431 0
= 7436 8
imp 7437 83
all 7438
imp 7439 83
= 7430 8
imp 7441 83
all 7442
imp 7443 83
imp 7440 7444
imp 7435 7445
+ 203 389
s 7447
+ 7448 0
= 7449 20
imp 7450 83
all 7451
imp 7452 83
= 7449 8
imp 7454 83
all 7455
imp 7456 83
imp 92 7457
imp 7453 7458
all 7459
+ 2853 20
s 7416
spec 109 7462 255
spec 7460 7461 7463
spec 7446 7416 7464
+ 7462 1
= 7466 7461
spec 7425 1 255
+ 7410 1
= 7469 0
= 0 7418
= 7418 0
+ 2873 779
+ 2872 778
= 7474 2867
+ 2880 787
= 7476 2883
+ 2885 791
= 7478 2887
imp 7477 7479
imp 651 7480
+ 2894 800
= 7482 8
+ 2897 804
= 7484 665
imp 7483 7485
imp 651 7486
all 7487
+ 2906 814
= 7489 8
+ 2909 818
= 7491 213
imp 7490 7492
imp 670 7493
all 7494
all 7495
+ 365 3395
+ 338 7497
+ 7498 96
= 7499 8
+ 51 7498
+ 7501 519
= 7502 213
imp 7500 7503
imp 670 7504
all 7505
all 7506
all 7507
spec 698 2872 699
spec 7508 778 7509
spec 7496 1 7510
spec 7488 2867 7511
spec 7481 0 7512
mp 651 7513 705
+ 2871 777
= 7515 2866
+ 2879 786
= 7517 2882
+ 2925 848
= 7519 2927
imp 7518 7520
imp 651 7521
+ 2893 799
= 7523 8
+ 2933 856
= 7525 665
imp 7524 7526
imp 651 7527
all 7528
+ 2905 813
= 7530 8
+ 2941 865
= 7532 213
imp 7531 7533
imp 670 7534
all 7535
all 7536
+ 7497 96
= 7538 8
+ 51 7497
+ 7540 519
= 7541 213
imp 7539 7542
imp 670 7543
all 7544
all 7545
all 7546
spec 698 2871 699
spec 7547 777 7548
spec 7537 1 7549
spec 7529 2866 7550
spec 7522 8 7551
mp 651 7552 705
+ 2957 893
= 7554 2959
imp 3458 7555
imp 363 7556
+ 2965 901
= 7558 406
imp 3464 7559
imp 363 7560
all 7561
+ 2973 910
= 7563 213
imp 3472 7564
imp 411 7565
all 7566
all 7567
+ 51 3395
+ 7569 446
= 7570 213
imp 3481 7571
imp 411 7572
all 7573
all 7574
all 7575
spec 462 2865 475
spec 7576 776 7577
spec 7568 54 7578
spec 7562 2865 7579
spec 7557 20 7580
mp 363 7581 481
mp 3456 7582 3565
mp 7516 7553 7583
mp 7475 7514 7584
+ 353 2880
= 239 7586
+ 7586 0
= 7418 7588
imp 1019 7589
imp 7587 7590
= 224 8
= 7431 11
imp 1025 7593
imp 7592 7594
all 7595
= 4390 8
+ 4390 20
= 7598 11
imp 183 7599
imp 7597 7600
all 7601
all 7602
spec 190 2853 255
spec 7603 20 7604
spec 7596 2873 7605
spec 7591 779 7606
mp 3060 7607 3357
mp 1015 7608 1412
subst 7472 7473 2868 7585 7609
refl 7461
law 7611
subst 7471 7461 2868 7610 7612
= 7462 2868
= 7410 3570
= 7469 3572
imp 1973 7616
imp 7615 7617
= 7429 8
+ 7429 1
= 7620 11
imp 1973 7621
imp 7619 7622
all 7623
= 7448 8
+ 7448 20
= 7626 11
imp 183 7627
imp 7625 7628
all 7629
all 7630
spec 190 7462 255
spec 7631 1 7632
spec 7624 2868 7633
spec 7618 1797 7634
= 7410 0
+ 54 7416
+ 54 7409
= 7638 0
= 7416 3599
= 7409 0
= 7638 1673
imp 7641 7642
imp 1672 7643
= 7428 0
+ 54 7428
= 7646 11
imp 7645 7647
imp 1677 7648
all 7649
spec 1683 7416 1684
spec 7650 1418 7651
spec 7644 3599 7652
mp 1670 7653 1753
+ 779 3080
+ 778 3079
= 7656 3598
+ 787 3087
= 7658 3604
+ 791 3090
= 7660 3607
imp 7659 7661
imp 651 7662
+ 800 3098
= 7664 8
+ 804 3101
= 7666 665
imp 7665 7667
imp 651 7668
all 7669
+ 814 3110
= 7671 8
+ 818 3113
= 7673 213
imp 7672 7674
imp 670 7675
all 7676
all 7677
spec 2419 3079 2420
spec 7678 1 7679
spec 7670 3598 7680
spec 7663 0 7681
mp 651 7682 705
+ 777 3078
= 7684 3597
+ 786 3086
= 7686 3603
+ 848 3137
= 7688 3642
imp 7687 7689
imp 651 7690
+ 799 3097
= 7692 8
+ 856 3144
= 7694 665
imp 7693 7695
imp 651 7696
all 7697
+ 813 3109
= 7699 8
+ 865 3152
= 7701 213
imp 7700 7702
imp 670 7703
all 7704
all 7705
spec 2458 3078 2459
spec 7706 1 7707
spec 7698 3597 7708
spec 7691 8 7709
mp 651 7710 705
+ 776 3077
= 7712 3077
+ 785 3085
= 7714 3085
+ 893 3168
= 7716 3669
imp 7715 7717
imp 486 7718
+ 798 3096
= 7720 8
+ 901 3175
= 7722 406
imp 7721 7723
imp 486 7724
all 7725
+ 812 3108
= 7727 8
+ 910 3183
= 7729 213
imp 7728 7730
imp 505 7731
all 7732
all 7733
spec 2497 3077 2498
spec 7734 54 7735
spec 7726 3077 7736
spec 7719 20 7737
mp 486 7738 554
+ 348 3076
= 7740 3076
+ 367 3084
= 7742 3084
+ 935 3199
= 7744 3199
imp 7743 7745
imp 651 7746
+ 392 3095
= 7748 8
+ 942 3206
= 7750 665
imp 7749 7751
imp 651 7752
all 7753
+ 416 3107
= 7755 8
+ 950 3214
= 7757 213
imp 7756 7758
imp 670 7759
all 7760
all 7761
spec 3017 3076 3018
spec 7762 1 7763
spec 7754 3076 7764
spec 7747 96 7765
mp 651 7766 705
+ 654 3226
= 7768 3226
imp 965 7769
imp 363 7770
+ 662 3231
= 7772 406
imp 971 7773
imp 363 7774
all 7775
+ 673 3237
= 7777 213
imp 978 7778
imp 411 7779
all 7780
all 7781
spec 3048 347 3049
spec 7782 54 7783
spec 7776 347 7784
spec 7771 111 7785
mp 363 7786 481
mp 963 7787 1009
mp 7741 7767 7788
mp 7713 7739 7789
mp 7685 7711 7790
mp 7657 7683 7791
= 7409 2538
imp 2543 7793
imp 2537 7794
= 7428 11
imp 3266 7796
imp 2542 7797
all 7798
spec 2553 111 2554
spec 7799 779 7800
spec 7795 3080 7801
mp 1015 7802 1412
mp 3262 7803 3353
subst 7641 7655 3599 7792 7804
mp 7640 7654 7805
subst 7639 3600 2868 3694 7806
spec 193 7416 255
subst 7636 7637 2868 7807 7808
mp 7614 7635 7809
mp 1969 7810 2609
subst 7470 3363 2868 3568 7811
subst 7470 2868 7461 7613 7812
mp 7467 7468 7813
intro 7814
mp 7427 7465 7815
= 7436 2730
imp 7817 83
all 7818
imp 7819 83
imp 2680 7820
imp 229 7821
+ 4390 0
= 7823 203
imp 7824 83
all 7825
imp 7826 83
+ 7598 0
= 7828 2743
imp 7829 83
all 7830
imp 7831 83
imp 92 7832
imp 7827 7833
all 7834
+ 7163 0
= 7836 96
imp 7837 83
all 7838
imp 7839 83
+ 7163 20
+ 7841 0
= 7842 119
imp 7843 83
all 7844
imp 7845 83
imp 92 7846
imp 7840 7847
all 7848
all 7849
spec 128 2853 255
spec 7850 20 7851
spec 7835 20 7852
spec 7822 111 7853
mp 244 7854 255
mp 251 7855 255
mp 7423 7816 7856
mp 7415 7417 7857
intro 7858
mp 7400 7408 7859
mp 244 255 7860
mp 246 7399 7861
mp 92 255 7862
intro 7863
mp 256 3986 7864
intro 7865
dne 7866
intro 7867
= 7823 8
imp 7869 83
all 7870
imp 7871 83
imp 7872 83
= 11 389
imp 7874 83
all 7875
imp 7876 83
imp 7873 7877
spec 180 203 255
spec 7878 96 7879
= 2823 759
imp 7881 83
all 7882
imp 7883 83
spec 143 289 255
= 2829 759
imp 7886 83
all 7887
imp 7888 83
+ 203 4390
= 2841 7890
imp 7891 83
all 7892
imp 7893 83
+ 7890 0
= 7895 8
imp 7896 83
all 7897
imp 7898 83
imp 7899 2849
imp 7894 7900
s 4388
+ 7902 0
= 7903 20
imp 7904 83
all 7905
imp 7906 83
= 7903 8
imp 7908 83
all 7909
imp 7910 83
imp 92 7911
imp 7907 7912
all 7913
spec 109 2805 255
spec 7914 2812 7915
spec 7901 289 7916
= 2862 2812
spec 2826 1 255
= 3577 0
+ 337 4082
+ 336 7921
+ 195 7922
+ 353 7923
+ 51 7924
= 0 2824
= 2824 0
+ 354 7921
+ 195 7928
+ 353 7929
+ 51 7930
+ 1043 7931
+ 1042 7930
= 7933 7924
+ 338 4091
+ 337 7935
+ 354 7936
+ 195 7937
+ 1050 7938
+ 364 7935
+ 354 7940
+ 195 7941
= 7939 7942
+ 51 7938
+ 1055 7944
+ 51 7942
= 7945 7946
imp 7943 7947
imp 651 7948
+ 365 4109
+ 338 7950
+ 337 7951
+ 354 7952
+ 1061 7953
= 7954 8
+ 51 7953
+ 1066 7956
= 7957 665
imp 7955 7958
imp 651 7959
all 7960
+ 390 4122
+ 365 7962
+ 338 7963
+ 337 7964
+ 1073 7965
= 7966 8
+ 51 7965
+ 1078 7968
= 7969 213
imp 7967 7970
imp 670 7971
all 7972
all 7973
spec 1096 7930 1097
spec 7974 1 7975
spec 7961 7924 7976
spec 7949 0 7977
mp 651 7978 705
+ 773 7929
= 7980 7923
+ 783 7937
= 7982 7941
+ 51 7937
+ 1107 7984
+ 51 7941
= 7985 7986
imp 7983 7987
imp 651 7988
+ 796 7952
= 7990 8
+ 51 7952
+ 1115 7992
= 7993 665
imp 7991 7994
imp 651 7995
all 7996
+ 810 7964
= 7998 8
+ 51 7964
+ 1124 8000
= 8001 213
imp 7999 8002
imp 670 8003
all 8004
all 8005
+ 1132 519
= 8007 213
imp 873 8008
imp 670 8009
all 8010
all 8011
all 8012
spec 698 773 699
spec 8013 7929 8014
spec 8006 1 8015
spec 7997 7923 8016
spec 7989 8 8017
mp 651 8018 705
+ 349 7928
= 8020 7922
+ 368 7936
= 8022 7940
+ 51 7936
+ 892 8024
+ 51 7940
= 8025 8026
imp 8023 8027
imp 651 8028
+ 393 7951
= 8030 8
+ 51 7951
+ 900 8032
= 8033 665
imp 8031 8034
imp 651 8035
all 8036
+ 417 7963
= 8038 8
+ 51 7963
+ 909 8040
= 8041 213
imp 8039 8042
imp 670 8043
all 8044
all 8045
spec 1170 7928 1171
spec 8046 1 8047
spec 8037 7922 8048
spec 8029 20 8049
mp 651 8050 705
+ 348 7921
= 8052 7921
+ 367 7935
= 8054 7935
+ 51 7935
+ 606 8056
+ 55 7935
= 8057 8058
imp 8055 8059
imp 486 8060
+ 392 7950
= 8062 8
+ 51 7950
+ 615 8064
= 8065 406
imp 8063 8066
imp 486 8067
all 8068
+ 416 7962
= 8070 8
+ 51 7962
+ 624 8072
= 8073 213
imp 8071 8074
imp 505 8075
all 8076
all 8077
spec 641 7921 642
spec 8078 54 8079
spec 8069 7921 8080
spec 8061 96 8081
mp 486 8082 554
+ 347 4082
= 8084 4082
+ 366 4091
= 8086 4091
+ 51 4091
+ 654 8088
= 8089 8088
imp 8087 8090
imp 651 8091
+ 391 4109
= 8093 8
+ 51 4109
+ 662 8095
= 8096 665
imp 8094 8097
imp 651 8098
all 8099
+ 415 4122
= 8101 8
+ 51 4122
+ 673 8103
= 8104 213
imp 8102 8105
imp 670 8106
all 8107
all 8108
spec 690 4082 700
spec 8109 1 8110
spec 8100 4082 8111
spec 8092 111 8112
mp 651 8113 705
+ 707 4332
= 8115 4332
imp 363 8116
imp 363 8117
= 8115 406
imp 713 8119
imp 363 8120
all 8121
= 8115 213
imp 713 8123
imp 411 8124
all 8125
all 8126
spec 6922 54 6923
spec 8127 54 8128
spec 8122 54 8129
spec 8118 203 8130
mp 363 8131 481
mp 363 8132 481
mp 8085 8114 8133
mp 8053 8083 8134
mp 8021 8051 8135
mp 7981 8019 8136
mp 7934 7979 8137
= 239 7931
= 2824 1184
imp 3065 8140
imp 1183 8141
= 4390 0
= 7890 11
imp 8143 8144
imp 1188 8145
all 8146
spec 1199 239 1200
spec 8147 1043 8148
spec 8142 7931 8149
mp 1181 8150 1293
= 3267 0
+ 1418 5170
+ 357 5169
= 8154 7930
+ 375 5176
= 8156 7938
+ 1427 5179
= 8158 7944
imp 8157 8159
imp 651 8160
+ 400 5186
= 8162 8
+ 1436 5189
= 8164 665
imp 8163 8165
imp 651 8166
all 8167
+ 424 5197
= 8169 8
+ 1446 5200
= 8171 213
imp 8170 8172
imp 670 8173
all 8174
all 8175
spec 3126 5169 3127
spec 8176 1 8177
spec 8168 7930 8178
spec 8161 0 8179
mp 651 8180 705
+ 356 5168
= 8182 7929
+ 374 5175
= 8184 7937
+ 490 5230
= 8186 7984
imp 8185 8187
imp 651 8188
+ 399 5185
= 8190 8
+ 499 5237
= 8192 665
imp 8191 8193
imp 651 8194
all 8195
+ 423 5196
= 8197 8
+ 509 5245
= 8199 213
imp 8198 8200
imp 670 8201
all 8202
all 8203
spec 1510 5168 1511
spec 8204 1 8205
spec 8196 7929 8206
spec 8189 8 8207
mp 651 8208 705
+ 355 5167
= 8210 7928
+ 373 5174
= 8212 7936
+ 561 5272
= 8214 8024
imp 8213 8215
imp 651 8216
+ 398 5184
= 8218 8
+ 570 5279
= 8220 665
imp 8219 8221
imp 651 8222
all 8223
+ 422 5195
= 8225 8
+ 579 5287
= 8227 213
imp 8226 8228
imp 670 8229
all 8230
all 8231
spec 1549 5167 1550
spec 8232 1 8233
spec 8224 7928 8234
spec 8217 20 8235
mp 651 8236 705
+ 340 4646
= 8238 7921
+ 372 4655
= 8240 7935
+ 607 5310
= 8242 8056
imp 8241 8243
imp 651 8244
+ 397 4667
= 8246 8
+ 616 5315
= 8248 665
imp 8247 8249
imp 651 8250
all 8251
+ 421 4680
= 8253 8
+ 625 5321
= 8255 213
imp 8254 8256
imp 670 8257
all 8258
all 8259
spec 1588 4646 1589
spec 8260 1 8261
spec 8252 7921 8262
spec 8245 96 8263
mp 651 8264 705
+ 339 4645
= 8266 4082
+ 371 4654
= 8268 4091
+ 655 4844
= 8270 8088
imp 8269 8271
imp 651 8272
+ 396 4666
= 8274 8
+ 663 4851
= 8276 665
imp 8275 8277
imp 651 8278
all 8279
+ 420 4679
= 8281 8
+ 674 4859
= 8283 213
imp 8282 8284
imp 670 8285
all 8286
all 8287
spec 1627 4645 1628
spec 8288 1 8289
spec 8280 4082 8290
spec 8273 111 8291
mp 651 8292 705
+ 708 4882
= 8294 4332
imp 486 8295
imp 363 8296
= 8294 406
imp 1638 8298
imp 363 8299
all 8300
= 8294 213
imp 1638 8302
imp 411 8303
all 8304
all 8305
spec 5920 1 5921
spec 8306 54 8307
spec 8301 54 8308
spec 8297 203 8309
mp 363 8310 481
mp 486 8311 554
mp 8267 8293 8312
mp 8239 8265 8313
mp 8211 8237 8314
mp 8183 8209 8315
mp 8155 8181 8316
= 3267 1673
imp 3266 8318
imp 1672 8319
+ 54 389
= 8321 11
imp 6938 8322
imp 1677 8323
all 8324
spec 1683 203 1684
spec 8325 1418 8326
spec 8320 5170 8327
mp 1670 8328 1753
mp 5346 8329 5450
subst 8152 8153 7931 8317 8330
spec 193 203 255
subst 3065 536 7931 8331 8332
mp 8139 8151 8333
subst 7927 7932 7925 8138 8334
refl 2812
law 8336
subst 7926 2812 7925 8335 8337
+ 7925 1797
+ 7924 1419
= 8340 7924
+ 7942 1424
= 8342 7942
+ 7946 1803
= 8344 7946
imp 8343 8345
imp 651 8346
+ 388 7950
+ 337 8348
+ 354 8349
+ 8350 1433
= 8351 8
+ 51 8350
+ 8353 1814
= 8354 665
imp 8352 8355
imp 651 8356
all 8357
+ 412 7962
+ 338 8359
+ 337 8360
+ 8361 1443
= 8362 8
+ 51 8361
+ 8364 1826
= 8365 213
imp 8363 8366
imp 670 8367
all 8368
all 8369
+ 414 4137
+ 435 8371
+ 365 8372
+ 338 8373
+ 8374 96
= 8375 8
+ 51 8374
+ 8377 519
= 8378 213
imp 8376 8379
imp 670 8380
all 8381
all 8382
all 8383
spec 698 7924 699
spec 8384 1419 8385
spec 8370 1 8386
spec 8358 7924 8387
spec 8347 0 8388
mp 651 8389 705
+ 7923 1044
= 8391 7923
+ 7941 1051
= 8393 7941
+ 7986 1479
= 8395 7986
imp 8394 8396
imp 651 8397
+ 8349 1062
= 8399 8
+ 51 8349
+ 8401 1486
= 8402 665
imp 8400 8403
imp 651 8404
all 8405
+ 8360 1074
= 8407 8
+ 51 8360
+ 8409 1494
= 8410 213
imp 8408 8411
imp 670 8412
all 8413
all 8414
+ 8373 96
= 8416 8
+ 51 8373
+ 8418 519
= 8419 213
imp 8417 8420
imp 670 8421
all 8422
all 8423
all 8424
spec 698 7923 699
spec 8425 1044 8426
spec 8415 1 8427
spec 8406 7923 8428
spec 8398 8 8429
mp 651 8430 705
+ 7922 776
= 8432 7922
+ 7940 785
= 8434 7940
+ 8026 1146
= 8436 8026
imp 8435 8437
imp 651 8438
+ 8348 798
= 8440 8
+ 51 8348
+ 8442 1151
= 8443 665
imp 8441 8444
imp 651 8445
all 8446
+ 8359 812
= 8448 8
+ 51 8359
+ 8450 1157
= 8451 213
imp 8449 8452
imp 670 8453
all 8454
all 8455
+ 8372 96
= 8457 8
+ 51 8372
+ 8459 519
= 8460 213
imp 8458 8461
imp 670 8462
all 8463
all 8464
all 8465
spec 698 7922 699
spec 8466 776 8467
spec 8456 1 8468
spec 8447 7922 8469
spec 8439 20 8470
mp 651 8471 705
+ 7921 348
= 8473 7921
+ 7935 367
= 8475 7935
+ 8058 935
= 8477 8058
imp 8476 8478
imp 486 8479
+ 7950 392
= 8481 8
+ 55 7950
+ 8483 942
= 8484 406
imp 8482 8485
imp 486 8486
all 8487
+ 7962 416
= 8489 8
+ 55 7962
+ 8491 950
= 8492 213
imp 8490 8493
imp 505 8494
all 8495
all 8496
+ 8371 96
= 8498 8
+ 55 8371
+ 8500 519
= 8501 213
imp 8499 8502
imp 505 8503
all 8504
all 8505
all 8506
spec 535 7921 548
spec 8507 348 8508
spec 8497 54 8509
spec 8488 7921 8510
spec 8480 96 8511
mp 486 8512 554
+ 8088 654
= 8514 8088
imp 4572 8515
imp 651 8516
+ 8095 662
= 8518 665
imp 4578 8519
imp 651 8520
all 8521
+ 8103 673
= 8523 213
imp 4585 8524
imp 670 8525
all 8526
all 8527
+ 51 4137
+ 8529 519
= 8530 213
imp 4315 8531
imp 670 8532
all 8533
all 8534
all 8535
spec 698 4082 699
spec 8536 347 8537
spec 8528 1 8538
spec 8522 4082 8539
spec 8517 111 8540
mp 651 8541 705
mp 4570 8542 4615
mp 8474 8513 8543
mp 8433 8472 8544
mp 8392 8431 8545
mp 8341 8390 8546
= 2805 7925
+ 353 7942
= 2822 8549
+ 8549 0
= 3577 8551
imp 1973 8552
imp 8550 8553
+ 2840 1
= 8555 11
imp 1973 8556
imp 3582 8557
all 8558
= 7902 8
+ 7902 20
= 8561 11
imp 183 8562
imp 8560 8563
all 8564
all 8565
spec 190 2805 255
spec 8566 1 8567
spec 8559 7925 8568
spec 8554 1797 8569
= 2822 0
= 3701 0
+ 1418 4940
+ 357 4939
= 8574 7924
+ 375 4944
= 8576 7942
+ 1427 4947
= 8578 7946
imp 8577 8579
imp 651 8580
+ 400 4952
= 8582 8
+ 1436 4955
= 8584 665
imp 8583 8585
imp 651 8586
all 8587
+ 424 4961
= 8589 8
+ 1446 4964
= 8591 213
imp 8590 8592
imp 670 8593
all 8594
all 8595
spec 3126 4939 3127
spec 8596 1 8597
spec 8588 7924 8598
spec 8581 0 8599
mp 651 8600 705
+ 356 4648
= 8602 7923
+ 374 4657
= 8604 7941
+ 490 4992
= 8606 7986
imp 8605 8607
imp 651 8608
+ 399 4669
= 8610 8
+ 499 4999
= 8612 665
imp 8611 8613
imp 651 8614
all 8615
+ 423 4682
= 8617 8
+ 509 5007
= 8619 213
imp 8618 8620
imp 670 8621
all 8622
all 8623
spec 1510 4648 1511
spec 8624 1 8625
spec 8616 7923 8626
spec 8609 8 8627
mp 651 8628 705
+ 355 4647
= 8630 7922
+ 373 4656
= 8632 7940
+ 561 4760
= 8634 8026
imp 8633 8635
imp 651 8636
+ 398 4668
= 8638 8
+ 570 4767
= 8640 665
imp 8639 8641
imp 651 8642
all 8643
+ 422 4681
= 8645 8
+ 579 4775
= 8647 213
imp 8646 8648
imp 670 8649
all 8650
all 8651
spec 1549 4647 1550
spec 8652 1 8653
spec 8644 7922 8654
spec 8637 20 8655
mp 651 8656 705
+ 607 4802
= 8658 8058
imp 8241 8659
imp 363 8660
+ 616 4809
= 8662 406
imp 8247 8663
imp 363 8664
all 8665
+ 625 4817
= 8667 213
imp 8254 8668
imp 411 8669
all 8670
all 8671
spec 2125 4646 2126
spec 8672 54 8673
spec 8666 7921 8674
spec 8661 96 8675
mp 363 8676 481
mp 8239 8677 8313
mp 8631 8657 8678
mp 8603 8629 8679
mp 8575 8601 8680
= 3701 1673
imp 3700 8682
imp 1672 8683
= 2647 0
+ 54 2647
= 8686 11
imp 8685 8687
imp 1677 8688
all 8689
spec 1683 289 1684
spec 8690 1418 8691
spec 8684 4940 8692
mp 1670 8693 1753
mp 5144 8694 5453
subst 8572 8573 7925 8681 8695
spec 193 289 255
subst 8571 3595 7925 8696 8697
mp 8548 8570 8698
mp 1969 8699 2609
subst 7920 8339 7925 8547 8700
subst 7920 7925 2812 8338 8701
mp 7918 7919 8702
intro 8703
mp 2828 7917 8704
= 7895 3950
imp 8706 83
all 8707
imp 8708 83
imp 7872 8709
imp 3948 8710
= 2737 413
imp 8712 83
all 8713
imp 8714 83
+ 413 8
= 2742 8716
imp 8717 83
all 8718
imp 8719 83
imp 92 8720
imp 8715 8721
all 8722
spec 2765 203 2766
spec 8723 239 8724
spec 8711 96 8725
mp 236 8726 255
mp 229 8727 255
mp 7889 8705 8728
mp 7884 7885 8729
intro 8730
mp 254 7880 8731
mp 236 255 8732
mp 237 7868 8733
intro 8734
mp 254 7880 255
mp 236 8735 8736
mp 92 255 8737
intro 8738
+ 111 4017
+ 8740 96
+ 8741 9
+ 8742 0
= 8743 262
imp 8744 83
all 8745
imp 8746 83
= 264 8742
imp 8748 83
all 8749
imp 8750 83
+ 203 4044
+ 8752 111
+ 8753 130
= 288 8754
imp 8755 83
all 8756
imp 8757 83
+ 8754 0
= 8759 8
imp 8760 83
all 8761
imp 8762 83
imp 8763 304
imp 8758 8764
+ 96 230
+ 8766 20
+ 8767 147
spec 322 8768 326
spec 8765 271 8769
+ 325 54
= 8771 8768
spec 8749 54 255
+ 263 54
= 8774 0
+ 338 4073
+ 337 8776
+ 336 8777
+ 335 8778
+ 334 8779
+ 55 8780
= 0 8742
= 8742 0
+ 51 343
+ 8784 358
+ 343 357
= 8786 8780
+ 379 375
+ 365 4073
+ 338 8789
+ 364 8790
+ 336 8791
+ 335 8792
= 8788 8793
+ 51 379
+ 8795 382
+ 55 8793
= 8796 8797
imp 8794 8798
imp 363 8799
+ 1810 400
= 8801 8
+ 51 1810
+ 8803 404
= 8804 406
imp 8802 8805
imp 363 8806
all 8807
+ 1822 424
= 8809 8
+ 51 1822
+ 8811 428
= 8812 213
imp 8810 8813
imp 411 8814
all 8815
all 8816
+ 51 1835
+ 8818 446
= 8819 213
imp 1837 8820
imp 411 8821
all 8822
all 8823
all 8824
spec 462 343 475
spec 8825 357 8826
spec 8817 54 8827
spec 8808 8780 8828
spec 8800 0 8829
mp 363 8830 481
+ 342 356
= 8832 8779
+ 378 374
= 8834 8792
+ 492 490
+ 55 8792
= 8836 8837
imp 8835 8838
imp 486 8839
+ 1809 399
= 8841 8
+ 1862 499
= 8843 406
imp 8842 8844
imp 486 8845
all 8846
+ 1821 423
= 8848 8
+ 1870 509
= 8850 213
imp 8849 8851
imp 505 8852
all 8853
all 8854
spec 1886 356 1887
spec 8855 54 8856
spec 8847 8779 8857
spec 8840 8 8858
mp 486 8859 554
+ 341 355
= 8861 8778
+ 377 373
= 8863 8791
+ 563 561
+ 55 8791
= 8865 8866
imp 8864 8867
imp 486 8868
+ 1808 398
= 8870 8
+ 1903 570
= 8872 406
imp 8871 8873
imp 486 8874
all 8875
+ 1820 422
= 8877 8
+ 1911 579
= 8879 213
imp 8878 8880
imp 505 8881
all 8882
all 8883
spec 1927 355 1928
spec 8884 54 8885
spec 8876 8778 8886
spec 8869 20 8887
mp 486 8888 554
+ 340 340
= 8890 8777
+ 372 372
= 8892 8790
+ 609 607
+ 55 8790
= 8894 8895
imp 8893 8896
imp 486 8897
+ 397 397
= 8899 8
+ 1938 616
= 8901 406
imp 8900 8902
imp 486 8903
all 8904
+ 421 421
= 8906 8
+ 1944 625
= 8908 213
imp 8907 8909
imp 505 8910
all 8911
all 8912
spec 1958 340 1959
spec 8913 54 8914
spec 8905 8777 8915
spec 8898 96 8916
mp 486 8917 554
+ 339 339
= 8919 8776
+ 371 371
= 8921 8789
+ 655 655
+ 51 8789
= 8923 8924
imp 8922 8925
imp 651 8926
+ 396 396
= 8928 8
+ 663 663
= 8930 665
imp 8929 8931
imp 651 8932
all 8933
+ 420 420
= 8935 8
+ 674 674
= 8937 213
imp 8936 8938
imp 670 8939
all 8940
all 8941
spec 1627 339 1628
spec 8942 1 8943
spec 8934 8776 8944
spec 8927 111 8945
mp 651 8946 705
+ 708 708
+ 51 4073
= 8948 8949
imp 4331 8950
imp 651 8951
= 8948 665
imp 4338 8953
imp 651 8954
all 8955
= 8948 213
imp 4338 8957
imp 670 8958
all 8959
all 8960
spec 1656 54 1657
spec 8961 1 8962
spec 8956 4073 8963
spec 8952 203 8964
mp 651 8965 705
mp 4331 8966 4369
mp 8920 8947 8967
mp 8891 8918 8968
mp 8862 8889 8969
mp 8833 8860 8970
mp 8787 8831 8971
= 8767 8784
+ 353 379
= 8741 8974
+ 8974 0
= 8742 8976
imp 748 8977
imp 8975 8978
= 8753 8
= 8754 11
imp 754 8981
imp 8980 8982
all 8983
+ 111 54
+ 202 8985
+ 8986 203
= 8987 8
+ 8987 20
= 8989 11
imp 183 8990
imp 8988 8991
all 8992
all 8993
spec 190 8767 255
spec 8994 147 8995
spec 8984 8784 8996
spec 8979 358 8997
= 8741 0
+ 195 341
+ 334 9000
+ 51 9001
+ 9002 779
+ 9001 778
= 9004 343
+ 354 377
+ 335 9006
+ 9007 787
= 9008 379
+ 51 9007
+ 9010 791
= 9011 8795
imp 9009 9012
imp 651 9013
+ 337 1808
+ 336 9015
+ 9016 800
= 9017 8
+ 51 9016
+ 9019 804
= 9020 665
imp 9018 9021
imp 651 9022
all 9023
+ 338 1820
+ 364 9025
+ 9026 814
= 9027 8
+ 51 9026
+ 9029 818
= 9030 213
imp 9028 9031
imp 670 9032
all 9033
all 9034
+ 365 1833
+ 388 9036
+ 9037 96
= 9038 8
+ 51 9037
+ 9040 519
= 9041 213
imp 9039 9042
imp 670 9043
all 9044
all 9045
all 9046
spec 698 9001 699
spec 9047 778 9048
spec 9035 1 9049
spec 9024 343 9050
spec 9014 0 9051
mp 651 9052 705
+ 9000 777
= 9054 342
+ 9006 786
= 9056 378
+ 55 9006
+ 9058 848
= 9059 492
imp 9057 9060
imp 486 9061
+ 9015 799
= 9063 8
+ 55 9015
+ 9065 856
= 9066 406
imp 9064 9067
imp 486 9068
all 9069
+ 9025 813
= 9071 8
+ 55 9025
+ 9073 865
= 9074 213
imp 9072 9075
imp 505 9076
all 9077
all 9078
+ 9036 96
= 9080 8
+ 55 9036
+ 9082 519
= 9083 213
imp 9081 9084
imp 505 9085
all 9086
all 9087
all 9088
spec 535 9000 548
spec 9089 777 9090
spec 9079 54 9091
spec 9070 342 9092
spec 9062 8 9093
mp 486 9094 554
+ 51 377
+ 9096 893
= 9097 563
imp 1896 9098
imp 363 9099
+ 51 1808
+ 9101 901
= 9102 406
imp 1902 9103
imp 363 9104
all 9105
+ 51 1820
+ 9107 910
= 9108 213
imp 1910 9109
imp 411 9110
all 9111
all 9112
+ 51 1833
+ 9114 446
= 9115 213
imp 1919 9116
imp 411 9117
all 9118
all 9119
all 9120
spec 462 341 475
spec 9121 776 9122
spec 9113 54 9123
spec 9106 341 9124
spec 9100 20 9125
mp 363 9126 481
mp 1894 9127 1965
mp 9055 9095 9128
mp 9005 9053 9129
= 8766 9002
+ 353 9007
= 8740 9132
+ 9132 0
= 8741 9134
imp 1019 9135
imp 9133 9136
= 8752 8
= 8753 11
imp 1025 9139
imp 9138 9140
all 9141
= 8986 8
+ 8986 20
= 9144 11
imp 183 9145
imp 9143 9146
all 9147
all 9148
spec 190 8766 255
spec 9149 20 9150
spec 9142 9002 9151
spec 9137 779 9152
= 8740 0
+ 334 356
+ 51 9155
+ 1043 9156
+ 1042 9155
= 9158 9001
+ 335 374
+ 1050 9160
= 9161 9007
+ 51 9160
+ 1055 9163
= 9164 9010
imp 9162 9165
imp 651 9166
+ 336 399
+ 1061 9168
= 9169 8
+ 51 9168
+ 1066 9171
= 9172 665
imp 9170 9173
imp 651 9174
all 9175
+ 364 423
+ 1073 9177
= 9178 8
+ 51 9177
+ 1078 9180
= 9181 213
imp 9179 9182
imp 670 9183
all 9184
all 9185
spec 1096 9155 1097
spec 9186 1 9187
spec 9176 9001 9188
spec 9167 0 9189
mp 651 9190 705
+ 773 356
= 9192 9000
+ 783 374
= 9194 9006
+ 55 374
+ 1107 9196
= 9197 9058
imp 9195 9198
imp 363 9199
+ 796 399
= 9201 8
+ 55 399
+ 1115 9203
= 9204 406
imp 9202 9205
imp 363 9206
all 9207
+ 810 423
= 9209 8
+ 55 423
+ 1124 9211
= 9212 213
imp 9210 9213
imp 411 9214
all 9215
all 9216
spec 1139 356 1140
spec 9217 54 9218
spec 9208 9000 9219
spec 9200 8 9220
mp 363 9221 481
+ 892 561
= 9223 9096
imp 559 9224
imp 651 9225
+ 900 570
= 9227 665
imp 568 9228
imp 651 9229
all 9230
+ 909 579
= 9232 213
imp 577 9233
imp 670 9234
all 9235
all 9236
spec 1170 355 1171
spec 9237 1 9238
spec 9231 341 9239
spec 9226 20 9240
mp 651 9241 705
mp 557 9242 740
mp 9193 9222 9243
mp 9159 9191 9244
= 230 9156
= 8740 1184
imp 6321 9247
imp 1183 9248
= 4044 0
= 8752 11
imp 9250 9251
imp 1188 9252
all 9253
spec 1199 230 1200
spec 9254 1043 9255
spec 9249 9156 9256
mp 1181 9257 1293
+ 1046 1418
+ 1045 357
= 9260 9155
+ 1052 375
= 9262 9160
+ 1056 1427
= 9264 9163
imp 9263 9265
imp 651 9266
+ 1063 400
= 9268 8
+ 1067 1436
= 9270 665
imp 9269 9271
imp 651 9272
all 9273
+ 1075 424
= 9275 8
+ 1079 1446
= 9277 213
imp 9276 9278
imp 670 9279
all 9280
all 9281
+ 388 6980
+ 9283 96
= 9284 8
+ 51 9283
+ 9286 519
= 9287 213
imp 9285 9288
imp 670 9289
all 9290
all 9291
all 9292
spec 698 1045 699
spec 9293 357 9294
spec 9282 1 9295
spec 9274 9155 9296
spec 9267 0 9297
mp 651 9298 705
+ 1108 490
= 9300 9196
imp 7001 9301
imp 486 9302
+ 1116 499
= 9304 406
imp 7007 9305
imp 486 9306
all 9307
+ 1125 509
= 9309 213
imp 7014 9310
imp 505 9311
all 9312
all 9313
+ 55 6980
+ 9315 519
= 9316 213
imp 7022 9317
imp 505 9318
all 9319
all 9320
all 9321
spec 535 1044 548
spec 9322 356 9323
spec 9314 54 9324
spec 9308 356 9325
spec 9303 8 9326
mp 486 9327 554
mp 6999 9328 7095
mp 9261 9299 9329
= 20 1295
+ 1295 0
= 4017 9332
imp 1689 9333
imp 9331 9334
= 4044 11
imp 1689 9336
imp 182 9337
all 9338
= 117 11
imp 183 9340
imp 2542 9341
all 9342
all 9343
spec 190 8 255
spec 9344 54 9345
spec 9339 1046 9346
spec 9335 1418 9347
mp 1180 9348 1359
mp 1670 9349 1753
subst 6321 9259 9156 9330 9350
mp 9246 9258 9351
subst 9154 9157 9002 9245 9352
mp 9131 9153 9353
mp 1015 9354 1412
subst 8999 9003 8784 9130 9355
mp 8973 8998 9356
mp 744 9357 1791
subst 8783 8785 8781 8972 9358
refl 8768
law 9360
subst 8782 8768 8781 9359 9361
+ 344 1418
+ 384 1427
= 9364 8797
imp 8794 9365
imp 486 9366
+ 1813 1436
= 9368 406
imp 8802 9369
imp 486 9370
all 9371
+ 1825 1446
= 9373 213
imp 8810 9374
imp 505 9375
all 9376
all 9377
spec 1845 357 1846
spec 9378 54 9379
spec 9372 8780 9380
spec 9367 0 9381
mp 486 9382 554
mp 8787 9383 8971
= 8774 1974
imp 1689 9385
imp 1972 9386
+ 287 54
= 9388 11
imp 1689 9389
imp 1978 9390
all 9391
spec 1990 54 1991
spec 9392 344 9393
spec 9387 1418 9394
mp 1970 9395 2570
mp 1670 9396 1753
subst 8775 9363 8781 9384 9397
subst 8775 8781 8768 9362 9398
mp 8772 8773 9399
intro 9400
mp 8751 8770 9401
+ 8741 0
= 9403 261
imp 9404 83
all 9405
imp 9406 83
+ 8753 0
= 9408 285
imp 9409 83
all 9410
imp 9411 83
= 8759 2626
imp 9413 83
all 9414
imp 9415 83
imp 166 9416
imp 9412 9417
+ 8987 0
= 9419 308
imp 9420 83
all 9421
imp 9422 83
+ 8989 0
= 9424 2639
imp 9425 83
all 9426
imp 9427 83
imp 92 9428
imp 9423 9429
all 9430
+ 203 54
+ 389 9432
+ 9433 202
+ 9434 0
= 9435 96
imp 9436 83
all 9437
imp 9438 83
+ 9434 20
+ 9440 0
= 9441 119
imp 9442 83
all 9443
imp 9444 83
imp 92 9445
imp 9439 9446
all 9447
all 9448
spec 128 8767 255
spec 9449 270 9450
spec 9431 147 9451
spec 9418 8 9452
+ 8740 0
= 9454 260
imp 9455 83
all 9456
imp 9457 83
+ 8752 0
= 9459 284
imp 9460 83
all 9461
imp 9462 83
= 9408 2681
imp 9464 83
all 9465
imp 9466 83
imp 2680 9467
imp 9463 9468
+ 8986 0
= 9470 307
imp 9471 83
all 9472
imp 9473 83
+ 9144 0
= 9475 2694
imp 9476 83
all 9477
imp 9478 83
imp 92 9479
imp 9474 9480
all 9481
+ 9433 0
= 9483 96
imp 9484 83
all 9485
imp 9486 83
+ 9433 20
+ 9488 0
= 9489 119
imp 9490 83
all 9491
imp 9492 83
imp 92 9493
imp 9487 9494
all 9495
all 9496
spec 128 8766 255
spec 9497 269 9498
spec 9482 20 9499
spec 9469 0 9500
+ 4017 0
= 9502 111
imp 9503 83
all 9504
imp 9505 83
+ 4044 0
= 9507 8
imp 9508 83
all 9509
imp 9510 83
= 9459 2730
imp 9512 83
all 9513
imp 9514 83
imp 9511 9515
imp 2729 9516
spec 2750 230 2767
spec 9517 96 9518
mp 116 9519 255
imp 6321 9511
spec 94 230 255
spec 9521 96 9522
mp 231 9523 255
mp 9506 9520 9524
mp 9458 9501 9525
mp 105 9526 2784
mp 9407 9453 9527
mp 174 9528 255
mp 8747 9402 9529
mp 268 272 9530
intro 9531
mp 257 259 9532
intro 9533
mp 252 9534 3980
intro 9535
mp 251 9536 3983
mp 92 255 9537
intro 9538
+ 260 230
+ 9540 20
s 9541
+ 9542 0
= 9543 9541
imp 9544 83
all 9545
imp 9546 83
+ 269 245
+ 9548 8
spec 143 9549 255
= 8743 9541
imp 9551 83
all 9552
imp 9553 83
= 9543 8742
imp 9555 83
all 9556
imp 9557 83
+ 284 4017
+ 9559 96
s 9560
+ 9561 0
= 9562 8754
imp 9563 83
all 9564
imp 9565 83
= 9562 8
imp 9567 83
all 9568
imp 9569 83
imp 8763 9570
imp 9566 9571
+ 307 4044
+ 9573 111
s 9574
+ 9575 0
= 9576 20
imp 9577 83
all 9578
imp 9579 83
= 9576 8
imp 9581 83
all 9582
imp 9583 83
imp 92 9584
imp 9580 9585
all 9586
s 9549
spec 109 9588 255
spec 9587 8768 9589
spec 9572 9549 9590
+ 9588 1
= 9592 8768
spec 9556 1 255
+ 9542 1
= 9595 0
+ 8781 1797
+ 8780 1419
= 9598 8780
+ 8793 1424
= 9600 8793
+ 8797 1803
= 9602 8797
imp 9601 9603
imp 486 9604
+ 390 4073
+ 365 9606
+ 388 9607
+ 364 9608
+ 336 9609
+ 9610 1433
= 9611 8
+ 55 9610
+ 9613 1814
= 9614 406
imp 9612 9615
imp 486 9616
all 9617
+ 414 4073
+ 390 9619
+ 412 9620
+ 388 9621
+ 364 9622
+ 9623 1443
= 9624 8
+ 55 9623
+ 9626 1826
= 9627 213
imp 9625 9628
imp 505 9629
all 9630
all 9631
+ 437 4073
+ 414 9633
+ 435 9634
+ 412 9635
+ 388 9636
+ 9637 96
= 9638 8
+ 55 9637
+ 9640 519
= 9641 213
imp 9639 9642
imp 505 9643
all 9644
all 9645
all 9646
spec 535 8780 548
spec 9647 1419 9648
spec 9632 54 9649
spec 9618 8780 9650
spec 9605 0 9651
mp 486 9652 554
+ 8779 1044
= 9654 8779
+ 8792 1051
= 9656 8792
+ 8837 1479
= 9658 8837
imp 9657 9659
imp 486 9660
+ 9609 1062
= 9662 8
+ 55 9609
+ 9664 1486
= 9665 406
imp 9663 9666
imp 486 9667
all 9668
+ 9622 1074
= 9670 8
+ 55 9622
+ 9672 1494
= 9673 213
imp 9671 9674
imp 505 9675
all 9676
all 9677
+ 9636 96
= 9679 8
+ 55 9636
+ 9681 519
= 9682 213
imp 9680 9683
imp 505 9684
all 9685
all 9686
all 9687
spec 535 8779 548
spec 9688 1044 9689
spec 9678 54 9690
spec 9669 8779 9691
spec 9661 8 9692
mp 486 9693 554
+ 8778 776
= 9695 8778
+ 8791 785
= 9697 8791
+ 8866 1146
= 9699 8866
imp 9698 9700
imp 486 9701
+ 9608 798
= 9703 8
+ 55 9608
+ 9705 1151
= 9706 406
imp 9704 9707
imp 486 9708
all 9709
+ 9621 812
= 9711 8
+ 55 9621
+ 9713 1157
= 9714 213
imp 9712 9715
imp 505 9716
all 9717
all 9718
+ 9635 96
= 9720 8
+ 55 9635
+ 9722 519
= 9723 213
imp 9721 9724
imp 505 9725
all 9726
all 9727
all 9728
spec 535 8778 548
spec 9729 776 9730
spec 9719 54 9731
spec 9710 8778 9732
spec 9702 20 9733
mp 486 9734 554
+ 8777 348
= 9736 8777
+ 8790 367
= 9738 8790
+ 8895 935
= 9740 8895
imp 9739 9741
imp 486 9742
+ 9607 392
= 9744 8
+ 55 9607
+ 9746 942
= 9747 406
imp 9745 9748
imp 486 9749
all 9750
+ 9620 416
= 9752 8
+ 55 9620
+ 9754 950
= 9755 213
imp 9753 9756
imp 505 9757
all 9758
all 9759
+ 9634 96
= 9761 8
+ 55 9634
+ 9763 519
= 9764 213
imp 9762 9765
imp 505 9766
all 9767
all 9768
all 9769
spec 535 8777 548
spec 9770 348 9771
spec 9760 54 9772
spec 9751 8777 9773
spec 9743 96 9774
mp 486 9775 554
+ 8776 347
= 9777 8776
+ 8789 366
= 9779 8789
+ 8924 654
= 9781 8924
imp 9780 9782
imp 651 9783
+ 9606 391
= 9785 8
+ 51 9606
+ 9787 662
= 9788 665
imp 9786 9789
imp 651 9790
all 9791
+ 9619 415
= 9793 8
+ 51 9619
+ 9795 673
= 9796 213
imp 9794 9797
imp 670 9798
all 9799
all 9800
+ 9633 96
= 9802 8
+ 51 9633
+ 9804 519
= 9805 213
imp 9803 9806
imp 670 9807
all 9808
all 9809
all 9810
spec 698 8776 699
spec 9811 347 9812
spec 9801 1 9813
spec 9792 8776 9814
spec 9784 111 9815
mp 651 9816 705
+ 8949 707
= 9818 8949
imp 5691 9819
imp 651 9820
= 9818 665
imp 5696 9822
imp 651 9823
all 9824
= 9818 213
imp 5696 9826
imp 670 9827
all 9828
all 9829
+ 8949 519
= 9831 213
imp 5707 9832
imp 670 9833
all 9834
all 9835
all 9836
spec 698 4073 699
spec 9837 1 9838
spec 9830 1 9839
spec 9825 4073 9840
spec 9821 203 9841
mp 651 9842 705
mp 5691 9843 5721
mp 9778 9817 9844
mp 9737 9776 9845
mp 9696 9735 9846
mp 9655 9694 9847
mp 9599 9653 9848
= 9588 8781
+ 334 8793
= 9542 9851
+ 9851 0
= 9595 9853
imp 1973 9854
imp 9852 9855
= 9561 8
+ 9561 1
= 9858 11
imp 1973 9859
imp 9857 9860
all 9861
= 9575 8
+ 9575 20
= 9864 11
imp 183 9865
imp 9863 9866
all 9867
all 9868
spec 190 9588 255
spec 9869 1 9870
spec 9862 8781 9871
spec 9856 1797 9872
= 9542 0
+ 54 9549
+ 54 9541
= 9876 0
+ 1418 344
+ 357 343
= 9879 8780
+ 375 379
= 9881 8793
+ 1427 384
= 9883 8797
imp 9882 9884
imp 363 9885
+ 400 1810
= 9887 8
+ 1436 1813
= 9889 406
imp 9888 9890
imp 363 9891
all 9892
+ 424 1822
= 9894 8
+ 1446 1825
= 9896 213
imp 9895 9897
imp 411 9898
all 9899
all 9900
spec 1468 343 1469
spec 9901 54 9902
spec 9893 8780 9903
spec 9886 0 9904
mp 363 9905 481
+ 356 342
= 9907 8779
+ 374 378
= 9909 8792
+ 490 492
= 9911 8837
imp 9910 9912
imp 363 9913
+ 399 1809
= 9915 8
+ 499 1862
= 9917 406
imp 9916 9918
imp 363 9919
all 9920
+ 423 1821
= 9922 8
+ 509 1870
= 9924 213
imp 9923 9925
imp 411 9926
all 9927
all 9928
spec 2061 342 2062
spec 9929 54 9930
spec 9921 8779 9931
spec 9914 8 9932
mp 363 9933 481
+ 355 341
= 9935 8778
+ 373 377
= 9937 8791
+ 561 563
= 9939 8866
imp 9938 9940
imp 363 9941
+ 398 1808
= 9943 8
+ 570 1903
= 9945 406
imp 9944 9946
imp 363 9947
all 9948
+ 422 1820
= 9950 8
+ 579 1911
= 9952 213
imp 9951 9953
imp 411 9954
all 9955
all 9956
spec 2097 341 2098
spec 9957 54 9958
spec 9949 8778 9959
spec 9942 20 9960
mp 363 9961 481
+ 607 609
= 9963 8895
imp 8893 9964
imp 363 9965
+ 616 1938
= 9967 406
imp 8900 9968
imp 363 9969
all 9970
+ 625 1944
= 9972 213
imp 8907 9973
imp 411 9974
all 9975
all 9976
spec 2125 340 2126
spec 9977 54 9978
spec 9971 8777 9979
spec 9966 96 9980
mp 363 9981 481
mp 8891 9982 8968
mp 9936 9962 9983
mp 9908 9934 9984
mp 9880 9906 9985
= 9549 344
= 9541 0
= 9876 1673
imp 9988 9989
imp 1672 9990
= 9560 0
+ 54 9560
= 9993 11
imp 9992 9994
imp 1677 9995
all 9996
spec 1683 9549 1684
spec 9997 1418 9998
spec 9991 344 9999
mp 1670 10000 1753
+ 353 342
+ 55 10002
+ 10003 1046
+ 10002 1045
= 10005 343
+ 195 378
+ 10007 1052
= 10008 379
+ 55 10007
+ 10010 1056
= 10011 384
imp 10009 10012
imp 486 10013
+ 354 1809
+ 10015 1063
= 10016 8
+ 55 10015
+ 10018 1067
= 10019 406
imp 10017 10020
imp 486 10021
all 10022
+ 337 1821
+ 10024 1075
= 10025 8
+ 55 10024
+ 10027 1079
= 10028 213
imp 10026 10029
imp 505 10030
all 10031
all 10032
+ 338 1834
+ 10034 96
= 10035 8
+ 55 10034
+ 10037 519
= 10038 213
imp 10036 10039
imp 505 10040
all 10041
all 10042
all 10043
spec 535 10002 548
spec 10044 1045 10045
spec 10033 54 10046
spec 10023 343 10047
spec 10014 0 10048
mp 486 10049 554
+ 51 378
+ 10051 1108
= 10052 492
imp 1855 10053
imp 363 10054
+ 51 1809
+ 10056 1116
= 10057 406
imp 1861 10058
imp 363 10059
all 10060
+ 51 1821
+ 10062 1125
= 10063 213
imp 1869 10064
imp 411 10065
all 10066
all 10067
+ 51 1834
+ 10069 446
= 10070 213
imp 1878 10071
imp 411 10072
all 10073
all 10074
all 10075
spec 462 342 475
spec 10076 1044 10077
spec 10068 54 10078
spec 10061 342 10079
spec 10055 8 10080
mp 363 10081 481
mp 1853 10082 1966
mp 10006 10050 10083
= 9548 10003
+ 334 10007
= 9540 10086
+ 10086 0
= 9541 10088
imp 183 10089
imp 10087 10090
= 9559 8
= 9560 11
imp 1019 10093
imp 10092 10094
all 10095
= 9573 8
+ 9573 20
= 10098 11
imp 183 10099
imp 10097 10100
all 10101
all 10102
spec 190 9548 255
spec 10103 8 10104
spec 10096 10003 10105
spec 10091 1046 10106
= 9540 0
+ 2287 358
+ 2151 357
= 10110 10002
+ 2156 375
= 10112 10007
+ 2293 382
= 10114 10010
imp 10113 10115
imp 363 10116
+ 2164 400
= 10118 8
+ 2300 404
= 10120 406
imp 10119 10121
imp 363 10122
all 10123
+ 2173 424
= 10125 8
+ 2308 428
= 10127 213
imp 10126 10128
imp 411 10129
all 10130
all 10131
spec 2322 357 2323
spec 10132 54 10133
spec 10124 10002 10134
spec 10117 0 10135
mp 363 10136 481
+ 2204 490
= 10138 10051
imp 488 10139
imp 651 10140
+ 2211 499
= 10142 665
imp 497 10143
imp 651 10144
all 10145
+ 2219 509
= 10147 213
imp 507 10148
imp 670 10149
all 10150
all 10151
spec 2350 356 2351
spec 10152 1 10153
spec 10146 342 10154
spec 10141 8 10155
mp 651 10156 705
mp 484 10157 741
mp 10111 10137 10158
= 9540 2362
imp 6315 10160
imp 2361 10161
= 9559 11
imp 6321 10163
imp 2366 10164
all 10165
spec 2377 245 2378
spec 10166 2287 10167
spec 10162 358 10168
mp 2359 10169 2560
mp 6311 10170 7113
subst 10108 10109 10003 10159 10171
mp 10085 10107 10172
mp 1180 10173 1359
subst 9988 10004 344 10084 10174
mp 9987 10001 10175
subst 9877 9878 8781 9986 10176
spec 193 9549 255
subst 9874 9875 8781 10177 10178
mp 9850 9873 10179
mp 1969 10180 2609
subst 9596 9597 8781 9849 10181
subst 9596 8781 8768 9362 10182
mp 9593 9594 10183
intro 10184
mp 9558 9591 10185
= 9403 9540
imp 10187 83
all 10188
imp 10189 83
= 9408 9559
imp 10191 83
all 10192
imp 10193 83
+ 9559 8
= 8759 10195
imp 10196 83
all 10197
imp 10198 83
imp 166 10199
imp 10194 10200
= 9419 9573
imp 10202 83
all 10203
imp 10204 83
+ 9573 8
= 9424 10206
imp 10207 83
all 10208
imp 10209 83
imp 92 10210
imp 10205 10211
all 10212
spec 9449 9548 9450
spec 10213 147 10214
spec 10201 8 10215
spec 9469 245 9500
mp 9458 10217 9525
mp 7188 10218 7391
mp 10190 10216 10219
mp 174 10220 255
mp 9554 10186 10221
mp 9547 9550 10222
intro 10223
mp 257 259 10224
intro 10225
mp 246 10226 7861
mp 92 255 10227
intro 10228
mp 256 9539 10229
intro 10230
dne 10231
intro 10232
imp 236 83
imp 7339 83
= 10 203
imp 10236 83
all 10237
imp 10238 83
imp 10235 10239
spec 176 96 255
spec 10240 203 10241
= 7430 7428
imp 10243 83
all 10244
imp 10245 83
spec 143 7409 255
= 7436 7428
imp 10248 83
all 10249
imp 10250 83
+ 4390 203
= 7449 10252
imp 10253 83
all 10254
imp 10255 83
+ 10252 0
= 10257 8
imp 10258 83
all 10259
imp 10260 83
imp 10261 7457
imp 10256 10262
+ 202 413
s 10264
+ 10265 0
= 10266 20
imp 10267 83
all 10268
imp 10269 83
= 10266 8
imp 10271 83
all 10272
imp 10273 83
imp 92 10274
imp 10270 10275
all 10276
spec 109 7410 255
spec 10277 7418 10278
spec 10263 7409 10279
= 7469 7418
spec 7433 1 255
= 7620 0
= 0 7431
= 7431 0
+ 7931 1043
+ 7930 1042
= 10287 7924
+ 7938 1050
= 10289 7942
+ 7944 1055
= 10291 7946
imp 10290 10292
imp 651 10293
+ 7953 1061
= 10295 8
+ 7956 1066
= 10297 665
imp 10296 10298
imp 651 10299
all 10300
+ 7965 1073
= 10302 8
+ 7968 1078
= 10304 213
imp 10303 10305
imp 670 10306
all 10307
all 10308
+ 390 8371
+ 365 10310
+ 338 10311
+ 10312 96
= 10313 8
+ 51 10312
+ 10315 519
= 10316 213
imp 10314 10317
imp 670 10318
all 10319
all 10320
all 10321
spec 698 7930 699
spec 10322 1042 10323
spec 10309 1 10324
spec 10301 7924 10325
spec 10294 0 10326
mp 651 10327 705
+ 7929 773
= 10329 7923
+ 7937 783
= 10331 7941
+ 7984 1107
= 10333 7986
imp 10332 10334
imp 651 10335
+ 7952 796
= 10337 8
+ 7992 1115
= 10339 665
imp 10338 10340
imp 651 10341
all 10342
+ 7964 810
= 10344 8
+ 8000 1124
= 10346 213
imp 10345 10347
imp 670 10348
all 10349
all 10350
+ 10311 96
= 10352 8
+ 51 10311
+ 10354 519
= 10355 213
imp 10353 10356
imp 670 10357
all 10358
all 10359
all 10360
spec 698 7929 699
spec 10361 773 10362
spec 10351 1 10363
spec 10343 7923 10364
spec 10336 8 10365
mp 651 10366 705
+ 7928 349
= 10368 7922
+ 7936 368
= 10370 7940
+ 8024 892
= 10372 8026
imp 10371 10373
imp 651 10374
+ 7951 393
= 10376 8
+ 8032 900
= 10378 665
imp 10377 10379
imp 651 10380
all 10381
+ 7963 417
= 10383 8
+ 8040 909
= 10385 213
imp 10384 10386
imp 670 10387
all 10388
all 10389
+ 10310 96
= 10391 8
+ 51 10310
+ 10393 519
= 10394 213
imp 10392 10395
imp 670 10396
all 10397
all 10398
all 10399
spec 698 7928 699
spec 10400 349 10401
spec 10390 1 10402
spec 10382 7922 10403
spec 10375 20 10404
mp 651 10405 705
+ 8056 606
= 10407 8058
imp 8476 10408
imp 363 10409
+ 8064 615
= 10411 406
imp 8482 10412
imp 363 10413
all 10414
+ 8072 624
= 10416 213
imp 8490 10417
imp 411 10418
all 10419
all 10420
+ 51 8371
+ 10422 446
= 10423 213
imp 8499 10424
imp 411 10425
all 10426
all 10427
all 10428
spec 462 7921 475
spec 10429 348 10430
spec 10421 54 10431
spec 10415 7921 10432
spec 10410 96 10433
mp 363 10434 481
mp 8474 10435 8543
mp 10369 10406 10436
mp 10330 10367 10437
mp 10288 10328 10438
+ 353 7938
= 224 10440
+ 10440 0
= 7431 10442
imp 1025 10443
imp 10441 10444
= 10252 11
imp 2543 10446
imp 7597 10447
all 10448
= 7163 8
= 7841 11
imp 183 10451
imp 10450 10452
all 10453
all 10454
spec 190 239 255
spec 10455 96 10456
spec 10449 7931 10457
spec 10445 1043 10458
mp 8139 10459 8333
mp 1181 10460 1293
subst 10285 10286 7925 10439 10461
refl 7418
law 10463
subst 10284 7418 7925 10462 10464
= 7410 7925
= 7429 8549
= 7620 8551
imp 1973 10468
imp 10467 10469
+ 7448 1
= 10471 11
imp 1973 10472
imp 7625 10473
all 10474
= 10265 8
+ 10265 20
= 10477 11
imp 183 10478
imp 10476 10479
all 10480
all 10481
spec 190 7410 255
spec 10482 1 10483
spec 10475 7925 10484
spec 10470 1797 10485
= 7429 0
= 7646 0
= 7409 4940
= 7646 1673
imp 7645 10490
imp 1672 10491
= 7447 0
+ 54 7447
= 10494 11
imp 10493 10495
imp 1677 10496
all 10497
spec 1683 7409 1684
spec 10498 1418 10499
spec 10492 4940 10500
mp 1670 10501 1753
+ 1043 5170
+ 1042 5169
= 10504 4939
+ 1050 5176
= 10506 4944
+ 1055 5179
= 10508 4947
imp 10507 10509
imp 651 10510
+ 1061 5186
= 10512 8
+ 1066 5189
= 10514 665
imp 10513 10515
imp 651 10516
all 10517
+ 1073 5197
= 10519 8
+ 1078 5200
= 10521 213
imp 10520 10522
imp 670 10523
all 10524
all 10525
spec 1096 5169 1097
spec 10526 1 10527
spec 10518 4939 10528
spec 10511 0 10529
mp 651 10530 705
+ 773 5168
= 10532 4648
+ 783 5175
= 10534 4657
+ 1107 5230
= 10536 4992
imp 10535 10537
imp 651 10538
+ 796 5185
= 10540 8
+ 1115 5237
= 10542 665
imp 10541 10543
imp 651 10544
all 10545
+ 810 5196
= 10547 8
+ 1124 5245
= 10549 213
imp 10548 10550
imp 670 10551
all 10552
all 10553
spec 8013 5168 8014
spec 10554 1 10555
spec 10546 4648 10556
spec 10539 8 10557
mp 651 10558 705
+ 349 5167
= 10560 4647
+ 368 5174
= 10562 4656
+ 892 5272
= 10564 4760
imp 10563 10565
imp 651 10566
+ 393 5184
= 10568 8
+ 900 5279
= 10570 665
imp 10569 10571
imp 651 10572
all 10573
+ 417 5195
= 10575 8
+ 909 5287
= 10577 213
imp 10576 10578
imp 670 10579
all 10580
all 10581
spec 1170 5167 1171
spec 10582 1 10583
spec 10574 4647 10584
spec 10567 20 10585
mp 651 10586 705
+ 348 4646
= 10588 4646
+ 367 4655
= 10590 4655
+ 606 5310
= 10592 4802
imp 10591 10593
imp 486 10594
+ 392 4667
= 10596 8
+ 615 5315
= 10598 406
imp 10597 10599
imp 486 10600
all 10601
+ 416 4680
= 10603 8
+ 624 5321
= 10605 213
imp 10604 10606
imp 505 10607
all 10608
all 10609
spec 641 4646 642
spec 10610 54 10611
spec 10602 4646 10612
spec 10595 96 10613
mp 486 10614 554
+ 654 4844
= 10616 4844
imp 6878 10617
imp 651 10618
+ 662 4851
= 10620 665
imp 6884 10621
imp 651 10622
all 10623
+ 673 4859
= 10625 213
imp 6891 10626
imp 670 10627
all 10628
all 10629
spec 690 4645 700
spec 10630 1 10631
spec 10624 4645 10632
spec 10619 111 10633
mp 651 10634 705
mp 6876 10635 6929
mp 10589 10615 10636
mp 10561 10587 10637
mp 10533 10559 10638
mp 10505 10531 10639
= 7428 1184
imp 3266 10641
imp 1183 10642
= 7447 11
imp 6938 10644
imp 1188 10645
all 10646
spec 1199 203 1200
spec 10647 1043 10648
spec 10643 5170 10649
mp 1181 10650 1293
mp 5346 10651 5450
subst 7645 10503 4940 10640 10652
mp 10489 10502 10653
subst 10488 8573 7925 8681 10654
spec 193 7409 255
subst 10487 7638 7925 10655 10656
mp 10466 10486 10657
mp 1969 10658 2609
subst 10283 8339 7925 8547 10659
subst 10283 7925 7418 10465 10660
mp 10281 10282 10661
intro 10662
mp 7435 10280 10663
= 10257 2743
imp 10665 83
all 10666
imp 10667 83
imp 7339 10668
imp 7827 10669
= 7836 202
imp 10671 83
all 10672
imp 10673 83
= 7842 3938
imp 10675 83
all 10676
imp 10677 83
imp 92 10678
imp 10674 10679
all 10680
s 436
+ 10682 0
= 10683 96
imp 10684 83
all 10685
imp 10686 83
+ 10682 20
+ 10688 0
= 10689 119
imp 10690 83
all 10691
imp 10692 83
imp 92 10693
imp 10687 10694
all 10695
all 10696
spec 128 239 255
spec 10697 96 10698
spec 10681 96 10699
spec 10670 203 10700
mp 229 10701 255
mp 236 10702 255
mp 10251 10664 10703
mp 10246 10247 10704
intro 10705
mp 10234 10242 10706
mp 229 255 10707
mp 231 10233 10708
mp 92 255 10709
intro 10710
mp 254 8739 10711
intro 10712
dne 10713
intro 10714
imp 253 83
imp 247 10716
mp 253 255 255
intro 10718
intro 10719
mp 10717 255 10720
intro 10721
dne 10722
mp 253 10715 10723
intro 10724
mp 247 255 255
intro 10726
intro 10727
mp 10717 255 10728
intro 10729
dne 10730
mp 247 10725 10731
intro 10732
imp 238 83
imp 232 10734
mp 238 255 255
intro 10736
intro 10737
mp 10735 255 10738
intro 10739
dne 10740
mp 238 10733 10741
intro 10742
mp 232 255 255
intro 10744
intro 10745
mp 10735 255 10746
intro 10747
dne 10748
mp 232 10743 10749
intro 10750
intro 10751
intro 10752
intro 10753
gen 10754
gen 10755
gen 10756
gen 10757
gen 10758
gen 10759
intro 10760
* 389 8
+ 10762 203
* 202 8
+ 10764 111
+ 10763 10765
= 10766 0
* 204 0
+ 10768 206
+ 389 202
* 10770 8
+ 203 111
+ 10771 10772
= 10773 0
+ 70 206
* 96 8
+ 10776 10772
+ 10776 0
= 10777 10778
refl 10775
law 10780
subst 10779 206 8 255 10781
+ 64 10772
= 10773 10783
refl 10769
law 10785
subst 10784 204 20 255 10786
subst 10774 10775 213 10782 10787
* 0 203
* 0 202
+ 10790 260
+ 10789 10791
= 0 10773
+ 10789 10790
+ 10794 260
* 8 202
* 8 389
+ 10796 10797
+ 10798 0
+ 10797 0
+ 10796 10800
= 10799 10801
* 20 389
+ 10803 8
+ 10804 0
+ 10803 11
= 10805 10806
all 10807
spec 26 10789 255
spec 10808 10790 10809
spec 10802 260 10810
+ 10794 206
+ 10798 10772
= 10813 10799
+ 0 203
= 2725 10815
spec 18 111 255
spec 10816 96 10817
refl 10812
law 10819
subst 10814 206 260 10818 10820
+ 0 10772
= 10773 10822
= 10771 0
* 307 0
* 4014 8
= 10826 0
+ 210 208
+ 10764 10762
= 10829 0
+ 10789 208
+ 10796 10762
+ 10796 0
= 10832 10833
* 389 0
* 0 389
= 10835 10836
spec 66 202 255
spec 10837 0 10838
refl 10831
law 10840
subst 10834 208 10790 10839 10841
+ 0 10762
= 10829 10843
= 208 10790
spec 66 203 255
spec 10845 0 10846
refl 10828
law 10848
subst 10844 210 10789 10847 10849
subst 10830 10831 10794 10842 10850
* 4014 0
+ 208 10835
= 10852 10853
* 3950 0
+ 10835 59
= 10855 10856
all 10857
spec 80 203 255
spec 10858 202 10859
spec 10854 0 10860
subst 10827 10828 10794 10851 10861
= 10771 64
+ 0 389
= 2751 10864
spec 18 202 255
spec 10865 203 10866
refl 10768
law 10868
subst 10863 204 307 10867 10869
subst 10824 10825 10794 10862 10870
subst 10823 10768 10794 10871 10786
subst 10774 10812 10795 10821 10872
subst 10774 10795 10792 10811 10873
subst 10793 10769 10792 10874 10786
+ 10790 111
+ 10789 96
+ 10876 10877
+ 10797 203
+ 10796 111
+ 10879 10880
= 10881 0
+ 10789 260
+ 10790 10883
+ 10797 10833
= 10885 10801
* 20 413
+ 10887 11
+ 10887 0
+ 8 10889
= 10888 10890
all 10891
spec 37 10790 255
spec 10892 10789 10893
spec 10886 260 10894
+ 111 10877
+ 10790 10896
+ 203 10880
+ 10797 10898
= 10899 10800
= 10898 0
+ 10789 206
+ 10796 10772
= 10903 10833
refl 10902
law 10905
subst 10904 206 260 10818 10906
+ 203 10833
+ 10796 2725
= 10908 10909
+ 202 11
+ 8 2737
= 10911 10912
all 10913
spec 37 111 255
spec 10914 10789 10915
spec 10910 96 10916
subst 10901 10902 10883 10907 10917
refl 10897
law 10919
subst 10900 10896 10883 10918 10920
+ 10879 0
+ 10797 2725
= 10922 10923
+ 10887 8
+ 10925 0
= 10926 10888
all 10927
spec 26 10790 255
spec 10928 111 10929
spec 10924 10877 10930
subst 10882 10897 10884 10921 10931
subst 10882 10884 10792 10895 10932
+ 10876 211
+ 10879 10765
= 10935 10922
+ 0 111
= 10765 10937
refl 211
law 10939
subst 10938 210 10789 10847 10940
refl 10934
law 10942
subst 10936 211 10877 10941 10943
+ 0 10765
= 10766 10945
= 10763 10815
refl 209
law 10948
subst 10947 208 10790 10839 10949
refl 212
law 10951
subst 10946 209 10876 10950 10952
subst 10767 10934 10878 10944 10953
subst 10767 10878 10792 10933 10954
subst 10767 10792 10769 10875 10955
subst 10767 10769 213 10788 10956
intro 10957
intro 10958
gen 10959
gen 10960
gen 10961
gen 10962
gen 10963
gen 10964
gen 10965
mp 223 10761 10966
intro 10967
+ 354 8
= 0 10969
= 10969 0
spec 6 0 255
= 10969 16
refl 196
law 10974
subst 10973 195 1 1265 10975
subst 10971 5 0 10972 10976
subst 10970 196 0 10977 10975
subst 183 0 196 10978 255
intro 10979
gen 10980
gen 10981
gen 10982
mp 201 10968 10983
intro 10984
spec 18 0 255
spec 17 54 10986
s 2
s 1304
= 10989 147
refl 10988
law 10991
subst 10990 2 0 1759 10992
addS 0 1
law 10994
subst 6315 10988 147 10993 10995
subst 7387 245 147 10996 7389
subst 748 245 192 10987 10997
gen 10998
mp 194 10985 10999
intro 11000
= 206 0
+ 8 20
= 269 28
refl 11003
law 11005
subst 11004 20 0 255 11006
+ 0 96
= 206 11008
refl 184
law 11010
subst 11009 96 8 255 11011
subst 11002 11003 11 11007 11012
intro 11013
intro 11014
gen 11015
gen 11016
gen 11017
gen 11018
mp 191 11001 11019
intro 11020
imp 158 83
spec 176 0 255
spec 175 8 11023
mp 11022 11024 255
mp 166 255 11025
intro 11026
dne 11027
intro 11028
gen 11029
gen 11030
mp 181 11021 11031
intro 11032
imp 2780 83
spec 169 0 255
spec 168 8 11035
imp 105 83
= 11 96
imp 11038 83
all 11039
imp 11040 83
imp 11037 11041
spec 160 8 255
spec 11042 0 11043
mp 154 11044 255
mp 158 11036 11045
spec 2771 0 2772
subst 2780 0 8 255 2782
mp 88 11047 11048
mp 92 255 11049
intro 11050
mp 11034 11046 11051
intro 11052
gen 11053
gen 11054
mp 177 11033 11055
intro 11056
s 96
+ 11058 0
= 11059 20
imp 11060 83
all 11061
imp 11062 83
spec 152 0 255
mp 146 11064 255
+ 2853 0
= 11066 96
imp 11067 83
all 11068
imp 11069 83
spec 11068 0 255
+ 2853 8
= 11072 0
= 0 96
= 0 117
refl 119
law 11076
subst 11075 119 20 255 11077
refl 20
law 11079
subst 11074 20 119 11078 11080
= 11072 112
refl 8
law 11083
subst 252 8 147 255 11084
+ 54 11008
+ 96 147
+ 111 9
= 0 11088
= 11088 0
+ 96 192
+ 111 1416
= 11092 0
+ 54 97
+ 54 2730
= 11095 192
= 112 10937
spec 18 96 255
spec 11097 0 11098
refl 11094
law 11100
subst 11096 97 11008 11099 11101
+ 111 192
+ 54 112
= 11103 11104
+ 203 11
+ 8 2725
= 11106 11107
all 11108
spec 37 96 255
spec 11109 54 11110
spec 11105 0 11111
subst 11093 11094 11086 11102 11112
= 11088 112
refl 11087
law 11115
subst 11114 147 192 10998 11116
subst 11090 11091 11086 11113 11117
subst 11089 11087 11086 11118 11116
+ 1648 0
+ 3074 8
= 11121 0
+ 3074 0
= 11123 11104
+ 1416 0
+ 54 11
= 11125 11126
all 11127
spec 26 54 255
spec 11128 96 11129
spec 11124 0 11130
subst 11122 11094 11086 11102 11131
= 11072 16
= 2853 0
spec 11097 54 11098
= 0 8985
= 8985 0
s 1219
s 3297
= 11139 147
refl 11138
law 11141
subst 11140 1219 96 1221 11142
addS 96 1
law 11144
subst 11137 11138 11058 11143 11145
refl 4044
law 11147
subst 11136 4044 11058 11146 11148
subst 11134 4044 1648 11135 11149
refl 11059
law 11151
subst 11133 11058 1648 11150 11152
subst 11073 11120 11086 11132 11153
subst 11073 11086 11087 11119 11154
subst 11082 147 8 11085 11155
subst 11073 119 20 11081 11156
mp 11060 11071 11157
intro 11158
mp 11070 255 11159
intro 11160
gen 11161
mp 150 11065 11162
intro 11163
dne 11164
mp 11063 255 11165
intro 11166
= 96 97
subst 2780 0 1 255 2782
= 0 1219
refl 1376
law 11171
subst 11170 1376 20 1378 11172
subst 11168 1 0 11169 11173
subst 1019 28 8 255 11174
mp 40 255 11175
intro 11176
dne 11177
mp 11063 255 11178
intro 11179
mp 146 11167 11180
intro 11181
dne 11182
mp 11063 255 11183
intro 11184
gen 11185
mp 91 255 11186
intro 11187
dne 11188
intro 11189
intro 11190
gen 11191
gen 11192
mp 170 11057 11193
intro 11194
= 11 130
imp 11196 83
all 11197
imp 11198 83
imp 178 11199
all 11200
imp 160 11201
all 11202
imp 86 83
= 11 1
imp 11205 83
all 11206
imp 11207 83
imp 11204 11208
all 11209
ind 160
spec 86 0 255
mp 86 255 11212
intro 11213
dne 11214
intro 11215
gen 11216
mp 11210 11211 11217
= 28 11058
imp 11219 83
all 11220
imp 11221 83
= 11 2853
imp 11223 83
all 11224
imp 11225 83
spec 137 0 255
spec 136 20 11227
= 11 111
imp 11229 83
all 11230
imp 11231 83
imp 7401 11232
spec 11233 0 255
= 11066 8
imp 11235 83
all 11236
imp 11237 83
= 11066 9
imp 11239 83
all 11240
imp 11241 83
imp 2680 11242
spec 137 20 255
spec 11243 0 11244
mp 105 11245 255
subst 11238 147 8 11085 11246
mp 11063 255 11247
intro 11248
mp 11037 11234 11249
mp 11041 11228 11250
subst 11226 147 8 11085 11251
mp 11222 255 11252
intro 11253
gen 11254
mp 150 11065 11255
intro 11256
dne 11257
mp 11199 255 11258
intro 11259
= 11 11058
imp 11261 83
all 11262
imp 11263 83
spec 86 9 255
subst 11264 1 0 11169 11265
mp 11199 255 11266
intro 11267
mp 146 11260 11268
intro 11269
dne 11270
intro 11271
gen 11272
intro 11273
gen 11274
mp 11203 11218 11275
mp 161 11195 11276
intro 11277
= 147 1
imp 11279 83
= 9 147
imp 11281 83
all 11282
imp 11283 83
imp 11280 11284
imp 152 11285
all 11286
imp 2597 83
= 1 147
imp 11289 83
all 11290
imp 11291 83
imp 11288 11292
ind 152
mp 2597 255 2603
intro 11295
dne 11296
intro 11297
mp 11293 11294 11298
= 147 147
spec 11282 0 255
refl 147
law 11302
mp 11300 11301 11303
intro 11304
intro 11305
intro 11306
gen 11307
mp 11287 11299 11308
mp 153 11278 11309
intro 11310
nz 0
law 11312
+ 8 147
= 11314 1304
+ 0 9
= 11316 2
= 9 1
imp 11317 11318
+ 0 130
= 11320 16
= 130 8
imp 11321 11322
all 11323
spec 49 147 255
spec 11324 1 11325
spec 11319 8 11326
+ 20 9
= 11328 0
+ 130 8
= 11330 0
= 0 1376
refl 1304
law 11333
subst 11332 1304 8 1306 11334
subst 11331 8 1304 11335 255
+ 54 16
= 0 11330
+ 1678 8
= 11339 0
+ 54 21
= 11341 192
= 28 45
spec 18 8 255
spec 11343 0 11344
refl 11126
law 11346
subst 11342 11 16 11345 11347
+ 1678 0
+ 54 28
= 11349 11350
spec 11128 8 11129
spec 11351 0 11352
subst 11340 11126 11337 11348 11353
= 11330 16
spec 11343 54 11344
= 0 4017
s 1376
= 11358 147
refl 10989
law 11360
subst 11359 1304 8 1306 11361
addS 8 1
law 11363
subst 6321 10989 9 11362 11364
refl 230
law 11366
subst 11357 230 9 11365 11367
subst 754 230 1416 11356 11368
refl 10
law 11370
subst 11355 9 1416 11369 11371
subst 11331 11125 11337 11354 11372
subst 11338 10 11337 11373 11371
+ 8 192
+ 20 1416
= 11376 0
+ 20 192
= 11378 11350
+ 96 11
+ 8 97
= 11380 11381
all 11382
spec 37 8 255
spec 11383 54 11384
spec 11379 0 11385
subst 11377 11126 11337 11348 11386
= 11328 28
refl 11314
law 11389
subst 11388 147 192 10998 11390
subst 11329 11375 11337 11387 11391
subst 11329 11337 10 11374 11392
subst 11329 10 1304 11336 11393
mp 11315 11327 11394
mp 11279 11313 11395
mp 83 255 11396
intro 11397
gen 11398
mp 141 255 11399
intro 11400
dne 11401
intro 11402
gen 11403
mp 144 11311 11404
intro 11405
= 11059 130
imp 11407 83
all 11408
imp 11409 83
spec 11408 0 255
+ 11058 8
= 11412 147
= 0 119
refl 28
law 11415
subst 11414 28 8 255 11416
subst 252 8 28 11417 11084
= 11412 0
+ 54 45
s 28
s 119
= 0 11422
= 11422 0
+ 45 54
+ 8 96
+ 11426 54
= 11427 0
+ 0 1678
= 11375 11126
spec 37 0 255
spec 36 54 11431
spec 11430 20 11432
+ 0 4017
+ 8 4044
= 11435 11
= 97 11008
spec 18 20 255
spec 11437 54 11438
refl 11434
law 11440
subst 11436 4017 1678 11439 11441
+ 11426 0
= 11443 11381
spec 26 0 255
spec 25 20 11445
spec 11444 54 11446
subst 11428 11434 11429 11442 11447
subst 11428 11429 11420 11433 11448
s 45
= 0 11427
+ 45 1
s 11452
+ 11426 1
s 11454
= 11455 147
add0 45
law 11457
refl 11453
law 11459
subst 11456 11452 45 11458 11460
addS 45 1
law 11462
subst 11428 11453 11450 11461 11463
refl 11425
law 11465
subst 11451 11425 11450 11464 11466
= 11422 147
spec 11437 0 11438
refl 11421
law 11470
subst 11468 28 45 11469 11471
subst 11424 11450 11425 11467 11472
subst 11424 11425 11420 11449 11473
subst 11423 11421 11420 11474 11471
+ 1648 8
= 11476 0
+ 54 119
= 11478 192
refl 11350
law 11480
subst 11479 28 45 11469 11481
= 11120 11094
spec 11128 20 11129
spec 11483 0 11484
subst 11477 11350 11420 11482 11485
= 11412 16
= 11058 0
= 0 4044
= 11138 147
refl 11358
law 11491
subst 11490 1376 20 1378 11492
addS 20 1
law 11494
subst 9250 11358 130 11493 11495
refl 4017
law 11497
subst 11489 4017 130 11496 11498
subst 11488 4017 1678 11439 11499
refl 131
law 11501
subst 11487 130 1678 11500 11502
subst 11419 11349 11420 11486 11503
subst 11419 11420 11421 11475 11504
subst 11413 28 8 11418 11505
mp 132 11411 11506
intro 11507
mp 11410 255 11508
intro 11509
gen 11510
mp 91 255 11511
intro 11512
dne 11513
intro 11514
gen 11515
gen 11516
mp 138 11406 11517
intro 11518
= 2672 117
imp 11520 83
all 11521
imp 11522 83
= 2688 289
imp 11524 83
all 11525
imp 11526 83
+ 289 11
= 11528 117
spec 11525 11 255
+ 759 21
= 11531 11008
= 0 203
= 0 1194
refl 2743
law 11535
subst 11534 2743 111 255 11536
refl 111
law 11538
subst 11533 111 2743 11537 11539
= 11531 2742
= 0 2730
refl 97
law 11543
subst 11542 97 20 255 11544
subst 11074 20 97 11545 11080
= 11531 0
+ 8 7409
+ 0 11548
+ 2743 97
+ 1194 2730
= 0 11551
= 11551 0
+ 8 203
+ 11554 11008
+ 20 202
+ 8 111
+ 11556 11557
= 11558 0
+ 0 7409
+ 8 11560
spec 11383 0 11384
spec 35 7409 11562
+ 203 11008
+ 8 11564
+ 202 11557
+ 20 11566
= 11567 28
= 11566 0
+ 0 289
+ 8 759
= 11571 11
+ 0 202
= 2737 11573
spec 18 203 255
spec 11574 96 11575
refl 11570
law 11577
subst 11572 289 7409 11576 11578
+ 389 11
+ 8 2751
= 11580 11581
all 11582
spec 37 203 255
spec 11583 0 11584
spec 10913 96 11585
subst 11569 11570 11560 11579 11586
refl 11565
law 11588
subst 11568 11564 11560 11587 11589
+ 11556 0
+ 20 2737
= 11591 11592
+ 119 0
= 11594 11380
all 11595
spec 26 8 255
spec 11596 203 11597
spec 11593 11008 11598
subst 11559 11565 11561 11590 11599
subst 11559 11561 11549 11563 11600
+ 11554 97
+ 11556 2730
= 11603 11591
refl 11602
law 11605
subst 11604 97 11008 11099 11606
+ 0 2730
= 11551 11608
spec 11574 8 11575
refl 11550
law 11611
subst 11609 2743 11554 11610 11612
subst 11553 11602 11555 11607 11613
subst 11553 11555 11549 11601 11614
subst 11552 11550 11549 11615 11612
+ 7409 16
+ 7428 11003
= 11618 0
+ 0 11554
+ 96 11620
+ 8 11556
+ 111 11622
= 11623 0
+ 96 11554
+ 0 11625
+ 111 11556
+ 8 11627
= 11628 11
+ 111 28
+ 20 112
= 11630 11631
spec 11109 8 11110
spec 11632 203 11633
refl 11626
law 11635
subst 11629 11625 11548 11634 11636
+ 111 11
+ 8 112
= 11638 11639
spec 11109 0 11110
spec 11640 11554 11641
subst 11624 11626 11549 11637 11642
+ 203 16
+ 96 11644
+ 202 11003
+ 111 11646
= 11647 112
= 11646 0
+ 0 2743
+ 8 1194
= 11651 11
refl 11650
law 11653
subst 11652 2743 11554 11610 11654
spec 10913 8 11585
subst 11649 11650 11620 11655 11656
refl 11645
law 11658
subst 11648 11644 11620 11657 11659
+ 7428 0
+ 111 2737
= 11661 11662
+ 2743 0
= 11664 11106
all 11665
spec 26 96 255
spec 11666 203 11667
spec 11663 16 11668
subst 11619 11645 11621 11660 11669
subst 11619 11621 11549 11643 11670
+ 7409 11
+ 7428 21
= 11673 11661
refl 11672
law 11675
subst 11674 11 16 11345 11676
+ 0 21
= 11531 11678
refl 11528
law 11680
subst 11679 289 7409 11576 11681
subst 11547 11672 11617 11677 11682
subst 11547 11617 11549 11671 11683
subst 11547 11549 11550 11616 11684
subst 11541 97 20 11546 11685
subst 11532 2743 111 11540 11686
mp 11529 11530 11687
intro 11688
mp 11527 255 11689
intro 11690
gen 11691
mp 100 255 11692
intro 11693
dne 11694
mp 11523 255 11695
intro 11696
gen 11697
mp 115 255 11698
intro 11699
dne 11700
intro 11701
intro 11702
gen 11703
gen 11704
gen 11705
gen 11706
mp 129 11519 11707
intro 11708
= 112 20
imp 11710 83
all 11711
imp 11712 83
= 2725 96
imp 11714 83
all 11715
imp 11716 83
= 11638 20
spec 11715 11 255
+ 203 21
= 11720 0
= 11720 16
= 0 111
= 0 2548
refl 2730
law 11725
subst 11724 2730 96 255 11726
refl 96
law 11728
subst 11723 96 2730 11727 11729
+ 0 11557
+ 2730 0
+ 2548 8
= 0 11733
= 11733 0
+ 11557 0
+ 20 203
+ 11737 8
= 11738 0
+ 8 10937
spec 35 111 11562
+ 20 2743
= 11742 28
spec 10816 0 10817
refl 11639
law 11745
subst 11743 112 10937 11744 11746
+ 11737 0
+ 20 2725
= 11748 11749
spec 11596 111 11597
spec 11750 0 11751
subst 11739 11639 11740 11747 11752
subst 11739 11740 11731 11741 11753
= 11733 16
spec 10816 8 10817
refl 11732
law 11757
subst 11755 2730 11557 11756 11758
subst 11735 11736 11731 11754 11759
subst 11734 11732 11731 11760 11758
+ 111 16
+ 203 11003
= 11763 0
+ 8 2548
= 11765 11
refl 11608
law 11767
subst 11766 2730 11557 11756 11768
spec 10914 0 10915
spec 11108 8 11770
subst 11764 11608 11731 11769 11771
= 11720 2725
refl 11638
law 11774
subst 11773 11 16 11345 11775
subst 11721 11762 11731 11772 11776
subst 11721 11731 11732 11761 11777
subst 11722 2730 96 11730 11778
subst 11721 97 20 11546 11779
mp 11718 11719 11780
intro 11781
mp 11717 255 11782
intro 11783
gen 11784
mp 100 255 11785
intro 11786
dne 11787
mp 11713 255 11788
intro 11789
gen 11790
mp 100 255 11791
intro 11792
dne 11793
intro 11794
intro 11795
gen 11796
gen 11797
gen 11798
mp 110 11709 11799
intro 11800
= 1304 0
spec 90 1 255
= 1376 0
subst 11804 8 0 255 1306
mp 11802 11803 11805
intro 11806
intro 11807
gen 11808
gen 11809
mp 95 11801 11810
intro 11811
spec 84 0 255
mp 6 11813 10972
intro 11814
gen 11815
mp 87 11812 11816
intro 11817
* 184 8
= 11819 0
* 0 21
* 8 184
= 11822 0
* 0 20
+ 11824 64
* 8 96
* 8 20
+ 11826 11827
= 11828 0
+ 70 64
+ 10776 11827
= 11831 10778
spec 66 0 255
spec 65 8 11833
refl 11830
law 11835
subst 11832 64 59 11834 11836
+ 0 11827
= 11828 11838
spec 65 20 11833
refl 11825
law 11841
subst 11839 11824 70 11840 11842
subst 11829 11830 77 11837 11843
* 8 97
+ 11826 59
= 11845 11846
spec 74 0 255
spec 73 20 11848
spec 11847 8 11849
subst 11823 11825 77 11844 11850
* 184 0
* 0 184
= 11852 11853
spec 66 21 255
spec 11854 0 11855
subst 11820 11821 77 11851 11856
gen 11857
gen 11858
gen 11859
mp 81 11818 11860
intro 11861
* 20 11314
* 20 147
+ 69 11864
= 11863 11865
imp 72 11866
all 11867
* 8 2
* 8 1
+ 59 11870
= 11869 11871
ind 72
* 20 1304
= 11874 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 11878 11879
* 20 1
= 0 11881
mul0 8
law 11883
refl 11870
law 11885
subst 11882 11870 1 11884 11886
refl 11877
law 11888
subst 11880 1 11870 11887 11889
= 0 11878
add0 59
law 11892
subst 11891 11877 59 11893 11889
subst 11876 11877 11871 11890 11894
= 11874 70
refl 11869
law 11897
subst 11896 2 0 1759 11898
subst 11875 59 11871 11895 11899
mp 11872 11873 11900
* 96 11328
= 11902 0
* 20 12
s 21
* 96 11905
= 11906 0
+ 68 20
* 96 21
+ 11909 96
= 11910 0
+ 71 20
* 96 20
+ 11913 10776
+ 11914 96
= 11915 0
+ 70 20
+ 69 11917
+ 10776 96
+ 11913 11919
+ 11913 0
= 11920 11921
* 96 9
= 0 11923
mulS 20 0
law 11925
refl 11864
law 11927
subst 11924 11864 11917 11926 11928
refl 11918
law 11930
subst 11922 11917 11864 11929 11931
+ 11914 0
+ 11913 10778
= 11933 11934
* 111 96
+ 11936 8
+ 11937 0
+ 11936 11
= 11938 11939
all 11940
spec 26 69 255
spec 11941 70 11942
spec 11935 20 11943
subst 11916 11918 11865 11932 11944
= 11910 11008
refl 11908
law 11947
subst 11946 68 71 255 11948
subst 11911 11912 11865 11945 11949
mulS 20 11
law 11951
subst 11907 11908 11865 11950 11952
* 96 0
= 11902 11954
addS 8 0
law 11956
refl 11863
law 11958
subst 11955 11314 12 11957 11959
subst 11903 11904 11865 11953 11960
intro 11961
gen 11962
mp 11868 11901 11963
gen 11964
gen 11965
mp 75 11862 11966
intro 11967
* 8 147
* 147 8
= 11969 11970
imp 65 11971
all 11972
* 0 1
= 11974 51
ind 65
= 11870 0
= 0 353
refl 51
law 11979
subst 11978 51 1 1287 11980
mul0 0
law 11982
subst 11977 1 51 11981 11983
mp 11975 11976 11984
* 20 9
= 11986 0
+ 59 8
+ 69 20
= 11989 0
+ 64 8
* 9 20
= 0 11992
spec 62 0 255
spec 61 8 11994
refl 11970
law 11996
subst 11993 11970 11991 11995 11997
= 11989 45
refl 11988
law 12000
subst 11999 59 64 255 12001
subst 11990 11991 11970 11998 12002
mulS 8 0
law 12004
subst 11987 11988 11970 12003 12005
intro 12006
gen 12007
mp 11973 11985 12008
gen 12009
mp 67 11968 12010
intro 12011
* 9 147
+ 11969 147
= 12013 12014
imp 61 12015
all 12016
* 147 1
+ 11974 1
= 12018 12019
ind 61
* 9 1
= 12022 0
+ 11870 1
= 0 12024
add0 11974
law 12026
refl 12019
law 12028
subst 12025 12019 11974 12027 12029
= 0 11870
refl 11974
law 12032
subst 12031 11974 1 11983 12033
subst 1973 11974 12019 12030 12034
mul0 147
law 12036
subst 12023 1 12019 12035 12037
mp 12020 12021 12038
* 130 9
= 12040 0
+ 58 9
* 130 8
+ 12043 130
= 12044 0
+ 60 9
+ 69 8
+ 12047 130
= 12048 0
+ 60 8
s 12050
+ 12047 20
s 12052
= 12053 0
+ 11988 0
s 12055
+ 11989 8
s 12057
= 12058 0
+ 11988 147
+ 11989 9
= 12061 11316
= 0 11986
refl 11969
law 12064
subst 12063 11969 11988 12005 12065
refl 12060
law 12067
subst 12062 11988 11969 12066 12068
= 0 12061
addS 11988 0
law 12071
subst 12070 12060 12056 12072 12068
subst 12059 12060 12014 12069 12073
= 12053 147
+ 12047 0
+ 11879 8
= 12076 12077
+ 11913 8
+ 12079 0
+ 11921 8
= 12080 12081
all 12082
spec 32 59 255
spec 12083 0 12084
spec 12078 8 12085
refl 12051
law 12087
subst 12075 12050 12055 12086 12088
subst 12054 12056 12014 12074 12089
addS 60 8
law 12091
subst 12049 12051 12014 12090 12092
= 12044 11320
refl 12042
law 12095
subst 12094 58 60 255 12096
subst 12045 12046 12014 12093 12097
mulS 9 0
law 12099
subst 12041 12042 12014 12098 12100
intro 12101
gen 12102
mp 12017 12039 12103
gen 12104
mp 63 12012 12105
intro 12106
* 54 147
= 12108 147
imp 56 12109
all 12110
* 54 1
= 12112 1
ind 56
mul0 54
law 12115
mp 12113 12114 12116
* 54 9
= 12118 0
+ 334 54
= 12120 0
s 4882
+ 334 1
s 12123
= 12124 0
s 55
s 334
= 12127 147
refl 12126
law 12129
subst 12128 55 0 255 12130
= 12124 147
add0 55
law 12133
refl 12122
law 12135
subst 12132 4882 55 12134 12136
subst 12125 12126 147 12131 12137
addS 55 1
law 12139
subst 12121 12122 147 12138 12140
mulS 54 0
law 12142
subst 12119 4332 147 12141 12143
intro 12144
gen 12145
mp 12111 12117 12146
mp 57 12107 12147
intro 12148
* 1 147
= 12150 1
imp 52 12151
all 12152
* 1 1
= 12154 1
ind 52
mul0 1
law 12157
mp 12155 12156 12158
* 1 9
= 12160 0
+ 353 1
= 12162 0
add0 51
law 12164
subst 12163 51 1 255 12165
mulS 1 0
law 12167
subst 12161 707 1 12166 12168
intro 12169
gen 12170
mp 12153 12159 12171
mp 53 12149 12172
intro 12173
= 97 28
= 96 20
imp 12175 12176
= 112 11
imp 12178 2542
all 12179
spec 43 20 255
spec 12180 8 12181
spec 12177 0 12182
= 119 0
= 11426 0
spec 17 8 10986
subst 12185 16 11 12186 255
subst 12184 45 11 12187 11469
mp 39 12183 12188
intro 12189
gen 12190
gen 12191
gen 12192
mp 50 12174 12193
intro 12194
+ 20 147
= 12196 11314
imp 12197 40
imp 41 12198
all 12199
= 1304 2
imp 12201 88
ind 41
subst 11804 2 0 1759 255
subst 183 1304 0 12204 11335
intro 12205
mp 12202 12203 12206
= 11421 12
inj 28 11
law 12209
+ 96 9
= 12211 0
subst 12212 11314 12 11957 255
= 0 12211
addS 20 0
law 12215
refl 12196
law 12217
subst 12214 12196 11421 12216 12218
subst 11424 12196 12 12213 12219
mp 12208 12210 12220
mp 39 255 12221
intro 12222
intro 12223
gen 12224
mp 12200 12207 12225
gen 12226
gen 12227
mp 44 12195 12228
intro 12229
+ 96 21
= 12231 0
+ 184 8
= 12233 0
+ 11003 0
+ 20 97
= 270 12236
spec 11596 20 11597
spec 12237 0 12238
= 12233 16
spec 11437 8 11438
refl 22
law 12242
subst 12240 21 11003 12241 12243
subst 12234 12235 34 12239 12244
= 0 12233
+ 184 0
+ 96 28
= 12247 12248
= 11732 11638
all 12250
spec 26 20 255
spec 12251 8 12252
spec 12249 0 12253
subst 12246 22 23 12254 12243
subst 12232 22 34 12245 12255
gen 12256
gen 12257
gen 12258
mp 38 12230 12259
intro 12260
+ 20 16
= 0 323
spec 12251 0 12252
spec 11595 8 12264
refl 29
law 12266
subst 12263 29 12262 12265 12267
= 12231 97
refl 23
law 12270
subst 12269 11 16 11345 12271
subst 12232 12262 29 12268 12272
subst 12234 23 29 12273 12254
gen 12274
gen 12275
gen 12276
mp 33 12261 12277
intro 12278
+ 21 147
+ 20 11314
= 12280 12281
imp 24 12282
all 12283
+ 11 1
+ 8 2
= 12285 12286
ind 24
+ 21 1
= 12289 0
= 21 28
= 0 1304
refl 2
law 12293
subst 12292 2 0 1759 12294
refl 11
law 12296
subst 12291 0 2 12295 12297
add0 11
law 12299
subst 12290 11 12286 12298 12300
mp 12287 12288 12301
+ 184 9
= 12303 0
s 22
s 12233
= 12306 0
s 23
s 12231
= 12309 0
+ 20 12
+ 96 11905
= 12312 97
= 0 11328
subst 12314 11314 12 11957 11390
refl 12311
law 12316
subst 12313 12 11314 12315 12317
= 0 12312
addS 20 11
law 12320
subst 12319 12311 12308 12321 12317
subst 12310 12311 12281 12318 12322
= 12306 147
refl 12305
law 12325
subst 12324 22 23 255 12326
subst 12307 12308 12281 12323 12327
addS 21 0
law 12329
subst 12304 12305 12281 12328 12330
intro 12331
gen 12332
mp 12284 12302 12333
gen 12334
gen 12335
mp 27 12279 12336
intro 12337
+ 147 8
= 11314 12339
imp 17 12340
all 12341
= 2 5
ind 17
= 0 1298
refl 5
law 12346
subst 12345 5 0 10972 12347
subst 11802 0 5 12348 1759
mp 12343 12344 12349
= 11905 0
s 16
+ 9 20
= 0 12353
spec 14 0 255
spec 13 8 12355
refl 12339
law 12357
subst 12354 12339 12352 12356 12358
= 11905 147
refl 12
law 12361
subst 12360 11 16 255 12362
subst 12351 12352 12339 12359 12363
subst 11329 12 12339 12364 11957
intro 12365
gen 12366
mp 12342 12350 12367
gen 12368
mp 19 12338 12369
intro 12370
+ 9 147
s 11314
= 12372 12373
imp 13 12374
all 12375
+ 147 1
= 12377 10988
ind 13
+ 9 1
= 12380 0
subst 11281 0 2 12295 11303
add0 147
law 12383
subst 12381 147 10988 12382 12384
mp 12378 12379 12385
+ 130 9
= 12387 0
s 10
s 11330
= 12390 0
s 12
s 11905
= 12393 147
refl 12392
law 12395
subst 12394 12 11314 12315 12396
= 12390 147
refl 12389
law 12399
subst 12398 10 12 255 12400
subst 12391 12392 12373 12397 12401
addS 9 0
law 12403
subst 12388 12389 12373 12402 12404
intro 12405
gen 12406
mp 12376 12386 12407
gen 12408
mp 15 12371 12409
intro 12410
+ 1 147
= 12412 147
imp 6 12413
all 12414
ind 6
mp 651 12416 1227
+ 1 9
= 12418 0
s 5
s 1298
= 12421 147
refl 12420
law 12423
subst 12422 5 0 255 12424
addS 1 0
law 12426
subst 12419 12420 147 12425 12427
intro 12428
gen 12429
mp 12415 12417 12430
mp 7 12411 12431
intro 12432
gen 1759
mp 4 12433 12434"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n2) → False)) → False) → ((n4 + (Nat.succ 0)) = n2)) → ((((∀ n6 : Nat, (((n2 + n6) = n0) → False)) → False) → (n4 = n2)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n3) → False)) → False) → ((n5 + (Nat.succ 0)) = n3)) → ((((∀ n6 : Nat, (((n3 + n6) = n1) → False)) → False) → (n5 = n3)) → False)) → False) → (((∀ n6 : Nat, (((n0 + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n2 + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n2)) → ((n4 + (Nat.succ 0)) = n2)) ∧ ((∃ n6 : Nat, ((n2 + n6) = n0)) → (n4 = n2))) → ((((∃ n6 : Nat, (((Nat.succ n1) + n6) = n3)) → ((n5 + (Nat.succ 0)) = n3)) ∧ ((∃ n6 : Nat, ((n3 + n6) = n1)) → (n5 = n3))) → ((∃ n6 : Nat, ((n0 + n6) = n1)) → ((∃ n6 : Nat, ((n2 + n6) = n3)) → (∃ n6 : Nat, ((n4 + n6) = n5)))))))))))) :=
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
