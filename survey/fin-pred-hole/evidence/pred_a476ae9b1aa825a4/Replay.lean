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
s 1
+ 0 2
v n3
= 3 4
v n2
s 6
v n0
+ 7 8
= 9 4
bot
imp 10 11
all 12
imp 13 11
+ 8 2
= 15 6
imp 14 16
+ 4 8
= 18 6
imp 19 11
all 20
imp 21 11
= 8 6
imp 22 23
imp 24 11
imp 17 25
imp 26 11
s 4
+ 28 8
v n4
= 29 30
imp 31 11
all 32
imp 33 11
imp 34 23
imp 27 35
imp 5 36
all 37
all 38
all 39
all 40"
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
= 131 96
imp 224 83
all 225
imp 226 83
+ 0 54
= 228 20
imp 227 229
= 0 20
imp 101 231
hyp
intro 233
imp 227 83
s 96
+ 236 0
= 237 8
imp 238 83
all 239
imp 240 83
imp 241 83
= 11 96
imp 243 83
all 244
imp 245 83
imp 242 246
spec 180 8 233
spec 247 20 248
+ 20 54
+ 250 111
+ 251 96
s 252
+ 253 0
= 254 252
imp 255 83
all 256
imp 257 83
+ 8 54
+ 259 96
+ 260 20
spec 143 261 233
+ 111 236
+ 263 130
+ 264 0
= 265 252
imp 266 83
all 267
imp 268 83
= 254 264
imp 270 83
all 271
imp 272 83
+ 96 54
+ 274 203
+ 275 111
s 276
+ 277 0
s 111
+ 203 279
+ 280 236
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
+ 111 54
+ 297 202
+ 298 203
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
+ 96 130
+ 313 9
s 261
spec 109 315 233
spec 312 314 316
spec 296 261 317
+ 315 1
= 319 314
spec 271 1 233
+ 253 1
= 322 0
* 54 8
* 54 20
* 54 96
s 54
+ 326 327
+ 325 328
+ 324 329
+ 51 330
= 0 264
= 264 0
* 1 8
+ 326 54
+ 325 335
+ 334 336
+ 51 337
* 1 96
+ 339 54
+ 195 340
+ 324 341
+ 51 342
+ 338 343
+ 337 342
= 345 330
+ 1 1
= 347 1
* 54 111
+ 349 54
+ 326 350
+ 195 351
* 1 111
+ 353 54
+ 339 354
+ 325 355
+ 352 356
+ 349 327
+ 326 358
+ 325 359
= 357 360
+ 51 352
+ 51 356
+ 362 363
+ 51 360
= 364 365
imp 361 366
imp 348 367
* 54 203
+ 369 54
+ 349 370
+ 339 371
* 1 203
+ 373 54
+ 353 374
+ 326 375
+ 372 376
= 377 8
+ 51 372
+ 51 376
+ 379 380
+ 51 8
= 381 382
imp 378 383
imp 348 384
all 385
= 347 20
* 54 202
+ 388 54
+ 369 389
+ 353 390
* 1 202
+ 392 54
+ 373 393
+ 349 394
+ 391 395
= 396 8
+ 51 391
+ 51 395
+ 398 399
= 400 213
imp 397 401
imp 387 402
all 403
all 404
v n7
* 54 406
+ 407 54
+ 388 408
+ 373 409
+ 410 96
= 411 8
+ 51 410
+ 51 96
+ 413 414
= 415 213
imp 412 416
imp 387 417
all 418
all 419
all 420
+ 51 111
+ 422 414
= 423 213
imp 207 424
imp 387 425
all 426
all 427
all 428
all 429
+ 1 203
= 431 20
+ 422 211
= 433 213
imp 207 434
imp 432 435
all 436
all 437
all 438
all 439
all 440
spec 222 1 233
spec 441 1 442
spec 430 337 443
spec 421 342 444
spec 405 1 445
spec 386 330 446
spec 368 0 447
spec 3 1 233
mp 348 448 449
+ 336 341
= 451 329
+ 1 54
= 453 54
+ 351 355
= 455 359
+ 51 351
+ 55 355
+ 457 458
+ 55 359
= 459 460
imp 456 461
imp 454 462
+ 371 375
= 464 8
+ 51 371
+ 55 375
+ 466 467
+ 55 8
= 468 469
imp 465 470
imp 454 471
all 472
= 453 20
+ 390 394
= 475 8
+ 51 390
+ 55 394
+ 477 478
= 479 213
imp 476 480
imp 474 481
all 482
all 483
+ 409 96
= 485 8
+ 51 409
+ 55 96
+ 487 488
= 489 213
imp 486 490
imp 474 491
all 492
all 493
all 494
+ 422 488
= 496 213
imp 207 497
imp 474 498
all 499
all 500
all 501
all 502
spec 441 54 442
spec 503 336 504
spec 495 341 505
spec 484 54 506
spec 473 329 507
spec 463 8 508
spec 6 54 233
mp 454 509 510
+ 335 340
= 512 328
+ 54 1
= 514 54
+ 350 354
= 516 358
+ 55 350
+ 51 354
+ 518 519
+ 55 358
= 520 521
imp 517 522
imp 515 523
+ 370 374
= 525 8
+ 55 370
+ 51 374
+ 527 528
= 529 469
imp 526 530
imp 515 531
all 532
= 514 20
+ 389 393
= 535 8
+ 55 389
+ 51 393
+ 537 538
= 539 213
imp 536 540
imp 534 541
all 542
all 543
+ 408 96
= 545 8
+ 55 408
+ 547 414
= 548 213
imp 546 549
imp 534 550
all 551
all 552
all 553
+ 55 111
+ 555 414
= 556 213
imp 207 557
imp 534 558
all 559
all 560
all 561
all 562
+ 54 203
= 564 20
+ 555 211
= 566 213
imp 207 567
imp 565 568
all 569
all 570
all 571
all 572
all 573
spec 222 54 233
spec 574 1 575
spec 563 335 576
spec 554 340 577
spec 544 54 578
spec 533 328 579
spec 524 20 580
spec 3 54 233
mp 515 581 582
+ 54 54
= 584 327
+ 55 54
+ 51 54
+ 586 587
+ 55 327
= 588 589
imp 585 590
imp 515 591
= 584 8
= 588 469
imp 593 594
imp 515 595
all 596
= 588 213
imp 593 598
imp 534 599
all 600
all 601
+ 54 96
= 603 8
+ 586 414
= 605 213
imp 604 606
imp 534 607
all 608
all 609
all 610
spec 563 54 576
spec 611 54 612
spec 602 54 613
spec 597 327 614
spec 592 96 615
mp 515 616 582
= 584 0
s 514
= 619 147
refl 619
law 621
subst 620 514 54 582 622
addS 54 1
law 624
subst 618 619 327 623 625
mp 585 617 626
mp 513 583 627
mp 452 511 628
mp 346 450 629
= 9 343
= 313 338
+ 334 352
= 263 633
= 130 0
+ 633 0
= 264 636
imp 635 637
imp 634 638
= 280 8
= 236 0
= 281 11
imp 641 642
imp 640 643
all 644
s 203
+ 202 646
= 647 8
+ 647 20
= 649 11
imp 183 650
imp 648 651
all 652
all 653
spec 190 313 233
spec 654 9 655
spec 645 338 656
spec 639 343 657
= 263 0
+ 326 1
+ 195 660
+ 334 661
+ 51 662
+ 325 340
+ 334 664
+ 51 665
+ 663 666
+ 662 665
= 668 337
+ 349 1
+ 339 670
+ 195 671
+ 326 354
+ 195 673
+ 672 674
= 675 352
+ 51 672
+ 51 674
+ 677 678
= 679 362
imp 676 680
imp 348 681
+ 369 1
+ 353 683
+ 339 684
+ 349 374
+ 339 686
+ 685 687
= 688 8
+ 51 685
+ 51 687
+ 690 691
= 692 382
imp 689 693
imp 348 694
all 695
+ 388 1
+ 373 697
+ 353 698
+ 369 393
+ 353 700
+ 699 701
= 702 8
+ 51 699
+ 51 701
+ 704 705
= 706 213
imp 703 707
imp 387 708
all 709
all 710
+ 407 1
+ 392 712
+ 373 713
+ 714 96
= 715 8
+ 51 714
+ 717 414
= 718 213
imp 716 719
imp 387 720
all 721
all 722
all 723
spec 430 662 443
spec 724 665 725
spec 711 1 726
spec 696 337 727
spec 682 0 728
mp 348 729 449
+ 661 664
= 731 336
+ 671 673
= 733 351
+ 51 671
+ 51 673
+ 735 736
= 737 457
imp 734 738
imp 348 739
+ 684 686
= 741 8
+ 51 684
+ 51 686
+ 743 744
= 745 382
imp 742 746
imp 348 747
all 748
+ 698 700
= 750 8
+ 51 698
+ 51 700
+ 752 753
= 754 213
imp 751 755
imp 387 756
all 757
all 758
+ 713 96
= 760 8
+ 51 713
+ 762 414
= 763 213
imp 761 764
imp 387 765
all 766
all 767
all 768
spec 430 661 443
spec 769 664 770
spec 759 1 771
spec 749 336 772
spec 740 8 773
mp 348 774 449
+ 660 340
= 776 335
+ 670 354
= 778 350
+ 51 670
+ 55 354
+ 780 781
= 782 518
imp 779 783
imp 454 784
+ 683 374
= 786 8
+ 51 683
+ 55 374
+ 788 789
= 790 469
imp 787 791
imp 454 792
all 793
+ 697 393
= 795 8
+ 51 697
+ 55 393
+ 797 798
= 799 213
imp 796 800
imp 474 801
all 802
all 803
+ 712 96
= 805 8
+ 51 712
+ 807 488
= 808 213
imp 806 809
imp 474 810
all 811
all 812
all 813
spec 503 660 504
spec 814 340 815
spec 804 54 816
spec 794 335 817
spec 785 20 818
mp 454 819 510
+ 55 1
+ 821 587
= 822 586
imp 454 823
imp 515 824
= 453 8
= 822 469
imp 826 827
imp 515 828
all 829
= 822 213
imp 826 831
imp 534 832
all 833
all 834
+ 1 96
= 836 8
+ 821 414
= 838 213
imp 837 839
imp 534 840
all 841
all 842
all 843
spec 563 1 576
spec 844 54 845
spec 835 54 846
spec 830 54 847
spec 825 96 848
mp 515 849 582
mp 454 850 510
mp 777 820 851
mp 732 775 852
mp 669 730 853
= 130 666
= 96 663
+ 334 672
= 111 857
+ 857 0
= 263 859
imp 641 860
imp 858 861
= 203 8
= 279 0
= 280 11
imp 864 865
imp 863 866
all 867
= 202 8
+ 202 20
= 870 11
imp 183 871
imp 869 872
all 873
all 874
spec 190 96 233
spec 875 130 876
spec 868 663 877
spec 862 666 878
= 0 857
= 857 0
spec 6 96 233
+ 1 662
+ 1 672
= 884 5
= 672 0
+ 1 661
+ 1 671
= 888 5
= 671 0
+ 1 660
+ 1 670
= 892 5
= 670 0
+ 96 1
add0 96
law 896
= 670 2
spec 56 96 233
refl 660
law 900
subst 898 326 96 899 901
subst 894 895 96 897 902
refl 891
law 904
subst 893 660 96 903 905
+ 0 670
= 671 907
spec 52 20 233
refl 661
law 910
subst 908 195 1 909 911
subst 890 891 836 906 912
subst 890 836 96 882 913
refl 887
law 915
subst 889 661 96 914 916
+ 0 671
= 672 918
spec 52 8 233
refl 662
law 921
subst 919 334 1 920 922
subst 886 887 836 917 923
subst 886 836 96 882 924
refl 883
law 926
subst 885 662 96 925 927
+ 0 672
= 857 929
spec 52 0 233
refl 663
law 932
subst 930 51 1 931 933
subst 881 883 836 928 934
subst 881 836 96 882 935
subst 880 663 96 936 933
mp 856 879 937
+ 54 20
= 603 0
+ 334 341
+ 51 941
+ 339 1
+ 325 943
+ 334 944
+ 51 945
+ 942 946
+ 941 945
= 948 665
+ 195 355
+ 353 1
+ 326 951
+ 195 952
+ 950 953
= 954 674
+ 51 950
+ 51 953
+ 956 957
= 958 678
imp 955 959
imp 348 960
+ 339 375
+ 373 1
+ 349 963
+ 339 964
+ 962 965
= 966 8
+ 51 962
+ 51 965
+ 968 969
= 970 382
imp 967 971
imp 348 972
all 973
+ 353 394
+ 392 1
+ 369 976
+ 353 977
+ 975 978
= 979 8
+ 51 975
+ 51 978
+ 981 982
= 983 213
imp 980 984
imp 387 985
all 986
all 987
* 1 406
+ 989 54
+ 392 990
+ 373 991
+ 992 96
= 993 8
+ 51 992
+ 995 414
= 996 213
imp 994 997
imp 387 998
all 999
all 1000
all 1001
spec 430 941 443
spec 1002 945 1003
spec 988 1 1004
spec 974 665 1005
spec 961 0 1006
mp 348 1007 449
+ 341 944
= 1009 664
+ 355 952
= 1011 673
+ 51 355
+ 51 952
+ 1013 1014
= 1015 736
imp 1012 1016
imp 348 1017
+ 375 964
= 1019 8
+ 51 375
+ 51 964
+ 1021 1022
= 1023 382
imp 1020 1024
imp 348 1025
all 1026
+ 394 977
= 1028 8
+ 51 394
+ 51 977
+ 1030 1031
= 1032 213
imp 1029 1033
imp 387 1034
all 1035
all 1036
+ 991 96
= 1038 8
+ 51 991
+ 1040 414
= 1041 213
imp 1039 1042
imp 387 1043
all 1044
all 1045
all 1046
spec 430 341 443
spec 1047 944 1048
spec 1037 1 1049
spec 1027 664 1050
spec 1018 8 1051
mp 348 1052 449
+ 340 943
= 1054 340
+ 354 951
= 1056 354
+ 55 951
+ 519 1058
= 1059 781
imp 1057 1060
imp 454 1061
+ 374 963
= 1063 8
+ 55 963
+ 528 1065
= 1066 469
imp 1064 1067
imp 454 1068
all 1069
+ 393 976
= 1071 8
+ 55 976
+ 538 1073
= 1074 213
imp 1072 1075
imp 474 1076
all 1077
all 1078
+ 990 96
= 1080 8
+ 51 990
+ 1082 488
= 1083 213
imp 1081 1084
imp 474 1085
all 1086
all 1087
all 1088
spec 503 340 504
spec 1089 943 1090
spec 1079 54 1091
spec 1070 340 1092
spec 1062 20 1093
mp 454 1094 510
+ 51 1
+ 587 1096
= 1097 587
imp 515 1098
imp 348 1099
= 514 8
= 1097 382
imp 1101 1102
imp 348 1103
all 1104
= 1097 213
imp 1101 1106
imp 387 1107
all 1108
all 1109
+ 587 414
= 1111 213
imp 604 1112
imp 387 1113
all 1114
all 1115
all 1116
spec 430 54 443
spec 1117 1 1118
spec 1110 1 1119
spec 1105 54 1120
spec 1100 96 1121
mp 348 1122 449
mp 515 1123 582
mp 1055 1095 1124
mp 1010 1053 1125
mp 949 1008 1126
= 20 946
= 54 942
+ 334 950
= 54 1130
= 96 0
+ 1130 0
= 603 1133
imp 1132 1134
imp 1131 1135
= 54 8
= 111 0
+ 54 111
= 1139 11
imp 1138 1140
imp 1137 1141
all 1142
= 939 11
imp 183 1144
imp 1137 1145
all 1146
all 1147
spec 190 54 233
spec 1148 20 1149
spec 1143 942 1150
spec 1136 946 1151
= 54 941
= 54 0
+ 334 0
= 54 1155
imp 1154 1156
spec 200 0 233
spec 199 54 1158
spec 1157 941 1159
= 54 341
= 54 196
imp 1154 1162
+ 339 0
= 8 1164
imp 88 1165
all 1166
spec 200 8 233
spec 1167 54 1168
spec 1163 341 1169
= 54 340
= 54 1164
imp 1154 1172
+ 353 0
= 8 1174
imp 88 1175
all 1176
spec 200 20 233
spec 1177 54 1178
spec 1173 340 1179
= 54 54
= 54 1174
imp 1154 1182
+ 373 0
= 8 1184
imp 88 1185
all 1186
spec 200 96 233
spec 1187 54 1188
spec 1183 54 1189
refl 54
law 1191
mp 1181 1190 1192
mp 1171 1180 1193
mp 1161 1170 1194
mp 1153 1160 1195
mp 1129 1152 1196
+ 334 953
= 0 1198
= 1198 0
+ 1 20
spec 6 20 233
+ 1 945
+ 1 953
= 1204 5
= 953 0
+ 1 944
+ 1 952
= 1208 5
= 952 0
+ 20 1
add0 20
law 1212
+ 20 943
+ 96 951
= 1215 97
= 951 0
add0 1
law 1218
= 951 2
spec 52 96 233
refl 943
law 1222
subst 1220 339 1 1221 1223
subst 1217 347 1 1219 1224
refl 1214
law 1226
subst 1216 943 1 1225 1227
+ 0 951
= 952 1229
spec 56 20 233
refl 944
law 1232
subst 1230 325 20 1231 1233
subst 1210 1214 1211 1228 1234
subst 1210 1211 20 1213 1235
refl 1207
law 1237
subst 1209 944 20 1236 1238
+ 0 952
= 953 1240
refl 945
law 1242
subst 1241 334 1 920 1243
subst 1206 1207 1201 1239 1244
subst 1206 1201 20 1202 1245
refl 1203
law 1247
subst 1205 945 20 1246 1248
+ 0 953
= 1198 1250
refl 946
law 1252
subst 1251 51 1 931 1253
subst 1200 1203 1201 1249 1254
subst 1200 1201 20 1202 1255
subst 1199 946 20 1256 1253
mp 1128 1197 1257
subst 940 947 666 1127 1258
spec 193 20 233
subst 641 939 666 1259 1260
mp 855 938 1261
subst 659 667 338 854 1262
mp 632 658 1263
+ 54 8
= 939 0
+ 195 943
+ 324 1267
+ 51 1268
+ 942 1269
+ 941 1268
= 1271 342
+ 339 951
+ 325 1273
+ 950 1274
= 1275 356
+ 51 1274
+ 956 1277
= 1278 363
imp 1276 1279
imp 348 1280
+ 353 963
+ 326 1282
+ 962 1283
= 1284 8
+ 51 1283
+ 968 1286
= 1287 382
imp 1285 1288
imp 348 1289
all 1290
+ 373 976
+ 349 1292
+ 975 1293
= 1294 8
+ 51 1293
+ 981 1296
= 1297 213
imp 1295 1298
imp 387 1299
all 1300
all 1301
spec 1002 1268 1003
spec 1302 1 1303
spec 1291 342 1304
spec 1281 0 1305
mp 348 1306 449
+ 341 1267
= 1308 341
+ 355 1273
= 1310 355
+ 55 1273
+ 1013 1312
= 1313 458
imp 1311 1314
imp 454 1315
+ 375 1282
= 1317 8
+ 55 1282
+ 1021 1319
= 1320 469
imp 1318 1321
imp 454 1322
all 1323
+ 394 1292
= 1325 8
+ 55 1292
+ 1030 1327
= 1328 213
imp 1326 1329
imp 474 1330
all 1331
all 1332
+ 1040 488
= 1334 213
imp 1039 1335
imp 474 1336
all 1337
all 1338
all 1339
spec 503 341 504
spec 1340 1267 1341
spec 1333 54 1342
spec 1324 341 1343
spec 1316 8 1344
mp 454 1345 510
+ 51 951
+ 519 1347
= 1348 519
imp 1057 1349
imp 348 1350
+ 51 963
+ 528 1352
= 1353 382
imp 1064 1354
imp 348 1355
all 1356
+ 51 976
+ 538 1358
= 1359 213
imp 1072 1360
imp 387 1361
all 1362
all 1363
+ 1082 414
= 1365 213
imp 1081 1366
imp 387 1367
all 1368
all 1369
all 1370
spec 430 340 443
spec 1371 943 1372
spec 1364 1 1373
spec 1357 340 1374
spec 1351 20 1375
mp 348 1376 449
mp 1055 1377 1124
mp 1309 1346 1378
mp 1272 1307 1379
= 8 1269
= 939 1133
imp 183 1382
imp 1131 1383
= 603 11
imp 1132 1385
imp 1137 1386
all 1387
spec 1148 8 1149
spec 1388 942 1389
spec 1384 1269 1390
mp 1129 1391 1196
+ 334 1274
= 0 1393
= 1393 0
+ 1 8
spec 6 8 233
+ 1 1268
+ 1 1274
= 1399 5
= 1274 0
+ 8 1
add0 8
law 1403
+ 8 1267
+ 20 1273
= 1406 28
= 1273 0
+ 1 943
+ 1 951
= 1410 5
refl 1409
law 1412
subst 1411 943 1 1225 1413
= 1273 1229
refl 1267
law 1416
subst 1415 195 1 909 1417
subst 1408 1409 347 1414 1418
subst 1408 347 1 1219 1419
refl 1405
law 1421
subst 1407 1267 1 1420 1422
+ 0 1273
= 1274 1424
spec 56 8 233
refl 1268
law 1427
subst 1425 324 8 1426 1428
subst 1401 1405 1402 1423 1429
subst 1401 1402 8 1404 1430
refl 1398
law 1432
subst 1400 1268 8 1431 1433
+ 0 1274
= 1393 1435
refl 1269
law 1437
subst 1436 51 1 931 1438
subst 1395 1398 1396 1434 1439
subst 1395 1396 8 1397 1440
subst 1394 1269 8 1441 1438
mp 1381 1392 1442
subst 1266 1270 343 1380 1443
spec 193 8 233
subst 635 1265 343 1444 1445
mp 631 1264 1446
subst 333 344 331 630 1447
refl 314
law 1449
subst 332 314 331 1448 1450
+ 334 1267
+ 51 1452
+ 331 1453
+ 330 1452
= 1455 330
+ 195 1273
+ 360 1457
= 1458 360
+ 51 1457
+ 365 1460
= 1461 365
imp 1459 1462
imp 348 1463
+ 369 327
+ 349 1465
+ 326 1466
+ 339 1282
+ 1467 1468
= 1469 8
+ 51 1467
+ 51 1468
+ 1471 1472
= 1473 382
imp 1470 1474
imp 348 1475
all 1476
+ 388 327
+ 369 1478
+ 349 1479
+ 353 1292
+ 1480 1481
= 1482 8
+ 51 1480
+ 51 1481
+ 1484 1485
= 1486 213
imp 1483 1487
imp 387 1488
all 1489
all 1490
+ 407 327
+ 388 1492
+ 369 1493
+ 1494 96
= 1495 8
+ 51 1494
+ 1497 414
= 1498 213
imp 1496 1499
imp 387 1500
all 1501
all 1502
all 1503
spec 430 330 443
spec 1504 1452 1505
spec 1491 1 1506
spec 1477 330 1507
spec 1464 0 1508
mp 348 1509 449
+ 329 1267
= 1511 329
+ 359 1273
= 1513 359
+ 51 1273
+ 460 1515
= 1516 460
imp 1514 1517
imp 515 1518
+ 1466 1282
= 1520 8
+ 55 1466
+ 51 1282
+ 1522 1523
= 1524 469
imp 1521 1525
imp 515 1526
all 1527
+ 1479 1292
= 1529 8
+ 55 1479
+ 51 1292
+ 1531 1532
= 1533 213
imp 1530 1534
imp 534 1535
all 1536
all 1537
+ 1493 96
= 1539 8
+ 55 1493
+ 1541 414
= 1542 213
imp 1540 1543
imp 534 1544
all 1545
all 1546
all 1547
spec 563 329 576
spec 1548 1267 1549
spec 1538 54 1550
spec 1528 329 1551
spec 1519 8 1552
mp 515 1553 582
+ 328 943
= 1555 328
+ 358 951
= 1557 358
+ 521 1347
= 1559 521
imp 1558 1560
imp 515 1561
+ 1465 963
= 1563 8
+ 55 1465
+ 1565 1352
= 1566 469
imp 1564 1567
imp 515 1568
all 1569
+ 1478 976
= 1571 8
+ 55 1478
+ 1573 1358
= 1574 213
imp 1572 1575
imp 534 1576
all 1577
all 1578
+ 1492 96
= 1580 8
+ 55 1492
+ 1582 414
= 1583 213
imp 1581 1584
imp 534 1585
all 1586
all 1587
all 1588
spec 563 328 576
spec 1589 943 1590
spec 1579 54 1591
spec 1570 328 1592
spec 1562 20 1593
mp 515 1594 582
+ 327 1
= 1596 327
+ 589 1096
= 1598 589
imp 1597 1599
imp 515 1600
= 1596 8
= 1598 469
imp 1602 1603
imp 515 1604
all 1605
= 1598 213
imp 1602 1607
imp 534 1608
all 1609
all 1610
+ 327 96
= 1612 8
+ 589 414
= 1614 213
imp 1613 1615
imp 534 1616
all 1617
all 1618
all 1619
spec 563 327 576
spec 1620 1 1621
spec 1611 54 1622
spec 1606 327 1623
spec 1601 96 1624
mp 515 1625 582
spec 3 327 233
mp 1597 1626 1627
mp 1556 1595 1628
mp 1512 1554 1629
mp 1456 1510 1630
= 1 1453
= 315 331
+ 334 360
= 253 1634
= 1 0
+ 1634 0
= 322 1637
imp 1636 1638
imp 1635 1639
= 277 8
+ 277 1
= 1642 11
imp 1636 1643
imp 1641 1644
all 1645
= 300 8
+ 300 20
= 1648 11
imp 183 1649
imp 1647 1650
all 1651
all 1652
spec 190 315 233
spec 1653 1 1654
spec 1646 331 1655
spec 1640 1453 1656
= 253 0
+ 54 261
+ 54 252
= 1660 0
+ 324 336
+ 51 1662
+ 942 1663
+ 941 1662
= 1665 330
+ 325 351
+ 950 1667
= 1668 360
+ 51 1667
+ 956 1670
= 1671 365
imp 1669 1672
imp 348 1673
+ 326 371
+ 962 1675
= 1676 8
+ 51 1675
+ 968 1678
= 1679 382
imp 1677 1680
imp 348 1681
all 1682
+ 349 390
+ 975 1684
= 1685 8
+ 51 1684
+ 981 1687
= 1688 213
imp 1686 1689
imp 387 1690
all 1691
all 1692
spec 1002 1662 1003
spec 1693 1 1694
spec 1683 330 1695
spec 1674 0 1696
mp 348 1697 449
+ 341 336
= 1699 329
+ 355 351
= 1701 359
+ 55 351
+ 1013 1703
= 1704 460
imp 1702 1705
imp 454 1706
+ 375 371
= 1708 8
+ 55 371
+ 1021 1710
= 1711 469
imp 1709 1712
imp 454 1713
all 1714
+ 394 390
= 1716 8
+ 55 390
+ 1030 1718
= 1719 213
imp 1717 1720
imp 474 1721
all 1722
all 1723
spec 1340 336 1341
spec 1724 54 1725
spec 1715 329 1726
spec 1707 8 1727
mp 454 1728 510
+ 340 335
= 1730 328
+ 354 350
= 1732 358
+ 519 518
= 1734 521
imp 1733 1735
imp 454 1736
+ 374 370
= 1738 8
+ 528 527
= 1740 469
imp 1739 1741
imp 454 1742
all 1743
+ 393 389
= 1745 8
+ 538 537
= 1747 213
imp 1746 1748
imp 474 1749
all 1750
all 1751
spec 1089 335 1090
spec 1752 54 1753
spec 1744 328 1754
spec 1737 20 1755
mp 454 1756 510
+ 587 586
= 1758 589
imp 585 1759
imp 454 1760
= 1758 469
imp 593 1762
imp 454 1763
all 1764
= 1758 213
imp 593 1766
imp 474 1767
all 1768
all 1769
+ 587 488
= 1771 213
imp 604 1772
imp 474 1773
all 1774
all 1775
all 1776
spec 503 54 504
spec 1777 54 1778
spec 1770 54 1779
spec 1765 327 1780
spec 1761 96 1781
mp 454 1782 510
mp 585 1783 626
mp 1731 1757 1784
mp 1700 1729 1785
mp 1666 1698 1786
= 261 1663
= 252 0
= 1660 1133
imp 1789 1790
imp 1131 1791
= 276 0
+ 54 276
= 1794 11
imp 1793 1795
imp 1137 1796
all 1797
spec 1148 261 1149
spec 1798 942 1799
spec 1792 1663 1800
mp 1129 1801 1196
+ 195 335
+ 324 1803
+ 51 1804
+ 1805 946
+ 1804 945
= 1807 1662
+ 339 350
+ 325 1809
+ 1810 953
= 1811 1667
+ 51 1810
+ 1813 957
= 1814 1670
imp 1812 1815
imp 348 1816
+ 353 370
+ 326 1818
+ 1819 965
= 1820 8
+ 51 1819
+ 1822 969
= 1823 382
imp 1821 1824
imp 348 1825
all 1826
+ 373 389
+ 349 1828
+ 1829 978
= 1830 8
+ 51 1829
+ 1832 982
= 1833 213
imp 1831 1834
imp 387 1835
all 1836
all 1837
+ 392 408
+ 369 1839
+ 1840 96
= 1841 8
+ 51 1840
+ 1843 414
= 1844 213
imp 1842 1845
imp 387 1846
all 1847
all 1848
all 1849
spec 430 1804 443
spec 1850 945 1851
spec 1838 1 1852
spec 1827 1662 1853
spec 1817 0 1854
mp 348 1855 449
+ 1803 944
= 1857 336
+ 1809 952
= 1859 351
+ 55 1809
+ 1861 1014
= 1862 1703
imp 1860 1863
imp 515 1864
+ 1818 964
= 1866 8
+ 55 1818
+ 1868 1022
= 1869 469
imp 1867 1870
imp 515 1871
all 1872
+ 1828 977
= 1874 8
+ 55 1828
+ 1876 1031
= 1877 213
imp 1875 1878
imp 534 1879
all 1880
all 1881
+ 1839 96
= 1883 8
+ 55 1839
+ 1885 414
= 1886 213
imp 1884 1887
imp 534 1888
all 1889
all 1890
all 1891
spec 563 1803 576
spec 1892 944 1893
spec 1882 54 1894
spec 1873 336 1895
spec 1865 8 1896
mp 515 1897 582
+ 335 943
= 1899 335
+ 350 951
= 1901 350
+ 51 350
+ 1903 1058
= 1904 518
imp 1902 1905
imp 454 1906
+ 370 963
= 1908 8
+ 51 370
+ 1910 1065
= 1911 469
imp 1909 1912
imp 454 1913
all 1914
+ 389 976
= 1916 8
+ 51 389
+ 1918 1073
= 1919 213
imp 1917 1920
imp 474 1921
all 1922
all 1923
+ 51 408
+ 1925 488
= 1926 213
imp 546 1927
imp 474 1928
all 1929
all 1930
all 1931
spec 503 335 504
spec 1932 943 1933
spec 1924 54 1934
spec 1915 335 1935
spec 1907 20 1936
mp 454 1937 510
+ 586 1096
= 1939 586
imp 515 1940
imp 515 1941
= 1939 469
imp 1101 1943
imp 515 1944
all 1945
= 1939 213
imp 1101 1947
imp 534 1948
all 1949
all 1950
spec 611 1 612
spec 1951 54 1952
spec 1946 54 1953
spec 1942 96 1954
mp 515 1955 582
mp 515 1956 582
mp 1900 1938 1957
mp 1858 1898 1958
mp 1808 1856 1959
= 260 1805
+ 334 1810
= 251 1962
+ 1962 0
= 252 1964
imp 1132 1965
imp 1963 1966
= 275 8
= 276 11
imp 1138 1969
imp 1968 1970
all 1971
= 298 8
+ 298 20
= 1974 11
imp 183 1975
imp 1973 1976
all 1977
all 1978
spec 190 260 233
spec 1979 20 1980
spec 1972 1805 1981
spec 1967 946 1982
= 251 0
+ 343 663
+ 342 662
= 1986 1804
+ 356 672
= 1988 1810
+ 363 677
= 1990 1813
imp 1989 1991
imp 348 1992
+ 376 685
= 1994 8
+ 380 690
= 1996 382
imp 1995 1997
imp 348 1998
all 1999
+ 395 699
= 2001 8
+ 399 704
= 2003 213
imp 2002 2004
imp 387 2005
all 2006
all 2007
+ 369 991
+ 2009 96
= 2010 8
+ 51 2009
+ 2012 414
= 2013 213
imp 2011 2014
imp 387 2015
all 2016
all 2017
all 2018
spec 430 342 443
spec 2019 662 2020
spec 2008 1 2021
spec 2000 1804 2022
spec 1993 0 2023
mp 348 2024 449
+ 341 661
= 2026 1803
+ 355 671
= 2028 1809
+ 458 735
= 2030 1861
imp 2029 2031
imp 515 2032
+ 375 684
= 2034 8
+ 467 743
= 2036 469
imp 2035 2037
imp 515 2038
all 2039
+ 394 698
= 2041 8
+ 478 752
= 2043 213
imp 2042 2044
imp 534 2045
all 2046
all 2047
+ 55 991
+ 2049 414
= 2050 213
imp 1039 2051
imp 534 2052
all 2053
all 2054
all 2055
spec 563 341 576
spec 2056 661 2057
spec 2048 54 2058
spec 2040 1803 2059
spec 2033 8 2060
mp 515 2061 582
+ 340 660
= 2063 335
+ 354 670
= 2065 350
+ 519 780
= 2067 1903
imp 2066 2068
imp 348 2069
+ 374 683
= 2071 8
+ 528 788
= 2073 382
imp 2072 2074
imp 348 2075
all 2076
+ 393 697
= 2078 8
+ 538 797
= 2080 213
imp 2079 2081
imp 387 2082
all 2083
all 2084
spec 1371 660 1372
spec 2085 1 2086
spec 2077 335 2087
spec 2070 20 2088
mp 348 2089 449
+ 587 821
= 2091 586
imp 515 2092
imp 454 2093
= 2091 469
imp 1101 2095
imp 454 2096
all 2097
= 2091 213
imp 1101 2099
imp 474 2100
all 2101
all 2102
spec 1777 1 1778
spec 2103 54 2104
spec 2098 54 2105
spec 2094 96 2106
mp 454 2107 510
mp 515 2108 582
mp 2064 2090 2109
mp 2027 2062 2110
mp 1987 2025 2111
= 259 343
+ 334 356
= 250 2114
+ 2114 0
= 251 2116
imp 1138 2117
imp 2115 2118
= 274 8
= 203 0
= 275 11
imp 2121 2122
imp 2120 2123
all 2124
= 297 8
+ 297 20
= 2127 11
imp 183 2128
imp 2126 2129
all 2130
all 2131
spec 190 259 233
spec 2132 96 2133
spec 2125 343 2134
spec 2119 663 2135
= 250 0
+ 1269 942
+ 1268 941
= 2139 342
+ 1274 950
= 2141 356
+ 1277 956
= 2143 363
imp 2142 2144
imp 348 2145
+ 1283 962
= 2147 8
+ 1286 968
= 2149 382
imp 2148 2150
imp 348 2151
all 2152
+ 1293 975
= 2154 8
+ 1296 981
= 2156 213
imp 2155 2157
imp 387 2158
all 2159
all 2160
+ 989 1
+ 392 2162
+ 369 2163
+ 2164 96
= 2165 8
+ 51 2164
+ 2167 414
= 2168 213
imp 2166 2169
imp 387 2170
all 2171
all 2172
all 2173
spec 430 1268 443
spec 2174 941 2175
spec 2161 1 2176
spec 2153 342 2177
spec 2146 0 2178
mp 348 2179 449
+ 1267 341
= 2181 341
+ 1273 355
= 2183 355
+ 1312 1013
= 2185 458
imp 2184 2186
imp 515 2187
+ 1282 375
= 2189 8
+ 1319 1021
= 2191 469
imp 2190 2192
imp 515 2193
all 2194
+ 1292 394
= 2196 8
+ 1327 1030
= 2198 213
imp 2197 2199
imp 534 2200
all 2201
all 2202
+ 2163 96
= 2204 8
+ 55 2163
+ 2206 414
= 2207 213
imp 2205 2208
imp 534 2209
all 2210
all 2211
all 2212
spec 563 1267 576
spec 2213 341 2214
spec 2203 54 2215
spec 2195 341 2216
spec 2188 8 2217
mp 515 2218 582
+ 943 340
= 2220 340
+ 951 354
= 2222 354
+ 1347 519
= 2224 519
imp 2223 2225
imp 348 2226
+ 963 374
= 2228 8
+ 1352 528
= 2230 382
imp 2229 2231
imp 348 2232
all 2233
+ 976 393
= 2235 8
+ 1358 538
= 2237 213
imp 2236 2238
imp 387 2239
all 2240
all 2241
+ 2162 96
= 2243 8
+ 51 2162
+ 2245 414
= 2246 213
imp 2244 2247
imp 387 2248
all 2249
all 2250
all 2251
spec 430 943 443
spec 2252 340 2253
spec 2242 1 2254
spec 2234 340 2255
spec 2227 20 2256
mp 348 2257 449
+ 1096 587
= 2259 587
imp 454 2260
imp 348 2261
= 2259 382
imp 826 2263
imp 348 2264
all 2265
= 2259 213
imp 826 2267
imp 387 2268
all 2269
all 2270
+ 1096 414
= 2272 213
imp 837 2273
imp 387 2274
all 2275
all 2276
all 2277
spec 430 1 443
spec 2278 54 2279
spec 2271 1 2280
spec 2266 54 2281
spec 2262 96 2282
mp 348 2283 449
mp 454 2284 510
mp 2221 2258 2285
mp 2182 2219 2286
mp 2140 2180 2287
= 20 1393
+ 1393 0
= 250 2290
imp 1154 2291
imp 2289 2292
= 274 11
imp 1154 2294
imp 182 2295
all 2296
= 111 8
= 117 11
imp 183 2299
imp 2298 2300
all 2301
all 2302
spec 190 8 233
spec 2303 54 2304
spec 2297 1269 2305
spec 2293 942 2306
mp 1381 2307 1442
mp 1129 2308 1196
subst 2137 2138 343 2288 2309
mp 2113 2136 2310
mp 856 2311 937
subst 1984 1985 1805 2112 2312
mp 1961 1983 2313
mp 1128 2314 1257
subst 1789 1806 1663 1960 2315
mp 1788 1802 2316
subst 1661 1664 331 1787 2317
spec 193 261 233
subst 1658 1659 331 2318 2319
mp 1633 1657 2320
= 1 1452
= 1 1155
imp 1636 2323
spec 199 1 1158
spec 2324 1452 2325
= 1 1267
= 1 196
imp 1636 2328
spec 1167 1 1168
spec 2329 1267 2330
= 1 943
= 1 1164
imp 1636 2333
spec 1177 1 1178
spec 2334 943 2335
= 1 1
= 1 1174
imp 1636 2338
spec 1187 1 1188
spec 2339 1 2340
refl 1
law 2342
mp 2337 2341 2343
mp 2332 2336 2344
mp 2327 2331 2345
mp 2322 2326 2346
mp 1632 2321 2347
subst 323 1454 331 1631 2348
subst 323 331 314 1451 2349
mp 320 321 2350
intro 2351
mp 273 318 2352
+ 263 0
= 2354 251
imp 2355 83
all 2356
imp 2357 83
+ 280 0
= 2359 275
imp 2360 83
all 2361
imp 2362 83
+ 275 8
= 286 2364
imp 2365 83
all 2366
imp 2367 83
imp 241 2368
imp 2363 2369
+ 647 0
= 2371 298
imp 2372 83
all 2373
imp 2374 83
+ 649 0
+ 298 8
= 2376 2377
imp 2378 83
all 2379
imp 2380 83
imp 92 2381
imp 2375 2382
all 2383
s 202
+ 406 2385
+ 2386 0
= 2387 96
imp 2388 83
all 2389
imp 2390 83
+ 2386 20
+ 2392 0
= 2393 119
imp 2394 83
all 2395
imp 2396 83
imp 92 2397
imp 2391 2398
all 2399
all 2400
spec 128 313 233
spec 2401 260 2402
spec 2384 9 2403
spec 2370 20 2404
= 237 111
imp 2406 83
all 2407
imp 2408 83
= 112 250
imp 2410 83
all 2411
imp 2412 83
+ 203 0
= 2414 274
imp 2415 83
all 2416
imp 2417 83
+ 279 0
= 2419 8
imp 2420 83
all 2421
imp 2422 83
+ 274 8
= 2359 2424
imp 2425 83
all 2426
imp 2427 83
imp 2423 2428
imp 2418 2429
+ 202 0
= 2431 297
imp 2432 83
all 2433
imp 2434 83
+ 870 0
+ 297 8
= 2436 2437
imp 2438 83
all 2439
imp 2440 83
imp 92 2441
imp 2435 2442
all 2443
+ 406 0
= 2445 96
imp 2446 83
all 2447
imp 2448 83
+ 406 20
+ 2450 0
= 2451 119
imp 2452 83
all 2453
imp 2454 83
imp 92 2455
imp 2449 2456
all 2457
all 2458
spec 128 96 233
spec 2459 259 2460
spec 2444 130 2461
spec 2430 96 2462
= 96 259
= 2414 8
imp 2465 83
all 2466
imp 2467 83
imp 1138 2468
spec 94 96 233
spec 2469 259 2470
= 0 250
refl 259
law 2473
subst 2472 259 96 233 2474
mp 2464 2471 2475
mp 2413 2463 2476
mp 2409 2477 233
mp 2358 2405 2478
mp 227 2479 233
mp 269 2353 2480
mp 258 262 2481
intro 2482
mp 235 249 2483
mp 101 233 2484
mp 231 234 2485
intro 2486
imp 232 83
imp 230 2488
mp 232 233 233
intro 2490
intro 2491
mp 2489 233 2492
intro 2493
dne 2494
mp 232 2487 2495
intro 2496
mp 230 233 233
intro 2498
intro 2499
mp 2489 233 2500
intro 2501
dne 2502
mp 230 2497 2503
intro 2504
intro 2505
intro 2506
gen 2507
gen 2508
gen 2509
gen 2510
intro 2511
* 406 8
+ 2513 203
* 202 8
+ 2515 111
+ 2514 2516
= 2517 0
* 204 0
+ 2519 206
+ 406 202
* 2521 8
+ 203 111
+ 2522 2523
= 2524 0
+ 70 206
* 96 8
+ 2527 2523
+ 2527 0
= 2528 2529
refl 2526
law 2531
subst 2530 206 8 233 2532
+ 64 2523
= 2524 2534
refl 2520
law 2536
subst 2535 204 20 233 2537
subst 2525 2526 213 2533 2538
* 0 203
* 0 202
+ 96 111
+ 2541 2542
+ 2540 2543
= 0 2524
+ 2540 2541
+ 2546 2542
* 8 202
* 8 406
+ 2548 2549
+ 2550 0
+ 2549 0
+ 2548 2552
= 2551 2553
* 20 406
+ 2555 8
+ 2556 0
+ 2555 11
= 2557 2558
all 2559
spec 26 2540 233
spec 2560 2541 2561
spec 2554 2542 2562
+ 2546 206
+ 2550 2523
= 2565 2551
+ 0 203
= 2414 2567
spec 18 111 233
spec 2568 96 2569
refl 2564
law 2571
subst 2566 206 2542 2570 2572
+ 0 2523
= 2524 2574
= 2522 0
+ 203 202
* 2577 0
+ 202 406
* 2579 8
= 2580 0
+ 210 208
+ 2515 2513
= 2583 0
+ 2540 208
+ 2548 2513
+ 2548 0
= 2586 2587
* 406 0
* 0 406
= 2589 2590
spec 66 202 233
spec 2591 0 2592
refl 2585
law 2594
subst 2588 208 2541 2593 2595
+ 0 2513
= 2583 2597
= 208 2541
spec 66 203 233
spec 2599 0 2600
refl 2582
law 2602
subst 2598 210 2540 2601 2603
subst 2584 2585 2546 2596 2604
* 2579 0
+ 208 2589
= 2606 2607
+ 406 8
* 2609 0
+ 2589 59
= 2610 2611
all 2612
spec 80 203 233
spec 2613 202 2614
spec 2608 0 2615
subst 2581 2582 2546 2605 2616
= 2522 64
+ 0 406
= 2445 2619
spec 18 202 233
spec 2620 203 2621
refl 2519
law 2623
subst 2618 204 2577 2622 2624
subst 2576 2578 2546 2617 2625
subst 2575 2519 2546 2626 2537
subst 2525 2564 2547 2573 2627
subst 2525 2547 2544 2563 2628
subst 2545 2520 2544 2629 2537
+ 2541 111
+ 2540 96
+ 2631 2632
+ 2549 203
+ 2548 111
+ 2634 2635
= 2636 0
+ 2540 2542
+ 2541 2638
+ 2549 2587
= 2640 2553
v n8
* 20 2642
+ 2643 11
+ 2643 0
+ 8 2645
= 2644 2646
all 2647
spec 37 2541 233
spec 2648 2540 2649
spec 2641 2542 2650
+ 111 2632
+ 2541 2652
+ 203 2635
+ 2549 2654
= 2655 2552
= 2654 0
+ 2540 206
+ 2548 2523
= 2659 2587
refl 2658
law 2661
subst 2660 206 2542 2570 2662
+ 203 2587
+ 2548 2414
= 2664 2665
+ 202 11
+ 8 2431
= 2667 2668
all 2669
spec 37 111 233
spec 2670 2540 2671
spec 2666 96 2672
subst 2657 2658 2638 2663 2673
refl 2653
law 2675
subst 2656 2652 2638 2674 2676
+ 2634 0
+ 2549 2414
= 2678 2679
+ 2643 8
+ 2681 0
= 2682 2644
all 2683
spec 26 2541 233
spec 2684 111 2685
spec 2680 2632 2686
subst 2637 2653 2639 2677 2687
subst 2637 2639 2544 2651 2688
+ 2631 211
+ 2634 2516
= 2691 2678
+ 0 111
= 2516 2693
refl 211
law 2695
subst 2694 210 2540 2601 2696
refl 2690
law 2698
subst 2692 211 2632 2697 2699
+ 0 2516
= 2517 2701
= 2514 2567
refl 209
law 2704
subst 2703 208 2541 2593 2705
refl 212
law 2707
subst 2702 209 2631 2706 2708
subst 2518 2690 2633 2700 2709
subst 2518 2633 2544 2689 2710
subst 2518 2544 2520 2630 2711
subst 2518 2520 213 2539 2712
intro 2713
intro 2714
gen 2715
gen 2716
gen 2717
gen 2718
gen 2719
gen 2720
gen 2721
mp 223 2512 2722
intro 2723
+ 339 8
= 0 2725
= 2725 0
spec 6 0 233
= 2725 16
refl 196
law 2730
subst 2729 195 1 909 2731
subst 2727 5 0 2728 2732
subst 2726 196 0 2733 2731
subst 183 0 196 2734 233
intro 2735
gen 2736
gen 2737
gen 2738
mp 201 2724 2739
intro 2740
= 9 0
spec 18 0 233
spec 17 54 2743
= 0 259
= 259 0
s 2
s 1402
= 2748 147
add0 0
law 2750
refl 2747
law 2752
subst 2749 2 0 2751 2753
addS 0 1
law 2755
subst 2746 2747 147 2754 2756
refl 228
law 2758
subst 2745 228 147 2757 2759
subst 2742 228 192 2744 2760
gen 2761
mp 194 2741 2762
intro 2763
= 206 0
+ 8 20
+ 20 96
= 2767 28
refl 2766
law 2769
subst 2768 20 0 233 2770
+ 0 96
= 206 2772
refl 184
law 2774
subst 2773 96 8 233 2775
subst 2765 2766 11 2771 2776
intro 2777
intro 2778
gen 2779
gen 2780
gen 2781
gen 2782
mp 191 2764 2783
intro 2784
imp 158 83
spec 176 0 233
spec 175 8 2787
mp 2786 2788 233
mp 166 233 2789
intro 2790
dne 2791
intro 2792
gen 2793
gen 2794
mp 181 2785 2795
intro 2796
= 0 8
imp 2798 83
spec 169 0 233
spec 168 8 2800
imp 105 83
imp 2802 246
spec 160 8 233
spec 2803 0 2804
mp 154 2805 233
mp 158 2801 2806
imp 183 105
spec 94 8 233
spec 2808 0 2809
refl 0
law 2811
subst 2798 0 8 233 2812
mp 88 2810 2813
mp 92 233 2814
intro 2815
mp 2799 2807 2816
intro 2817
gen 2818
gen 2819
mp 177 2797 2820
intro 2821
= 237 20
imp 2823 83
all 2824
imp 2825 83
spec 152 0 233
mp 146 2827 233
= 2419 96
imp 2829 83
all 2830
imp 2831 83
spec 2830 0 233
+ 279 8
= 2834 0
= 0 96
= 0 117
refl 119
law 2838
subst 2837 119 20 233 2839
refl 20
law 2841
subst 2836 20 119 2840 2842
= 2834 112
refl 8
law 2845
subst 231 8 147 233 2846
+ 54 2772
+ 96 147
+ 111 9
= 0 2850
= 2850 0
+ 96 192
+ 111 1265
= 2854 0
+ 54 97
+ 111 8
+ 54 2857
= 2858 192
= 112 2693
spec 18 96 233
spec 2860 0 2861
refl 2856
law 2863
subst 2859 97 2772 2862 2864
+ 111 192
+ 54 112
= 2866 2867
+ 203 11
+ 8 2414
= 2869 2870
all 2871
spec 37 96 233
spec 2872 54 2873
spec 2868 0 2874
subst 2855 2856 2848 2865 2875
= 2850 112
refl 2849
law 2878
subst 2877 147 192 2761 2879
subst 2852 2853 2848 2876 2880
subst 2851 2849 2848 2881 2879
+ 603 0
+ 1139 8
= 2884 0
+ 1139 0
= 2886 2867
+ 1265 0
+ 54 11
= 2888 2889
all 2890
spec 26 54 233
spec 2891 96 2892
spec 2887 0 2893
subst 2885 2856 2848 2865 2894
= 2834 16
spec 2860 54 2861
= 0 297
= 297 0
s 895
+ 111 1
s 2901
= 2902 147
refl 2900
law 2904
subst 2903 895 96 897 2905
addS 96 1
law 2907
subst 2899 2900 236 2906 2908
refl 274
law 2910
subst 2898 274 236 2909 2911
subst 864 274 603 2897 2912
refl 237
law 2914
subst 2896 236 603 2913 2915
subst 2835 2883 2848 2895 2916
subst 2835 2848 2849 2882 2917
subst 2844 147 8 2847 2918
subst 2835 119 20 2843 2919
mp 2823 2833 2920
intro 2921
mp 2832 233 2922
intro 2923
gen 2924
mp 150 2828 2925
intro 2926
dne 2927
mp 2826 233 2928
intro 2929
= 96 97
subst 2798 0 1 233 2812
= 0 895
refl 1211
law 2934
subst 2933 1211 20 1213 2935
subst 2931 1 0 2932 2936
subst 1132 28 8 233 2937
mp 40 233 2938
intro 2939
dne 2940
mp 2826 233 2941
intro 2942
mp 146 2930 2943
intro 2944
dne 2945
mp 2826 233 2946
intro 2947
gen 2948
mp 91 233 2949
intro 2950
dne 2951
intro 2952
intro 2953
gen 2954
gen 2955
mp 170 2822 2956
intro 2957
= 11 130
imp 2959 83
all 2960
imp 2961 83
imp 178 2962
all 2963
imp 160 2964
all 2965
imp 86 83
= 11 1
imp 2968 83
all 2969
imp 2970 83
imp 2967 2971
all 2972
ind 160
spec 86 0 233
mp 86 233 2975
intro 2976
dne 2977
intro 2978
gen 2979
mp 2973 2974 2980
= 28 236
imp 2982 83
all 2983
imp 2984 83
= 11 279
imp 2986 83
all 2987
imp 2988 83
spec 137 0 233
spec 136 20 2990
= 112 8
imp 2992 83
all 2993
imp 2994 83
imp 2995 83
= 11 111
imp 2997 83
all 2998
imp 2999 83
imp 2996 3000
spec 3001 0 233
= 2419 9
imp 3003 83
all 3004
imp 3005 83
imp 2995 3006
spec 137 20 233
spec 3007 0 3008
mp 105 3009 233
subst 2423 147 8 2847 3010
mp 2826 233 3011
intro 3012
mp 2802 3002 3013
mp 246 2991 3014
subst 2989 147 8 2847 3015
mp 2985 233 3016
intro 3017
gen 3018
mp 150 2828 3019
intro 3020
dne 3021
mp 2962 233 3022
intro 3023
= 11 236
imp 3025 83
all 3026
imp 3027 83
spec 86 9 233
subst 3028 1 0 2932 3029
mp 2962 233 3030
intro 3031
mp 146 3024 3032
intro 3033
dne 3034
intro 3035
gen 3036
intro 3037
gen 3038
mp 2966 2981 3039
mp 161 2958 3040
intro 3041
= 147 1
imp 3043 83
= 9 147
imp 3045 83
all 3046
imp 3047 83
imp 3044 3048
imp 152 3049
all 3050
imp 2337 83
= 1 147
imp 3053 83
all 3054
imp 3055 83
imp 3052 3056
ind 152
mp 2337 233 2343
intro 3059
dne 3060
intro 3061
mp 3057 3058 3062
= 147 147
spec 3046 0 233
refl 147
law 3066
mp 3064 3065 3067
intro 3068
intro 3069
intro 3070
gen 3071
mp 3051 3063 3072
mp 153 3042 3073
intro 3074
nz 0
law 3076
+ 8 147
= 3078 1402
+ 0 9
= 3080 2
= 9 1
imp 3081 3082
+ 0 130
= 3084 16
= 130 8
imp 3085 3086
all 3087
spec 49 147 233
spec 3088 1 3089
spec 3083 8 3090
+ 20 9
= 3092 0
+ 130 8
= 3094 0
= 0 1211
refl 1402
law 3097
subst 3096 1402 8 1404 3098
subst 3095 8 1402 3099 233
+ 54 16
= 0 3094
+ 939 8
= 3103 0
+ 54 21
= 3105 192
= 28 45
spec 18 8 233
spec 3107 0 3108
refl 2889
law 3110
subst 3106 11 16 3109 3111
+ 939 0
+ 54 28
= 3113 3114
spec 2891 8 2892
spec 3115 0 3116
subst 3104 2889 3101 3112 3117
= 3094 16
spec 3107 54 3108
s 1211
= 3121 147
refl 2748
law 3123
subst 3122 1402 8 1404 3124
addS 8 1
law 3126
subst 2137 2748 9 3125 3127
subst 2472 259 9 3128 2474
subst 635 259 1265 3120 3129
refl 10
law 3131
subst 3119 9 1265 3130 3132
subst 3095 2888 3101 3118 3133
subst 3102 10 3101 3134 3132
+ 8 192
+ 20 1265
= 3137 0
+ 20 192
= 3139 3114
+ 96 11
+ 8 97
= 3141 3142
all 3143
spec 37 8 233
spec 3144 54 3145
spec 3140 0 3146
subst 3138 2889 3101 3112 3147
= 3092 28
refl 3078
law 3150
subst 3149 147 192 2761 3151
subst 3093 3136 3101 3148 3152
subst 3093 3101 10 3135 3153
subst 3093 10 1402 3100 3154
mp 3079 3091 3155
mp 3043 3077 3156
mp 83 233 3157
intro 3158
gen 3159
mp 141 233 3160
intro 3161
dne 3162
intro 3163
gen 3164
mp 144 3075 3165
intro 3166
= 237 130
imp 3168 83
all 3169
imp 3170 83
spec 3169 0 233
+ 236 8
= 3173 147
= 0 119
refl 28
law 3176
subst 3175 28 8 233 3177
subst 231 8 28 3178 2846
= 3173 0
+ 54 45
s 28
s 119
= 0 3183
= 3183 0
+ 45 54
+ 8 96
+ 3187 54
= 3188 0
+ 0 939
= 3136 2889
spec 37 0 233
spec 36 54 3192
spec 3191 20 3193
+ 0 250
+ 8 274
= 3196 11
= 97 2772
spec 18 20 233
spec 3198 54 3199
refl 3195
law 3201
subst 3197 250 939 3200 3202
+ 3187 0
= 3204 3142
spec 26 0 233
spec 25 20 3206
spec 3205 54 3207
subst 3189 3195 3190 3203 3208
subst 3189 3190 3181 3194 3209
s 45
= 0 3188
+ 45 1
s 3213
+ 3187 1
s 3215
= 3216 147
add0 45
law 3218
refl 3214
law 3220
subst 3217 3213 45 3219 3221
addS 45 1
law 3223
subst 3189 3214 3211 3222 3224
refl 3186
law 3226
subst 3212 3186 3211 3225 3227
= 3183 147
spec 3198 0 3199
refl 3182
law 3231
subst 3229 28 45 3230 3232
subst 3185 3211 3186 3228 3233
subst 3185 3186 3181 3210 3234
subst 3184 3182 3181 3235 3232
+ 603 8
= 3237 0
+ 54 119
= 3239 192
refl 3114
law 3241
subst 3240 28 45 3230 3242
= 2883 2856
spec 2891 20 2892
spec 3244 0 3245
subst 3238 3114 3181 3243 3246
= 3173 16
= 0 274
= 274 0
= 2900 147
refl 3121
law 3252
subst 3251 1211 20 1213 3253
addS 20 1
law 3255
subst 3250 3121 130 3254 3256
refl 250
law 3258
subst 3249 250 130 3257 3259
subst 641 250 939 3200 3260
refl 131
law 3262
subst 3248 130 939 3261 3263
subst 3180 3113 3181 3247 3264
subst 3180 3181 3182 3236 3265
subst 3174 28 8 3179 3266
mp 132 3172 3267
intro 3268
mp 3171 233 3269
intro 3270
gen 3271
mp 91 233 3272
intro 3273
dne 3274
intro 3275
gen 3276
gen 3277
mp 138 3167 3278
intro 3279
+ 203 96
+ 3281 0
= 3282 117
imp 3283 83
all 3284
imp 3285 83
+ 202 111
+ 3287 0
= 3288 3281
imp 3289 83
all 3290
imp 3291 83
+ 3281 11
= 3293 117
spec 3290 11 233
+ 3287 21
= 3296 2772
+ 203 8
= 0 203
= 0 870
refl 3298
law 3301
subst 3300 3298 111 233 3302
refl 111
law 3304
subst 3299 111 3298 3303 3305
= 3296 2436
= 0 2857
refl 97
law 3309
subst 3308 97 20 233 3310
subst 2836 20 97 3311 2842
= 3296 0
+ 96 203
+ 8 3314
+ 0 3315
+ 3298 97
+ 870 2857
= 0 3318
= 3318 0
+ 8 203
+ 3321 2772
+ 20 202
+ 8 111
+ 3323 3324
= 3325 0
+ 0 3314
+ 8 3327
spec 3144 0 3145
spec 35 3314 3329
+ 203 2772
+ 8 3331
+ 202 3324
+ 20 3333
= 3334 28
= 3333 0
+ 0 3281
+ 8 3287
= 3338 11
+ 0 202
= 2431 3340
spec 18 203 233
spec 3341 96 3342
refl 3337
law 3344
subst 3339 3281 3314 3343 3345
+ 406 11
+ 8 2445
= 3347 3348
all 3349
spec 37 203 233
spec 3350 0 3351
spec 2669 96 3352
subst 3336 3337 3327 3346 3353
refl 3332
law 3355
subst 3335 3331 3327 3354 3356
+ 3323 0
+ 20 2431
= 3358 3359
+ 119 0
= 3361 3141
all 3362
spec 26 8 233
spec 3363 203 3364
spec 3360 2772 3365
subst 3326 3332 3328 3357 3366
subst 3326 3328 3316 3330 3367
+ 3321 97
+ 3323 2857
= 3370 3358
refl 3369
law 3372
subst 3371 97 2772 2862 3373
+ 0 2857
= 3318 3375
spec 3341 8 3342
refl 3317
law 3378
subst 3376 3298 3321 3377 3379
subst 3320 3369 3322 3374 3380
subst 3320 3322 3316 3368 3381
subst 3319 3317 3316 3382 3379
+ 3314 16
+ 111 202
+ 3385 2766
= 3386 0
+ 0 3321
+ 96 3388
+ 8 3323
+ 111 3390
= 3391 0
+ 96 3321
+ 0 3393
+ 111 3323
+ 8 3395
= 3396 11
+ 111 28
+ 20 112
= 3398 3399
spec 2872 8 2873
spec 3400 203 3401
refl 3394
law 3403
subst 3397 3393 3315 3402 3404
+ 111 11
+ 8 112
= 3406 3407
spec 2872 0 2873
spec 3408 3321 3409
subst 3392 3394 3316 3405 3410
+ 203 16
+ 96 3412
+ 202 2766
+ 111 3414
= 3415 112
= 3414 0
+ 0 3298
+ 8 870
= 3419 11
refl 3418
law 3421
subst 3420 3298 3321 3377 3422
spec 2669 8 3352
subst 3417 3418 3388 3423 3424
refl 3413
law 3426
subst 3416 3412 3388 3425 3427
+ 3385 0
+ 111 2431
= 3429 3430
+ 3298 0
= 3432 2869
all 3433
spec 26 96 233
spec 3434 203 3435
spec 3431 16 3436
subst 3387 3413 3389 3428 3437
subst 3387 3389 3316 3411 3438
+ 3314 11
+ 3385 21
= 3441 3429
refl 3440
law 3443
subst 3442 11 16 3109 3444
+ 0 21
= 3296 3446
refl 3293
law 3448
subst 3447 3281 3314 3343 3449
subst 3313 3440 3384 3445 3450
subst 3313 3384 3316 3439 3451
subst 3313 3316 3317 3383 3452
subst 3307 97 20 3312 3453
subst 3297 3298 111 3306 3454
mp 3294 3295 3455
intro 3456
mp 3292 233 3457
intro 3458
gen 3459
mp 100 233 3460
intro 3461
dne 3462
mp 3286 233 3463
intro 3464
gen 3465
mp 115 233 3466
intro 3467
dne 3468
intro 3469
intro 3470
gen 3471
gen 3472
gen 3473
gen 3474
mp 129 3280 3475
intro 3476
= 112 20
imp 3478 83
all 3479
imp 3480 83
= 2414 96
imp 3482 83
all 3483
imp 3484 83
= 3406 20
spec 3483 11 233
+ 203 21
= 3488 0
= 3488 16
= 0 111
+ 203 20
= 0 3492
refl 2857
law 3494
subst 3493 2857 96 233 3495
refl 96
law 3497
subst 3491 96 2857 3496 3498
+ 0 3324
+ 2857 0
+ 3492 8
= 0 3502
= 3502 0
+ 3324 0
+ 20 203
+ 3506 8
= 3507 0
+ 8 2693
spec 35 111 3329
+ 20 3298
= 3511 28
spec 2568 0 2569
refl 3407
law 3514
subst 3512 112 2693 3513 3515
+ 3506 0
+ 20 2414
= 3517 3518
spec 3363 111 3364
spec 3519 0 3520
subst 3508 3407 3509 3516 3521
subst 3508 3509 3500 3510 3522
= 3502 16
spec 2568 8 2569
refl 3501
law 3526
subst 3524 2857 3324 3525 3527
subst 3504 3505 3500 3523 3528
subst 3503 3501 3500 3529 3527
+ 111 16
+ 203 2766
= 3532 0
+ 8 3492
= 3534 11
refl 3375
law 3536
subst 3535 2857 3324 3525 3537
spec 2670 0 2671
spec 2871 8 3539
subst 3533 3375 3500 3538 3540
= 3488 2414
refl 3406
law 3543
subst 3542 11 16 3109 3544
subst 3489 3531 3500 3541 3545
subst 3489 3500 3501 3530 3546
subst 3490 2857 96 3499 3547
subst 3489 97 20 3312 3548
mp 3486 3487 3549
intro 3550
mp 3485 233 3551
intro 3552
gen 3553
mp 100 233 3554
intro 3555
dne 3556
mp 3481 233 3557
intro 3558
gen 3559
mp 100 233 3560
intro 3561
dne 3562
intro 3563
intro 3564
gen 3565
gen 3566
gen 3567
mp 110 3477 3568
intro 3569
= 1402 0
spec 90 1 233
= 1211 0
subst 3573 8 0 233 1404
mp 3571 3572 3574
intro 3575
intro 3576
gen 3577
gen 3578
mp 95 3570 3579
intro 3580
spec 84 0 233
mp 6 3582 2728
intro 3583
gen 3584
mp 87 3581 3585
intro 3586
* 184 8
= 3588 0
* 0 21
* 8 184
= 3591 0
* 0 20
+ 3593 64
* 8 96
* 8 20
+ 3595 3596
= 3597 0
+ 70 64
+ 2527 3596
= 3600 2529
spec 66 0 233
spec 65 8 3602
refl 3599
law 3604
subst 3601 64 59 3603 3605
+ 0 3596
= 3597 3607
spec 65 20 3602
refl 3594
law 3610
subst 3608 3593 70 3609 3611
subst 3598 3599 77 3606 3612
* 8 97
+ 3595 59
= 3614 3615
spec 74 0 233
spec 73 20 3617
spec 3616 8 3618
subst 3592 3594 77 3613 3619
* 184 0
* 0 184
= 3621 3622
spec 66 21 233
spec 3623 0 3624
subst 3589 3590 77 3620 3625
gen 3626
gen 3627
gen 3628
mp 81 3587 3629
intro 3630
* 20 3078
* 20 147
+ 69 3633
= 3632 3634
imp 72 3635
all 3636
* 8 2
* 8 1
+ 59 3639
= 3638 3640
ind 72
* 20 1402
= 3643 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3647 3648
* 20 1
= 0 3650
mul0 8
law 3652
refl 3639
law 3654
subst 3651 3639 1 3653 3655
refl 3646
law 3657
subst 3649 1 3639 3656 3658
= 0 3647
add0 59
law 3661
subst 3660 3646 59 3662 3658
subst 3645 3646 3640 3659 3663
= 3643 70
refl 3638
law 3666
subst 3665 2 0 2751 3667
subst 3644 59 3640 3664 3668
mp 3641 3642 3669
* 96 3092
= 3671 0
* 20 12
s 21
* 96 3674
= 3675 0
+ 68 20
* 96 21
+ 3678 96
= 3679 0
+ 71 20
* 96 20
+ 3682 2527
+ 3683 96
= 3684 0
+ 70 20
+ 69 3686
+ 2527 96
+ 3682 3688
+ 3682 0
= 3689 3690
* 96 9
= 0 3692
mulS 20 0
law 3694
refl 3633
law 3696
subst 3693 3633 3686 3695 3697
refl 3687
law 3699
subst 3691 3686 3633 3698 3700
+ 3683 0
+ 3682 2529
= 3702 3703
* 111 96
+ 3705 8
+ 3706 0
+ 3705 11
= 3707 3708
all 3709
spec 26 69 233
spec 3710 70 3711
spec 3704 20 3712
subst 3685 3687 3634 3701 3713
= 3679 2772
refl 3677
law 3716
subst 3715 68 71 233 3717
subst 3680 3681 3634 3714 3718
mulS 20 11
law 3720
subst 3676 3677 3634 3719 3721
* 96 0
= 3671 3723
addS 8 0
law 3725
refl 3632
law 3727
subst 3724 3078 12 3726 3728
subst 3672 3673 3634 3722 3729
intro 3730
gen 3731
mp 3637 3670 3732
gen 3733
gen 3734
mp 75 3631 3735
intro 3736
* 8 147
* 147 8
= 3738 3739
imp 65 3740
all 3741
* 0 1
= 3743 51
ind 65
= 3639 0
= 0 334
refl 51
law 3748
subst 3747 51 1 931 3749
mul0 0
law 3751
subst 3746 1 51 3750 3752
mp 3744 3745 3753
* 20 9
= 3755 0
+ 59 8
+ 69 20
= 3758 0
+ 64 8
* 9 20
= 0 3761
spec 62 0 233
spec 61 8 3763
refl 3739
law 3765
subst 3762 3739 3760 3764 3766
= 3758 45
refl 3757
law 3769
subst 3768 59 64 233 3770
subst 3759 3760 3739 3767 3771
mulS 8 0
law 3773
subst 3756 3757 3739 3772 3774
intro 3775
gen 3776
mp 3742 3754 3777
gen 3778
mp 67 3737 3779
intro 3780
* 9 147
+ 3738 147
= 3782 3783
imp 61 3784
all 3785
* 147 1
+ 3743 1
= 3787 3788
ind 61
* 9 1
= 3791 0
+ 3639 1
= 0 3793
add0 3743
law 3795
refl 3788
law 3797
subst 3794 3788 3743 3796 3798
= 0 3639
refl 3743
law 3801
subst 3800 3743 1 3752 3802
subst 1636 3743 3788 3799 3803
mul0 147
law 3805
subst 3792 1 3788 3804 3806
mp 3789 3790 3807
* 130 9
= 3809 0
+ 58 9
* 130 8
+ 3812 130
= 3813 0
+ 60 9
+ 69 8
+ 3816 130
= 3817 0
+ 60 8
s 3819
+ 3816 20
s 3821
= 3822 0
+ 3757 0
s 3824
+ 3758 8
s 3826
= 3827 0
+ 3757 147
+ 3758 9
= 3830 3080
= 0 3755
refl 3738
law 3833
subst 3832 3738 3757 3774 3834
refl 3829
law 3836
subst 3831 3757 3738 3835 3837
= 0 3830
addS 3757 0
law 3840
subst 3839 3829 3825 3841 3837
subst 3828 3829 3783 3838 3842
= 3822 147
+ 3816 0
+ 3648 8
= 3845 3846
+ 3682 8
+ 3848 0
+ 3690 8
= 3849 3850
all 3851
spec 32 59 233
spec 3852 0 3853
spec 3847 8 3854
refl 3820
law 3856
subst 3844 3819 3824 3855 3857
subst 3823 3825 3783 3843 3858
addS 60 8
law 3860
subst 3818 3820 3783 3859 3861
= 3813 3084
refl 3811
law 3864
subst 3863 58 60 233 3865
subst 3814 3815 3783 3862 3866
mulS 9 0
law 3868
subst 3810 3811 3783 3867 3869
intro 3870
gen 3871
mp 3786 3808 3872
gen 3873
mp 63 3781 3874
intro 3875
* 54 147
= 3877 147
imp 56 3878
all 3879
* 54 1
= 3881 1
ind 56
mul0 54
law 3884
mp 3882 3883 3885
* 54 9
= 3887 0
+ 324 54
= 3889 0
s 821
+ 324 1
s 3892
= 3893 0
s 55
s 324
= 3896 147
refl 3895
law 3898
subst 3897 55 0 233 3899
= 3893 147
add0 55
law 3902
refl 3891
law 3904
subst 3901 821 55 3903 3905
subst 3894 3895 147 3900 3906
addS 55 1
law 3908
subst 3890 3891 147 3907 3909
mulS 54 0
law 3911
subst 3888 586 147 3910 3912
intro 3913
gen 3914
mp 3880 3886 3915
mp 57 3876 3916
intro 3917
* 1 147
= 3919 1
imp 52 3920
all 3921
* 1 1
= 3923 1
ind 52
mul0 1
law 3926
mp 3924 3925 3927
* 1 9
= 3929 0
+ 334 1
= 3931 0
add0 51
law 3933
subst 3932 51 1 233 3934
mulS 1 0
law 3936
subst 3930 1096 1 3935 3937
intro 3938
gen 3939
mp 3922 3928 3940
mp 53 3918 3941
intro 3942
= 97 28
= 96 20
imp 3944 3945
= 112 11
imp 3947 2298
all 3948
spec 43 20 233
spec 3949 8 3950
spec 3946 0 3951
= 119 0
= 3187 0
spec 17 8 2743
subst 3954 16 11 3955 233
subst 3953 45 11 3956 3230
mp 39 3952 3957
intro 3958
gen 3959
gen 3960
gen 3961
mp 50 3943 3962
intro 3963
+ 20 147
= 3965 3078
imp 3966 40
imp 41 3967
all 3968
= 1402 2
imp 3970 88
ind 41
subst 3573 2 0 2751 233
subst 183 1402 0 3973 3099
intro 3974
mp 3971 3972 3975
= 3182 12
inj 28 11
law 3978
+ 96 9
= 3980 0
subst 3981 3078 12 3726 233
= 0 3980
addS 20 0
law 3984
refl 3965
law 3986
subst 3983 3965 3182 3985 3987
subst 3185 3965 12 3982 3988
mp 3977 3979 3989
mp 39 233 3990
intro 3991
intro 3992
gen 3993
mp 3969 3976 3994
gen 3995
gen 3996
mp 44 3964 3997
intro 3998
+ 96 21
= 4000 0
+ 184 8
= 4002 0
+ 2766 0
+ 2767 0
+ 20 97
= 4005 4006
spec 3363 20 3364
spec 4007 0 4008
= 4002 16
spec 3198 8 3199
refl 22
law 4012
subst 4010 21 2766 4011 4013
subst 4003 4004 34 4009 4014
= 0 4002
+ 184 0
+ 96 28
= 4017 4018
= 3501 3406
all 4020
spec 26 20 233
spec 4021 8 4022
spec 4019 0 4023
subst 4016 22 23 4024 4013
subst 4001 22 34 4015 4025
gen 4026
gen 4027
gen 4028
mp 38 3999 4029
intro 4030
+ 20 16
+ 119 20
= 0 4033
spec 4021 0 4022
spec 3362 8 4035
refl 29
law 4037
subst 4034 29 4032 4036 4038
= 4000 97
refl 23
law 4041
subst 4040 11 16 3109 4042
subst 4001 4032 29 4039 4043
subst 4003 23 29 4044 4024
gen 4045
gen 4046
gen 4047
mp 33 4031 4048
intro 4049
+ 21 147
+ 20 3078
= 4051 4052
imp 24 4053
all 4054
+ 11 1
+ 8 2
= 4056 4057
ind 24
+ 21 1
= 4060 0
= 21 28
= 0 1402
refl 2
law 4064
subst 4063 2 0 2751 4065
refl 11
law 4067
subst 4062 0 2 4066 4068
add0 11
law 4070
subst 4061 11 4057 4069 4071
mp 4058 4059 4072
+ 184 9
= 4074 0
s 22
s 4002
= 4077 0
s 23
s 4000
= 4080 0
+ 20 12
+ 96 3674
= 4083 97
= 0 3092
subst 4085 3078 12 3726 3151
refl 4082
law 4087
subst 4084 12 3078 4086 4088
= 0 4083
addS 20 11
law 4091
subst 4090 4082 4079 4092 4088
subst 4081 4082 4052 4089 4093
= 4077 147
refl 4076
law 4096
subst 4095 22 23 233 4097
subst 4078 4079 4052 4094 4098
addS 21 0
law 4100
subst 4075 4076 4052 4099 4101
intro 4102
gen 4103
mp 4055 4073 4104
gen 4105
gen 4106
mp 27 4050 4107
intro 4108
+ 147 8
= 3078 4110
imp 17 4111
all 4112
= 2 5
ind 17
= 0 1396
refl 5
law 4117
subst 4116 5 0 2728 4118
subst 3571 0 5 4119 2751
mp 4114 4115 4120
= 3674 0
s 16
+ 9 20
= 0 4124
spec 14 0 233
spec 13 8 4126
refl 4110
law 4128
subst 4125 4110 4123 4127 4129
= 3674 147
refl 12
law 4132
subst 4131 11 16 233 4133
subst 4122 4123 4110 4130 4134
subst 3093 12 4110 4135 3726
intro 4136
gen 4137
mp 4113 4121 4138
gen 4139
mp 19 4109 4140
intro 4141
+ 9 147
s 3078
= 4143 4144
imp 13 4145
all 4146
+ 147 1
= 4148 2747
ind 13
+ 9 1
= 4151 0
subst 3045 0 2 4066 3067
add0 147
law 4154
subst 4152 147 2747 4153 4155
mp 4149 4150 4156
+ 130 9
= 4158 0
s 10
s 3094
= 4161 0
s 12
s 3674
= 4164 147
refl 4163
law 4166
subst 4165 12 3078 4086 4167
= 4161 147
refl 4160
law 4170
subst 4169 10 12 233 4171
subst 4162 4163 4144 4168 4172
addS 9 0
law 4174
subst 4159 4160 4144 4173 4175
intro 4176
gen 4177
mp 4147 4157 4178
gen 4179
mp 15 4142 4180
intro 4181
+ 1 147
= 4183 147
imp 6 4184
all 4185
ind 6
mp 348 4187 1219
+ 1 9
= 4189 0
s 5
s 1396
= 4192 147
refl 4191
law 4194
subst 4193 5 0 233 4195
addS 1 0
law 4197
subst 4190 4191 147 4196 4198
intro 4199
gen 4200
mp 4186 4188 4201
mp 7 4182 4202
intro 4203
gen 2751
mp 4 4204 4205"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 + (Nat.succ 0)) = n0) → ((((((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n1) → False)) → False) → ((n3 + (Nat.succ 0)) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n2) → False)) → False) → (n3 = n1)) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n2 + (Nat.succ 0)) = n0) → ((((∃ n4 : Nat, (((Nat.succ n2) + n4) = n1)) → ((n3 + (Nat.succ 0)) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n2)) → (n3 = n1))) → ((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n3 = n1)))))))) :=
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
