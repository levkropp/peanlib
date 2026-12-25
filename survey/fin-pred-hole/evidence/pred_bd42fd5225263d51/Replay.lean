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
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 2 11
v n1
= 12 13
imp 9 14
+ 4 2
= 16 0
imp 17 6
all 18
imp 19 6
= 2 13
imp 20 21
imp 22 6
imp 15 23
imp 24 6
imp 25 22
all 26
all 27
all 28"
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
s 96
+ 224 0
= 225 20
imp 226 83
all 227
imp 228 83
+ 0 54
= 230 8
imp 229 231
= 28 96
imp 233 83
all 234
imp 235 83
= 0 8
imp 236 237
hyp
intro 239
imp 229 83
s 111
+ 242 0
= 243 8
imp 244 83
all 245
imp 246 83
imp 247 83
= 11 111
imp 249 83
all 250
imp 251 83
imp 248 252
spec 180 20 239
spec 253 8 254
s 184
+ 256 0
= 257 184
imp 258 83
all 259
imp 260 83
spec 143 21 239
+ 20 224
+ 263 0
= 264 184
imp 265 83
all 266
imp 267 83
= 257 263
imp 269 83
all 270
imp 271 83
s 206
+ 273 0
+ 96 242
= 274 275
imp 276 83
all 277
imp 278 83
+ 275 0
= 280 8
imp 281 83
all 282
imp 283 83
= 274 8
imp 285 83
all 286
imp 287 83
imp 284 288
imp 279 289
+ 203 111
s 291
+ 292 0
= 293 20
imp 294 83
all 295
imp 296 83
= 293 8
imp 298 83
all 299
imp 300 83
imp 92 301
imp 297 302
all 303
+ 8 130
s 21
spec 109 306 239
spec 304 305 307
spec 290 21 308
+ 306 1
= 310 305
spec 270 1 239
+ 256 1
= 313 0
* 54 8
* 54 20
+ 316 54
+ 315 317
+ 51 318
= 0 263
= 263 0
+ 195 1
+ 315 322
+ 51 323
* 1 8
+ 325 317
+ 51 326
+ 324 327
+ 323 326
= 329 318
+ 1 1
= 331 1
* 1 96
+ 333 1
+ 316 334
* 54 96
+ 336 54
+ 195 337
+ 335 338
+ 316 337
= 339 340
+ 51 335
+ 51 338
+ 342 343
+ 51 340
= 344 345
imp 341 346
imp 332 347
* 1 111
+ 349 1
+ 336 350
* 54 111
+ 352 54
+ 333 353
+ 351 354
= 355 8
+ 51 351
+ 51 354
+ 357 358
+ 51 8
= 359 360
imp 356 361
imp 332 362
all 363
= 331 20
* 1 203
+ 366 1
+ 352 367
* 54 203
+ 369 54
+ 349 370
+ 368 371
= 372 8
+ 51 368
+ 51 371
+ 374 375
= 376 213
imp 373 377
imp 365 378
all 379
all 380
* 1 202
+ 382 1
+ 369 383
+ 384 96
= 385 8
+ 51 384
+ 51 96
+ 387 388
= 389 213
imp 386 390
imp 365 391
all 392
all 393
all 394
+ 51 111
+ 396 388
= 397 213
imp 207 398
imp 365 399
all 400
all 401
all 402
all 403
+ 1 203
= 405 20
+ 396 211
= 407 213
imp 207 408
imp 406 409
all 410
all 411
all 412
all 413
all 414
spec 222 1 239
spec 415 1 416
spec 404 323 417
spec 395 326 418
spec 381 1 419
spec 364 318 420
spec 348 0 421
spec 3 1 239
mp 332 422 423
+ 322 317
= 425 317
+ 54 1
= 427 54
+ 334 337
= 429 337
+ 55 334
+ 51 337
+ 431 432
+ 55 337
= 433 434
imp 430 435
imp 428 436
+ 350 353
= 438 8
+ 55 350
+ 51 353
+ 440 441
+ 55 8
= 442 443
imp 439 444
imp 428 445
all 446
= 427 20
+ 367 370
= 449 8
+ 55 367
+ 51 370
+ 451 452
= 453 213
imp 450 454
imp 448 455
all 456
all 457
+ 383 96
= 459 8
+ 55 383
+ 461 388
= 462 213
imp 460 463
imp 448 464
all 465
all 466
all 467
+ 55 111
+ 469 388
= 470 213
imp 207 471
imp 448 472
all 473
all 474
all 475
all 476
+ 54 203
= 478 20
+ 469 211
= 480 213
imp 207 481
imp 479 482
all 483
all 484
all 485
all 486
all 487
spec 222 54 239
spec 488 1 489
spec 477 322 490
spec 468 317 491
spec 458 54 492
spec 447 317 493
spec 437 8 494
spec 3 54 239
mp 428 495 496
+ 1 54
= 498 54
+ 51 1
+ 55 54
+ 500 501
= 502 501
imp 499 503
imp 499 504
= 498 8
= 502 443
imp 506 507
imp 499 508
all 509
= 498 20
= 502 213
imp 506 512
imp 511 513
all 514
all 515
+ 1 96
= 517 8
+ 55 96
+ 500 519
= 520 213
imp 518 521
imp 511 522
all 523
all 524
all 525
+ 396 519
= 527 213
imp 207 528
imp 511 529
all 530
all 531
all 532
all 533
spec 415 54 416
spec 534 1 535
spec 526 54 536
spec 516 54 537
spec 510 54 538
spec 505 20 539
spec 6 54 239
mp 499 540 541
mp 499 542 541
mp 426 497 543
mp 330 424 544
= 130 327
= 8 324
+ 325 335
= 20 548
= 224 0
+ 548 0
= 263 551
imp 550 552
imp 549 553
= 242 0
= 275 11
imp 555 556
imp 182 557
all 558
= 111 8
= 117 11
imp 183 561
imp 560 562
all 563
all 564
spec 190 8 239
spec 565 130 566
spec 559 324 567
spec 554 327 568
= 0 548
= 548 0
+ 1 8
spec 6 8 239
+ 1 323
+ 1 335
= 575 5
= 335 0
+ 8 1
add0 8
law 579
+ 8 322
+ 20 334
= 582 28
= 334 0
add0 1
law 585
= 334 2
spec 52 20 239
refl 322
law 589
subst 587 195 1 588 590
subst 584 331 1 586 591
refl 581
law 593
subst 583 322 1 592 594
+ 0 334
= 335 596
spec 56 8 239
refl 323
law 599
subst 597 315 8 598 600
subst 577 581 578 595 601
subst 577 578 8 580 602
refl 574
law 604
subst 576 323 8 603 605
+ 0 335
= 548 607
spec 52 0 239
refl 324
law 610
subst 608 51 1 609 611
subst 571 574 572 606 612
subst 571 572 8 573 613
subst 570 324 8 614 611
mp 547 569 615
+ 54 20
+ 54 96
= 618 0
+ 195 54
+ 325 620
+ 51 621
+ 316 1
+ 325 623
+ 51 624
+ 622 625
+ 621 624
= 627 326
+ 333 54
+ 195 629
+ 336 1
+ 195 631
+ 630 632
= 633 338
+ 51 630
+ 51 632
+ 635 636
= 637 343
imp 634 638
imp 332 639
+ 349 54
+ 333 641
+ 352 1
+ 333 643
+ 642 644
= 645 8
+ 51 642
+ 51 644
+ 647 648
= 649 360
imp 646 650
imp 332 651
all 652
+ 366 54
+ 349 654
+ 369 1
+ 349 656
+ 655 657
= 658 8
+ 51 655
+ 51 657
+ 660 661
= 662 213
imp 659 663
imp 365 664
all 665
all 666
+ 382 54
+ 366 668
+ 669 96
= 670 8
+ 51 669
+ 672 388
= 673 213
imp 671 674
imp 365 675
all 676
all 677
all 678
spec 404 621 417
spec 679 624 680
spec 667 1 681
spec 653 326 682
spec 640 0 683
mp 332 684 423
+ 620 623
= 686 317
+ 629 631
= 688 337
+ 51 629
+ 51 631
+ 690 691
= 692 432
imp 689 693
imp 332 694
+ 641 643
= 696 8
+ 51 641
+ 51 643
+ 698 699
= 700 360
imp 697 701
imp 332 702
all 703
+ 654 656
= 705 8
+ 51 654
+ 51 656
+ 707 708
= 709 213
imp 706 710
imp 365 711
all 712
all 713
+ 668 96
= 715 8
+ 51 668
+ 717 388
= 718 213
imp 716 719
imp 365 720
all 721
all 722
all 723
spec 404 620 417
spec 724 623 725
spec 714 1 726
spec 704 317 727
spec 695 8 728
mp 332 729 423
+ 51 54
+ 55 1
+ 731 732
= 733 501
imp 428 734
imp 499 735
= 427 8
= 733 443
imp 737 738
imp 499 739
all 740
= 733 213
imp 737 742
imp 511 743
all 744
all 745
= 618 8
+ 731 519
= 748 213
imp 747 749
imp 511 750
all 751
all 752
all 753
spec 534 54 535
spec 754 1 755
spec 746 54 756
spec 741 54 757
spec 736 20 758
mp 499 759 541
mp 428 760 496
mp 687 730 761
mp 628 685 762
= 20 625
= 54 622
+ 325 630
= 54 766
= 96 0
+ 766 0
= 618 769
imp 768 770
imp 767 771
= 54 8
= 111 0
+ 54 111
= 775 11
imp 774 776
imp 773 777
all 778
= 617 11
imp 183 780
imp 773 781
all 782
all 783
spec 190 54 239
spec 784 20 785
spec 779 622 786
spec 772 625 787
= 54 621
= 54 0
+ 325 0
= 54 791
imp 790 792
spec 200 0 239
spec 199 54 794
spec 793 621 795
= 54 620
= 54 196
imp 790 798
+ 333 0
= 8 800
imp 88 801
all 802
spec 200 8 239
spec 803 54 804
spec 799 620 805
= 54 54
= 54 800
imp 790 808
+ 349 0
= 8 810
imp 88 811
all 812
spec 200 20 239
spec 813 54 814
spec 809 54 815
refl 54
law 817
mp 807 816 818
mp 797 806 819
mp 789 796 820
mp 765 788 821
+ 325 632
= 0 823
= 823 0
+ 1 20
spec 6 20 239
+ 1 624
+ 1 632
= 829 5
= 632 0
+ 1 623
+ 1 631
= 833 5
= 631 0
+ 20 1
add0 20
law 837
= 631 2
spec 56 20 239
refl 623
law 841
subst 839 316 20 840 842
subst 835 836 20 838 843
refl 832
law 845
subst 834 623 20 844 846
+ 0 631
= 632 848
spec 52 8 239
refl 624
law 851
subst 849 325 1 850 852
subst 831 832 826 847 853
subst 831 826 20 827 854
refl 828
law 856
subst 830 624 20 855 857
+ 0 632
= 823 859
refl 625
law 861
subst 860 51 1 609 862
subst 825 828 826 858 863
subst 825 826 20 827 864
subst 824 625 20 865 862
mp 764 822 866
subst 619 626 327 763 867
spec 193 20 239
subst 550 617 327 868 869
mp 546 616 870
subst 321 328 319 545 871
refl 305
law 873
subst 320 305 319 872 874
+ 325 322
+ 51 876
+ 319 877
+ 318 876
= 879 318
+ 195 334
+ 340 881
= 882 340
+ 51 881
+ 345 884
= 885 345
imp 883 886
imp 332 887
+ 336 353
+ 333 350
+ 889 890
= 891 8
+ 51 889
+ 51 890
+ 893 894
= 895 360
imp 892 896
imp 332 897
all 898
+ 352 370
+ 349 367
+ 900 901
= 902 8
+ 51 900
+ 51 901
+ 904 905
= 906 213
imp 903 907
imp 365 908
all 909
all 910
* 54 202
+ 912 54
+ 369 913
+ 914 96
= 915 8
+ 51 914
+ 917 388
= 918 213
imp 916 919
imp 365 920
all 921
all 922
all 923
spec 404 318 417
spec 924 876 925
spec 911 1 926
spec 899 318 927
spec 888 0 928
mp 332 929 423
+ 317 322
= 931 317
+ 337 334
= 933 337
+ 51 334
+ 434 935
= 936 434
imp 934 937
imp 428 938
+ 353 350
= 940 8
+ 55 353
+ 51 350
+ 942 943
= 944 443
imp 941 945
imp 428 946
all 947
+ 370 367
= 949 8
+ 55 370
+ 51 367
+ 951 952
= 953 213
imp 950 954
imp 448 955
all 956
all 957
+ 913 96
= 959 8
+ 55 913
+ 961 388
= 962 213
imp 960 963
imp 448 964
all 965
all 966
all 967
spec 477 317 490
spec 968 322 969
spec 958 54 970
spec 948 317 971
spec 939 8 972
mp 428 973 496
+ 501 500
= 975 501
imp 428 976
imp 428 977
= 975 443
imp 737 979
imp 428 980
all 981
= 975 213
imp 737 983
imp 448 984
all 985
all 986
+ 501 388
= 988 213
imp 747 989
imp 448 990
all 991
all 992
all 993
spec 477 54 490
spec 994 1 995
spec 987 54 996
spec 982 54 997
spec 978 20 998
mp 428 999 496
mp 428 1000 496
mp 932 974 1001
mp 880 930 1002
= 1 877
= 306 319
+ 325 340
= 256 1006
= 1 0
+ 1006 0
= 313 1009
imp 1008 1010
imp 1007 1011
= 273 8
+ 273 1
= 1014 11
imp 1008 1015
imp 1013 1016
all 1017
= 292 8
+ 292 20
= 1020 11
imp 183 1021
imp 1019 1022
all 1023
all 1024
spec 190 306 239
spec 1025 1 1026
spec 1018 319 1027
spec 1012 877 1028
= 256 0
+ 54 21
+ 54 184
= 1032 0
+ 315 623
+ 51 1034
+ 622 1035
+ 621 1034
= 1037 318
+ 316 631
+ 630 1039
= 1040 340
+ 51 1039
+ 635 1042
= 1043 345
imp 1041 1044
imp 332 1045
+ 336 643
+ 642 1047
= 1048 8
+ 51 1047
+ 647 1050
= 1051 360
imp 1049 1052
imp 332 1053
all 1054
+ 352 656
+ 655 1056
= 1057 8
+ 51 1056
+ 660 1059
= 1060 213
imp 1058 1061
imp 365 1062
all 1063
all 1064
spec 679 1034 680
spec 1065 1 1066
spec 1055 318 1067
spec 1046 0 1068
mp 332 1069 423
+ 55 631
+ 690 1071
= 1072 434
imp 689 1073
imp 499 1074
+ 55 643
+ 698 1076
= 1077 443
imp 697 1078
imp 499 1079
all 1080
+ 55 656
+ 707 1082
= 1083 213
imp 706 1084
imp 511 1085
all 1086
all 1087
+ 717 519
= 1089 213
imp 716 1090
imp 511 1091
all 1092
all 1093
all 1094
spec 534 620 535
spec 1095 623 1096
spec 1088 54 1097
spec 1081 317 1098
spec 1075 8 1099
mp 499 1100 541
mp 687 1101 761
mp 1038 1070 1102
= 21 1035
= 184 0
= 1032 769
imp 1105 1106
imp 767 1107
= 206 0
+ 54 206
= 1110 11
imp 1109 1111
imp 773 1112
all 1113
spec 784 21 785
spec 1114 622 1115
spec 1108 1035 1116
mp 765 1117 821
+ 625 324
+ 624 323
= 1120 1034
+ 632 335
= 1122 1039
+ 636 342
= 1124 1042
imp 1123 1125
imp 332 1126
+ 644 351
= 1128 8
+ 648 357
= 1130 360
imp 1129 1131
imp 332 1132
all 1133
+ 657 368
= 1135 8
+ 661 374
= 1137 213
imp 1136 1138
imp 365 1139
all 1140
all 1141
+ 912 1
+ 366 1143
+ 1144 96
= 1145 8
+ 51 1144
+ 1147 388
= 1148 213
imp 1146 1149
imp 365 1150
all 1151
all 1152
all 1153
spec 404 624 417
spec 1154 323 1155
spec 1142 1 1156
spec 1134 1034 1157
spec 1127 0 1158
mp 332 1159 423
+ 623 322
= 1161 623
+ 631 334
= 1163 631
+ 691 431
= 1165 1071
imp 1164 1166
imp 499 1167
+ 643 350
= 1169 8
+ 699 440
= 1171 443
imp 1170 1172
imp 499 1173
all 1174
+ 656 367
= 1176 8
+ 708 451
= 1178 213
imp 1177 1179
imp 511 1180
all 1181
all 1182
+ 1143 96
= 1184 8
+ 51 1143
+ 1186 519
= 1187 213
imp 1185 1188
imp 511 1189
all 1190
all 1191
all 1192
spec 534 623 535
spec 1193 322 1194
spec 1183 54 1195
spec 1175 623 1196
spec 1168 8 1197
mp 499 1198 541
+ 732 500
= 1200 732
imp 332 1201
imp 428 1202
= 331 8
= 1200 443
imp 1204 1205
imp 428 1206
all 1207
= 1200 213
imp 1204 1209
imp 448 1210
all 1211
all 1212
+ 732 388
= 1214 213
imp 518 1215
imp 448 1216
all 1217
all 1218
all 1219
spec 477 1 490
spec 1220 1 1221
spec 1213 54 1222
spec 1208 1 1223
spec 1203 20 1224
mp 428 1225 496
mp 332 1226 423
mp 1162 1199 1227
mp 1121 1160 1228
= 96 823
+ 823 0
= 184 1231
imp 183 1232
imp 1230 1233
= 206 11
imp 768 1235
imp 560 1236
all 1237
= 203 8
+ 203 20
= 1240 11
imp 183 1241
imp 1239 1242
all 1243
all 1244
spec 190 20 239
spec 1245 8 1246
spec 1238 625 1247
spec 1234 324 1248
mp 764 1249 866
mp 547 1250 615
subst 1105 1119 1035 1229 1251
mp 1104 1118 1252
subst 1033 1036 319 1103 1253
spec 193 21 239
subst 1030 1031 319 1254 1255
mp 1005 1029 1256
= 1 876
= 1 791
imp 1008 1259
spec 199 1 794
spec 1260 876 1261
= 1 322
= 1 196
imp 1008 1264
spec 803 1 804
spec 1265 322 1266
= 1 1
= 1 800
imp 1008 1269
spec 813 1 814
spec 1270 1 1271
refl 1
law 1273
mp 1268 1272 1274
mp 1263 1267 1275
mp 1258 1262 1276
mp 1004 1257 1277
subst 314 878 319 1003 1278
subst 314 319 305 875 1279
mp 311 312 1280
intro 1281
mp 272 309 1282
= 97 111
imp 1284 83
all 1285
imp 1286 83
+ 111 8
= 280 1288
imp 1289 83
all 1290
imp 1291 83
imp 247 1292
imp 1287 1293
= 112 203
imp 1295 83
all 1296
imp 1297 83
+ 203 8
= 118 1299
imp 1300 83
all 1301
imp 1302 83
imp 92 1303
imp 1298 1304
all 1305
+ 203 0
= 1307 96
imp 1308 83
all 1309
imp 1310 83
+ 1240 0
= 1312 119
imp 1313 83
all 1314
imp 1315 83
imp 92 1316
imp 1311 1317
all 1318
all 1319
spec 128 8 239
spec 1320 20 1321
spec 1306 130 1322
spec 1294 8 1323
mp 236 1324 239
mp 229 1325 239
mp 268 1283 1326
mp 261 262 1327
intro 1328
mp 241 255 1329
mp 236 239 1330
mp 237 240 1331
intro 1332
imp 238 83
imp 232 1334
mp 238 239 239
intro 1336
intro 1337
mp 1335 239 1338
intro 1339
dne 1340
mp 238 1333 1341
intro 1342
mp 232 239 239
intro 1344
intro 1345
mp 1335 239 1346
intro 1347
dne 1348
mp 232 1343 1349
intro 1350
intro 1351
gen 1352
gen 1353
gen 1354
intro 1355
v n7
* 1357 8
+ 1358 203
* 202 8
+ 1360 111
+ 1359 1361
= 1362 0
* 204 0
+ 1364 206
+ 1357 202
* 1366 8
+ 1367 291
= 1368 0
+ 70 206
* 96 8
+ 1371 291
+ 1371 0
= 1372 1373
refl 1370
law 1375
subst 1374 206 8 239 1376
+ 64 291
= 1368 1378
refl 1365
law 1380
subst 1379 204 20 239 1381
subst 1369 1370 213 1377 1382
* 0 203
* 0 202
+ 96 111
+ 1385 1386
+ 1384 1387
= 0 1368
+ 1384 1385
+ 1390 1386
* 8 202
* 8 1357
+ 1392 1393
+ 1394 0
+ 1393 0
+ 1392 1396
= 1395 1397
* 20 1357
+ 1399 8
+ 1400 0
+ 1399 11
= 1401 1402
all 1403
spec 26 1384 239
spec 1404 1385 1405
spec 1398 1386 1406
+ 1390 206
+ 1394 291
= 1409 1395
+ 0 203
= 1307 1411
spec 18 111 239
spec 1412 96 1413
refl 1408
law 1415
subst 1410 206 1386 1414 1416
+ 0 291
= 1368 1418
= 1367 0
+ 203 202
* 1421 0
+ 202 1357
* 1423 8
= 1424 0
+ 210 208
+ 1360 1358
= 1427 0
+ 1384 208
+ 1392 1358
+ 1392 0
= 1430 1431
* 1357 0
* 0 1357
= 1433 1434
spec 66 202 239
spec 1435 0 1436
refl 1429
law 1438
subst 1432 208 1385 1437 1439
+ 0 1358
= 1427 1441
= 208 1385
spec 66 203 239
spec 1443 0 1444
refl 1426
law 1446
subst 1442 210 1384 1445 1447
subst 1428 1429 1390 1440 1448
* 1423 0
+ 208 1433
= 1450 1451
+ 1357 8
* 1453 0
+ 1433 59
= 1454 1455
all 1456
spec 80 203 239
spec 1457 202 1458
spec 1452 0 1459
subst 1425 1426 1390 1449 1460
= 1367 64
+ 1357 0
+ 0 1357
= 1463 1464
spec 18 202 239
spec 1465 203 1466
refl 1364
law 1468
subst 1462 204 1421 1467 1469
subst 1420 1422 1390 1461 1470
subst 1419 1364 1390 1471 1381
subst 1369 1408 1391 1417 1472
subst 1369 1391 1388 1407 1473
subst 1389 1365 1388 1474 1381
+ 1385 111
+ 1384 96
+ 1476 1477
+ 1393 203
+ 1392 111
+ 1479 1480
= 1481 0
+ 1384 1386
+ 1385 1483
+ 1393 1431
= 1485 1397
v n8
* 20 1487
+ 1488 11
+ 1488 0
+ 8 1490
= 1489 1491
all 1492
spec 37 1385 239
spec 1493 1384 1494
spec 1486 1386 1495
+ 111 1477
+ 1385 1497
+ 203 1480
+ 1393 1499
= 1500 1396
= 1499 0
+ 1384 206
+ 1392 291
= 1504 1431
refl 1503
law 1506
subst 1505 206 1386 1414 1507
+ 203 1431
+ 1392 1307
= 1509 1510
+ 202 11
+ 202 0
+ 8 1513
= 1512 1514
all 1515
spec 37 111 239
spec 1516 1384 1517
spec 1511 96 1518
subst 1502 1503 1483 1508 1519
refl 1498
law 1521
subst 1501 1497 1483 1520 1522
+ 1479 0
+ 1393 1307
= 1524 1525
+ 1488 8
+ 1527 0
= 1528 1489
all 1529
spec 26 1385 239
spec 1530 111 1531
spec 1526 1477 1532
subst 1482 1498 1484 1523 1533
subst 1482 1484 1388 1496 1534
+ 1476 211
+ 1479 1361
= 1537 1524
+ 0 111
= 1361 1539
refl 211
law 1541
subst 1540 210 1384 1445 1542
refl 1536
law 1544
subst 1538 211 1477 1543 1545
+ 0 1361
= 1362 1547
= 1359 1411
refl 209
law 1550
subst 1549 208 1385 1437 1551
refl 212
law 1553
subst 1548 209 1476 1552 1554
subst 1363 1536 1478 1546 1555
subst 1363 1478 1388 1535 1556
subst 1363 1388 1365 1475 1557
subst 1363 1365 213 1383 1558
intro 1559
intro 1560
gen 1561
gen 1562
gen 1563
gen 1564
gen 1565
gen 1566
gen 1567
mp 223 1356 1568
intro 1569
+ 333 8
= 0 1571
= 1571 0
spec 6 0 239
= 1571 16
refl 196
law 1576
subst 1575 195 1 588 1577
subst 1573 5 0 1574 1578
subst 1572 196 0 1579 1577
subst 183 0 196 1580 239
intro 1581
gen 1582
gen 1583
gen 1584
mp 201 1570 1585
intro 1586
= 9 0
spec 18 0 239
spec 17 54 1589
+ 8 54
= 0 1591
= 1591 0
s 2
s 578
= 1595 147
add0 0
law 1597
refl 1594
law 1599
subst 1596 2 0 1598 1600
addS 0 1
law 1602
subst 1593 1594 147 1601 1603
refl 230
law 1605
subst 1592 230 147 1604 1606
subst 1588 230 192 1590 1607
gen 1608
mp 194 1587 1609
intro 1610
+ 8 20
+ 20 96
= 1613 28
refl 1612
law 1615
subst 1614 20 0 239 1616
+ 0 96
= 206 1618
refl 184
law 1620
subst 1619 96 8 239 1621
subst 1109 1612 11 1617 1622
intro 1623
intro 1624
gen 1625
gen 1626
gen 1627
gen 1628
mp 191 1611 1629
intro 1630
imp 158 83
spec 176 0 239
spec 175 8 1633
mp 1632 1634 239
mp 166 239 1635
intro 1636
dne 1637
intro 1638
gen 1639
gen 1640
mp 181 1631 1641
intro 1642
imp 237 83
spec 169 0 239
spec 168 8 1645
imp 105 83
= 11 96
imp 1648 83
all 1649
imp 1650 83
imp 1647 1651
spec 160 8 239
spec 1652 0 1653
mp 154 1654 239
mp 158 1646 1655
imp 183 105
spec 94 8 239
spec 1657 0 1658
refl 0
law 1660
subst 237 0 8 239 1661
mp 88 1659 1662
mp 92 239 1663
intro 1664
mp 1644 1656 1665
intro 1666
gen 1667
gen 1668
mp 177 1643 1669
intro 1670
spec 152 0 239
mp 146 1672 239
= 243 96
imp 1674 83
all 1675
imp 1676 83
spec 1675 0 239
+ 242 8
= 1679 0
= 0 96
= 0 117
refl 119
law 1683
subst 1682 119 20 239 1684
refl 20
law 1686
subst 1681 20 119 1685 1687
= 1679 112
= 0 20
refl 8
law 1691
subst 1690 8 147 239 1692
+ 54 1618
+ 96 147
+ 111 9
= 0 1696
= 1696 0
+ 96 192
+ 54 8
+ 111 1700
= 1701 0
+ 54 97
+ 54 1288
= 1704 192
= 112 1539
spec 18 96 239
spec 1706 0 1707
refl 1703
law 1709
subst 1705 97 1618 1708 1710
+ 111 192
+ 54 112
= 1712 1713
+ 203 11
+ 8 1307
= 1715 1716
all 1717
spec 37 96 239
spec 1718 54 1719
spec 1714 0 1720
subst 1702 1703 1694 1711 1721
= 1696 112
refl 1695
law 1724
subst 1723 147 192 1608 1725
subst 1698 1699 1694 1722 1726
subst 1697 1695 1694 1727 1725
+ 618 0
+ 775 8
= 1730 0
+ 775 0
= 1732 1713
+ 1700 0
+ 54 11
= 1734 1735
all 1736
spec 26 54 239
spec 1737 96 1738
spec 1733 0 1739
subst 1731 1703 1694 1711 1740
= 1679 16
+ 96 54
spec 1706 54 1707
+ 111 54
= 0 1745
= 1745 0
+ 96 1
s 1748
+ 111 1
s 1750
= 1751 147
add0 96
law 1753
refl 1749
law 1755
subst 1752 1748 96 1754 1756
addS 96 1
law 1758
subst 1747 1749 224 1757 1759
refl 1743
law 1761
subst 1746 1743 224 1760 1762
subst 555 1743 618 1744 1763
refl 225
law 1765
subst 1742 224 618 1764 1766
subst 1680 1729 1694 1741 1767
subst 1680 1694 1695 1728 1768
subst 1689 147 8 1693 1769
subst 1680 119 20 1688 1770
mp 226 1678 1771
intro 1772
mp 1677 239 1773
intro 1774
gen 1775
mp 150 1673 1776
intro 1777
dne 1778
mp 229 239 1779
intro 1780
= 96 97
subst 237 0 1 239 1661
= 0 1748
refl 836
law 1785
subst 1784 836 20 838 1786
subst 1782 1 0 1783 1787
subst 768 28 8 239 1788
mp 40 239 1789
intro 1790
dne 1791
mp 229 239 1792
intro 1793
mp 146 1781 1794
intro 1795
dne 1796
mp 229 239 1797
intro 1798
gen 1799
mp 91 239 1800
intro 1801
dne 1802
intro 1803
intro 1804
gen 1805
gen 1806
mp 170 1671 1807
intro 1808
= 11 130
imp 1810 83
all 1811
imp 1812 83
imp 178 1813
all 1814
imp 160 1815
all 1816
imp 86 83
= 11 1
imp 1819 83
all 1820
imp 1821 83
imp 1818 1822
all 1823
ind 160
spec 86 0 239
mp 86 239 1826
intro 1827
dne 1828
intro 1829
gen 1830
mp 1824 1825 1831
= 28 224
imp 1833 83
all 1834
imp 1835 83
= 11 242
imp 1837 83
all 1838
imp 1839 83
spec 137 0 239
spec 136 20 1841
= 112 8
imp 1843 83
all 1844
imp 1845 83
imp 1846 83
imp 1847 252
spec 1848 0 239
= 243 9
imp 1850 83
all 1851
imp 1852 83
imp 1846 1853
spec 137 20 239
spec 1854 0 1855
mp 105 1856 239
subst 247 147 8 1693 1857
mp 229 239 1858
intro 1859
mp 1647 1849 1860
mp 1651 1842 1861
subst 1840 147 8 1693 1862
mp 1836 239 1863
intro 1864
gen 1865
mp 150 1673 1866
intro 1867
dne 1868
mp 1813 239 1869
intro 1870
= 11 224
imp 1872 83
all 1873
imp 1874 83
spec 86 9 239
subst 1875 1 0 1783 1876
mp 1813 239 1877
intro 1878
mp 146 1871 1879
intro 1880
dne 1881
intro 1882
gen 1883
intro 1884
gen 1885
mp 1817 1832 1886
mp 161 1809 1887
intro 1888
= 147 1
imp 1890 83
= 9 147
imp 1892 83
all 1893
imp 1894 83
imp 1891 1895
imp 152 1896
all 1897
imp 1268 83
= 1 147
imp 1900 83
all 1901
imp 1902 83
imp 1899 1903
ind 152
mp 1268 239 1274
intro 1906
dne 1907
intro 1908
mp 1904 1905 1909
= 147 147
spec 1893 0 239
refl 147
law 1913
mp 1911 1912 1914
intro 1915
intro 1916
intro 1917
gen 1918
mp 1898 1910 1919
mp 153 1889 1920
intro 1921
nz 0
law 1923
+ 8 147
= 1925 578
+ 0 9
= 1927 2
= 9 1
imp 1928 1929
+ 0 130
= 1931 16
= 130 8
imp 1932 1933
all 1934
spec 49 147 239
spec 1935 1 1936
spec 1930 8 1937
+ 20 9
= 1939 0
+ 130 8
= 1941 0
= 0 836
refl 578
law 1944
subst 1943 578 8 580 1945
subst 1942 8 578 1946 239
+ 54 16
= 0 1941
+ 617 8
= 1950 0
= 1031 192
= 28 45
spec 18 8 239
spec 1953 0 1954
refl 1735
law 1956
subst 1952 11 16 1955 1957
+ 617 0
+ 54 28
= 1959 1960
spec 1737 8 1738
spec 1961 0 1962
subst 1951 1735 1948 1958 1963
= 1941 16
= 130 0
spec 1953 54 1954
+ 20 54
= 0 1968
= 1968 0
s 836
= 1971 147
refl 1595
law 1973
subst 1972 578 8 580 1974
addS 8 1
law 1976
subst 1970 1595 9 1975 1977
refl 1591
law 1979
subst 1969 1591 9 1978 1980
subst 1966 1591 1700 1967 1981
refl 10
law 1983
subst 1965 9 1700 1982 1984
subst 1942 1734 1948 1964 1985
subst 1949 10 1948 1986 1984
+ 8 192
+ 20 1700
= 1989 0
+ 20 192
= 1991 1960
+ 96 11
+ 8 97
= 1993 1994
all 1995
spec 37 8 239
spec 1996 54 1997
spec 1992 0 1998
subst 1990 1735 1948 1958 1999
= 1939 28
refl 1925
law 2002
subst 2001 147 192 1608 2003
subst 1940 1988 1948 2000 2004
subst 1940 1948 10 1987 2005
subst 1940 10 578 1947 2006
mp 1926 1938 2007
mp 1890 1924 2008
mp 83 239 2009
intro 2010
gen 2011
mp 141 239 2012
intro 2013
dne 2014
intro 2015
gen 2016
mp 144 1922 2017
intro 2018
= 225 130
imp 2020 83
all 2021
imp 2022 83
spec 2021 0 239
+ 224 8
= 2025 147
= 0 119
refl 28
law 2028
subst 2027 28 8 239 2029
subst 1690 8 28 2030 1692
= 2025 0
+ 54 45
s 28
s 119
= 0 2035
= 2035 0
+ 45 54
+ 8 96
+ 2039 54
= 2040 0
+ 0 617
= 1988 1735
spec 37 0 239
spec 36 54 2044
spec 2043 20 2045
+ 0 1968
+ 8 1743
= 2048 11
= 97 1618
spec 18 20 239
spec 2050 54 2051
refl 2047
law 2053
subst 2049 1968 617 2052 2054
+ 2039 0
= 2056 1994
spec 26 0 239
spec 25 20 2058
spec 2057 54 2059
subst 2041 2047 2042 2055 2060
subst 2041 2042 2033 2046 2061
s 45
= 0 2040
+ 45 1
s 2065
+ 2039 1
s 2067
= 2068 147
add0 45
law 2070
refl 2066
law 2072
subst 2069 2065 45 2071 2073
addS 45 1
law 2075
subst 2041 2066 2063 2074 2076
refl 2038
law 2078
subst 2064 2038 2063 2077 2079
= 2035 147
spec 2050 0 2051
refl 2034
law 2083
subst 2081 28 45 2082 2084
subst 2037 2063 2038 2080 2085
subst 2037 2038 2033 2062 2086
subst 2036 2034 2033 2087 2084
+ 618 8
= 2089 0
+ 54 119
= 2091 192
refl 1960
law 2093
subst 2092 28 45 2082 2094
= 1729 1703
spec 1737 20 1738
spec 2096 0 2097
subst 2090 1960 2033 2095 2098
= 2025 16
= 0 1743
= 1743 0
= 1749 147
refl 1971
law 2104
subst 2103 836 20 838 2105
addS 20 1
law 2107
subst 2102 1971 130 2106 2108
refl 1968
law 2110
subst 2101 1968 130 2109 2111
subst 550 1968 617 2052 2112
refl 131
law 2114
subst 2100 130 617 2113 2115
subst 2032 1959 2033 2099 2116
subst 2032 2033 2034 2088 2117
subst 2026 28 8 2031 2118
mp 132 2024 2119
intro 2120
mp 2023 239 2121
intro 2122
gen 2123
mp 91 239 2124
intro 2125
dne 2126
intro 2127
gen 2128
gen 2129
mp 138 2019 2130
intro 2131
+ 203 96
+ 2133 0
= 2134 117
imp 2135 83
all 2136
imp 2137 83
+ 202 111
+ 2139 0
= 2140 2133
imp 2141 83
all 2142
imp 2143 83
+ 2133 11
= 2145 117
spec 2142 11 239
+ 2139 21
= 2148 1618
= 0 203
+ 202 20
= 0 2151
refl 1299
law 2153
subst 2152 1299 111 239 2154
refl 111
law 2156
subst 2150 111 1299 2155 2157
+ 2151 0
= 2148 2159
= 0 1288
refl 97
law 2162
subst 2161 97 20 239 2163
subst 1681 20 97 2164 1687
= 2148 0
+ 96 203
+ 8 2167
+ 0 2168
+ 1299 97
+ 2151 1288
= 0 2171
= 2171 0
+ 8 203
+ 2174 1618
+ 20 202
+ 8 111
+ 2176 2177
= 2178 0
+ 0 2167
+ 8 2180
spec 1996 0 1997
spec 35 2167 2182
+ 203 1618
+ 8 2184
+ 202 2177
+ 20 2186
= 2187 28
= 2186 0
+ 0 2133
+ 8 2139
= 2191 11
+ 0 202
= 1513 2193
spec 18 203 239
spec 2194 96 2195
refl 2190
law 2197
subst 2192 2133 2167 2196 2198
+ 1357 11
+ 8 1463
= 2200 2201
all 2202
spec 37 203 239
spec 2203 0 2204
spec 1515 96 2205
subst 2189 2190 2180 2199 2206
refl 2185
law 2208
subst 2188 2184 2180 2207 2209
+ 2176 0
+ 20 1513
= 2211 2212
+ 119 0
= 2214 1993
all 2215
spec 26 8 239
spec 2216 203 2217
spec 2213 1618 2218
subst 2179 2185 2181 2210 2219
subst 2179 2181 2169 2183 2220
+ 2174 97
+ 2176 1288
= 2223 2211
refl 2222
law 2225
subst 2224 97 1618 1708 2226
+ 0 1288
= 2171 2228
spec 2194 8 2195
refl 2170
law 2231
subst 2229 1299 2174 2230 2232
subst 2173 2222 2175 2227 2233
subst 2173 2175 2169 2221 2234
subst 2172 2170 2169 2235 2232
+ 2167 16
+ 111 202
+ 2238 1612
= 2239 0
+ 0 2174
+ 96 2241
+ 8 2176
+ 111 2243
= 2244 0
+ 96 2174
+ 0 2246
+ 111 2176
+ 8 2248
= 2249 11
+ 111 28
+ 20 112
= 2251 2252
spec 1718 8 1719
spec 2253 203 2254
refl 2247
law 2256
subst 2250 2246 2168 2255 2257
+ 111 11
+ 8 112
= 2259 2260
spec 1718 0 1719
spec 2261 2174 2262
subst 2245 2247 2169 2258 2263
+ 203 16
+ 96 2265
+ 202 1612
+ 111 2267
= 2268 112
= 2267 0
+ 0 1299
+ 8 2151
= 2272 11
refl 2271
law 2274
subst 2273 1299 2174 2230 2275
spec 1515 8 2205
subst 2270 2271 2241 2276 2277
refl 2266
law 2279
subst 2269 2265 2241 2278 2280
+ 2238 0
+ 111 1513
= 2282 2283
+ 1299 0
= 2285 1715
all 2286
spec 26 96 239
spec 2287 203 2288
spec 2284 16 2289
subst 2240 2266 2242 2281 2290
subst 2240 2242 2169 2264 2291
+ 2167 11
+ 2238 21
= 2294 2282
refl 2293
law 2296
subst 2295 11 16 1955 2297
+ 0 21
= 2148 2299
refl 2145
law 2301
subst 2300 2133 2167 2196 2302
subst 2166 2293 2237 2298 2303
subst 2166 2237 2169 2292 2304
subst 2166 2169 2170 2236 2305
subst 2160 97 20 2165 2306
subst 2149 1299 111 2158 2307
mp 2146 2147 2308
intro 2309
mp 2144 239 2310
intro 2311
gen 2312
mp 100 239 2313
intro 2314
dne 2315
mp 2138 239 2316
intro 2317
gen 2318
mp 115 239 2319
intro 2320
dne 2321
intro 2322
intro 2323
gen 2324
gen 2325
gen 2326
gen 2327
mp 129 2132 2328
intro 2329
= 112 20
imp 2331 83
all 2332
imp 2333 83
= 2259 20
spec 1309 11 239
+ 203 21
= 2337 0
= 2337 16
= 0 111
= 0 1240
refl 1288
law 2342
subst 2341 1288 96 239 2343
refl 96
law 2345
subst 2340 96 1288 2344 2346
+ 0 2177
+ 1288 0
+ 1240 8
= 0 2350
= 2350 0
+ 2177 0
+ 20 203
+ 2354 8
= 2355 0
+ 8 1539
spec 35 111 2182
+ 20 1299
= 2359 28
spec 1412 0 1413
refl 2260
law 2362
subst 2360 112 1539 2361 2363
+ 2354 0
+ 20 1307
= 2365 2366
spec 2216 111 2217
spec 2367 0 2368
subst 2356 2260 2357 2364 2369
subst 2356 2357 2348 2358 2370
= 2350 16
spec 1412 8 1413
refl 2349
law 2374
subst 2372 1288 2177 2373 2375
subst 2352 2353 2348 2371 2376
subst 2351 2349 2348 2377 2375
+ 111 16
+ 203 1612
= 2380 0
+ 8 1240
= 2382 11
refl 2228
law 2384
subst 2383 1288 2177 2373 2385
spec 1516 0 1517
spec 1717 8 2387
subst 2381 2228 2348 2386 2388
= 2337 1307
refl 2259
law 2391
subst 2390 11 16 1955 2392
subst 2338 2379 2348 2389 2393
subst 2338 2348 2349 2378 2394
subst 2339 1288 96 2347 2395
subst 2338 97 20 2165 2396
mp 2335 2336 2397
intro 2398
mp 1311 239 2399
intro 2400
gen 2401
mp 100 239 2402
intro 2403
dne 2404
mp 2334 239 2405
intro 2406
gen 2407
mp 100 239 2408
intro 2409
dne 2410
intro 2411
intro 2412
gen 2413
gen 2414
gen 2415
mp 110 2330 2416
intro 2417
= 578 0
spec 90 1 239
= 836 0
subst 2421 8 0 239 580
mp 2419 2420 2422
intro 2423
intro 2424
gen 2425
gen 2426
mp 95 2418 2427
intro 2428
spec 84 0 239
mp 6 2430 1574
intro 2431
gen 2432
mp 87 2429 2433
intro 2434
* 184 8
= 2436 0
* 0 21
* 8 184
= 2439 0
* 0 20
+ 2441 64
* 8 96
* 8 20
+ 2443 2444
= 2445 0
+ 70 64
+ 1371 2444
= 2448 1373
spec 66 0 239
spec 65 8 2450
refl 2447
law 2452
subst 2449 64 59 2451 2453
+ 0 2444
= 2445 2455
spec 65 20 2450
refl 2442
law 2458
subst 2456 2441 70 2457 2459
subst 2446 2447 77 2454 2460
* 8 97
+ 2443 59
= 2462 2463
spec 74 0 239
spec 73 20 2465
spec 2464 8 2466
subst 2440 2442 77 2461 2467
* 184 0
* 0 184
= 2469 2470
spec 66 21 239
spec 2471 0 2472
subst 2437 2438 77 2468 2473
gen 2474
gen 2475
gen 2476
mp 81 2435 2477
intro 2478
* 20 1925
* 20 147
+ 69 2481
= 2480 2482
imp 72 2483
all 2484
* 8 2
* 8 1
+ 59 2487
= 2486 2488
ind 72
* 20 578
= 2491 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2495 2496
* 20 1
= 0 2498
mul0 8
law 2500
refl 2487
law 2502
subst 2499 2487 1 2501 2503
refl 2494
law 2505
subst 2497 1 2487 2504 2506
= 0 2495
add0 59
law 2509
subst 2508 2494 59 2510 2506
subst 2493 2494 2488 2507 2511
= 2491 70
refl 2486
law 2514
subst 2513 2 0 1598 2515
subst 2492 59 2488 2512 2516
mp 2489 2490 2517
* 96 1939
= 2519 0
* 20 12
* 96 306
= 2522 0
+ 68 20
* 96 21
+ 2525 96
= 2526 0
+ 71 20
* 96 20
+ 2529 1371
+ 2530 96
= 2531 0
+ 70 20
+ 69 2533
+ 1371 96
+ 2529 2535
+ 2529 0
= 2536 2537
* 96 9
= 0 2539
mulS 20 0
law 2541
refl 2481
law 2543
subst 2540 2481 2533 2542 2544
refl 2534
law 2546
subst 2538 2533 2481 2545 2547
+ 2530 0
+ 2529 1373
= 2549 2550
* 111 96
+ 2552 8
+ 2553 0
+ 2552 11
= 2554 2555
all 2556
spec 26 69 239
spec 2557 70 2558
spec 2551 20 2559
subst 2532 2534 2482 2548 2560
= 2526 1618
refl 2524
law 2563
subst 2562 68 71 239 2564
subst 2527 2528 2482 2561 2565
mulS 20 11
law 2567
subst 2523 2524 2482 2566 2568
* 96 0
= 2519 2570
addS 8 0
law 2572
refl 2480
law 2574
subst 2571 1925 12 2573 2575
subst 2520 2521 2482 2569 2576
intro 2577
gen 2578
mp 2485 2518 2579
gen 2580
gen 2581
mp 75 2479 2582
intro 2583
* 8 147
* 147 8
= 2585 2586
imp 65 2587
all 2588
* 0 1
= 2590 51
ind 65
= 2487 0
= 0 325
refl 51
law 2595
subst 2594 51 1 609 2596
mul0 0
law 2598
subst 2593 1 51 2597 2599
mp 2591 2592 2600
* 20 9
= 2602 0
+ 59 8
+ 69 20
= 2605 0
+ 64 8
* 9 20
= 0 2608
spec 62 0 239
spec 61 8 2610
refl 2586
law 2612
subst 2609 2586 2607 2611 2613
= 2605 45
refl 2604
law 2616
subst 2615 59 64 239 2617
subst 2606 2607 2586 2614 2618
mulS 8 0
law 2620
subst 2603 2604 2586 2619 2621
intro 2622
gen 2623
mp 2589 2601 2624
gen 2625
mp 67 2584 2626
intro 2627
* 9 147
+ 2585 147
= 2629 2630
imp 61 2631
all 2632
* 147 1
+ 2590 1
= 2634 2635
ind 61
* 9 1
= 2638 0
+ 2487 1
= 0 2640
add0 2590
law 2642
refl 2635
law 2644
subst 2641 2635 2590 2643 2645
= 0 2487
refl 2590
law 2648
subst 2647 2590 1 2599 2649
subst 1008 2590 2635 2646 2650
mul0 147
law 2652
subst 2639 1 2635 2651 2653
mp 2636 2637 2654
* 130 9
= 2656 0
+ 58 9
* 130 8
+ 2659 130
= 2660 0
+ 60 9
+ 69 8
+ 2663 130
= 2664 0
+ 60 8
s 2666
+ 2663 20
s 2668
= 2669 0
+ 2604 0
s 2671
+ 2605 8
s 2673
= 2674 0
+ 2604 147
+ 2605 9
= 2677 1927
= 0 2602
refl 2585
law 2680
subst 2679 2585 2604 2621 2681
refl 2676
law 2683
subst 2678 2604 2585 2682 2684
= 0 2677
addS 2604 0
law 2687
subst 2686 2676 2672 2688 2684
subst 2675 2676 2630 2685 2689
= 2669 147
+ 2663 0
+ 2496 8
= 2692 2693
+ 2529 8
+ 2695 0
+ 2537 8
= 2696 2697
all 2698
spec 32 59 239
spec 2699 0 2700
spec 2694 8 2701
refl 2667
law 2703
subst 2691 2666 2671 2702 2704
subst 2670 2672 2630 2690 2705
addS 60 8
law 2707
subst 2665 2667 2630 2706 2708
= 2660 1931
refl 2658
law 2711
subst 2710 58 60 239 2712
subst 2661 2662 2630 2709 2713
mulS 9 0
law 2715
subst 2657 2658 2630 2714 2716
intro 2717
gen 2718
mp 2633 2655 2719
gen 2720
mp 63 2628 2721
intro 2722
* 54 147
= 2724 147
imp 56 2725
all 2726
* 54 1
= 2728 1
ind 56
mul0 54
law 2731
mp 2729 2730 2732
* 54 9
= 2734 0
+ 315 54
= 2736 0
s 732
+ 315 1
s 2739
= 2740 0
s 55
s 315
= 2743 147
refl 2742
law 2745
subst 2744 55 0 239 2746
= 2740 147
add0 55
law 2749
refl 2738
law 2751
subst 2748 732 55 2750 2752
subst 2741 2742 147 2747 2753
addS 55 1
law 2755
subst 2737 2738 147 2754 2756
mulS 54 0
law 2758
subst 2735 501 147 2757 2759
intro 2760
gen 2761
mp 2727 2733 2762
mp 57 2723 2763
intro 2764
* 1 147
= 2766 1
imp 52 2767
all 2768
* 1 1
= 2770 1
ind 52
mul0 1
law 2773
mp 2771 2772 2774
* 1 9
= 2776 0
+ 325 1
= 2778 0
add0 51
law 2780
subst 2779 51 1 239 2781
mulS 1 0
law 2783
subst 2777 500 1 2782 2784
intro 2785
gen 2786
mp 2769 2775 2787
mp 53 2765 2788
intro 2789
= 97 28
= 96 20
imp 2791 2792
= 112 11
imp 2794 560
all 2795
spec 43 20 239
spec 2796 8 2797
spec 2793 0 2798
= 119 0
= 2039 0
spec 17 8 1589
subst 2801 16 11 2802 239
subst 2800 45 11 2803 2082
mp 39 2799 2804
intro 2805
gen 2806
gen 2807
gen 2808
mp 50 2790 2809
intro 2810
+ 20 147
= 2812 1925
imp 2813 40
imp 41 2814
all 2815
= 578 2
imp 2817 88
ind 41
subst 2421 2 0 1598 239
subst 183 578 0 2820 1946
intro 2821
mp 2818 2819 2822
= 2034 12
inj 28 11
law 2825
+ 96 9
= 2827 0
subst 2828 1925 12 2573 239
= 0 2827
addS 20 0
law 2831
refl 2812
law 2833
subst 2830 2812 2034 2832 2834
subst 2037 2812 12 2829 2835
mp 2824 2826 2836
mp 39 239 2837
intro 2838
intro 2839
gen 2840
mp 2816 2823 2841
gen 2842
gen 2843
mp 44 2811 2844
intro 2845
+ 96 21
= 2847 0
+ 184 8
= 2849 0
+ 1612 0
+ 1613 0
+ 20 97
= 2852 2853
spec 2216 20 2217
spec 2854 0 2855
= 2849 16
spec 2050 8 2051
refl 22
law 2859
subst 2857 21 1612 2858 2860
subst 2850 2851 34 2856 2861
= 0 2849
+ 184 0
+ 96 28
= 2864 2865
= 2349 2259
all 2867
spec 26 20 239
spec 2868 8 2869
spec 2866 0 2870
subst 2863 22 23 2871 2860
subst 2848 22 34 2862 2872
gen 2873
gen 2874
gen 2875
mp 38 2846 2876
intro 2877
+ 20 16
+ 119 20
= 0 2880
spec 2868 0 2869
spec 2215 8 2882
refl 29
law 2884
subst 2881 29 2879 2883 2885
= 2847 97
refl 23
law 2888
subst 2887 11 16 1955 2889
subst 2848 2879 29 2886 2890
subst 2850 23 29 2891 2871
gen 2892
gen 2893
gen 2894
mp 33 2878 2895
intro 2896
+ 21 147
+ 20 1925
= 2898 2899
imp 24 2900
all 2901
+ 11 1
+ 8 2
= 2903 2904
ind 24
+ 21 1
= 2907 0
= 21 28
= 0 578
refl 2
law 2911
subst 2910 2 0 1598 2912
refl 11
law 2914
subst 2909 0 2 2913 2915
add0 11
law 2917
subst 2908 11 2904 2916 2918
mp 2905 2906 2919
+ 184 9
= 2921 0
s 22
s 2849
= 2924 0
s 23
s 2847
= 2927 0
+ 20 12
+ 96 306
= 2930 97
= 0 1939
subst 2932 1925 12 2573 2003
refl 2929
law 2934
subst 2931 12 1925 2933 2935
= 0 2930
addS 20 11
law 2938
subst 2937 2929 2926 2939 2935
subst 2928 2929 2899 2936 2940
= 2924 147
refl 2923
law 2943
subst 2942 22 23 239 2944
subst 2925 2926 2899 2941 2945
addS 21 0
law 2947
subst 2922 2923 2899 2946 2948
intro 2949
gen 2950
mp 2902 2920 2951
gen 2952
gen 2953
mp 27 2897 2954
intro 2955
+ 147 8
= 1925 2957
imp 17 2958
all 2959
= 2 5
ind 17
= 0 572
refl 5
law 2964
subst 2963 5 0 1574 2965
subst 2419 0 5 2966 1598
mp 2961 2962 2967
= 306 0
s 16
+ 9 20
= 0 2971
spec 14 0 239
spec 13 8 2973
refl 2957
law 2975
subst 2972 2957 2970 2974 2976
= 306 147
refl 12
law 2979
subst 2978 11 16 239 2980
subst 2969 2970 2957 2977 2981
subst 1940 12 2957 2982 2573
intro 2983
gen 2984
mp 2960 2968 2985
gen 2986
mp 19 2956 2987
intro 2988
+ 9 147
s 1925
= 2990 2991
imp 13 2992
all 2993
+ 147 1
= 2995 1594
ind 13
+ 9 1
= 2998 0
subst 1892 0 2 2913 1914
add0 147
law 3001
subst 2999 147 1594 3000 3002
mp 2996 2997 3003
+ 130 9
= 3005 0
s 10
s 1941
= 3008 0
s 12
s 306
= 3011 147
refl 3010
law 3013
subst 3012 12 1925 2933 3014
= 3008 147
refl 3007
law 3017
subst 3016 10 12 239 3018
subst 3009 3010 2991 3015 3019
addS 9 0
law 3021
subst 3006 3007 2991 3020 3022
intro 3023
gen 3024
mp 2994 3004 3025
gen 3026
mp 15 2989 3027
intro 3028
+ 1 147
= 3030 147
imp 6 3031
all 3032
ind 6
mp 332 3034 586
+ 1 9
= 3036 0
s 5
s 572
= 3039 147
refl 3038
law 3041
subst 3040 5 0 239 3042
addS 1 0
law 3044
subst 3037 3038 147 3043 3045
intro 3046
gen 3047
mp 3033 3035 3048
mp 7 3029 3049
intro 3050
gen 1598
mp 4 3051 3052"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1))) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (n2 = n1)))))) :=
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
