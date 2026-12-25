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
+ 2 12
= 27 14
= 10 2
imp 9 29
imp 28 30
imp 26 31
all 32
all 33
all 34
all 35"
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
= 11 96
imp 243 83
all 244
imp 245 83
imp 246 183
imp 105 247
hyp
spec 173 8 249
spec 248 0 250
imp 178 83
spec 226 0 249
spec 225 8 253
+ 234 96
+ 255 20
s 256
+ 257 0
= 258 256
imp 259 83
all 260
imp 261 83
+ 0 54
+ 263 20
+ 264 8
spec 143 265 249
+ 20 54
+ 96 267
+ 268 9
+ 269 0
= 270 256
imp 271 83
all 272
imp 273 83
= 258 269
imp 275 83
all 276
imp 277 83
+ 267 111
+ 279 96
s 280
+ 281 0
+ 96 54
+ 111 283
+ 284 130
= 282 285
imp 286 83
all 287
imp 288 83
+ 285 0
= 290 8
imp 291 83
all 292
imp 293 83
= 282 8
imp 295 83
all 296
imp 297 83
imp 294 298
imp 289 299
+ 283 203
+ 301 111
s 302
+ 303 0
= 304 20
imp 305 83
all 306
imp 307 83
= 304 8
imp 309 83
all 310
imp 311 83
imp 92 312
imp 308 313
all 314
+ 20 234
+ 316 147
s 265
spec 109 318 249
spec 315 317 319
spec 300 265 320
+ 318 1
= 322 317
spec 276 1 249
+ 257 1
= 325 0
* 54 8
* 54 20
* 1 96
s 54
+ 329 330
+ 328 331
+ 327 332
+ 55 333
= 0 269
= 269 0
+ 329 54
+ 328 337
+ 327 338
+ 51 339
* 1 8
+ 195 337
+ 341 342
+ 55 343
+ 340 344
+ 339 343
= 346 333
+ 1 54
= 348 54
* 54 96
* 1 111
+ 351 54
+ 350 352
+ 328 353
+ 329 352
+ 195 355
+ 354 356
+ 351 330
+ 350 358
+ 328 359
= 357 360
+ 51 354
+ 55 356
+ 362 363
+ 55 360
= 364 365
imp 361 366
imp 349 367
* 54 111
* 1 203
+ 370 54
+ 369 371
+ 350 372
+ 351 371
+ 329 374
+ 373 375
= 376 8
+ 51 373
+ 55 375
+ 378 379
+ 55 8
= 380 381
imp 377 382
imp 349 383
all 384
= 348 20
* 54 203
* 1 202
+ 388 54
+ 387 389
+ 369 390
+ 370 389
+ 351 392
+ 391 393
= 394 8
+ 51 391
+ 55 393
+ 396 397
= 398 213
imp 395 399
imp 386 400
all 401
all 402
* 54 202
v n7
* 1 405
+ 406 54
+ 404 407
+ 387 408
+ 409 96
= 410 8
+ 51 409
+ 55 96
+ 412 413
= 414 213
imp 411 415
imp 386 416
all 417
all 418
all 419
+ 51 111
+ 421 413
= 422 213
imp 207 423
imp 386 424
all 425
all 426
all 427
all 428
+ 1 203
= 430 20
+ 421 211
= 432 213
imp 207 433
imp 431 434
all 435
all 436
all 437
all 438
all 439
spec 222 1 249
spec 440 54 441
spec 429 339 442
spec 420 343 443
spec 403 54 444
spec 385 333 445
spec 368 0 446
spec 6 54 249
mp 349 447 448
+ 338 342
= 450 332
+ 54 1
= 452 54
+ 353 355
= 454 359
+ 55 353
+ 51 355
+ 456 457
+ 55 359
= 458 459
imp 455 460
imp 453 461
+ 372 374
= 463 8
+ 55 372
+ 51 374
+ 465 466
= 467 381
imp 464 468
imp 453 469
all 470
= 452 20
+ 390 392
= 473 8
+ 55 390
+ 51 392
+ 475 476
= 477 213
imp 474 478
imp 472 479
all 480
all 481
+ 408 96
= 483 8
+ 55 408
+ 51 96
+ 485 486
= 487 213
imp 484 488
imp 472 489
all 490
all 491
all 492
+ 55 111
+ 494 486
= 495 213
imp 207 496
imp 472 497
all 498
all 499
all 500
all 501
+ 54 203
= 503 20
+ 494 211
= 505 213
imp 207 506
imp 504 507
all 508
all 509
all 510
all 511
all 512
spec 222 54 249
spec 513 1 514
spec 502 338 515
spec 493 342 516
spec 482 54 517
spec 471 332 518
spec 462 8 519
spec 3 54 249
mp 453 520 521
+ 337 337
= 523 331
+ 352 352
= 525 358
+ 55 352
+ 51 352
+ 527 528
+ 55 358
= 529 530
imp 526 531
imp 453 532
+ 371 371
= 534 8
+ 55 371
+ 51 371
+ 536 537
= 538 381
imp 535 539
imp 453 540
all 541
+ 389 389
= 543 8
+ 55 389
+ 51 389
+ 545 546
= 547 213
imp 544 548
imp 472 549
all 550
all 551
+ 407 96
= 553 8
+ 55 407
+ 555 486
= 556 213
imp 554 557
imp 472 558
all 559
all 560
all 561
spec 502 337 515
spec 562 337 563
spec 552 54 564
spec 542 331 565
spec 533 20 566
mp 453 567 521
+ 54 54
= 569 330
+ 1 1
= 571 1
+ 51 54
+ 573 573
+ 51 330
= 574 575
imp 570 576
imp 572 577
= 569 8
+ 51 8
= 574 580
imp 579 581
imp 572 582
all 583
= 571 20
= 574 213
imp 579 586
imp 585 587
all 588
all 589
+ 54 96
= 591 8
+ 573 486
= 593 213
imp 592 594
imp 585 595
all 596
all 597
all 598
+ 421 486
= 600 213
imp 207 601
imp 585 602
all 603
all 604
all 605
all 606
spec 440 1 441
spec 607 54 608
spec 599 54 609
spec 590 1 610
spec 584 330 611
spec 578 96 612
spec 3 1 249
mp 572 613 614
= 569 0
s 452
= 617 147
refl 617
law 619
subst 618 452 54 521 620
addS 54 1
law 622
subst 616 617 330 621 623
mp 570 615 624
mp 524 568 625
mp 451 522 626
mp 347 449 627
= 147 344
= 316 340
+ 341 354
= 268 631
= 9 0
+ 631 0
= 269 634
imp 633 635
imp 632 636
= 284 8
= 130 0
= 285 11
imp 639 640
imp 638 641
all 642
+ 111 54
+ 203 644
= 645 8
+ 645 20
= 647 11
imp 183 648
imp 646 649
all 650
all 651
spec 190 316 249
spec 652 147 653
spec 643 340 654
spec 637 344 655
= 268 0
+ 329 1
+ 328 658
+ 341 659
+ 51 660
+ 327 342
+ 51 662
+ 661 663
+ 660 662
= 665 339
+ 351 1
+ 350 667
+ 195 668
+ 328 355
+ 669 670
= 671 354
+ 51 669
+ 51 670
+ 673 674
= 675 362
imp 672 676
imp 572 677
+ 370 1
+ 369 679
+ 329 680
+ 350 374
+ 681 682
= 683 8
+ 51 681
+ 51 682
+ 685 686
= 687 580
imp 684 688
imp 572 689
all 690
+ 388 1
+ 387 692
+ 351 693
+ 369 392
+ 694 695
= 696 8
+ 51 694
+ 51 695
+ 698 699
= 700 213
imp 697 701
imp 585 702
all 703
all 704
+ 406 1
+ 404 706
+ 370 707
+ 708 96
= 709 8
+ 51 708
+ 711 486
= 712 213
imp 710 713
imp 585 714
all 715
all 716
all 717
spec 607 660 608
spec 718 662 719
spec 705 1 720
spec 691 339 721
spec 678 0 722
mp 572 723 614
+ 659 342
= 725 338
+ 668 355
= 727 353
+ 51 668
+ 55 355
+ 729 730
= 731 456
imp 728 732
imp 349 733
+ 680 374
= 735 8
+ 51 680
+ 55 374
+ 737 738
= 739 381
imp 736 740
imp 349 741
all 742
+ 693 392
= 744 8
+ 51 693
+ 55 392
+ 746 747
= 748 213
imp 745 749
imp 386 750
all 751
all 752
+ 707 96
= 754 8
+ 51 707
+ 756 413
= 757 213
imp 755 758
imp 386 759
all 760
all 761
all 762
spec 429 659 442
spec 763 342 764
spec 753 54 765
spec 743 338 766
spec 734 8 767
mp 349 768 448
+ 658 337
= 770 337
+ 667 352
= 772 352
+ 55 667
+ 774 528
= 775 527
imp 773 776
imp 453 777
+ 679 371
= 779 8
+ 55 679
+ 781 537
= 782 381
imp 780 783
imp 453 784
all 785
+ 692 389
= 787 8
+ 55 692
+ 789 546
= 790 213
imp 788 791
imp 472 792
all 793
all 794
+ 706 96
= 796 8
+ 55 706
+ 798 486
= 799 213
imp 797 800
imp 472 801
all 802
all 803
all 804
spec 502 658 515
spec 805 337 806
spec 795 54 807
spec 786 337 808
spec 778 20 809
mp 453 810 521
+ 51 1
+ 812 573
= 813 573
imp 349 814
imp 572 815
= 348 8
= 813 580
imp 817 818
imp 572 819
all 820
= 813 213
imp 817 822
imp 585 823
all 824
all 825
+ 1 96
= 827 8
+ 812 486
= 829 213
imp 828 830
imp 585 831
all 832
all 833
all 834
spec 607 1 608
spec 835 54 836
spec 826 1 837
spec 821 54 838
spec 816 96 839
mp 572 840 614
mp 349 841 448
mp 771 811 842
mp 726 769 843
mp 666 724 844
= 234 663
= 20 661
+ 341 669
= 96 848
= 267 0
+ 848 0
= 268 851
imp 850 852
imp 849 853
= 111 8
= 283 0
= 284 11
imp 856 857
imp 855 858
all 859
= 203 8
+ 203 20
= 862 11
imp 183 863
imp 861 864
all 865
all 866
spec 190 20 249
spec 867 234 868
spec 860 661 869
spec 854 663 870
= 0 848
= 848 0
+ 1 20
spec 6 20 249
+ 1 660
+ 1 669
= 877 5
= 669 0
+ 1 659
+ 1 668
= 881 5
= 668 0
+ 20 1
add0 20
law 885
+ 20 658
+ 96 667
= 888 97
= 667 0
add0 1
law 891
= 667 2
spec 52 96 249
refl 658
law 895
subst 893 329 1 894 896
subst 890 571 1 892 897
refl 887
law 899
subst 889 658 1 898 900
+ 0 667
= 668 902
spec 56 20 249
refl 659
law 905
subst 903 328 20 904 906
subst 883 887 884 901 907
subst 883 884 20 886 908
refl 880
law 910
subst 882 659 20 909 911
+ 0 668
= 669 913
spec 52 8 249
refl 660
law 916
subst 914 341 1 915 917
subst 879 880 874 912 918
subst 879 874 20 875 919
refl 876
law 921
subst 878 660 20 920 922
+ 0 669
= 848 924
spec 52 0 249
refl 661
law 927
subst 925 51 1 926 928
subst 873 876 874 923 929
subst 873 874 20 875 930
subst 872 661 20 931 928
mp 847 871 932
+ 195 658
+ 327 934
+ 51 935
+ 51 343
+ 936 937
+ 935 343
= 939 662
+ 329 667
+ 328 941
+ 942 356
= 943 670
+ 51 942
+ 51 356
+ 945 946
= 947 674
imp 944 948
imp 572 949
+ 351 679
+ 350 951
+ 952 375
= 953 8
+ 51 952
+ 51 375
+ 955 956
= 957 580
imp 954 958
imp 572 959
all 960
+ 370 692
+ 369 962
+ 963 393
= 964 8
+ 51 963
+ 51 393
+ 966 967
= 968 213
imp 965 969
imp 585 970
all 971
all 972
+ 388 706
+ 387 974
+ 975 96
= 976 8
+ 51 975
+ 978 486
= 979 213
imp 977 980
imp 585 981
all 982
all 983
all 984
spec 607 935 608
spec 985 343 986
spec 973 1 987
spec 961 662 988
spec 950 0 989
mp 572 990 614
+ 934 342
= 992 342
+ 941 355
= 994 355
+ 55 941
+ 996 457
= 997 730
imp 995 998
imp 453 999
+ 951 374
= 1001 8
+ 55 951
+ 1003 466
= 1004 381
imp 1002 1005
imp 453 1006
all 1007
+ 962 392
= 1009 8
+ 55 962
+ 1011 476
= 1012 213
imp 1010 1013
imp 472 1014
all 1015
all 1016
+ 974 96
= 1018 8
+ 55 974
+ 1020 486
= 1021 213
imp 1019 1022
imp 472 1023
all 1024
all 1025
all 1026
spec 502 934 515
spec 1027 342 1028
spec 1017 54 1029
spec 1008 342 1030
spec 1000 8 1031
mp 453 1032 521
+ 51 667
+ 1034 528
= 1035 528
imp 773 1036
imp 572 1037
+ 51 679
+ 1039 537
= 1040 580
imp 780 1041
imp 572 1042
all 1043
+ 51 692
+ 1045 546
= 1046 213
imp 788 1047
imp 585 1048
all 1049
all 1050
+ 51 706
+ 1052 486
= 1053 213
imp 797 1054
imp 585 1055
all 1056
all 1057
all 1058
spec 607 658 608
spec 1059 337 1060
spec 1051 1 1061
spec 1044 337 1062
spec 1038 20 1063
mp 572 1064 614
mp 771 1065 842
mp 993 1033 1066
mp 940 991 1067
= 54 937
= 8 936
+ 341 942
= 20 1071
= 54 0
+ 1071 0
= 267 1074
imp 1073 1075
imp 1072 1076
= 283 11
imp 1073 1078
imp 182 1079
all 1080
= 117 11
imp 183 1082
imp 855 1083
all 1084
all 1085
spec 190 8 249
spec 1086 54 1087
spec 1081 936 1088
spec 1077 937 1089
= 0 1071
= 1071 0
+ 1 8
spec 6 8 249
+ 1 935
+ 1 942
= 1096 5
= 942 0
+ 8 1
add0 8
law 1100
+ 8 934
+ 20 941
= 1103 28
= 941 0
+ 1 658
+ 1 667
= 1107 5
refl 1106
law 1109
subst 1108 658 1 898 1110
= 941 902
spec 52 20 249
refl 934
law 1114
subst 1112 195 1 1113 1115
subst 1105 1106 571 1111 1116
subst 1105 571 1 892 1117
refl 1102
law 1119
subst 1104 934 1 1118 1120
+ 0 941
= 942 1122
spec 56 8 249
refl 935
law 1125
subst 1123 327 8 1124 1126
subst 1098 1102 1099 1121 1127
subst 1098 1099 8 1101 1128
refl 1095
law 1130
subst 1097 935 8 1129 1131
+ 0 942
= 1071 1133
refl 936
law 1135
subst 1134 51 1 926 1136
subst 1092 1095 1093 1132 1137
subst 1092 1093 8 1094 1138
subst 1091 936 8 1139 1136
mp 1070 1090 1140
= 54 343
+ 341 0
= 54 1143
imp 1073 1144
spec 200 0 249
spec 199 54 1146
spec 1145 343 1147
= 54 342
= 54 196
imp 1073 1150
+ 329 0
= 8 1152
imp 88 1153
all 1154
spec 200 8 249
spec 1155 54 1156
spec 1151 342 1157
= 54 337
= 54 1152
imp 1073 1160
+ 351 0
= 8 1162
imp 88 1163
all 1164
spec 200 20 249
spec 1165 54 1166
spec 1161 337 1167
= 54 54
= 54 1162
imp 1073 1170
+ 370 0
= 8 1172
imp 88 1173
all 1174
spec 200 96 249
spec 1175 54 1176
spec 1171 54 1177
refl 54
law 1179
mp 1169 1178 1180
mp 1159 1168 1181
mp 1149 1158 1182
mp 1142 1148 1183
mp 1069 1141 1184
subst 850 938 663 1068 1185
mp 846 933 1186
subst 657 664 340 845 1187
mp 630 656 1188
+ 54 8
= 1190 0
+ 341 934
+ 55 1192
+ 937 1193
+ 343 1192
= 1195 343
+ 195 941
+ 356 1197
= 1198 356
+ 55 1197
+ 946 1200
= 1201 363
imp 1199 1202
imp 349 1203
+ 329 951
+ 375 1205
= 1206 8
+ 55 1205
+ 956 1208
= 1209 381
imp 1207 1210
imp 349 1211
all 1212
+ 351 962
+ 393 1214
= 1215 8
+ 55 1214
+ 967 1217
= 1218 213
imp 1216 1219
imp 386 1220
all 1221
all 1222
+ 388 407
+ 370 1224
+ 1225 96
= 1226 8
+ 51 1225
+ 1228 413
= 1229 213
imp 1227 1230
imp 386 1231
all 1232
all 1233
all 1234
spec 429 343 442
spec 1235 1192 1236
spec 1223 54 1237
spec 1213 343 1238
spec 1204 0 1239
mp 349 1240 448
+ 342 934
= 1242 342
+ 355 941
= 1244 355
+ 51 941
+ 457 1246
= 1247 457
imp 1245 1248
imp 572 1249
+ 374 951
= 1251 8
+ 51 951
+ 466 1253
= 1254 580
imp 1252 1255
imp 572 1256
all 1257
+ 392 962
= 1259 8
+ 51 962
+ 476 1261
= 1262 213
imp 1260 1263
imp 585 1264
all 1265
all 1266
+ 1224 96
= 1268 8
+ 51 1224
+ 1270 486
= 1271 213
imp 1269 1272
imp 585 1273
all 1274
all 1275
all 1276
spec 607 342 608
spec 1277 934 1278
spec 1267 1 1279
spec 1258 342 1280
spec 1250 8 1281
mp 572 1282 614
+ 337 658
= 1284 337
+ 352 667
= 1286 352
+ 528 1034
= 1288 528
imp 1287 1289
imp 572 1290
+ 371 679
= 1292 8
+ 537 1039
= 1294 580
imp 1293 1295
imp 572 1296
all 1297
+ 389 692
= 1299 8
+ 546 1045
= 1301 213
imp 1300 1302
imp 585 1303
all 1304
all 1305
+ 51 407
+ 1307 486
= 1308 213
imp 554 1309
imp 585 1310
all 1311
all 1312
all 1313
spec 607 337 608
spec 1314 658 1315
spec 1306 1 1316
spec 1298 337 1317
spec 1291 20 1318
mp 572 1319 614
+ 573 812
= 1321 573
imp 453 1322
imp 572 1323
= 452 8
= 1321 580
imp 1325 1326
imp 572 1327
all 1328
= 1321 213
imp 1325 1330
imp 585 1331
all 1332
all 1333
spec 599 1 609
spec 1334 1 1335
spec 1329 54 1336
spec 1324 96 1337
mp 572 1338 614
mp 453 1339 521
mp 1285 1320 1340
mp 1243 1283 1341
mp 1196 1241 1342
= 0 1193
+ 341 356
= 54 1345
+ 1345 0
= 1190 1347
imp 88 1348
imp 1346 1349
= 54 8
+ 54 20
= 1352 11
imp 183 1353
imp 1351 1354
all 1355
all 1356
spec 190 54 249
spec 1357 0 1358
spec 1356 937 1359
spec 1350 1193 1360
mp 1069 1361 1184
+ 327 1197
= 0 1363
= 1363 0
add0 0
law 1366
+ 0 1192
+ 8 1197
= 1369 11
= 1197 0
+ 1 934
+ 1 941
= 1373 5
refl 1372
law 1375
subst 1374 934 1 1118 1376
= 1197 1122
refl 1192
law 1379
subst 1378 341 1 915 1380
subst 1371 1372 571 1377 1381
subst 1371 571 1 892 1382
refl 1368
law 1384
subst 1370 1192 1 1383 1385
+ 0 1197
= 1363 1387
spec 56 0 249
refl 1193
law 1390
subst 1388 55 0 1389 1391
subst 1365 1368 2 1386 1392
subst 1365 2 0 1367 1393
subst 1364 1193 0 1394 1391
mp 1344 1362 1395
subst 1191 1194 344 1343 1396
spec 193 0 249
subst 633 192 344 1397 1398
mp 629 1189 1399
subst 336 345 334 628 1400
refl 317
law 1402
subst 335 317 334 1401 1403
+ 51 1192
+ 334 1405
+ 333 1192
= 1407 333
+ 360 1197
= 1409 360
+ 51 1197
+ 365 1411
= 1412 365
imp 1410 1413
imp 453 1414
+ 370 330
+ 369 1416
+ 350 1417
+ 1418 1205
= 1419 8
+ 55 1418
+ 51 1205
+ 1421 1422
= 1423 381
imp 1420 1424
imp 453 1425
all 1426
+ 388 330
+ 387 1428
+ 369 1429
+ 1430 1214
= 1431 8
+ 55 1430
+ 51 1214
+ 1433 1434
= 1435 213
imp 1432 1436
imp 472 1437
all 1438
all 1439
+ 406 330
+ 404 1441
+ 387 1442
+ 1443 96
= 1444 8
+ 55 1443
+ 1446 486
= 1447 213
imp 1445 1448
imp 472 1449
all 1450
all 1451
all 1452
spec 502 333 515
spec 1453 1192 1454
spec 1440 54 1455
spec 1427 333 1456
spec 1415 0 1457
mp 453 1458 521
+ 332 934
= 1460 332
+ 359 941
= 1462 359
+ 459 1246
= 1464 459
imp 1463 1465
imp 453 1466
+ 1417 951
= 1468 8
+ 55 1417
+ 1470 1253
= 1471 381
imp 1469 1472
imp 453 1473
all 1474
+ 1429 962
= 1476 8
+ 55 1429
+ 1478 1261
= 1479 213
imp 1477 1480
imp 472 1481
all 1482
all 1483
+ 1442 96
= 1485 8
+ 55 1442
+ 1487 486
= 1488 213
imp 1486 1489
imp 472 1490
all 1491
all 1492
all 1493
spec 502 332 515
spec 1494 934 1495
spec 1484 54 1496
spec 1475 332 1497
spec 1467 8 1498
mp 453 1499 521
+ 331 658
= 1501 331
+ 358 667
= 1503 358
+ 530 1034
= 1505 530
imp 1504 1506
imp 453 1507
+ 1416 679
= 1509 8
+ 55 1416
+ 1511 1039
= 1512 381
imp 1510 1513
imp 453 1514
all 1515
+ 1428 692
= 1517 8
+ 55 1428
+ 1519 1045
= 1520 213
imp 1518 1521
imp 472 1522
all 1523
all 1524
+ 1441 96
= 1526 8
+ 55 1441
+ 1528 486
= 1529 213
imp 1527 1530
imp 472 1531
all 1532
all 1533
all 1534
spec 502 331 515
spec 1535 658 1536
spec 1525 54 1537
spec 1516 331 1538
spec 1508 20 1539
mp 453 1540 521
+ 330 1
= 1542 330
+ 575 812
= 1544 575
imp 1543 1545
imp 572 1546
= 1542 8
= 1544 580
imp 1548 1549
imp 572 1550
all 1551
= 1544 213
imp 1548 1553
imp 585 1554
all 1555
all 1556
+ 330 96
= 1558 8
+ 575 486
= 1560 213
imp 1559 1561
imp 585 1562
all 1563
all 1564
all 1565
spec 607 330 608
spec 1566 1 1567
spec 1557 1 1568
spec 1552 330 1569
spec 1547 96 1570
mp 572 1571 614
spec 3 330 249
mp 1543 1572 1573
mp 1502 1541 1574
mp 1461 1500 1575
mp 1408 1459 1576
= 1 1405
= 318 334
+ 327 360
= 257 1580
= 1 0
+ 1580 0
= 325 1583
imp 1582 1584
imp 1581 1585
= 281 8
+ 281 1
= 1588 11
imp 1582 1589
imp 1587 1590
all 1591
= 303 8
+ 303 20
= 1594 11
imp 183 1595
imp 1593 1596
all 1597
all 1598
spec 190 318 249
spec 1599 1 1600
spec 1592 334 1601
spec 1586 1405 1602
= 257 0
+ 54 265
+ 54 256
= 1606 0
+ 55 339
+ 937 1608
+ 343 339
= 1610 333
+ 356 354
= 1612 360
+ 55 354
+ 946 1614
= 1615 365
imp 1613 1616
imp 349 1617
+ 375 373
= 1619 8
+ 55 373
+ 956 1621
= 1622 381
imp 1620 1623
imp 349 1624
all 1625
+ 393 391
= 1627 8
+ 55 391
+ 967 1629
= 1630 213
imp 1628 1631
imp 386 1632
all 1633
all 1634
spec 1235 339 1236
spec 1635 54 1636
spec 1626 333 1637
spec 1618 0 1638
mp 349 1639 448
+ 342 338
= 1641 332
+ 355 353
= 1643 359
+ 457 456
= 1645 459
imp 1644 1646
imp 349 1647
+ 374 372
= 1649 8
+ 466 465
= 1651 381
imp 1650 1652
imp 349 1653
all 1654
+ 392 390
= 1656 8
+ 476 475
= 1658 213
imp 1657 1659
imp 386 1660
all 1661
all 1662
+ 1270 413
= 1664 213
imp 1269 1665
imp 386 1666
all 1667
all 1668
all 1669
spec 429 342 442
spec 1670 338 1671
spec 1663 54 1672
spec 1655 332 1673
spec 1648 8 1674
mp 349 1675 448
+ 528 527
= 1677 530
imp 526 1678
imp 349 1679
+ 537 536
= 1681 381
imp 535 1682
imp 349 1683
all 1684
+ 546 545
= 1686 213
imp 544 1687
imp 386 1688
all 1689
all 1690
+ 1307 413
= 1692 213
imp 554 1693
imp 386 1694
all 1695
all 1696
all 1697
spec 429 337 442
spec 1698 337 1699
spec 1691 54 1700
spec 1685 331 1701
spec 1680 20 1702
mp 349 1703 448
mp 524 1704 625
mp 1642 1676 1705
mp 1611 1640 1706
= 265 1608
= 256 0
= 1606 1347
imp 1709 1710
imp 1346 1711
= 280 0
+ 54 280
= 1714 11
imp 1713 1715
imp 1351 1716
all 1717
spec 1357 265 1358
spec 1718 937 1719
spec 1712 1608 1720
mp 1069 1721 1184
+ 341 338
+ 55 1723
+ 1724 936
+ 1723 935
= 1726 339
+ 195 353
+ 1728 942
= 1729 354
+ 55 1728
+ 1731 945
= 1732 1614
imp 1730 1733
imp 453 1734
+ 329 372
+ 1736 952
= 1737 8
+ 55 1736
+ 1739 955
= 1740 381
imp 1738 1741
imp 453 1742
all 1743
+ 351 390
+ 1745 963
= 1746 8
+ 55 1745
+ 1748 966
= 1749 213
imp 1747 1750
imp 472 1751
all 1752
all 1753
+ 370 408
+ 1755 96
= 1756 8
+ 55 1755
+ 1758 486
= 1759 213
imp 1757 1760
imp 472 1761
all 1762
all 1763
all 1764
spec 502 1723 515
spec 1765 935 1766
spec 1754 54 1767
spec 1744 339 1768
spec 1735 0 1769
mp 453 1770 521
+ 338 934
= 1772 338
+ 353 941
= 1774 353
+ 51 353
+ 1776 996
= 1777 456
imp 1775 1778
imp 349 1779
+ 372 951
= 1781 8
+ 51 372
+ 1783 1003
= 1784 381
imp 1782 1785
imp 349 1786
all 1787
+ 390 962
= 1789 8
+ 51 390
+ 1791 1011
= 1792 213
imp 1790 1793
imp 386 1794
all 1795
all 1796
+ 51 408
+ 1798 413
= 1799 213
imp 484 1800
imp 386 1801
all 1802
all 1803
all 1804
spec 429 338 442
spec 1805 934 1806
spec 1797 54 1807
spec 1788 338 1808
spec 1780 8 1809
mp 349 1810 448
+ 527 1034
= 1812 527
imp 1287 1813
imp 453 1814
+ 536 1039
= 1816 381
imp 1293 1817
imp 453 1818
all 1819
+ 545 1045
= 1821 213
imp 1300 1822
imp 472 1823
all 1824
all 1825
spec 562 658 563
spec 1826 54 1827
spec 1820 337 1828
spec 1815 20 1829
mp 453 1830 521
mp 1285 1831 1340
mp 1773 1811 1832
mp 1727 1771 1833
= 264 1724
+ 327 1728
= 255 1836
+ 1836 0
= 256 1838
imp 183 1839
imp 1837 1840
= 279 8
= 96 0
= 280 11
imp 1843 1844
imp 1842 1845
all 1846
= 301 8
+ 301 20
= 1849 11
imp 183 1850
imp 1848 1851
all 1852
all 1853
spec 190 264 249
spec 1854 8 1855
spec 1847 1724 1856
spec 1841 936 1857
= 255 0
+ 344 661
+ 343 660
= 1861 1723
+ 356 669
= 1863 1728
+ 363 673
= 1865 1731
imp 1864 1866
imp 453 1867
+ 375 681
= 1869 8
+ 379 685
= 1871 381
imp 1870 1872
imp 453 1873
all 1874
+ 393 694
= 1876 8
+ 397 698
= 1878 213
imp 1877 1879
imp 472 1880
all 1881
all 1882
+ 55 1225
+ 1884 486
= 1885 213
imp 1227 1886
imp 472 1887
all 1888
all 1889
all 1890
spec 502 343 515
spec 1891 660 1892
spec 1883 54 1893
spec 1875 1723 1894
spec 1868 0 1895
mp 453 1896 521
+ 342 659
= 1898 338
+ 355 668
= 1900 353
+ 457 729
= 1902 1776
imp 1901 1903
imp 572 1904
+ 374 680
= 1906 8
+ 466 737
= 1908 580
imp 1907 1909
imp 572 1910
all 1911
+ 392 693
= 1913 8
+ 476 746
= 1915 213
imp 1914 1916
imp 585 1917
all 1918
all 1919
spec 1277 659 1278
spec 1920 1 1921
spec 1912 338 1922
spec 1905 8 1923
mp 572 1924 614
+ 528 774
= 1926 527
imp 1287 1927
imp 349 1928
+ 537 781
= 1930 381
imp 1293 1931
imp 349 1932
all 1933
+ 546 789
= 1935 213
imp 1300 1936
imp 386 1937
all 1938
all 1939
spec 1698 658 1699
spec 1940 54 1941
spec 1934 337 1942
spec 1929 20 1943
mp 349 1944 448
mp 1285 1945 1340
mp 1899 1925 1946
mp 1862 1897 1947
= 263 344
+ 327 356
= 234 1950
+ 1950 0
= 255 1952
imp 1843 1953
imp 1951 1954
= 267 8
= 111 0
= 279 11
imp 1957 1958
imp 1956 1959
all 1960
= 283 8
+ 283 20
= 1963 11
imp 183 1964
imp 1962 1965
all 1966
all 1967
spec 190 263 249
spec 1968 20 1969
spec 1961 344 1970
spec 1955 661 1971
= 234 0
+ 1193 937
+ 1192 343
= 1975 343
+ 1197 356
= 1977 356
+ 1200 946
= 1979 363
imp 1978 1980
imp 453 1981
+ 1205 375
= 1983 8
+ 1208 956
= 1985 381
imp 1984 1986
imp 453 1987
all 1988
+ 1214 393
= 1990 8
+ 1217 967
= 1992 213
imp 1991 1993
imp 472 1994
all 1995
all 1996
+ 370 974
+ 1998 96
= 1999 8
+ 55 1998
+ 2001 486
= 2002 213
imp 2000 2003
imp 472 2004
all 2005
all 2006
all 2007
spec 502 1192 515
spec 2008 343 2009
spec 1997 54 2010
spec 1989 343 2011
spec 1982 0 2012
mp 453 2013 521
+ 1246 457
= 2015 457
imp 995 2016
imp 572 2017
+ 1253 466
= 2019 580
imp 1002 2020
imp 572 2021
all 2022
+ 1261 476
= 2024 213
imp 1010 2025
imp 585 2026
all 2027
all 2028
+ 51 974
+ 2030 486
= 2031 213
imp 1019 2032
imp 585 2033
all 2034
all 2035
all 2036
spec 607 934 608
spec 2037 342 2038
spec 2029 1 2039
spec 2023 342 2040
spec 2018 8 2041
mp 572 2042 614
mp 993 2043 1066
mp 1976 2014 2044
= 8 1363
+ 1363 0
= 234 2047
imp 1073 2048
imp 2046 2049
= 267 11
imp 1073 2051
imp 40 2052
all 2053
spec 190 0 249
spec 189 54 2055
spec 2054 1193 2056
spec 2050 937 2057
mp 1344 2058 1395
mp 1069 2059 1184
subst 1973 1974 344 2045 2060
mp 1949 1972 2061
mp 847 2062 932
subst 1859 1860 1724 1948 2063
mp 1835 1858 2064
mp 1070 2065 1140
subst 1709 1725 1608 1834 2066
mp 1708 1722 2067
subst 1607 1609 334 1707 2068
spec 193 265 249
subst 1604 1605 334 2069 2070
mp 1579 1603 2071
= 1 1192
= 1 1143
imp 1582 2074
spec 199 1 1146
spec 2075 1192 2076
= 1 934
= 1 196
imp 1582 2079
spec 1155 1 1156
spec 2080 934 2081
= 1 658
= 1 1152
imp 1582 2084
spec 1165 1 1166
spec 2085 658 2086
= 1 1
= 1 1162
imp 1582 2089
spec 1175 1 1176
spec 2090 1 2091
refl 1
law 2093
mp 2088 2092 2094
mp 2083 2087 2095
mp 2078 2082 2096
mp 2073 2077 2097
mp 1578 2072 2098
subst 326 1406 334 1577 2099
subst 326 334 317 1404 2100
mp 323 324 2101
intro 2102
mp 278 321 2103
+ 268 0
= 2105 255
imp 2106 83
all 2107
imp 2108 83
+ 284 0
= 2110 279
imp 2111 83
all 2112
imp 2113 83
+ 279 8
= 290 2115
imp 2116 83
all 2117
imp 2118 83
imp 166 2119
imp 2114 2120
+ 645 0
= 2122 301
imp 2123 83
all 2124
imp 2125 83
+ 647 0
+ 301 8
= 2127 2128
imp 2129 83
all 2130
imp 2131 83
imp 92 2132
imp 2126 2133
all 2134
+ 203 54
+ 202 2136
+ 2137 0
= 2138 96
imp 2139 83
all 2140
imp 2141 83
+ 2137 20
+ 2143 0
= 2144 119
imp 2145 83
all 2146
imp 2147 83
imp 92 2148
imp 2142 2149
all 2150
all 2151
spec 128 316 249
spec 2152 264 2153
spec 2135 147 2154
spec 2121 8 2155
+ 267 0
= 2157 96
imp 2158 83
all 2159
imp 2160 83
= 97 234
imp 2162 83
all 2163
imp 2164 83
= 112 267
imp 2166 83
all 2167
imp 2168 83
+ 283 0
= 2170 8
imp 2171 83
all 2172
imp 2173 83
+ 267 8
= 2110 2175
imp 2176 83
all 2177
imp 2178 83
imp 2174 2179
imp 2169 2180
+ 203 0
= 2182 283
imp 2183 83
all 2184
imp 2185 83
+ 862 0
+ 283 8
= 2187 2188
imp 2189 83
all 2190
imp 2191 83
imp 92 2192
imp 2186 2193
all 2194
+ 202 0
= 2196 96
imp 2197 83
all 2198
imp 2199 83
+ 202 20
+ 2201 0
= 2202 119
imp 2203 83
all 2204
imp 2205 83
imp 92 2206
imp 2200 2207
all 2208
all 2209
spec 128 20 249
spec 2210 263 2211
spec 2195 234 2212
spec 2181 20 2213
= 20 263
= 112 8
imp 2216 83
all 2217
imp 2218 83
imp 1843 2219
spec 94 20 249
spec 2220 263 2221
= 0 234
refl 263
law 2224
subst 2223 263 20 249 2225
mp 2215 2222 2226
mp 2165 2214 2227
imp 850 2174
spec 94 234 249
spec 2229 20 2230
mp 235 2231 249
mp 2161 2228 2232
mp 2109 2156 2233
mp 178 2234 249
mp 274 2104 2235
mp 262 266 2236
intro 2237
mp 252 254 2238
mp 92 251 2239
s 96
+ 2241 0
= 2242 8
imp 2243 83
all 2244
imp 2245 83
imp 2246 83
imp 2247 246
spec 226 8 249
spec 2248 0 2249
+ 268 8
s 2251
+ 2252 0
= 2253 2251
imp 2254 83
all 2255
imp 2256 83
+ 316 0
spec 143 2258 249
+ 255 130
+ 2260 0
= 2261 2251
imp 2262 83
all 2263
imp 2264 83
= 2253 2260
imp 2266 83
all 2267
imp 2268 83
+ 284 20
s 2270
+ 2271 0
+ 279 2241
= 2272 2273
imp 2274 83
all 2275
imp 2276 83
+ 2273 0
= 2278 8
imp 2279 83
all 2280
imp 2281 83
= 2272 8
imp 2283 83
all 2284
imp 2285 83
imp 2282 2286
imp 2277 2287
+ 645 96
s 2289
+ 2290 0
= 2291 20
imp 2292 83
all 2293
imp 2294 83
= 2291 8
imp 2296 83
all 2297
imp 2298 83
imp 92 2299
imp 2295 2300
all 2301
+ 264 9
s 2258
spec 109 2304 249
spec 2302 2303 2305
spec 2288 2258 2306
+ 2304 1
= 2308 2303
spec 2267 1 249
+ 2252 1
= 2311 0
= 0 2260
= 2260 0
+ 1724 663
+ 1723 662
= 2316 333
+ 1728 670
= 2318 360
+ 1731 674
= 2320 365
imp 2319 2321
imp 453 2322
+ 1736 682
= 2324 8
+ 1739 686
= 2326 381
imp 2325 2327
imp 453 2328
all 2329
+ 1745 695
= 2331 8
+ 1748 699
= 2333 213
imp 2332 2334
imp 472 2335
all 2336
all 2337
spec 1765 662 1766
spec 2338 54 2339
spec 2330 333 2340
spec 2323 0 2341
mp 453 2342 521
+ 1776 730
= 2344 459
imp 455 2345
imp 349 2346
+ 1783 738
= 2348 381
imp 464 2349
imp 349 2350
all 2351
+ 1791 747
= 2353 213
imp 474 2354
imp 386 2355
all 2356
all 2357
spec 1805 342 1806
spec 2358 54 2359
spec 2352 332 2360
spec 2347 8 2361
mp 349 2362 448
mp 451 2363 626
mp 2317 2343 2364
= 9 663
= 2260 1838
imp 639 2367
imp 1837 2368
= 2241 0
= 2273 11
imp 2370 2371
imp 1842 2372
all 2373
spec 1854 9 1855
spec 2374 1724 2375
spec 2369 663 2376
mp 1835 2377 2064
= 1352 0
+ 937 936
+ 343 935
= 2381 662
+ 356 942
= 2383 670
+ 946 945
= 2385 674
imp 2384 2386
imp 572 2387
+ 375 952
= 2389 8
+ 956 955
= 2391 580
imp 2390 2392
imp 572 2393
all 2394
+ 393 963
= 2396 8
+ 967 966
= 2398 213
imp 2397 2399
imp 585 2400
all 2401
all 2402
+ 1228 486
= 2404 213
imp 1227 2405
imp 585 2406
all 2407
all 2408
all 2409
spec 607 343 608
spec 2410 935 2411
spec 2403 1 2412
spec 2395 662 2413
spec 2388 0 2414
mp 572 2415 614
+ 457 996
= 2417 730
imp 1245 2418
imp 349 2419
+ 466 1003
= 2421 381
imp 1252 2422
imp 349 2423
all 2424
+ 476 1011
= 2426 213
imp 1260 2427
imp 386 2428
all 2429
all 2430
spec 1670 934 1671
spec 2431 54 2432
spec 2425 342 2433
spec 2420 8 2434
mp 349 2435 448
mp 1243 2436 1341
mp 2382 2416 2437
= 1352 1347
imp 183 2439
imp 1346 2440
= 591 11
imp 1843 2442
imp 1351 2443
all 2444
spec 1357 8 1358
spec 2445 937 2446
spec 2441 936 2447
mp 1069 2448 1184
mp 1070 2449 1140
subst 2379 2380 663 2438 2450
spec 193 8 249
subst 639 1190 663 2451 2452
mp 2366 2378 2453
subst 2314 2315 334 2365 2454
refl 2303
law 2456
subst 2313 2303 334 2455 2457
= 2304 334
= 2252 1580
= 2311 1583
imp 1582 2461
imp 2460 2462
= 2271 8
+ 2271 1
= 2465 11
imp 1582 2466
imp 2464 2467
all 2468
= 2290 8
+ 2290 20
= 2471 11
imp 183 2472
imp 2470 2473
all 2474
all 2475
spec 190 2304 249
spec 2476 1 2477
spec 2469 334 2478
spec 2463 1405 2479
= 2252 0
+ 54 2258
+ 54 2251
= 2483 0
= 2258 1608
= 2251 0
= 2483 1347
imp 2486 2487
imp 1346 2488
= 2270 0
+ 54 2270
= 2491 11
imp 2490 2492
imp 1351 2493
all 2494
spec 1357 2258 1358
spec 2495 937 2496
spec 2489 1608 2497
mp 1069 2498 1184
+ 340 1193
+ 339 1192
= 2501 339
+ 354 1197
= 2503 354
+ 362 1200
= 2505 1614
imp 2504 2506
imp 349 2507
+ 373 1205
= 2509 8
+ 378 1208
= 2511 381
imp 2510 2512
imp 349 2513
all 2514
+ 391 1214
= 2516 8
+ 396 1217
= 2518 213
imp 2517 2519
imp 386 2520
all 2521
all 2522
spec 420 1192 443
spec 2523 54 2524
spec 2515 339 2525
spec 2508 0 2526
mp 349 2527 448
+ 456 1246
= 2529 456
imp 1775 2530
imp 453 2531
+ 465 1253
= 2533 381
imp 1782 2534
imp 453 2535
all 2536
+ 475 1261
= 2538 213
imp 1790 2539
imp 472 2540
all 2541
all 2542
spec 493 934 516
spec 2543 54 2544
spec 2537 338 2545
spec 2532 8 2546
mp 453 2547 521
mp 1773 2548 1832
mp 2502 2528 2549
= 2251 634
imp 88 2551
imp 632 2552
= 2270 11
imp 183 2554
imp 638 2555
all 2556
spec 652 0 653
spec 2557 340 2558
spec 2553 1193 2559
mp 630 2560 1188
mp 1344 2561 1395
subst 2486 2500 1608 2550 2562
mp 2485 2499 2563
subst 2484 1609 334 1707 2564
spec 193 2258 249
subst 2481 2482 334 2565 2566
mp 2459 2480 2567
mp 1578 2568 2098
subst 2312 1406 334 1577 2569
subst 2312 334 2303 2458 2570
mp 2309 2310 2571
intro 2572
mp 2269 2307 2573
+ 255 0
= 2575 268
imp 2576 83
all 2577
imp 2578 83
+ 279 0
= 2580 284
imp 2581 83
all 2582
imp 2583 83
+ 284 8
= 2278 2585
imp 2586 83
all 2587
imp 2588 83
imp 2246 2589
imp 2584 2590
+ 301 0
= 2592 645
imp 2593 83
all 2594
imp 2595 83
+ 1849 0
+ 645 8
= 2597 2598
imp 2599 83
all 2600
imp 2601 83
imp 92 2602
imp 2596 2603
all 2604
+ 644 202
+ 2606 0
= 2607 96
imp 2608 83
all 2609
imp 2610 83
+ 2606 20
+ 2612 0
= 2613 119
imp 2614 83
all 2615
imp 2616 83
imp 92 2617
imp 2611 2618
all 2619
all 2620
spec 128 264 249
spec 2621 316 2622
spec 2605 9 2623
spec 2591 0 2624
= 97 267
imp 2626 83
all 2627
imp 2628 83
+ 234 0
= 2630 96
imp 2631 83
all 2632
imp 2633 83
= 2157 111
imp 2635 83
all 2636
imp 2637 83
+ 111 8
= 2580 2639
imp 2640 83
all 2641
imp 2642 83
imp 2219 2643
imp 2638 2644
= 2170 203
imp 2646 83
all 2647
imp 2648 83
+ 1963 0
+ 203 8
= 2650 2651
imp 2652 83
all 2653
imp 2654 83
imp 92 2655
imp 2649 2656
all 2657
+ 644 0
= 2659 96
imp 2660 83
all 2661
imp 2662 83
+ 644 20
+ 2664 0
= 2665 119
imp 2666 83
all 2667
imp 2668 83
imp 92 2669
imp 2663 2670
all 2671
all 2672
spec 128 263 249
spec 2673 20 2674
spec 2658 20 2675
spec 2645 234 2676
= 263 20
= 2157 8
imp 2679 83
all 2680
imp 2681 83
imp 1973 2682
spec 94 263 249
spec 2683 20 2684
mp 2678 2685 249
mp 2634 2677 2686
= 20 234
spec 2220 234 2221
= 0 267
refl 234
law 2691
subst 2690 234 20 249 2692
mp 2688 2689 2693
mp 2629 2687 2694
mp 2579 2625 2695
mp 166 2696 249
mp 2265 2574 2697
mp 2257 2259 2698
intro 2699
mp 224 2250 2700
mp 158 2240 2701
intro 2702
imp 240 83
imp 2219 83
= 10 111
imp 2706 83
all 2707
imp 2708 83
imp 2705 2709
spec 180 20 249
spec 2710 96 2711
+ 96 111
s 2713
+ 2714 0
= 2715 2713
imp 2716 83
all 2717
imp 2718 83
+ 20 96
spec 143 2720 249
+ 228 96
+ 2722 0
= 2723 2713
imp 2724 83
all 2725
imp 2726 83
= 2715 2722
imp 2728 83
all 2729
imp 2730 83
+ 111 203
s 2732
+ 2733 0
s 203
+ 2735 111
= 2734 2736
imp 2737 83
all 2738
imp 2739 83
+ 2736 0
= 2741 8
imp 2742 83
all 2743
imp 2744 83
= 2734 8
imp 2746 83
all 2747
imp 2748 83
imp 2745 2749
imp 2740 2750
+ 203 202
s 2752
+ 2753 0
= 2754 20
imp 2755 83
all 2756
imp 2757 83
= 2754 8
imp 2759 83
all 2760
imp 2761 83
imp 92 2762
imp 2758 2763
all 2764
+ 2241 20
s 2720
spec 109 2767 249
spec 2765 2766 2768
spec 2751 2720 2769
+ 2767 1
= 2771 2766
spec 2729 1 249
+ 2714 1
= 2774 0
+ 350 54
+ 328 2776
+ 341 2777
+ 51 2778
= 0 2722
= 2722 0
+ 195 2776
+ 341 2782
+ 51 2783
+ 2784 661
+ 2783 660
= 2786 2778
+ 369 54
+ 329 2788
+ 195 2789
+ 2790 669
+ 350 2788
+ 195 2792
= 2791 2793
+ 51 2790
+ 2795 673
+ 51 2793
= 2796 2797
imp 2794 2798
imp 572 2799
+ 387 54
+ 351 2801
+ 329 2802
+ 2803 681
= 2804 8
+ 51 2803
+ 2806 685
= 2807 580
imp 2805 2808
imp 572 2809
all 2810
+ 404 54
+ 370 2812
+ 351 2813
+ 2814 694
= 2815 8
+ 51 2814
+ 2817 698
= 2818 213
imp 2816 2819
imp 585 2820
all 2821
all 2822
* 54 405
+ 2824 54
+ 388 2825
+ 370 2826
+ 2827 96
= 2828 8
+ 51 2827
+ 2830 486
= 2831 213
imp 2829 2832
imp 585 2833
all 2834
all 2835
all 2836
spec 607 2783 608
spec 2837 660 2838
spec 2823 1 2839
spec 2811 2778 2840
spec 2800 0 2841
mp 572 2842 614
+ 2782 659
= 2844 2777
+ 2789 668
= 2846 2792
+ 51 2789
+ 2848 729
+ 51 2792
= 2849 2850
imp 2847 2851
imp 572 2852
+ 2802 680
= 2854 8
+ 51 2802
+ 2856 737
= 2857 580
imp 2855 2858
imp 572 2859
all 2860
+ 2813 693
= 2862 8
+ 51 2813
+ 2864 746
= 2865 213
imp 2863 2866
imp 585 2867
all 2868
all 2869
+ 2826 96
= 2871 8
+ 51 2826
+ 2873 486
= 2874 213
imp 2872 2875
imp 585 2876
all 2877
all 2878
all 2879
spec 607 2782 608
spec 2880 659 2881
spec 2870 1 2882
spec 2861 2777 2883
spec 2853 8 2884
mp 572 2885 614
+ 2776 658
= 2887 2776
+ 2788 667
= 2889 2788
+ 51 2788
+ 2891 774
+ 55 2788
= 2892 2893
imp 2890 2894
imp 349 2895
+ 2801 679
= 2897 8
+ 51 2801
+ 2899 781
= 2900 381
imp 2898 2901
imp 349 2902
all 2903
+ 2812 692
= 2905 8
+ 51 2812
+ 2907 789
= 2908 213
imp 2906 2909
imp 386 2910
all 2911
all 2912
+ 2825 96
= 2914 8
+ 51 2825
+ 2916 413
= 2917 213
imp 2915 2918
imp 386 2919
all 2920
all 2921
all 2922
spec 429 2776 442
spec 2923 658 2924
spec 2913 54 2925
spec 2904 2776 2926
spec 2896 20 2927
mp 349 2928 448
+ 55 54
+ 2930 812
= 2931 2930
imp 453 2932
imp 453 2933
= 2931 381
imp 1325 2935
imp 453 2936
all 2937
= 2931 213
imp 1325 2939
imp 472 2940
all 2941
all 2942
+ 2930 486
= 2944 213
imp 592 2945
imp 472 2946
all 2947
all 2948
all 2949
spec 502 54 515
spec 2950 1 2951
spec 2943 54 2952
spec 2938 54 2953
spec 2934 96 2954
mp 453 2955 521
mp 453 2956 521
mp 2888 2929 2957
mp 2845 2886 2958
mp 2787 2843 2959
= 2241 2784
+ 341 2790
= 228 2962
+ 2962 0
= 2722 2964
imp 1843 2965
imp 2963 2966
= 2735 8
= 2736 11
imp 1957 2969
imp 2968 2970
all 2971
s 202
= 2973 8
+ 2973 20
= 2975 11
imp 183 2976
imp 2974 2977
all 2978
all 2979
spec 190 2241 249
spec 2980 20 2981
spec 2972 2784 2982
spec 2967 661 2983
= 228 0
+ 54 111
= 2986 0
+ 350 1
+ 195 2988
+ 341 2989
+ 51 2990
+ 937 2991
+ 343 2990
= 2993 2783
+ 369 1
+ 329 2995
+ 195 2996
+ 356 2997
= 2998 2790
+ 51 2997
+ 946 3000
= 3001 2795
imp 2999 3002
imp 572 3003
+ 387 1
+ 351 3005
+ 329 3006
+ 375 3007
= 3008 8
+ 51 3007
+ 956 3010
= 3011 580
imp 3009 3012
imp 572 3013
all 3014
+ 404 1
+ 370 3016
+ 351 3017
+ 393 3018
= 3019 8
+ 51 3018
+ 967 3021
= 3022 213
imp 3020 3023
imp 585 3024
all 3025
all 3026
spec 2410 2990 2411
spec 3027 1 3028
spec 3015 2783 3029
spec 3004 0 3030
mp 572 3031 614
+ 342 2989
= 3033 2782
+ 355 2996
= 3035 2789
+ 51 2996
+ 457 3037
= 3038 2848
imp 3036 3039
imp 572 3040
+ 374 3006
= 3042 8
+ 51 3006
+ 466 3044
= 3045 580
imp 3043 3046
imp 572 3047
all 3048
+ 392 3017
= 3050 8
+ 51 3017
+ 476 3052
= 3053 213
imp 3051 3054
imp 585 3055
all 3056
all 3057
spec 1277 2989 1278
spec 3058 1 3059
spec 3049 2782 3060
spec 3041 8 3061
mp 572 3062 614
+ 337 2988
= 3064 2776
+ 352 2995
= 3066 2788
+ 51 2995
+ 528 3068
= 3069 2891
imp 3067 3070
imp 572 3071
+ 371 3005
= 3073 8
+ 51 3005
+ 537 3075
= 3076 580
imp 3074 3077
imp 572 3078
all 3079
+ 389 3016
= 3081 8
+ 51 3016
+ 546 3083
= 3084 213
imp 3082 3085
imp 585 3086
all 3087
all 3088
spec 1314 2988 1315
spec 3089 1 3090
spec 3080 2776 3091
spec 3072 20 3092
mp 572 3093 614
+ 55 1
+ 573 3095
= 3096 2930
imp 453 3097
imp 349 3098
= 3096 381
imp 1325 3100
imp 349 3101
all 3102
= 3096 213
imp 1325 3104
imp 386 3105
all 3106
all 3107
+ 573 413
= 3109 213
imp 592 3110
imp 386 3111
all 3112
all 3113
all 3114
spec 429 54 442
spec 3115 1 3116
spec 3108 54 3117
spec 3103 54 3118
spec 3099 96 3119
mp 349 3120 448
mp 453 3121 521
mp 3065 3094 3122
mp 3034 3063 3123
mp 2994 3032 3124
= 96 2991
= 2986 1347
imp 1957 3127
imp 1346 3128
= 203 0
= 503 11
imp 3130 3131
imp 1351 3132
all 3133
spec 1357 96 1358
spec 3134 937 3135
spec 3129 2991 3136
mp 1069 3137 1184
+ 341 2997
= 0 3139
= 3139 0
spec 6 96 249
+ 1 2990
+ 1 2997
= 3144 5
= 2997 0
+ 1 2989
+ 1 2996
= 3148 5
= 2996 0
+ 1 2988
+ 1 2995
= 3152 5
= 2995 0
+ 96 1
add0 96
law 3156
= 2995 2
spec 56 96 249
refl 2988
law 3160
subst 3158 350 96 3159 3161
subst 3154 3155 96 3157 3162
refl 3151
law 3164
subst 3153 2988 96 3163 3165
+ 0 2995
= 2996 3167
refl 2989
law 3169
subst 3168 195 1 1113 3170
subst 3150 3151 827 3166 3171
subst 3150 827 96 3142 3172
refl 3147
law 3174
subst 3149 2989 96 3173 3175
+ 0 2996
= 2997 3177
refl 2990
law 3179
subst 3178 341 1 915 3180
subst 3146 3147 827 3176 3181
subst 3146 827 96 3142 3182
refl 3143
law 3184
subst 3145 2990 96 3183 3185
+ 0 2997
= 3139 3187
refl 2991
law 3189
subst 3188 51 1 926 3190
subst 3141 3143 827 3186 3191
subst 3141 827 96 3142 3192
subst 3140 2991 96 3193 3190
mp 3126 3138 3194
subst 2987 2992 2784 3125 3195
spec 193 96 249
subst 2985 591 2784 3196 3197
mp 2961 2984 3198
mp 847 3199 932
subst 2781 2785 2779 2960 3200
refl 2766
law 3202
subst 2780 2766 2779 3201 3203
+ 2779 1405
+ 2778 1192
= 3206 2778
+ 2793 1197
= 3208 2793
+ 2797 1411
= 3210 2797
imp 3209 3211
imp 572 3212
+ 369 2801
+ 329 3214
+ 3215 1205
= 3216 8
+ 51 3215
+ 3218 1422
= 3219 580
imp 3217 3220
imp 572 3221
all 3222
+ 387 2812
+ 351 3224
+ 3225 1214
= 3226 8
+ 51 3225
+ 3228 1434
= 3229 213
imp 3227 3230
imp 585 3231
all 3232
all 3233
+ 404 2825
+ 370 3235
+ 3236 96
= 3237 8
+ 51 3236
+ 3239 486
= 3240 213
imp 3238 3241
imp 585 3242
all 3243
all 3244
all 3245
spec 607 2778 608
spec 3246 1192 3247
spec 3234 1 3248
spec 3223 2778 3249
spec 3213 0 3250
mp 572 3251 614
+ 2777 934
= 3253 2777
+ 2792 941
= 3255 2792
+ 2850 1246
= 3257 2850
imp 3256 3258
imp 572 3259
+ 3214 951
= 3261 8
+ 51 3214
+ 3263 1253
= 3264 580
imp 3262 3265
imp 572 3266
all 3267
+ 3224 962
= 3269 8
+ 51 3224
+ 3271 1261
= 3272 213
imp 3270 3273
imp 585 3274
all 3275
all 3276
+ 3235 96
= 3278 8
+ 51 3235
+ 3280 486
= 3281 213
imp 3279 3282
imp 585 3283
all 3284
all 3285
all 3286
spec 607 2777 608
spec 3287 934 3288
spec 3277 1 3289
spec 3268 2777 3290
spec 3260 8 3291
mp 572 3292 614
+ 2893 1034
= 3294 2893
imp 2890 3295
imp 453 3296
+ 55 2801
+ 3298 1039
= 3299 381
imp 2898 3300
imp 453 3301
all 3302
+ 55 2812
+ 3304 1045
= 3305 213
imp 2906 3306
imp 472 3307
all 3308
all 3309
+ 55 2825
+ 3311 486
= 3312 213
imp 2915 3313
imp 472 3314
all 3315
all 3316
all 3317
spec 502 2776 515
spec 3318 658 3319
spec 3310 54 3320
spec 3303 2776 3321
spec 3297 20 3322
mp 453 3323 521
mp 2888 3324 2957
mp 3254 3293 3325
mp 3207 3252 3326
= 2767 2779
+ 341 2793
= 2714 3329
+ 3329 0
= 2774 3331
imp 1582 3332
imp 3330 3333
= 2733 8
+ 2733 1
= 3336 11
imp 1582 3337
imp 3335 3338
all 3339
= 2753 8
+ 2753 20
= 3342 11
imp 183 3343
imp 3341 3344
all 3345
all 3346
spec 190 2767 249
spec 3347 1 3348
spec 3340 2779 3349
spec 3334 1405 3350
= 2714 0
+ 54 2720
+ 54 2713
= 3354 0
+ 328 2988
+ 341 3356
+ 51 3357
+ 937 3358
+ 343 3357
= 3360 2778
+ 350 2995
+ 195 3362
+ 356 3363
= 3364 2793
+ 51 3363
+ 946 3366
= 3367 2797
imp 3365 3368
imp 572 3369
+ 369 3005
+ 329 3371
+ 375 3372
= 3373 8
+ 51 3372
+ 956 3375
= 3376 580
imp 3374 3377
imp 572 3378
all 3379
+ 387 3016
+ 351 3381
+ 393 3382
= 3383 8
+ 51 3382
+ 967 3385
= 3386 213
imp 3384 3387
imp 585 3388
all 3389
all 3390
spec 2410 3357 2411
spec 3391 1 3392
spec 3380 2778 3393
spec 3370 0 3394
mp 572 3395 614
+ 342 3356
= 3397 2777
+ 355 3362
= 3399 2792
+ 51 3362
+ 457 3401
= 3402 2850
imp 3400 3403
imp 572 3404
+ 374 3371
= 3406 8
+ 51 3371
+ 466 3408
= 3409 580
imp 3407 3410
imp 572 3411
all 3412
+ 392 3381
= 3414 8
+ 51 3381
+ 476 3416
= 3417 213
imp 3415 3418
imp 585 3419
all 3420
all 3421
spec 1277 3356 1278
spec 3422 1 3423
spec 3413 2777 3424
spec 3405 8 3425
mp 572 3426 614
+ 55 2995
+ 528 3428
= 3429 2893
imp 3067 3430
imp 349 3431
+ 55 3005
+ 537 3433
= 3434 381
imp 3074 3435
imp 349 3436
all 3437
+ 55 3016
+ 546 3439
= 3440 213
imp 3082 3441
imp 386 3442
all 3443
all 3444
spec 1698 2988 1699
spec 3445 54 3446
spec 3438 2776 3447
spec 3432 20 3448
mp 349 3449 448
mp 3065 3450 3122
mp 3398 3427 3451
mp 3361 3396 3452
= 2720 3358
= 2713 0
= 3354 1347
imp 3455 3456
imp 1346 3457
= 2732 0
+ 54 2732
= 3460 11
imp 3459 3461
imp 1351 3462
all 3463
spec 1357 2720 1358
spec 3464 937 3465
spec 3458 3358 3466
mp 1069 3467 1184
+ 661 2991
+ 660 2990
= 3470 3357
+ 669 2997
= 3472 3363
+ 673 3000
= 3474 3366
imp 3473 3475
imp 572 3476
+ 681 3007
= 3478 8
+ 685 3010
= 3480 580
imp 3479 3481
imp 572 3482
all 3483
+ 694 3018
= 3485 8
+ 698 3021
= 3487 213
imp 3486 3488
imp 585 3489
all 3490
all 3491
spec 718 2990 719
spec 3492 1 3493
spec 3484 3357 3494
spec 3477 0 3495
mp 572 3496 614
+ 659 2989
= 3498 3356
+ 668 2996
= 3500 3362
+ 729 3037
= 3502 3401
imp 3501 3503
imp 572 3504
+ 680 3006
= 3506 8
+ 737 3044
= 3508 580
imp 3507 3509
imp 572 3510
all 3511
+ 693 3017
= 3513 8
+ 746 3052
= 3515 213
imp 3514 3516
imp 585 3517
all 3518
all 3519
+ 756 486
= 3521 213
imp 755 3522
imp 585 3523
all 3524
all 3525
all 3526
spec 607 659 608
spec 3527 2989 3528
spec 3520 1 3529
spec 3512 3356 3530
spec 3505 8 3531
mp 572 3532 614
+ 658 2988
= 3534 2988
+ 667 2995
= 3536 2995
+ 774 3068
= 3538 3428
imp 3537 3539
imp 453 3540
+ 679 3005
= 3542 8
+ 781 3075
= 3544 381
imp 3543 3545
imp 453 3546
all 3547
+ 692 3016
= 3549 8
+ 789 3083
= 3551 213
imp 3550 3552
imp 472 3553
all 3554
all 3555
spec 805 2988 806
spec 3556 54 3557
spec 3548 2988 3558
spec 3541 20 3559
mp 453 3560 521
+ 812 3095
= 3562 3095
imp 572 3563
imp 349 3564
= 571 8
= 3562 381
imp 3566 3567
imp 349 3568
all 3569
= 3562 213
imp 3566 3571
imp 386 3572
all 3573
all 3574
+ 812 413
= 3576 213
imp 828 3577
imp 386 3578
all 3579
all 3580
all 3581
spec 429 1 442
spec 3582 1 3583
spec 3575 54 3584
spec 3570 1 3585
spec 3565 96 3586
mp 349 3587 448
mp 572 3588 614
mp 3535 3561 3589
mp 3499 3533 3590
mp 3471 3497 3591
= 2713 851
imp 1957 3593
imp 849 3594
= 2732 11
imp 3130 3596
imp 855 3597
all 3598
spec 867 96 868
spec 3599 661 3600
spec 3595 2991 3601
mp 847 3602 932
mp 3126 3603 3194
subst 3455 3469 3358 3592 3604
mp 3454 3468 3605
subst 3355 3359 2779 3453 3606
spec 193 2720 249
subst 3352 3353 2779 3607 3608
mp 3328 3351 3609
mp 1578 3610 2098
subst 2775 3205 2779 3327 3611
subst 2775 2779 2766 3204 3612
mp 2772 2773 3613
intro 3614
mp 2731 2770 3615
+ 2735 0
= 3617 111
imp 3618 83
all 3619
imp 3620 83
= 2741 2639
imp 3622 83
all 3623
imp 3624 83
imp 2219 3625
imp 3621 3626
+ 2973 0
= 3628 203
imp 3629 83
all 3630
imp 3631 83
+ 2975 0
= 3633 2651
imp 3634 83
all 3635
imp 3636 83
imp 92 3637
imp 3632 3638
all 3639
s 405
+ 3641 0
= 3642 96
imp 3643 83
all 3644
imp 3645 83
+ 3641 20
+ 3647 0
= 3648 119
imp 3649 83
all 3650
imp 3651 83
imp 92 3652
imp 3646 3653
all 3654
all 3655
spec 128 2241 249
spec 3656 20 3657
spec 3640 20 3658
spec 3627 96 3659
mp 233 3660 249
mp 240 3661 249
mp 2727 3616 3662
mp 2719 2721 3663
intro 3664
mp 2704 2712 3665
mp 233 249 3666
mp 235 2703 3667
intro 3668
imp 242 83
imp 236 3670
mp 242 249 249
intro 3672
intro 3673
mp 3671 249 3674
intro 3675
dne 3676
mp 242 3669 3677
intro 3678
mp 236 249 249
intro 3680
intro 3681
mp 3671 249 3682
intro 3683
dne 3684
mp 236 3679 3685
intro 3686
intro 3687
intro 3688
gen 3689
gen 3690
gen 3691
gen 3692
intro 3693
imp 158 83
spec 180 0 249
spec 179 8 3696
mp 3695 3697 249
mp 166 249 3698
intro 3699
dne 3700
intro 3701
gen 3702
gen 3703
mp 227 3694 3704
intro 3705
* 405 8
+ 3707 203
* 202 8
+ 3709 111
+ 3708 3710
= 3711 0
* 204 0
+ 3713 206
+ 405 202
* 3715 8
+ 203 111
+ 3716 3717
= 3718 0
+ 70 206
* 96 8
+ 3721 3717
+ 3721 0
= 3722 3723
refl 3720
law 3725
subst 3724 206 8 249 3726
+ 64 3717
= 3718 3728
refl 3714
law 3730
subst 3729 204 20 249 3731
subst 3719 3720 213 3727 3732
* 0 203
* 0 202
+ 3735 2713
+ 3734 3736
= 0 3718
+ 3734 3735
+ 3739 2713
* 8 202
* 8 405
+ 3741 3742
+ 3743 0
+ 3742 0
+ 3741 3745
= 3744 3746
* 20 405
+ 3748 8
+ 3749 0
+ 3748 11
= 3750 3751
all 3752
spec 26 3734 249
spec 3753 3735 3754
spec 3747 2713 3755
+ 3739 206
+ 3743 3717
= 3758 3744
+ 0 203
= 2182 3760
spec 18 111 249
spec 3761 96 3762
refl 3757
law 3764
subst 3759 206 2713 3763 3765
+ 0 3717
= 3718 3767
= 3716 0
* 2752 0
+ 202 405
* 3771 8
= 3772 0
+ 210 208
+ 3709 3707
= 3775 0
+ 3734 208
+ 3741 3707
+ 3741 0
= 3778 3779
* 405 0
* 0 405
= 3781 3782
spec 66 202 249
spec 3783 0 3784
refl 3777
law 3786
subst 3780 208 3735 3785 3787
+ 0 3707
= 3775 3789
= 208 3735
spec 66 203 249
spec 3791 0 3792
refl 3774
law 3794
subst 3790 210 3734 3793 3795
subst 3776 3777 3739 3788 3796
* 3771 0
+ 208 3781
= 3798 3799
+ 405 8
* 3801 0
+ 3781 59
= 3802 3803
all 3804
spec 80 203 249
spec 3805 202 3806
spec 3800 0 3807
subst 3773 3774 3739 3797 3808
= 3716 64
+ 405 0
+ 0 405
= 3811 3812
spec 18 202 249
spec 3813 203 3814
refl 3713
law 3816
subst 3810 204 2752 3815 3817
subst 3769 3770 3739 3809 3818
subst 3768 3713 3739 3819 3731
subst 3719 3757 3740 3766 3820
subst 3719 3740 3737 3756 3821
subst 3738 3714 3737 3822 3731
+ 3735 111
+ 3734 96
+ 3824 3825
+ 3742 203
+ 3741 111
+ 3827 3828
= 3829 0
+ 3734 2713
+ 3735 3831
+ 3742 3779
= 3833 3746
v n8
* 20 3835
+ 3836 11
+ 3836 0
+ 8 3838
= 3837 3839
all 3840
spec 37 3735 249
spec 3841 3734 3842
spec 3834 2713 3843
+ 111 3825
+ 3735 3845
+ 203 3828
+ 3742 3847
= 3848 3745
= 3847 0
+ 3734 206
+ 3741 3717
= 3852 3779
refl 3851
law 3854
subst 3853 206 2713 3763 3855
+ 203 3779
+ 3741 2182
= 3857 3858
+ 202 11
+ 8 2196
= 3860 3861
all 3862
spec 37 111 249
spec 3863 3734 3864
spec 3859 96 3865
subst 3850 3851 3831 3856 3866
refl 3846
law 3868
subst 3849 3845 3831 3867 3869
+ 3827 0
+ 3742 2182
= 3871 3872
+ 3836 8
+ 3874 0
= 3875 3837
all 3876
spec 26 3735 249
spec 3877 111 3878
spec 3873 3825 3879
subst 3830 3846 3832 3870 3880
subst 3830 3832 3737 3844 3881
+ 3824 211
+ 3827 3710
= 3884 3871
+ 0 111
= 3710 3886
refl 211
law 3888
subst 3887 210 3734 3793 3889
refl 3883
law 3891
subst 3885 211 3825 3890 3892
+ 0 3710
= 3711 3894
= 3708 3760
refl 209
law 3897
subst 3896 208 3735 3785 3898
refl 212
law 3900
subst 3895 209 3824 3899 3901
subst 3712 3883 3826 3893 3902
subst 3712 3826 3737 3882 3903
subst 3712 3737 3714 3823 3904
subst 3712 3714 213 3733 3905
intro 3906
intro 3907
gen 3908
gen 3909
gen 3910
gen 3911
gen 3912
gen 3913
gen 3914
mp 223 3706 3915
intro 3916
+ 329 8
= 0 3918
= 3918 0
spec 6 0 249
= 3918 16
refl 196
law 3923
subst 3922 195 1 1113 3924
subst 3920 5 0 3921 3925
subst 3919 196 0 3926 3924
subst 183 0 196 3927 249
intro 3928
gen 3929
gen 3930
gen 3931
mp 201 3917 3932
intro 3933
spec 18 0 249
spec 17 54 3935
s 2
s 1099
= 3938 147
refl 3937
law 3940
subst 3939 2 0 1367 3941
addS 0 1
law 3943
subst 1973 3937 147 3942 3944
subst 2223 263 147 3945 2225
subst 633 263 192 3936 3946
gen 3947
mp 194 3934 3948
intro 3949
= 206 0
+ 8 20
= 2720 28
refl 3952
law 3954
subst 3953 20 0 249 3955
+ 0 96
= 206 3957
refl 184
law 3959
subst 3958 96 8 249 3960
subst 3951 3952 11 3956 3961
intro 3962
intro 3963
gen 3964
gen 3965
gen 3966
gen 3967
mp 191 3950 3968
intro 3969
= 0 8
imp 3971 83
spec 169 0 249
spec 168 8 3973
imp 105 83
imp 3975 246
spec 160 8 249
spec 3976 0 3977
mp 154 3978 249
mp 158 3974 3979
imp 183 105
spec 94 8 249
spec 3981 0 3982
refl 0
law 3984
subst 3971 0 8 249 3985
mp 88 3983 3986
mp 92 249 3987
intro 3988
mp 3972 3980 3989
intro 3990
gen 3991
gen 3992
mp 181 3970 3993
intro 3994
= 131 20
imp 3996 83
all 3997
imp 3998 83
spec 143 8 249
= 2242 20
imp 4001 83
all 4002
imp 4003 83
imp 92 2246
imp 4004 4005
= 229 20
imp 4007 83
all 4008
imp 4009 83
= 229 8
imp 4011 83
all 4012
imp 4013 83
imp 92 4014
imp 4010 4015
all 4016
spec 109 9 249
spec 4017 0 4018
spec 4006 8 4019
imp 183 83
imp 4021 2246
imp 105 4022
spec 169 8 249
spec 4023 0 4024
mp 92 4025 249
mp 162 4026 249
mp 166 4020 4027
mp 158 4028 249
mp 3999 4000 4029
intro 4030
dne 4031
intro 4032
intro 4033
gen 4034
gen 4035
mp 174 3995 4036
intro 4037
spec 152 0 249
mp 146 4039 249
spec 231 0 249
+ 228 8
= 4042 0
= 0 96
= 0 117
refl 119
law 4046
subst 4045 119 20 249 4047
refl 20
law 4049
subst 4044 20 119 4048 4050
= 4042 112
= 0 20
refl 8
law 4054
subst 4053 8 147 249 4055
+ 54 3957
+ 96 147
+ 111 9
= 0 4059
= 4059 0
+ 96 192
+ 111 1190
= 4063 0
+ 54 97
+ 54 2639
= 4066 192
= 112 3886
spec 18 96 249
spec 4068 0 4069
refl 4065
law 4071
subst 4067 97 3957 4070 4072
+ 111 192
+ 54 112
= 4074 4075
+ 203 11
+ 8 2182
= 4077 4078
all 4079
spec 37 96 249
spec 4080 54 4081
spec 4076 0 4082
subst 4064 4065 4057 4073 4083
= 4059 112
refl 4058
law 4086
subst 4085 147 192 3947 4087
subst 4061 4062 4057 4084 4088
subst 4060 4058 4057 4089 4087
+ 591 0
+ 2986 8
= 4092 0
+ 2986 0
= 4094 4075
+ 1190 0
+ 54 11
= 4096 4097
all 4098
spec 26 54 249
spec 4099 96 4100
spec 4095 0 4101
subst 4093 4065 4057 4073 4102
= 4042 16
spec 4068 54 4069
= 0 644
= 644 0
s 3155
+ 111 1
s 4109
= 4110 147
refl 4108
law 4112
subst 4111 3155 96 3157 4113
addS 96 1
law 4115
subst 4107 4108 2241 4114 4116
refl 283
law 4118
subst 4106 283 2241 4117 4119
subst 2985 283 591 4105 4120
refl 2242
law 4122
subst 4104 2241 591 4121 4123
subst 4043 4091 4057 4103 4124
subst 4043 4057 4058 4090 4125
subst 4052 147 8 4056 4126
subst 4043 119 20 4051 4127
mp 4001 4041 4128
intro 4129
mp 233 249 4130
intro 4131
gen 4132
mp 150 4040 4133
intro 4134
dne 4135
mp 4004 249 4136
intro 4137
= 96 97
subst 3971 0 1 249 3985
= 0 3155
refl 884
law 4142
subst 4141 884 20 886 4143
subst 4139 1 0 4140 4144
subst 1843 28 8 249 4145
mp 40 249 4146
intro 4147
dne 4148
mp 4004 249 4149
intro 4150
mp 146 4138 4151
intro 4152
dne 4153
mp 4004 249 4154
intro 4155
gen 4156
mp 91 249 4157
intro 4158
dne 4159
intro 4160
intro 4161
gen 4162
gen 4163
mp 170 4038 4164
intro 4165
= 11 130
imp 4167 83
all 4168
imp 4169 83
imp 224 4170
all 4171
imp 160 4172
all 4173
imp 86 83
= 11 1
imp 4176 83
all 4177
imp 4178 83
imp 4175 4179
all 4180
ind 160
spec 86 0 249
mp 86 249 4183
intro 4184
dne 4185
intro 4186
gen 4187
mp 4181 4182 4188
= 28 2241
imp 4190 83
all 4191
imp 4192 83
= 11 228
imp 4194 83
all 4195
imp 4196 83
spec 137 0 249
spec 136 20 4198
= 11 111
imp 4200 83
all 4201
imp 4202 83
imp 2705 4203
spec 4204 0 249
= 229 9
imp 4206 83
all 4207
imp 4208 83
imp 2219 4209
spec 137 20 249
spec 4210 0 4211
mp 105 4212 249
subst 4014 147 8 4056 4213
mp 4004 249 4214
intro 4215
mp 3975 4205 4216
mp 246 4199 4217
subst 4197 147 8 4056 4218
mp 4193 249 4219
intro 4220
gen 4221
mp 150 4040 4222
intro 4223
dne 4224
mp 4170 249 4225
intro 4226
= 11 2241
imp 4228 83
all 4229
imp 4230 83
spec 86 9 249
subst 4231 1 0 4140 4232
mp 4170 249 4233
intro 4234
mp 146 4227 4235
intro 4236
dne 4237
intro 4238
gen 4239
intro 4240
gen 4241
mp 4174 4189 4242
mp 161 4166 4243
intro 4244
= 147 1
imp 4246 83
= 9 147
imp 4248 83
all 4249
imp 4250 83
imp 4247 4251
imp 152 4252
all 4253
imp 2088 83
= 1 147
imp 4256 83
all 4257
imp 4258 83
imp 4255 4259
ind 152
mp 2088 249 2094
intro 4262
dne 4263
intro 4264
mp 4260 4261 4265
= 147 147
spec 4249 0 249
refl 147
law 4269
mp 4267 4268 4270
intro 4271
intro 4272
intro 4273
gen 4274
mp 4254 4266 4275
mp 153 4245 4276
intro 4277
nz 0
law 4279
+ 8 147
= 4281 1099
+ 0 9
= 4283 2
= 9 1
imp 4284 4285
+ 0 130
= 4287 16
= 130 8
imp 4288 4289
all 4290
spec 49 147 249
spec 4291 1 4292
spec 4286 8 4293
+ 20 9
= 4295 0
+ 130 8
= 4297 0
= 0 884
refl 1099
law 4300
subst 4299 1099 8 1101 4301
subst 4298 8 1099 4302 249
+ 54 16
= 0 4297
+ 1352 8
= 4306 0
+ 54 21
= 4308 192
= 28 45
spec 18 8 249
spec 4310 0 4311
refl 4097
law 4313
subst 4309 11 16 4312 4314
+ 1352 0
+ 54 28
= 4316 4317
spec 4099 8 4100
spec 4318 0 4319
subst 4307 4097 4304 4315 4320
= 4297 16
spec 4310 54 4311
s 884
= 4324 147
refl 3938
law 4326
subst 4325 1099 8 1101 4327
addS 8 1
law 4329
subst 850 3938 9 4328 4330
subst 2690 234 9 4331 2692
subst 639 234 1190 4323 4332
refl 10
law 4334
subst 4322 9 1190 4333 4335
subst 4298 4096 4304 4321 4336
subst 4305 10 4304 4337 4335
+ 8 192
+ 20 1190
= 4340 0
+ 20 192
= 4342 4317
+ 96 11
+ 8 97
= 4344 4345
all 4346
spec 37 8 249
spec 4347 54 4348
spec 4343 0 4349
subst 4341 4097 4304 4315 4350
= 4295 28
refl 4281
law 4353
subst 4352 147 192 3947 4354
subst 4296 4339 4304 4351 4355
subst 4296 4304 10 4338 4356
subst 4296 10 1099 4303 4357
mp 4282 4294 4358
mp 4246 4280 4359
mp 83 249 4360
intro 4361
gen 4362
mp 141 249 4363
intro 4364
dne 4365
intro 4366
gen 4367
mp 144 4278 4368
intro 4369
= 2242 130
imp 4371 83
all 4372
imp 4373 83
spec 4372 0 249
+ 2241 8
= 4376 147
= 0 119
refl 28
law 4379
subst 4378 28 8 249 4380
subst 4053 8 28 4381 4055
= 4376 0
+ 54 45
s 28
s 119
= 0 4386
= 4386 0
+ 45 54
+ 8 96
+ 4390 54
= 4391 0
+ 0 1352
= 4339 4097
spec 37 0 249
spec 36 54 4395
spec 4394 20 4396
+ 0 267
+ 8 283
= 4399 11
= 97 3957
spec 18 20 249
spec 4401 54 4402
refl 4398
law 4404
subst 4400 267 1352 4403 4405
+ 4390 0
= 4407 4345
spec 26 0 249
spec 25 20 4409
spec 4408 54 4410
subst 4392 4398 4393 4406 4411
subst 4392 4393 4384 4397 4412
s 45
= 0 4391
+ 45 1
s 4416
+ 4390 1
s 4418
= 4419 147
add0 45
law 4421
refl 4417
law 4423
subst 4420 4416 45 4422 4424
addS 45 1
law 4426
subst 4392 4417 4414 4425 4427
refl 4389
law 4429
subst 4415 4389 4414 4428 4430
= 4386 147
spec 4401 0 4402
refl 4385
law 4434
subst 4432 28 45 4433 4435
subst 4388 4414 4389 4431 4436
subst 4388 4389 4384 4413 4437
subst 4387 4385 4384 4438 4435
+ 591 8
= 4440 0
+ 54 119
= 4442 192
refl 4317
law 4444
subst 4443 28 45 4433 4445
= 4091 4065
spec 4099 20 4100
spec 4447 0 4448
subst 4441 4317 4384 4446 4449
= 4376 16
= 0 283
= 4108 147
refl 4324
law 4454
subst 4453 884 20 886 4455
addS 20 1
law 4457
subst 856 4324 130 4456 4458
refl 267
law 4460
subst 4452 267 130 4459 4461
subst 2370 267 1352 4403 4462
refl 131
law 4464
subst 4451 130 1352 4463 4465
subst 4383 4316 4384 4450 4466
subst 4383 4384 4385 4439 4467
subst 4377 28 8 4382 4468
mp 132 4375 4469
intro 4470
mp 4374 249 4471
intro 4472
gen 4473
mp 91 249 4474
intro 4475
dne 4476
intro 4477
gen 4478
gen 4479
mp 138 4370 4480
intro 4481
+ 203 96
+ 4483 0
= 4484 117
imp 4485 83
all 4486
imp 4487 83
+ 202 111
+ 4489 0
= 4490 4483
imp 4491 83
all 4492
imp 4493 83
+ 4483 11
= 4495 117
spec 4492 11 249
+ 4489 21
= 4498 3957
= 0 203
= 0 2201
refl 2651
law 4502
subst 4501 2651 111 249 4503
refl 111
law 4505
subst 4500 111 2651 4504 4506
= 4498 2202
= 0 2639
refl 97
law 4510
subst 4509 97 20 249 4511
subst 4044 20 97 4512 4050
= 4498 0
+ 96 203
+ 8 4515
+ 0 4516
+ 2651 97
+ 2201 2639
= 0 4519
= 4519 0
+ 8 203
+ 4522 3957
+ 20 202
+ 8 111
+ 4524 4525
= 4526 0
+ 0 4515
+ 8 4528
spec 4347 0 4348
spec 35 4515 4530
+ 203 3957
+ 8 4532
+ 202 4525
+ 20 4534
= 4535 28
= 4534 0
+ 0 4483
+ 8 4489
= 4539 11
+ 0 202
= 2196 4541
spec 18 203 249
spec 4542 96 4543
refl 4538
law 4545
subst 4540 4483 4515 4544 4546
+ 405 11
+ 8 3811
= 4548 4549
all 4550
spec 37 203 249
spec 4551 0 4552
spec 3862 96 4553
subst 4537 4538 4528 4547 4554
refl 4533
law 4556
subst 4536 4532 4528 4555 4557
+ 4524 0
+ 20 2196
= 4559 4560
+ 119 0
= 4562 4344
all 4563
spec 26 8 249
spec 4564 203 4565
spec 4561 3957 4566
subst 4527 4533 4529 4558 4567
subst 4527 4529 4517 4531 4568
+ 4522 97
+ 4524 2639
= 4571 4559
refl 4570
law 4573
subst 4572 97 3957 4070 4574
+ 0 2639
= 4519 4576
spec 4542 8 4543
refl 4518
law 4579
subst 4577 2651 4522 4578 4580
subst 4521 4570 4523 4575 4581
subst 4521 4523 4517 4569 4582
subst 4520 4518 4517 4583 4580
+ 4515 16
+ 111 202
+ 4586 3952
= 4587 0
+ 0 4522
+ 96 4589
+ 8 4524
+ 111 4591
= 4592 0
+ 96 4522
+ 0 4594
+ 111 4524
+ 8 4596
= 4597 11
+ 111 28
+ 20 112
= 4599 4600
spec 4080 8 4081
spec 4601 203 4602
refl 4595
law 4604
subst 4598 4594 4516 4603 4605
+ 111 11
+ 8 112
= 4607 4608
spec 4080 0 4081
spec 4609 4522 4610
subst 4593 4595 4517 4606 4611
+ 203 16
+ 96 4613
+ 202 3952
+ 111 4615
= 4616 112
= 4615 0
+ 0 2651
+ 8 2201
= 4620 11
refl 4619
law 4622
subst 4621 2651 4522 4578 4623
spec 3862 8 4553
subst 4618 4619 4589 4624 4625
refl 4614
law 4627
subst 4617 4613 4589 4626 4628
+ 4586 0
+ 111 2196
= 4630 4631
+ 2651 0
= 4633 4077
all 4634
spec 26 96 249
spec 4635 203 4636
spec 4632 16 4637
subst 4588 4614 4590 4629 4638
subst 4588 4590 4517 4612 4639
+ 4515 11
+ 4586 21
= 4642 4630
refl 4641
law 4644
subst 4643 11 16 4312 4645
+ 0 21
= 4498 4647
refl 4495
law 4649
subst 4648 4483 4515 4544 4650
subst 4514 4641 4585 4646 4651
subst 4514 4585 4517 4640 4652
subst 4514 4517 4518 4584 4653
subst 4508 97 20 4513 4654
subst 4499 2651 111 4507 4655
mp 4496 4497 4656
intro 4657
mp 4494 249 4658
intro 4659
gen 4660
mp 100 249 4661
intro 4662
dne 4663
mp 4488 249 4664
intro 4665
gen 4666
mp 115 249 4667
intro 4668
dne 4669
intro 4670
intro 4671
gen 4672
gen 4673
gen 4674
gen 4675
mp 129 4482 4676
intro 4677
= 112 20
imp 4679 83
all 4680
imp 4681 83
= 2182 96
imp 4683 83
all 4684
imp 4685 83
= 4607 20
spec 4684 11 249
+ 203 21
= 4689 0
= 4689 16
= 0 111
= 0 862
refl 2639
law 4694
subst 4693 2639 96 249 4695
refl 96
law 4697
subst 4692 96 2639 4696 4698
+ 0 4525
+ 2639 0
+ 862 8
= 0 4702
= 4702 0
+ 4525 0
+ 20 203
+ 4706 8
= 4707 0
+ 8 3886
spec 35 111 4530
+ 20 2651
= 4711 28
spec 3761 0 3762
refl 4608
law 4714
subst 4712 112 3886 4713 4715
+ 4706 0
+ 20 2182
= 4717 4718
spec 4564 111 4565
spec 4719 0 4720
subst 4708 4608 4709 4716 4721
subst 4708 4709 4700 4710 4722
= 4702 16
spec 3761 8 3762
refl 4701
law 4726
subst 4724 2639 4525 4725 4727
subst 4704 4705 4700 4723 4728
subst 4703 4701 4700 4729 4727
+ 111 16
+ 203 3952
= 4732 0
+ 8 862
= 4734 11
refl 4576
law 4736
subst 4735 2639 4525 4725 4737
spec 3863 0 3864
spec 4079 8 4739
subst 4733 4576 4700 4738 4740
= 4689 2182
refl 4607
law 4743
subst 4742 11 16 4312 4744
subst 4690 4731 4700 4741 4745
subst 4690 4700 4701 4730 4746
subst 4691 2639 96 4699 4747
subst 4690 97 20 4513 4748
mp 4687 4688 4749
intro 4750
mp 4686 249 4751
intro 4752
gen 4753
mp 100 249 4754
intro 4755
dne 4756
mp 4682 249 4757
intro 4758
gen 4759
mp 100 249 4760
intro 4761
dne 4762
intro 4763
intro 4764
gen 4765
gen 4766
gen 4767
mp 110 4678 4768
intro 4769
= 1099 0
spec 90 1 249
= 884 0
subst 4773 8 0 249 1101
mp 4771 4772 4774
intro 4775
intro 4776
gen 4777
gen 4778
mp 95 4770 4779
intro 4780
spec 84 0 249
mp 6 4782 3921
intro 4783
gen 4784
mp 87 4781 4785
intro 4786
* 184 8
= 4788 0
* 0 21
* 8 184
= 4791 0
* 0 20
+ 4793 64
* 8 96
* 8 20
+ 4795 4796
= 4797 0
+ 70 64
+ 3721 4796
= 4800 3723
spec 66 0 249
spec 65 8 4802
refl 4799
law 4804
subst 4801 64 59 4803 4805
+ 0 4796
= 4797 4807
spec 65 20 4802
refl 4794
law 4810
subst 4808 4793 70 4809 4811
subst 4798 4799 77 4806 4812
* 8 97
+ 4795 59
= 4814 4815
spec 74 0 249
spec 73 20 4817
spec 4816 8 4818
subst 4792 4794 77 4813 4819
* 184 0
* 0 184
= 4821 4822
spec 66 21 249
spec 4823 0 4824
subst 4789 4790 77 4820 4825
gen 4826
gen 4827
gen 4828
mp 81 4787 4829
intro 4830
* 20 4281
* 20 147
+ 69 4833
= 4832 4834
imp 72 4835
all 4836
* 8 2
* 8 1
+ 59 4839
= 4838 4840
ind 72
* 20 1099
= 4843 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4847 4848
* 20 1
= 0 4850
mul0 8
law 4852
refl 4839
law 4854
subst 4851 4839 1 4853 4855
refl 4846
law 4857
subst 4849 1 4839 4856 4858
= 0 4847
add0 59
law 4861
subst 4860 4846 59 4862 4858
subst 4845 4846 4840 4859 4863
= 4843 70
refl 4838
law 4866
subst 4865 2 0 1367 4867
subst 4844 59 4840 4864 4868
mp 4841 4842 4869
* 96 4295
= 4871 0
* 20 12
s 21
* 96 4874
= 4875 0
+ 68 20
* 96 21
+ 4878 96
= 4879 0
+ 71 20
* 96 20
+ 4882 3721
+ 4883 96
= 4884 0
+ 70 20
+ 69 4886
+ 3721 96
+ 4882 4888
+ 4882 0
= 4889 4890
* 96 9
= 0 4892
mulS 20 0
law 4894
refl 4833
law 4896
subst 4893 4833 4886 4895 4897
refl 4887
law 4899
subst 4891 4886 4833 4898 4900
+ 4883 0
+ 4882 3723
= 4902 4903
* 111 96
+ 4905 8
+ 4906 0
+ 4905 11
= 4907 4908
all 4909
spec 26 69 249
spec 4910 70 4911
spec 4904 20 4912
subst 4885 4887 4834 4901 4913
= 4879 3957
refl 4877
law 4916
subst 4915 68 71 249 4917
subst 4880 4881 4834 4914 4918
mulS 20 11
law 4920
subst 4876 4877 4834 4919 4921
* 96 0
= 4871 4923
addS 8 0
law 4925
refl 4832
law 4927
subst 4924 4281 12 4926 4928
subst 4872 4873 4834 4922 4929
intro 4930
gen 4931
mp 4837 4870 4932
gen 4933
gen 4934
mp 75 4831 4935
intro 4936
* 8 147
* 147 8
= 4938 4939
imp 65 4940
all 4941
* 0 1
= 4943 51
ind 65
= 4839 0
= 0 341
refl 51
law 4948
subst 4947 51 1 926 4949
mul0 0
law 4951
subst 4946 1 51 4950 4952
mp 4944 4945 4953
* 20 9
= 4955 0
+ 59 8
+ 69 20
= 4958 0
+ 64 8
* 9 20
= 0 4961
spec 62 0 249
spec 61 8 4963
refl 4939
law 4965
subst 4962 4939 4960 4964 4966
= 4958 45
refl 4957
law 4969
subst 4968 59 64 249 4970
subst 4959 4960 4939 4967 4971
mulS 8 0
law 4973
subst 4956 4957 4939 4972 4974
intro 4975
gen 4976
mp 4942 4954 4977
gen 4978
mp 67 4937 4979
intro 4980
* 9 147
+ 4938 147
= 4982 4983
imp 61 4984
all 4985
* 147 1
+ 4943 1
= 4987 4988
ind 61
* 9 1
= 4991 0
+ 4839 1
= 0 4993
add0 4943
law 4995
refl 4988
law 4997
subst 4994 4988 4943 4996 4998
= 0 4839
refl 4943
law 5001
subst 5000 4943 1 4952 5002
subst 1582 4943 4988 4999 5003
mul0 147
law 5005
subst 4992 1 4988 5004 5006
mp 4989 4990 5007
* 130 9
= 5009 0
+ 58 9
* 130 8
+ 5012 130
= 5013 0
+ 60 9
+ 69 8
+ 5016 130
= 5017 0
+ 60 8
s 5019
+ 5016 20
s 5021
= 5022 0
+ 4957 0
s 5024
+ 4958 8
s 5026
= 5027 0
+ 4957 147
+ 4958 9
= 5030 4283
= 0 4955
refl 4938
law 5033
subst 5032 4938 4957 4974 5034
refl 5029
law 5036
subst 5031 4957 4938 5035 5037
= 0 5030
addS 4957 0
law 5040
subst 5039 5029 5025 5041 5037
subst 5028 5029 4983 5038 5042
= 5022 147
+ 5016 0
+ 4848 8
= 5045 5046
+ 4882 8
+ 5048 0
+ 4890 8
= 5049 5050
all 5051
spec 32 59 249
spec 5052 0 5053
spec 5047 8 5054
refl 5020
law 5056
subst 5044 5019 5024 5055 5057
subst 5023 5025 4983 5043 5058
addS 60 8
law 5060
subst 5018 5020 4983 5059 5061
= 5013 4287
refl 5011
law 5064
subst 5063 58 60 249 5065
subst 5014 5015 4983 5062 5066
mulS 9 0
law 5068
subst 5010 5011 4983 5067 5069
intro 5070
gen 5071
mp 4986 5008 5072
gen 5073
mp 63 4981 5074
intro 5075
* 54 147
= 5077 147
imp 56 5078
all 5079
* 54 1
= 5081 1
ind 56
mul0 54
law 5084
mp 5082 5083 5085
* 54 9
= 5087 0
+ 327 54
= 5089 0
s 3095
+ 327 1
s 5092
= 5093 0
s 55
s 327
= 5096 147
refl 5095
law 5098
subst 5097 55 0 249 5099
= 5093 147
add0 55
law 5102
refl 5091
law 5104
subst 5101 3095 55 5103 5105
subst 5094 5095 147 5100 5106
addS 55 1
law 5108
subst 5090 5091 147 5107 5109
mulS 54 0
law 5111
subst 5088 2930 147 5110 5112
intro 5113
gen 5114
mp 5080 5086 5115
mp 57 5076 5116
intro 5117
* 1 147
= 5119 1
imp 52 5120
all 5121
* 1 1
= 5123 1
ind 52
mul0 1
law 5126
mp 5124 5125 5127
* 1 9
= 5129 0
+ 341 1
= 5131 0
add0 51
law 5133
subst 5132 51 1 249 5134
mulS 1 0
law 5136
subst 5130 812 1 5135 5137
intro 5138
gen 5139
mp 5122 5128 5140
mp 53 5118 5141
intro 5142
= 97 28
= 96 20
imp 5144 5145
= 112 11
imp 5147 855
all 5148
spec 43 20 249
spec 5149 8 5150
spec 5146 0 5151
= 119 0
= 4390 0
spec 17 8 3935
subst 5154 16 11 5155 249
subst 5153 45 11 5156 4433
mp 39 5152 5157
intro 5158
gen 5159
gen 5160
gen 5161
mp 50 5143 5162
intro 5163
+ 20 147
= 5165 4281
imp 5166 40
imp 41 5167
all 5168
= 1099 2
imp 5170 88
ind 41
subst 4773 2 0 1367 249
subst 183 1099 0 5173 4302
intro 5174
mp 5171 5172 5175
= 4385 12
inj 28 11
law 5178
+ 96 9
= 5180 0
subst 5181 4281 12 4926 249
= 0 5180
addS 20 0
law 5184
refl 5165
law 5186
subst 5183 5165 4385 5185 5187
subst 4388 5165 12 5182 5188
mp 5177 5179 5189
mp 39 249 5190
intro 5191
intro 5192
gen 5193
mp 5169 5176 5194
gen 5195
gen 5196
mp 44 5164 5197
intro 5198
+ 96 21
= 5200 0
+ 184 8
= 5202 0
+ 3952 0
+ 2720 0
+ 20 97
= 5205 5206
spec 4564 20 4565
spec 5207 0 5208
= 5202 16
spec 4401 8 4402
refl 22
law 5212
subst 5210 21 3952 5211 5213
subst 5203 5204 34 5209 5214
= 0 5202
+ 184 0
+ 96 28
= 5217 5218
= 4701 4607
all 5220
spec 26 20 249
spec 5221 8 5222
spec 5219 0 5223
subst 5216 22 23 5224 5213
subst 5201 22 34 5215 5225
gen 5226
gen 5227
gen 5228
mp 38 5199 5229
intro 5230
+ 20 16
+ 119 20
= 0 5233
spec 5221 0 5222
spec 4563 8 5235
refl 29
law 5237
subst 5234 29 5232 5236 5238
= 5200 97
refl 23
law 5241
subst 5240 11 16 4312 5242
subst 5201 5232 29 5239 5243
subst 5203 23 29 5244 5224
gen 5245
gen 5246
gen 5247
mp 33 5231 5248
intro 5249
+ 21 147
+ 20 4281
= 5251 5252
imp 24 5253
all 5254
+ 11 1
+ 8 2
= 5256 5257
ind 24
+ 21 1
= 5260 0
= 21 28
= 0 1099
refl 2
law 5264
subst 5263 2 0 1367 5265
refl 11
law 5267
subst 5262 0 2 5266 5268
add0 11
law 5270
subst 5261 11 5257 5269 5271
mp 5258 5259 5272
+ 184 9
= 5274 0
s 22
s 5202
= 5277 0
s 23
s 5200
= 5280 0
+ 20 12
+ 96 4874
= 5283 97
= 0 4295
subst 5285 4281 12 4926 4354
refl 5282
law 5287
subst 5284 12 4281 5286 5288
= 0 5283
addS 20 11
law 5291
subst 5290 5282 5279 5292 5288
subst 5281 5282 5252 5289 5293
= 5277 147
refl 5276
law 5296
subst 5295 22 23 249 5297
subst 5278 5279 5252 5294 5298
addS 21 0
law 5300
subst 5275 5276 5252 5299 5301
intro 5302
gen 5303
mp 5255 5273 5304
gen 5305
gen 5306
mp 27 5250 5307
intro 5308
+ 147 8
= 4281 5310
imp 17 5311
all 5312
= 2 5
ind 17
= 0 1093
refl 5
law 5317
subst 5316 5 0 3921 5318
subst 4771 0 5 5319 1367
mp 5314 5315 5320
= 4874 0
s 16
+ 9 20
= 0 5324
spec 14 0 249
spec 13 8 5326
refl 5310
law 5328
subst 5325 5310 5323 5327 5329
= 4874 147
refl 12
law 5332
subst 5331 11 16 249 5333
subst 5322 5323 5310 5330 5334
subst 4296 12 5310 5335 4926
intro 5336
gen 5337
mp 5313 5321 5338
gen 5339
mp 19 5309 5340
intro 5341
+ 9 147
s 4281
= 5343 5344
imp 13 5345
all 5346
+ 147 1
= 5348 3937
ind 13
+ 9 1
= 5351 0
subst 4248 0 2 5266 4270
add0 147
law 5354
subst 5352 147 3937 5353 5355
mp 5349 5350 5356
+ 130 9
= 5358 0
s 10
s 4297
= 5361 0
s 12
s 4874
= 5364 147
refl 5363
law 5366
subst 5365 12 4281 5286 5367
= 5361 147
refl 5360
law 5370
subst 5369 10 12 249 5371
subst 5362 5363 5344 5368 5372
addS 9 0
law 5374
subst 5359 5360 5344 5373 5375
intro 5376
gen 5377
mp 5347 5357 5378
gen 5379
mp 15 5342 5380
intro 5381
+ 1 147
= 5383 147
imp 6 5384
all 5385
ind 6
mp 572 5387 892
+ 1 9
= 5389 0
s 5
s 1093
= 5392 147
refl 5391
law 5394
subst 5393 5 0 249 5395
addS 1 0
law 5397
subst 5390 5391 147 5396 5398
intro 5399
gen 5400
mp 5386 5388 5401
mp 7 5382 5402
intro 5403
gen 1367
mp 4 5404 5405"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → ((n2 + (Nat.succ 0)) = n1)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (n2 = n1)) → False)) → False) → (((n3 + (Nat.succ 0)) = n1) → (((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → ((n2 + (Nat.succ 0)) = n1)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (n2 = n1))) → (((n3 + (Nat.succ 0)) = n1) → ((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = n3)))))))) :=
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
