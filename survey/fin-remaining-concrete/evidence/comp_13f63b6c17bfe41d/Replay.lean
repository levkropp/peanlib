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
v n3
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n1
= 2 11
imp 10 12
+ 5 2
= 14 0
imp 15 7
all 16
imp 17 7
s 11
= 2 19
imp 18 20
imp 21 7
imp 13 22
imp 23 7
z
= 11 25
= 2 25
imp 26 27
imp 24 28
all 29
all 30
all 31"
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
= 131 228
imp 229 83
all 230
imp 231 83
= 0 8
imp 232 233
+ 228 0
= 235 20
imp 236 83
all 237
imp 238 83
= 0 9
imp 239 240
= 8 1
= 20 1
= 0 20
imp 244 145
imp 243 245
imp 233 145
imp 242 247
all 248
= 11 1
imp 250 83
all 251
imp 252 83
hyp
spec 173 0 254
spec 172 1 255
= 192 8
imp 257 83
all 258
imp 259 83
imp 260 83
imp 261 253
spec 226 1 254
spec 262 0 263
+ 1 20
+ 265 8
s 266
+ 267 0
= 268 266
imp 269 83
all 270
imp 271 83
+ 1 8
+ 273 0
spec 143 274 254
+ 21 54
+ 276 0
= 277 266
imp 278 83
all 279
imp 280 83
= 268 276
imp 282 83
all 283
imp 284 83
+ 1 96
+ 286 20
s 287
+ 288 0
+ 184 54
= 289 290
imp 291 83
all 292
imp 293 83
+ 290 0
= 295 8
imp 296 83
all 297
imp 298 83
= 289 8
imp 300 83
all 301
imp 302 83
imp 299 303
imp 294 304
+ 1 111
+ 306 96
s 307
+ 308 0
= 309 20
imp 310 83
all 311
imp 312 83
= 309 8
imp 314 83
all 315
imp 316 83
imp 92 317
imp 313 318
all 319
+ 11 54
s 274
spec 109 322 254
spec 320 321 323
spec 305 274 324
+ 322 1
= 326 321
spec 283 1 254
+ 267 1
= 329 0
* 54 8
+ 331 54
+ 55 332
= 0 276
= 276 0
+ 331 1
+ 55 336
* 1 8
+ 338 54
+ 51 339
+ 337 340
+ 336 339
= 342 332
+ 54 1
= 344 54
* 54 20
+ 346 1
+ 195 54
+ 347 348
+ 346 54
= 349 350
+ 55 347
+ 51 348
+ 352 353
+ 55 350
= 354 355
imp 351 356
imp 345 357
* 54 96
+ 359 1
* 1 96
+ 361 54
+ 360 362
= 363 8
+ 55 360
+ 51 362
+ 365 366
+ 55 8
= 367 368
imp 364 369
imp 345 370
all 371
= 344 20
* 54 111
+ 374 1
* 1 111
+ 376 54
+ 375 377
= 378 8
+ 55 375
+ 51 377
+ 380 381
= 382 213
imp 379 383
imp 373 384
all 385
all 386
* 54 203
+ 388 1
+ 389 96
= 390 8
+ 55 389
+ 51 96
+ 392 393
= 394 213
imp 391 395
imp 373 396
all 397
all 398
all 399
+ 55 111
+ 401 393
= 402 213
imp 207 403
imp 373 404
all 405
all 406
all 407
all 408
+ 54 203
= 410 20
+ 401 211
= 412 213
imp 207 413
imp 411 414
all 415
all 416
all 417
all 418
all 419
spec 222 54 254
spec 420 1 421
spec 409 336 422
spec 400 339 423
spec 387 54 424
spec 372 332 425
spec 358 0 426
spec 3 54 254
mp 345 427 428
+ 1 54
= 430 54
+ 55 1
+ 51 54
+ 432 433
+ 55 54
= 434 435
imp 431 436
imp 345 437
= 430 8
= 434 368
imp 439 440
imp 345 441
all 442
= 434 213
imp 439 444
imp 373 445
all 446
all 447
= 286 8
+ 432 393
= 450 213
imp 449 451
imp 373 452
all 453
all 454
all 455
spec 409 1 422
spec 456 54 457
spec 448 54 458
spec 443 54 459
spec 438 8 460
mp 345 461 428
spec 6 54 254
mp 431 462 463
mp 343 429 464
= 54 340
= 11 337
+ 331 347
= 21 468
= 54 0
+ 468 0
= 276 471
imp 470 472
imp 469 473
= 184 8
= 290 11
imp 470 476
imp 475 477
all 478
+ 206 20
= 480 11
imp 183 481
imp 207 482
all 483
all 484
spec 190 11 254
spec 485 54 486
spec 479 337 487
spec 474 340 488
= 21 0
+ 51 336
+ 338 1
+ 55 492
+ 491 493
+ 336 492
= 495 336
+ 195 1
+ 347 497
= 498 347
+ 51 347
+ 55 497
+ 500 501
= 502 352
imp 499 503
imp 431 504
+ 361 1
+ 360 506
= 507 8
+ 51 360
+ 55 506
+ 509 510
= 511 368
imp 508 512
imp 431 513
all 514
= 430 20
+ 376 1
+ 375 517
= 518 8
+ 51 375
+ 55 517
+ 520 521
= 522 213
imp 519 523
imp 516 524
all 525
all 526
+ 51 389
+ 55 96
+ 528 529
= 530 213
imp 391 531
imp 516 532
all 533
all 534
all 535
+ 51 111
+ 537 529
= 538 213
imp 207 539
imp 516 540
all 541
all 542
all 543
all 544
+ 1 203
= 546 20
+ 537 211
= 548 213
imp 207 549
imp 547 550
all 551
all 552
all 553
all 554
all 555
spec 222 1 254
spec 556 54 557
spec 545 336 558
spec 536 492 559
spec 527 54 560
spec 515 336 561
spec 505 0 562
mp 431 563 463
+ 1 1
= 565 1
+ 51 1
+ 432 567
= 568 432
imp 566 569
imp 345 570
= 565 8
= 568 368
imp 572 573
imp 345 574
all 575
= 568 213
imp 572 577
imp 373 578
all 579
all 580
spec 456 1 457
spec 581 54 582
spec 576 1 583
spec 571 8 584
mp 345 585 428
spec 3 1 254
mp 566 586 587
mp 496 564 588
= 0 493
= 8 491
+ 338 347
= 20 592
+ 592 0
= 21 594
imp 88 595
imp 593 596
= 111 8
= 117 11
imp 183 599
imp 598 600
all 601
all 602
spec 190 8 254
spec 603 0 604
spec 188 491 605
spec 597 493 606
= 0 592
= 592 0
spec 6 8 254
+ 1 336
+ 1 347
= 612 5
= 347 0
+ 8 1
add0 8
law 616
= 347 2
spec 56 8 254
refl 336
law 620
subst 618 331 8 619 621
subst 614 615 8 617 622
refl 611
law 624
subst 613 336 8 623 625
+ 0 347
= 592 627
spec 52 0 254
refl 491
law 630
subst 628 51 1 629 631
subst 609 611 273 626 632
subst 609 273 8 610 633
subst 608 491 8 634 631
mp 591 607 635
+ 331 497
= 0 637
= 637 0
add0 0
law 640
+ 0 492
+ 8 497
= 643 11
= 497 0
add0 1
law 646
= 497 2
spec 52 8 254
refl 492
law 650
subst 648 338 1 649 651
subst 645 565 1 647 652
refl 642
law 654
subst 644 492 1 653 655
+ 0 497
= 637 657
spec 56 0 254
refl 493
law 660
subst 658 55 0 659 661
subst 639 642 2 656 662
subst 639 2 0 641 663
subst 638 493 0 664 661
mp 590 636 665
subst 490 494 337 589 666
mp 467 489 667
= 344 0
+ 51 492
+ 340 670
+ 339 492
= 672 339
+ 348 497
= 674 348
+ 51 497
+ 353 676
= 677 353
imp 675 678
imp 566 679
+ 362 506
= 681 8
+ 51 506
+ 366 683
+ 51 8
= 684 685
imp 682 686
imp 566 687
all 688
= 565 20
+ 377 517
= 691 8
+ 51 517
+ 381 693
= 694 213
imp 692 695
imp 690 696
all 697
all 698
* 1 203
+ 700 54
+ 701 96
= 702 8
+ 51 701
+ 704 393
= 705 213
imp 703 706
imp 690 707
all 708
all 709
all 710
+ 537 393
= 712 213
imp 207 713
imp 690 714
all 715
all 716
all 717
all 718
spec 556 1 557
spec 719 339 720
spec 711 492 721
spec 699 1 722
spec 689 339 723
spec 680 0 724
mp 566 725 587
+ 433 567
= 727 433
imp 345 728
imp 566 729
= 344 8
= 727 685
imp 731 732
imp 566 733
all 734
= 727 213
imp 731 736
imp 690 737
all 738
all 739
+ 54 96
= 741 8
+ 433 393
= 743 213
imp 742 744
imp 690 745
all 746
all 747
all 748
spec 719 54 720
spec 749 1 750
spec 740 1 751
spec 735 54 752
spec 730 8 753
mp 566 754 587
mp 345 755 428
mp 673 726 756
= 1 670
+ 338 348
= 54 759
= 1 0
+ 759 0
= 344 762
imp 761 763
imp 760 764
= 54 8
= 344 11
imp 761 767
imp 766 768
all 769
+ 54 20
= 771 11
imp 183 772
imp 766 773
all 774
all 775
spec 190 54 254
spec 776 1 777
spec 770 340 778
spec 765 670 779
= 54 339
+ 338 0
= 54 782
imp 470 783
spec 200 0 254
spec 199 54 785
spec 784 339 786
= 54 54
= 54 196
imp 470 789
+ 361 0
= 8 791
imp 88 792
all 793
spec 200 8 254
spec 794 54 795
spec 790 54 796
refl 54
law 798
mp 788 797 799
mp 781 787 800
mp 466 780 801
= 1 492
= 1 782
imp 761 804
spec 199 1 785
spec 805 492 806
= 1 1
= 1 196
imp 761 809
spec 794 1 795
spec 810 1 811
refl 1
law 813
mp 808 812 814
mp 803 807 815
mp 758 802 816
subst 669 671 340 757 817
spec 193 1 254
subst 470 344 340 818 819
mp 466 668 820
subst 335 341 333 465 821
refl 321
law 823
subst 334 321 333 822 824
+ 333 670
+ 332 492
= 827 332
+ 350 497
= 829 350
+ 355 676
= 831 355
imp 830 832
imp 345 833
+ 359 54
+ 835 506
= 836 8
+ 55 835
+ 838 683
= 839 368
imp 837 840
imp 345 841
all 842
+ 374 54
+ 844 517
= 845 8
+ 55 844
+ 847 693
= 848 213
imp 846 849
imp 373 850
all 851
all 852
+ 388 54
+ 854 96
= 855 8
+ 55 854
+ 857 393
= 858 213
imp 856 859
imp 373 860
all 861
all 862
all 863
spec 409 332 422
spec 864 492 865
spec 853 54 866
spec 843 332 867
spec 834 0 868
mp 345 869 428
+ 435 567
= 871 435
imp 345 872
imp 345 873
= 871 368
imp 731 875
imp 345 876
all 877
= 871 213
imp 731 879
imp 373 880
all 881
all 882
+ 435 393
= 884 213
imp 742 885
imp 373 886
all 887
all 888
all 889
spec 409 54 422
spec 890 1 891
spec 883 54 892
spec 878 54 893
spec 874 8 894
mp 345 895 428
mp 345 896 428
mp 828 870 897
= 322 333
+ 331 350
= 267 900
+ 900 0
= 329 902
imp 761 903
imp 901 904
= 288 8
+ 288 1
= 907 11
imp 761 908
imp 906 909
all 910
= 308 8
+ 308 20
= 913 11
imp 183 914
imp 912 915
all 916
all 917
spec 190 322 254
spec 918 1 919
spec 911 333 920
spec 905 670 921
= 267 0
+ 54 274
+ 54 266
= 925 0
+ 340 337
+ 339 336
= 928 332
+ 348 347
= 930 350
+ 353 352
= 932 355
imp 931 933
imp 431 934
+ 362 360
= 936 8
+ 366 365
= 938 368
imp 937 939
imp 431 940
all 941
+ 377 375
= 943 8
+ 381 380
= 945 213
imp 944 946
imp 516 947
all 948
all 949
+ 704 529
= 951 213
imp 703 952
imp 516 953
all 954
all 955
all 956
spec 545 339 558
spec 957 336 958
spec 950 54 959
spec 942 332 960
spec 935 0 961
mp 431 962 463
+ 433 432
= 964 435
imp 345 965
imp 431 966
= 964 368
imp 731 968
imp 431 969
all 970
= 964 213
imp 731 972
imp 516 973
all 974
all 975
+ 433 529
= 977 213
imp 742 978
imp 516 979
all 980
all 981
all 982
spec 545 54 558
spec 983 1 984
spec 976 54 985
spec 971 54 986
spec 967 8 987
mp 431 988 463
mp 345 989 428
mp 929 963 990
= 274 337
= 266 0
= 925 762
imp 993 994
imp 760 995
= 287 0
+ 54 287
= 998 11
imp 997 999
imp 766 1000
all 1001
spec 776 274 777
spec 1002 340 1003
spec 996 337 1004
mp 466 1005 801
= 273 491
= 265 592
= 266 594
imp 88 1009
imp 1008 1010
= 287 11
imp 183 1012
imp 449 1013
all 1014
= 306 8
+ 306 20
= 1017 11
imp 183 1018
imp 1016 1019
all 1020
all 1021
spec 190 273 254
spec 1022 0 1023
spec 1015 491 1024
spec 1011 493 1025
= 265 0
+ 670 491
+ 492 336
= 1029 336
+ 497 347
= 1031 347
+ 676 500
= 1033 500
imp 1032 1034
imp 566 1035
+ 506 360
= 1037 8
+ 683 509
= 1039 685
imp 1038 1040
imp 566 1041
all 1042
+ 517 375
= 1044 8
+ 693 520
= 1046 213
imp 1045 1047
imp 690 1048
all 1049
all 1050
+ 700 1
+ 1052 96
= 1053 8
+ 51 1052
+ 1055 393
= 1056 213
imp 1054 1057
imp 690 1058
all 1059
all 1060
all 1061
spec 719 492 720
spec 1062 336 1063
spec 1051 1 1064
spec 1043 336 1065
spec 1036 0 1066
mp 566 1067 587
+ 567 432
= 1069 432
imp 566 1070
imp 431 1071
= 1069 368
imp 572 1073
imp 431 1074
all 1075
= 1069 213
imp 572 1077
imp 516 1078
all 1079
all 1080
+ 567 529
= 1082 213
imp 449 1083
imp 516 1084
all 1085
all 1086
all 1087
spec 545 1 558
spec 1088 1 1089
spec 1081 54 1090
spec 1076 1 1091
spec 1072 8 1092
mp 431 1093 463
mp 566 1094 587
mp 1030 1068 1095
+ 338 497
= 1 1097
+ 1097 0
= 265 1099
imp 183 1100
imp 1098 1101
= 1 8
= 96 0
= 286 11
imp 1104 1105
imp 1103 1106
all 1107
= 265 11
imp 183 1109
imp 1103 1110
all 1111
all 1112
spec 190 1 254
spec 1113 8 1114
spec 1108 670 1115
spec 1102 491 1116
mp 758 1117 816
mp 591 1118 635
subst 1027 1028 491 1096 1119
mp 1007 1026 1120
mp 590 1121 665
subst 993 494 337 589 1122
mp 992 1006 1123
subst 926 927 333 991 1124
spec 193 274 254
subst 923 924 333 1125 1126
mp 899 922 1127
mp 758 1128 816
subst 330 826 333 898 1129
subst 330 333 321 825 1130
mp 327 328 1131
intro 1132
mp 285 325 1133
= 22 265
imp 1135 83
all 1136
imp 1137 83
+ 184 0
= 1139 286
imp 1140 83
all 1141
imp 1142 83
+ 286 8
= 295 1144
imp 1145 83
all 1146
imp 1147 83
imp 260 1148
imp 1143 1149
+ 206 0
= 1151 306
imp 1152 83
all 1153
imp 1154 83
+ 480 0
+ 306 8
= 1156 1157
imp 1158 83
all 1159
imp 1160 83
imp 92 1161
imp 1155 1162
all 1163
+ 203 111
+ 1165 0
= 1166 96
imp 1167 83
all 1168
imp 1169 83
+ 1165 20
+ 1171 0
= 1172 119
imp 1173 83
all 1174
imp 1175 83
imp 92 1176
imp 1170 1177
all 1178
all 1179
spec 128 11 254
spec 1180 273 1181
spec 1164 54 1182
spec 1150 0 1183
= 28 1
imp 1185 83
all 1186
imp 1187 83
= 97 1
imp 1189 83
all 1190
imp 1191 83
= 1139 273
imp 1193 83
all 1194
imp 1195 83
imp 92 1196
imp 1192 1197
= 112 1
imp 1199 83
all 1200
imp 1201 83
= 118 273
imp 1203 83
all 1204
imp 1205 83
imp 92 1206
imp 1202 1207
all 1208
+ 203 0
= 1210 96
imp 1211 83
all 1212
imp 1213 83
+ 203 20
+ 1215 0
= 1216 119
imp 1217 83
all 1218
imp 1219 83
imp 92 1220
imp 1214 1221
all 1222
all 1223
spec 128 8 254
spec 1224 1 1225
spec 1209 0 1226
spec 1198 8 1227
imp 183 105
spec 94 8 254
spec 1229 1 1230
mp 242 1231 254
mp 1188 1228 1232
spec 94 0 254
spec 93 8 1234
mp 233 1235 254
mp 158 1233 1236
mp 1138 1184 1237
mp 260 1238 254
mp 281 1134 1239
mp 272 275 1240
intro 1241
mp 261 264 1242
mp 253 256 1243
= 10 1
imp 1245 83
all 1246
imp 1247 83
imp 1248 83
spec 226 0 254
spec 225 1 1250
= 192 1
imp 1252 83
all 1253
imp 1254 83
spec 143 1 254
= 192 9
imp 1257 83
all 1258
imp 1259 83
= 192 130
imp 1261 83
all 1262
imp 1263 83
imp 166 260
imp 1264 1265
= 192 20
imp 1267 83
all 1268
imp 1269 83
imp 92 260
imp 1270 1271
all 1272
spec 109 54 254
spec 1273 147 1274
spec 1266 1 1275
= 192 147
spec 1258 0 254
+ 54 8
= 1279 0
+ 55 339
= 9 0
+ 340 493
+ 353 501
+ 55 348
= 1284 1285
imp 675 1286
imp 431 1287
+ 366 510
= 1289 368
imp 682 1290
imp 431 1291
all 1292
+ 381 521
= 1294 213
imp 692 1295
imp 516 1296
all 1297
all 1298
spec 957 492 958
spec 1299 54 1300
spec 1293 339 1301
spec 1288 0 1302
mp 431 1303 463
mp 673 1304 756
= 1279 762
imp 88 1306
imp 760 1307
spec 776 0 777
spec 775 340 1309
spec 1308 493 1310
mp 466 1311 801
mp 590 1312 665
subst 1280 1283 1281 1305 1313
spec 193 0 254
subst 1282 192 1281 1314 1315
refl 147
law 1317
subst 240 147 1281 1316 1318
mp 466 1311 820
mp 590 1320 665
subst 1280 1283 1281 1305 1321
subst 1280 1281 147 1319 1322
mp 1277 1278 1323
intro 1324
mp 1260 1276 1325
mp 1248 1326 254
mp 1255 1256 1327
intro 1328
mp 1249 1251 1329
mp 86 1244 1330
intro 1331
intro 1332
gen 1333
gen 1334
spec 249 8 1335
spec 246 0 1336
mp 242 1337 254
mp 233 1338 254
intro 1339
s 111
= 10 1341
imp 1342 83
all 1343
imp 1344 83
imp 145 1345
= 10 130
imp 1347 83
all 1348
imp 1349 83
imp 145 1350
all 1351
= 235 8
imp 1353 83
all 1354
imp 1355 83
imp 1356 83
= 10 228
imp 1358 83
all 1359
imp 1360 83
imp 1357 1361
spec 180 9 254
spec 1362 0 1363
s 273
+ 1365 0
= 1366 273
imp 1367 83
all 1368
imp 1369 83
spec 143 5 254
+ 8 130
+ 1372 0
= 1373 273
imp 1374 83
all 1375
imp 1376 83
= 1366 1372
imp 1378 83
all 1379
imp 1380 83
s 265
+ 1382 0
+ 20 228
= 1383 1384
imp 1385 83
all 1386
imp 1387 83
+ 1384 0
= 1389 8
imp 1390 83
all 1391
imp 1392 83
= 1383 8
imp 1394 83
all 1395
imp 1396 83
imp 1393 1397
imp 1388 1398
s 286
+ 1400 0
= 1401 20
imp 1402 83
all 1403
imp 1404 83
= 1401 8
imp 1406 83
all 1407
imp 1408 83
imp 92 1409
imp 1405 1410
all 1411
+ 0 9
s 5
spec 109 1414 254
spec 1412 1413 1415
spec 1399 5 1416
+ 1414 8
= 1418 1413
spec 1379 8 254
+ 1365 20
= 1421 0
= 0 1372
= 1372 0
+ 51 332
+ 493 1425
+ 492 332
= 1427 332
+ 497 350
= 1429 350
+ 51 350
+ 501 1431
= 1432 355
imp 1430 1433
imp 345 1434
+ 506 835
= 1436 8
+ 51 835
+ 510 1438
= 1439 368
imp 1437 1440
imp 345 1441
all 1442
+ 517 844
= 1444 8
+ 51 844
+ 521 1446
= 1447 213
imp 1445 1448
imp 373 1449
all 1450
all 1451
+ 55 1052
+ 1453 393
= 1454 213
imp 1054 1455
imp 373 1456
all 1457
all 1458
all 1459
spec 409 492 422
spec 1460 332 1461
spec 1452 54 1462
spec 1443 332 1463
spec 1435 0 1464
mp 345 1465 428
+ 567 435
= 1467 435
imp 431 1468
imp 431 1469
= 1467 368
imp 439 1471
imp 431 1472
all 1473
= 1467 213
imp 439 1475
imp 516 1476
all 1477
all 1478
spec 1088 54 1089
spec 1479 54 1480
spec 1474 54 1481
spec 1470 8 1482
mp 431 1483 463
mp 431 1484 463
mp 1428 1466 1485
= 9 1425
= 8 637
= 130 0
+ 637 0
= 1372 1490
imp 1489 1491
imp 1488 1492
= 228 0
= 1384 11
imp 1494 1495
imp 40 1496
all 1497
spec 190 0 254
spec 189 9 1499
spec 1498 493 1500
spec 1493 1425 1501
mp 590 1502 665
= 771 0
+ 340 491
+ 353 500
= 1506 1431
imp 931 1507
imp 566 1508
+ 366 509
= 1510 685
imp 937 1511
imp 566 1512
all 1513
+ 381 520
= 1515 213
imp 944 1516
imp 690 1517
all 1518
all 1519
spec 711 336 721
spec 1520 1 1521
spec 1514 332 1522
spec 1509 0 1523
mp 566 1524 587
mp 929 1525 990
= 771 762
imp 183 1527
imp 760 1528
= 741 11
imp 1104 1530
imp 766 1531
all 1532
spec 776 8 777
spec 1533 340 1534
spec 1529 491 1535
mp 466 1536 801
mp 591 1537 635
subst 1504 1505 1425 1526 1538
spec 193 8 254
subst 1489 1279 1425 1539 1540
mp 1487 1503 1541
subst 1424 1426 333 1486 1542
refl 1413
law 1544
subst 1423 1413 333 1543 1545
+ 1281 491
+ 1285 500
= 1548 355
imp 931 1549
imp 345 1550
+ 55 362
+ 1552 509
= 1553 368
imp 937 1554
imp 345 1555
all 1556
+ 55 377
+ 1558 520
= 1559 213
imp 944 1560
imp 373 1561
all 1562
all 1563
+ 55 701
+ 1565 393
= 1566 213
imp 703 1567
imp 373 1568
all 1569
all 1570
all 1571
spec 409 339 422
spec 1572 336 1573
spec 1564 54 1574
spec 1557 332 1575
spec 1551 0 1576
mp 345 1577 428
mp 929 1578 990
= 1414 1281
+ 331 348
= 1365 1581
+ 1581 0
= 1421 1583
imp 183 1584
imp 1582 1585
= 1382 8
+ 1382 96
= 1588 11
imp 1104 1589
imp 1587 1590
all 1591
= 1400 8
+ 1400 20
= 1594 11
imp 183 1595
imp 1593 1596
all 1597
all 1598
spec 190 1414 254
spec 1599 8 1600
spec 1592 1281 1601
spec 1586 491 1602
= 1365 0
+ 54 5
+ 54 273
= 1606 0
= 5 493
= 273 0
= 1606 762
imp 1609 1610
imp 760 1611
+ 54 265
= 1613 11
imp 1027 1614
imp 766 1615
all 1616
spec 776 5 777
spec 1617 340 1618
spec 1612 493 1619
mp 466 1620 801
+ 670 493
+ 492 492
= 1623 492
+ 497 497
= 1625 497
+ 676 501
= 1627 501
imp 1626 1628
imp 431 1629
+ 506 506
= 1631 8
+ 683 510
= 1633 368
imp 1632 1634
imp 431 1635
all 1636
+ 517 517
= 1638 8
+ 693 521
= 1640 213
imp 1639 1641
imp 516 1642
all 1643
all 1644
+ 1055 529
= 1646 213
imp 1054 1647
imp 516 1648
all 1649
all 1650
all 1651
spec 545 492 558
spec 1652 492 1653
spec 1645 54 1654
spec 1637 492 1655
spec 1630 0 1656
mp 431 1657 463
+ 567 567
= 1659 567
imp 566 1660
imp 566 1661
= 1659 685
imp 572 1663
imp 566 1664
all 1665
= 1659 213
imp 572 1667
imp 690 1668
all 1669
all 1670
+ 567 393
= 1672 213
imp 449 1673
imp 690 1674
all 1675
all 1676
all 1677
spec 719 1 720
spec 1678 1 1679
spec 1671 1 1680
spec 1666 1 1681
spec 1662 8 1682
mp 566 1683 587
mp 566 1684 587
mp 1624 1658 1685
= 273 1099
imp 88 1687
imp 1098 1688
spec 1113 0 1114
spec 1112 670 1690
spec 1689 493 1691
mp 758 1692 816
mp 590 1693 665
subst 1609 1622 493 1686 1694
mp 1608 1621 1695
subst 1607 1283 1281 1305 1696
spec 193 5 254
subst 1604 1605 1281 1697 1698
mp 1580 1603 1699
mp 591 1700 635
subst 1422 1547 333 1579 1701
subst 1422 333 1413 1546 1702
mp 1419 1420 1703
intro 1704
mp 1381 1417 1705
= 1389 273
imp 1707 83
all 1708
imp 1709 83
imp 1356 1710
imp 1188 1711
all 1198
spec 128 0 254
spec 127 1 1714
spec 1713 9 1715
spec 1712 0 1716
spec 93 1 1234
mp 145 1718 254
mp 253 1717 1719
mp 166 1720 254
mp 1377 1706 1721
mp 1370 1371 1722
intro 1723
mp 224 1364 1724
intro 1725
gen 1726
gen 1727
spec 1352 20 1728
spec 1346 8 1729
mp 242 1730 254
mp 232 254 1731
mp 233 1340 1732
intro 1733
imp 241 83
imp 234 1735
mp 241 254 254
intro 1737
intro 1738
mp 1736 254 1739
intro 1740
dne 1741
mp 241 1734 1742
intro 1743
mp 234 254 254
intro 1745
intro 1746
mp 1736 254 1747
intro 1748
dne 1749
mp 234 1744 1750
intro 1751
intro 1752
gen 1753
gen 1754
gen 1755
intro 1756
imp 158 83
spec 180 0 254
spec 179 8 1759
mp 1758 1760 254
mp 166 254 1761
intro 1762
dne 1763
intro 1764
gen 1765
gen 1766
mp 227 1757 1767
intro 1768
v n7
* 1770 8
+ 1771 203
* 202 8
+ 1773 111
+ 1772 1774
= 1775 0
* 204 0
+ 1777 206
+ 1770 202
* 1779 8
+ 1780 1165
= 1781 0
+ 70 206
* 96 8
+ 1784 1165
+ 1784 0
= 1785 1786
refl 1783
law 1788
subst 1787 206 8 254 1789
+ 64 1165
= 1781 1791
refl 1778
law 1793
subst 1792 204 20 254 1794
subst 1782 1783 213 1790 1795
* 0 203
* 0 202
+ 96 111
+ 1798 1799
+ 1797 1800
= 0 1781
+ 1797 1798
+ 1803 1799
* 8 202
* 8 1770
+ 1805 1806
+ 1807 0
+ 1806 0
+ 1805 1809
= 1808 1810
* 20 1770
+ 1812 8
+ 1813 0
+ 1812 11
= 1814 1815
all 1816
spec 26 1797 254
spec 1817 1798 1818
spec 1811 1799 1819
+ 1803 206
+ 1807 1165
= 1822 1808
+ 0 203
= 1210 1824
spec 18 111 254
spec 1825 96 1826
refl 1821
law 1828
subst 1823 206 1799 1827 1829
+ 0 1165
= 1781 1831
= 1780 0
+ 203 202
* 1834 0
+ 202 1770
* 1836 8
= 1837 0
+ 210 208
+ 1773 1771
= 1840 0
+ 1797 208
+ 1805 1771
+ 1805 0
= 1843 1844
* 1770 0
* 0 1770
= 1846 1847
spec 66 202 254
spec 1848 0 1849
refl 1842
law 1851
subst 1845 208 1798 1850 1852
+ 0 1771
= 1840 1854
= 208 1798
spec 66 203 254
spec 1856 0 1857
refl 1839
law 1859
subst 1855 210 1797 1858 1860
subst 1841 1842 1803 1853 1861
* 1836 0
+ 208 1846
= 1863 1864
+ 1770 8
* 1866 0
+ 1846 59
= 1867 1868
all 1869
spec 80 203 254
spec 1870 202 1871
spec 1865 0 1872
subst 1838 1839 1803 1862 1873
= 1780 64
+ 1770 0
+ 0 1770
= 1876 1877
spec 18 202 254
spec 1878 203 1879
refl 1777
law 1881
subst 1875 204 1834 1880 1882
subst 1833 1835 1803 1874 1883
subst 1832 1777 1803 1884 1794
subst 1782 1821 1804 1830 1885
subst 1782 1804 1801 1820 1886
subst 1802 1778 1801 1887 1794
+ 1798 111
+ 1797 96
+ 1889 1890
+ 1806 203
+ 1805 111
+ 1892 1893
= 1894 0
+ 1797 1799
+ 1798 1896
+ 1806 1844
= 1898 1810
v n8
* 20 1900
+ 1901 11
+ 1901 0
+ 8 1903
= 1902 1904
all 1905
spec 37 1798 254
spec 1906 1797 1907
spec 1899 1799 1908
+ 111 1890
+ 1798 1910
+ 203 1893
+ 1806 1912
= 1913 1809
= 1912 0
+ 1797 206
+ 1805 1165
= 1917 1844
refl 1916
law 1919
subst 1918 206 1799 1827 1920
+ 203 1844
+ 1805 1210
= 1922 1923
+ 202 11
+ 202 0
+ 8 1926
= 1925 1927
all 1928
spec 37 111 254
spec 1929 1797 1930
spec 1924 96 1931
subst 1915 1916 1896 1921 1932
refl 1911
law 1934
subst 1914 1910 1896 1933 1935
+ 1892 0
+ 1806 1210
= 1937 1938
+ 1901 8
+ 1940 0
= 1941 1902
all 1942
spec 26 1798 254
spec 1943 111 1944
spec 1939 1890 1945
subst 1895 1911 1897 1936 1946
subst 1895 1897 1801 1909 1947
+ 1889 211
+ 1892 1774
= 1950 1937
+ 0 111
= 1774 1952
refl 211
law 1954
subst 1953 210 1797 1858 1955
refl 1949
law 1957
subst 1951 211 1890 1956 1958
+ 0 1774
= 1775 1960
= 1772 1824
refl 209
law 1963
subst 1962 208 1798 1850 1964
refl 212
law 1966
subst 1961 209 1889 1965 1967
subst 1776 1949 1891 1959 1968
subst 1776 1891 1801 1948 1969
subst 1776 1801 1778 1888 1970
subst 1776 1778 213 1796 1971
intro 1972
intro 1973
gen 1974
gen 1975
gen 1976
gen 1977
gen 1978
gen 1979
gen 1980
mp 223 1769 1981
intro 1982
+ 361 8
= 0 1984
= 1984 0
spec 6 0 254
= 1984 16
spec 52 20 254
refl 196
law 1990
subst 1988 195 1 1989 1991
subst 1986 5 0 1987 1992
subst 1985 196 0 1993 1991
subst 183 0 196 1994 254
intro 1995
gen 1996
gen 1997
gen 1998
mp 201 1983 1999
intro 2000
+ 0 54
spec 18 0 254
spec 17 54 2003
+ 8 54
= 0 2005
= 2005 0
s 2
s 615
= 2009 147
refl 2008
law 2011
subst 2010 2 0 641 2012
addS 0 1
law 2014
subst 2007 2008 147 2013 2015
refl 2002
law 2017
subst 2006 2002 147 2016 2018
subst 1282 2002 192 2004 2019
gen 2020
mp 194 2001 2021
intro 2022
= 206 0
+ 8 20
+ 20 96
= 2026 28
refl 2025
law 2028
subst 2027 20 0 254 2029
+ 0 96
= 206 2031
refl 184
law 2033
subst 2032 96 8 254 2034
subst 2024 2025 11 2030 2035
intro 2036
intro 2037
gen 2038
gen 2039
gen 2040
gen 2041
mp 191 2023 2042
intro 2043
imp 233 83
spec 169 0 254
spec 168 8 2046
imp 105 83
= 11 96
imp 2049 83
all 2050
imp 2051 83
imp 2048 2052
spec 160 8 254
spec 2053 0 2054
mp 154 2055 254
mp 158 2047 2056
spec 1229 0 1230
refl 0
law 2059
subst 233 0 8 254 2060
mp 88 2058 2061
mp 92 254 2062
intro 2063
mp 2045 2057 2064
intro 2065
gen 2066
gen 2067
mp 181 2044 2068
intro 2069
= 131 20
imp 2071 83
all 2072
imp 2073 83
spec 143 8 254
imp 92 1356
imp 239 2076
+ 1341 0
= 2078 20
imp 2079 83
all 2080
imp 2081 83
= 2078 8
imp 2083 83
all 2084
imp 2085 83
imp 92 2086
imp 2082 2087
all 2088
spec 109 9 254
spec 2089 0 2090
spec 2077 8 2091
imp 183 83
imp 2093 1356
imp 105 2094
spec 169 8 254
spec 2095 0 2096
mp 92 2097 254
mp 162 2098 254
mp 166 2092 2099
mp 158 2100 254
mp 2074 2075 2101
intro 2102
dne 2103
intro 2104
intro 2105
gen 2106
gen 2107
mp 174 2070 2108
intro 2109
spec 152 0 254
mp 146 2111 254
= 2078 96
imp 2113 83
all 2114
imp 2115 83
spec 2114 0 254
+ 1341 8
= 2118 0
= 0 96
= 0 117
refl 119
law 2122
subst 2121 119 20 254 2123
refl 20
law 2125
subst 2120 20 119 2124 2126
= 2118 112
refl 8
law 2129
subst 244 8 147 254 2130
+ 54 2031
+ 96 147
+ 111 9
= 0 2134
= 2134 0
+ 96 192
+ 111 1279
= 2138 0
+ 54 97
+ 111 8
+ 54 2141
= 2142 192
= 112 1952
spec 18 96 254
spec 2144 0 2145
refl 2140
law 2147
subst 2143 97 2031 2146 2148
+ 111 192
+ 54 112
= 2150 2151
+ 203 11
+ 8 1210
= 2153 2154
all 2155
spec 37 96 254
spec 2156 54 2157
spec 2152 0 2158
subst 2139 2140 2132 2149 2159
= 2134 112
refl 2133
law 2162
subst 2161 147 192 2020 2163
subst 2136 2137 2132 2160 2164
subst 2135 2133 2132 2165 2163
+ 741 0
+ 54 111
+ 2168 8
= 2169 0
+ 2168 0
= 2171 2151
+ 1279 0
+ 54 11
= 2173 2174
all 2175
spec 26 54 254
spec 2176 96 2177
spec 2172 0 2178
subst 2170 2140 2132 2149 2179
= 2118 16
= 1341 0
+ 96 54
spec 2144 54 2145
+ 111 54
= 0 2185
= 2185 0
+ 96 1
s 2188
+ 111 1
s 2190
= 2191 147
add0 96
law 2193
refl 2189
law 2195
subst 2192 2188 96 2194 2196
addS 96 1
law 2198
subst 2187 2189 228 2197 2199
refl 2183
law 2201
subst 2186 2183 228 2200 2202
subst 2182 2183 741 2184 2203
refl 235
law 2205
subst 2181 228 741 2204 2206
subst 2119 2167 2132 2180 2207
subst 2119 2132 2133 2166 2208
subst 2128 147 8 2131 2209
subst 2119 119 20 2127 2210
mp 236 2117 2211
intro 2212
mp 2116 254 2213
intro 2214
gen 2215
mp 150 2112 2216
intro 2217
dne 2218
mp 239 254 2219
intro 2220
= 96 97
subst 233 0 1 254 2060
= 0 2188
+ 20 1
add0 20
law 2226
refl 2225
law 2228
subst 2224 2225 20 2227 2229
subst 2222 1 0 2223 2230
subst 1104 28 8 254 2231
mp 40 254 2232
intro 2233
dne 2234
mp 239 254 2235
intro 2236
mp 146 2221 2237
intro 2238
dne 2239
mp 239 254 2240
intro 2241
gen 2242
mp 91 254 2243
intro 2244
dne 2245
intro 2246
intro 2247
gen 2248
gen 2249
mp 170 2110 2250
intro 2251
= 11 130
imp 2253 83
all 2254
imp 2255 83
imp 224 2256
all 2257
imp 160 2258
all 2259
imp 86 83
imp 2261 253
all 2262
ind 160
spec 86 0 254
mp 86 254 2265
intro 2266
dne 2267
intro 2268
gen 2269
mp 2263 2264 2270
= 28 228
imp 2272 83
all 2273
imp 2274 83
= 11 1341
imp 2276 83
all 2277
imp 2278 83
spec 137 0 254
spec 136 20 2280
= 112 8
imp 2282 83
all 2283
imp 2284 83
imp 2285 83
= 11 111
imp 2287 83
all 2288
imp 2289 83
imp 2286 2290
spec 2291 0 254
= 2078 9
imp 2293 83
all 2294
imp 2295 83
imp 2285 2296
spec 137 20 254
spec 2297 0 2298
mp 105 2299 254
subst 2086 147 8 2131 2300
mp 239 254 2301
intro 2302
mp 2048 2292 2303
mp 2052 2281 2304
subst 2279 147 8 2131 2305
mp 2275 254 2306
intro 2307
gen 2308
mp 150 2112 2309
intro 2310
dne 2311
mp 2256 254 2312
intro 2313
= 11 228
imp 2315 83
all 2316
imp 2317 83
spec 86 9 254
subst 2318 1 0 2223 2319
mp 2256 254 2320
intro 2321
mp 146 2314 2322
intro 2323
dne 2324
intro 2325
gen 2326
intro 2327
gen 2328
mp 2260 2271 2329
mp 161 2252 2330
intro 2331
= 147 1
imp 2333 83
= 9 147
imp 2335 83
all 2336
imp 2337 83
imp 2334 2338
imp 152 2339
all 2340
imp 808 83
= 1 147
imp 2343 83
all 2344
imp 2345 83
imp 2342 2346
ind 152
mp 808 254 814
intro 2349
dne 2350
intro 2351
mp 2347 2348 2352
= 147 147
spec 2336 0 254
mp 2354 2355 1318
intro 2356
intro 2357
intro 2358
gen 2359
mp 2341 2353 2360
mp 153 2332 2361
intro 2362
nz 0
law 2364
+ 8 147
= 2366 615
= 1413 2
= 9 1
imp 2368 2369
+ 0 130
= 2371 16
= 130 8
imp 2372 2373
all 2374
spec 49 147 254
spec 2375 1 2376
spec 2370 8 2377
+ 20 9
= 2379 0
+ 130 8
= 2381 0
= 0 2225
refl 615
law 2384
subst 2383 615 8 617 2385
subst 2382 8 615 2386 254
+ 54 16
= 0 2381
+ 771 8
= 2390 0
+ 54 21
= 2392 192
= 28 45
spec 18 8 254
spec 2394 0 2395
refl 2174
law 2397
subst 2393 11 16 2396 2398
+ 771 0
+ 54 28
= 2400 2401
spec 2176 8 2177
spec 2402 0 2403
subst 2391 2174 2388 2399 2404
= 2381 16
spec 2394 54 2395
+ 20 54
= 0 2408
= 2408 0
s 2225
= 2411 147
refl 2009
law 2413
subst 2412 615 8 617 2414
addS 8 1
law 2416
subst 2410 2009 9 2415 2417
refl 2005
law 2419
subst 2409 2005 9 2418 2420
subst 1489 2005 1279 2407 2421
refl 10
law 2423
subst 2406 9 1279 2422 2424
subst 2382 2173 2388 2405 2425
subst 2389 10 2388 2426 2424
+ 8 192
+ 20 1279
= 2429 0
+ 20 192
= 2431 2401
+ 96 11
+ 8 97
= 2433 2434
all 2435
spec 37 8 254
spec 2436 54 2437
spec 2432 0 2438
subst 2430 2174 2388 2399 2439
= 2379 28
refl 2366
law 2442
subst 2441 147 192 2020 2443
subst 2380 2428 2388 2440 2444
subst 2380 2388 10 2427 2445
subst 2380 10 615 2387 2446
mp 2367 2378 2447
mp 2333 2365 2448
mp 83 254 2449
intro 2450
gen 2451
mp 141 254 2452
intro 2453
dne 2454
intro 2455
gen 2456
mp 144 2363 2457
intro 2458
= 235 130
imp 2460 83
all 2461
imp 2462 83
spec 2461 0 254
+ 228 8
= 2465 147
= 0 119
refl 28
law 2468
subst 2467 28 8 254 2469
subst 244 8 28 2470 2130
= 2465 0
+ 54 45
s 28
s 119
= 0 2475
= 2475 0
+ 45 54
+ 8 96
+ 2479 54
= 2480 0
+ 0 771
= 2428 2174
spec 37 0 254
spec 36 54 2484
spec 2483 20 2485
+ 0 2408
+ 8 2183
= 2488 11
= 97 2031
spec 18 20 254
spec 2490 54 2491
refl 2487
law 2493
subst 2489 2408 771 2492 2494
+ 2479 0
= 2496 2434
spec 26 0 254
spec 25 20 2498
spec 2497 54 2499
subst 2481 2487 2482 2495 2500
subst 2481 2482 2473 2486 2501
s 45
= 0 2480
+ 45 1
s 2505
+ 2479 1
s 2507
= 2508 147
add0 45
law 2510
refl 2506
law 2512
subst 2509 2505 45 2511 2513
addS 45 1
law 2515
subst 2481 2506 2503 2514 2516
refl 2478
law 2518
subst 2504 2478 2503 2517 2519
= 2475 147
spec 2490 0 2491
refl 2474
law 2523
subst 2521 28 45 2522 2524
subst 2477 2503 2478 2520 2525
subst 2477 2478 2473 2502 2526
subst 2476 2474 2473 2527 2524
+ 741 8
= 2529 0
+ 54 119
= 2531 192
refl 2401
law 2533
subst 2532 28 45 2522 2534
= 2167 2140
spec 2176 20 2177
spec 2536 0 2537
subst 2530 2401 2473 2535 2538
= 2465 16
= 0 2183
= 2183 0
= 2189 147
refl 2411
law 2544
subst 2543 2225 20 2227 2545
addS 20 1
law 2547
subst 2542 2411 130 2546 2548
refl 2408
law 2550
subst 2541 2408 130 2549 2551
subst 1494 2408 771 2492 2552
refl 131
law 2554
subst 2540 130 771 2553 2555
subst 2472 2400 2473 2539 2556
subst 2472 2473 2474 2528 2557
subst 2466 28 8 2471 2558
mp 132 2464 2559
intro 2560
mp 2463 254 2561
intro 2562
gen 2563
mp 91 254 2564
intro 2565
dne 2566
intro 2567
gen 2568
gen 2569
mp 138 2459 2570
intro 2571
+ 203 96
+ 2573 0
= 2574 117
imp 2575 83
all 2576
imp 2577 83
+ 202 111
+ 2579 0
= 2580 2573
imp 2581 83
all 2582
imp 2583 83
+ 2573 11
= 2585 117
spec 2582 11 254
+ 2579 21
= 2588 2031
+ 203 8
= 0 203
+ 202 20
= 0 2592
refl 2590
law 2594
subst 2593 2590 111 254 2595
refl 111
law 2597
subst 2591 111 2590 2596 2598
+ 2592 0
= 2588 2600
= 0 2141
refl 97
law 2603
subst 2602 97 20 254 2604
subst 2120 20 97 2605 2126
= 2588 0
+ 96 203
+ 8 2608
+ 0 2609
+ 2590 97
+ 2592 2141
= 0 2612
= 2612 0
+ 8 203
+ 2615 2031
+ 20 202
+ 8 111
+ 2617 2618
= 2619 0
+ 0 2608
+ 8 2621
spec 2436 0 2437
spec 35 2608 2623
+ 203 2031
+ 8 2625
+ 202 2618
+ 20 2627
= 2628 28
= 2627 0
+ 0 2573
+ 8 2579
= 2632 11
+ 0 202
= 1926 2634
spec 18 203 254
spec 2635 96 2636
refl 2631
law 2638
subst 2633 2573 2608 2637 2639
+ 1770 11
+ 8 1876
= 2641 2642
all 2643
spec 37 203 254
spec 2644 0 2645
spec 1928 96 2646
subst 2630 2631 2621 2640 2647
refl 2626
law 2649
subst 2629 2625 2621 2648 2650
+ 2617 0
+ 20 1926
= 2652 2653
+ 119 0
= 2655 2433
all 2656
spec 26 8 254
spec 2657 203 2658
spec 2654 2031 2659
subst 2620 2626 2622 2651 2660
subst 2620 2622 2610 2624 2661
+ 2615 97
+ 2617 2141
= 2664 2652
refl 2663
law 2666
subst 2665 97 2031 2146 2667
+ 0 2141
= 2612 2669
spec 2635 8 2636
refl 2611
law 2672
subst 2670 2590 2615 2671 2673
subst 2614 2663 2616 2668 2674
subst 2614 2616 2610 2662 2675
subst 2613 2611 2610 2676 2673
+ 2608 16
+ 111 202
+ 2679 2025
= 2680 0
+ 0 2615
+ 96 2682
+ 8 2617
+ 111 2684
= 2685 0
+ 96 2615
+ 0 2687
+ 111 2617
+ 8 2689
= 2690 11
+ 111 28
+ 20 112
= 2692 2693
spec 2156 8 2157
spec 2694 203 2695
refl 2688
law 2697
subst 2691 2687 2609 2696 2698
+ 111 11
+ 8 112
= 2700 2701
spec 2156 0 2157
spec 2702 2615 2703
subst 2686 2688 2610 2699 2704
+ 203 16
+ 96 2706
+ 202 2025
+ 111 2708
= 2709 112
= 2708 0
+ 0 2590
+ 8 2592
= 2713 11
refl 2712
law 2715
subst 2714 2590 2615 2671 2716
spec 1928 8 2646
subst 2711 2712 2682 2717 2718
refl 2707
law 2720
subst 2710 2706 2682 2719 2721
+ 2679 0
+ 111 1926
= 2723 2724
+ 2590 0
= 2726 2153
all 2727
spec 26 96 254
spec 2728 203 2729
spec 2725 16 2730
subst 2681 2707 2683 2722 2731
subst 2681 2683 2610 2705 2732
+ 2608 11
+ 2679 21
= 2735 2723
refl 2734
law 2737
subst 2736 11 16 2396 2738
+ 0 21
= 2588 2740
refl 2585
law 2742
subst 2741 2573 2608 2637 2743
subst 2607 2734 2678 2739 2744
subst 2607 2678 2610 2733 2745
subst 2607 2610 2611 2677 2746
subst 2601 97 20 2606 2747
subst 2589 2590 111 2599 2748
mp 2586 2587 2749
intro 2750
mp 2584 254 2751
intro 2752
gen 2753
mp 100 254 2754
intro 2755
dne 2756
mp 2578 254 2757
intro 2758
gen 2759
mp 115 254 2760
intro 2761
dne 2762
intro 2763
intro 2764
gen 2765
gen 2766
gen 2767
gen 2768
mp 129 2572 2769
intro 2770
= 112 20
imp 2772 83
all 2773
imp 2774 83
= 2700 20
spec 1212 11 254
+ 203 21
= 2778 0
= 2778 16
= 0 111
= 0 1215
refl 2141
law 2783
subst 2782 2141 96 254 2784
refl 96
law 2786
subst 2781 96 2141 2785 2787
+ 0 2618
+ 2141 0
+ 1215 8
= 0 2791
= 2791 0
+ 2618 0
+ 20 203
+ 2795 8
= 2796 0
+ 8 1952
spec 35 111 2623
+ 20 2590
= 2800 28
spec 1825 0 1826
refl 2701
law 2803
subst 2801 112 1952 2802 2804
+ 2795 0
+ 20 1210
= 2806 2807
spec 2657 111 2658
spec 2808 0 2809
subst 2797 2701 2798 2805 2810
subst 2797 2798 2789 2799 2811
= 2791 16
spec 1825 8 1826
refl 2790
law 2815
subst 2813 2141 2618 2814 2816
subst 2793 2794 2789 2812 2817
subst 2792 2790 2789 2818 2816
+ 111 16
+ 203 2025
= 2821 0
+ 8 1215
= 2823 11
refl 2669
law 2825
subst 2824 2141 2618 2814 2826
spec 1929 0 1930
spec 2155 8 2828
subst 2822 2669 2789 2827 2829
= 2778 1210
refl 2700
law 2832
subst 2831 11 16 2396 2833
subst 2779 2820 2789 2830 2834
subst 2779 2789 2790 2819 2835
subst 2780 2141 96 2788 2836
subst 2779 97 20 2606 2837
mp 2776 2777 2838
intro 2839
mp 1214 254 2840
intro 2841
gen 2842
mp 100 254 2843
intro 2844
dne 2845
mp 2775 254 2846
intro 2847
gen 2848
mp 100 254 2849
intro 2850
dne 2851
intro 2852
intro 2853
gen 2854
gen 2855
gen 2856
mp 110 2771 2857
intro 2858
= 615 0
spec 90 1 254
= 2225 0
subst 2862 8 0 254 617
mp 2860 2861 2863
intro 2864
intro 2865
gen 2866
gen 2867
mp 95 2859 2868
intro 2869
spec 84 0 254
mp 6 2871 1987
intro 2872
gen 2873
mp 87 2870 2874
intro 2875
* 184 8
= 2877 0
* 0 21
* 8 184
= 2880 0
* 0 20
+ 2882 64
* 8 96
* 8 20
+ 2884 2885
= 2886 0
+ 70 64
+ 1784 2885
= 2889 1786
spec 66 0 254
spec 65 8 2891
refl 2888
law 2893
subst 2890 64 59 2892 2894
+ 0 2885
= 2886 2896
spec 65 20 2891
refl 2883
law 2899
subst 2897 2882 70 2898 2900
subst 2887 2888 77 2895 2901
* 8 97
+ 2884 59
= 2903 2904
spec 74 0 254
spec 73 20 2906
spec 2905 8 2907
subst 2881 2883 77 2902 2908
* 184 0
* 0 184
= 2910 2911
spec 66 21 254
spec 2912 0 2913
subst 2878 2879 77 2909 2914
gen 2915
gen 2916
gen 2917
mp 81 2876 2918
intro 2919
* 20 2366
* 20 147
+ 69 2922
= 2921 2923
imp 72 2924
all 2925
* 8 2
* 8 1
+ 59 2928
= 2927 2929
ind 72
* 20 615
= 2932 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2936 2937
* 20 1
= 0 2939
mul0 8
law 2941
refl 2928
law 2943
subst 2940 2928 1 2942 2944
refl 2935
law 2946
subst 2938 1 2928 2945 2947
= 0 2936
add0 59
law 2950
subst 2949 2935 59 2951 2947
subst 2934 2935 2929 2948 2952
= 2932 70
refl 2927
law 2955
subst 2954 2 0 641 2956
subst 2933 59 2929 2953 2957
mp 2930 2931 2958
* 96 2379
= 2960 0
* 20 12
s 21
* 96 2963
= 2964 0
+ 68 20
* 96 21
+ 2967 96
= 2968 0
+ 71 20
* 96 20
+ 2971 1784
+ 2972 96
= 2973 0
+ 70 20
+ 69 2975
+ 1784 96
+ 2971 2977
+ 2971 0
= 2978 2979
* 96 9
= 0 2981
mulS 20 0
law 2983
refl 2922
law 2985
subst 2982 2922 2975 2984 2986
refl 2976
law 2988
subst 2980 2975 2922 2987 2989
+ 2972 0
+ 2971 1786
= 2991 2992
* 111 96
+ 2994 8
+ 2995 0
+ 2994 11
= 2996 2997
all 2998
spec 26 69 254
spec 2999 70 3000
spec 2993 20 3001
subst 2974 2976 2923 2990 3002
= 2968 2031
refl 2966
law 3005
subst 3004 68 71 254 3006
subst 2969 2970 2923 3003 3007
mulS 20 11
law 3009
subst 2965 2966 2923 3008 3010
* 96 0
= 2960 3012
addS 8 0
law 3014
refl 2921
law 3016
subst 3013 2366 12 3015 3017
subst 2961 2962 2923 3011 3018
intro 3019
gen 3020
mp 2926 2959 3021
gen 3022
gen 3023
mp 75 2920 3024
intro 3025
* 8 147
* 147 8
= 3027 3028
imp 65 3029
all 3030
* 0 1
= 3032 51
ind 65
= 2928 0
= 0 338
refl 51
law 3037
subst 3036 51 1 629 3038
mul0 0
law 3040
subst 3035 1 51 3039 3041
mp 3033 3034 3042
* 20 9
= 3044 0
+ 59 8
+ 69 20
= 3047 0
+ 64 8
* 9 20
= 0 3050
spec 62 0 254
spec 61 8 3052
refl 3028
law 3054
subst 3051 3028 3049 3053 3055
= 3047 45
refl 3046
law 3058
subst 3057 59 64 254 3059
subst 3048 3049 3028 3056 3060
mulS 8 0
law 3062
subst 3045 3046 3028 3061 3063
intro 3064
gen 3065
mp 3031 3043 3066
gen 3067
mp 67 3026 3068
intro 3069
* 9 147
+ 3027 147
= 3071 3072
imp 61 3073
all 3074
* 147 1
+ 3032 1
= 3076 3077
ind 61
* 9 1
= 3080 0
+ 2928 1
= 0 3082
add0 3032
law 3084
refl 3077
law 3086
subst 3083 3077 3032 3085 3087
= 0 2928
refl 3032
law 3090
subst 3089 3032 1 3041 3091
subst 761 3032 3077 3088 3092
mul0 147
law 3094
subst 3081 1 3077 3093 3095
mp 3078 3079 3096
* 130 9
= 3098 0
+ 58 9
* 130 8
+ 3101 130
= 3102 0
+ 60 9
+ 69 8
+ 3105 130
= 3106 0
+ 60 8
s 3108
+ 3105 20
s 3110
= 3111 0
+ 3046 0
s 3113
+ 3047 8
s 3115
= 3116 0
+ 3046 147
+ 3047 9
= 3119 1413
= 0 3044
refl 3027
law 3122
subst 3121 3027 3046 3063 3123
refl 3118
law 3125
subst 3120 3046 3027 3124 3126
= 0 3119
addS 3046 0
law 3129
subst 3128 3118 3114 3130 3126
subst 3117 3118 3072 3127 3131
= 3111 147
+ 3105 0
+ 2937 8
= 3134 3135
+ 2971 8
+ 3137 0
+ 2979 8
= 3138 3139
all 3140
spec 32 59 254
spec 3141 0 3142
spec 3136 8 3143
refl 3109
law 3145
subst 3133 3108 3113 3144 3146
subst 3112 3114 3072 3132 3147
addS 60 8
law 3149
subst 3107 3109 3072 3148 3150
= 3102 2371
refl 3100
law 3153
subst 3152 58 60 254 3154
subst 3103 3104 3072 3151 3155
mulS 9 0
law 3157
subst 3099 3100 3072 3156 3158
intro 3159
gen 3160
mp 3075 3097 3161
gen 3162
mp 63 3070 3163
intro 3164
* 54 147
= 3166 147
imp 56 3167
all 3168
* 54 1
= 3170 1
ind 56
mul0 54
law 3173
mp 3171 3172 3174
* 54 9
= 3176 0
= 332 0
s 432
s 336
= 3180 0
s 55
s 331
= 3183 147
refl 3182
law 3185
subst 3184 55 0 254 3186
= 3180 147
add0 55
law 3189
refl 3179
law 3191
subst 3188 432 55 3190 3192
subst 3181 3182 147 3187 3193
addS 55 1
law 3195
subst 3178 3179 147 3194 3196
mulS 54 0
law 3198
subst 3177 435 147 3197 3199
intro 3200
gen 3201
mp 3169 3175 3202
mp 57 3165 3203
intro 3204
* 1 147
= 3206 1
imp 52 3207
all 3208
* 1 1
= 3210 1
ind 52
mul0 1
law 3213
mp 3211 3212 3214
* 1 9
= 3216 0
= 492 0
add0 51
law 3219
subst 3218 51 1 254 3220
mulS 1 0
law 3222
subst 3217 567 1 3221 3223
intro 3224
gen 3225
mp 3209 3215 3226
mp 53 3205 3227
intro 3228
= 97 28
= 96 20
imp 3230 3231
= 112 11
imp 3233 598
all 3234
spec 43 20 254
spec 3235 8 3236
spec 3232 0 3237
= 119 0
= 2479 0
spec 17 8 2003
subst 3240 16 11 3241 254
subst 3239 45 11 3242 2522
mp 39 3238 3243
intro 3244
gen 3245
gen 3246
gen 3247
mp 50 3229 3248
intro 3249
+ 20 147
= 3251 2366
imp 3252 40
imp 41 3253
all 3254
= 615 2
imp 3256 88
ind 41
subst 2862 2 0 641 254
subst 183 615 0 3259 2386
intro 3260
mp 3257 3258 3261
= 2474 12
inj 28 11
law 3264
+ 96 9
= 3266 0
subst 3267 2366 12 3015 254
= 0 3266
addS 20 0
law 3270
refl 3251
law 3272
subst 3269 3251 2474 3271 3273
subst 2477 3251 12 3268 3274
mp 3263 3265 3275
mp 39 254 3276
intro 3277
intro 3278
gen 3279
mp 3255 3262 3280
gen 3281
gen 3282
mp 44 3250 3283
intro 3284
+ 96 21
= 3286 0
+ 184 8
= 3288 0
+ 2025 0
+ 2026 0
+ 20 97
= 3291 3292
spec 2657 20 2658
spec 3293 0 3294
= 3288 16
spec 2490 8 2491
refl 22
law 3298
subst 3296 21 2025 3297 3299
subst 3289 3290 34 3295 3300
= 0 3288
+ 96 28
= 1139 3303
= 2790 2700
all 3305
spec 26 20 254
spec 3306 8 3307
spec 3304 0 3308
subst 3302 22 23 3309 3299
subst 3287 22 34 3301 3310
gen 3311
gen 3312
gen 3313
mp 38 3285 3314
intro 3315
+ 20 16
+ 119 20
= 0 3318
spec 3306 0 3307
spec 2656 8 3320
refl 29
law 3322
subst 3319 29 3317 3321 3323
= 3286 97
refl 23
law 3326
subst 3325 11 16 2396 3327
subst 3287 3317 29 3324 3328
subst 3289 23 29 3329 3309
gen 3330
gen 3331
gen 3332
mp 33 3316 3333
intro 3334
+ 21 147
+ 20 2366
= 3336 3337
imp 24 3338
all 3339
+ 11 1
+ 8 2
= 3341 3342
ind 24
+ 21 1
= 3345 0
= 21 28
= 0 615
refl 2
law 3349
subst 3348 2 0 641 3350
refl 11
law 3352
subst 3347 0 2 3351 3353
add0 11
law 3355
subst 3346 11 3342 3354 3356
mp 3343 3344 3357
+ 184 9
= 3359 0
s 22
s 3288
= 3362 0
s 23
s 3286
= 3365 0
+ 20 12
+ 96 2963
= 3368 97
= 0 2379
subst 3370 2366 12 3015 2443
refl 3367
law 3372
subst 3369 12 2366 3371 3373
= 0 3368
addS 20 11
law 3376
subst 3375 3367 3364 3377 3373
subst 3366 3367 3337 3374 3378
= 3362 147
refl 3361
law 3381
subst 3380 22 23 254 3382
subst 3363 3364 3337 3379 3383
addS 21 0
law 3385
subst 3360 3361 3337 3384 3386
intro 3387
gen 3388
mp 3340 3358 3389
gen 3390
gen 3391
mp 27 3335 3392
intro 3393
+ 147 8
= 2366 3395
imp 17 3396
all 3397
= 2 5
ind 17
= 0 273
refl 5
law 3402
subst 3401 5 0 1987 3403
subst 2860 0 5 3404 641
mp 3399 3400 3405
= 2963 0
s 16
+ 9 20
= 0 3409
spec 14 0 254
spec 13 8 3411
refl 3395
law 3413
subst 3410 3395 3408 3412 3414
= 2963 147
refl 12
law 3417
subst 3416 11 16 254 3418
subst 3407 3408 3395 3415 3419
subst 2380 12 3395 3420 3015
intro 3421
gen 3422
mp 3398 3406 3423
gen 3424
mp 19 3394 3425
intro 3426
+ 9 147
s 2366
= 3428 3429
imp 13 3430
all 3431
+ 147 1
= 3433 2008
ind 13
+ 9 1
= 3436 0
subst 2335 0 2 3351 1318
add0 147
law 3439
subst 3437 147 2008 3438 3440
mp 3434 3435 3441
+ 130 9
= 3443 0
s 10
s 2381
= 3446 0
s 12
s 2963
= 3449 147
refl 3448
law 3451
subst 3450 12 2366 3371 3452
= 3446 147
refl 3445
law 3455
subst 3454 10 12 254 3456
subst 3447 3448 3429 3453 3457
addS 9 0
law 3459
subst 3444 3445 3429 3458 3460
intro 3461
gen 3462
mp 3432 3442 3463
gen 3464
mp 15 3427 3465
intro 3466
+ 1 147
= 3468 147
imp 6 3469
all 3470
ind 6
mp 566 3472 647
+ 1 9
= 3474 0
= 1365 147
refl 1414
law 3477
subst 3476 5 0 254 3478
addS 1 0
law 3480
subst 3475 1414 147 3479 3481
intro 3482
gen 3483
mp 3471 3473 3484
mp 7 3467 3485
intro 3486
gen 641
mp 4 3487 3488"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (Nat.succ n0)) → False)) → False) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = (Nat.succ n1))) → False)) → False) → ((n1 = 0) → (n2 = 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n1) + n3) = (Nat.succ n0))) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = (Nat.succ n1)))) → ((n1 = 0) → (n2 = 0)))))) :=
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
