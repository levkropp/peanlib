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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
v n3
= 10 11
imp 9 12
+ 4 2
= 14 0
imp 15 6
all 16
imp 17 6
s 11
= 10 19
imp 18 20
imp 21 6
imp 13 22
imp 23 6
+ 19 2
s 4
= 25 26
imp 27 6
all 28
imp 29 6
v n2
= 2 31
imp 30 32
+ 26 2
= 34 11
imp 35 6
all 36
imp 37 6
s 31
= 2 39
imp 38 40
imp 41 6
imp 33 42
imp 43 6
= 31 19
s 10
= 2 46
imp 45 47
imp 44 48
imp 24 49
all 50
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
= 229 207
imp 230 83
all 231
imp 232 83
= 8 96
imp 233 234
+ 207 0
= 236 111
imp 237 83
all 238
imp 239 83
s 96
= 8 241
imp 240 242
+ 241 0
s 207
= 244 245
imp 246 83
all 247
imp 248 83
= 0 20
imp 249 250
+ 245 0
= 252 96
imp 253 83
all 254
imp 255 83
= 0 130
imp 256 257
imp 233 83
= 0 9
hyp
= 20 241
= 96 228
= 20 228
= 0 241
imp 265 257
imp 264 266
imp 263 267
= 111 245
= 8 245
= 0 228
imp 271 260
imp 270 272
imp 269 273
all 274
s 206
= 20 276
= 8 276
imp 257 260
imp 278 279
imp 277 280
all 281
all 282
imp 242 279
imp 262 284
all 285
all 286
all 287
= 11 130
imp 289 83
all 290
imp 291 83
spec 173 0 261
spec 172 9 293
s 130
+ 295 0
= 296 8
imp 297 83
all 298
imp 299 83
imp 300 83
s 241
+ 302 0
= 303 8
imp 304 83
all 305
imp 306 83
imp 307 83
= 11 241
imp 309 83
all 310
imp 311 83
imp 308 312
spec 184 9 261
spec 313 0 314
+ 228 20
+ 316 241
+ 317 8
s 318
+ 319 0
= 320 318
imp 321 83
all 322
imp 323 83
+ 241 8
+ 325 130
+ 326 0
spec 143 327 261
+ 96 228
+ 329 8
+ 330 295
+ 331 0
= 332 318
imp 333 83
all 334
imp 335 83
= 320 331
imp 337 83
all 338
imp 339 83
+ 245 96
+ 341 228
+ 342 20
s 343
+ 344 0
+ 111 245
+ 346 20
+ 347 302
= 345 348
imp 349 83
all 350
imp 351 83
+ 348 0
= 353 8
imp 354 83
all 355
imp 356 83
= 345 8
imp 358 83
all 359
imp 360 83
imp 357 361
imp 352 362
+ 276 111
+ 364 245
+ 365 96
s 366
+ 367 0
= 368 20
imp 369 83
all 370
imp 371 83
= 368 8
imp 373 83
all 374
imp 375 83
imp 92 376
imp 372 377
all 378
+ 20 241
+ 380 0
s 9
+ 381 382
s 327
spec 109 384 261
spec 379 383 385
spec 363 327 386
+ 384 1
= 388 383
spec 338 1 261
+ 319 1
= 391 0
* 54 8
* 54 20
* 54 96
s 54
s 396
+ 395 397
+ 394 398
+ 393 399
+ 55 400
= 0 331
= 331 0
* 1 8
+ 395 54
+ 394 405
+ 404 406
+ 55 407
* 1 96
+ 409 396
+ 199 410
+ 393 411
+ 51 412
+ 408 413
+ 407 412
= 415 400
+ 54 1
= 417 54
* 54 111
+ 419 54
+ 395 420
+ 199 421
* 1 111
+ 423 396
+ 409 424
+ 394 425
+ 422 426
+ 419 397
+ 395 428
+ 394 429
= 427 430
+ 55 422
+ 51 426
+ 432 433
+ 55 430
= 434 435
imp 431 436
imp 418 437
* 54 207
+ 439 54
+ 419 440
+ 409 441
* 1 207
+ 443 396
+ 423 444
+ 395 445
+ 442 446
= 447 8
+ 55 442
+ 51 446
+ 449 450
+ 55 8
= 451 452
imp 448 453
imp 418 454
all 455
= 417 20
* 54 206
+ 458 54
+ 439 459
+ 423 460
* 1 206
+ 462 396
+ 443 463
+ 419 464
+ 461 465
= 466 8
+ 55 461
+ 51 465
+ 468 469
= 470 217
imp 467 471
imp 457 472
all 473
all 474
v n7
* 54 476
+ 477 54
+ 458 478
+ 443 479
+ 480 96
= 481 8
+ 55 480
+ 51 96
+ 483 484
= 485 217
imp 482 486
imp 457 487
all 488
all 489
all 490
+ 55 111
+ 492 484
= 493 217
imp 211 494
imp 457 495
all 496
all 497
all 498
all 499
+ 54 207
= 501 20
+ 492 215
= 503 217
imp 211 504
imp 502 505
all 506
all 507
all 508
all 509
all 510
spec 226 54 261
spec 511 1 512
spec 500 407 513
spec 491 412 514
spec 475 54 515
spec 456 400 516
spec 438 0 517
spec 3 54 261
mp 418 518 519
+ 406 411
= 521 399
+ 1 54
= 523 54
+ 421 425
= 525 429
+ 51 421
+ 55 425
+ 527 528
+ 55 429
= 529 530
imp 526 531
imp 524 532
+ 441 445
= 534 8
+ 51 441
+ 55 445
+ 536 537
= 538 452
imp 535 539
imp 524 540
all 541
= 523 20
+ 460 464
= 544 8
+ 51 460
+ 55 464
+ 546 547
= 548 217
imp 545 549
imp 543 550
all 551
all 552
+ 479 96
= 554 8
+ 51 479
+ 55 96
+ 556 557
= 558 217
imp 555 559
imp 543 560
all 561
all 562
all 563
+ 51 111
+ 565 557
= 566 217
imp 211 567
imp 543 568
all 569
all 570
all 571
all 572
+ 1 207
= 574 20
+ 565 215
= 576 217
imp 211 577
imp 575 578
all 579
all 580
all 581
all 582
all 583
spec 226 1 261
spec 584 54 585
spec 573 406 586
spec 564 411 587
spec 553 54 588
spec 542 399 589
spec 533 8 590
spec 6 54 261
mp 524 591 592
+ 405 410
= 594 398
+ 420 424
= 596 428
+ 55 420
+ 51 424
+ 598 599
+ 55 428
= 600 601
imp 597 602
imp 418 603
+ 440 444
= 605 8
+ 55 440
+ 51 444
+ 607 608
= 609 452
imp 606 610
imp 418 611
all 612
+ 459 463
= 614 8
+ 55 459
+ 51 463
+ 616 617
= 618 217
imp 615 619
imp 457 620
all 621
all 622
+ 478 96
= 624 8
+ 55 478
+ 626 484
= 627 217
imp 625 628
imp 457 629
all 630
all 631
all 632
spec 500 405 513
spec 633 410 634
spec 623 54 635
spec 613 398 636
spec 604 20 637
mp 418 638 519
+ 54 396
= 640 397
+ 55 54
+ 51 396
+ 642 643
+ 55 397
= 644 645
imp 641 646
imp 418 647
= 640 8
= 644 452
imp 649 650
imp 418 651
all 652
= 644 217
imp 649 654
imp 457 655
all 656
all 657
+ 54 96
= 659 8
+ 642 484
= 661 217
imp 660 662
imp 457 663
all 664
all 665
all 666
spec 500 54 513
spec 667 396 668
spec 658 54 669
spec 653 397 670
spec 648 96 671
mp 418 672 519
= 640 0
+ 396 54
= 675 0
+ 396 1
s 677
= 678 147
spec 3 396 261
refl 678
law 681
subst 679 677 396 680 682
addS 396 1
law 684
subst 676 678 397 683 685
+ 0 54
= 196 687
spec 18 54 261
spec 688 396 689
subst 674 675 397 686 690
mp 641 673 691
mp 595 639 692
mp 522 593 693
mp 416 520 694
= 382 413
= 381 408
+ 393 422
= 330 698
= 295 0
+ 698 0
= 331 701
imp 700 702
imp 699 703
= 347 8
= 302 0
= 348 11
imp 706 707
imp 705 708
all 709
+ 207 276
+ 711 96
= 712 8
+ 712 20
= 714 11
imp 187 715
imp 713 716
all 717
all 718
spec 194 381 261
spec 719 382 720
spec 710 408 721
spec 704 413 722
= 330 0
+ 51 407
+ 409 1
+ 199 726
+ 404 727
+ 55 728
+ 725 729
+ 407 728
= 731 407
+ 423 1
+ 409 733
+ 199 734
+ 422 735
= 736 422
+ 51 422
+ 55 735
+ 738 739
= 740 432
imp 737 741
imp 524 742
+ 443 1
+ 423 744
+ 409 745
+ 442 746
= 747 8
+ 51 442
+ 55 746
+ 749 750
= 751 452
imp 748 752
imp 524 753
all 754
+ 462 1
+ 443 756
+ 423 757
+ 461 758
= 759 8
+ 51 461
+ 55 758
+ 761 762
= 763 217
imp 760 764
imp 543 765
all 766
all 767
+ 51 480
+ 769 557
= 770 217
imp 482 771
imp 543 772
all 773
all 774
all 775
spec 573 407 586
spec 776 728 777
spec 768 54 778
spec 755 407 779
spec 743 0 780
mp 524 781 592
+ 406 727
= 783 406
+ 1 1
= 785 1
+ 421 734
= 787 421
+ 51 734
+ 527 789
= 790 527
imp 788 791
imp 786 792
+ 441 745
= 794 8
+ 51 745
+ 536 796
+ 51 8
= 797 798
imp 795 799
imp 786 800
all 801
= 785 20
+ 460 757
= 804 8
+ 51 757
+ 546 806
= 807 217
imp 805 808
imp 803 809
all 810
all 811
+ 556 484
= 813 217
imp 555 814
imp 803 815
all 816
all 817
all 818
+ 565 484
= 820 217
imp 211 821
imp 803 822
all 823
all 824
all 825
all 826
spec 584 1 585
spec 827 406 828
spec 819 727 829
spec 812 1 830
spec 802 406 831
spec 793 8 832
spec 3 1 261
mp 786 833 834
+ 405 726
= 836 405
+ 420 733
= 838 420
+ 51 733
+ 598 840
= 841 598
imp 839 842
imp 418 843
+ 440 744
= 845 8
+ 51 744
+ 607 847
= 848 452
imp 846 849
imp 418 850
all 851
+ 459 756
= 853 8
+ 51 756
+ 616 855
= 856 217
imp 854 857
imp 457 858
all 859
all 860
spec 633 726 634
spec 861 54 862
spec 852 405 863
spec 844 20 864
mp 418 865 519
+ 51 1
+ 642 867
= 868 642
imp 418 869
imp 418 870
= 417 8
= 868 452
imp 872 873
imp 418 874
all 875
= 868 217
imp 872 877
imp 457 878
all 879
all 880
spec 667 1 668
spec 881 54 882
spec 876 54 883
spec 871 96 884
mp 418 885 519
mp 418 886 519
mp 837 866 887
mp 784 835 888
mp 732 782 889
= 0 729
= 380 725
+ 404 422
= 329 893
+ 893 0
= 330 895
imp 88 896
imp 894 897
= 346 8
= 347 11
imp 187 900
imp 899 901
all 902
= 711 8
+ 711 20
= 905 11
imp 187 906
imp 904 907
all 908
all 909
spec 194 380 261
spec 910 0 911
spec 903 725 912
spec 898 729 913
= 329 0
+ 394 726
+ 404 916
+ 51 917
+ 199 405
+ 404 919
+ 51 920
+ 918 921
+ 917 920
= 923 407
+ 395 733
+ 199 925
+ 409 420
+ 199 927
+ 926 928
= 929 422
+ 51 926
+ 51 928
+ 931 932
= 933 738
imp 930 934
imp 786 935
+ 419 744
+ 409 937
+ 423 440
+ 409 939
+ 938 940
= 941 8
+ 51 938
+ 51 940
+ 943 944
= 945 798
imp 942 946
imp 786 947
all 948
+ 439 756
+ 423 950
+ 443 459
+ 423 952
+ 951 953
= 954 8
+ 51 951
+ 51 953
+ 956 957
= 958 217
imp 955 959
imp 803 960
all 961
all 962
* 1 476
+ 964 1
+ 458 965
+ 443 966
+ 967 96
= 968 8
+ 51 967
+ 970 484
= 971 217
imp 969 972
imp 803 973
all 974
all 975
all 976
spec 827 917 828
spec 977 920 978
spec 963 1 979
spec 949 407 980
spec 936 0 981
mp 786 982 834
+ 916 919
= 984 406
+ 925 927
= 986 421
+ 51 925
+ 51 927
+ 988 989
= 990 527
imp 987 991
imp 786 992
+ 937 939
= 994 8
+ 51 937
+ 51 939
+ 996 997
= 998 798
imp 995 999
imp 786 1000
all 1001
+ 950 952
= 1003 8
+ 51 950
+ 51 952
+ 1005 1006
= 1007 217
imp 1004 1008
imp 803 1009
all 1010
all 1011
+ 966 96
= 1013 8
+ 51 966
+ 1015 484
= 1016 217
imp 1014 1017
imp 803 1018
all 1019
all 1020
all 1021
spec 827 916 828
spec 1022 919 1023
spec 1012 1 1024
spec 1002 406 1025
spec 993 8 1026
mp 786 1027 834
+ 726 405
= 1029 405
+ 733 420
= 1031 420
+ 55 733
+ 51 420
+ 1033 1034
= 1035 598
imp 1032 1036
imp 418 1037
+ 744 440
= 1039 8
+ 55 744
+ 51 440
+ 1041 1042
= 1043 452
imp 1040 1044
imp 418 1045
all 1046
+ 756 459
= 1048 8
+ 55 756
+ 51 459
+ 1050 1051
= 1052 217
imp 1049 1053
imp 457 1054
all 1055
all 1056
+ 965 96
= 1058 8
+ 55 965
+ 1060 484
= 1061 217
imp 1059 1062
imp 457 1063
all 1064
all 1065
all 1066
spec 500 726 513
spec 1067 405 1068
spec 1057 54 1069
spec 1047 405 1070
spec 1038 20 1071
mp 418 1072 519
+ 867 642
= 1074 642
imp 524 1075
imp 524 1076
= 523 8
= 1074 452
imp 1078 1079
imp 524 1080
all 1081
= 1074 217
imp 1078 1083
imp 543 1084
all 1085
all 1086
+ 1 96
= 1088 8
+ 867 557
= 1090 217
imp 1089 1091
imp 543 1092
all 1093
all 1094
all 1095
spec 573 1 586
spec 1096 54 1097
spec 1087 54 1098
spec 1082 54 1099
spec 1077 96 1100
mp 524 1101 592
mp 524 1102 592
mp 1030 1073 1103
mp 985 1028 1104
mp 924 983 1105
= 241 921
= 20 918
+ 404 926
= 96 1109
= 228 0
+ 1109 0
= 329 1112
imp 1111 1113
imp 1110 1114
= 111 8
= 245 0
= 346 11
imp 1117 1118
imp 1116 1119
all 1120
= 207 8
+ 207 20
= 1123 11
imp 187 1124
imp 1122 1125
all 1126
all 1127
spec 194 20 261
spec 1128 241 1129
spec 1121 918 1130
spec 1115 921 1131
= 0 1109
= 1109 0
+ 1 20
spec 6 20 261
+ 1 917
+ 1 926
= 1138 5
= 926 0
+ 1 916
+ 1 925
= 1142 5
= 925 0
+ 20 1
add0 20
law 1146
+ 20 726
+ 96 733
= 1149 97
= 733 0
add0 1
law 1152
= 733 2
spec 52 96 261
refl 726
law 1156
subst 1154 409 1 1155 1157
subst 1151 785 1 1153 1158
refl 1148
law 1160
subst 1150 726 1 1159 1161
+ 0 733
= 925 1163
spec 56 20 261
refl 916
law 1166
subst 1164 394 20 1165 1167
subst 1144 1148 1145 1162 1168
subst 1144 1145 20 1147 1169
refl 1141
law 1171
subst 1143 916 20 1170 1172
+ 0 925
= 926 1174
spec 52 8 261
refl 917
law 1177
subst 1175 404 1 1176 1178
subst 1140 1141 1135 1173 1179
subst 1140 1135 20 1136 1180
refl 1137
law 1182
subst 1139 917 20 1181 1183
+ 0 926
= 1109 1185
spec 52 0 261
refl 918
law 1188
subst 1186 51 1 1187 1189
subst 1134 1137 1135 1184 1190
subst 1134 1135 20 1136 1191
subst 1133 918 20 1192 1189
mp 1108 1132 1193
+ 54 111
= 1195 0
+ 409 54
+ 199 1197
+ 404 1198
+ 51 1199
+ 395 1
+ 199 1201
+ 404 1202
+ 51 1203
+ 1200 1204
+ 1199 1203
= 1206 920
+ 423 54
+ 409 1208
+ 199 1209
+ 419 1
+ 409 1211
+ 199 1212
+ 1210 1213
= 1214 928
+ 51 1210
+ 51 1213
+ 1216 1217
= 1218 932
imp 1215 1219
imp 786 1220
+ 443 54
+ 423 1222
+ 409 1223
+ 439 1
+ 423 1225
+ 409 1226
+ 1224 1227
= 1228 8
+ 51 1224
+ 51 1227
+ 1230 1231
= 1232 798
imp 1229 1233
imp 786 1234
all 1235
+ 462 54
+ 443 1237
+ 423 1238
+ 458 1
+ 443 1240
+ 423 1241
+ 1239 1242
= 1243 8
+ 51 1239
+ 51 1242
+ 1245 1246
= 1247 217
imp 1244 1248
imp 803 1249
all 1250
all 1251
+ 964 54
+ 462 1253
+ 443 1254
+ 1255 96
= 1256 8
+ 51 1255
+ 1258 484
= 1259 217
imp 1257 1260
imp 803 1261
all 1262
all 1263
all 1264
spec 827 1199 828
spec 1265 1203 1266
spec 1252 1 1267
spec 1236 920 1268
spec 1221 0 1269
mp 786 1270 834
+ 1198 1202
= 1272 919
+ 1209 1212
= 1274 927
+ 51 1209
+ 51 1212
+ 1276 1277
= 1278 989
imp 1275 1279
imp 786 1280
+ 1223 1226
= 1282 8
+ 51 1223
+ 51 1226
+ 1284 1285
= 1286 798
imp 1283 1287
imp 786 1288
all 1289
+ 1238 1241
= 1291 8
+ 51 1238
+ 51 1241
+ 1293 1294
= 1295 217
imp 1292 1296
imp 803 1297
all 1298
all 1299
+ 1254 96
= 1301 8
+ 51 1254
+ 1303 484
= 1304 217
imp 1302 1305
imp 803 1306
all 1307
all 1308
all 1309
spec 827 1198 828
spec 1310 1202 1311
spec 1300 1 1312
spec 1290 919 1313
spec 1281 8 1314
mp 786 1315 834
+ 1197 1201
= 1317 405
+ 1208 1211
= 1319 420
+ 51 1208
+ 51 1211
+ 1321 1322
= 1323 1034
imp 1320 1324
imp 786 1325
+ 1222 1225
= 1327 8
+ 51 1222
+ 51 1225
+ 1329 1330
= 1331 798
imp 1328 1332
imp 786 1333
all 1334
+ 1237 1240
= 1336 8
+ 51 1237
+ 51 1240
+ 1338 1339
= 1340 217
imp 1337 1341
imp 803 1342
all 1343
all 1344
+ 1253 96
= 1346 8
+ 51 1253
+ 1348 484
= 1349 217
imp 1347 1350
imp 803 1351
all 1352
all 1353
all 1354
spec 827 1197 828
spec 1355 1201 1356
spec 1345 1 1357
spec 1335 405 1358
spec 1326 20 1359
mp 786 1360 834
+ 51 54
+ 55 1
+ 1362 1363
= 1364 642
imp 418 1365
imp 524 1366
= 1364 452
imp 872 1368
imp 524 1369
all 1370
= 1364 217
imp 872 1372
imp 543 1373
all 1374
all 1375
+ 1362 557
= 1377 217
imp 660 1378
imp 543 1379
all 1380
all 1381
all 1382
spec 573 54 586
spec 1383 1 1384
spec 1376 54 1385
spec 1371 54 1386
spec 1367 96 1387
mp 524 1388 592
mp 418 1389 519
mp 1318 1361 1390
mp 1273 1316 1391
mp 1207 1271 1392
= 96 1204
= 54 1200
+ 404 1210
= 54 1396
= 111 0
+ 1396 0
= 1195 1399
imp 1398 1400
imp 1397 1401
= 54 8
= 207 0
= 501 11
imp 1404 1405
imp 1403 1406
all 1407
+ 54 20
= 1409 11
imp 187 1410
imp 1403 1411
all 1412
all 1413
spec 194 54 261
spec 1414 96 1415
spec 1408 1200 1416
spec 1402 1204 1417
= 54 1199
= 54 0
+ 404 0
= 54 1421
imp 1420 1422
spec 204 0 261
spec 203 54 1424
spec 1423 1199 1425
= 54 1198
= 54 200
imp 1420 1428
+ 409 0
= 8 1430
imp 88 1431
all 1432
spec 204 8 261
spec 1433 54 1434
spec 1429 1198 1435
= 54 1197
= 54 1430
imp 1420 1438
+ 423 0
= 8 1440
imp 88 1441
all 1442
spec 204 20 261
spec 1443 54 1444
spec 1439 1197 1445
= 54 54
= 54 1440
imp 1420 1448
+ 443 0
= 8 1450
imp 88 1451
all 1452
spec 204 96 261
spec 1453 54 1454
spec 1449 54 1455
refl 54
law 1457
mp 1447 1456 1458
mp 1437 1446 1459
mp 1427 1436 1460
mp 1419 1426 1461
mp 1395 1418 1462
+ 404 1213
= 0 1464
= 1464 0
spec 6 96 261
+ 1 1203
+ 1 1213
= 1469 5
= 1213 0
+ 1 1202
+ 1 1212
= 1473 5
= 1212 0
+ 1 1201
+ 1 1211
= 1477 5
= 1211 0
+ 96 1
add0 96
law 1481
= 1211 2
spec 56 96 261
refl 1201
law 1485
subst 1483 395 96 1484 1486
subst 1479 1480 96 1482 1487
refl 1476
law 1489
subst 1478 1201 96 1488 1490
+ 0 1211
= 1212 1492
spec 52 20 261
refl 1202
law 1495
subst 1493 199 1 1494 1496
subst 1475 1476 1088 1491 1497
subst 1475 1088 96 1467 1498
refl 1472
law 1500
subst 1474 1202 96 1499 1501
+ 0 1212
= 1213 1503
refl 1203
law 1505
subst 1504 404 1 1176 1506
subst 1471 1472 1088 1502 1507
subst 1471 1088 96 1467 1508
refl 1468
law 1510
subst 1470 1203 96 1509 1511
+ 0 1213
= 1464 1513
refl 1204
law 1515
subst 1514 51 1 1187 1516
subst 1466 1468 1088 1512 1517
subst 1466 1088 96 1467 1518
subst 1465 1204 96 1519 1516
mp 1394 1463 1520
subst 1196 1205 921 1393 1521
spec 197 96 261
subst 1111 659 921 1522 1523
mp 1107 1194 1524
subst 915 922 725 1106 1525
mp 892 914 1526
+ 393 735
= 0 1528
= 1528 0
add0 0
law 1531
+ 0 728
+ 8 735
= 1534 11
= 735 0
+ 1 727
+ 1 734
= 1538 5
= 734 0
+ 1 726
+ 1 733
= 1542 5
refl 1541
law 1544
subst 1543 726 1 1159 1545
= 734 1163
refl 727
law 1548
subst 1547 199 1 1494 1549
subst 1540 1541 785 1546 1550
subst 1540 785 1 1153 1551
refl 1537
law 1553
subst 1539 727 1 1552 1554
+ 0 734
= 735 1556
refl 728
law 1558
subst 1557 404 1 1176 1559
subst 1536 1537 785 1555 1560
subst 1536 785 1 1153 1561
refl 1533
law 1563
subst 1535 728 1 1562 1564
+ 0 735
= 1528 1566
spec 56 0 261
refl 729
law 1569
subst 1567 55 0 1568 1570
subst 1530 1533 2 1565 1571
subst 1530 2 0 1532 1572
subst 1529 729 0 1573 1570
mp 891 1527 1574
subst 724 730 408 890 1575
mp 697 723 1576
+ 54 9
+ 54 130
= 1579 0
+ 393 1198
+ 51 1581
+ 1200 1582
+ 1199 1581
= 1584 412
+ 394 1209
+ 1210 1586
= 1587 426
+ 51 1586
+ 1216 1589
= 1590 433
imp 1588 1591
imp 786 1592
+ 395 1223
+ 1224 1594
= 1595 8
+ 51 1594
+ 1230 1597
= 1598 798
imp 1596 1599
imp 786 1600
all 1601
+ 419 1238
+ 1239 1603
= 1604 8
+ 51 1603
+ 1245 1606
= 1607 217
imp 1605 1608
imp 803 1609
all 1610
all 1611
spec 1265 1581 1266
spec 1612 1 1613
spec 1602 412 1614
spec 1593 0 1615
mp 786 1616 834
+ 1198 1198
= 1618 411
+ 1209 1209
= 1620 425
+ 55 1209
+ 1276 1622
= 1623 528
imp 1621 1624
imp 524 1625
+ 1223 1223
= 1627 8
+ 55 1223
+ 1284 1629
= 1630 452
imp 1628 1631
imp 524 1632
all 1633
+ 1238 1238
= 1635 8
+ 55 1238
+ 1293 1637
= 1638 217
imp 1636 1639
imp 543 1640
all 1641
all 1642
+ 1303 557
= 1644 217
imp 1302 1645
imp 543 1646
all 1647
all 1648
all 1649
spec 573 1198 586
spec 1650 1198 1651
spec 1643 54 1652
spec 1634 411 1653
spec 1626 8 1654
mp 524 1655 592
+ 1197 1197
= 1657 410
+ 1208 1208
= 1659 424
+ 1321 1321
= 1661 599
imp 1660 1662
imp 786 1663
+ 1222 1222
= 1665 8
+ 1329 1329
= 1667 798
imp 1666 1668
imp 786 1669
all 1670
+ 1237 1237
= 1672 8
+ 1338 1338
= 1674 217
imp 1673 1675
imp 803 1676
all 1677
all 1678
spec 1355 1197 1356
spec 1679 1 1680
spec 1671 410 1681
spec 1664 20 1682
mp 786 1683 834
+ 54 54
= 1685 396
+ 1362 1362
= 1687 643
imp 1686 1688
imp 786 1689
= 1685 8
= 1687 798
imp 1691 1692
imp 786 1693
all 1694
= 1687 217
imp 1691 1696
imp 803 1697
all 1698
all 1699
+ 1362 484
= 1701 217
imp 660 1702
imp 803 1703
all 1704
all 1705
all 1706
spec 827 54 828
spec 1707 54 1708
spec 1700 1 1709
spec 1695 396 1710
spec 1690 96 1711
mp 786 1712 834
= 1685 0
s 417
= 1715 147
refl 1715
law 1717
subst 1716 417 54 519 1718
addS 54 1
law 1720
subst 1714 1715 396 1719 1721
mp 1686 1713 1722
mp 1658 1684 1723
mp 1619 1656 1724
mp 1585 1617 1725
= 9 1582
= 130 0
= 1579 1399
imp 1728 1729
imp 1397 1730
= 241 0
+ 54 241
= 1733 11
imp 1732 1734
imp 1403 1735
all 1736
spec 1414 9 1415
spec 1737 1200 1738
spec 1731 1582 1739
mp 1395 1740 1462
+ 54 8
= 1409 0
+ 393 727
+ 51 1744
+ 1200 1745
+ 1199 1744
= 1747 1581
+ 394 734
+ 1210 1749
= 1750 1586
+ 51 1749
+ 1216 1752
= 1753 1589
imp 1751 1754
imp 786 1755
+ 395 745
+ 1224 1757
= 1758 8
+ 51 1757
+ 1230 1760
= 1761 798
imp 1759 1762
imp 786 1763
all 1764
+ 419 757
+ 1239 1766
= 1767 8
+ 51 1766
+ 1245 1769
= 1770 217
imp 1768 1771
imp 803 1772
all 1773
all 1774
spec 1265 1744 1266
spec 1775 1 1776
spec 1765 1581 1777
spec 1756 0 1778
mp 786 1779 834
+ 1198 727
= 1781 1198
+ 1209 734
= 1783 1209
+ 55 734
+ 1276 1785
= 1786 1622
imp 1784 1787
imp 524 1788
+ 1223 745
= 1790 8
+ 55 745
+ 1284 1792
= 1793 452
imp 1791 1794
imp 524 1795
all 1796
+ 1238 757
= 1798 8
+ 55 757
+ 1293 1800
= 1801 217
imp 1799 1802
imp 543 1803
all 1804
all 1805
spec 1650 727 1651
spec 1806 54 1807
spec 1797 1198 1808
spec 1789 8 1809
mp 524 1810 592
+ 1197 726
= 1812 1197
+ 1208 733
= 1814 1208
+ 1321 840
= 1816 1321
imp 1815 1817
imp 786 1818
+ 1222 744
= 1820 8
+ 1329 847
= 1822 798
imp 1821 1823
imp 786 1824
all 1825
+ 1237 756
= 1827 8
+ 1338 855
= 1829 217
imp 1828 1830
imp 803 1831
all 1832
all 1833
spec 1355 726 1356
spec 1834 1 1835
spec 1826 1197 1836
spec 1819 20 1837
mp 786 1838 834
+ 1362 867
= 1840 1362
imp 418 1841
imp 786 1842
= 1840 798
imp 872 1844
imp 786 1845
all 1846
= 1840 217
imp 872 1848
imp 803 1849
all 1850
all 1851
spec 1707 1 1708
spec 1852 1 1853
spec 1847 54 1854
spec 1843 96 1855
mp 786 1856 834
mp 418 1857 519
mp 1813 1839 1858
mp 1782 1811 1859
mp 1748 1780 1860
= 8 1745
= 1409 1399
imp 187 1863
imp 1397 1864
= 96 0
= 659 11
imp 1866 1867
imp 1403 1868
all 1869
spec 1414 8 1415
spec 1870 1200 1871
spec 1865 1745 1872
mp 1395 1873 1462
+ 404 1749
= 0 1875
= 1875 0
+ 1 8
spec 6 8 261
+ 1 1744
+ 1 1749
= 1881 5
= 1749 0
+ 8 1
add0 8
law 1885
+ 8 727
+ 20 734
= 1888 28
refl 1887
law 1890
subst 1889 727 1 1552 1891
= 1749 1556
spec 56 8 261
refl 1744
law 1895
subst 1893 393 8 1894 1896
subst 1883 1887 1884 1892 1897
subst 1883 1884 8 1886 1898
refl 1880
law 1900
subst 1882 1744 8 1899 1901
+ 0 1749
= 1875 1903
refl 1745
law 1905
subst 1904 51 1 1187 1906
subst 1877 1880 1878 1902 1907
subst 1877 1878 8 1879 1908
subst 1876 1745 8 1909 1906
mp 1862 1874 1910
subst 1743 1746 1582 1861 1911
spec 197 8 261
subst 1728 1742 1582 1912 1913
mp 1727 1741 1914
subst 1580 1583 413 1726 1915
spec 197 9 261
subst 700 1578 413 1916 1917
mp 696 1577 1918
subst 403 414 401 695 1919
refl 383
law 1921
subst 402 383 401 1920 1922
+ 51 728
+ 401 1924
+ 400 728
= 1926 400
+ 430 735
= 1928 430
+ 51 735
+ 435 1930
= 1931 435
imp 1929 1932
imp 418 1933
+ 439 397
+ 419 1935
+ 395 1936
+ 1937 746
= 1938 8
+ 55 1937
+ 51 746
+ 1940 1941
= 1942 452
imp 1939 1943
imp 418 1944
all 1945
+ 458 397
+ 439 1947
+ 419 1948
+ 1949 758
= 1950 8
+ 55 1949
+ 51 758
+ 1952 1953
= 1954 217
imp 1951 1955
imp 457 1956
all 1957
all 1958
+ 477 397
+ 458 1960
+ 439 1961
+ 1962 96
= 1963 8
+ 55 1962
+ 1965 484
= 1966 217
imp 1964 1967
imp 457 1968
all 1969
all 1970
all 1971
spec 500 400 513
spec 1972 728 1973
spec 1959 54 1974
spec 1946 400 1975
spec 1934 0 1976
mp 418 1977 519
+ 399 727
= 1979 399
+ 429 734
= 1981 429
+ 530 789
= 1983 530
imp 1982 1984
imp 418 1985
+ 1936 745
= 1987 8
+ 55 1936
+ 1989 796
= 1990 452
imp 1988 1991
imp 418 1992
all 1993
+ 1948 757
= 1995 8
+ 55 1948
+ 1997 806
= 1998 217
imp 1996 1999
imp 457 2000
all 2001
all 2002
+ 1961 96
= 2004 8
+ 55 1961
+ 2006 484
= 2007 217
imp 2005 2008
imp 457 2009
all 2010
all 2011
all 2012
spec 500 399 513
spec 2013 727 2014
spec 2003 54 2015
spec 1994 399 2016
spec 1986 8 2017
mp 418 2018 519
+ 398 726
= 2020 398
+ 428 733
= 2022 428
+ 601 840
= 2024 601
imp 2023 2025
imp 418 2026
+ 1935 744
= 2028 8
+ 55 1935
+ 2030 847
= 2031 452
imp 2029 2032
imp 418 2033
all 2034
+ 1947 756
= 2036 8
+ 55 1947
+ 2038 855
= 2039 217
imp 2037 2040
imp 457 2041
all 2042
all 2043
+ 1960 96
= 2045 8
+ 55 1960
+ 2047 484
= 2048 217
imp 2046 2049
imp 457 2050
all 2051
all 2052
all 2053
spec 500 398 513
spec 2054 726 2055
spec 2044 54 2056
spec 2035 398 2057
spec 2027 20 2058
mp 418 2059 519
+ 397 1
= 2061 397
+ 645 867
= 2063 645
imp 2062 2064
imp 418 2065
= 2061 8
= 2063 452
imp 2067 2068
imp 418 2069
all 2070
= 2063 217
imp 2067 2072
imp 457 2073
all 2074
all 2075
+ 397 96
= 2077 8
+ 645 484
= 2079 217
imp 2078 2080
imp 457 2081
all 2082
all 2083
all 2084
spec 500 397 513
spec 2085 1 2086
spec 2076 54 2087
spec 2071 397 2088
spec 2066 96 2089
mp 418 2090 519
spec 3 397 261
mp 2062 2091 2092
mp 2021 2060 2093
mp 1980 2019 2094
mp 1927 1978 2095
= 1 1924
= 384 401
+ 393 430
= 319 2099
= 1 0
+ 2099 0
= 391 2102
imp 2101 2103
imp 2100 2104
= 344 8
+ 344 1
= 2107 11
imp 2101 2108
imp 2106 2109
all 2110
= 367 8
+ 367 20
= 2113 11
imp 187 2114
imp 2112 2115
all 2116
all 2117
spec 194 384 261
spec 2118 1 2119
spec 2111 401 2120
spec 2105 1924 2121
= 319 0
+ 54 327
+ 54 318
= 2125 0
+ 395 396
+ 394 2127
+ 393 2128
+ 55 2129
+ 1200 2130
+ 1199 2129
= 2132 400
+ 419 396
+ 395 2134
+ 394 2135
+ 1210 2136
= 2137 430
+ 55 2136
+ 1216 2139
= 2140 435
imp 2138 2141
imp 524 2142
+ 439 396
+ 419 2144
+ 395 2145
+ 1224 2146
= 2147 8
+ 55 2146
+ 1230 2149
= 2150 452
imp 2148 2151
imp 524 2152
all 2153
+ 458 396
+ 439 2155
+ 419 2156
+ 1239 2157
= 2158 8
+ 55 2157
+ 1245 2160
= 2161 217
imp 2159 2162
imp 543 2163
all 2164
all 2165
+ 1258 557
= 2167 217
imp 1257 2168
imp 543 2169
all 2170
all 2171
all 2172
spec 573 1199 586
spec 2173 2129 2174
spec 2166 54 2175
spec 2154 400 2176
spec 2143 0 2177
mp 524 2178 592
+ 1198 2128
= 2180 399
+ 1209 2135
= 2182 429
+ 55 2135
+ 1276 2184
= 2185 530
imp 2183 2186
imp 524 2187
+ 1223 2145
= 2189 8
+ 55 2145
+ 1284 2191
= 2192 452
imp 2190 2193
imp 524 2194
all 2195
+ 1238 2156
= 2197 8
+ 55 2156
+ 1293 2199
= 2200 217
imp 2198 2201
imp 543 2202
all 2203
all 2204
spec 1650 2128 1651
spec 2205 54 2206
spec 2196 399 2207
spec 2188 8 2208
mp 524 2209 592
+ 1197 2127
= 2211 398
+ 1208 2134
= 2213 428
+ 55 2134
+ 1321 2215
= 2216 601
imp 2214 2217
imp 524 2218
+ 1222 2144
= 2220 8
+ 55 2144
+ 1329 2222
= 2223 452
imp 2221 2224
imp 524 2225
all 2226
+ 1237 2155
= 2228 8
+ 55 2155
+ 1338 2230
= 2231 217
imp 2229 2232
imp 543 2233
all 2234
all 2235
+ 1348 557
= 2237 217
imp 1347 2238
imp 543 2239
all 2240
all 2241
all 2242
spec 573 1197 586
spec 2243 2127 2244
spec 2236 54 2245
spec 2227 398 2246
spec 2219 20 2247
mp 524 2248 592
+ 55 396
+ 1362 2250
= 2251 645
imp 641 2252
imp 524 2253
= 2251 452
imp 649 2255
imp 524 2256
all 2257
= 2251 217
imp 649 2259
imp 543 2260
all 2261
all 2262
spec 1383 396 1384
spec 2263 54 2264
spec 2258 397 2265
spec 2254 96 2266
mp 524 2267 592
mp 641 2268 691
mp 2212 2249 2269
mp 2181 2210 2270
mp 2133 2179 2271
= 327 2130
= 318 0
= 2125 1399
imp 2274 2275
imp 1397 2276
= 343 0
+ 54 343
= 2279 11
imp 2278 2280
imp 1403 2281
all 2282
spec 1414 327 1415
spec 2283 1200 2284
spec 2277 2130 2285
mp 1395 2286 1462
+ 51 2129
+ 2288 729
+ 2129 728
= 2290 2129
+ 2136 735
= 2292 2136
+ 51 2136
+ 2294 739
= 2295 2139
imp 2293 2296
imp 524 2297
+ 2146 746
= 2299 8
+ 51 2146
+ 2301 750
= 2302 452
imp 2300 2303
imp 524 2304
all 2305
+ 2157 758
= 2307 8
+ 51 2157
+ 2309 762
= 2310 217
imp 2308 2311
imp 543 2312
all 2313
all 2314
+ 477 396
+ 458 2316
+ 439 2317
+ 2318 96
= 2319 8
+ 51 2318
+ 2321 557
= 2322 217
imp 2320 2323
imp 543 2324
all 2325
all 2326
all 2327
spec 573 2129 586
spec 2328 728 2329
spec 2315 54 2330
spec 2306 2129 2331
spec 2298 0 2332
mp 524 2333 592
+ 2128 727
= 2335 2128
+ 2135 734
= 2337 2135
+ 2184 789
= 2339 2184
imp 2338 2340
imp 418 2341
+ 2145 745
= 2343 8
+ 2191 796
= 2345 452
imp 2344 2346
imp 418 2347
all 2348
+ 2156 757
= 2350 8
+ 2199 806
= 2352 217
imp 2351 2353
imp 457 2354
all 2355
all 2356
+ 2317 96
= 2358 8
+ 55 2317
+ 2360 484
= 2361 217
imp 2359 2362
imp 457 2363
all 2364
all 2365
all 2366
spec 500 2128 513
spec 2367 727 2368
spec 2357 54 2369
spec 2349 2128 2370
spec 2342 8 2371
mp 418 2372 519
+ 2127 726
= 2374 2127
+ 2134 733
= 2376 2134
+ 2215 840
= 2378 2215
imp 2377 2379
imp 418 2380
+ 2144 744
= 2382 8
+ 2222 847
= 2384 452
imp 2383 2385
imp 418 2386
all 2387
+ 2155 756
= 2389 8
+ 2230 855
= 2391 217
imp 2390 2392
imp 457 2393
all 2394
all 2395
+ 2316 96
= 2397 8
+ 55 2316
+ 2399 484
= 2400 217
imp 2398 2401
imp 457 2402
all 2403
all 2404
all 2405
spec 500 2127 513
spec 2406 726 2407
spec 2396 54 2408
spec 2388 2127 2409
spec 2381 20 2410
mp 418 2411 519
= 677 396
+ 2250 867
= 2414 2250
imp 2413 2415
imp 418 2416
= 677 8
= 2414 452
imp 2418 2419
imp 418 2420
all 2421
= 2414 217
imp 2418 2423
imp 457 2424
all 2425
all 2426
+ 396 96
= 2428 8
+ 2250 484
= 2430 217
imp 2429 2431
imp 457 2432
all 2433
all 2434
all 2435
spec 500 396 513
spec 2436 1 2437
spec 2427 54 2438
spec 2422 396 2439
spec 2417 96 2440
mp 418 2441 519
mp 2413 2442 680
mp 2375 2412 2443
mp 2336 2373 2444
mp 2291 2334 2445
= 326 2288
+ 404 2136
= 317 2448
+ 2448 0
= 318 2450
imp 88 2451
imp 2449 2452
= 342 8
= 343 11
imp 187 2455
imp 2454 2456
all 2457
= 365 8
+ 365 20
= 2460 11
imp 187 2461
imp 2459 2462
all 2463
all 2464
spec 194 326 261
spec 2465 0 2466
spec 2458 2288 2467
spec 2453 729 2468
= 317 0
+ 393 919
+ 51 2471
+ 394 1197
+ 404 2473
+ 51 2474
+ 2472 2475
+ 2471 2474
= 2477 2129
+ 394 927
+ 395 1208
+ 199 2480
+ 2479 2481
= 2482 2136
+ 51 2479
+ 51 2481
+ 2484 2485
= 2486 2294
imp 2483 2487
imp 786 2488
+ 395 939
+ 419 1222
+ 409 2491
+ 2490 2492
= 2493 8
+ 51 2490
+ 51 2492
+ 2495 2496
= 2497 798
imp 2494 2498
imp 786 2499
all 2500
+ 419 952
+ 439 1237
+ 423 2503
+ 2502 2504
= 2505 8
+ 51 2502
+ 51 2504
+ 2507 2508
= 2509 217
imp 2506 2510
imp 803 2511
all 2512
all 2513
+ 462 478
+ 439 2515
+ 2516 96
= 2517 8
+ 51 2516
+ 2519 484
= 2520 217
imp 2518 2521
imp 803 2522
all 2523
all 2524
all 2525
spec 827 2471 828
spec 2526 2474 2527
spec 2514 1 2528
spec 2501 2129 2529
spec 2489 0 2530
mp 786 2531 834
+ 919 2473
= 2533 2128
+ 927 2480
= 2535 2135
+ 55 927
+ 51 2480
+ 2537 2538
= 2539 2184
imp 2536 2540
imp 418 2541
+ 939 2491
= 2543 8
+ 55 939
+ 51 2491
+ 2545 2546
= 2547 452
imp 2544 2548
imp 418 2549
all 2550
+ 952 2503
= 2552 8
+ 55 952
+ 51 2503
+ 2554 2555
= 2556 217
imp 2553 2557
imp 457 2558
all 2559
all 2560
+ 2515 96
= 2562 8
+ 55 2515
+ 2564 484
= 2565 217
imp 2563 2566
imp 457 2567
all 2568
all 2569
all 2570
spec 500 919 513
spec 2571 2473 2572
spec 2561 54 2573
spec 2551 2128 2574
spec 2542 8 2575
mp 418 2576 519
+ 405 1197
= 2578 2127
+ 420 1208
= 2580 2134
+ 55 1208
+ 1034 2582
= 2583 2215
imp 2581 2584
imp 524 2585
+ 440 1222
= 2587 8
+ 55 1222
+ 1042 2589
= 2590 452
imp 2588 2591
imp 524 2592
all 2593
+ 459 1237
= 2595 8
+ 55 1237
+ 1051 2597
= 2598 217
imp 2596 2599
imp 543 2600
all 2601
all 2602
+ 51 478
+ 2604 557
= 2605 217
imp 625 2606
imp 543 2607
all 2608
all 2609
all 2610
spec 573 405 586
spec 2611 1197 2612
spec 2603 54 2613
spec 2594 2127 2614
spec 2586 20 2615
mp 524 2616 592
+ 642 1362
= 2618 2250
imp 1686 2619
imp 418 2620
= 2618 452
imp 1691 2622
imp 418 2623
all 2624
= 2618 217
imp 1691 2626
imp 457 2627
all 2628
all 2629
spec 667 54 668
spec 2630 54 2631
spec 2625 396 2632
spec 2621 96 2633
mp 418 2634 519
mp 1686 2635 1722
mp 2579 2617 2636
mp 2534 2577 2637
mp 2478 2532 2638
= 130 2475
= 325 2472
+ 404 2479
= 316 2642
+ 2642 0
= 317 2644
imp 1732 2645
imp 2643 2646
= 341 8
= 342 11
imp 1111 2649
imp 2648 2650
all 2651
= 364 8
+ 364 20
= 2654 11
imp 187 2655
imp 2653 2656
all 2657
all 2658
spec 194 325 261
spec 2659 130 2660
spec 2652 2472 2661
spec 2647 2475 2662
= 316 0
+ 921 1745
+ 920 1744
= 2666 2471
+ 928 1749
= 2668 2479
+ 932 1752
= 2670 2484
imp 2669 2671
imp 786 2672
+ 940 1757
= 2674 8
+ 944 1760
= 2676 798
imp 2675 2677
imp 786 2678
all 2679
+ 953 1766
= 2681 8
+ 957 1769
= 2683 217
imp 2682 2684
imp 803 2685
all 2686
all 2687
+ 443 2515
+ 2689 96
= 2690 8
+ 51 2689
+ 2692 484
= 2693 217
imp 2691 2694
imp 803 2695
all 2696
all 2697
all 2698
spec 827 920 828
spec 2699 1744 2700
spec 2688 1 2701
spec 2680 2471 2702
spec 2673 0 2703
mp 786 2704 834
+ 919 727
= 2706 919
+ 927 734
= 2708 927
+ 989 1785
= 2710 2537
imp 2709 2711
imp 524 2712
+ 939 745
= 2714 8
+ 997 1792
= 2716 452
imp 2715 2717
imp 524 2718
all 2719
+ 952 757
= 2721 8
+ 1006 1800
= 2723 217
imp 2722 2724
imp 543 2725
all 2726
all 2727
+ 51 2515
+ 2729 557
= 2730 217
imp 2563 2731
imp 543 2732
all 2733
all 2734
all 2735
spec 573 919 586
spec 2736 727 2737
spec 2728 54 2738
spec 2720 919 2739
spec 2713 8 2740
mp 524 2741 592
+ 1034 840
= 2743 1034
imp 839 2744
imp 786 2745
+ 1042 847
= 2747 798
imp 846 2748
imp 786 2749
all 2750
+ 1051 855
= 2752 217
imp 854 2753
imp 803 2754
all 2755
all 2756
+ 2604 484
= 2758 217
imp 625 2759
imp 803 2760
all 2761
all 2762
all 2763
spec 827 405 828
spec 2764 726 2765
spec 2757 1 2766
spec 2751 405 2767
spec 2746 20 2768
mp 786 2769 834
mp 837 2770 887
mp 2707 2742 2771
mp 2667 2705 2772
+ 404 928
= 228 2774
+ 2774 0
= 316 2776
imp 187 2777
imp 2775 2778
= 245 8
= 341 11
imp 1866 2781
imp 2780 2782
all 2783
= 276 8
+ 276 20
= 2786 11
imp 187 2787
imp 2785 2788
all 2789
all 2790
spec 194 241 261
spec 2791 8 2792
spec 2784 921 2793
spec 2779 1745 2794
mp 1107 2795 1524
mp 1862 2796 1910
subst 2664 2665 2472 2773 2797
mp 2641 2663 2798
= 659 0
+ 1200 918
+ 1199 917
= 2802 2474
+ 1210 926
= 2804 2481
+ 1216 931
= 2806 2485
imp 2805 2807
imp 786 2808
+ 1224 938
= 2810 8
+ 1230 943
= 2812 798
imp 2811 2813
imp 786 2814
all 2815
+ 1239 951
= 2817 8
+ 1245 956
= 2819 217
imp 2818 2820
imp 803 2821
all 2822
all 2823
spec 1265 917 1266
spec 2824 1 2825
spec 2816 2474 2826
spec 2809 0 2827
mp 786 2828 834
+ 1198 916
= 2830 2473
+ 1209 925
= 2832 2480
+ 1276 988
= 2834 2538
imp 2833 2835
imp 786 2836
+ 1223 937
= 2838 8
+ 1284 996
= 2840 798
imp 2839 2841
imp 786 2842
all 2843
+ 1238 950
= 2845 8
+ 1293 1005
= 2847 217
imp 2846 2848
imp 803 2849
all 2850
all 2851
spec 1310 916 1311
spec 2852 1 2853
spec 2844 2473 2854
spec 2837 8 2855
mp 786 2856 834
+ 1321 1033
= 2858 2582
imp 1815 2859
imp 524 2860
+ 1329 1041
= 2862 452
imp 1821 2863
imp 524 2864
all 2865
+ 1338 1050
= 2867 217
imp 1828 2868
imp 543 2869
all 2870
all 2871
spec 2243 726 2244
spec 2872 54 2873
spec 2866 1197 2874
spec 2861 20 2875
mp 524 2876 592
mp 1813 2877 1858
mp 2831 2857 2878
mp 2803 2829 2879
= 659 1399
imp 1866 2881
imp 1397 2882
= 1195 11
imp 1398 2884
imp 1403 2885
all 2886
spec 1414 20 1415
spec 2887 1200 2888
spec 2883 918 2889
mp 1395 2890 1462
mp 1108 2891 1193
subst 2800 2801 2475 2880 2892
spec 197 20 261
subst 1732 1409 2475 2893 2894
mp 2640 2799 2895
subst 2470 2476 2288 2639 2896
mp 2447 2469 2897
mp 891 2898 1574
subst 2274 2289 2130 2446 2899
mp 2273 2287 2900
subst 2126 2131 401 2272 2901
spec 197 327 261
subst 2123 2124 401 2902 2903
mp 2098 2122 2904
= 1 728
= 1 1421
imp 2101 2907
spec 203 1 1424
spec 2908 728 2909
= 1 727
= 1 200
imp 2101 2912
spec 1433 1 1434
spec 2913 727 2914
= 1 726
= 1 1430
imp 2101 2917
spec 1443 1 1444
spec 2918 726 2919
= 1 1
= 1 1440
imp 2101 2922
spec 1453 1 1454
spec 2923 1 2924
refl 1
law 2926
mp 2921 2925 2927
mp 2916 2920 2928
mp 2911 2915 2929
mp 2906 2910 2930
mp 2097 2905 2931
subst 392 1925 401 2096 2932
subst 392 401 383 1923 2933
mp 389 390 2934
intro 2935
mp 340 387 2936
+ 330 0
= 2938 317
imp 2939 83
all 2940
imp 2941 83
+ 347 0
= 2943 342
imp 2944 83
all 2945
imp 2946 83
+ 342 8
= 353 2948
imp 2949 83
all 2950
imp 2951 83
imp 307 2952
imp 2947 2953
+ 712 0
= 2955 365
imp 2956 83
all 2957
imp 2958 83
+ 714 0
+ 365 8
= 2960 2961
imp 2962 83
all 2963
imp 2964 83
imp 92 2965
imp 2959 2966
all 2967
s 476
+ 206 2969
+ 2970 111
+ 2971 0
= 2972 96
imp 2973 83
all 2974
imp 2975 83
+ 2971 20
+ 2977 0
= 2978 119
imp 2979 83
all 2980
imp 2981 83
imp 92 2982
imp 2976 2983
all 2984
all 2985
spec 128 381 261
spec 2986 326 2987
spec 2968 382 2988
spec 2954 0 2989
+ 329 0
= 2991 316
imp 2992 83
all 2993
imp 2994 83
+ 346 0
= 2996 341
imp 2997 83
all 2998
imp 2999 83
+ 341 8
= 2943 3001
imp 3002 83
all 3003
imp 3004 83
imp 92 3005
imp 3000 3006
+ 711 0
= 3008 364
imp 3009 83
all 3010
imp 3011 83
+ 905 0
+ 364 8
= 3013 3014
imp 3015 83
all 3016
imp 3017 83
imp 92 3018
imp 3012 3019
all 3020
+ 2970 0
= 3022 96
imp 3023 83
all 3024
imp 3025 83
+ 2970 20
+ 3027 0
= 3028 119
imp 3029 83
all 3030
imp 3031 83
imp 92 3032
imp 3026 3033
all 3034
all 3035
spec 128 380 261
spec 3036 325 3037
spec 3021 0 3038
spec 3007 130 3039
= 229 20
imp 3041 83
all 3042
imp 3043 83
= 97 228
imp 3045 83
all 3046
imp 3047 83
= 112 245
imp 3049 83
all 3050
imp 3051 83
= 252 8
imp 3053 83
all 3054
imp 3055 83
+ 245 8
= 2996 3057
imp 3058 83
all 3059
imp 3060 83
imp 3056 3061
imp 3052 3062
= 236 276
imp 3064 83
all 3065
imp 3066 83
+ 1123 0
+ 276 8
= 3068 3069
imp 3070 83
all 3071
imp 3072 83
imp 92 3073
imp 3067 3074
all 3075
+ 206 0
= 3077 96
imp 3078 83
all 3079
imp 3080 83
+ 206 20
+ 3082 0
= 3083 119
imp 3084 83
all 3085
imp 3086 83
imp 92 3087
imp 3081 3088
all 3089
all 3090
spec 128 20 261
spec 3091 241 3092
spec 3076 241 3093
spec 3063 8 3094
= 112 8
imp 3096 83
all 3097
imp 3098 83
imp 1866 3099
spec 94 20 261
spec 3100 241 3101
mp 262 3102 261
mp 3048 3095 3103
= 241 8
imp 1111 3056
spec 94 241 261
spec 3106 8 3107
refl 8
law 3109
subst 250 8 241 261 3110
mp 3105 3108 3111
mp 3044 3104 3112
mp 2995 3040 3113
spec 94 0 261
spec 93 130 3115
mp 257 3116 261
mp 312 3114 3117
mp 2942 2990 3118
mp 300 3119 261
mp 336 2937 3120
mp 324 328 3121
intro 3122
mp 301 315 3123
mp 292 294 3124
= 10 130
imp 3126 83
all 3127
imp 3128 83
imp 3129 83
spec 184 0 261
spec 183 9 3131
+ 330 130
s 3133
+ 3134 0
= 3135 3133
imp 3136 83
all 3137
imp 3138 83
+ 381 9
spec 143 3140 261
+ 317 9
+ 3142 0
= 3143 3133
imp 3144 83
all 3145
imp 3146 83
= 3135 3142
imp 3148 83
all 3149
imp 3150 83
+ 347 241
s 3152
+ 3153 0
+ 342 130
= 3154 3155
imp 3156 83
all 3157
imp 3158 83
+ 3155 0
= 3160 8
imp 3161 83
all 3162
imp 3163 83
= 3154 8
imp 3165 83
all 3166
imp 3167 83
imp 3164 3168
imp 3159 3169
+ 712 228
s 3171
+ 3172 0
= 3173 20
imp 3174 83
all 3175
imp 3176 83
= 3173 8
imp 3178 83
all 3179
imp 3180 83
imp 92 3181
imp 3177 3182
all 3183
+ 326 147
s 3140
spec 109 3186 261
spec 3184 3185 3187
spec 3170 3140 3188
+ 3186 1
= 3190 3185
spec 3149 1 261
+ 3134 1
= 3193 0
= 0 3142
= 3142 0
+ 55 1199
+ 2288 3197
+ 2129 1199
= 3199 400
+ 2136 1210
= 3201 430
+ 55 1210
+ 2294 3203
= 3204 435
imp 3202 3205
imp 524 3206
+ 2146 1224
= 3208 8
+ 55 1224
+ 2301 3210
= 3211 452
imp 3209 3212
imp 524 3213
all 3214
+ 2157 1239
= 3216 8
+ 55 1239
+ 2309 3218
= 3219 217
imp 3217 3220
imp 543 3221
all 3222
all 3223
spec 2328 1199 2329
spec 3224 54 3225
spec 3215 400 3226
spec 3207 0 3227
mp 524 3228 592
+ 2128 1198
= 3230 399
+ 2135 1209
= 3232 429
+ 2184 1276
= 3234 530
imp 3233 3235
imp 418 3236
+ 2145 1223
= 3238 8
+ 2191 1284
= 3240 452
imp 3239 3241
imp 418 3242
all 3243
+ 2156 1238
= 3245 8
+ 2199 1293
= 3247 217
imp 3246 3248
imp 457 3249
all 3250
all 3251
spec 2367 1198 2368
spec 3252 54 3253
spec 3244 399 3254
spec 3237 8 3255
mp 418 3256 519
+ 2127 1197
= 3258 398
+ 2134 1208
= 3260 428
+ 2215 1321
= 3262 601
imp 3261 3263
imp 418 3264
+ 2144 1222
= 3266 8
+ 2222 1329
= 3268 452
imp 3267 3269
imp 418 3270
all 3271
+ 2155 1237
= 3273 8
+ 2230 1338
= 3275 217
imp 3274 3276
imp 457 3277
all 3278
all 3279
spec 2406 1197 2407
spec 3280 54 3281
spec 3272 398 3282
spec 3265 20 3283
mp 418 3284 519
= 675 397
+ 2250 1362
= 3287 645
imp 3286 3288
imp 418 3289
= 675 8
= 3287 452
imp 3291 3292
imp 418 3293
all 3294
= 3287 217
imp 3291 3296
imp 457 3297
all 3298
all 3299
spec 2436 54 2437
spec 3300 54 3301
spec 3295 397 3302
spec 3290 96 3303
mp 418 3304 519
mp 3286 3305 686
mp 3259 3285 3306
mp 3231 3257 3307
mp 3200 3229 3308
= 147 3197
= 9 0
= 3142 2450
imp 3311 3312
imp 2449 3313
= 3155 11
imp 1728 3315
imp 2454 3316
all 3317
spec 2465 147 2466
spec 3318 2288 3319
spec 3314 3197 3320
mp 2447 3321 2897
= 1742 0
+ 1200 729
+ 1199 728
= 3325 1199
+ 1210 735
= 3327 1210
+ 1216 739
= 3329 3203
imp 3328 3330
imp 524 3331
+ 1224 746
= 3333 8
+ 1230 750
= 3335 452
imp 3334 3336
imp 524 3337
all 3338
+ 1239 758
= 3340 8
+ 1245 762
= 3342 217
imp 3341 3343
imp 543 3344
all 3345
all 3346
spec 2173 728 2174
spec 3347 54 3348
spec 3339 1199 3349
spec 3332 0 3350
mp 524 3351 592
+ 1276 789
= 3353 1276
imp 1784 3354
imp 786 3355
+ 1284 796
= 3357 798
imp 1791 3358
imp 786 3359
all 3360
+ 1293 806
= 3362 217
imp 1799 3363
imp 803 3364
all 3365
all 3366
spec 1310 727 1311
spec 3367 1 3368
spec 3361 1198 3369
spec 3356 8 3370
mp 786 3371 834
mp 1782 3372 1859
mp 3326 3352 3373
= 1742 1399
imp 88 3375
imp 1397 3376
spec 1414 0 1415
spec 1413 1200 3378
spec 3377 729 3379
mp 1395 3380 1462
mp 891 3381 1574
subst 3323 3324 3197 3374 3382
spec 197 0 261
subst 3311 196 3197 3383 3384
mp 3310 3322 3385
subst 3196 3198 401 3309 3386
refl 3185
law 3388
subst 3195 3185 401 3387 3389
= 3186 401
= 3134 2099
= 3193 2102
imp 2101 3393
imp 3392 3394
= 3153 8
+ 3153 1
= 3397 11
imp 2101 3398
imp 3396 3399
all 3400
= 3172 8
+ 3172 20
= 3403 11
imp 187 3404
imp 3402 3405
all 3406
all 3407
spec 194 3186 261
spec 3408 1 3409
spec 3401 401 3410
spec 3395 1924 3411
= 3134 0
+ 54 3140
+ 54 3133
= 3415 0
= 3140 2130
= 3133 0
= 3415 1399
imp 3418 3419
imp 1397 3420
= 3152 0
+ 54 3152
= 3423 11
imp 3422 3424
imp 1403 3425
all 3426
spec 1414 3140 1415
spec 3427 1200 3428
spec 3421 2130 3429
mp 1395 3430 1462
+ 408 1582
+ 407 1581
= 3433 2129
+ 422 1586
= 3435 2136
+ 432 1589
= 3437 2139
imp 3436 3438
imp 418 3439
+ 442 1594
= 3441 8
+ 449 1597
= 3443 452
imp 3442 3444
imp 418 3445
all 3446
+ 461 1603
= 3448 8
+ 468 1606
= 3450 217
imp 3449 3451
imp 457 3452
all 3453
all 3454
spec 491 1581 514
spec 3455 54 3456
spec 3447 2129 3457
spec 3440 0 3458
mp 418 3459 519
+ 406 1198
= 3461 2128
+ 421 1209
= 3463 2135
+ 527 1622
= 3465 2184
imp 3464 3466
imp 524 3467
+ 441 1223
= 3469 8
+ 536 1629
= 3471 452
imp 3470 3472
imp 524 3473
all 3474
+ 460 1238
= 3476 8
+ 546 1637
= 3478 217
imp 3477 3479
imp 543 3480
all 3481
all 3482
spec 564 1198 587
spec 3483 54 3484
spec 3475 2128 3485
spec 3468 8 3486
mp 524 3487 592
+ 598 1321
= 3489 2215
imp 2581 3490
imp 418 3491
+ 607 1329
= 3493 452
imp 2588 3494
imp 418 3495
all 3496
+ 616 1338
= 3498 217
imp 2596 3499
imp 457 3500
all 3501
all 3502
spec 633 1197 634
spec 3503 54 3504
spec 3497 2127 3505
spec 3492 20 3506
mp 418 3507 519
mp 2579 3508 2636
mp 3462 3488 3509
mp 3434 3460 3510
= 3133 701
imp 1728 3512
imp 699 3513
= 3152 11
imp 1732 3515
imp 705 3516
all 3517
spec 719 9 720
spec 3518 408 3519
spec 3514 1582 3520
mp 697 3521 1576
mp 1727 3522 1914
subst 3418 3432 2130 3511 3523
mp 3417 3431 3524
subst 3416 2131 401 2272 3525
spec 197 3140 261
subst 3413 3414 401 3526 3527
mp 3391 3412 3528
mp 2097 3529 2931
subst 3194 1925 401 2096 3530
subst 3194 401 3185 3390 3531
mp 3191 3192 3532
intro 3533
mp 3151 3189 3534
+ 317 0
= 3536 330
imp 3537 83
all 3538
imp 3539 83
+ 342 0
= 3541 347
imp 3542 83
all 3543
imp 3544 83
+ 347 8
= 3160 3546
imp 3547 83
all 3548
imp 3549 83
imp 166 3550
imp 3545 3551
+ 365 0
= 3553 712
imp 3554 83
all 3555
imp 3556 83
+ 2460 0
+ 712 8
= 3558 3559
imp 3560 83
all 3561
imp 3562 83
imp 92 3563
imp 3557 3564
all 3565
+ 2969 207
+ 3567 276
+ 3568 0
= 3569 96
imp 3570 83
all 3571
imp 3572 83
+ 3568 20
+ 3574 0
= 3575 119
imp 3576 83
all 3577
imp 3578 83
imp 92 3579
imp 3573 3580
all 3581
all 3582
spec 128 326 261
spec 3583 381 3584
spec 3566 147 3585
spec 3552 9 3586
= 244 8
imp 3588 83
all 3589
imp 3590 83
+ 316 0
= 3592 329
imp 3593 83
all 3594
imp 3595 83
+ 341 0
= 3597 346
imp 3598 83
all 3599
imp 3600 83
= 229 8
imp 3602 83
all 3603
imp 3604 83
+ 346 8
= 3541 3606
imp 3607 83
all 3608
imp 3609 83
imp 3605 3610
imp 3601 3611
+ 364 0
= 3613 711
imp 3614 83
all 3615
imp 3616 83
+ 2654 0
+ 711 8
= 3618 3619
imp 3620 83
all 3621
imp 3622 83
imp 92 3623
imp 3617 3624
all 3625
+ 3567 0
= 3627 96
imp 3628 83
all 3629
imp 3630 83
+ 3567 20
+ 3632 0
= 3633 119
imp 3634 83
all 3635
imp 3636 83
imp 92 3637
imp 3631 3638
all 3639
all 3640
spec 128 325 261
spec 3641 380 3642
spec 3626 130 3643
spec 3612 0 3644
= 28 228
imp 3646 83
all 3647
imp 3648 83
= 229 96
imp 3650 83
all 3651
imp 3652 83
= 252 111
imp 3654 83
all 3655
imp 3656 83
+ 111 8
= 3597 3658
imp 3659 83
all 3660
imp 3661 83
imp 105 3662
imp 3657 3663
+ 276 0
= 3665 207
imp 3666 83
all 3667
imp 3668 83
+ 2786 0
+ 207 8
= 3670 3671
imp 3672 83
all 3673
imp 3674 83
imp 92 3675
imp 3669 3676
all 3677
+ 2969 0
= 3679 96
imp 3680 83
all 3681
imp 3682 83
+ 2969 20
+ 3684 0
= 3685 119
imp 3686 83
all 3687
imp 3688 83
imp 92 3689
imp 3683 3690
all 3691
all 3692
spec 128 241 261
spec 3693 20 3694
spec 3678 8 3695
spec 3664 241 3696
= 241 20
spec 3106 20 3107
= 0 96
refl 20
law 3701
subst 3700 20 241 261 3702
mp 3698 3699 3703
mp 3653 3697 3704
imp 187 105
spec 94 8 261
spec 3706 241 3707
mp 242 3708 261
mp 3649 3705 3709
mp 3596 3645 3710
imp 1732 3605
spec 94 130 261
spec 3712 0 3713
= 0 8
refl 0
law 3716
subst 3715 0 130 261 3717
mp 1728 3714 3718
mp 3591 3711 3719
mp 3540 3587 3720
mp 3129 3721 261
mp 3147 3535 3722
mp 3139 3141 3723
intro 3724
mp 3130 3132 3725
mp 166 3125 3726
intro 3727
intro 3728
intro 3729
gen 3730
gen 3731
gen 3732
gen 3733
spec 288 96 3734
spec 283 20 3735
spec 275 8 3736
spec 268 0 3737
mp 262 3738 261
mp 242 3739 261
mp 257 3740 261
intro 3741
= 3077 207
imp 3743 83
all 3744
imp 3745 83
= 3665 8
imp 3747 83
all 3748
imp 3749 83
imp 3746 3750
imp 271 3751
+ 476 0
= 3753 20
imp 3754 83
all 3755
imp 3756 83
= 3679 8
imp 3758 83
all 3759
imp 3760 83
imp 3757 3761
imp 260 3762
all 3763
imp 101 3591
imp 260 3765
all 3766
all 3767
= 10 241
imp 3769 83
all 3770
imp 3771 83
imp 3772 83
spec 183 130 3131
+ 8 20
+ 3775 241
s 3776
+ 3777 0
= 3778 3776
imp 3779 83
all 3780
imp 3781 83
+ 16 130
spec 143 3783 261
+ 130 96
+ 3785 9
+ 3786 0
= 3787 3776
imp 3788 83
all 3789
imp 3790 83
= 3778 3786
imp 3792 83
all 3793
imp 3794 83
+ 20 96
+ 3796 228
s 3797
+ 3798 0
+ 241 111
+ 3800 130
= 3799 3801
imp 3802 83
all 3803
imp 3804 83
+ 3801 0
= 3806 8
imp 3807 83
all 3808
imp 3809 83
= 3799 8
imp 3811 83
all 3812
imp 3813 83
imp 3810 3814
imp 3805 3815
+ 96 111
+ 3817 245
s 3818
+ 3819 0
= 3820 20
imp 3821 83
all 3822
imp 3823 83
= 3820 8
imp 3825 83
all 3826
imp 3827 83
imp 92 3828
imp 3824 3829
all 3830
+ 9 20
+ 3832 147
s 3783
spec 109 3834 261
spec 3831 3833 3835
spec 3816 3783 3836
+ 3834 1
= 3838 3833
spec 3793 1 261
+ 3777 1
= 3841 0
+ 394 396
+ 393 3843
+ 55 3844
= 0 3786
= 3786 0
+ 394 54
+ 393 3848
+ 51 3849
+ 199 54
+ 404 3851
+ 55 3852
+ 3850 3853
+ 3849 3852
= 3855 3844
+ 51 406
+ 55 1198
+ 3857 3858
+ 55 2128
= 3859 3860
imp 3462 3861
imp 524 3862
= 3463 8
= 3465 452
imp 3864 3865
imp 524 3866
all 3867
= 3471 217
imp 3470 3869
imp 543 3870
all 3871
all 3872
+ 460 96
= 3874 8
+ 546 557
= 3876 217
imp 3875 3877
imp 543 3878
all 3879
all 3880
all 3881
spec 573 3849 586
spec 3882 3852 3883
spec 3873 54 3884
spec 3868 3844 3885
spec 3863 0 3886
mp 524 3887 592
+ 3848 3851
= 3889 3843
+ 55 405
+ 51 1197
+ 3891 3892
+ 55 2127
= 3893 3894
imp 2579 3895
imp 418 3896
= 2580 8
= 3489 452
imp 3898 3899
imp 418 3900
all 3901
= 3493 217
imp 2588 3903
imp 457 3904
all 3905
all 3906
+ 459 96
= 3908 8
+ 616 484
= 3910 217
imp 3909 3911
imp 457 3912
all 3913
all 3914
all 3915
spec 500 3848 513
spec 3916 3851 3917
spec 3907 54 3918
spec 3902 3843 3919
spec 3897 8 3920
mp 418 3921 519
spec 2621 20 2633
mp 418 3923 519
mp 1686 3924 1722
mp 3890 3922 3925
mp 3856 3888 3926
= 147 3853
= 3832 3850
= 3785 407
+ 407 0
= 3786 3931
imp 3311 3932
imp 3930 3933
= 3800 8
= 3801 11
imp 1728 3936
imp 3935 3937
all 3938
+ 228 207
= 3940 8
+ 3940 20
= 3942 11
imp 187 3943
imp 3941 3944
all 3945
all 3946
spec 194 3832 261
spec 3947 147 3948
spec 3939 3850 3949
spec 3934 3853 3950
= 3785 0
+ 393 3851
+ 51 3953
+ 394 1
+ 404 3955
+ 51 3956
+ 3954 3957
+ 3953 3956
= 3959 3849
+ 2473 1202
= 3961 406
+ 51 2473
+ 51 1202
+ 3963 3964
= 3965 3857
imp 3962 3966
imp 786 3967
+ 2480 1212
= 3969 8
+ 2538 1277
= 3971 798
imp 3970 3972
imp 786 3973
all 3974
+ 2491 1226
= 3976 8
+ 2546 1285
= 3978 217
imp 3977 3979
imp 803 3980
all 3981
all 3982
+ 2503 96
= 3984 8
+ 2555 484
= 3986 217
imp 3985 3987
imp 803 3988
all 3989
all 3990
all 3991
spec 827 3953 828
spec 3992 3956 3993
spec 3983 1 3994
spec 3975 3849 3995
spec 3968 0 3996
mp 786 3997 834
+ 3851 3955
= 3999 3848
+ 55 1197
+ 51 1201
+ 4001 4002
= 4003 3891
imp 1318 4004
imp 418 4005
= 1319 8
+ 2582 1322
= 4008 452
imp 4007 4009
imp 418 4010
all 4011
+ 2589 1330
= 4013 217
imp 1328 4014
imp 457 4015
all 4016
all 4017
+ 1237 96
= 4019 8
+ 2597 484
= 4021 217
imp 4020 4022
imp 457 4023
all 4024
all 4025
all 4026
spec 500 3851 513
spec 4027 3955 4028
spec 4018 54 4029
spec 4012 3848 4030
spec 4006 8 4031
mp 418 4032 519
spec 1367 20 1387
mp 524 4034 592
mp 418 4035 519
mp 4000 4033 4036
mp 3960 3998 4037
= 20 3957
= 9 3954
= 130 2474
+ 2474 0
= 3785 4042
imp 1866 4043
imp 4041 4044
= 3800 11
imp 1398 4046
imp 3105 4047
all 4048
= 228 8
= 316 11
imp 187 4051
imp 4050 4052
all 4053
all 4054
spec 194 9 261
spec 4055 20 4056
spec 4049 3954 4057
spec 4045 3957 4058
+ 51 3852
+ 199 1
+ 393 4061
+ 51 4062
+ 4060 4063
+ 3852 4062
= 4065 3953
+ 51 1198
+ 51 916
+ 4067 4068
= 4069 3963
imp 2831 4070
imp 786 4071
= 2832 8
= 2834 798
imp 4073 4074
imp 786 4075
all 4076
= 2840 217
imp 2839 4078
imp 803 4079
all 4080
all 4081
+ 1238 96
= 4083 8
+ 1293 484
= 4085 217
imp 4084 4086
imp 803 4087
all 4088
all 4089
all 4090
spec 827 3852 828
spec 4091 4062 4092
spec 4082 1 4093
spec 4077 3953 4094
spec 4072 0 4095
mp 786 4096 834
+ 3851 4061
= 4098 3851
+ 55 726
+ 3892 4100
= 4101 4001
imp 1813 4102
imp 524 4103
= 1814 8
= 2858 452
imp 4105 4106
imp 524 4107
all 4108
= 2862 217
imp 1821 4110
imp 543 4111
all 4112
all 4113
+ 1338 557
= 4115 217
imp 4020 4116
imp 543 4117
all 4118
all 4119
all 4120
spec 573 3851 586
spec 4121 4061 4122
spec 4114 54 4123
spec 4109 3851 4124
spec 4104 8 4125
mp 524 4126 592
spec 1843 20 1855
mp 786 4128 834
mp 418 4129 519
mp 4099 4127 4130
mp 4066 4097 4131
= 8 4063
= 54 4060
+ 1199 0
= 1409 4135
imp 187 4136
imp 1419 4137
spec 1870 4060 1871
spec 4138 4063 4139
= 54 3852
spec 1423 3852 1425
= 54 3851
spec 1429 3851 1435
spec 1439 54 1445
mp 1447 4145 1458
mp 4143 4144 4146
mp 4141 4142 4147
mp 4134 4140 4148
= 0 917
= 917 0
+ 1 4062
= 1141 5
= 916 0
+ 8 4061
= 1148 28
= 726 0
= 726 2
refl 4061
law 4159
subst 4158 199 1 1494 4160
subst 4157 785 1 1153 4161
refl 4155
law 4163
subst 4156 4061 1 4162 4164
+ 0 726
= 916 4166
refl 4062
law 4168
subst 4167 393 8 1894 4169
subst 4154 4155 1884 4165 4170
subst 4154 1884 8 1886 4171
refl 4152
law 4173
subst 4153 4062 8 4172 4174
+ 0 916
= 917 4176
refl 4063
law 4178
subst 4177 51 1 1187 4179
subst 4151 4152 1878 4175 4180
subst 4151 1878 8 1879 4181
subst 4150 4063 8 4182 4179
mp 4133 4149 4183
subst 1743 4064 3954 4132 4184
subst 1728 1742 3954 4185 1913
mp 4040 4059 4186
= 0 1203
= 1203 0
+ 1 3956
= 1472 5
= 1202 0
+ 1 3955
= 1476 5
= 1201 0
= 1201 2
refl 3955
law 4197
subst 4196 394 20 1165 4198
subst 4195 1145 20 1147 4199
refl 4193
law 4201
subst 4194 3955 20 4200 4202
+ 0 1201
= 1202 4204
refl 3956
law 4206
subst 4205 404 1 1176 4207
subst 4192 4193 1135 4203 4208
subst 4192 1135 20 1136 4209
refl 4190
law 4211
subst 4191 3956 20 4210 4212
+ 0 1202
= 1203 4214
refl 3957
law 4216
subst 4215 51 1 1187 4217
subst 4189 4190 1135 4213 4218
subst 4189 1135 20 1136 4219
subst 4188 3957 20 4220 4217
mp 4039 4187 4221
subst 3952 3958 3850 4038 4222
mp 3929 3951 4223
+ 404 4061
+ 55 4225
+ 4060 4226
+ 3852 4225
= 4228 3852
+ 55 727
+ 4067 4230
= 4231 3858
imp 1782 4232
imp 524 4233
= 1783 8
= 1786 452
imp 4235 4236
imp 524 4237
all 4238
= 1793 217
imp 1791 4240
imp 543 4241
all 4242
all 4243
+ 1293 557
= 4245 217
imp 4084 4246
imp 543 4247
all 4248
all 4249
all 4250
spec 573 3852 586
spec 4251 4225 4252
spec 4244 54 4253
spec 4239 3852 4254
spec 4234 0 4255
mp 524 4256 592
+ 51 726
+ 3892 4258
= 4259 3892
imp 1813 4260
imp 786 4261
= 1816 798
imp 4105 4263
imp 786 4264
all 4265
= 1822 217
imp 1821 4267
imp 803 4268
all 4269
all 4270
+ 1338 484
= 4272 217
imp 4020 4273
imp 803 4274
all 4275
all 4276
all 4277
spec 827 3851 828
spec 4278 4061 4279
spec 4271 1 4280
spec 4266 3851 4281
spec 4262 8 4282
mp 786 4283 834
mp 4099 4284 4130
mp 4229 4257 4285
= 0 4226
= 1742 4135
imp 88 4288
imp 1419 4289
spec 1413 4060 3378
spec 4290 4226 4291
mp 4134 4292 4148
= 0 1744
= 1744 0
+ 0 4225
= 1887 11
= 727 0
+ 1 4061
= 1541 5
refl 4299
law 4301
subst 4300 4061 1 4162 4302
= 727 4166
refl 4225
law 4305
subst 4304 404 1 1176 4306
subst 4298 4299 785 4303 4307
subst 4298 785 1 1153 4308
refl 4296
law 4310
subst 4297 4225 1 4309 4311
+ 0 727
= 1744 4313
refl 4226
law 4315
subst 4314 55 0 1568 4316
subst 4295 4296 2 4312 4317
subst 4295 2 0 1532 4318
subst 4294 4226 0 4319 4316
mp 4287 4293 4320
subst 3323 4227 3853 4286 4321
subst 3311 196 3853 4322 3384
mp 3928 4224 4323
subst 3847 3854 3845 3927 4324
refl 3833
law 4326
subst 3846 3833 3845 4325 4327
+ 51 4225
+ 3845 4329
+ 3844 4225
= 4331 3844
+ 51 727
+ 3860 4333
= 4334 3860
imp 2336 4335
imp 418 4336
= 2337 8
= 2339 452
imp 4338 4339
imp 418 4340
all 4341
= 2345 217
imp 2344 4343
imp 457 4344
all 4345
all 4346
+ 2156 96
= 4348 8
+ 2199 484
= 4350 217
imp 4349 4351
imp 457 4352
all 4353
all 4354
all 4355
spec 500 3844 513
spec 4356 4225 4357
spec 4347 54 4358
spec 4342 3844 4359
spec 4337 0 4360
mp 418 4361 519
+ 3843 4061
= 4363 3843
+ 3894 4258
= 4365 3894
imp 2375 4366
imp 418 4367
= 2376 8
= 2378 452
imp 4369 4370
imp 418 4371
all 4372
= 2384 217
imp 2383 4374
imp 457 4375
all 4376
all 4377
+ 2155 96
= 4379 8
+ 2230 484
= 4381 217
imp 4380 4382
imp 457 4383
all 4384
all 4385
all 4386
spec 500 3843 513
spec 4387 4061 4388
spec 4378 54 4389
spec 4373 3843 4390
spec 4368 8 4391
mp 418 4392 519
spec 2417 20 2440
mp 418 4394 519
mp 2413 4395 680
mp 4364 4393 4396
mp 4332 4362 4397
= 1 4329
= 3834 3845
= 3777 2129
+ 2129 0
= 3841 4402
imp 2101 4403
imp 4401 4404
= 3798 8
+ 3798 1
= 4407 11
imp 2101 4408
imp 4406 4409
all 4410
= 3819 8
+ 3819 20
= 4413 11
imp 187 4414
imp 4412 4415
all 4416
all 4417
spec 194 3834 261
spec 4418 1 4419
spec 4411 3845 4420
spec 4405 4329 4421
= 3777 0
+ 54 3783
+ 54 3776
= 4425 0
+ 55 3849
+ 4060 4427
+ 3852 3849
= 4429 3844
+ 1198 406
= 4431 2128
+ 55 406
+ 4067 4433
= 4434 3860
imp 4432 4435
imp 524 4436
+ 1209 421
= 4438 8
+ 55 421
+ 1276 4440
= 4441 452
imp 4439 4442
imp 524 4443
all 4444
+ 1223 441
= 4446 8
+ 55 441
+ 1284 4448
= 4449 217
imp 4447 4450
imp 543 4451
all 4452
all 4453
spec 4251 3849 4252
spec 4454 54 4455
spec 4445 3844 4456
spec 4437 0 4457
mp 524 4458 592
+ 3851 3848
= 4460 3843
+ 1197 405
= 4462 2127
+ 3892 3891
= 4464 3894
imp 4463 4465
imp 524 4466
+ 1208 420
= 4468 8
+ 1321 598
= 4470 452
imp 4469 4471
imp 524 4472
all 4473
+ 1222 440
= 4475 8
+ 1329 607
= 4477 217
imp 4476 4478
imp 543 4479
all 4480
all 4481
spec 4121 3848 4122
spec 4482 54 4483
spec 4474 3843 4484
spec 4467 8 4485
mp 524 4486 592
+ 1362 642
= 4488 2250
imp 1686 4489
imp 524 4490
= 4488 452
imp 1691 4492
imp 524 4493
all 4494
= 4488 217
imp 1691 4496
imp 543 4497
all 4498
all 4499
spec 1383 54 1384
spec 4500 54 4501
spec 4495 396 4502
spec 4491 20 4503
mp 524 4504 592
mp 1686 4505 1722
mp 4461 4487 4506
mp 4430 4459 4507
= 3783 4427
= 3776 0
= 4425 4135
imp 4510 4511
imp 1419 4512
= 3797 0
+ 54 3797
= 4515 11
imp 4514 4516
imp 1403 4517
all 4518
spec 1414 3783 1415
spec 4519 4060 4520
spec 4513 4427 4521
mp 4134 4522 4148
+ 55 4062
+ 404 3848
+ 51 4525
+ 4524 4526
+ 4062 4525
= 4528 3849
+ 55 916
+ 51 919
+ 4530 4531
= 4532 4433
imp 985 4533
imp 418 4534
= 986 8
+ 55 925
+ 4537 989
= 4538 452
imp 4536 4539
imp 418 4540
all 4541
+ 55 937
+ 4543 997
= 4544 217
imp 995 4545
imp 457 4546
all 4547
all 4548
+ 950 96
= 4550 8
+ 55 950
+ 4552 484
= 4553 217
imp 4551 4554
imp 457 4555
all 4556
all 4557
all 4558
spec 500 4062 513
spec 4559 4525 4560
spec 4549 54 4561
spec 4542 3849 4562
spec 4535 0 4563
mp 418 4564 519
+ 4061 3848
= 4566 3848
+ 51 405
+ 4100 4568
= 4569 3891
imp 1030 4570
imp 418 4571
= 1031 8
= 1035 452
imp 4573 4574
imp 418 4575
all 4576
= 1043 217
imp 1040 4578
imp 457 4579
all 4580
all 4581
+ 756 96
= 4583 8
+ 1050 484
= 4585 217
imp 4584 4586
imp 457 4587
all 4588
all 4589
all 4590
spec 500 4061 513
spec 4591 3848 4592
spec 4582 54 4593
spec 4577 3848 4594
spec 4572 8 4595
mp 418 4596 519
spec 1077 20 1100
mp 524 4598 592
mp 524 4599 592
mp 4567 4597 4600
mp 4529 4565 4601
= 130 4526
= 16 4524
+ 393 916
= 3775 4605
+ 4605 0
= 3776 4607
imp 1732 4608
imp 4606 4609
= 3796 8
= 3797 11
imp 1111 4612
imp 4611 4613
all 4614
= 3817 8
+ 3817 20
= 4617 11
imp 187 4618
imp 4616 4619
all 4620
all 4621
spec 194 16 261
spec 4622 130 4623
spec 4615 4524 4624
spec 4610 4526 4625
= 3775 0
+ 4226 4063
+ 4225 4062
= 4629 4062
+ 727 916
= 4631 916
+ 4230 4068
= 4633 4530
imp 4632 4634
imp 418 4635
+ 734 925
= 4637 8
+ 1785 988
= 4639 452
imp 4638 4640
imp 418 4641
all 4642
+ 745 937
= 4644 8
+ 1792 996
= 4646 217
imp 4645 4647
imp 457 4648
all 4649
all 4650
+ 757 96
= 4652 8
+ 1800 484
= 4654 217
imp 4653 4655
imp 457 4656
all 4657
all 4658
all 4659
spec 500 4225 513
spec 4660 4062 4661
spec 4651 54 4662
spec 4643 4062 4663
spec 4636 0 4664
mp 418 4665 519
+ 4061 4061
= 4667 4061
+ 726 726
= 4669 726
+ 4258 4100
= 4671 4100
imp 4670 4672
imp 524 4673
+ 733 733
= 4675 8
+ 840 1033
= 4677 452
imp 4676 4678
imp 524 4679
all 4680
+ 744 744
= 4682 8
+ 847 1041
= 4684 217
imp 4683 4685
imp 543 4686
all 4687
all 4688
+ 855 557
= 4690 217
imp 4584 4691
imp 543 4692
all 4693
all 4694
all 4695
spec 573 4061 586
spec 4696 4061 4697
spec 4689 54 4698
spec 4681 4061 4699
spec 4674 8 4700
mp 524 4701 592
+ 867 867
= 4703 867
imp 786 4704
imp 786 4705
= 785 8
= 4703 798
imp 4707 4708
imp 786 4709
all 4710
= 4703 217
imp 4707 4712
imp 803 4713
all 4714
all 4715
+ 867 484
= 4717 217
imp 1089 4718
imp 803 4719
all 4720
all 4721
all 4722
spec 827 1 828
spec 4723 1 4724
spec 4716 1 4725
spec 4711 1 4726
spec 4706 20 4727
mp 786 4728 834
mp 786 4729 834
mp 4668 4702 4730
mp 4630 4666 4731
= 8 1744
+ 1744 0
= 3775 4734
imp 187 4735
imp 4733 4736
= 3796 11
imp 1866 4738
imp 40 4739
all 4740
spec 194 0 261
spec 193 8 4742
spec 4741 4226 4743
spec 4737 4063 4744
mp 4287 4745 4320
mp 4133 4746 4183
subst 4627 4628 4524 4732 4747
mp 4604 4626 4748
+ 4060 3957
+ 3852 3956
= 4751 4525
+ 4067 3964
= 4753 4531
imp 1273 4754
imp 786 4755
= 1274 8
= 1278 798
imp 4757 4758
imp 786 4759
all 4760
= 1286 217
imp 1283 4762
imp 803 4763
all 4764
all 4765
spec 4091 3956 4092
spec 4766 1 4767
spec 4761 4525 4768
spec 4756 0 4769
mp 786 4770 834
+ 3892 4002
= 4772 4568
imp 1318 4773
imp 786 4774
= 1323 798
imp 4007 4776
imp 786 4777
all 4778
= 1331 217
imp 1328 4780
imp 803 4781
all 4782
all 4783
spec 4278 3955 4279
spec 4784 1 4785
spec 4779 3848 4786
spec 4775 8 4787
mp 786 4788 834
mp 4000 4789 4036
mp 4752 4771 4790
= 659 4135
imp 1866 4792
imp 1419 4793
spec 2887 4060 2888
spec 4794 3957 4795
mp 4134 4796 4148
mp 4039 4797 4221
subst 2800 4750 4526 4791 4798
subst 1732 1409 4526 4799 2894
mp 4603 4749 4800
subst 4510 4527 4427 4602 4801
mp 4509 4523 4802
subst 4426 4428 3845 4508 4803
spec 197 3783 261
subst 4423 4424 3845 4804 4805
mp 4400 4422 4806
= 1 4225
spec 2908 4225 2909
= 1 4061
spec 2913 4061 2914
spec 2918 1 2919
mp 2921 4812 2927
mp 4810 4811 4813
mp 4808 4809 4814
mp 4399 4807 4815
subst 3842 4330 3845 4398 4816
subst 3842 3845 3833 4328 4817
mp 3839 3840 4818
intro 4819
mp 3795 3837 4820
+ 3785 0
= 4822 3775
imp 4823 83
all 4824
imp 4825 83
+ 3800 0
= 4827 3796
imp 4828 83
all 4829
imp 4830 83
+ 3796 8
= 3806 4832
imp 4833 83
all 4834
imp 4835 83
imp 166 4836
imp 4831 4837
+ 3940 0
= 4839 3817
imp 4840 83
all 4841
imp 4842 83
+ 3942 0
+ 3817 8
= 4844 4845
imp 4846 83
all 4847
imp 4848 83
imp 92 4849
imp 4843 4850
all 4851
+ 245 206
+ 4853 0
= 4854 96
imp 4855 83
all 4856
imp 4857 83
+ 4853 20
+ 4859 0
= 4860 119
imp 4861 83
all 4862
imp 4863 83
imp 92 4864
imp 4858 4865
all 4866
all 4867
spec 128 3832 261
spec 4868 16 4869
spec 4852 147 4870
spec 4838 130 4871
= 244 20
imp 4873 83
all 4874
imp 4875 83
= 4827 21
imp 4877 83
all 4878
imp 4879 83
imp 3099 4880
imp 4876 4881
= 3592 119
imp 4883 83
all 4884
imp 4885 83
imp 92 4886
imp 3653 4887
all 4888
+ 245 20
+ 4890 0
= 4891 119
imp 4892 83
all 4893
imp 4894 83
imp 92 4895
imp 256 4896
all 4897
all 4898
spec 128 9 261
spec 4899 0 4900
spec 4889 20 4901
spec 4882 8 4902
imp 1728 3591
spec 94 9 261
spec 4904 0 4905
subst 3715 0 9 261 3717
mp 3311 4906 4907
mp 166 4903 4908
mp 101 4909 261
mp 4826 4872 4910
mp 3772 4911 261
mp 3791 4821 4912
mp 3782 3784 4913
intro 4914
mp 3773 3774 4915
intro 4916
intro 4917
gen 4918
gen 4919
gen 4920
spec 3768 111 4921
spec 3764 96 4922
spec 3752 20 4923
mp 262 4924 261
mp 240 4925 261
mp 256 261 4926
mp 257 3742 4927
intro 4928
mp 240 261 261
mp 242 4929 4930
intro 4931
imp 3056 83
= 11 207
imp 4934 83
all 4935
imp 4936 83
imp 4933 4937
spec 184 96 261
spec 4938 111 4939
mp 259 4940 261
mp 240 4932 4941
mp 260 261 4942
intro 4943
= 20 111
imp 3700 257
imp 4945 4946
imp 263 4947
= 8 207
= 0 111
imp 4950 260
imp 4949 4951
imp 269 4952
all 4953
= 8 206
imp 250 260
imp 4955 4956
imp 277 4957
all 4958
all 4959
imp 234 4956
imp 262 4961
all 4962
all 4963
all 4964
+ 316 96
+ 4966 8
s 4967
+ 4968 0
= 4969 4967
imp 4970 83
all 4971
imp 4972 83
+ 325 20
+ 4974 0
spec 143 4975 261
+ 4845 295
+ 4977 0
= 4978 4967
imp 4979 83
all 4980
imp 4981 83
= 4969 4977
imp 4983 83
all 4984
imp 4985 83
+ 341 111
+ 4987 20
s 4988
+ 4989 0
+ 111 207
+ 4991 20
+ 4992 302
= 4990 4993
imp 4994 83
all 4995
imp 4996 83
+ 4993 0
= 4998 8
imp 4999 83
all 5000
imp 5001 83
= 4990 8
imp 5003 83
all 5004
imp 5005 83
imp 5002 5006
imp 4997 5007
+ 364 207
+ 5009 96
s 5010
+ 5011 0
= 5012 20
imp 5013 83
all 5014
imp 5015 83
= 5012 8
imp 5017 83
all 5018
imp 5019 83
imp 92 5020
imp 5016 5021
all 5022
+ 3796 0
+ 5024 382
s 4975
spec 109 5026 261
spec 5023 5025 5027
spec 5008 4975 5028
+ 5026 1
= 5030 5025
spec 4984 1 261
+ 4968 1
= 5033 0
= 0 4977
= 4977 0
+ 394 1201
+ 404 5037
+ 55 5038
+ 5039 413
+ 5038 412
= 5041 2129
+ 395 1211
+ 199 5043
+ 5044 426
= 5045 2136
+ 55 5044
+ 5047 433
= 5048 2139
imp 5046 5049
imp 418 5050
+ 419 1225
+ 409 5052
+ 5053 446
= 5054 8
+ 55 5053
+ 5056 450
= 5057 452
imp 5055 5058
imp 418 5059
all 5060
+ 439 1240
+ 423 5062
+ 5063 465
= 5064 8
+ 55 5063
+ 5066 469
= 5067 217
imp 5065 5068
imp 457 5069
all 5070
all 5071
+ 477 1
+ 458 5073
+ 443 5074
+ 5075 96
= 5076 8
+ 55 5075
+ 5078 484
= 5079 217
imp 5077 5080
imp 457 5081
all 5082
all 5083
all 5084
spec 500 5038 513
spec 5085 412 5086
spec 5072 54 5087
spec 5061 2129 5088
spec 5051 0 5089
mp 418 5090 519
+ 5037 411
= 5092 2128
+ 5043 425
= 5094 2135
+ 51 5043
+ 5096 528
= 5097 2184
imp 5095 5098
imp 524 5099
+ 5052 445
= 5101 8
+ 51 5052
+ 5103 537
= 5104 452
imp 5102 5105
imp 524 5106
all 5107
+ 5062 464
= 5109 8
+ 51 5062
+ 5111 547
= 5112 217
imp 5110 5113
imp 543 5114
all 5115
all 5116
+ 5074 96
= 5118 8
+ 51 5074
+ 5120 557
= 5121 217
imp 5119 5122
imp 543 5123
all 5124
all 5125
all 5126
spec 573 5037 586
spec 5127 411 5128
spec 5117 54 5129
spec 5108 2128 5130
spec 5100 8 5131
mp 524 5132 592
+ 1201 410
= 5134 2127
+ 1211 424
= 5136 2134
+ 55 1211
+ 5138 599
= 5139 2215
imp 5137 5140
imp 418 5141
+ 1225 444
= 5143 8
+ 55 1225
+ 5145 608
= 5146 452
imp 5144 5147
imp 418 5148
all 5149
+ 1240 463
= 5151 8
+ 55 1240
+ 5153 617
= 5154 217
imp 5152 5155
imp 457 5156
all 5157
all 5158
+ 5073 96
= 5160 8
+ 55 5073
+ 5162 484
= 5163 217
imp 5161 5164
imp 457 5165
all 5166
all 5167
all 5168
spec 500 1201 513
spec 5169 410 5170
spec 5159 54 5171
spec 5150 2127 5172
spec 5142 20 5173
mp 418 5174 519
+ 1 396
= 5176 396
+ 1363 643
= 5178 2250
imp 5177 5179
imp 418 5180
= 5176 8
= 5178 452
imp 5182 5183
imp 418 5184
all 5185
= 5178 217
imp 5182 5187
imp 457 5188
all 5189
all 5190
+ 1363 484
= 5192 217
imp 1089 5193
imp 457 5194
all 5195
all 5196
all 5197
spec 500 1 513
spec 5198 396 5199
spec 5191 54 5200
spec 5186 396 5201
spec 5181 96 5202
mp 418 5203 519
spec 6 396 261
mp 5177 5204 5205
mp 5135 5175 5206
mp 5093 5133 5207
mp 5042 5091 5208
= 5024 5039
+ 393 5044
= 4845 5211
+ 5211 0
= 4977 5213
imp 700 5214
imp 5212 5215
= 4992 8
= 4993 11
imp 706 5218
imp 5217 5219
all 5220
+ 207 206
+ 5222 96
= 5223 8
+ 5223 20
= 5225 11
imp 187 5226
imp 5224 5227
all 5228
all 5229
spec 194 5024 261
spec 5230 382 5231
spec 5221 5039 5232
spec 5216 413 5233
= 4845 0
+ 51 5038
+ 5236 729
+ 5038 728
= 5238 5038
+ 5044 735
= 5240 5044
+ 51 5044
+ 5242 739
= 5243 5047
imp 5241 5244
imp 524 5245
+ 5053 746
= 5247 8
+ 51 5053
+ 5249 750
= 5250 452
imp 5248 5251
imp 524 5252
all 5253
+ 5063 758
= 5255 8
+ 51 5063
+ 5257 762
= 5258 217
imp 5256 5259
imp 543 5260
all 5261
all 5262
+ 51 5075
+ 5264 557
= 5265 217
imp 5077 5266
imp 543 5267
all 5268
all 5269
all 5270
spec 573 5038 586
spec 5271 728 5272
spec 5263 54 5273
spec 5254 5038 5274
spec 5246 0 5275
mp 524 5276 592
+ 5037 727
= 5278 5037
+ 5043 734
= 5280 5043
+ 5096 789
= 5282 5096
imp 5281 5283
imp 786 5284
+ 5052 745
= 5286 8
+ 5103 796
= 5288 798
imp 5287 5289
imp 786 5290
all 5291
+ 5062 757
= 5293 8
+ 5111 806
= 5295 217
imp 5294 5296
imp 803 5297
all 5298
all 5299
+ 5120 484
= 5301 217
imp 5119 5302
imp 803 5303
all 5304
all 5305
all 5306
spec 827 5037 828
spec 5307 727 5308
spec 5300 1 5309
spec 5292 5037 5310
spec 5285 8 5311
mp 786 5312 834
+ 1201 726
= 5314 1201
+ 1211 733
= 5316 1211
+ 5138 840
= 5318 5138
imp 5317 5319
imp 418 5320
+ 1225 744
= 5322 8
+ 5145 847
= 5324 452
imp 5323 5325
imp 418 5326
all 5327
+ 1240 756
= 5329 8
+ 5153 855
= 5331 217
imp 5330 5332
imp 457 5333
all 5334
all 5335
spec 5169 726 5170
spec 5336 54 5337
spec 5328 1201 5338
spec 5321 20 5339
mp 418 5340 519
+ 1363 867
= 5342 1363
imp 786 5343
imp 418 5344
= 5342 452
imp 4707 5346
imp 418 5347
all 5348
= 5342 217
imp 4707 5350
imp 457 5351
all 5352
all 5353
spec 5198 1 5199
spec 5354 54 5355
spec 5349 1 5356
spec 5345 96 5357
mp 418 5358 519
mp 786 5359 834
mp 5315 5341 5360
mp 5279 5313 5361
mp 5239 5277 5362
= 3796 5236
+ 404 5044
= 3817 5365
+ 5365 0
= 4845 5367
imp 88 5368
imp 5366 5369
= 4991 8
= 4992 11
imp 187 5372
imp 5371 5373
all 5374
= 5222 8
+ 5222 20
= 5377 11
imp 187 5378
imp 5376 5379
all 5380
all 5381
spec 194 3796 261
spec 5382 0 5383
spec 5375 5236 5384
spec 5370 729 5385
= 3817 0
+ 918 1204
+ 917 1203
= 5389 5038
+ 926 1213
= 5391 5044
+ 931 1217
= 5393 5242
imp 5392 5394
imp 786 5395
+ 938 1227
= 5397 8
+ 943 1231
= 5399 798
imp 5398 5400
imp 786 5401
all 5402
+ 951 1242
= 5404 8
+ 956 1246
= 5406 217
imp 5405 5407
imp 803 5408
all 5409
all 5410
spec 977 1203 978
spec 5411 1 5412
spec 5403 5038 5413
spec 5396 0 5414
mp 786 5415 834
+ 916 1202
= 5417 5037
+ 925 1212
= 5419 5043
+ 988 1277
= 5421 5096
imp 5420 5422
imp 786 5423
+ 937 1226
= 5425 8
+ 996 1285
= 5427 798
imp 5426 5428
imp 786 5429
all 5430
+ 950 1241
= 5432 8
+ 1005 1294
= 5434 217
imp 5433 5435
imp 803 5436
all 5437
all 5438
spec 1022 1202 1023
spec 5439 1 5440
spec 5431 5037 5441
spec 5424 8 5442
mp 786 5443 834
+ 726 1201
= 5445 1201
+ 733 1211
= 5447 1211
+ 1033 1322
= 5449 5138
imp 5448 5450
imp 418 5451
+ 744 1225
= 5453 8
+ 1041 1330
= 5455 452
imp 5454 5456
imp 418 5457
all 5458
+ 756 1240
= 5460 8
+ 1050 1339
= 5462 217
imp 5461 5463
imp 457 5464
all 5465
all 5466
spec 1067 1201 1068
spec 5467 54 5468
spec 5459 1201 5469
spec 5452 20 5470
mp 418 5471 519
+ 867 1363
= 5473 1363
imp 786 5474
imp 524 5475
= 5473 452
imp 4707 5477
imp 524 5478
all 5479
= 5473 217
imp 4707 5481
imp 543 5482
all 5483
all 5484
spec 1096 1 1097
spec 5485 54 5486
spec 5480 1 5487
spec 5476 96 5488
mp 524 5489 592
mp 786 5490 834
mp 5446 5472 5491
mp 5418 5444 5492
mp 5390 5416 5493
= 3817 1112
imp 1398 5495
imp 1110 5496
= 4991 11
imp 1404 5498
imp 1116 5499
all 5500
spec 1128 96 1129
spec 5501 918 5502
spec 5497 1204 5503
mp 1108 5504 1193
mp 1394 5505 1520
subst 5387 5388 5236 5494 5506
mp 5364 5386 5507
mp 891 5508 1574
subst 5235 5237 5039 5363 5509
mp 5210 5234 5510
mp 696 5511 1918
subst 5036 5040 2130 5209 5512
refl 5025
law 5514
subst 5035 5025 2130 5513 5515
+ 2130 1924
+ 2139 1930
= 5518 2139
imp 2293 5519
imp 418 5520
+ 2149 1941
= 5522 452
imp 2300 5523
imp 418 5524
all 5525
+ 2160 1953
= 5527 217
imp 2308 5528
imp 457 5529
all 5530
all 5531
+ 55 2318
+ 5533 484
= 5534 217
imp 2320 5535
imp 457 5536
all 5537
all 5538
all 5539
spec 500 2129 513
spec 5540 728 5541
spec 5532 54 5542
spec 5526 2129 5543
spec 5521 0 5544
mp 418 5545 519
mp 2291 5546 2445
= 5026 2130
+ 393 2136
= 4968 5549
+ 5549 0
= 5033 5551
imp 2101 5552
imp 5550 5553
= 4989 8
+ 4989 1
= 5556 11
imp 2101 5557
imp 5555 5558
all 5559
= 5011 8
+ 5011 20
= 5562 11
imp 187 5563
imp 5561 5564
all 5565
all 5566
spec 194 5026 261
spec 5567 1 5568
spec 5560 2130 5569
spec 5554 1924 5570
= 4968 0
+ 54 4975
+ 54 4967
= 5574 0
+ 393 406
+ 55 5576
+ 1200 5577
+ 1199 5576
= 5579 2129
+ 394 421
+ 1210 5581
= 5582 2136
+ 55 5581
+ 1216 5584
= 5585 2139
imp 5583 5586
imp 524 5587
+ 395 441
+ 1224 5589
= 5590 8
+ 55 5589
+ 1230 5592
= 5593 452
imp 5591 5594
imp 524 5595
all 5596
+ 419 460
+ 1239 5598
= 5599 8
+ 55 5598
+ 1245 5601
= 5602 217
imp 5600 5603
imp 543 5604
all 5605
all 5606
spec 2173 5576 2174
spec 5607 54 5608
spec 5597 2129 5609
spec 5588 0 5610
mp 524 5611 592
= 4438 2135
= 4441 2184
imp 5613 5614
imp 524 5615
= 4449 452
imp 4447 5617
imp 524 5618
all 5619
+ 1238 460
= 5621 8
+ 55 460
+ 1293 5623
= 5624 217
imp 5622 5625
imp 543 5626
all 5627
all 5628
spec 1650 406 1651
spec 5629 54 5630
spec 5620 2128 5631
spec 5616 8 5632
mp 524 5633 592
= 4468 2134
= 4470 2215
imp 5635 5636
imp 524 5637
= 4477 452
imp 4476 5639
imp 524 5640
all 5641
+ 1237 459
= 5643 8
+ 1338 616
= 5645 217
imp 5644 5646
imp 543 5647
all 5648
all 5649
spec 2243 405 2244
spec 5650 54 5651
spec 5642 2127 5652
spec 5638 20 5653
mp 524 5654 592
spec 4491 96 4503
mp 524 5656 592
mp 1686 5657 1722
mp 4463 5655 5658
mp 4432 5634 5659
mp 5580 5612 5660
= 4975 5577
= 4967 0
= 5574 1399
imp 5663 5664
imp 1397 5665
= 4988 0
+ 54 4988
= 5668 11
imp 5667 5669
imp 1403 5670
all 5671
spec 1414 4975 1415
spec 5672 1200 5673
spec 5666 5577 5674
mp 1395 5675 1462
+ 51 5576
+ 5677 729
+ 5576 728
= 5679 5576
+ 5581 735
= 5681 5581
+ 51 5581
+ 5683 739
= 5684 5584
imp 5682 5685
imp 524 5686
+ 5589 746
= 5688 8
+ 51 5589
+ 5690 750
= 5691 452
imp 5689 5692
imp 524 5693
all 5694
+ 5598 758
= 5696 8
+ 51 5598
+ 5698 762
= 5699 217
imp 5697 5700
imp 543 5701
all 5702
all 5703
+ 439 479
+ 5705 96
= 5706 8
+ 51 5705
+ 5708 557
= 5709 217
imp 5707 5710
imp 543 5711
all 5712
all 5713
all 5714
spec 573 5576 586
spec 5715 728 5716
spec 5704 54 5717
spec 5695 5576 5718
spec 5687 0 5719
mp 524 5720 592
+ 4440 789
= 5722 4440
imp 788 5723
imp 418 5724
+ 4448 796
= 5726 452
imp 795 5727
imp 418 5728
all 5729
+ 5623 806
= 5731 217
imp 805 5732
imp 457 5733
all 5734
all 5735
+ 55 479
+ 5737 484
= 5738 217
imp 555 5739
imp 457 5740
all 5741
all 5742
all 5743
spec 500 406 513
spec 5744 727 5745
spec 5736 54 5746
spec 5730 406 5747
spec 5725 8 5748
mp 418 5749 519
mp 784 5750 888
mp 5680 5721 5751
= 4974 5677
+ 404 5581
= 4966 5754
+ 5754 0
= 4967 5756
imp 88 5757
imp 5755 5758
= 4987 8
= 4988 11
imp 187 5761
imp 5760 5762
all 5763
= 5009 8
+ 5009 20
= 5766 11
imp 187 5767
imp 5765 5768
all 5769
all 5770
spec 194 4974 261
spec 5771 0 5772
spec 5764 5677 5773
spec 5759 729 5774
= 4966 0
+ 2472 918
+ 2471 917
= 5778 5576
+ 2479 926
= 5780 5581
+ 2484 931
= 5782 5683
imp 5781 5783
imp 786 5784
+ 2490 938
= 5786 8
+ 2495 943
= 5788 798
imp 5787 5789
imp 786 5790
all 5791
+ 2502 951
= 5793 8
+ 2507 956
= 5795 217
imp 5794 5796
imp 803 5797
all 5798
all 5799
spec 2526 917 2527
spec 5800 1 5801
spec 5792 5576 5802
spec 5785 0 5803
mp 786 5804 834
+ 919 916
= 5806 406
+ 927 925
= 5808 421
+ 2537 988
= 5810 4440
imp 5809 5811
imp 418 5812
+ 939 937
= 5814 8
+ 2545 996
= 5816 452
imp 5815 5817
imp 418 5818
all 5819
+ 952 950
= 5821 8
+ 2554 1005
= 5823 217
imp 5822 5824
imp 457 5825
all 5826
all 5827
spec 2571 916 2572
spec 5828 54 5829
spec 5820 406 5830
spec 5813 8 5831
mp 418 5832 519
+ 1034 1033
= 5834 598
imp 839 5835
imp 524 5836
+ 1042 1041
= 5838 452
imp 846 5839
imp 524 5840
all 5841
+ 1051 1050
= 5843 217
imp 854 5844
imp 543 5845
all 5846
all 5847
spec 2611 726 2612
spec 5848 54 5849
spec 5842 405 5850
spec 5837 20 5851
mp 524 5852 592
mp 837 5853 887
mp 5807 5833 5854
mp 5779 5805 5855
= 4966 2644
imp 1866 5857
imp 2643 5858
= 4987 11
imp 1398 5860
imp 2648 5861
all 5862
spec 2659 20 2660
spec 5863 2472 5864
spec 5859 918 5865
mp 2641 5866 2798
mp 1108 5867 1193
subst 5776 5777 5677 5856 5868
mp 5753 5775 5869
mp 891 5870 1574
subst 5663 5678 5577 5752 5871
mp 5662 5676 5872
subst 5575 5578 2130 5661 5873
spec 197 4975 261
subst 5572 5573 2130 5874 5875
mp 5548 5571 5876
mp 2097 5877 2931
subst 5034 5517 2130 5547 5878
subst 5034 2130 5025 5516 5879
mp 5031 5032 5880
intro 5881
mp 4986 5029 5882
+ 4845 0
= 5884 4966
imp 5885 83
all 5886
imp 5887 83
+ 4992 0
= 5889 4987
imp 5890 83
all 5891
imp 5892 83
+ 4987 8
= 4998 5894
imp 5895 83
all 5896
imp 5897 83
imp 307 5898
imp 5893 5899
+ 5223 0
= 5901 5009
imp 5902 83
all 5903
imp 5904 83
+ 5225 0
+ 5009 8
= 5906 5907
imp 5908 83
all 5909
imp 5910 83
imp 92 5911
imp 5905 5912
all 5913
+ 206 476
+ 5915 111
+ 5916 0
= 5917 96
imp 5918 83
all 5919
imp 5920 83
+ 5916 20
+ 5922 0
= 5923 119
imp 5924 83
all 5925
imp 5926 83
imp 92 5927
imp 5921 5928
all 5929
all 5930
spec 128 5024 261
spec 5931 4974 5932
spec 5914 382 5933
spec 5900 0 5934
= 11 96
imp 5936 83
all 5937
imp 5938 83
+ 3817 0
= 5940 316
imp 5941 83
all 5942
imp 5943 83
+ 4991 0
= 5945 341
imp 5946 83
all 5947
imp 5948 83
= 5889 3001
imp 5950 83
all 5951
imp 5952 83
imp 92 5953
imp 5949 5954
+ 5222 0
= 5956 364
imp 5957 83
all 5958
imp 5959 83
+ 5377 0
= 5961 3014
imp 5962 83
all 5963
imp 5964 83
imp 92 5965
imp 5960 5966
all 5967
+ 5915 0
= 5969 96
imp 5970 83
all 5971
imp 5972 83
+ 5915 20
+ 5974 0
= 5975 119
imp 5976 83
all 5977
imp 5978 83
imp 92 5979
imp 5973 5980
all 5981
all 5982
spec 128 3796 261
spec 5983 325 5984
spec 5968 0 5985
spec 5955 20 5986
= 112 20
imp 5988 83
all 5989
imp 5990 83
= 236 8
imp 5992 83
all 5993
imp 5994 83
= 5945 3057
imp 5996 83
all 5997
imp 5998 83
imp 5995 5999
imp 3052 6000
spec 3076 96 3093
spec 6001 8 6002
mp 3048 6003 3103
imp 1398 5995
spec 94 96 261
spec 6005 8 6006
subst 250 8 96 261 3110
mp 186 6007 6008
mp 5991 6004 6009
mp 5944 5987 6010
spec 93 20 3115
mp 250 6012 261
mp 5939 6011 6013
mp 5888 5935 6014
mp 300 6015 261
mp 4982 5883 6016
mp 4973 4976 6017
intro 6018
mp 301 315 6019
mp 292 294 6020
+ 4845 130
s 6022
+ 6023 0
= 6024 6022
imp 6025 83
all 6026
imp 6027 83
+ 5024 9
spec 143 6029 261
+ 4966 9
+ 6031 0
= 6032 6022
imp 6033 83
all 6034
imp 6035 83
= 6024 6031
imp 6037 83
all 6038
imp 6039 83
+ 4992 241
s 6041
+ 6042 0
+ 4987 130
= 6043 6044
imp 6045 83
all 6046
imp 6047 83
+ 6044 0
= 6049 8
imp 6050 83
all 6051
imp 6052 83
= 6043 8
imp 6054 83
all 6055
imp 6056 83
imp 6053 6057
imp 6048 6058
+ 5223 228
s 6060
+ 6061 0
= 6062 20
imp 6063 83
all 6064
imp 6065 83
= 6062 8
imp 6067 83
all 6068
imp 6069 83
imp 92 6070
imp 6066 6071
all 6072
+ 4974 147
s 6029
spec 109 6075 261
spec 6073 6074 6076
spec 6059 6029 6077
+ 6075 1
= 6079 6074
spec 6038 1 261
+ 6023 1
= 6082 0
= 0 6031
= 6031 0
+ 5677 3197
+ 5576 1199
= 6087 2129
+ 5581 1210
= 6089 2136
+ 5683 3203
= 6091 2139
imp 6090 6092
imp 524 6093
+ 5589 1224
= 6095 8
+ 5690 3210
= 6097 452
imp 6096 6098
imp 524 6099
all 6100
+ 5598 1239
= 6102 8
+ 5698 3218
= 6104 217
imp 6103 6105
imp 543 6106
all 6107
all 6108
spec 5715 1199 5716
spec 6109 54 6110
spec 6101 2129 6111
spec 6094 0 6112
mp 524 6113 592
+ 4440 1276
= 6115 2184
imp 3464 6116
imp 418 6117
+ 4448 1284
= 6119 452
imp 3470 6120
imp 418 6121
all 6122
+ 5623 1293
= 6124 217
imp 3477 6125
imp 457 6126
all 6127
all 6128
spec 5744 1198 5745
spec 6129 54 6130
spec 6123 2128 6131
spec 6118 8 6132
mp 418 6133 519
mp 3462 6134 3509
mp 6088 6114 6135
= 6031 5756
imp 3311 6137
imp 5755 6138
= 6044 11
imp 1728 6140
imp 5760 6141
all 6142
spec 5771 147 5772
spec 6143 5677 6144
spec 6139 3197 6145
mp 5753 6146 5869
mp 3310 6147 3385
subst 6085 6086 2130 6136 6148
refl 6074
law 6150
subst 6084 6074 2130 6149 6151
= 6075 2130
= 6023 5549
= 6082 5551
imp 2101 6155
imp 6154 6156
= 6042 8
+ 6042 1
= 6159 11
imp 2101 6160
imp 6158 6161
all 6162
= 6061 8
+ 6061 20
= 6165 11
imp 187 6166
imp 6164 6167
all 6168
all 6169
spec 194 6075 261
spec 6170 1 6171
spec 6163 2130 6172
spec 6157 1924 6173
= 6023 0
+ 54 6029
+ 54 6022
= 6177 0
= 6029 5577
= 6022 0
= 6177 1399
imp 6180 6181
imp 1397 6182
= 6041 0
+ 54 6041
= 6185 11
imp 6184 6186
imp 1403 6187
all 6188
spec 1414 6029 1415
spec 6189 1200 6190
spec 6183 5577 6191
mp 1395 6192 1462
+ 5039 1582
+ 5038 1581
= 6195 5576
+ 5044 1586
= 6197 5581
+ 5047 1589
= 6199 5584
imp 6198 6200
imp 418 6201
+ 5053 1594
= 6203 8
+ 5056 1597
= 6205 452
imp 6204 6206
imp 418 6207
all 6208
+ 5063 1603
= 6210 8
+ 5066 1606
= 6212 217
imp 6211 6213
imp 457 6214
all 6215
all 6216
spec 5085 1581 5086
spec 6217 54 6218
spec 6209 5576 6219
spec 6202 0 6220
mp 418 6221 519
+ 5037 1198
= 6223 406
+ 5043 1209
= 6225 421
+ 5096 1622
= 6227 4440
imp 6226 6228
imp 524 6229
+ 5052 1223
= 6231 8
+ 5103 1629
= 6233 452
imp 6232 6234
imp 524 6235
all 6236
+ 5062 1238
= 6238 8
+ 5111 1637
= 6240 217
imp 6239 6241
imp 543 6242
all 6243
all 6244
spec 5127 1198 5128
spec 6245 54 6246
spec 6237 406 6247
spec 6230 8 6248
mp 524 6249 592
+ 1201 1197
= 6251 405
+ 1211 1208
= 6253 420
+ 5138 1321
= 6255 598
imp 6254 6256
imp 418 6257
+ 1225 1222
= 6259 8
+ 5145 1329
= 6261 452
imp 6260 6262
imp 418 6263
all 6264
+ 1240 1237
= 6266 8
+ 5153 1338
= 6268 217
imp 6267 6269
imp 457 6270
all 6271
all 6272
spec 5169 1197 5170
spec 6273 54 6274
spec 6265 405 6275
spec 6258 20 6276
mp 418 6277 519
+ 1363 1362
= 6279 642
imp 524 6280
imp 418 6281
= 6279 452
imp 1078 6283
imp 418 6284
all 6285
= 6279 217
imp 1078 6287
imp 457 6288
all 6289
all 6290
spec 5198 54 5199
spec 6291 54 6292
spec 6286 54 6293
spec 6282 96 6294
mp 418 6295 519
mp 524 6296 592
mp 6252 6278 6297
mp 6224 6250 6298
mp 6196 6222 6299
= 6022 5213
imp 1728 6301
imp 5212 6302
= 6041 11
imp 1732 6304
imp 5217 6305
all 6306
spec 5230 9 5231
spec 6307 5039 6308
spec 6303 1582 6309
mp 5210 6310 5510
mp 1727 6311 1914
subst 6180 6194 5577 6300 6312
mp 6179 6193 6313
subst 6178 5578 2130 5661 6314
spec 197 6029 261
subst 6175 6176 2130 6315 6316
mp 6153 6174 6317
mp 2097 6318 2931
subst 6083 5517 2130 5547 6319
subst 6083 2130 6074 6152 6320
mp 6080 6081 6321
intro 6322
mp 6040 6078 6323
+ 4966 0
= 6325 4845
imp 6326 83
all 6327
imp 6328 83
+ 4987 0
= 6330 4992
imp 6331 83
all 6332
imp 6333 83
+ 4992 8
= 6049 6335
imp 6336 83
all 6337
imp 6338 83
imp 166 6339
imp 6334 6340
+ 5009 0
= 6342 5223
imp 6343 83
all 6344
imp 6345 83
+ 5766 0
+ 5223 8
= 6347 6348
imp 6349 83
all 6350
imp 6351 83
imp 92 6352
imp 6346 6353
all 6354
+ 3567 206
+ 6356 0
= 6357 96
imp 6358 83
all 6359
imp 6360 83
+ 6356 20
+ 6362 0
= 6363 119
imp 6364 83
all 6365
imp 6366 83
imp 92 6367
imp 6361 6368
all 6369
all 6370
spec 128 4974 261
spec 6371 5024 6372
spec 6355 147 6373
spec 6341 9 6374
= 3592 3817
imp 6376 83
all 6377
imp 6378 83
= 3597 4991
imp 6380 83
all 6381
imp 6382 83
+ 4991 8
= 6330 6384
imp 6385 83
all 6386
imp 6387 83
imp 3099 6388
imp 6383 6389
= 3613 5222
imp 6391 83
all 6392
imp 6393 83
+ 5222 8
= 3618 6395
imp 6396 83
all 6397
imp 6398 83
imp 92 6399
imp 6394 6400
all 6401
spec 3641 3796 3642
spec 6402 20 6403
spec 6390 0 6404
= 28 111
imp 6406 83
all 6407
imp 6408 83
spec 3664 96 3696
mp 3653 6410 3704
spec 3706 96 3707
mp 234 6412 261
mp 6409 6411 6413
mp 6379 6405 6414
spec 3100 0 3101
subst 3715 0 20 261 3717
mp 187 6416 6417
mp 105 6415 6418
mp 6329 6375 6419
mp 3129 6420 261
mp 6036 6324 6421
mp 6028 6030 6422
intro 6423
mp 3130 3132 6424
mp 166 6021 6425
intro 6426
intro 6427
intro 6428
gen 6429
gen 6430
gen 6431
gen 6432
spec 4965 96 6433
spec 4960 20 6434
spec 4954 8 6435
spec 4948 0 6436
mp 262 6437 261
mp 234 6438 261
mp 250 6439 261
intro 6440
= 252 206
imp 6442 83
all 6443
imp 6444 83
= 10 276
imp 6446 83
all 6447
imp 6448 83
imp 6445 6449
imp 271 6450
= 131 476
imp 6452 83
all 6453
imp 6454 83
= 10 2969
imp 6456 83
all 6457
imp 6458 83
imp 6455 6459
imp 260 6460
all 6461
= 131 96
imp 6463 83
all 6464
imp 6465 83
imp 6466 3772
imp 260 6467
all 6468
all 6469
imp 3591 83
imp 3605 83
= 10 228
imp 6473 83
all 6474
imp 6475 83
imp 6472 6476
spec 180 130 261
spec 6477 0 6478
+ 3785 8
s 6480
+ 6481 0
= 6482 6480
imp 6483 83
all 6484
imp 6485 83
+ 3832 0
spec 143 6487 261
+ 8 130
+ 6489 241
+ 6490 0
= 6491 6480
imp 6492 83
all 6493
imp 6494 83
= 6482 6490
imp 6496 83
all 6497
imp 6498 83
+ 3800 20
s 6500
+ 6501 0
+ 380 228
= 6502 6503
imp 6504 83
all 6505
imp 6506 83
+ 6503 0
= 6508 8
imp 6509 83
all 6510
imp 6511 83
= 6502 8
imp 6513 83
all 6514
imp 6515 83
imp 6512 6516
imp 6507 6517
+ 3940 96
s 6519
+ 6520 0
= 6521 20
imp 6522 83
all 6523
imp 6524 83
= 6521 8
imp 6526 83
all 6527
imp 6528 83
imp 92 6529
imp 6525 6530
all 6531
+ 0 9
+ 6533 130
s 6487
spec 109 6535 261
spec 6532 6534 6536
spec 6518 6487 6537
+ 6535 1
= 6539 6534
spec 6497 1 261
+ 6481 1
= 6542 0
= 0 6490
= 6490 0
+ 55 3953
+ 6546 4526
+ 3953 4525
= 6548 3844
+ 2473 919
= 6550 2128
+ 55 2473
+ 6552 4531
= 6553 3860
imp 6551 6554
imp 418 6555
+ 2480 927
= 6557 8
+ 55 2480
+ 6559 989
= 6560 452
imp 6558 6561
imp 418 6562
all 6563
+ 2491 939
= 6565 8
+ 55 2491
+ 6567 997
= 6568 217
imp 6566 6569
imp 457 6570
all 6571
all 6572
+ 55 2503
+ 6574 484
= 6575 217
imp 3985 6576
imp 457 6577
all 6578
all 6579
all 6580
spec 500 3953 513
spec 6581 4525 6582
spec 6573 54 6583
spec 6564 3844 6584
spec 6556 0 6585
mp 418 6586 519
+ 4001 4568
= 6588 3894
imp 4463 6589
imp 418 6590
+ 2582 1034
= 6592 452
imp 4469 6593
imp 418 6594
all 6595
+ 2589 1042
= 6597 217
imp 4476 6598
imp 457 6599
all 6600
all 6601
spec 4027 3848 4028
spec 6602 54 6603
spec 6596 3843 6604
spec 6591 8 6605
mp 418 6606 519
mp 4461 6607 4506
mp 6549 6587 6608
= 6533 6546
+ 393 2473
= 6489 6611
+ 6611 0
= 6490 6613
imp 1732 6614
imp 6612 6615
= 380 8
= 6503 11
imp 1111 6618
imp 6617 6619
all 6620
= 329 8
+ 329 20
= 6623 11
imp 187 6624
imp 6622 6625
all 6626
all 6627
spec 194 6533 261
spec 6628 130 6629
spec 6621 6546 6630
spec 6616 4526 6631
= 6489 0
+ 4226 3954
+ 4225 3953
= 6635 3953
+ 727 2473
= 6637 2473
+ 4230 3963
= 6639 6552
imp 6638 6640
imp 418 6641
+ 734 2480
= 6643 8
+ 1785 2538
= 6645 452
imp 6644 6646
imp 418 6647
all 6648
+ 745 2491
= 6650 8
+ 1792 2546
= 6652 217
imp 6651 6653
imp 457 6654
all 6655
all 6656
spec 4660 3953 4661
spec 6657 54 6658
spec 6649 3953 6659
spec 6642 0 6660
mp 418 6661 519
+ 4061 3851
= 6663 3851
+ 726 1197
= 6665 1197
+ 4258 4001
= 6667 4001
imp 6666 6668
imp 524 6669
+ 733 1208
= 6671 8
+ 840 2582
= 6673 452
imp 6672 6674
imp 524 6675
all 6676
+ 744 1222
= 6678 8
+ 847 2589
= 6680 217
imp 6679 6681
imp 543 6682
all 6683
all 6684
spec 4696 3851 4697
spec 6685 54 6686
spec 6677 3851 6687
spec 6670 8 6688
mp 524 6689 592
+ 867 1362
= 6691 1362
imp 524 6692
imp 786 6693
= 6691 798
imp 1078 6695
imp 786 6696
all 6697
= 6691 217
imp 1078 6699
imp 803 6700
all 6701
all 6702
spec 4723 54 4724
spec 6703 1 6704
spec 6698 54 6705
spec 6694 20 6706
mp 786 6707 834
mp 524 6708 592
mp 6664 6690 6709
mp 6636 6662 6710
= 6489 4734
imp 1728 6712
imp 4733 6713
= 380 11
imp 1732 6715
imp 40 6716
all 6717
spec 193 9 4742
spec 6718 4226 6719
spec 6714 3954 6720
mp 4287 6721 4320
mp 4040 6722 4186
subst 6633 6634 6546 6711 6723
mp 6610 6632 6724
mp 4603 6725 4800
subst 6545 6547 3845 6609 6726
refl 6534
law 6728
subst 6544 6534 3845 6727 6729
= 6535 3845
= 6481 2129
= 6542 4402
imp 2101 6733
imp 6732 6734
= 6501 8
+ 6501 1
= 6737 11
imp 2101 6738
imp 6736 6739
all 6740
= 6520 8
+ 6520 20
= 6743 11
imp 187 6744
imp 6742 6745
all 6746
all 6747
spec 194 6535 261
spec 6748 1 6749
spec 6741 3845 6750
spec 6735 4329 6751
= 6481 0
+ 54 6487
+ 54 6480
= 6755 0
= 6487 4427
= 6480 0
= 6755 4135
imp 6758 6759
imp 1419 6760
= 6500 0
+ 54 6500
= 6763 11
imp 6762 6764
imp 1403 6765
all 6766
spec 1414 6487 1415
spec 6767 4060 6768
spec 6761 4427 6769
mp 4134 6770 4148
+ 3850 4226
+ 3849 4225
= 6773 3849
+ 3857 4230
= 6775 4433
imp 784 6776
imp 524 6777
= 787 8
+ 527 1785
= 6780 452
imp 6779 6781
imp 524 6782
all 6783
+ 536 1792
= 6785 217
imp 795 6786
imp 543 6787
all 6788
all 6789
spec 3882 4225 3883
spec 6790 54 6791
spec 6784 3849 6792
spec 6778 0 6793
mp 524 6794 592
+ 3848 4061
= 6796 3848
+ 3891 4258
= 6798 3891
imp 837 6799
imp 418 6800
= 838 8
= 841 452
imp 6802 6803
imp 418 6804
all 6805
= 848 217
imp 846 6807
imp 457 6808
all 6809
all 6810
spec 3916 4061 3917
spec 6811 54 6812
spec 6806 3848 6813
spec 6801 8 6814
mp 418 6815 519
spec 871 20 884
mp 418 6817 519
mp 418 6818 519
mp 6797 6816 6819
mp 6774 6795 6820
= 6480 3931
imp 88 6822
imp 3930 6823
= 6500 11
imp 187 6825
imp 3935 6826
all 6827
spec 3947 0 3948
spec 6828 3850 6829
spec 6824 4226 6830
mp 3929 6831 4223
mp 4287 6832 4320
subst 6758 6772 4427 6821 6833
mp 6757 6771 6834
subst 6756 4428 3845 4508 6835
spec 197 6487 261
subst 6753 6754 3845 6836 6837
mp 6731 6752 6838
mp 4399 6839 4815
subst 6543 4330 3845 4398 6840
subst 6543 3845 6534 6730 6841
mp 6540 6541 6842
intro 6843
mp 6499 6538 6844
+ 6489 0
= 6846 3785
imp 6847 83
all 6848
imp 6849 83
= 381 3800
imp 6851 83
all 6852
imp 6853 83
+ 3800 8
= 6508 6855
imp 6856 83
all 6857
imp 6858 83
imp 3605 6859
imp 6854 6860
= 2991 3940
imp 6862 83
all 6863
imp 6864 83
+ 6623 0
+ 3940 8
= 6866 6867
imp 6868 83
all 6869
imp 6870 83
imp 92 6871
imp 6865 6872
all 6873
= 2996 96
imp 6875 83
all 6876
imp 6877 83
= 2943 119
imp 6879 83
all 6880
imp 6881 83
imp 92 6882
imp 6878 6883
all 6884
all 6885
spec 128 6533 261
spec 6886 3832 6887
spec 6874 130 6888
spec 6861 0 6889
= 28 241
imp 6891 83
all 6892
imp 6893 83
= 381 325
imp 6895 83
all 6896
imp 6897 83
imp 3591 6898
imp 6894 6899
+ 188 0
+ 228 8
= 6901 6902
imp 6903 83
all 6904
imp 6905 83
imp 92 6906
imp 3048 6907
all 6908
spec 128 0 261
spec 127 9 6910
spec 6909 9 6911
spec 6900 20 6912
spec 93 9 3115
mp 260 6914 261
mp 292 6913 6915
mp 6466 6916 261
mp 6850 6890 6917
mp 3591 6918 261
mp 6495 6845 6919
mp 6486 6488 6920
intro 6921
mp 6471 6479 6922
intro 6923
intro 6924
gen 6925
gen 6926
gen 6927
spec 6470 111 6928
spec 6462 96 6929
spec 6451 20 6930
mp 262 6931 261
mp 233 6932 261
mp 249 261 6933
mp 250 6441 6934
intro 6935
mp 233 261 261
mp 234 6936 6937
mp 260 261 6938
intro 6939
mp 259 4944 6940
intro 6941
dne 6942
intro 6943
imp 258 83
imp 251 6945
mp 258 261 261
intro 6947
intro 6948
mp 6946 261 6949
intro 6950
dne 6951
mp 258 6944 6952
intro 6953
mp 251 261 261
intro 6955
intro 6956
mp 6946 261 6957
intro 6958
dne 6959
mp 251 6954 6960
intro 6961
imp 243 83
imp 235 6963
mp 243 261 261
intro 6965
intro 6966
mp 6964 261 6967
intro 6968
dne 6969
mp 243 6962 6970
intro 6971
mp 235 261 261
intro 6973
intro 6974
mp 6964 261 6975
intro 6976
dne 6977
mp 235 6972 6978
intro 6979
intro 6980
intro 6981
gen 6982
gen 6983
gen 6984
gen 6985
gen 6986
intro 6987
* 476 8
+ 6989 207
* 206 8
+ 6991 111
+ 6990 6992
= 6993 0
* 208 0
+ 6995 210
+ 476 206
* 6997 8
+ 207 111
+ 6998 6999
= 7000 0
+ 70 210
* 96 8
+ 7003 6999
+ 7003 0
= 7004 7005
refl 7002
law 7007
subst 7006 210 8 261 7008
+ 64 6999
= 7000 7010
refl 6996
law 7012
subst 7011 208 20 261 7013
subst 7001 7002 217 7009 7014
* 0 207
* 0 206
+ 7017 3817
+ 7016 7018
= 0 7000
+ 7016 7017
+ 7021 3817
* 8 206
* 8 476
+ 7023 7024
+ 7025 0
+ 7024 0
+ 7023 7027
= 7026 7028
* 20 476
+ 7030 8
+ 7031 0
+ 7030 11
= 7032 7033
all 7034
spec 26 7016 261
spec 7035 7017 7036
spec 7029 3817 7037
+ 7021 210
+ 7025 6999
= 7040 7026
+ 0 207
= 236 7042
spec 18 111 261
spec 7043 96 7044
refl 7039
law 7046
subst 7041 210 3817 7045 7047
+ 0 6999
= 7000 7049
= 6998 0
* 5222 0
* 5915 8
= 7053 0
+ 214 212
+ 6991 6989
= 7056 0
+ 7016 212
+ 7023 6989
+ 7023 0
= 7059 7060
* 476 0
* 0 476
= 7062 7063
spec 66 206 261
spec 7064 0 7065
refl 7058
law 7067
subst 7061 212 7017 7066 7068
+ 0 6989
= 7056 7070
= 212 7017
spec 66 207 261
spec 7072 0 7073
refl 7055
law 7075
subst 7071 214 7016 7074 7076
subst 7057 7058 7021 7069 7077
* 5915 0
+ 212 7062
= 7079 7080
+ 476 8
* 7082 0
+ 7062 59
= 7083 7084
all 7085
spec 80 207 261
spec 7086 206 7087
spec 7081 0 7088
subst 7054 7055 7021 7078 7089
= 6998 64
+ 0 476
= 3753 7092
spec 18 206 261
spec 7093 207 7094
refl 6995
law 7096
subst 7091 208 5222 7095 7097
subst 7051 7052 7021 7090 7098
subst 7050 6995 7021 7099 7013
subst 7001 7039 7022 7048 7100
subst 7001 7022 7019 7038 7101
subst 7020 6996 7019 7102 7013
+ 7017 111
+ 7016 96
+ 7104 7105
+ 7024 207
+ 7023 111
+ 7107 7108
= 7109 0
+ 7016 3817
+ 7017 7111
+ 7024 7060
= 7113 7028
v n8
* 20 7115
+ 7116 11
+ 7116 0
+ 8 7118
= 7117 7119
all 7120
spec 37 7017 261
spec 7121 7016 7122
spec 7114 3817 7123
+ 111 7105
+ 7017 7125
+ 207 7108
+ 7024 7127
= 7128 7027
= 7127 0
+ 7016 210
+ 7023 6999
= 7132 7060
refl 7131
law 7134
subst 7133 210 3817 7045 7135
+ 207 7060
+ 7023 236
= 7137 7138
+ 206 11
+ 8 3077
= 7140 7141
all 7142
spec 37 111 261
spec 7143 7016 7144
spec 7139 96 7145
subst 7130 7131 7111 7136 7146
refl 7126
law 7148
subst 7129 7125 7111 7147 7149
+ 7107 0
+ 7024 236
= 7151 7152
+ 7116 8
+ 7154 0
= 7155 7117
all 7156
spec 26 7017 261
spec 7157 111 7158
spec 7153 7105 7159
subst 7110 7126 7112 7150 7160
subst 7110 7112 7019 7124 7161
+ 7104 215
+ 7107 6992
= 7164 7151
+ 0 111
= 6992 7166
refl 215
law 7168
subst 7167 214 7016 7074 7169
refl 7163
law 7171
subst 7165 215 7105 7170 7172
+ 0 6992
= 6993 7174
= 6990 7042
refl 213
law 7177
subst 7176 212 7017 7066 7178
refl 216
law 7180
subst 7175 213 7104 7179 7181
subst 6994 7163 7106 7173 7182
subst 6994 7106 7019 7162 7183
subst 6994 7019 6996 7103 7184
subst 6994 6996 217 7015 7185
intro 7186
intro 7187
gen 7188
gen 7189
gen 7190
gen 7191
gen 7192
gen 7193
gen 7194
mp 227 6988 7195
intro 7196
+ 409 8
= 0 7198
= 7198 0
spec 6 0 261
= 7198 16
refl 200
law 7203
subst 7202 199 1 1494 7204
subst 7200 5 0 7201 7205
subst 7199 200 0 7206 7204
subst 187 0 200 7207 261
intro 7208
gen 7209
gen 7210
gen 7211
mp 205 7197 7212
intro 7213
spec 18 0 261
spec 17 54 7215
+ 8 54
= 0 7217
= 7217 0
s 2
s 1884
= 7221 147
refl 7220
law 7223
subst 7222 2 0 1532 7224
addS 0 1
law 7226
subst 7219 7220 147 7225 7227
refl 687
law 7229
subst 7218 687 147 7228 7230
subst 3311 687 196 7216 7231
gen 7232
mp 198 7214 7233
intro 7234
= 210 0
= 3796 28
refl 3775
law 7238
subst 7237 20 0 261 7239
+ 0 96
= 210 7241
refl 188
law 7243
subst 7242 96 8 261 7244
subst 7236 3775 11 7240 7245
intro 7246
intro 7247
gen 7248
gen 7249
gen 7250
gen 7251
mp 195 7235 7252
intro 7253
imp 158 83
spec 180 0 261
spec 179 8 7256
mp 7255 7257 261
mp 166 261 7258
intro 7259
dne 7260
intro 7261
gen 7262
gen 7263
mp 185 7254 7264
intro 7265
imp 3715 83
spec 169 0 261
spec 168 8 7268
imp 105 83
imp 7270 5939
spec 160 8 261
spec 7271 0 7272
mp 154 7273 261
mp 158 7269 7274
spec 3706 0 3707
subst 3715 0 8 261 3717
mp 88 7276 7277
mp 92 261 7278
intro 7279
mp 7267 7275 7280
intro 7281
gen 7282
gen 7283
mp 181 7266 7284
intro 7285
= 131 20
imp 7287 83
all 7288
imp 7289 83
spec 143 8 261
imp 92 3591
imp 4876 7292
imp 92 3605
imp 3044 7294
all 7295
spec 109 9 261
spec 7296 0 7297
spec 7293 8 7298
imp 187 83
imp 7300 3591
imp 105 7301
spec 169 8 261
spec 7302 0 7303
mp 92 7304 261
mp 162 7305 261
mp 166 7299 7306
mp 158 7307 261
mp 7290 7291 7308
intro 7309
dne 7310
intro 7311
intro 7312
gen 7313
gen 7314
mp 174 7286 7315
intro 7316
spec 152 0 261
mp 146 7318 261
spec 3651 0 261
= 6902 0
= 0 117
refl 119
law 7323
subst 7322 119 20 261 7324
subst 3700 20 119 7325 3702
= 6902 112
subst 250 8 147 261 3110
+ 54 7241
+ 96 147
+ 111 9
= 0 7331
= 7331 0
+ 96 196
+ 111 1742
= 7335 0
+ 54 97
+ 54 3658
= 7338 196
= 112 7166
spec 18 96 261
spec 7340 0 7341
refl 7337
law 7343
subst 7339 97 7241 7342 7344
+ 111 196
+ 54 112
= 7346 7347
+ 207 11
+ 8 236
= 7349 7350
all 7351
spec 37 96 261
spec 7352 54 7353
spec 7348 0 7354
subst 7336 7337 7329 7345 7355
= 7331 112
refl 7330
law 7358
subst 7357 147 196 7232 7359
subst 7333 7334 7329 7356 7360
subst 7332 7330 7329 7361 7359
+ 659 0
+ 1195 8
= 7364 0
+ 1195 0
= 7366 7347
+ 1742 0
+ 54 11
= 7368 7369
all 7370
spec 26 54 261
spec 7371 96 7372
spec 7367 0 7373
subst 7365 7337 7329 7345 7374
= 6902 16
+ 96 54
spec 7340 54 7341
+ 111 54
= 0 7379
= 7379 0
s 1480
+ 111 1
s 7383
= 7384 147
refl 7382
law 7386
subst 7385 1480 96 1482 7387
addS 96 1
law 7389
subst 7381 7382 241 7388 7390
refl 7377
law 7392
subst 7380 7377 241 7391 7393
subst 1111 7377 659 7378 7394
refl 244
law 7396
subst 7376 241 659 7395 7397
subst 7321 7363 7329 7375 7398
subst 7321 7329 7330 7362 7399
subst 7327 147 8 7328 7400
subst 7321 119 20 7326 7401
mp 4873 7320 7402
intro 7403
mp 3653 261 7404
intro 7405
gen 7406
mp 150 7319 7407
intro 7408
dne 7409
mp 4876 261 7410
intro 7411
= 96 97
subst 3715 0 1 261 3717
= 0 1480
refl 1145
law 7416
subst 7415 1145 20 1147 7417
subst 7413 1 0 7414 7418
subst 1866 28 8 261 7419
mp 40 261 7420
intro 7421
dne 7422
mp 4876 261 7423
intro 7424
mp 146 7412 7425
intro 7426
dne 7427
mp 4876 261 7428
intro 7429
gen 7430
mp 91 261 7431
intro 7432
dne 7433
intro 7434
intro 7435
gen 7436
gen 7437
mp 170 7317 7438
intro 7439
imp 182 292
all 7441
imp 160 7442
all 7443
imp 86 83
= 11 1
imp 7446 83
all 7447
imp 7448 83
imp 7445 7449
all 7450
ind 160
spec 86 0 261
mp 86 261 7453
intro 7454
dne 7455
intro 7456
gen 7457
mp 7451 7452 7458
= 11 228
imp 7460 83
all 7461
imp 7462 83
spec 137 0 261
spec 136 20 7464
imp 3099 83
= 11 111
imp 7467 83
all 7468
imp 7469 83
imp 7466 7470
spec 7471 0 261
= 229 9
imp 7473 83
all 7474
imp 7475 83
imp 3099 7476
spec 137 20 261
spec 7477 0 7478
mp 105 7479 261
subst 3605 147 8 7328 7480
mp 4876 261 7481
intro 7482
mp 7270 7472 7483
mp 5939 7465 7484
subst 7463 147 8 7328 7485
mp 6894 261 7486
intro 7487
gen 7488
mp 150 7319 7489
intro 7490
dne 7491
mp 292 261 7492
intro 7493
spec 86 9 261
subst 312 1 0 7414 7495
mp 292 261 7496
intro 7497
mp 146 7494 7498
intro 7499
dne 7500
intro 7501
gen 7502
intro 7503
gen 7504
mp 7444 7459 7505
mp 161 7440 7506
intro 7507
= 147 1
imp 7509 83
= 9 147
imp 7511 83
all 7512
imp 7513 83
imp 7510 7514
imp 152 7515
all 7516
imp 2921 83
= 1 147
imp 7519 83
all 7520
imp 7521 83
imp 7518 7522
ind 152
mp 2921 261 2927
intro 7525
dne 7526
intro 7527
mp 7523 7524 7528
= 147 147
spec 7512 0 261
refl 147
law 7532
mp 7530 7531 7533
intro 7534
intro 7535
intro 7536
gen 7537
mp 7517 7529 7538
mp 153 7508 7539
intro 7540
nz 0
law 7542
+ 8 147
= 7544 1884
= 6533 2
= 9 1
imp 7546 7547
+ 0 130
= 7549 16
= 130 8
imp 7550 7551
all 7552
spec 49 147 261
spec 7553 1 7554
spec 7548 8 7555
+ 20 9
= 7557 0
+ 130 8
= 7559 0
= 0 1145
refl 1884
law 7562
subst 7561 1884 8 1886 7563
subst 7560 8 1884 7564 261
+ 54 16
= 0 7559
+ 1409 8
= 7568 0
+ 54 21
= 7570 196
= 28 45
spec 18 8 261
spec 7572 0 7573
refl 7369
law 7575
subst 7571 11 16 7574 7576
+ 1409 0
+ 54 28
= 7578 7579
spec 7371 8 7372
spec 7580 0 7581
subst 7569 7369 7566 7577 7582
= 7559 16
spec 7572 54 7573
+ 20 54
= 0 7586
= 7586 0
s 1145
= 7589 147
refl 7221
law 7591
subst 7590 1884 8 1886 7592
addS 8 1
law 7594
subst 7588 7221 9 7593 7595
refl 7217
law 7597
subst 7587 7217 9 7596 7598
subst 1728 7217 1742 7585 7599
refl 10
law 7601
subst 7584 9 1742 7600 7602
subst 7560 7368 7566 7583 7603
subst 7567 10 7566 7604 7602
+ 8 196
+ 20 1742
= 7607 0
+ 20 196
= 7609 7579
+ 96 11
+ 8 97
= 7611 7612
all 7613
spec 37 8 261
spec 7614 54 7615
spec 7610 0 7616
subst 7608 7369 7566 7577 7617
= 7557 28
refl 7544
law 7620
subst 7619 147 196 7232 7621
subst 7558 7606 7566 7618 7622
subst 7558 7566 10 7605 7623
subst 7558 10 1884 7565 7624
mp 7545 7556 7625
mp 7509 7543 7626
mp 83 261 7627
intro 7628
gen 7629
mp 141 261 7630
intro 7631
dne 7632
intro 7633
gen 7634
mp 144 7541 7635
intro 7636
= 244 130
imp 7638 83
all 7639
imp 7640 83
spec 7639 0 261
= 325 147
= 0 119
refl 28
law 7645
subst 7644 28 8 261 7646
subst 250 8 28 7647 3110
= 325 0
+ 54 45
s 28
s 119
= 0 7652
= 7652 0
+ 45 54
+ 8 96
+ 7656 54
= 7657 0
+ 0 1409
= 7606 7369
spec 37 0 261
spec 36 54 7661
spec 7660 20 7662
+ 0 7586
+ 8 7377
= 7665 11
= 97 7241
spec 18 20 261
spec 7667 54 7668
refl 7664
law 7670
subst 7666 7586 1409 7669 7671
+ 7656 0
= 7673 7612
spec 26 0 261
spec 25 20 7675
spec 7674 54 7676
subst 7658 7664 7659 7672 7677
subst 7658 7659 7650 7663 7678
s 45
= 0 7657
+ 45 1
s 7682
+ 7656 1
s 7684
= 7685 147
add0 45
law 7687
refl 7683
law 7689
subst 7686 7682 45 7688 7690
addS 45 1
law 7692
subst 7658 7683 7680 7691 7693
refl 7655
law 7695
subst 7681 7655 7680 7694 7696
= 7652 147
spec 7667 0 7668
refl 7651
law 7700
subst 7698 28 45 7699 7701
subst 7654 7680 7655 7697 7702
subst 7654 7655 7650 7679 7703
subst 7653 7651 7650 7704 7701
+ 659 8
= 7706 0
+ 54 119
= 7708 196
refl 7579
law 7710
subst 7709 28 45 7699 7711
= 7363 7337
spec 7371 20 7372
spec 7713 0 7714
subst 7707 7579 7650 7712 7715
= 325 16
= 0 7377
= 7377 0
= 7382 147
refl 7589
law 7721
subst 7720 1145 20 1147 7722
addS 20 1
law 7724
subst 7719 7589 130 7723 7725
refl 7586
law 7727
subst 7718 7586 130 7726 7728
subst 1732 7586 1409 7669 7729
refl 131
law 7731
subst 7717 130 1409 7730 7732
subst 7649 7578 7650 7716 7733
subst 7649 7650 7651 7705 7734
subst 7643 28 8 7648 7735
mp 132 7642 7736
intro 7737
mp 7641 261 7738
intro 7739
gen 7740
mp 91 261 7741
intro 7742
dne 7743
intro 7744
gen 7745
gen 7746
mp 138 7637 7747
intro 7748
+ 207 96
+ 7750 0
= 7751 117
imp 7752 83
all 7753
imp 7754 83
+ 206 111
+ 7756 0
= 7757 7750
imp 7758 83
all 7759
imp 7760 83
+ 7750 11
= 7762 117
spec 7759 11 261
+ 7756 21
= 7765 7241
= 0 207
= 0 3082
refl 3671
law 7769
subst 7768 3671 111 261 7770
refl 111
law 7772
subst 7767 111 3671 7771 7773
= 7765 3083
= 0 3658
refl 97
law 7777
subst 7776 97 20 261 7778
subst 3700 20 97 7779 3702
= 7765 0
+ 96 207
+ 8 7782
+ 0 7783
+ 3671 97
+ 3082 3658
= 0 7786
= 7786 0
+ 8 207
+ 7789 7241
+ 20 206
+ 8 111
+ 7791 7792
= 7793 0
+ 0 7782
+ 8 7795
spec 7614 0 7615
spec 35 7782 7797
+ 207 7241
+ 8 7799
+ 206 7792
+ 20 7801
= 7802 28
= 7801 0
+ 0 7750
+ 8 7756
= 7806 11
+ 0 206
= 3077 7808
spec 18 207 261
spec 7809 96 7810
refl 7805
law 7812
subst 7807 7750 7782 7811 7813
+ 476 11
+ 8 3753
= 7815 7816
all 7817
spec 37 207 261
spec 7818 0 7819
spec 7142 96 7820
subst 7804 7805 7795 7814 7821
refl 7800
law 7823
subst 7803 7799 7795 7822 7824
+ 7791 0
+ 20 3077
= 7826 7827
+ 119 0
= 7829 7611
all 7830
spec 26 8 261
spec 7831 207 7832
spec 7828 7241 7833
subst 7794 7800 7796 7825 7834
subst 7794 7796 7784 7798 7835
+ 7789 97
+ 7791 3658
= 7838 7826
refl 7837
law 7840
subst 7839 97 7241 7342 7841
+ 0 3658
= 7786 7843
spec 7809 8 7810
refl 7785
law 7846
subst 7844 3671 7789 7845 7847
subst 7788 7837 7790 7842 7848
subst 7788 7790 7784 7836 7849
subst 7787 7785 7784 7850 7847
+ 7782 16
+ 111 206
+ 7853 3775
= 7854 0
+ 0 7789
+ 96 7856
+ 8 7791
+ 111 7858
= 7859 0
+ 96 7789
+ 0 7861
+ 111 7791
+ 8 7863
= 7864 11
+ 111 28
+ 20 112
= 7866 7867
spec 7352 8 7353
spec 7868 207 7869
refl 7862
law 7871
subst 7865 7861 7783 7870 7872
+ 111 11
+ 8 112
= 7874 7875
spec 7352 0 7353
spec 7876 7789 7877
subst 7860 7862 7784 7873 7878
+ 207 16
+ 96 7880
+ 206 3775
+ 111 7882
= 7883 112
= 7882 0
+ 0 3671
+ 8 3082
= 7887 11
refl 7886
law 7889
subst 7888 3671 7789 7845 7890
spec 7142 8 7820
subst 7885 7886 7856 7891 7892
refl 7881
law 7894
subst 7884 7880 7856 7893 7895
+ 7853 0
+ 111 3077
= 7897 7898
+ 3671 0
= 7900 7349
all 7901
spec 26 96 261
spec 7902 207 7903
spec 7899 16 7904
subst 7855 7881 7857 7896 7905
subst 7855 7857 7784 7879 7906
+ 7782 11
+ 7853 21
= 7909 7897
refl 7908
law 7911
subst 7910 11 16 7574 7912
+ 0 21
= 7765 7914
refl 7762
law 7916
subst 7915 7750 7782 7811 7917
subst 7781 7908 7852 7913 7918
subst 7781 7852 7784 7907 7919
subst 7781 7784 7785 7851 7920
subst 7775 97 20 7780 7921
subst 7766 3671 111 7774 7922
mp 7763 7764 7923
intro 7924
mp 7761 261 7925
intro 7926
gen 7927
mp 100 261 7928
intro 7929
dne 7930
mp 7755 261 7931
intro 7932
gen 7933
mp 115 261 7934
intro 7935
dne 7936
intro 7937
intro 7938
gen 7939
gen 7940
gen 7941
gen 7942
mp 129 7749 7943
intro 7944
= 236 96
imp 7946 83
all 7947
imp 7948 83
= 7874 20
spec 7947 11 261
+ 207 21
= 7952 0
= 7952 16
= 0 1123
refl 3658
law 7956
subst 7955 3658 96 261 7957
refl 96
law 7959
subst 4950 96 3658 7958 7960
+ 0 7792
+ 3658 0
+ 1123 8
= 0 7964
= 7964 0
+ 7792 0
+ 20 207
+ 7968 8
= 7969 0
+ 8 7166
spec 35 111 7797
+ 20 3671
= 7973 28
spec 7043 0 7044
refl 7875
law 7976
subst 7974 112 7166 7975 7977
+ 7968 0
+ 20 236
= 7979 7980
spec 7831 111 7832
spec 7981 0 7982
subst 7970 7875 7971 7978 7983
subst 7970 7971 7962 7972 7984
= 7964 16
spec 7043 8 7044
refl 7963
law 7988
subst 7986 3658 7792 7987 7989
subst 7966 7967 7962 7985 7990
subst 7965 7963 7962 7991 7989
+ 111 16
+ 207 3775
= 7994 0
+ 8 1123
= 7996 11
refl 7843
law 7998
subst 7997 3658 7792 7987 7999
spec 7143 0 7144
spec 7351 8 8001
subst 7995 7843 7962 8000 8002
= 7952 236
refl 7874
law 8005
subst 8004 11 16 7574 8006
subst 7953 7993 7962 8003 8007
subst 7953 7962 7963 7992 8008
subst 7954 3658 96 7961 8009
subst 7953 97 20 7780 8010
mp 7950 7951 8011
intro 8012
mp 7949 261 8013
intro 8014
gen 8015
mp 100 261 8016
intro 8017
dne 8018
mp 5991 261 8019
intro 8020
gen 8021
mp 100 261 8022
intro 8023
dne 8024
intro 8025
intro 8026
gen 8027
gen 8028
gen 8029
mp 110 7945 8030
intro 8031
= 1884 0
spec 90 1 261
= 1145 0
subst 8035 8 0 261 1886
mp 8033 8034 8036
intro 8037
intro 8038
gen 8039
gen 8040
mp 95 8032 8041
intro 8042
spec 84 0 261
mp 6 8044 7201
intro 8045
gen 8046
mp 87 8043 8047
intro 8048
* 188 8
= 8050 0
* 0 21
* 8 188
= 8053 0
* 0 20
+ 8055 64
* 8 96
* 8 20
+ 8057 8058
= 8059 0
+ 70 64
+ 7003 8058
= 8062 7005
spec 66 0 261
spec 65 8 8064
refl 8061
law 8066
subst 8063 64 59 8065 8067
+ 0 8058
= 8059 8069
spec 65 20 8064
refl 8056
law 8072
subst 8070 8055 70 8071 8073
subst 8060 8061 77 8068 8074
* 8 97
+ 8057 59
= 8076 8077
spec 74 0 261
spec 73 20 8079
spec 8078 8 8080
subst 8054 8056 77 8075 8081
* 188 0
* 0 188
= 8083 8084
spec 66 21 261
spec 8085 0 8086
subst 8051 8052 77 8082 8087
gen 8088
gen 8089
gen 8090
mp 81 8049 8091
intro 8092
* 20 7544
* 20 147
+ 69 8095
= 8094 8096
imp 72 8097
all 8098
* 8 2
* 8 1
+ 59 8101
= 8100 8102
ind 72
* 20 1884
= 8105 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8109 8110
* 20 1
= 0 8112
mul0 8
law 8114
refl 8101
law 8116
subst 8113 8101 1 8115 8117
refl 8108
law 8119
subst 8111 1 8101 8118 8120
= 0 8109
add0 59
law 8123
subst 8122 8108 59 8124 8120
subst 8107 8108 8102 8121 8125
= 8105 70
refl 8100
law 8128
subst 8127 2 0 1532 8129
subst 8106 59 8102 8126 8130
mp 8103 8104 8131
* 96 7557
= 8133 0
* 20 12
s 21
* 96 8136
= 8137 0
+ 68 20
* 96 21
+ 8140 96
= 8141 0
+ 71 20
* 96 20
+ 8144 7003
+ 8145 96
= 8146 0
+ 70 20
+ 69 8148
+ 7003 96
+ 8144 8150
+ 8144 0
= 8151 8152
* 96 9
= 0 8154
mulS 20 0
law 8156
refl 8095
law 8158
subst 8155 8095 8148 8157 8159
refl 8149
law 8161
subst 8153 8148 8095 8160 8162
+ 8145 0
+ 8144 7005
= 8164 8165
* 111 96
+ 8167 8
+ 8168 0
+ 8167 11
= 8169 8170
all 8171
spec 26 69 261
spec 8172 70 8173
spec 8166 20 8174
subst 8147 8149 8096 8163 8175
= 8141 7241
refl 8139
law 8178
subst 8177 68 71 261 8179
subst 8142 8143 8096 8176 8180
mulS 20 11
law 8182
subst 8138 8139 8096 8181 8183
* 96 0
= 8133 8185
addS 8 0
law 8187
refl 8094
law 8189
subst 8186 7544 12 8188 8190
subst 8134 8135 8096 8184 8191
intro 8192
gen 8193
mp 8099 8132 8194
gen 8195
gen 8196
mp 75 8093 8197
intro 8198
* 8 147
* 147 8
= 8200 8201
imp 65 8202
all 8203
* 0 1
= 8205 51
ind 65
= 8101 0
= 0 404
refl 51
law 8210
subst 8209 51 1 1187 8211
mul0 0
law 8213
subst 8208 1 51 8212 8214
mp 8206 8207 8215
* 20 9
= 8217 0
+ 59 8
+ 69 20
= 8220 0
+ 64 8
* 9 20
= 0 8223
spec 62 0 261
spec 61 8 8225
refl 8201
law 8227
subst 8224 8201 8222 8226 8228
= 8220 45
refl 8219
law 8231
subst 8230 59 64 261 8232
subst 8221 8222 8201 8229 8233
mulS 8 0
law 8235
subst 8218 8219 8201 8234 8236
intro 8237
gen 8238
mp 8204 8216 8239
gen 8240
mp 67 8199 8241
intro 8242
* 9 147
+ 8200 147
= 8244 8245
imp 61 8246
all 8247
* 147 1
+ 8205 1
= 8249 8250
ind 61
* 9 1
= 8253 0
+ 8101 1
= 0 8255
add0 8205
law 8257
refl 8250
law 8259
subst 8256 8250 8205 8258 8260
= 0 8101
refl 8205
law 8263
subst 8262 8205 1 8214 8264
subst 2101 8205 8250 8261 8265
mul0 147
law 8267
subst 8254 1 8250 8266 8268
mp 8251 8252 8269
* 130 9
= 8271 0
+ 58 9
* 130 8
+ 8274 130
= 8275 0
+ 60 9
+ 69 8
+ 8278 130
= 8279 0
+ 60 8
s 8281
+ 8278 20
s 8283
= 8284 0
+ 8219 0
s 8286
+ 8220 8
s 8288
= 8289 0
+ 8219 147
+ 8220 9
= 8292 6533
= 0 8217
refl 8200
law 8295
subst 8294 8200 8219 8236 8296
refl 8291
law 8298
subst 8293 8219 8200 8297 8299
= 0 8292
addS 8219 0
law 8302
subst 8301 8291 8287 8303 8299
subst 8290 8291 8245 8300 8304
= 8284 147
+ 8278 0
+ 8110 8
= 8307 8308
+ 8144 8
+ 8310 0
+ 8152 8
= 8311 8312
all 8313
spec 32 59 261
spec 8314 0 8315
spec 8309 8 8316
refl 8282
law 8318
subst 8306 8281 8286 8317 8319
subst 8285 8287 8245 8305 8320
addS 60 8
law 8322
subst 8280 8282 8245 8321 8323
= 8275 7549
refl 8273
law 8326
subst 8325 58 60 261 8327
subst 8276 8277 8245 8324 8328
mulS 9 0
law 8330
subst 8272 8273 8245 8329 8331
intro 8332
gen 8333
mp 8248 8270 8334
gen 8335
mp 63 8243 8336
intro 8337
* 54 147
= 8339 147
imp 56 8340
all 8341
* 54 1
= 8343 1
ind 56
mul0 54
law 8346
mp 8344 8345 8347
* 54 9
= 8349 0
+ 393 54
= 8351 0
s 1363
+ 393 1
s 8354
= 8355 0
s 55
s 393
= 8358 147
refl 8357
law 8360
subst 8359 55 0 261 8361
= 8355 147
add0 55
law 8364
refl 8353
law 8366
subst 8363 1363 55 8365 8367
subst 8356 8357 147 8362 8368
addS 55 1
law 8370
subst 8352 8353 147 8369 8371
mulS 54 0
law 8373
subst 8350 642 147 8372 8374
intro 8375
gen 8376
mp 8342 8348 8377
mp 57 8338 8378
intro 8379
* 1 147
= 8381 1
imp 52 8382
all 8383
* 1 1
= 8385 1
ind 52
mul0 1
law 8388
mp 8386 8387 8389
* 1 9
= 8391 0
+ 404 1
= 8393 0
add0 51
law 8395
subst 8394 51 1 261 8396
mulS 1 0
law 8398
subst 8392 867 1 8397 8399
intro 8400
gen 8401
mp 8384 8390 8402
mp 53 8380 8403
intro 8404
= 97 28
= 96 20
imp 8406 8407
= 112 11
imp 8409 1116
all 8410
spec 43 20 261
spec 8411 8 8412
spec 8408 0 8413
= 119 0
= 7656 0
spec 17 8 7215
subst 8416 16 11 8417 261
subst 8415 45 11 8418 7699
mp 39 8414 8419
intro 8420
gen 8421
gen 8422
gen 8423
mp 50 8405 8424
intro 8425
+ 20 147
= 8427 7544
imp 8428 40
imp 41 8429
all 8430
= 1884 2
imp 8432 88
ind 41
subst 8035 2 0 1532 261
subst 187 1884 0 8435 7564
intro 8436
mp 8433 8434 8437
= 7651 12
inj 28 11
law 8440
+ 96 9
= 8442 0
subst 8443 7544 12 8188 261
= 0 8442
addS 20 0
law 8446
refl 8427
law 8448
subst 8445 8427 7651 8447 8449
subst 7654 8427 12 8444 8450
mp 8439 8441 8451
mp 39 261 8452
intro 8453
intro 8454
gen 8455
mp 8431 8438 8456
gen 8457
gen 8458
mp 44 8426 8459
intro 8460
+ 96 21
= 8462 0
+ 188 8
= 8464 0
+ 3775 0
+ 20 97
= 5024 8467
spec 7831 20 7832
spec 8468 0 8469
= 8464 16
spec 7667 8 7668
refl 22
law 8473
subst 8471 21 3775 8472 8474
subst 8465 8466 34 8470 8475
= 0 8464
+ 96 28
= 6901 8478
= 7963 7874
all 8480
spec 26 20 261
spec 8481 8 8482
spec 8479 0 8483
subst 8477 22 23 8484 8474
subst 8463 22 34 8476 8485
gen 8486
gen 8487
gen 8488
mp 38 8461 8489
intro 8490
+ 20 16
+ 119 20
= 0 8493
spec 8481 0 8482
spec 7830 8 8495
refl 29
law 8497
subst 8494 29 8492 8496 8498
= 8462 97
refl 23
law 8501
subst 8500 11 16 7574 8502
subst 8463 8492 29 8499 8503
subst 8465 23 29 8504 8484
gen 8505
gen 8506
gen 8507
mp 33 8491 8508
intro 8509
+ 21 147
+ 20 7544
= 8511 8512
imp 24 8513
all 8514
+ 11 1
+ 8 2
= 8516 8517
ind 24
+ 21 1
= 8520 0
= 21 28
= 0 1884
refl 2
law 8524
subst 8523 2 0 1532 8525
refl 11
law 8527
subst 8522 0 2 8526 8528
add0 11
law 8530
subst 8521 11 8517 8529 8531
mp 8518 8519 8532
+ 188 9
= 8534 0
s 22
s 8464
= 8537 0
s 23
s 8462
= 8540 0
+ 20 12
+ 96 8136
= 8543 97
= 0 7557
subst 8545 7544 12 8188 7621
refl 8542
law 8547
subst 8544 12 7544 8546 8548
= 0 8543
addS 20 11
law 8551
subst 8550 8542 8539 8552 8548
subst 8541 8542 8512 8549 8553
= 8537 147
refl 8536
law 8556
subst 8555 22 23 261 8557
subst 8538 8539 8512 8554 8558
addS 21 0
law 8560
subst 8535 8536 8512 8559 8561
intro 8562
gen 8563
mp 8515 8533 8564
gen 8565
gen 8566
mp 27 8510 8567
intro 8568
+ 147 8
= 7544 8570
imp 17 8571
all 8572
= 2 5
ind 17
= 0 1878
refl 5
law 8577
subst 8576 5 0 7201 8578
subst 8033 0 5 8579 1532
mp 8574 8575 8580
= 8136 0
s 16
= 0 3832
spec 14 0 261
spec 13 8 8585
refl 8570
law 8587
subst 8584 8570 8583 8586 8588
= 8136 147
refl 12
law 8591
subst 8590 11 16 261 8592
subst 8582 8583 8570 8589 8593
subst 7558 12 8570 8594 8188
intro 8595
gen 8596
mp 8573 8581 8597
gen 8598
mp 19 8569 8599
intro 8600
+ 9 147
s 7544
= 8602 8603
imp 13 8604
all 8605
+ 147 1
= 8607 7220
ind 13
+ 9 1
= 8610 0
subst 7511 0 2 8526 7533
add0 147
law 8613
subst 8611 147 7220 8612 8614
mp 8608 8609 8615
+ 130 9
= 8617 0
s 10
s 7559
= 8620 0
s 12
s 8136
= 8623 147
refl 8622
law 8625
subst 8624 12 7544 8546 8626
= 8620 147
refl 8619
law 8629
subst 8628 10 12 261 8630
subst 8621 8622 8603 8627 8631
addS 9 0
law 8633
subst 8618 8619 8603 8632 8634
intro 8635
gen 8636
mp 8606 8616 8637
gen 8638
mp 15 8601 8639
intro 8640
+ 1 147
= 8642 147
imp 6 8643
all 8644
ind 6
mp 786 8646 1153
+ 1 9
= 8648 0
s 5
s 1878
= 8651 147
refl 8650
law 8653
subst 8652 5 0 261 8654
addS 1 0
law 8656
subst 8649 8650 147 8655 8657
intro 8658
gen 8659
mp 8645 8647 8660
mp 7 8641 8661
intro 8662
gen 1532
mp 4 8663 8664"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (n3 = n1)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n3 = (Nat.succ n1))) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ n0)) → False)) → False) → (n4 = n2)) → ((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n4 = (Nat.succ n2))) → False)) → False) → ((n2 = (Nat.succ n1)) → (n4 = (Nat.succ n3)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (n3 = n1)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n3 = (Nat.succ n1)))) → ((((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ n0))) → (n4 = n2)) ∧ ((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n4 = (Nat.succ n2)))) → ((n2 = (Nat.succ n1)) → (n4 = (Nat.succ n3)))))))))) :=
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
