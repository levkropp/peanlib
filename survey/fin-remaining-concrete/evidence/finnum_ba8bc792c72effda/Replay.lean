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
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 0 10
v n1
= 2 12
imp 11 13
s 10
+ 15 2
= 16 4
imp 17 6
all 18
imp 19 6
s 12
+ 21 2
= 22 4
imp 23 6
all 24
imp 25 6
* 4 2
+ 27 12
= 28 0
imp 29 6
all 30
imp 31 6
imp 32 6
imp 26 33
imp 34 6
imp 20 35
imp 36 6
imp 14 37
imp 38 6
imp 39 13
imp 9 40
all 41
all 42
all 43"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 5 1
= 25 5
imp 87 76
all 88
imp 89 76
imp 86 90
all 91
all 92
v n3
+ 94 1
= 95 17
imp 96 76
all 97
imp 98 76
= 95 5
imp 100 76
all 101
imp 102 76
imp 90 103
imp 99 104
all 105
all 106
all 107
v n4
+ 109 1
= 110 94
imp 111 76
all 112
imp 113 76
+ 109 17
+ 115 1
+ 94 5
= 116 117
imp 118 76
all 119
imp 120 76
imp 90 121
imp 114 122
all 123
all 124
all 125
all 126
* 109 17
+ 128 1
* 94 5
= 129 130
imp 131 76
all 132
imp 133 76
imp 90 134
imp 114 135
all 136
all 137
all 138
all 139
s 17
+ 141 1
= 142 6
imp 143 76
all 144
imp 145 76
imp 90 146
all 147
all 148
= 7 5
imp 150 76
all 151
imp 152 76
imp 153 76
all 154
= 142 5
imp 156 76
all 157
imp 158 76
imp 86 76
imp 159 160
all 161
all 162
= 1 0
imp 164 76
s 1
= 5 166
imp 167 76
all 168
imp 169 76
imp 165 170
all 171
imp 90 76
= 8 17
imp 174 76
all 175
imp 176 76
imp 173 177
all 178
all 179
imp 160 159
imp 90 181
all 182
all 183
imp 177 86
imp 90 185
all 186
all 187
s 0
+ 189 1
= 190 5
imp 191 76
all 192
imp 193 76
imp 194 170
all 195
= 7 17
imp 197 76
all 198
imp 199 76
imp 173 200
all 201
all 202
s 109
+ 204 1
v n5
s 206
= 205 207
imp 208 76
all 209
imp 210 76
* 204 5
+ 212 94
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 177
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 94
+ 227 1
= 228 206
imp 229 76
all 230
imp 231 76
* 109 94
+ 233 17
= 234 206
imp 235 76
imp 232 236
imp 237 76
= 7 206
imp 239 76
all 240
imp 241 76
* 109 5
+ 243 1
= 244 206
imp 245 76
imp 242 246
imp 247 76
= 94 5
= 17 1
imp 250 76
imp 249 251
imp 252 76
imp 248 253
imp 238 254
all 255
all 256
all 257
all 258
all 259
all 260
= 17 0
= 5 94
imp 262 263
= 190 94
imp 265 76
all 266
imp 267 76
= 142 94
imp 269 76
all 270
imp 271 76
* 94 1
+ 273 17
= 274 109
imp 275 76
all 276
imp 277 76
imp 278 76
imp 272 279
imp 280 76
imp 268 281
imp 282 76
imp 264 283
imp 284 76
= 1 94
imp 262 286
= 7 94
imp 288 76
all 289
imp 290 76
+ 273 5
= 292 109
imp 293 76
all 294
imp 295 76
imp 296 76
imp 291 297
imp 298 76
imp 268 299
imp 300 76
imp 287 301
imp 302 76
imp 303 86
imp 285 304
all 305
all 306
all 307
all 308
= 5 5
imp 262 310
= 274 17
imp 312 76
all 313
imp 314 76
imp 315 76
imp 272 316
imp 317 76
imp 268 318
imp 319 76
imp 311 320
imp 321 76
= 1 5
imp 262 323
= 292 17
imp 325 76
all 326
imp 327 76
imp 328 76
imp 291 329
imp 330 76
imp 268 331
imp 332 76
imp 324 333
imp 334 76
= 94 0
= 5 17
imp 336 337
= 190 109
imp 339 76
all 340
imp 341 76
= 142 109
imp 343 76
all 344
imp 345 76
* 109 1
+ 347 17
= 348 94
imp 349 76
all 350
imp 351 76
imp 352 76
imp 346 353
imp 354 76
imp 342 355
imp 356 76
imp 338 357
imp 358 76
= 1 17
imp 336 360
= 7 109
imp 362 76
all 363
imp 364 76
+ 347 5
= 366 94
imp 367 76
all 368
imp 369 76
imp 370 76
imp 365 371
imp 372 76
imp 342 373
imp 374 76
imp 361 375
imp 376 76
imp 377 86
imp 359 378
= 109 0
imp 380 263
= 190 206
imp 382 76
all 383
imp 384 76
= 142 206
imp 386 76
all 387
imp 388 76
* 206 1
+ 390 17
= 391 109
imp 392 76
all 393
imp 394 76
imp 395 76
imp 389 396
imp 397 76
imp 385 398
imp 399 76
imp 381 400
imp 401 76
imp 380 286
+ 390 5
= 404 109
imp 405 76
all 406
imp 407 76
imp 408 76
imp 242 409
imp 410 76
imp 385 411
imp 412 76
imp 403 413
imp 414 76
imp 415 86
imp 402 416
all 417
= 5 109
imp 262 419
= 274 206
imp 421 76
all 422
imp 423 76
imp 424 76
imp 272 425
imp 426 76
imp 268 427
imp 428 76
imp 420 429
imp 430 76
= 1 109
imp 262 432
= 292 206
imp 434 76
all 435
imp 436 76
imp 437 76
imp 291 438
imp 439 76
imp 268 440
imp 441 76
imp 433 442
imp 443 76
imp 444 86
imp 431 445
all 446
all 447
hyp
spec 308 5 449
spec 448 17 450
spec 418 1 451
spec 379 5 452
mp 335 453 449
mp 322 454 449
intro 455
refl 5
law 457
intro 458
mp 311 449 459
mp 272 449 449
* 17 0
+ 462 5
= 463 5
spec 313 0 449
* 94 0
+ 466 17
= 467 1
+ 0 5
spec 3 5 449
= 467 42
mul0 17
law 472
refl 463
law 474
subst 471 462 0 473 475
subst 468 469 5 470 476
mp 464 465 477
intro 478
mp 315 461 479
intro 480
intro 481
mp 319 460 482
intro 483
mp 322 456 484
intro 485
intro 486
gen 487
gen 488
gen 489
intro 490
imp 262 76
= 228 109
imp 493 76
all 494
imp 495 76
imp 496 276
imp 497 76
= 348 206
imp 499 76
all 500
imp 501 76
imp 502 76
imp 346 503
imp 504 76
= 94 17
imp 232 500
imp 507 76
imp 506 76
imp 86 509
= 205 206
imp 511 76
all 512
imp 513 76
+ 243 94
= 515 206
imp 516 76
imp 514 517
imp 518 76
+ 207 1
v n6
= 520 521
imp 522 76
all 523
imp 524 76
* 206 17
+ 526 109
= 527 521
imp 528 76
imp 525 529
imp 530 76
= 7 521
imp 532 76
all 533
imp 534 76
* 206 5
+ 536 1
= 537 521
imp 538 76
imp 535 539
imp 540 76
= 109 1
imp 542 76
imp 37 543
imp 544 76
imp 541 545
imp 531 546
s 521
+ 548 1
v n7
= 549 550
imp 551 76
all 552
imp 553 76
* 521 94
+ 555 206
= 556 550
imp 557 76
imp 554 558
imp 559 76
= 7 550
imp 561 76
all 562
imp 563 76
* 521 5
+ 565 1
= 566 550
imp 567 76
imp 564 568
imp 569 76
= 206 1
imp 571 76
imp 249 572
imp 573 76
imp 570 574
imp 560 575
all 576
v n8
= 228 578
imp 579 76
all 580
imp 581 76
* 550 109
+ 583 17
= 584 578
imp 585 76
imp 582 586
imp 587 76
= 7 578
imp 589 76
all 590
imp 591 76
* 550 5
+ 593 1
= 594 578
imp 595 76
imp 592 596
imp 597 76
= 109 5
imp 599 251
imp 600 76
imp 598 601
imp 588 602
all 603
all 604
v n9
= 228 606
imp 607 76
all 608
imp 609 76
* 578 94
+ 611 17
= 612 606
imp 613 76
imp 610 614
imp 615 76
= 7 606
imp 617 76
all 618
imp 619 76
* 578 5
+ 621 1
= 622 606
imp 623 76
imp 620 624
imp 625 76
imp 626 253
imp 616 627
all 628
all 629
all 630
v n10
= 234 632
imp 633 76
imp 232 634
imp 635 76
= 244 632
imp 637 76
imp 242 638
imp 639 76
imp 640 253
imp 636 641
all 642
all 643
all 644
all 645
spec 260 206 449
spec 646 109 647
spec 631 5 648
spec 605 94 649
spec 577 1 650
spec 547 17 651
mp 519 652 449
mp 508 653 449
mp 506 449 449
intro 655
intro 656
mp 510 654 657
intro 658
dne 659
intro 660
mp 232 449 449
mp 499 662 449
intro 663
mp 508 661 664
mp 506 449 665
intro 666
gen 667
mp 501 449 668
intro 669
dne 670
intro 671
mp 502 449 449
intro 673
intro 674
mp 504 449 675
intro 676
dne 677
mp 502 672 678
intro 679
mp 346 449 449
intro 681
intro 682
mp 504 449 683
intro 684
dne 685
mp 346 680 686
intro 687
imp 336 419
imp 342 505
imp 690 76
imp 689 691
mp 690 449 449
intro 693
intro 694
mp 692 449 695
intro 696
dne 697
= 0 94
imp 699 76
= 2 109
imp 701 76
all 702
imp 703 76
= 0 1
imp 705 76
imp 706 194
imp 84 707
spec 183 0 449
spec 708 94 709
spec 84 94 449
mp 704 710 711
refl 0
law 713
subst 164 0 94 449 714
mp 336 449 715
intro 716
mp 700 712 717
mp 342 698 718
mp 505 688 719
intro 720
mp 496 449 449
mp 275 722 449
intro 723
mp 498 721 724
mp 37 449 725
intro 726
gen 727
mp 277 449 728
intro 729
dne 730
intro 731
mp 278 449 449
intro 733
intro 734
mp 280 449 735
intro 736
dne 737
mp 278 732 738
intro 739
intro 461
intro 741
mp 280 449 742
intro 743
dne 744
mp 272 740 745
intro 746
mp 282 449 449
intro 748
intro 749
mp 284 449 750
intro 751
dne 752
= 0 17
imp 754 76
= 2 94
imp 756 76
all 757
imp 758 76
spec 708 17 709
spec 84 17 449
mp 759 760 761
subst 164 0 17 449 714
mp 262 449 763
intro 764
mp 755 762 765
mp 268 753 766
mp 281 747 767
mp 86 449 768
intro 769
mp 287 449 449
intro 771
intro 772
mp 302 449 773
intro 774
dne 775
mp 262 776 449
refl 1
law 778
subst 323 1 94 777 779
mp 264 449 449
intro 781
intro 782
mp 284 449 783
intro 784
dne 785
mp 262 786 449
subst 250 94 1 780 787
mp 86 449 788
intro 789
mp 492 770 790
intro 791
dne 792
intro 793
intro 794
gen 795
gen 796
gen 797
gen 798
mp 309 491 799
intro 800
= 206 166
imp 802 76
all 803
spec 195 109 449
= 190 227
imp 806 76
all 807
imp 808 76
= 190 204
imp 810 76
all 811
imp 812 76
= 205 5
imp 814 76
all 815
imp 816 76
imp 817 194
imp 813 818
= 190 17
imp 820 76
all 821
imp 822 76
imp 90 194
imp 823 824
all 825
spec 107 189 449
spec 826 141 827
spec 819 109 828
= 190 6
imp 830 76
all 831
imp 832 76
imp 84 833
spec 148 0 449
spec 834 17 835
mp 759 836 761
mp 809 829 837
intro 662
intro 839
mp 237 449 840
intro 841
dne 842
mp 232 838 843
mp 385 805 844
= 109 17
imp 249 76
imp 846 847
imp 848 76
= 205 6
imp 850 76
all 851
imp 852 76
* 166 109
+ 854 94
= 855 521
imp 856 76
imp 853 857
imp 858 76
* 166 17
+ 860 5
= 861 521
imp 862 76
imp 146 863
imp 864 76
= 95 206
imp 866 76
all 867
imp 868 76
+ 206 1
= 870 94
imp 871 76
all 872
imp 873 76
+ 521 1
= 875 5
imp 876 76
all 877
imp 878 76
= 8 521
imp 880 76
all 881
imp 882 76
imp 883 571
imp 879 884
spec 187 109 449
spec 885 17 886
= 228 141
imp 888 76
all 889
imp 890 76
* 6 94
+ 892 17
= 893 550
+ 51 109
= 895 550
= 8 109
imp 897 76
all 898
imp 899 76
imp 896 900
imp 894 901
imp 891 902
= 205 227
imp 904 76
all 905
imp 906 76
* 141 5
+ 908 94
= 909 578
* 141 1
+ 911 206
= 912 578
imp 913 177
imp 910 914
imp 907 915
all 916
= 520 204
imp 918 76
all 919
imp 920 76
* 227 5
+ 922 109
= 923 606
* 227 1
+ 925 17
= 926 606
imp 927 177
imp 924 928
imp 921 929
all 930
all 931
= 213 632
= 216 632
imp 934 177
imp 933 935
imp 211 936
all 937
all 938
all 939
v n11
= 213 941
= 216 941
imp 943 177
imp 942 944
imp 211 945
all 946
all 947
all 948
all 949
spec 225 521 449
spec 950 1 951
spec 940 5 952
spec 932 94 953
spec 917 17 954
spec 903 109 955
mp 146 956 449
mp 862 957 449
mp 856 958 449
mp 874 887 959
= 520 141
imp 961 76
all 962
imp 963 76
* 6 206
+ 965 109
= 966 550
+ 51 17
= 968 550
imp 969 883
imp 967 970
imp 964 971
= 549 227
imp 973 76
all 974
imp 975 76
+ 908 206
= 977 578
+ 911 94
= 979 578
imp 980 177
imp 978 981
imp 976 982
all 983
s 550
+ 985 1
= 986 204
imp 987 76
all 988
imp 989 76
+ 922 521
= 991 606
imp 992 928
imp 990 993
all 994
all 995
spec 940 94 952
spec 996 5 997
spec 984 109 998
spec 972 17 999
mp 853 1000 449
mp 856 1001 449
mp 862 1002 449
mp 869 960 1003
mp 846 449 1004
+ 854 5
= 855 1006
+ 1 109
= 1008 42
imp 1009 846
+ 1 206
= 1011 13
= 206 5
imp 1012 1013
all 1014
spec 46 94 449
spec 1015 5 1016
spec 1010 854 1017
= 966 1
= 550 1
= 893 968
= 1 206
refl 109
law 1023
subst 1022 109 17 1004 1024
refl 861
law 1026
subst 1021 17 109 1025 1027
= 1 893
subst 1029 861 521 449 1027
subst 1020 861 1006 1028 1030
subst 1019 521 1006 1031 449
mp 1007 1018 1032
mp 249 1005 1033
intro 1034
intro 1035
mp 862 449 449
intro 1037
intro 1038
mp 864 449 1039
intro 1040
dne 1041
mp 862 1036 1042
intro 1043
mp 146 449 449
intro 1045
intro 1046
mp 864 449 1047
intro 1048
dne 1049
mp 146 1044 1050
intro 1051
= 228 5
imp 1053 76
all 1054
imp 1055 76
* 1 94
+ 1057 17
= 1058 550
imp 1059 76
imp 1056 1060
imp 1061 76
subst 1062 206 166 449 449
mp 865 1052 1063
intro 1064
mp 856 449 449
intro 1066
intro 1067
mp 858 449 1068
intro 1069
dne 1070
mp 856 1065 1071
intro 1072
mp 853 449 449
intro 1074
intro 1075
mp 858 449 1076
intro 1077
dne 1078
mp 853 1073 1079
intro 1080
= 520 5
imp 1082 76
all 1083
imp 1084 76
* 1 206
+ 1086 109
= 1087 550
imp 1088 76
imp 1085 1089
imp 1090 76
subst 1091 206 166 449 449
mp 859 1081 1092
mp 849 449 1093
intro 1094
gen 1095
mp 804 845 1096
intro 1097
dne 1098
intro 1099
intro 1100
gen 1101
gen 1102
gen 1103
gen 1104
gen 1105
gen 1106
mp 261 801 1107
intro 1108
* 207 17
+ 1110 109
s 1111
+ 1112 1
= 1113 1111
imp 1114 76
all 1115
imp 1116 76
spec 154 213 449
* 207 5
+ 1119 94
+ 1120 1
= 1121 1111
imp 1122 76
all 1123
imp 1124 76
= 1113 1120
imp 1126 76
all 1127
imp 1128 76
* 548 94
+ 1130 206
s 1131
+ 1132 1
* 548 17
+ 1134 109
= 1133 1135
imp 1136 76
all 1137
imp 1138 76
+ 1135 1
= 1140 5
imp 1141 76
all 1142
imp 1143 76
= 1133 5
imp 1145 76
all 1146
imp 1147 76
imp 1144 1148
imp 1139 1149
* 985 109
+ 1151 521
s 1152
+ 1153 1
= 1154 17
imp 1155 76
all 1156
imp 1157 76
= 1154 5
imp 1159 76
all 1160
imp 1161 76
imp 90 1162
imp 1158 1163
all 1164
s 213
spec 107 1166 449
spec 1165 216 1167
spec 1150 213 1168
+ 1110 207
+ 1170 1
= 1171 1120
imp 1172 76
all 1173
imp 1174 76
= 1113 1170
imp 1176 76
all 1177
imp 1178 76
+ 1130 548
= 1133 1180
imp 1181 76
all 1182
imp 1183 76
+ 1180 1
= 1185 5
imp 1186 76
all 1187
imp 1188 76
imp 1189 1148
imp 1184 1190
+ 212 204
spec 1165 1192 1167
spec 1191 216 1193
+ 1110 204
+ 1195 1
= 1196 1170
imp 1197 76
all 1198
imp 1199 76
= 1113 1195
imp 1201 76
all 1202
imp 1203 76
+ 1130 207
= 1133 1205
imp 1206 76
all 1207
imp 1208 76
+ 1205 1
= 1210 5
imp 1211 76
all 1212
imp 1213 76
imp 1214 1148
imp 1209 1215
+ 212 227
spec 1165 1217 1167
spec 1216 1192 1218
= 1166 1217
= 1112 1
imp 1221 1148
spec 92 1166 449
spec 1222 1217 1223
= 1 1195
addS 212 94
law 1226
refl 1217
law 1228
subst 1225 1217 1166 1227 1229
mp 1220 1224 1230
mp 1204 1219 1231
+ 1110 1
= 1233 1110
imp 1234 76
all 1235
imp 1236 76
+ 1130 1
= 1238 1130
imp 1239 76
all 1240
imp 1241 76
+ 1130 5
= 1210 1243
imp 1244 76
all 1245
imp 1246 76
imp 1085 1247
imp 1242 1248
+ 1151 1
= 1250 1151
imp 1251 76
all 1252
imp 1253 76
+ 1151 17
+ 1255 1
+ 1151 5
= 1256 1257
imp 1258 76
all 1259
imp 1260 76
imp 90 1261
imp 1254 1262
all 1263
s 578
* 1265 206
+ 1266 1
= 1267 94
imp 1268 76
all 1269
imp 1270 76
+ 1266 17
+ 1272 1
= 1273 117
imp 1274 76
all 1275
imp 1276 76
imp 90 1277
imp 1271 1278
all 1279
all 1280
spec 126 212 449
spec 1281 212 1282
spec 1264 227 1283
spec 1249 204 1284
spec 79 212 449
mp 1237 1285 1286
mp 211 1287 449
mp 1200 1232 1288
mp 1179 1194 1289
+ 1119 1
= 1291 1120
imp 1292 76
all 1293
imp 1294 76
= 1171 1119
imp 1296 76
all 1297
imp 1298 76
= 1185 1134
imp 1300 76
all 1301
imp 1302 76
+ 1134 1
= 1304 5
imp 1305 76
all 1306
imp 1307 76
imp 1308 1189
imp 1303 1309
+ 1151 985
+ 1311 1
= 1312 17
imp 1313 76
all 1314
imp 1315 76
= 1312 5
imp 1317 76
all 1318
imp 1319 76
imp 90 1320
imp 1316 1321
all 1322
spec 107 1192 449
spec 1323 215 1324
spec 1310 216 1325
* 207 141
+ 1327 1
= 1328 1119
imp 1329 76
all 1330
imp 1331 76
= 1171 1327
imp 1333 76
all 1334
imp 1335 76
* 548 227
= 1185 1337
imp 1338 76
all 1339
imp 1340 76
+ 1337 1
= 1342 5
imp 1343 76
all 1344
imp 1345 76
imp 1346 1189
imp 1341 1347
* 204 6
spec 1323 1349 1324
spec 1348 215 1350
= 1192 1349
= 1170 1
imp 1353 1189
spec 92 1192 449
spec 1354 1349 1355
= 1 1327
mulS 204 5
law 1358
refl 1349
law 1360
subst 1357 1349 1192 1359 1361
mp 1352 1356 1362
mp 1336 1351 1363
= 520 207
imp 1365 76
all 1366
imp 1367 76
= 549 548
imp 1369 76
all 1370
imp 1371 76
* 548 5
= 1342 1373
imp 1374 76
all 1375
imp 1376 76
imp 1056 1377
imp 1372 1378
= 986 985
imp 1380 76
all 1381
imp 1382 76
* 985 17
+ 1384 1
* 985 5
= 1385 1386
imp 1387 76
all 1388
imp 1389 76
imp 90 1390
imp 1383 1391
all 1392
+ 1265 1
= 1394 94
imp 1395 76
all 1396
imp 1397 76
* 1265 17
+ 1399 1
= 1400 130
imp 1401 76
all 1402
imp 1403 76
imp 90 1404
imp 1398 1405
all 1406
all 1407
spec 139 204 449
spec 1408 204 1409
spec 1393 6 1410
spec 1379 1 1411
spec 79 204 449
mp 1368 1412 1413
mp 159 1414 449
mp 1332 1364 1415
mp 1299 1326 1416
= 216 216
spec 1293 17 449
refl 216
law 1420
mp 1418 1419 1421
intro 1422
mp 1295 1417 1423
mp 1175 1290 1424
mp 1129 1169 1425
= 216 213
= 1120 1
imp 1428 1144
spec 92 216 449
spec 1429 213 1430
= 1 1111
refl 213
law 1433
subst 1432 213 206 449 1434
subst 1428 206 213 1435 449
mp 1427 1431 1436
mp 1125 1426 1437
mp 1117 1118 1438
intro 1439
imp 177 76
spec 202 1 449
spec 201 5 1442
mp 1441 1443 449
mp 159 1440 1444
intro 1445
dne 1446
intro 1447
intro 1448
intro 1449
gen 1450
gen 1451
gen 1452
gen 1453
gen 1454
gen 1455
mp 226 1109 1456
intro 1457
imp 323 76
spec 183 1 449
spec 182 5 1460
imp 103 76
= 8 94
imp 1463 76
all 1464
imp 1465 76
imp 1462 1466
spec 179 5 449
spec 1467 1 1468
mp 173 1469 449
mp 177 1461 1470
imp 250 103
spec 92 5 449
spec 1472 1 1473
subst 323 1 5 449 779
mp 86 1474 1475
mp 90 449 1476
intro 1477
mp 1459 1471 1478
intro 1479
gen 1480
gen 1481
mp 203 1458 1482
intro 1483
spec 171 1 449
imp 194 706
spec 162 0 449
spec 1486 1 1487
mp 194 1488 449
subst 323 1 0 449 779
mp 705 1489 1490
intro 1491
mp 165 1485 1492
intro 1493
gen 1494
mp 196 1484 1495
intro 1496
= 142 17
imp 1498 76
all 1499
imp 1500 76
spec 154 5 449
= 228 17
imp 1503 76
all 1504
imp 1505 76
imp 90 1056
imp 1506 1507
= 205 17
imp 1509 76
all 1510
imp 1511 76
imp 90 817
imp 1512 1513
all 1514
spec 107 6 449
spec 1515 1 1516
spec 1508 5 1517
imp 251 1056
imp 103 1519
spec 183 5 449
spec 1520 1 1521
mp 90 1522 449
mp 160 1523 449
mp 159 1518 1524
mp 177 1525 449
mp 1501 1502 1526
intro 1527
dne 1528
intro 1529
intro 1530
gen 1531
gen 1532
mp 188 1497 1533
intro 1534
mp 165 1485 449
= 205 94
imp 1537 76
all 1538
imp 1539 76
spec 1538 1 449
+ 204 5
= 1542 1
= 1 115
refl 117
law 1545
subst 1544 117 17 449 1546
refl 17
law 1548
subst 286 17 117 1547 1549
= 1542 110
subst 360 5 166 449 458
+ 1 94
+ 189 1553
+ 94 166
+ 109 6
= 1 1556
= 1556 1
+ 94 190
+ 189 5
+ 109 1560
= 1561 1
+ 189 95
+ 109 5
+ 189 1564
= 1565 190
= 110 1008
spec 15 94 449
spec 1567 1 1568
refl 1563
law 1570
subst 1566 95 1553 1569 1571
+ 109 190
+ 189 110
= 1573 1574
+ 206 8
+ 5 870
= 1576 1577
all 1578
spec 34 94 449
spec 1579 189 1580
spec 1575 1 1581
subst 1562 1563 1554 1572 1582
= 1556 110
= 6 1
+ 1 189
spec 15 1 449
spec 14 189 1587
+ 5 189
= 1 1589
= 1589 1
+ 1 0
s 1592
+ 5 0
s 1594
= 1595 166
add0 1
law 1597
refl 1593
law 1599
subst 1596 1592 1 1598 1600
addS 1 0
law 1602
subst 1591 1593 166 1601 1603
refl 1586
law 1605
subst 1590 1586 166 1604 1606
subst 1585 1586 190 1588 1607
refl 1555
law 1609
subst 1584 166 190 1608 1610
subst 1558 1559 1554 1583 1611
subst 1557 1555 1554 1612 1610
+ 189 94
+ 1614 1
+ 189 109
+ 1616 5
= 1617 1
+ 1616 1
= 1619 1574
+ 1560 1
+ 189 8
= 1621 1622
all 1623
spec 23 189 449
spec 1624 94 1625
spec 1620 1 1626
subst 1618 1563 1554 1572 1627
= 1542 13
= 204 1
+ 94 189
spec 1567 189 1568
+ 109 189
= 1 1633
= 1633 1
+ 94 0
s 1636
+ 109 0
s 1638
= 1639 166
add0 94
law 1641
refl 1637
law 1643
subst 1640 1636 94 1642 1644
addS 94 0
law 1646
subst 1635 1637 227 1645 1647
refl 1631
law 1649
subst 1634 1631 227 1648 1650
subst 1630 1631 1614 1632 1651
refl 228
law 1653
subst 1629 227 1614 1652 1654
subst 1543 1615 1554 1628 1655
subst 1543 1554 1555 1613 1656
subst 1551 166 5 1552 1657
subst 1543 117 17 1550 1658
mp 1503 1541 1659
intro 1660
mp 1540 449 1661
intro 1662
gen 1663
mp 169 1536 1664
intro 1665
dne 1666
mp 1506 449 1667
intro 1668
= 94 1
= 94 95
= 1 1636
+ 17 0
add0 17
law 1674
refl 1673
law 1676
subst 1672 1673 17 1675 1677
subst 1671 0 1 1490 1678
subst 1670 25 5 449 1679
mp 37 449 1680
intro 1681
dne 1682
mp 1506 449 1683
intro 1684
mp 165 1669 1685
intro 1686
dne 1687
mp 1506 449 1688
intro 1689
gen 1690
mp 89 449 1691
intro 1692
dne 1693
intro 1694
intro 1695
gen 1696
gen 1697
mp 184 1535 1698
intro 1699
imp 159 76
= 8 141
imp 1702 76
all 1703
imp 1704 76
imp 1701 1705
all 1706
imp 179 1707
all 1708
imp 84 76
= 8 0
imp 1711 76
all 1712
imp 1713 76
imp 1710 1714
all 1715
ind 179
spec 84 1 449
mp 84 449 1718
intro 1719
dne 1720
intro 1721
gen 1722
mp 1716 1717 1723
= 25 227
imp 1725 76
all 1726
imp 1727 76
= 8 204
imp 1729 76
all 1730
imp 1731 76
spec 148 1 449
spec 147 17 1733
= 110 5
imp 1735 76
all 1736
imp 1737 76
imp 1738 76
imp 1739 900
spec 1740 1 449
imp 1738 853
spec 148 17 449
spec 1742 1 1743
mp 103 1744 449
subst 817 166 5 1552 1745
mp 1506 449 1746
intro 1747
mp 1462 1741 1748
mp 1466 1734 1749
subst 1732 166 5 1552 1750
mp 1728 449 1751
intro 1752
gen 1753
mp 169 1536 1754
intro 1755
dne 1756
mp 1705 449 1757
intro 1758
= 8 227
imp 1760 76
all 1761
imp 1762 76
spec 84 6 449
subst 1763 0 1 1490 1764
mp 1705 449 1765
intro 1766
mp 165 1759 1767
intro 1768
dne 1769
intro 1770
gen 1771
intro 1772
gen 1773
mp 1709 1724 1774
mp 180 1700 1775
intro 1776
= 166 0
imp 1778 76
= 6 166
imp 1780 76
all 1781
imp 1782 76
imp 1779 1783
imp 171 1784
all 1785
= 0 0
imp 1787 76
= 0 166
imp 1789 76
all 1790
imp 1791 76
imp 1788 1792
ind 171
mp 1787 449 714
intro 1795
dne 1796
intro 1797
mp 1793 1794 1798
= 166 166
spec 1781 1 449
refl 166
law 1802
mp 1800 1801 1803
intro 1804
intro 1805
intro 1806
gen 1807
mp 1786 1799 1808
mp 172 1777 1809
intro 1810
mp 159 1518 449
spec 92 1 449
spec 91 5 1813
subst 360 5 1 449 458
mp 323 1814 1815
mp 177 1812 1816
mp 1501 1502 1817
intro 1818
intro 1819
gen 1820
gen 1821
mp 163 1811 1822
intro 1823
nz 1
law 1825
+ 5 166
= 1827 1594
+ 1 6
= 1829 1592
= 6 0
imp 1830 1831
+ 1 141
= 1833 13
= 141 5
imp 1834 1835
all 1836
spec 46 166 449
spec 1837 0 1838
spec 1832 5 1839
+ 17 6
= 1841 1
+ 141 5
= 1843 1
= 1 1673
add0 5
law 1846
refl 1594
law 1848
subst 1845 1594 5 1847 1849
subst 1844 5 1594 1850 449
+ 189 13
= 1 1843
+ 189 17
+ 1854 5
= 1855 1
+ 189 18
= 1857 190
= 25 42
spec 15 5 449
spec 1859 1 1860
refl 1622
law 1862
subst 1858 8 13 1861 1863
+ 1854 1
+ 189 25
= 1865 1866
spec 1624 5 1625
spec 1867 1 1868
subst 1856 1622 1852 1864 1869
= 1843 13
= 141 1
spec 1859 189 1860
+ 17 189
= 1 1874
= 1874 1
s 1673
= 1877 166
refl 1595
law 1879
subst 1878 1594 5 1847 1880
addS 5 0
law 1882
subst 1876 1595 6 1881 1883
refl 1589
law 1885
subst 1875 1589 6 1884 1886
subst 1872 1589 1560 1873 1887
refl 7
law 1889
subst 1871 6 1560 1888 1890
subst 1844 1621 1852 1870 1891
subst 1853 7 1852 1892 1890
+ 5 190
+ 17 1560
= 1895 1
+ 17 190
= 1897 1866
+ 94 8
+ 5 95
= 1899 1900
all 1901
spec 34 5 449
spec 1902 189 1903
spec 1898 1 1904
subst 1896 1622 1852 1864 1905
= 1841 25
refl 1827
law 1908
subst 1907 166 190 1608 1909
subst 1842 1894 1852 1906 1910
subst 1842 1852 7 1893 1911
subst 1842 7 1594 1851 1912
mp 1828 1840 1913
mp 1778 1826 1914
mp 76 449 1915
intro 1916
gen 1917
mp 152 449 1918
intro 1919
dne 1920
intro 1921
gen 1922
mp 155 1824 1923
intro 1924
spec 889 1 449
+ 227 5
= 1927 166
= 1 117
refl 25
law 1930
subst 1929 25 5 449 1931
subst 360 5 25 1932 458
= 1927 1
+ 189 42
s 25
s 117
= 1 1937
= 1937 1
+ 42 189
+ 5 94
+ 1941 189
= 1942 1
+ 1 1854
= 1894 1622
spec 34 1 449
spec 33 189 1946
spec 1945 17 1947
+ 1 1874
+ 5 1631
= 1950 8
= 95 1553
spec 15 17 449
spec 1952 189 1953
refl 1949
law 1955
subst 1951 1874 1854 1954 1956
+ 1941 1
= 1958 1900
spec 23 1 449
spec 22 17 1960
spec 1959 189 1961
subst 1943 1949 1944 1957 1962
subst 1943 1944 1935 1948 1963
s 42
= 1 1942
+ 42 0
s 1967
+ 1941 0
s 1969
= 1970 166
add0 42
law 1972
refl 1968
law 1974
subst 1971 1967 42 1973 1975
addS 42 0
law 1977
subst 1943 1968 1965 1976 1978
refl 1940
law 1980
subst 1966 1940 1965 1979 1981
= 1937 166
spec 1952 1 1953
refl 1936
law 1985
subst 1983 25 42 1984 1986
subst 1939 1965 1940 1982 1987
subst 1939 1940 1935 1964 1988
subst 1938 1936 1935 1989 1986
+ 1614 5
= 1991 1
+ 189 117
= 1993 190
refl 1866
law 1995
subst 1994 25 42 1984 1996
= 1615 1563
spec 1624 17 1625
spec 1998 1 1999
subst 1992 1866 1935 1997 2000
= 1927 13
= 227 1
= 1 1631
= 1631 1
= 1637 166
refl 1877
law 2007
subst 2006 1673 17 1675 2008
addS 17 0
law 2010
subst 2005 1877 141 2009 2011
refl 1874
law 2013
subst 2004 1874 141 2012 2014
subst 2003 1874 1854 1954 2015
refl 142
law 2017
subst 2002 141 1854 2016 2018
subst 1934 1865 1935 2001 2019
subst 1934 1935 1936 1990 2020
subst 1928 25 5 1933 2021
mp 143 1926 2022
intro 2023
mp 891 449 2024
intro 2025
gen 2026
mp 89 449 2027
intro 2028
dne 2029
intro 2030
gen 2031
gen 2032
mp 149 1925 2033
intro 2034
* 206 94
+ 2036 1
= 2037 128
imp 2038 76
all 2039
imp 2040 76
* 521 109
+ 2042 1
= 2043 2036
imp 2044 76
all 2045
imp 2046 76
* 5 94
+ 2048 347
+ 2036 2049
= 2050 128
spec 2045 2049 449
* 17 109
+ 2053 57
+ 2042 2054
= 2055 1057
+ 206 5
+ 521 17
= 1 2058
refl 2057
law 2060
subst 2059 2057 109 449 2061
subst 1022 109 2057 2062 1024
* 2058 5
+ 2053 2064
+ 2042 2065
* 2058 1
= 2066 2067
= 1 1564
refl 95
law 2070
subst 2069 95 17 449 2071
subst 286 17 95 2072 1549
= 2066 1
* 94 206
+ 2048 2075
+ 1086 2076
+ 57 2077
* 2057 95
* 2058 1564
= 1 2080
= 2080 1
+ 5 206
* 2083 1553
+ 17 521
+ 5 109
* 2085 2086
= 2087 1
+ 57 2048
+ 1086 2075
+ 2089 2090
* 5 17
+ 2092 2053
* 5 521
* 109 521
+ 2094 2095
+ 2093 2096
= 2097 1
+ 2048 2090
+ 57 2099
+ 2053 2096
+ 2092 2101
+ 2092 1
= 2102 2103
+ 2094 1
+ 2053 2105
+ 2053 1
+ 2094 2107
= 2106 2108
+ 2075 8
+ 2075 1
+ 5 2111
= 2110 2112
all 2113
spec 34 2048 449
spec 2114 1086 2115
spec 2109 2075 2116
refl 2100
law 2118
subst 2104 2099 2077 2117 2119
+ 2093 1
+ 2092 2107
= 2121 2122
* 17 94
+ 2124 5
+ 2125 1
+ 2124 8
= 2126 2127
all 2128
spec 23 57 449
spec 2129 2048 2130
spec 2123 2090 2131
subst 2098 2100 2078 2120 2132
* 5 1553
* 206 1553
+ 2134 2135
* 17 2086
* 521 2086
+ 2137 2138
= 2139 1
+ 2089 2135
+ 2093 2138
= 2142 2121
= 2138 1
+ 390 2036
+ 565 2042
= 2146 1
+ 1086 2036
+ 2094 2042
= 2149 2105
* 521 1
* 1 521
= 2151 2152
spec 59 206 449
spec 2153 94 2154
refl 2148
law 2156
subst 2150 2036 2075 2155 2157
+ 1 2042
= 2146 2159
spec 2153 1 2154
refl 2145
law 2162
subst 2160 390 1086 2161 2163
subst 2147 2148 2090 2158 2164
* 521 8
+ 565 2151
= 2166 2167
* 550 8
* 550 1
+ 593 2170
= 2169 2171
all 2172
spec 67 206 449
spec 2173 1 2174
spec 2168 94 2175
subst 2144 2145 2090 2165 2176
refl 2141
law 2178
subst 2143 2135 2090 2177 2179
+ 1 2138
= 2139 2181
= 2137 1
+ 52 2048
+ 62 2053
+ 1 2053
= 2185 2186
* 1 17
= 63 2188
spec 59 5 449
spec 2189 1 2190
refl 2184
law 2192
subst 2187 52 57 2191 2193
* 94 8
+ 130 273
= 2195 2196
all 2197
spec 67 5 449
spec 2198 1 2199
spec 65 94 2200
subst 2183 2184 2089 2194 2201
refl 2136
law 2203
subst 2182 2134 2089 2202 2204
subst 2140 2141 2091 2180 2205
* 2085 1
+ 63 2151
= 2207 2208
* 117 1
+ 273 52
= 2210 2211
all 2212
spec 73 5 449
spec 2213 206 2214
spec 2209 1553 2215
subst 2088 2136 2091 2206 2216
subst 2088 2091 2078 2133 2217
* 2083 95
* 2085 1564
= 2220 2207
refl 2219
law 2222
subst 2221 95 1553 1569 2223
* 1 1564
= 2080 2225
+ 1 521
= 875 2227
spec 15 206 449
spec 2228 5 2229
refl 2079
law 2231
subst 2226 2057 2083 2230 2232
subst 2082 2219 2084 2224 2233
subst 2082 2084 2078 2218 2234
subst 2081 2079 2078 2235 2232
+ 1086 2048
+ 57 2237
+ 2075 2238
+ 2094 2053
+ 2092 2240
+ 2095 2241
= 2242 1
+ 2075 2237
+ 57 2244
+ 2095 2240
+ 2092 2246
= 2247 2103
= 2246 1
+ 2075 2048
+ 1086 2250
+ 2095 2053
+ 2094 2252
= 2253 2105
+ 2095 1
+ 1 2095
= 2255 2256
spec 15 2075 449
spec 2257 2048 2258
refl 2251
law 2260
subst 2254 2250 2076 2259 2261
+ 2095 2105
+ 2094 2255
= 2263 2264
* 206 550
+ 2266 8
+ 2266 1
+ 5 2268
= 2267 2269
all 2270
spec 34 2075 449
spec 2271 1086 2272
spec 2265 2048 2273
subst 2249 2251 2077 2262 2274
refl 2245
law 2276
subst 2248 2244 2077 2275 2277
+ 2095 2103
+ 2092 2255
= 2279 2280
spec 2271 57 2272
spec 2281 2237 2282
subst 2243 2245 2078 2278 2283
* 2057 1
+ 2048 2285
+ 2075 2286
+ 2095 2065
= 2288 2255
= 2065 1
+ 57 1086
+ 2048 2291
+ 2092 2094
+ 2053 2293
= 2294 1
+ 2048 1086
+ 57 2296
+ 2053 2094
+ 2092 2298
= 2299 2103
= 2107 2186
spec 15 2048 449
spec 2301 1086 2302
refl 2297
law 2304
subst 2300 2296 2237 2303 2305
+ 2053 2103
= 2307 2122
spec 2114 57 2115
spec 2308 1086 2309
subst 2295 2297 2238 2306 2310
= 2065 2107
= 2064 1
* 2083 1
* 2085 5
= 2315 1
+ 52 390
+ 62 565
= 2318 1
+ 57 390
+ 2092 565
= 2321 2103
refl 2320
law 2323
subst 2322 390 1086 2161 2324
+ 1 565
= 2318 2326
refl 2317
law 2328
subst 2327 52 57 2191 2329
subst 2319 2320 2291 2325 2330
spec 2209 1 2215
subst 2316 2317 2291 2331 2332
= 2064 57
refl 2285
law 2335
subst 2334 2057 2083 2230 2336
subst 2313 2314 2291 2333 2337
refl 2286
law 2339
subst 2312 2285 2291 2338 2340
subst 2290 2292 2238 2311 2341
refl 2287
law 2343
subst 2289 2286 2238 2342 2344
+ 1 2065
= 2066 2346
+ 2036 2286
refl 2348
law 2349
subst 2347 2036 2075 2155 2350
subst 2074 2287 2239 2345 2351
subst 2074 2239 2078 2284 2352
subst 2074 2078 2079 2236 2353
subst 2068 95 17 2073 2354
subst 2056 2057 109 2063 2355
mp 2051 2052 2356
intro 2357
mp 2047 449 2358
intro 2359
gen 2360
mp 98 449 2361
intro 2362
dne 2363
mp 2041 449 2364
intro 2365
gen 2366
mp 113 449 2367
intro 2368
dne 2369
intro 2370
intro 2371
gen 2372
gen 2373
gen 2374
gen 2375
mp 140 2035 2376
intro 2377
+ 206 94
+ 2379 1
= 2380 115
imp 2381 76
all 2382
imp 2383 76
+ 521 109
+ 2385 1
= 2386 2379
imp 2387 76
all 2388
imp 2389 76
+ 2379 8
= 2391 115
spec 2388 8 449
+ 2385 18
= 2394 1553
+ 2058 1
= 2394 2396
= 2394 1
+ 94 206
+ 5 2399
+ 1 2400
+ 2057 95
+ 2058 1564
= 1 2403
= 2403 1
+ 2083 1553
+ 2085 2086
= 2407 1
+ 1 2399
+ 5 2409
spec 1902 1 1903
spec 32 2399 2411
+ 206 1553
+ 5 2413
+ 521 2086
+ 17 2415
= 2416 25
= 2415 1
+ 1 2379
+ 5 2385
= 2420 8
spec 2228 94 2229
refl 2419
law 2423
subst 2421 2379 2399 2422 2424
+ 521 8
+ 5 875
= 2426 2427
+ 550 8
+ 550 1
+ 5 2430
= 2429 2431
all 2432
spec 34 206 449
spec 2433 1 2434
spec 2428 94 2435
subst 2418 2419 2409 2425 2436
refl 2414
law 2438
subst 2417 2413 2409 2437 2439
+ 2085 1
+ 17 875
= 2441 2442
+ 117 1
= 2444 1899
all 2445
spec 23 5 449
spec 2446 206 2447
spec 2443 1553 2448
subst 2408 2414 2410 2440 2449
subst 2408 2410 2401 2412 2450
+ 2083 95
+ 2085 1564
= 2453 2441
refl 2452
law 2455
subst 2454 95 1553 1569 2456
+ 1 1564
= 2403 2458
refl 2402
law 2460
subst 2459 2057 2083 2230 2461
subst 2405 2452 2406 2457 2462
subst 2405 2406 2401 2451 2463
subst 2404 2402 2401 2464 2461
+ 2399 13
+ 109 521
+ 5 17
+ 2467 2468
= 2469 1
+ 1 2083
+ 94 2471
+ 5 2085
+ 109 2473
= 2474 1
+ 94 2083
+ 1 2476
+ 109 2085
+ 5 2478
= 2479 8
+ 109 25
+ 17 110
= 2481 2482
spec 1579 5 1580
spec 2483 206 2484
refl 2477
law 2486
subst 2480 2476 2400 2485 2487
+ 109 8
+ 5 110
= 2489 2490
spec 1579 1 1580
spec 2491 2083 2492
subst 2475 2477 2401 2488 2493
+ 206 13
+ 94 2495
+ 521 2468
+ 109 2497
= 2498 110
= 2497 1
+ 1 2057
+ 5 2058
= 2502 8
refl 2501
law 2504
subst 2503 2057 2083 2230 2505
spec 2428 5 2435
subst 2500 2501 2471 2506 2507
refl 2496
law 2509
subst 2499 2495 2471 2508 2510
+ 2467 1
+ 109 875
= 2512 2513
+ 2057 1
= 2515 1576
all 2516
spec 23 94 449
spec 2517 206 2518
spec 2514 13 2519
subst 2470 2496 2472 2511 2520
subst 2470 2472 2401 2494 2521
+ 2399 8
+ 2467 18
= 2524 2512
refl 2523
law 2526
subst 2525 8 13 1861 2527
+ 1 18
= 2394 2529
refl 2391
law 2531
subst 2530 2379 2399 2422 2532
subst 2398 2523 2466 2528 2533
subst 2398 2466 2401 2522 2534
subst 2398 2401 2402 2465 2535
subst 2397 95 17 2073 2536
subst 2395 2057 109 2063 2537
mp 2392 2393 2538
intro 2539
mp 2390 449 2540
intro 2541
gen 2542
mp 98 449 2543
intro 2544
dne 2545
mp 2384 449 2546
intro 2547
gen 2548
mp 113 449 2549
intro 2550
dne 2551
intro 2552
intro 2553
gen 2554
gen 2555
gen 2556
gen 2557
mp 127 2378 2558
intro 2559
= 110 17
imp 2561 76
all 2562
imp 2563 76
= 2489 17
spec 872 8 449
+ 206 18
= 2567 1
= 2567 13
+ 206 17
= 1 2570
refl 1564
law 2572
subst 2571 1564 94 449 2573
refl 94
law 2575
subst 432 94 1564 2574 2576
+ 1 2086
+ 1564 1
+ 2570 5
= 1 2580
= 2580 1
+ 2086 1
+ 17 206
+ 2584 5
= 2585 1
+ 5 1008
spec 32 109 2411
+ 17 2057
= 2589 25
= 870 1011
spec 15 109 449
spec 2591 1 2592
refl 2490
law 2594
subst 2590 110 1008 2593 2595
+ 2584 1
+ 17 870
= 2597 2598
spec 2446 109 2447
spec 2599 1 2600
subst 2586 2490 2587 2596 2601
subst 2586 2587 2578 2588 2602
= 2580 13
spec 2591 5 2592
refl 2579
law 2606
subst 2604 1564 2086 2605 2607
subst 2582 2583 2578 2603 2608
subst 2581 2579 2578 2609 2607
+ 109 13
+ 206 2468
= 2612 1
+ 5 2570
= 2614 8
refl 2458
law 2616
subst 2615 1564 2086 2605 2617
all 2428
spec 34 109 449
spec 2619 1 2620
spec 1578 5 2621
subst 2613 2458 2578 2618 2622
= 2567 870
refl 2489
law 2625
subst 2624 8 13 1861 2626
subst 2568 2611 2578 2623 2627
subst 2568 2578 2579 2610 2628
subst 2569 1564 94 2577 2629
subst 2568 95 17 2073 2630
mp 2565 2566 2631
intro 2632
mp 874 449 2633
intro 2634
gen 2635
mp 98 449 2636
intro 2637
dne 2638
mp 2564 449 2639
intro 2640
gen 2641
mp 98 449 2642
intro 2643
dne 2644
intro 2645
intro 2646
gen 2647
gen 2648
gen 2649
mp 108 2560 2650
intro 2651
= 1594 1
spec 88 0 449
= 1673 1
subst 2655 5 1 449 1847
mp 2653 2654 2656
intro 2657
intro 2658
gen 2659
gen 2660
mp 93 2652 2661
intro 2662
spec 82 1 449
spec 3 1 449
mp 3 2664 2665
intro 2666
gen 2667
mp 85 2663 2668
intro 2669
= 1592 1
spec 77 0 449
mp 2671 2672 1598
intro 2673
gen 2674
mp 80 2670 2675
intro 2676
+ 94 17
* 2678 5
= 2679 1
* 1 18
* 5 2678
= 2682 1
+ 2188 57
+ 2048 2092
= 2685 1
+ 63 57
+ 130 2092
+ 130 1
= 2688 2689
spec 59 1 449
spec 58 5 2691
refl 2687
law 2693
subst 2690 57 52 2692 2694
+ 1 2092
= 2685 2696
spec 58 17 2691
refl 2684
law 2699
subst 2697 2188 63 2698 2700
subst 2686 2687 70 2695 2701
* 5 95
+ 2048 52
= 2703 2704
spec 67 1 449
spec 66 17 2706
spec 2705 5 2707
subst 2683 2684 70 2702 2708
* 2678 1
* 1 2678
= 2710 2711
spec 59 18 449
spec 2712 1 2713
subst 2680 2681 70 2709 2714
gen 2715
gen 2716
gen 2717
mp 74 2677 2718
intro 2719
* 17 1827
* 17 166
+ 62 2722
= 2721 2723
imp 65 2724
all 2725
* 5 1592
* 5 0
+ 52 2728
= 2727 2729
ind 65
* 17 1594
= 2732 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 2736 2737
= 1 462
mul0 5
law 2740
refl 2728
law 2742
subst 2739 2728 0 2741 2743
refl 2735
law 2745
subst 2738 0 2728 2744 2746
= 1 2736
add0 52
law 2749
subst 2748 2735 52 2750 2746
subst 2734 2735 2729 2747 2751
= 2732 63
refl 2727
law 2754
subst 2753 1592 1 1598 2755
subst 2733 52 2729 2752 2756
mp 2730 2731 2757
* 94 1841
= 2759 1
* 17 9
s 18
* 94 2762
= 2763 1
+ 61 17
* 94 18
+ 2766 94
= 2767 1
+ 64 17
* 94 17
+ 2770 130
+ 2771 94
= 2772 1
+ 63 17
+ 62 2774
+ 130 94
+ 2770 2776
+ 2770 1
= 2777 2778
* 94 6
= 1 2780
mulS 17 1
law 2782
refl 2722
law 2784
subst 2781 2722 2774 2783 2785
refl 2775
law 2787
subst 2779 2774 2722 2786 2788
+ 2771 1
+ 2770 2689
= 2790 2791
+ 233 5
+ 2793 1
+ 233 8
= 2794 2795
all 2796
spec 23 62 449
spec 2797 63 2798
spec 2792 17 2799
subst 2773 2775 2723 2789 2800
= 2767 1553
refl 2765
law 2803
subst 2802 61 64 449 2804
subst 2768 2769 2723 2801 2805
mulS 17 8
law 2807
subst 2764 2765 2723 2806 2808
= 2759 273
addS 5 1
law 2811
refl 2721
law 2813
subst 2810 1827 9 2812 2814
subst 2760 2761 2723 2809 2815
intro 2816
gen 2817
mp 2726 2758 2818
gen 2819
gen 2820
mp 68 2720 2821
intro 2822
* 5 166
* 166 5
= 2824 2825
imp 58 2826
all 2827
* 1 0
= 2829 48
ind 58
= 2728 1
* 0 5
= 1 2833
spec 49 1 449
refl 48
law 2836
subst 2834 48 0 2835 2837
mul0 1
law 2839
subst 2832 0 48 2838 2840
mp 2830 2831 2841
* 17 6
= 2843 1
+ 52 5
+ 62 17
= 2846 1
+ 57 5
* 6 17
= 1 2849
spec 55 1 449
spec 54 5 2851
refl 2825
law 2853
subst 2850 2825 2848 2852 2854
= 2846 42
refl 2845
law 2857
subst 2856 52 57 449 2858
subst 2847 2848 2825 2855 2859
mulS 5 1
law 2861
subst 2844 2845 2825 2860 2862
intro 2863
gen 2864
mp 2828 2842 2865
gen 2866
mp 60 2823 2867
intro 2868
* 6 166
+ 2824 166
= 2870 2871
imp 54 2872
all 2873
* 166 0
+ 2829 0
= 2875 2876
ind 54
* 6 0
= 2879 1
+ 2728 0
= 1 2881
add0 2829
law 2883
refl 2876
law 2885
subst 2882 2876 2829 2884 2886
= 1 2728
refl 2829
law 2889
subst 2888 2829 0 2840 2890
subst 705 2829 2876 2887 2891
mul0 166
law 2893
subst 2880 0 2876 2892 2894
mp 2877 2878 2895
* 141 6
= 2897 1
+ 51 6
+ 908 141
= 2900 1
+ 53 6
+ 62 5
+ 2903 141
= 2904 1
+ 53 5
s 2906
+ 2903 17
s 2908
= 2909 1
+ 2845 1
s 2911
+ 2846 5
s 2913
= 2914 1
+ 2845 166
+ 2846 6
= 2917 1829
= 1 2843
refl 2824
law 2920
subst 2919 2824 2845 2862 2921
refl 2916
law 2923
subst 2918 2845 2824 2922 2924
= 1 2917
addS 2845 1
law 2927
subst 2926 2916 2912 2928 2924
subst 2915 2916 2871 2925 2929
= 2909 166
+ 2903 1
+ 2737 5
= 2932 2933
+ 2770 5
+ 2935 1
+ 2778 5
= 2936 2937
all 2938
spec 29 52 449
spec 2939 1 2940
spec 2934 5 2941
refl 2907
law 2943
subst 2931 2906 2911 2942 2944
subst 2910 2912 2871 2930 2945
addS 53 5
law 2947
subst 2905 2907 2871 2946 2948
= 2900 1833
refl 2899
law 2951
subst 2950 51 53 449 2952
subst 2901 2902 2871 2949 2953
mulS 6 1
law 2955
subst 2898 2899 2871 2954 2956
intro 2957
gen 2958
mp 2874 2896 2959
gen 2960
mp 56 2869 2961
intro 2962
* 0 166
= 2964 0
imp 49 2965
all 2966
* 0 0
= 2968 0
ind 49
mul0 0
law 2971
mp 2969 2970 2972
* 0 6
= 2974 1
+ 48 0
+ 2833 0
= 2977 1
add0 48
law 2979
subst 2978 48 0 449 2980
mulS 0 1
law 2982
subst 2975 2976 0 2981 2983
intro 2984
gen 2985
mp 2967 2973 2986
mp 50 2963 2987
intro 2988
= 95 25
imp 2990 506
= 110 8
imp 2992 599
all 2993
spec 40 17 449
spec 2994 5 2995
spec 2991 1 2996
= 117 1
= 1941 1
spec 14 5 1587
subst 2999 13 8 3000 449
subst 2998 42 8 3001 1984
mp 36 2997 3002
intro 3003
gen 3004
gen 3005
gen 3006
mp 47 2989 3007
intro 3008
+ 17 166
= 3010 1827
imp 3011 37
imp 38 3012
all 3013
= 1594 1592
imp 3015 86
ind 38
subst 2655 1592 1 1598 449
subst 250 1594 1 3018 1850
intro 3019
mp 3016 3017 3020
= 1936 9
inj 25 8
law 3023
+ 94 6
= 3025 1
subst 3026 1827 9 2812 449
= 1 3025
addS 17 1
law 3029
refl 3010
law 3031
subst 3028 3010 1936 3030 3032
subst 1939 3010 9 3027 3033
mp 3022 3024 3034
mp 36 449 3035
intro 3036
intro 3037
gen 3038
mp 3014 3021 3039
gen 3040
gen 3041
mp 41 3009 3042
intro 3043
+ 94 18
= 3045 1
+ 2678 5
= 3047 1
+ 2468 1
+ 17 94
+ 3050 1
+ 17 95
= 3051 3052
spec 2446 17 2447
spec 3053 1 3054
= 3047 13
spec 1952 5 1953
refl 19
law 3058
subst 3056 18 2468 3057 3059
subst 3048 3049 31 3055 3060
= 1 3047
+ 2678 1
+ 94 25
= 3063 3064
= 2579 2489
all 3066
spec 23 17 449
spec 3067 5 3068
spec 3065 1 3069
subst 3062 19 20 3070 3059
subst 3046 19 31 3061 3071
gen 3072
gen 3073
gen 3074
mp 35 3044 3075
intro 3076
+ 17 13
+ 117 17
= 1 3079
spec 3067 1 3068
spec 2445 5 3081
refl 26
law 3083
subst 3080 26 3078 3082 3084
= 3045 95
refl 20
law 3087
subst 3086 8 13 1861 3088
subst 3046 3078 26 3085 3089
subst 3048 20 26 3090 3070
gen 3091
gen 3092
gen 3093
mp 30 3077 3094
intro 3095
+ 18 166
+ 17 1827
= 3097 3098
imp 21 3099
all 3100
+ 8 0
+ 5 1592
= 3102 3103
ind 21
+ 18 0
= 3106 1
= 18 25
= 1 1594
refl 1592
law 3110
subst 3109 1592 1 1598 3111
refl 8
law 3113
subst 3108 1 1592 3112 3114
add0 8
law 3116
subst 3107 8 3103 3115 3117
mp 3104 3105 3118
+ 2678 6
= 3120 1
s 19
s 3047
= 3123 1
s 20
s 3045
= 3126 1
+ 17 9
+ 94 2762
= 3129 95
= 1 1841
subst 3131 1827 9 2812 1909
refl 3128
law 3133
subst 3130 9 1827 3132 3134
= 1 3129
addS 17 8
law 3137
subst 3136 3128 3125 3138 3134
subst 3127 3128 3098 3135 3139
= 3123 166
refl 3122
law 3142
subst 3141 19 20 449 3143
subst 3124 3125 3098 3140 3144
addS 18 1
law 3146
subst 3121 3122 3098 3145 3147
intro 3148
gen 3149
mp 3101 3119 3150
gen 3151
gen 3152
mp 24 3096 3153
intro 3154
+ 166 5
= 1827 3156
imp 14 3157
all 3158
= 1592 2
ind 14
= 1 469
refl 2
law 3163
subst 3162 2 1 2665 3164
subst 2653 1 2 3165 1598
mp 3160 3161 3166
= 2762 1
s 13
+ 6 17
= 1 3170
spec 11 1 449
spec 10 5 3172
refl 3156
law 3174
subst 3171 3156 3169 3173 3175
= 2762 166
refl 9
law 3178
subst 3177 8 13 449 3179
subst 3168 3169 3156 3176 3180
subst 1842 9 3156 3181 2812
intro 3182
gen 3183
mp 3159 3167 3184
gen 3185
mp 16 3155 3186
intro 3187
+ 6 166
s 1827
= 3189 3190
imp 10 3191
all 3192
+ 166 0
= 3194 1593
ind 10
+ 6 0
= 3197 1
subst 1780 1 1592 3112 1803
add0 166
law 3200
subst 3198 166 1593 3199 3201
mp 3195 3196 3202
+ 141 6
= 3204 1
s 7
s 1843
= 3207 1
s 9
s 2762
= 3210 166
refl 3209
law 3212
subst 3211 9 1827 3132 3213
= 3207 166
refl 3206
law 3216
subst 3215 7 9 449 3217
subst 3208 3209 3190 3214 3218
addS 6 1
law 3220
subst 3205 3206 3190 3219 3221
intro 3222
gen 3223
mp 3193 3203 3224
gen 3225
mp 12 3188 3226
intro 3227
+ 0 166
= 3229 166
imp 3 3230
all 3231
+ 0 0
= 3233 0
ind 3
add0 0
law 3236
mp 3234 3235 3237
+ 0 6
= 3239 1
s 2
s 469
= 3242 166
refl 3241
law 3244
subst 3243 2 1 449 3245
addS 0 1
law 3247
subst 3240 3241 166 3246 3248
intro 3249
gen 3250
mp 3232 3238 3251
mp 4 3228 3252"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 20
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 20 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((((n0 = 0) → (n2 = n1)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n0) → False)) → False) → ((((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((n0 * n3) + n2) = n1) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n1)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((((n0 = 0) → (n2 = n1)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) ∧ (∃ n3 : Nat, (((n0 * n3) + n2) = n1))))) → (n2 = n1)))))) :=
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
