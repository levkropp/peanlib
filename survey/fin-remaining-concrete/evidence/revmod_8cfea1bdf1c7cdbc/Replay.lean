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
  peanis_table% "v n7
v n4
+ 0 1
z
s 3
+ 2 4
v n8
= 5 6
v n6
v n5
+ 8 9
= 10 6
v n2
v n1
+ 12 13
+ 14 4
= 15 6
s 12
v n0
+ 17 18
v n9
= 19 20
bot
imp 21 22
all 23
imp 24 22
v n3
* 6 26
+ 27 12
+ 0 8
= 28 29
= 6 3
+ 9 1
= 18 32
imp 31 33
+ 4 18
= 35 20
imp 36 22
all 37
imp 38 22
s 13
+ 40 18
= 41 20
imp 42 22
all 43
imp 44 22
* 20 18
+ 46 13
= 47 10
imp 48 22
all 49
imp 50 22
imp 51 22
imp 45 52
imp 53 22
imp 39 54
imp 55 22
imp 34 56
imp 57 22
= 18 13
imp 58 59
imp 30 60
imp 25 61
imp 16 62
imp 11 63
imp 7 64
all 65
all 66
all 67
all 68
all 69
all 70
all 71
all 72
all 73"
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
* 0 54
= 55 0
all 56
* 54 0
= 58 0
all 59
* 9 0
* 8 0
+ 62 0
= 61 63
all 64
all 65
* 0 8
= 62 67
all 68
all 69
* 20 11
* 20 8
* 20 0
+ 72 73
= 71 74
all 75
all 76
all 77
* 21 0
+ 73 62
= 79 80
all 81
all 82
all 83
= 62 1
bot
imp 85 86
all 87
imp 88 86
all 89
= 11 8
imp 91 86
all 92
imp 93 86
all 94
= 5 8
imp 96 86
all 97
imp 98 86
all 99
= 11 9
imp 101 86
all 102
imp 103 86
all 104
= 8 0
= 28 8
imp 107 86
all 108
imp 109 86
imp 106 110
all 111
all 112
v n3
+ 114 0
= 115 20
imp 116 86
all 117
imp 118 86
= 115 8
imp 120 86
all 121
imp 122 86
imp 110 123
imp 119 124
all 125
all 126
all 127
v n4
+ 129 0
= 130 114
imp 131 86
all 132
imp 133 86
+ 129 20
+ 135 0
+ 114 8
= 136 137
imp 138 86
all 139
imp 140 86
imp 110 141
imp 134 142
all 143
all 144
all 145
all 146
* 129 20
+ 148 0
* 114 8
= 149 150
imp 151 86
all 152
imp 153 86
imp 110 154
imp 134 155
all 156
all 157
all 158
all 159
+ 137 0
= 161 21
imp 162 86
all 163
imp 164 86
imp 165 119
all 166
all 167
all 168
s 20
+ 170 0
= 171 9
imp 172 86
all 173
imp 174 86
imp 110 175
all 176
all 177
= 10 8
imp 179 86
all 180
imp 181 86
imp 182 86
all 183
= 171 8
imp 185 86
all 186
imp 187 86
imp 106 86
imp 188 189
all 190
all 191
= 0 1
imp 193 86
s 0
= 8 195
imp 196 86
all 197
imp 198 86
imp 194 199
all 200
imp 110 86
= 11 20
imp 203 86
all 204
imp 205 86
imp 202 206
all 207
all 208
imp 189 188
imp 110 210
all 211
all 212
imp 206 106
imp 110 214
all 215
all 216
+ 54 0
= 218 8
imp 219 86
all 220
imp 221 86
= 28 72
imp 223 86
all 224
imp 225 86
imp 222 226
all 227
all 228
= 73 8
imp 230 86
all 231
imp 232 86
imp 194 110
imp 233 234
all 235
all 236
= 11 1
imp 238 86
all 239
imp 240 86
imp 241 193
all 242
* 114 0
= 244 20
imp 245 86
all 246
imp 247 86
= 244 21
imp 249 86
all 250
imp 251 86
= 244 8
imp 253 86
all 254
imp 255 86
imp 252 256
imp 248 257
all 258
all 259
all 260
imp 252 248
imp 256 262
all 263
all 264
all 265
+ 20 150
+ 1 244
= 267 268
imp 269 86
all 270
imp 271 86
imp 272 86
all 273
imp 274 86
imp 275 233
all 276
all 277
+ 20 129
v n5
* 280 8
+ 279 281
+ 20 114
* 280 0
+ 283 284
= 282 285
imp 286 86
all 287
imp 288 86
imp 289 86
all 290
imp 291 86
+ 129 281
+ 114 284
= 293 294
imp 295 86
all 296
imp 297 86
imp 298 86
all 299
imp 300 86
imp 292 301
all 302
all 303
all 304
all 305
* 129 8
+ 114 307
* 129 0
+ 20 309
= 308 310
imp 311 86
all 312
imp 313 86
imp 314 86
all 315
imp 316 86
+ 20 307
+ 114 309
= 318 319
imp 320 86
all 321
imp 322 86
imp 323 86
all 324
imp 325 86
imp 317 326
all 327
all 328
all 329
imp 301 292
all 331
all 332
all 333
all 334
imp 233 275
all 336
all 337
+ 114 20
+ 339 309
= 308 340
imp 341 86
all 342
imp 343 86
imp 344 86
all 345
imp 346 86
imp 347 256
imp 256 347
imp 349 86
imp 348 350
imp 351 86
all 352
all 353
all 354
+ 283 0
= 356 8
imp 357 86
all 358
imp 359 86
imp 188 360
imp 317 361
all 362
all 363
all 364
= 10 20
imp 366 86
all 367
imp 368 86
imp 202 369
all 370
all 371
+ 8 114
= 171 373
imp 374 86
all 375
imp 376 86
imp 377 110
imp 317 378
all 379
all 380
all 381
= 171 114
imp 383 86
all 384
imp 385 86
= 10 114
imp 387 86
all 388
imp 389 86
imp 390 106
imp 386 391
imp 317 392
all 393
all 394
all 395
+ 114 281
+ 20 284
= 397 398
imp 399 86
all 400
imp 401 86
imp 402 86
all 403
imp 404 86
= 293 398
imp 406 86
all 407
imp 408 86
imp 409 86
all 410
imp 411 86
imp 405 412
imp 301 413
all 414
all 415
all 416
all 417
imp 222 199
all 419
= 218 9
imp 421 86
all 422
imp 423 86
all 424
s 114
= 10 426
imp 427 86
all 428
imp 429 86
* 426 0
+ 431 8
= 432 20
imp 433 86
all 434
imp 435 86
imp 436 86
imp 430 437
imp 438 86
imp 439 86
all 440
imp 441 86
all 442
all 443
+ 72 0
= 445 114
imp 446 86
imp 390 447
imp 448 86
imp 449 86
all 450
imp 451 86
imp 452 86
all 453
imp 454 86
imp 222 455
all 456
all 457
= 20 1
= 8 1
imp 459 460
= 218 114
imp 462 86
all 463
imp 464 86
= 10 129
imp 466 86
all 467
imp 468 86
* 114 20
+ 470 0
= 471 129
imp 472 86
imp 469 473
imp 474 86
imp 475 86
all 476
imp 477 86
imp 465 478
imp 479 86
imp 461 480
imp 481 86
imp 449 482
all 483
all 484
all 485
all 486
imp 460 193
= 218 20
imp 489 86
all 490
imp 491 86
imp 492 452
imp 493 86
imp 488 494
imp 495 86
imp 496 86
all 497
imp 498 86
all 499
all 500
s 129
+ 502 0
s 280
= 503 504
imp 505 86
all 506
imp 507 86
* 502 8
+ 509 114
= 510 280
* 502 0
+ 512 20
= 513 280
imp 514 206
imp 511 515
imp 508 516
all 517
all 518
all 519
all 520
all 521
all 522
+ 426 0
= 524 280
imp 525 86
all 526
imp 527 86
* 129 114
+ 529 20
= 530 280
imp 531 86
imp 528 532
imp 533 86
= 10 280
imp 535 86
all 536
imp 537 86
+ 307 0
= 539 280
imp 540 86
imp 538 541
imp 542 86
= 114 8
= 20 0
imp 545 86
imp 544 546
imp 547 86
imp 543 548
imp 534 549
all 550
all 551
all 552
all 553
all 554
all 555
= 0 114
imp 459 557
+ 244 8
= 559 129
imp 560 86
all 561
imp 562 86
imp 563 86
imp 390 564
imp 565 86
imp 465 566
imp 567 86
imp 558 568
imp 569 86
imp 570 449
imp 482 571
imp 465 572
all 573
all 574
all 575
all 576
imp 570 446
imp 482 578
all 579
all 580
all 581
all 582
= 0 20
imp 460 584
+ 73 8
= 586 114
imp 587 86
all 588
imp 589 86
imp 590 86
imp 369 591
imp 592 86
imp 492 593
imp 594 86
imp 585 595
imp 596 86
+ 129 244
= 267 598
imp 599 86
all 600
imp 601 86
imp 602 86
all 603
imp 604 86
imp 597 605
all 606
all 607
all 608
+ 20 244
= 267 610
imp 611 86
all 612
imp 613 86
imp 614 86
all 615
imp 616 86
all 617
all 618
* 1 8
+ 114 620
+ 20 51
= 621 622
imp 623 86
all 624
imp 625 86
imp 626 86
all 627
imp 628 86
imp 629 106
imp 106 629
imp 631 86
imp 630 632
imp 633 86
all 634
all 635
= 129 1
= 8 114
imp 637 638
= 218 280
imp 640 86
all 641
imp 642 86
= 171 280
imp 644 86
all 645
imp 646 86
+ 284 20
= 648 129
imp 649 86
all 650
imp 651 86
imp 652 86
imp 647 653
imp 654 86
imp 643 655
imp 656 86
imp 639 657
imp 658 86
imp 637 584
+ 284 8
= 661 114
imp 662 86
all 663
imp 664 86
imp 665 86
imp 538 666
imp 667 86
imp 643 668
imp 669 86
imp 660 670
imp 671 86
v n6
* 673 8
+ 280 674
* 673 0
+ 129 676
= 675 677
imp 678 86
all 679
imp 680 86
imp 681 86
all 682
imp 683 86
imp 684 106
imp 106 684
imp 686 86
imp 685 687
imp 688 86
imp 672 689
imp 659 690
all 691
all 692
all 693
all 694
all 695
imp 188 86
imp 697 206
all 698
all 699
= 339 11
imp 545 701
imp 544 702
all 703
all 704
all 705
all 706
= 195 218
all 708
* 1 20
+ 710 0
= 8 711
imp 106 712
all 713
all 714
all 715
+ 673 280
= 717 20
+ 129 114
= 719 8
+ 676 129
+ 284 114
+ 721 722
= 723 586
imp 720 724
imp 718 725
all 726
all 727
all 728
all 729
all 730
all 731
all 732
v n8
= 734 1
= 8 8
imp 735 736
v n9
= 218 738
imp 739 86
all 740
imp 741 86
= 171 738
imp 743 86
all 744
imp 745 86
* 738 0
+ 747 20
= 748 20
imp 749 86
all 750
imp 751 86
imp 752 86
imp 746 753
imp 754 86
imp 742 755
imp 756 86
imp 737 757
imp 758 86
v n7
+ 760 673
v n10
* 762 8
+ 761 763
* 762 0
+ 114 765
= 764 766
imp 767 86
all 768
imp 769 86
imp 770 86
all 771
imp 772 86
= 0 8
imp 773 774
imp 774 773
imp 776 86
imp 775 777
+ 280 129
= 0 779
imp 735 780
= 10 738
imp 782 86
all 783
imp 784 86
+ 747 8
= 786 717
imp 787 86
all 788
imp 789 86
imp 790 86
imp 785 791
imp 792 86
imp 742 793
imp 794 86
imp 781 795
imp 796 86
= 738 1
= 8 717
imp 798 799
= 218 762
imp 801 86
all 802
imp 803 86
= 171 762
imp 805 86
all 806
imp 807 86
+ 765 20
= 809 761
imp 810 86
all 811
imp 812 86
imp 813 86
imp 808 814
imp 815 86
imp 804 816
imp 817 86
imp 800 818
imp 819 86
imp 798 584
= 10 762
imp 822 86
all 823
imp 824 86
+ 765 8
= 826 114
imp 827 86
all 828
imp 829 86
imp 830 86
imp 825 831
imp 832 86
imp 804 833
imp 834 86
imp 821 835
imp 836 86
+ 734 760
v n11
* 839 8
+ 838 840
* 839 0
+ 129 842
= 841 843
imp 844 86
all 845
imp 846 86
imp 847 86
all 848
imp 849 86
imp 850 106
imp 106 850
imp 852 86
imp 851 853
imp 854 86
imp 837 855
imp 820 856
= 762 1
= 8 761
imp 858 859
= 218 839
imp 861 86
all 862
imp 863 86
= 171 839
imp 865 86
all 866
imp 867 86
+ 842 20
= 869 838
imp 870 86
all 871
imp 872 86
imp 873 86
imp 868 874
imp 875 86
imp 864 876
imp 877 86
imp 860 878
imp 879 86
imp 858 557
= 10 839
imp 882 86
all 883
imp 884 86
+ 842 8
= 886 129
imp 887 86
all 888
imp 889 86
imp 890 86
imp 885 891
imp 892 86
imp 864 893
imp 894 86
imp 881 895
imp 896 86
+ 738 734
v n12
* 899 8
+ 898 900
* 899 0
+ 280 902
= 901 903
imp 904 86
all 905
imp 906 86
imp 907 86
all 908
imp 909 86
imp 910 106
imp 106 910
imp 912 86
imp 911 913
imp 914 86
imp 897 915
imp 880 916
all 917
= 839 1
= 8 838
imp 919 920
= 218 899
imp 922 86
all 923
imp 924 86
= 171 899
imp 926 86
all 927
imp 928 86
+ 902 20
= 930 898
imp 931 86
all 932
imp 933 86
imp 934 86
imp 929 935
imp 936 86
imp 925 937
imp 938 86
imp 921 939
imp 940 86
imp 919 584
= 10 899
imp 943 86
all 944
imp 945 86
+ 902 8
= 947 114
imp 948 86
all 949
imp 950 86
imp 951 86
imp 946 952
imp 953 86
imp 925 954
imp 955 86
imp 942 956
imp 957 86
+ 762 738
v n13
* 960 8
+ 959 961
* 960 0
+ 129 963
= 962 964
imp 965 86
all 966
imp 967 86
imp 968 86
all 969
imp 970 86
imp 971 106
imp 106 971
imp 973 86
imp 972 974
imp 975 86
imp 958 976
imp 941 977
all 978
all 979
= 899 1
imp 981 638
= 218 960
imp 983 86
all 984
imp 985 86
= 171 960
imp 987 86
all 988
imp 989 86
+ 963 20
= 991 129
imp 992 86
all 993
imp 994 86
imp 995 86
imp 990 996
imp 997 86
imp 986 998
imp 999 86
imp 982 1000
imp 1001 86
imp 981 584
= 10 960
imp 1004 86
all 1005
imp 1006 86
+ 963 8
= 1008 114
imp 1009 86
all 1010
imp 1011 86
imp 1012 86
imp 1007 1013
imp 1014 86
imp 986 1015
imp 1016 86
imp 1003 1017
imp 1018 86
v n14
* 1020 8
+ 280 1021
* 1020 0
+ 129 1023
= 1022 1024
imp 1025 86
all 1026
imp 1027 86
imp 1028 86
all 1029
imp 1030 86
imp 1031 106
imp 106 1031
imp 1033 86
imp 1032 1034
imp 1035 86
imp 1019 1036
imp 1002 1037
all 1038
all 1039
all 1040
hyp
spec 695 734 1042
spec 1041 779 1043
spec 980 8 1044
spec 918 0 1045
spec 857 8 1046
mp 797 1047 1042
mp 759 1048 1042
mp 775 1042 1042
intro 1050
intro 1051
mp 778 1049 1052
intro 1053
dne 1054
* 734 114
+ 779 1056
+ 8 734
= 1057 1058
* 738 129
+ 717 1060
+ 20 747
= 1061 1062
imp 1063 86
all 1064
imp 1065 86
spec 771 114 1042
* 734 54
+ 8 1068
= 1057 1069
spec 1064 54 1042
= 1061 0
* 738 54
+ 20 1073
= 0 1074
= 1074 28
spec 56 734 1042
refl 1069
law 1078
subst 1076 1068 734 1077 1079
subst 1075 1069 1058 1080 1079
subst 1072 1058 1069 1081 1042
mp 1070 1071 1082
intro 1083
mp 1066 1067 1084
intro 1085
intro 1086
+ 1056 20
= 1088 761
+ 21 54
= 1090 734
= 717 734
+ 760 129
+ 1093 54
= 1094 734
+ 0 280
+ 1096 54
= 1097 738
= 761 738
+ 339 54
= 1100 738
+ 1060 114
+ 0 760
= 1102 1103
+ 20 738
= 1061 1105
imp 1104 1106
imp 1101 1107
imp 1099 1108
imp 1098 1109
+ 16 54
= 1111 762
= 838 762
+ 719 54
= 1114 762
* 762 280
+ 1116 129
+ 0 734
= 1117 1118
+ 760 8
+ 1120 1116
+ 114 762
= 1121 1122
imp 1119 1123
imp 1115 1124
imp 1113 1125
imp 1112 1126
all 1127
= 1111 20
= 898 20
+ 779 54
= 1131 20
* 839 673
+ 1133 280
+ 0 738
= 1134 1135
+ 734 8
+ 1137 1133
= 1138 135
imp 1136 1139
imp 1132 1140
imp 1130 1141
imp 1129 1142
all 1143
all 1144
+ 114 738
= 1146 20
+ 717 54
= 1148 20
* 899 760
+ 1150 673
+ 0 114
= 1151 1152
+ 738 8
+ 1154 1150
+ 280 20
= 1155 1156
imp 1153 1157
imp 1149 1158
imp 1147 1159
imp 1129 1160
all 1161
all 1162
all 1163
+ 114 129
= 1165 20
+ 761 54
= 1167 20
* 960 734
+ 1169 760
= 1170 1152
+ 129 8
+ 1172 1169
+ 673 20
= 1173 1174
imp 1171 1175
imp 1168 1176
imp 1166 1177
imp 1129 1178
all 1179
all 1180
all 1181
all 1182
+ 280 760
+ 1184 54
= 1185 20
* 1020 738
+ 1187 280
= 1188 1152
+ 1172 1187
+ 760 20
= 1190 1191
imp 1189 1192
imp 1186 1193
imp 1166 1194
imp 1129 1195
all 1196
all 1197
all 1198
all 1199
all 1200
+ 280 673
+ 1202 54
= 1203 20
v n15
* 1205 762
+ 1206 280
= 1207 1152
+ 1172 1206
= 1209 1174
imp 1208 1210
imp 1204 1211
imp 1166 1212
imp 1129 1213
all 1214
all 1215
all 1216
all 1217
all 1218
all 1219
+ 760 280
= 1221 1152
+ 1172 760
= 1223 1174
imp 1222 1224
imp 1204 1225
imp 1166 1226
imp 1129 1227
all 1228
all 1229
all 1230
all 1231
all 1232
all 1233
all 1234
+ 760 114
+ 1236 0
+ 1156 734
= 1237 1238
imp 1239 86
all 1240
imp 1241 86
+ 1238 0
= 1243 1236
imp 1244 86
all 1245
imp 1246 86
+ 673 114
+ 1248 738
+ 1249 0
= 1250 8
imp 1251 86
all 1252
imp 1253 86
= 11 1249
imp 1255 86
all 1256
imp 1257 86
= 1238 0
imp 1258 1259
imp 1254 1260
spec 216 1223 1042
spec 1261 1174 1262
s 1236
+ 1264 0
= 1265 1238
imp 1266 86
all 1267
imp 1268 86
imp 1269 86
+ 734 129
s 1271
+ 1272 0
= 1273 8
imp 1274 86
all 1275
imp 1276 86
imp 1277 86
= 11 1271
imp 1279 86
all 1280
imp 1281 86
imp 1278 1282
spec 699 1174 1042
spec 1283 1223 1284
+ 114 114
+ 673 760
+ 1287 54
+ 1286 1288
+ 8 129
+ 1289 1290
+ 1291 1238
s 1292
+ 1293 0
= 1294 1292
imp 1295 86
all 1296
imp 1297 86
+ 20 20
+ 1299 1203
+ 1300 1152
+ 1301 1223
spec 183 1302 1042
+ 8 20
+ 1304 54
+ 129 280
+ 1305 1306
+ 1307 114
+ 734 673
+ 1308 1309
+ 1310 1264
+ 1311 0
= 1312 1292
imp 1313 86
all 1314
imp 1315 86
= 1294 1311
imp 1317 86
all 1318
imp 1319 86
+ 129 129
+ 760 734
+ 1322 54
+ 1321 1323
+ 20 280
+ 1324 1325
+ 1326 1249
s 1327
+ 1328 0
+ 283 54
+ 1330 1202
+ 1331 129
+ 738 760
+ 1332 1333
+ 1334 1272
= 1329 1335
imp 1336 86
all 1337
imp 1338 86
+ 1335 0
= 1340 8
imp 1341 86
all 1342
imp 1343 86
= 1329 8
imp 1345 86
all 1346
imp 1347 86
imp 1344 1348
imp 1339 1349
+ 280 280
+ 734 738
+ 1352 54
+ 1351 1353
+ 114 673
+ 1354 1355
+ 1093 762
+ 1356 1357
s 1358
+ 1359 0
= 1360 20
imp 1361 86
all 1362
imp 1363 86
= 1360 8
imp 1365 86
all 1366
imp 1367 86
imp 110 1368
imp 1364 1369
all 1370
+ 1111 1165
+ 1372 20
+ 1373 1221
s 1174
+ 1374 1375
s 1302
spec 127 1377 1042
spec 1371 1376 1378
spec 1350 1302 1379
+ 1377 1
= 1381 1376
spec 1318 1 1042
+ 1293 1
= 1384 0
* 54 8
s 54
* 1387 20
* 54 114
* 54 129
* 54 280
* 54 673
* 54 760
+ 1393 1387
+ 1392 1394
+ 1391 1395
+ 1390 1396
+ 1389 1397
+ 1388 1398
+ 1386 1399
+ 58 1400
= 0 1311
= 1311 0
* 54 20
* 1 673
+ 1393 54
+ 1405 1406
+ 1391 1407
+ 1390 1408
+ 1389 1409
+ 1404 1410
+ 1386 1411
+ 58 1412
* 1 114
* 1 129
* 1 280
* 1 760
+ 1417 54
+ 1392 1418
+ 1416 1419
+ 1415 1420
+ 1414 1421
+ 1404 1422
+ 620 1423
+ 51 1424
+ 1413 1425
+ 1412 1424
= 1427 1400
+ 54 1
= 1429 54
* 54 734
+ 1431 54
+ 1417 1432
+ 1392 1433
+ 1391 1434
+ 1390 1435
+ 1389 1436
+ 1404 1437
* 1 734
+ 1439 54
+ 1393 1440
+ 1405 1441
+ 1416 1442
+ 1415 1443
+ 1389 1444
+ 710 1445
+ 1438 1446
* 1387 114
+ 1431 1387
+ 1393 1449
+ 1392 1450
+ 1391 1451
+ 1390 1452
+ 1448 1453
+ 1404 1454
= 1447 1455
+ 58 1438
+ 51 1446
+ 1457 1458
+ 58 1455
= 1459 1460
imp 1456 1461
imp 1430 1462
* 54 738
+ 1464 54
+ 1439 1465
+ 1393 1466
+ 1392 1467
+ 1391 1468
+ 1390 1469
+ 1389 1470
* 1 738
+ 1472 54
+ 1431 1473
+ 1417 1474
+ 1405 1475
+ 1416 1476
+ 1390 1477
+ 1414 1478
+ 1471 1479
= 1480 8
+ 58 1471
+ 51 1479
+ 1482 1483
+ 58 8
= 1484 1485
imp 1481 1486
imp 1430 1487
all 1488
= 1429 20
* 54 762
+ 1491 54
+ 1472 1492
+ 1431 1493
+ 1393 1494
+ 1392 1495
+ 1391 1496
+ 1390 1497
* 1 762
+ 1499 54
+ 1464 1500
+ 1439 1501
+ 1417 1502
+ 1405 1503
+ 1391 1504
+ 1415 1505
+ 1498 1506
= 1507 8
+ 58 1498
+ 51 1506
+ 1509 1510
= 1511 586
imp 1508 1512
imp 1490 1513
all 1514
all 1515
* 54 839
+ 1517 54
+ 1499 1518
+ 1464 1519
+ 1431 1520
+ 1393 1521
+ 1392 1522
+ 1391 1523
+ 1524 114
= 1525 8
+ 58 1524
+ 51 114
+ 1527 1528
= 1529 586
imp 1526 1530
imp 1490 1531
all 1532
all 1533
all 1534
+ 58 129
+ 1536 1528
= 1537 586
imp 720 1538
imp 1490 1539
all 1540
all 1541
all 1542
all 1543
+ 54 280
= 1545 20
+ 1536 722
= 1547 586
imp 720 1548
imp 1546 1549
all 1550
all 1551
all 1552
all 1553
all 1554
spec 732 54 1042
spec 1555 1 1556
spec 1544 1412 1557
spec 1535 1424 1558
spec 1516 54 1559
spec 1489 1400 1560
spec 1463 0 1561
spec 3 54 1042
mp 1430 1562 1563
+ 1411 1423
= 1565 1399
+ 1437 1445
= 1567 1454
+ 58 1437
+ 51 1445
+ 1569 1570
+ 58 1454
= 1571 1572
imp 1568 1573
imp 1430 1574
+ 1470 1478
= 1576 8
+ 58 1470
+ 51 1478
+ 1578 1579
= 1580 1485
imp 1577 1581
imp 1430 1582
all 1583
+ 1497 1505
= 1585 8
+ 58 1497
+ 51 1505
+ 1587 1588
= 1589 586
imp 1586 1590
imp 1490 1591
all 1592
all 1593
+ 1523 114
= 1595 8
+ 58 1523
+ 1597 1528
= 1598 586
imp 1596 1599
imp 1490 1600
all 1601
all 1602
all 1603
spec 1544 1411 1557
spec 1604 1423 1605
spec 1594 54 1606
spec 1584 1399 1607
spec 1575 8 1608
mp 1430 1609 1563
+ 1410 1422
= 1611 1398
+ 54 54
= 1613 1387
+ 1436 1444
= 1615 1453
+ 58 1436
+ 58 1444
+ 1617 1618
* 1387 0
+ 1620 1453
= 1619 1621
imp 1616 1622
imp 1614 1623
+ 1469 1477
= 1625 8
+ 58 1469
+ 58 1477
+ 1627 1628
+ 1620 8
= 1629 1630
imp 1626 1631
imp 1614 1632
all 1633
= 1613 20
+ 1496 1504
= 1636 8
+ 58 1496
+ 58 1504
+ 1638 1639
= 1640 586
imp 1637 1641
imp 1635 1642
all 1643
all 1644
+ 1522 114
= 1646 8
+ 58 1522
+ 58 114
+ 1648 1649
= 1650 586
imp 1647 1651
imp 1635 1652
all 1653
all 1654
all 1655
+ 1536 1649
= 1657 586
imp 720 1658
imp 1635 1659
all 1660
all 1661
all 1662
all 1663
spec 1555 54 1556
spec 1664 1410 1665
spec 1656 1422 1666
spec 1645 1387 1667
spec 1634 1398 1668
spec 1624 20 1669
= 1613 0
s 1429
= 1672 195
refl 1672
law 1674
subst 1673 1429 54 1563 1675
addS 54 1
law 1677
subst 1671 1672 1387 1676 1678
mp 1614 1670 1679
+ 1409 1421
= 1681 1397
+ 1435 1443
= 1683 1452
+ 58 1435
+ 51 1443
+ 1685 1686
+ 58 1452
= 1687 1688
imp 1684 1689
imp 1430 1690
+ 1468 1476
= 1692 8
+ 58 1468
+ 51 1476
+ 1694 1695
= 1696 1485
imp 1693 1697
imp 1430 1698
all 1699
+ 1495 1503
= 1701 8
+ 58 1495
+ 51 1503
+ 1703 1704
= 1705 586
imp 1702 1706
imp 1490 1707
all 1708
all 1709
+ 1521 114
= 1711 8
+ 58 1521
+ 1713 1528
= 1714 586
imp 1712 1715
imp 1490 1716
all 1717
all 1718
all 1719
spec 1544 1409 1557
spec 1720 1421 1721
spec 1710 54 1722
spec 1700 1397 1723
spec 1691 114 1724
mp 1430 1725 1563
+ 1408 1420
= 1727 1396
+ 1434 1442
= 1729 1451
+ 58 1434
+ 51 1442
+ 1731 1732
+ 58 1451
= 1733 1734
imp 1730 1735
imp 1430 1736
+ 1467 1475
= 1738 8
+ 58 1467
+ 51 1475
+ 1740 1741
= 1742 1485
imp 1739 1743
imp 1430 1744
all 1745
+ 1494 1502
= 1747 8
+ 58 1494
+ 51 1502
+ 1749 1750
= 1751 586
imp 1748 1752
imp 1490 1753
all 1754
all 1755
+ 1520 114
= 1757 8
+ 58 1520
+ 1759 1528
= 1760 586
imp 1758 1761
imp 1490 1762
all 1763
all 1764
all 1765
spec 1544 1408 1557
spec 1766 1420 1767
spec 1756 54 1768
spec 1746 1396 1769
spec 1737 129 1770
mp 1430 1771 1563
+ 1407 1419
= 1773 1395
+ 1433 1441
= 1775 1450
+ 58 1433
+ 51 1441
+ 1777 1778
+ 58 1450
= 1779 1780
imp 1776 1781
imp 1430 1782
+ 1466 1474
= 1784 8
+ 58 1466
+ 51 1474
+ 1786 1787
= 1788 1485
imp 1785 1789
imp 1430 1790
all 1791
+ 1493 1501
= 1793 8
+ 58 1493
+ 51 1501
+ 1795 1796
= 1797 586
imp 1794 1798
imp 1490 1799
all 1800
all 1801
+ 1519 114
= 1803 8
+ 58 1519
+ 1805 1528
= 1806 586
imp 1804 1807
imp 1490 1808
all 1809
all 1810
all 1811
spec 1544 1407 1557
spec 1812 1419 1813
spec 1802 54 1814
spec 1792 1395 1815
spec 1783 280 1816
mp 1430 1817 1563
+ 1406 1418
= 1819 1394
+ 1 54
= 1821 54
+ 1432 1440
= 1823 1449
+ 51 1432
+ 58 1440
+ 1825 1826
+ 58 1449
= 1827 1828
imp 1824 1829
imp 1822 1830
+ 1465 1473
= 1832 8
+ 51 1465
+ 58 1473
+ 1834 1835
= 1836 1485
imp 1833 1837
imp 1822 1838
all 1839
= 1821 20
+ 1492 1500
= 1842 8
+ 51 1492
+ 58 1500
+ 1844 1845
= 1846 586
imp 1843 1847
imp 1841 1848
all 1849
all 1850
+ 1518 114
= 1852 8
+ 51 1518
+ 1854 1649
= 1855 586
imp 1853 1856
imp 1841 1857
all 1858
all 1859
all 1860
+ 51 129
+ 1862 1649
= 1863 586
imp 720 1864
imp 1841 1865
all 1866
all 1867
all 1868
all 1869
+ 1 280
= 1871 20
+ 1862 722
= 1873 586
imp 720 1874
imp 1872 1875
all 1876
all 1877
all 1878
all 1879
all 1880
spec 732 1 1042
spec 1881 54 1882
spec 1870 1406 1883
spec 1861 1418 1884
spec 1851 54 1885
spec 1840 1394 1886
spec 1831 673 1887
spec 6 54 1042
mp 1822 1888 1889
+ 58 54
+ 51 54
+ 1891 1892
+ 58 1387
= 1893 1894
imp 1614 1895
imp 1430 1896
= 1613 8
= 1893 1485
imp 1898 1899
imp 1430 1900
all 1901
= 1893 586
imp 1898 1903
imp 1490 1904
all 1905
all 1906
+ 54 114
= 1908 8
+ 1891 1528
= 1910 586
imp 1909 1911
imp 1490 1912
all 1913
all 1914
all 1915
spec 1544 54 1557
spec 1916 54 1917
spec 1907 54 1918
spec 1902 1387 1919
spec 1897 760 1920
mp 1430 1921 1563
mp 1614 1922 1679
mp 1820 1890 1923
mp 1774 1818 1924
mp 1728 1772 1925
mp 1682 1726 1926
mp 1612 1680 1927
mp 1566 1610 1928
mp 1428 1564 1929
= 1375 1425
= 1374 1413
+ 1386 1438
= 1310 1933
= 1264 0
+ 1933 0
= 1311 1936
imp 1935 1937
imp 1934 1938
= 1334 8
= 1272 0
= 1335 11
imp 1941 1942
imp 1940 1943
all 1944
+ 1165 54
+ 1946 1287
+ 1947 280
+ 762 734
+ 1948 1949
= 1950 8
+ 1950 20
= 1952 11
imp 545 1953
imp 1951 1954
all 1955
all 1956
spec 706 1374 1042
spec 1957 1375 1958
spec 1945 1413 1959
spec 1939 1425 1960
= 1310 0
+ 1405 1418
+ 1416 1963
+ 1390 1964
+ 1389 1965
+ 1404 1966
+ 1386 1967
+ 58 1968
+ 1393 1
+ 1405 1970
+ 1391 1971
+ 1415 1972
+ 1414 1973
+ 710 1974
+ 620 1975
+ 51 1976
+ 1969 1977
+ 1968 1976
= 1979 1412
+ 1417 1440
+ 1405 1981
+ 1391 1982
+ 1390 1983
+ 1389 1984
+ 1404 1985
+ 1431 1
+ 1417 1987
+ 1392 1988
+ 1416 1989
+ 1415 1990
+ 1414 1991
+ 710 1992
+ 1986 1993
= 1994 1438
+ 58 1986
+ 51 1993
+ 1996 1997
= 1998 1457
imp 1995 1999
imp 1430 2000
+ 1439 1473
+ 1417 2002
+ 1392 2003
+ 1391 2004
+ 1390 2005
+ 1389 2006
+ 1464 1
+ 1439 2008
+ 1393 2009
+ 1405 2010
+ 1416 2011
+ 1415 2012
+ 1414 2013
+ 2007 2014
= 2015 8
+ 58 2007
+ 51 2014
+ 2017 2018
= 2019 1485
imp 2016 2020
imp 1430 2021
all 2022
+ 1472 1500
+ 1439 2024
+ 1393 2025
+ 1392 2026
+ 1391 2027
+ 1390 2028
+ 1491 1
+ 1472 2030
+ 1431 2031
+ 1417 2032
+ 1405 2033
+ 1416 2034
+ 1415 2035
+ 2029 2036
= 2037 8
+ 58 2029
+ 51 2036
+ 2039 2040
= 2041 586
imp 2038 2042
imp 1490 2043
all 2044
all 2045
* 1 839
+ 2047 54
+ 1499 2048
+ 1472 2049
+ 1431 2050
+ 1393 2051
+ 1392 2052
+ 1391 2053
+ 2054 114
= 2055 8
+ 58 2054
+ 2057 1528
= 2058 586
imp 2056 2059
imp 1490 2060
all 2061
all 2062
all 2063
spec 1544 1968 1557
spec 2064 1976 2065
spec 2046 54 2066
spec 2023 1412 2067
spec 2001 0 2068
mp 1430 2069 1563
+ 1967 1975
= 2071 1411
+ 1985 1992
= 2073 1437
+ 58 1985
+ 51 1992
+ 2075 2076
= 2077 1569
imp 2074 2078
imp 1430 2079
+ 2006 2013
= 2081 8
+ 58 2006
+ 51 2013
+ 2083 2084
= 2085 1485
imp 2082 2086
imp 1430 2087
all 2088
+ 2028 2035
= 2090 8
+ 58 2028
+ 51 2035
+ 2092 2093
= 2094 586
imp 2091 2095
imp 1490 2096
all 2097
all 2098
+ 2053 114
= 2100 8
+ 58 2053
+ 2102 1528
= 2103 586
imp 2101 2104
imp 1490 2105
all 2106
all 2107
all 2108
spec 1544 1967 1557
spec 2109 1975 2110
spec 2099 54 2111
spec 2089 1411 2112
spec 2080 8 2113
mp 1430 2114 1563
+ 1966 1974
= 2116 1410
+ 1984 1991
= 2118 1436
+ 58 1984
+ 51 1991
+ 2120 2121
= 2122 1617
imp 2119 2123
imp 1430 2124
+ 2005 2012
= 2126 8
+ 58 2005
+ 51 2012
+ 2128 2129
= 2130 1485
imp 2127 2131
imp 1430 2132
all 2133
+ 2027 2034
= 2135 8
+ 58 2027
+ 51 2034
+ 2137 2138
= 2139 586
imp 2136 2140
imp 1490 2141
all 2142
all 2143
+ 2052 114
= 2145 8
+ 58 2052
+ 2147 1528
= 2148 586
imp 2146 2149
imp 1490 2150
all 2151
all 2152
all 2153
spec 1544 1966 1557
spec 2154 1974 2155
spec 2144 54 2156
spec 2134 1410 2157
spec 2125 20 2158
mp 1430 2159 1563
+ 1965 1973
= 2161 1409
+ 1983 1990
= 2163 1435
+ 58 1983
+ 51 1990
+ 2165 2166
= 2167 1685
imp 2164 2168
imp 1430 2169
+ 2004 2011
= 2171 8
+ 58 2004
+ 51 2011
+ 2173 2174
= 2175 1485
imp 2172 2176
imp 1430 2177
all 2178
+ 2026 2033
= 2180 8
+ 58 2026
+ 51 2033
+ 2182 2183
= 2184 586
imp 2181 2185
imp 1490 2186
all 2187
all 2188
+ 2051 114
= 2190 8
+ 58 2051
+ 2192 1528
= 2193 586
imp 2191 2194
imp 1490 2195
all 2196
all 2197
all 2198
spec 1544 1965 1557
spec 2199 1973 2200
spec 2189 54 2201
spec 2179 1409 2202
spec 2170 114 2203
mp 1430 2204 1563
+ 1964 1972
= 2206 1408
+ 1982 1989
= 2208 1434
+ 58 1982
+ 51 1989
+ 2210 2211
= 2212 1731
imp 2209 2213
imp 1430 2214
+ 2003 2010
= 2216 8
+ 58 2003
+ 51 2010
+ 2218 2219
= 2220 1485
imp 2217 2221
imp 1430 2222
all 2223
+ 2025 2032
= 2225 8
+ 58 2025
+ 51 2032
+ 2227 2228
= 2229 586
imp 2226 2230
imp 1490 2231
all 2232
all 2233
+ 2050 114
= 2235 8
+ 58 2050
+ 2237 1528
= 2238 586
imp 2236 2239
imp 1490 2240
all 2241
all 2242
all 2243
spec 1544 1964 1557
spec 2244 1972 2245
spec 2234 54 2246
spec 2224 1408 2247
spec 2215 129 2248
mp 1430 2249 1563
+ 1963 1971
= 2251 1407
+ 1981 1988
= 2253 1433
+ 51 1981
+ 58 1988
+ 2255 2256
= 2257 1777
imp 2254 2258
imp 1822 2259
+ 2002 2009
= 2261 8
+ 51 2002
+ 58 2009
+ 2263 2264
= 2265 1485
imp 2262 2266
imp 1822 2267
all 2268
+ 2024 2031
= 2270 8
+ 51 2024
+ 58 2031
+ 2272 2273
= 2274 586
imp 2271 2275
imp 1841 2276
all 2277
all 2278
+ 2049 114
= 2280 8
+ 51 2049
+ 2282 1649
= 2283 586
imp 2281 2284
imp 1841 2285
all 2286
all 2287
all 2288
spec 1870 1963 1883
spec 2289 1971 2290
spec 2279 54 2291
spec 2269 1407 2292
spec 2260 280 2293
mp 1822 2294 1889
+ 1418 1970
= 2296 1406
+ 1 1
= 2298 1
+ 1440 1987
= 2300 1432
+ 51 1440
+ 51 1987
+ 2302 2303
= 2304 1825
imp 2301 2305
imp 2299 2306
+ 1473 2008
= 2308 8
+ 51 1473
+ 51 2008
+ 2310 2311
+ 51 8
= 2312 2313
imp 2309 2314
imp 2299 2315
all 2316
= 2298 20
+ 1500 2030
= 2319 8
+ 51 1500
+ 51 2030
+ 2321 2322
= 2323 586
imp 2320 2324
imp 2318 2325
all 2326
all 2327
+ 2048 114
= 2329 8
+ 51 2048
+ 2331 1528
= 2332 586
imp 2330 2333
imp 2318 2334
all 2335
all 2336
all 2337
+ 1862 1528
= 2339 586
imp 720 2340
imp 2318 2341
all 2342
all 2343
all 2344
all 2345
spec 1881 1 1882
spec 2346 1418 2347
spec 2338 1970 2348
spec 2328 1 2349
spec 2317 1406 2350
spec 2307 673 2351
spec 3 1 1042
mp 2299 2352 2353
+ 58 1
+ 1892 2355
= 2356 1891
imp 1430 2357
imp 1822 2358
= 1429 8
= 2356 1485
imp 2360 2361
imp 1822 2362
all 2363
= 2356 586
imp 2360 2365
imp 1841 2366
all 2367
all 2368
+ 1892 1649
= 2370 586
imp 1909 2371
imp 1841 2372
all 2373
all 2374
all 2375
spec 1870 54 1883
spec 2376 1 2377
spec 2369 54 2378
spec 2364 54 2379
spec 2359 760 2380
mp 1822 2381 1889
mp 1430 2382 1563
mp 2297 2354 2383
mp 2252 2295 2384
mp 2207 2250 2385
mp 2162 2205 2386
mp 2117 2160 2387
mp 2072 2115 2388
mp 1980 2070 2389
= 1221 1977
= 1373 1969
+ 1386 1986
= 1308 2393
= 1309 0
+ 2393 0
= 1310 2396
imp 2395 2397
imp 2394 2398
= 1332 8
= 1333 0
= 1334 11
imp 2401 2402
imp 2400 2403
all 2404
= 1948 8
+ 1948 20
= 2407 11
imp 545 2408
imp 2406 2409
all 2410
all 2411
spec 706 1373 1042
spec 2412 1221 2413
spec 2405 1969 2414
spec 2399 1977 2415
= 1308 0
+ 710 1966
+ 1386 2418
+ 58 2419
+ 1417 1
+ 1405 2421
+ 1416 2422
+ 1415 2423
+ 1414 2424
+ 1404 2425
+ 620 2426
+ 51 2427
+ 2420 2428
+ 2419 2427
= 2430 1968
+ 1414 1984
+ 1404 2432
+ 1439 1
+ 1417 2434
+ 1405 2435
+ 1416 2436
+ 1415 2437
+ 1389 2438
+ 710 2439
+ 2433 2440
= 2441 1986
+ 58 2433
+ 51 2440
+ 2443 2444
= 2445 1996
imp 2442 2446
imp 1430 2447
+ 1415 2005
+ 1389 2449
+ 1472 1
+ 1439 2451
+ 1417 2452
+ 1405 2453
+ 1416 2454
+ 1390 2455
+ 1414 2456
+ 2450 2457
= 2458 8
+ 58 2450
+ 51 2457
+ 2460 2461
= 2462 1485
imp 2459 2463
imp 1430 2464
all 2465
+ 1416 2027
+ 1390 2467
+ 1499 1
+ 1472 2469
+ 1439 2470
+ 1417 2471
+ 1405 2472
+ 1391 2473
+ 1415 2474
+ 2468 2475
= 2476 8
+ 58 2468
+ 51 2475
+ 2478 2479
= 2480 586
imp 2477 2481
imp 1490 2482
all 2483
all 2484
+ 1405 2052
+ 1391 2486
+ 2487 114
= 2488 8
+ 58 2487
+ 2490 1528
= 2491 586
imp 2489 2492
imp 1490 2493
all 2494
all 2495
all 2496
spec 1544 2419 1557
spec 2497 2427 2498
spec 2485 54 2499
spec 2466 1968 2500
spec 2448 0 2501
mp 1430 2502 1563
+ 2418 2426
= 2504 1967
+ 2432 2439
= 2506 1985
+ 58 2432
+ 51 2439
+ 2508 2509
= 2510 2075
imp 2507 2511
imp 1430 2512
+ 2449 2456
= 2514 8
+ 58 2449
+ 51 2456
+ 2516 2517
= 2518 1485
imp 2515 2519
imp 1430 2520
all 2521
+ 2467 2474
= 2523 8
+ 58 2467
+ 51 2474
+ 2525 2526
= 2527 586
imp 2524 2528
imp 1490 2529
all 2530
all 2531
+ 2486 114
= 2533 8
+ 58 2486
+ 2535 1528
= 2536 586
imp 2534 2537
imp 1490 2538
all 2539
all 2540
all 2541
spec 1544 2418 1557
spec 2542 2426 2543
spec 2532 54 2544
spec 2522 1967 2545
spec 2513 8 2546
mp 1430 2547 1563
+ 1966 2425
= 2549 1966
+ 1984 2438
= 2551 1984
+ 51 1984
+ 58 2438
+ 2553 2554
= 2555 2120
imp 2552 2556
imp 1822 2557
+ 2005 2455
= 2559 8
+ 51 2005
+ 58 2455
+ 2561 2562
= 2563 1485
imp 2560 2564
imp 1822 2565
all 2566
+ 2027 2473
= 2568 8
+ 51 2027
+ 58 2473
+ 2570 2571
= 2572 586
imp 2569 2573
imp 1841 2574
all 2575
all 2576
+ 51 2052
+ 2578 1649
= 2579 586
imp 2146 2580
imp 1841 2581
all 2582
all 2583
all 2584
spec 1870 1966 1883
spec 2585 2425 2586
spec 2577 54 2587
spec 2567 1966 2588
spec 2558 20 2589
mp 1822 2590 1889
+ 1965 2424
= 2592 1965
+ 1983 2437
= 2594 1983
+ 51 2437
+ 2165 2596
= 2597 2165
imp 2595 2598
imp 1430 2599
+ 2004 2454
= 2601 8
+ 51 2454
+ 2173 2603
= 2604 1485
imp 2602 2605
imp 1430 2606
all 2607
+ 2026 2472
= 2609 8
+ 51 2472
+ 2182 2611
= 2612 586
imp 2610 2613
imp 1490 2614
all 2615
all 2616
spec 2199 2424 2200
spec 2617 54 2618
spec 2608 1965 2619
spec 2600 114 2620
mp 1430 2621 1563
+ 1964 2423
= 2623 1964
+ 1982 2436
= 2625 1982
+ 51 2436
+ 2210 2627
= 2628 2210
imp 2626 2629
imp 1430 2630
+ 2003 2453
= 2632 8
+ 51 2453
+ 2218 2634
= 2635 1485
imp 2633 2636
imp 1430 2637
all 2638
+ 2025 2471
= 2640 8
+ 51 2471
+ 2227 2642
= 2643 586
imp 2641 2644
imp 1490 2645
all 2646
all 2647
spec 2244 2423 2245
spec 2648 54 2649
spec 2639 1964 2650
spec 2631 129 2651
mp 1430 2652 1563
+ 1963 2422
= 2654 1963
+ 1981 2435
= 2656 1981
+ 51 2435
+ 2255 2658
= 2659 2255
imp 2657 2660
imp 2299 2661
+ 2002 2452
= 2663 8
+ 51 2452
+ 2263 2665
= 2666 2313
imp 2664 2667
imp 2299 2668
all 2669
+ 2024 2470
= 2671 8
+ 51 2470
+ 2272 2673
= 2674 586
imp 2672 2675
imp 2318 2676
all 2677
all 2678
+ 2282 1528
= 2680 586
imp 2281 2681
imp 2318 2682
all 2683
all 2684
all 2685
spec 2346 1963 2347
spec 2686 2422 2687
spec 2679 1 2688
spec 2670 1963 2689
spec 2662 280 2690
mp 2299 2691 2353
+ 1418 2421
= 2693 1418
+ 1440 2434
= 2695 1440
+ 51 2434
+ 2302 2697
= 2698 2302
imp 2696 2699
imp 2299 2700
+ 1473 2451
= 2702 8
+ 51 2451
+ 2310 2704
= 2705 2313
imp 2703 2706
imp 2299 2707
all 2708
+ 1500 2469
= 2710 8
+ 51 2469
+ 2321 2712
= 2713 586
imp 2711 2714
imp 2318 2715
all 2716
all 2717
spec 2338 2421 2348
spec 2718 1 2719
spec 2709 1418 2720
spec 2701 673 2721
mp 2299 2722 2353
+ 51 1
+ 1892 2724
= 2725 1892
imp 1430 2726
imp 2299 2727
= 2725 2313
imp 2360 2729
imp 2299 2730
all 2731
= 2725 586
imp 2360 2733
imp 2318 2734
all 2735
all 2736
+ 1892 1528
= 2738 586
imp 1909 2739
imp 2318 2740
all 2741
all 2742
all 2743
spec 2346 54 2347
spec 2744 1 2745
spec 2737 1 2746
spec 2732 54 2747
spec 2728 760 2748
mp 2299 2749 2353
mp 1430 2750 1563
mp 2694 2723 2751
mp 2655 2692 2752
mp 2624 2653 2753
mp 2593 2622 2754
mp 2550 2591 2755
mp 2505 2548 2756
mp 2431 2503 2757
= 20 2428
= 1372 2420
+ 1386 2433
= 1307 2761
= 114 0
+ 2761 0
= 1308 2764
imp 2763 2765
imp 2762 2766
= 1331 8
= 129 0
= 1332 11
imp 2769 2770
imp 2768 2771
all 2772
= 1947 8
+ 1947 20
= 2775 11
imp 545 2776
imp 2774 2777
all 2778
all 2779
spec 706 1372 1042
spec 2780 20 2781
spec 2773 2420 2782
spec 2767 2428 2783
= 1307 0
+ 1415 1964
+ 1414 2786
+ 710 2787
+ 1386 2788
+ 58 2789
+ 1390 2423
+ 1389 2791
+ 710 2792
+ 620 2793
+ 51 2794
+ 2790 2795
+ 2789 2794
= 2797 2419
+ 1416 1982
+ 1415 2799
+ 1414 2800
+ 1404 2801
+ 1391 2436
+ 1390 2803
+ 1414 2804
+ 710 2805
+ 2802 2806
= 2807 2433
+ 58 2802
+ 51 2806
+ 2809 2810
= 2811 2443
imp 2808 2812
imp 1430 2813
+ 1405 2003
+ 1416 2815
+ 1415 2816
+ 1389 2817
+ 1392 2453
+ 1391 2819
+ 1415 2820
+ 1414 2821
+ 2818 2822
= 2823 8
+ 58 2818
+ 51 2822
+ 2825 2826
= 2827 1485
imp 2824 2828
imp 1430 2829
all 2830
+ 1417 2025
+ 1405 2832
+ 1416 2833
+ 1390 2834
+ 1393 2471
+ 1392 2836
+ 1416 2837
+ 1415 2838
+ 2835 2839
= 2840 8
+ 58 2835
+ 51 2839
+ 2842 2843
= 2844 586
imp 2841 2845
imp 1490 2846
all 2847
all 2848
+ 1439 2050
+ 1417 2850
+ 1405 2851
+ 1391 2852
+ 2853 114
= 2854 8
+ 58 2853
+ 2856 1528
= 2857 586
imp 2855 2858
imp 1490 2859
all 2860
all 2861
all 2862
spec 1544 2789 1557
spec 2863 2794 2864
spec 2849 54 2865
spec 2831 2419 2866
spec 2814 0 2867
mp 1430 2868 1563
+ 2788 2793
= 2870 2418
+ 2801 2805
= 2872 2432
+ 58 2801
+ 51 2805
+ 2874 2875
= 2876 2508
imp 2873 2877
imp 1430 2878
+ 2817 2821
= 2880 8
+ 58 2817
+ 51 2821
+ 2882 2883
= 2884 1485
imp 2881 2885
imp 1430 2886
all 2887
+ 2834 2838
= 2889 8
+ 58 2834
+ 51 2838
+ 2891 2892
= 2893 586
imp 2890 2894
imp 1490 2895
all 2896
all 2897
+ 2852 114
= 2899 8
+ 58 2852
+ 2901 1528
= 2902 586
imp 2900 2903
imp 1490 2904
all 2905
all 2906
all 2907
spec 1544 2788 1557
spec 2908 2793 2909
spec 2898 54 2910
spec 2888 2418 2911
spec 2879 8 2912
mp 1430 2913 1563
+ 2787 2792
= 2915 1966
+ 2800 2804
= 2917 1984
+ 51 2800
+ 51 2804
+ 2919 2920
= 2921 2553
imp 2918 2922
imp 2299 2923
+ 2816 2820
= 2925 8
+ 51 2816
+ 51 2820
+ 2927 2928
= 2929 2313
imp 2926 2930
imp 2299 2931
all 2932
+ 2833 2837
= 2934 8
+ 51 2833
+ 51 2837
+ 2936 2937
= 2938 586
imp 2935 2939
imp 2318 2940
all 2941
all 2942
+ 2851 114
= 2944 8
+ 51 2851
+ 2946 1528
= 2947 586
imp 2945 2948
imp 2318 2949
all 2950
all 2951
all 2952
spec 2346 2787 2347
spec 2953 2792 2954
spec 2943 1 2955
spec 2933 1966 2956
spec 2924 20 2957
mp 2299 2958 2353
+ 2786 2791
= 2960 1965
+ 2799 2803
= 2962 1983
+ 51 2799
+ 58 2803
+ 2964 2965
= 2966 2165
imp 2963 2967
imp 1822 2968
+ 2815 2819
= 2970 8
+ 51 2815
+ 58 2819
+ 2972 2973
= 2974 1485
imp 2971 2975
imp 1822 2976
all 2977
+ 2832 2836
= 2979 8
+ 51 2832
+ 58 2836
+ 2981 2982
= 2983 586
imp 2980 2984
imp 1841 2985
all 2986
all 2987
+ 2850 114
= 2989 8
+ 51 2850
+ 2991 1649
= 2992 586
imp 2990 2993
imp 1841 2994
all 2995
all 2996
all 2997
spec 1870 2786 1883
spec 2998 2791 2999
spec 2988 54 3000
spec 2978 1965 3001
spec 2969 114 3002
mp 1822 3003 1889
+ 51 1982
+ 58 2436
+ 3005 3006
= 3007 2210
imp 2626 3008
imp 1822 3009
+ 51 2003
+ 58 2453
+ 3011 3012
= 3013 1485
imp 2633 3014
imp 1822 3015
all 3016
+ 51 2025
+ 58 2471
+ 3018 3019
= 3020 586
imp 2641 3021
imp 1841 3022
all 3023
all 3024
+ 51 2050
+ 3026 1649
= 3027 586
imp 2236 3028
imp 1841 3029
all 3030
all 3031
all 3032
spec 1870 1964 1883
spec 3033 2423 3034
spec 3025 54 3035
spec 3017 1964 3036
spec 3010 129 3037
mp 1822 3038 1889
mp 2624 3039 2753
mp 2961 3004 3040
mp 2916 2959 3041
mp 2871 2914 3042
mp 2798 2869 3043
= 1165 2795
= 1111 2790
+ 1386 2802
= 1305 3047
= 1306 0
+ 3047 0
= 1307 3050
imp 3049 3051
imp 3048 3052
= 1330 8
= 1202 0
= 1331 11
imp 3055 3056
imp 3054 3057
all 3058
= 1946 8
+ 1946 20
= 3061 11
imp 545 3062
imp 3060 3063
all 3064
all 3065
spec 706 1111 1042
spec 3066 1165 3067
spec 3059 2790 3068
spec 3053 2795 3069
= 1305 0
+ 710 2425
+ 1386 3072
+ 58 3073
+ 620 2788
+ 51 3075
+ 3074 3076
+ 3073 3075
= 3078 2789
+ 1414 2438
+ 1404 3080
+ 710 2801
+ 3081 3082
= 3083 2802
+ 58 3081
+ 51 3082
+ 3085 3086
= 3087 2809
imp 3084 3088
imp 1430 3089
+ 1415 2455
+ 1389 3091
+ 1414 2817
+ 3092 3093
= 3094 8
+ 58 3092
+ 51 3093
+ 3096 3097
= 3098 1485
imp 3095 3099
imp 1430 3100
all 3101
+ 1416 2473
+ 1390 3103
+ 1415 2834
+ 3104 3105
= 3106 8
+ 58 3104
+ 51 3105
+ 3108 3109
= 3110 586
imp 3107 3111
imp 1490 3112
all 3113
all 3114
+ 2047 1
+ 1499 3116
+ 1472 3117
+ 1439 3118
+ 1417 3119
+ 1405 3120
+ 1391 3121
+ 3122 114
= 3123 8
+ 58 3122
+ 3125 1528
= 3126 586
imp 3124 3127
imp 1490 3128
all 3129
all 3130
all 3131
spec 1544 3073 1557
spec 3132 3075 3133
spec 3115 54 3134
spec 3102 2789 3135
spec 3090 0 3136
mp 1430 3137 1563
+ 3072 2788
= 3139 2788
+ 3080 2801
= 3141 2801
+ 58 3080
+ 51 2801
+ 3143 3144
= 3145 2874
imp 3142 3146
imp 1430 3147
+ 3091 2817
= 3149 8
+ 58 3091
+ 51 2817
+ 3151 3152
= 3153 1485
imp 3150 3154
imp 1430 3155
all 3156
+ 3103 2834
= 3158 8
+ 58 3103
+ 51 2834
+ 3160 3161
= 3162 586
imp 3159 3163
imp 1490 3164
all 3165
all 3166
+ 3121 114
= 3168 8
+ 58 3121
+ 3170 1528
= 3171 586
imp 3169 3172
imp 1490 3173
all 3174
all 3175
all 3176
spec 1544 3072 1557
spec 3177 2788 3178
spec 3167 54 3179
spec 3157 2788 3180
spec 3148 8 3181
mp 1430 3182 1563
+ 2425 2787
= 3184 2787
+ 2438 2800
= 3186 2800
+ 51 2438
+ 3188 2919
= 3189 2919
imp 3187 3190
imp 2299 3191
+ 2455 2816
= 3193 8
+ 51 2455
+ 3195 2927
= 3196 2313
imp 3194 3197
imp 2299 3198
all 3199
+ 2473 2833
= 3201 8
+ 51 2473
+ 3203 2936
= 3204 586
imp 3202 3205
imp 2318 3206
all 3207
all 3208
+ 3120 114
= 3210 8
+ 51 3120
+ 3212 1528
= 3213 586
imp 3211 3214
imp 2318 3215
all 3216
all 3217
all 3218
spec 2346 2425 2347
spec 3219 2787 3220
spec 3209 1 3221
spec 3200 2787 3222
spec 3192 20 3223
mp 2299 3224 2353
+ 2424 2786
= 3226 2786
+ 2437 2799
= 3228 2799
+ 2596 2964
= 3230 2964
imp 3229 3231
imp 2299 3232
+ 2454 2815
= 3234 8
+ 2603 2972
= 3236 2313
imp 3235 3237
imp 2299 3238
all 3239
+ 2472 2832
= 3241 8
+ 2611 2981
= 3243 586
imp 3242 3244
imp 2318 3245
all 3246
all 3247
+ 3119 114
= 3249 8
+ 51 3119
+ 3251 1528
= 3252 586
imp 3250 3253
imp 2318 3254
all 3255
all 3256
all 3257
spec 2346 2424 2347
spec 3258 2786 3259
spec 3248 1 3260
spec 3240 2786 3261
spec 3233 114 3262
mp 2299 3263 2353
+ 2423 1964
= 3265 1964
+ 2436 1982
= 3267 1982
+ 2627 3005
= 3269 3005
imp 3268 3270
imp 2299 3271
+ 2453 2003
= 3273 8
+ 2634 3011
= 3275 2313
imp 3274 3276
imp 2299 3277
all 3278
+ 2471 2025
= 3280 8
+ 2642 3018
= 3282 586
imp 3281 3283
imp 2318 3284
all 3285
all 3286
+ 3118 114
= 3288 8
+ 51 3118
+ 3290 1528
= 3291 586
imp 3289 3292
imp 2318 3293
all 3294
all 3295
all 3296
spec 2346 2423 2347
spec 3297 1964 3298
spec 3287 1 3299
spec 3279 1964 3300
spec 3272 129 3301
mp 2299 3302 2353
+ 2422 1963
= 3304 1963
+ 2435 1981
= 3306 1981
+ 2658 2255
= 3308 2255
imp 3307 3309
imp 2299 3310
+ 2452 2002
= 3312 8
+ 2665 2263
= 3314 2313
imp 3313 3315
imp 2299 3316
all 3317
+ 2470 2024
= 3319 8
+ 2673 2272
= 3321 586
imp 3320 3322
imp 2318 3323
all 3324
all 3325
+ 3117 114
= 3327 8
+ 51 3117
+ 3329 1528
= 3330 586
imp 3328 3331
imp 2318 3332
all 3333
all 3334
all 3335
spec 2346 2422 2347
spec 3336 1963 3337
spec 3326 1 3338
spec 3318 1963 3339
spec 3311 280 3340
mp 2299 3341 2353
+ 2421 1418
= 3343 1418
+ 2434 1440
= 3345 1440
+ 2697 2302
= 3347 2302
imp 3346 3348
imp 2299 3349
+ 2451 1473
= 3351 8
+ 2704 2310
= 3353 2313
imp 3352 3354
imp 2299 3355
all 3356
+ 2469 1500
= 3358 8
+ 2712 2321
= 3360 586
imp 3359 3361
imp 2318 3362
all 3363
all 3364
+ 3116 114
= 3366 8
+ 51 3116
+ 3368 1528
= 3369 586
imp 3367 3370
imp 2318 3371
all 3372
all 3373
all 3374
spec 2346 2421 2347
spec 3375 1418 3376
spec 3365 1 3377
spec 3357 1418 3378
spec 3350 673 3379
mp 2299 3380 2353
+ 2724 1892
= 3382 1892
imp 1822 3383
imp 2299 3384
= 1821 8
= 3382 2313
imp 3386 3387
imp 2299 3388
all 3389
= 3382 586
imp 3386 3391
imp 2318 3392
all 3393
all 3394
+ 1 114
= 3396 8
+ 2724 1528
= 3398 586
imp 3397 3399
imp 2318 3400
all 3401
all 3402
all 3403
spec 2346 1 2347
spec 3404 54 3405
spec 3395 1 3406
spec 3390 54 3407
spec 3385 760 3408
mp 2299 3409 2353
mp 1822 3410 1889
mp 3344 3381 3411
mp 3305 3342 3412
mp 3266 3303 3413
mp 3227 3264 3414
mp 3185 3225 3415
mp 3140 3183 3416
mp 3079 3138 3417
= 54 3076
= 16 3074
+ 1386 3081
= 1304 3421
= 54 0
+ 3421 0
= 1305 3424
imp 3423 3425
imp 3422 3426
= 283 8
= 1330 11
imp 3423 3429
imp 3428 3430
all 3431
= 1165 8
+ 1165 20
= 3434 11
imp 545 3435
imp 3433 3436
all 3437
all 3438
spec 706 16 1042
spec 3439 54 3440
spec 3432 3074 3441
spec 3427 3076 3442
= 1304 0
+ 620 3072
+ 58 3445
+ 51 3073
+ 3446 3447
+ 3445 3073
= 3449 3073
+ 710 3080
+ 3451 3081
= 3452 3081
+ 58 3451
+ 51 3081
+ 3454 3455
= 3456 3085
imp 3453 3457
imp 1430 3458
+ 1414 3091
+ 3460 3092
= 3461 8
+ 58 3460
+ 51 3092
+ 3463 3464
= 3465 1485
imp 3462 3466
imp 1430 3467
all 3468
+ 1415 3103
+ 3470 3104
= 3471 8
+ 58 3470
+ 51 3104
+ 3473 3474
= 3475 586
imp 3472 3476
imp 1490 3477
all 3478
all 3479
+ 1416 3121
+ 3481 114
= 3482 8
+ 58 3481
+ 3484 1528
= 3485 586
imp 3483 3486
imp 1490 3487
all 3488
all 3489
all 3490
spec 1544 3445 1557
spec 3491 3073 3492
spec 3480 54 3493
spec 3469 3073 3494
spec 3459 0 3495
mp 1430 3496 1563
+ 3072 3072
= 3498 3072
+ 3080 3080
= 3500 3080
+ 51 3080
+ 3502 3143
= 3503 3143
imp 3501 3504
imp 1822 3505
+ 3091 3091
= 3507 8
+ 51 3091
+ 3509 3151
= 3510 1485
imp 3508 3511
imp 1822 3512
all 3513
+ 3103 3103
= 3515 8
+ 51 3103
+ 3517 3160
= 3518 586
imp 3516 3519
imp 1841 3520
all 3521
all 3522
+ 51 3121
+ 3524 1649
= 3525 586
imp 3169 3526
imp 1841 3527
all 3528
all 3529
all 3530
spec 1870 3072 1883
spec 3531 3072 3532
spec 3523 54 3533
spec 3514 3072 3534
spec 3506 8 3535
mp 1822 3536 1889
+ 2425 2425
= 3538 2425
+ 2438 2438
= 3540 2438
+ 3188 3188
= 3542 3188
imp 3541 3543
imp 2299 3544
+ 2455 2455
= 3546 8
+ 3195 3195
= 3548 2313
imp 3547 3549
imp 2299 3550
all 3551
+ 2473 2473
= 3553 8
+ 3203 3203
= 3555 586
imp 3554 3556
imp 2318 3557
all 3558
all 3559
spec 3219 2425 3220
spec 3560 1 3561
spec 3552 2425 3562
spec 3545 20 3563
mp 2299 3564 2353
+ 2424 2424
= 3566 2424
+ 2437 2437
= 3568 2437
+ 2596 2596
= 3570 2596
imp 3569 3571
imp 2299 3572
+ 2454 2454
= 3574 8
+ 2603 2603
= 3576 2313
imp 3575 3577
imp 2299 3578
all 3579
+ 2472 2472
= 3581 8
+ 2611 2611
= 3583 586
imp 3582 3584
imp 2318 3585
all 3586
all 3587
spec 3258 2424 3259
spec 3588 1 3589
spec 3580 2424 3590
spec 3573 114 3591
mp 2299 3592 2353
+ 2423 2423
= 3594 2423
+ 2436 2436
= 3596 2436
+ 2627 2627
= 3598 2627
imp 3597 3599
imp 2299 3600
+ 2453 2453
= 3602 8
+ 2634 2634
= 3604 2313
imp 3603 3605
imp 2299 3606
all 3607
+ 2471 2471
= 3609 8
+ 2642 2642
= 3611 586
imp 3610 3612
imp 2318 3613
all 3614
all 3615
spec 3297 2423 3298
spec 3616 1 3617
spec 3608 2423 3618
spec 3601 129 3619
mp 2299 3620 2353
+ 2422 2422
= 3622 2422
+ 2435 2435
= 3624 2435
+ 2658 2658
= 3626 2658
imp 3625 3627
imp 2299 3628
+ 2452 2452
= 3630 8
+ 2665 2665
= 3632 2313
imp 3631 3633
imp 2299 3634
all 3635
+ 2470 2470
= 3637 8
+ 2673 2673
= 3639 586
imp 3638 3640
imp 2318 3641
all 3642
all 3643
spec 3336 2422 3337
spec 3644 1 3645
spec 3636 2422 3646
spec 3629 280 3647
mp 2299 3648 2353
+ 2421 2421
= 3650 2421
+ 2434 2434
= 3652 2434
+ 2697 2697
= 3654 2697
imp 3653 3655
imp 2299 3656
+ 2451 2451
= 3658 8
+ 2704 2704
= 3660 2313
imp 3659 3661
imp 2299 3662
all 3663
+ 2469 2469
= 3665 8
+ 2712 2712
= 3667 586
imp 3666 3668
imp 2318 3669
all 3670
all 3671
spec 3375 2421 3376
spec 3672 1 3673
spec 3664 2421 3674
spec 3657 673 3675
mp 2299 3676 2353
+ 2724 2724
= 3678 2724
imp 2299 3679
imp 2299 3680
= 2298 8
= 3678 2313
imp 3682 3683
imp 2299 3684
all 3685
= 3678 586
imp 3682 3687
imp 2318 3688
all 3689
all 3690
spec 3404 1 3405
spec 3691 1 3692
spec 3686 1 3693
spec 3681 760 3694
mp 2299 3695 2353
mp 2299 3696 2353
mp 3651 3677 3697
mp 3623 3649 3698
mp 3595 3621 3699
mp 3567 3593 3700
mp 3539 3565 3701
mp 3499 3537 3702
mp 3450 3497 3703
= 8 3447
= 0 3446
+ 1386 3451
= 8 3707
+ 3707 0
= 1304 3709
imp 545 3710
imp 3708 3711
= 283 11
imp 2763 3713
imp 40 3714
all 3715
spec 706 0 1042
spec 705 8 3717
spec 3716 3446 3718
spec 3712 3447 3719
= 0 3707
= 3707 0
add0 0
law 3723
+ 0 3445
+ 8 3451
= 3726 11
= 3451 0
add0 1
law 3729
+ 1 3072
+ 1 3080
= 3732 5
= 3080 0
+ 1 2425
+ 1 2438
= 3736 5
= 2438 0
+ 1 2424
+ 1 2437
= 3740 5
= 2437 0
+ 1 2423
+ 1 2436
= 3744 5
= 2436 0
+ 1 2422
+ 1 2435
= 3748 5
= 2435 0
+ 1 2421
+ 1 2434
= 3752 5
= 2434 0
= 2434 2
spec 52 760 1042
refl 2421
law 3757
subst 3755 1417 1 3756 3758
subst 3754 2298 1 3730 3759
refl 3751
law 3761
subst 3753 2421 1 3760 3762
+ 0 2434
= 2435 3764
spec 52 673 1042
refl 2422
law 3767
subst 3765 1405 1 3766 3768
subst 3750 3751 2298 3763 3769
subst 3750 2298 1 3730 3770
refl 3747
law 3772
subst 3749 2422 1 3771 3773
+ 0 2435
= 2436 3775
spec 52 280 1042
refl 2423
law 3778
subst 3776 1416 1 3777 3779
subst 3746 3747 2298 3774 3780
subst 3746 2298 1 3730 3781
refl 3743
law 3783
subst 3745 2423 1 3782 3784
+ 0 2436
= 2437 3786
spec 52 129 1042
refl 2424
law 3789
subst 3787 1415 1 3788 3790
subst 3742 3743 2298 3785 3791
subst 3742 2298 1 3730 3792
refl 3739
law 3794
subst 3741 2424 1 3793 3795
+ 0 2437
= 2438 3797
spec 52 114 1042
refl 2425
law 3800
subst 3798 1414 1 3799 3801
subst 3738 3739 2298 3796 3802
subst 3738 2298 1 3730 3803
refl 3735
law 3805
subst 3737 2425 1 3804 3806
+ 0 2438
= 3080 3808
spec 52 20 1042
refl 3072
law 3811
subst 3809 710 1 3810 3812
subst 3734 3735 2298 3807 3813
subst 3734 2298 1 3730 3814
refl 3731
law 3816
subst 3733 3072 1 3815 3817
+ 0 3080
= 3451 3819
spec 52 8 1042
refl 3445
law 3822
subst 3820 620 1 3821 3823
subst 3728 3731 2298 3818 3824
subst 3728 2298 1 3730 3825
refl 3725
law 3827
subst 3727 3445 1 3826 3828
+ 0 3451
= 3707 3830
spec 59 0 1042
refl 3446
law 3833
subst 3831 58 0 3832 3834
subst 3722 3725 2 3829 3835
subst 3722 2 0 3724 3836
subst 3721 3446 0 3837 3834
mp 3706 3720 3838
+ 620 3081
= 0 3840
= 3840 0
+ 1 8
spec 6 8 1042
+ 1 3073
+ 1 3081
= 3846 5
= 3081 0
+ 8 1
add0 8
law 3850
+ 8 3072
+ 20 3080
= 3853 28
refl 3852
law 3855
subst 3854 3072 1 3815 3856
= 3081 3819
spec 59 8 1042
refl 3073
law 3860
subst 3858 1386 8 3859 3861
subst 3848 3852 3849 3857 3862
subst 3848 3849 8 3851 3863
refl 3845
law 3865
subst 3847 3073 8 3864 3866
+ 0 3081
= 3840 3868
spec 52 0 1042
refl 3447
law 3871
subst 3869 51 1 3870 3872
subst 3842 3845 3843 3867 3873
subst 3842 3843 8 3844 3874
subst 3841 3447 8 3875 3872
mp 3705 3839 3876
subst 3444 3448 3074 3704 3877
mp 3420 3443 3878
= 54 3075
+ 620 0
= 54 3881
imp 3423 3882
spec 715 0 1042
spec 714 54 3884
spec 3883 3075 3885
= 54 2788
= 54 711
imp 3423 3888
+ 1414 0
= 8 3890
imp 106 3891
all 3892
spec 715 8 1042
spec 3893 54 3894
spec 3889 2788 3895
= 54 2787
= 54 3890
imp 3423 3898
+ 1415 0
= 8 3900
imp 106 3901
all 3902
spec 715 20 1042
spec 3903 54 3904
spec 3899 2787 3905
= 54 2786
= 54 3900
imp 3423 3908
+ 1416 0
= 8 3910
imp 106 3911
all 3912
spec 715 114 1042
spec 3913 54 3914
spec 3909 2786 3915
= 54 1964
= 54 3910
imp 3423 3918
+ 1405 0
= 8 3920
imp 106 3921
all 3922
spec 715 129 1042
spec 3923 54 3924
spec 3919 1964 3925
= 54 1963
= 54 3920
imp 3423 3928
+ 1417 0
= 8 3930
imp 106 3931
all 3932
spec 715 280 1042
spec 3933 54 3934
spec 3929 1963 3935
= 54 1418
= 54 3930
imp 3423 3938
+ 1439 0
= 8 3940
imp 106 3941
all 3942
spec 715 673 1042
spec 3943 54 3944
spec 3939 1418 3945
= 54 54
= 54 3940
imp 3423 3948
+ 1472 0
= 8 3950
imp 106 3951
all 3952
spec 715 760 1042
spec 3953 54 3954
spec 3949 54 3955
refl 54
law 3957
mp 3947 3956 3958
mp 3937 3946 3959
mp 3927 3936 3960
mp 3917 3926 3961
mp 3907 3916 3962
mp 3897 3906 3963
mp 3887 3896 3964
mp 3880 3886 3965
mp 3419 3879 3966
subst 3071 3077 2790 3418 3967
mp 3046 3070 3968
+ 1389 2424
+ 710 3970
+ 620 3971
+ 51 3972
+ 1414 2791
+ 710 3974
+ 620 3975
+ 51 3976
+ 3973 3977
+ 3972 3976
= 3979 2794
+ 1390 2437
+ 1414 3981
+ 710 3982
+ 1415 2803
+ 1414 3984
+ 710 3985
+ 3983 3986
= 3987 2806
+ 51 3983
+ 51 3986
+ 3989 3990
= 3991 2810
imp 3988 3992
imp 2299 3993
+ 1391 2454
+ 1415 3995
+ 1414 3996
+ 1416 2819
+ 1415 3998
+ 1414 3999
+ 3997 4000
= 4001 8
+ 51 3997
+ 51 4000
+ 4003 4004
= 4005 2313
imp 4002 4006
imp 2299 4007
all 4008
+ 1392 2472
+ 1416 4010
+ 1415 4011
+ 1405 2836
+ 1416 4013
+ 1415 4014
+ 4012 4015
= 4016 8
+ 51 4012
+ 51 4015
+ 4018 4019
= 4020 586
imp 4017 4021
imp 2318 4022
all 4023
all 4024
+ 1393 3119
+ 1405 4026
+ 1416 4027
+ 4028 114
= 4029 8
+ 51 4028
+ 4031 1528
= 4032 586
imp 4030 4033
imp 2318 4034
all 4035
all 4036
all 4037
spec 2346 3972 2347
spec 4038 3976 4039
spec 4025 1 4040
spec 4009 2794 4041
spec 3994 0 4042
mp 2299 4043 2353
+ 3971 3975
= 4045 2793
+ 3982 3985
= 4047 2805
+ 51 3982
+ 51 3985
+ 4049 4050
= 4051 2875
imp 4048 4052
imp 2299 4053
+ 3996 3999
= 4055 8
+ 51 3996
+ 51 3999
+ 4057 4058
= 4059 2313
imp 4056 4060
imp 2299 4061
all 4062
+ 4011 4014
= 4064 8
+ 51 4011
+ 51 4014
+ 4066 4067
= 4068 586
imp 4065 4069
imp 2318 4070
all 4071
all 4072
+ 4027 114
= 4074 8
+ 51 4027
+ 4076 1528
= 4077 586
imp 4075 4078
imp 2318 4079
all 4080
all 4081
all 4082
spec 2346 3971 2347
spec 4083 3975 4084
spec 4073 1 4085
spec 4063 2793 4086
spec 4054 8 4087
mp 2299 4088 2353
+ 3970 3974
= 4090 2792
+ 3981 3984
= 4092 2804
+ 51 3981
+ 51 3984
+ 4094 4095
= 4096 2920
imp 4093 4097
imp 2299 4098
+ 3995 3998
= 4100 8
+ 51 3995
+ 51 3998
+ 4102 4103
= 4104 2313
imp 4101 4105
imp 2299 4106
all 4107
+ 4010 4013
= 4109 8
+ 51 4010
+ 51 4013
+ 4111 4112
= 4113 586
imp 4110 4114
imp 2318 4115
all 4116
all 4117
+ 4026 114
= 4119 8
+ 51 4026
+ 4121 1528
= 4122 586
imp 4120 4123
imp 2318 4124
all 4125
all 4126
all 4127
spec 2346 3970 2347
spec 4128 3974 4129
spec 4118 1 4130
spec 4108 2792 4131
spec 4099 20 4132
mp 2299 4133 2353
+ 2424 2791
= 4135 2791
+ 2437 2803
= 4137 2803
+ 58 2437
+ 51 2803
+ 4139 4140
= 4141 2965
imp 4138 4142
imp 1430 4143
+ 2454 2819
= 4145 8
+ 58 2454
+ 51 2819
+ 4147 4148
= 4149 1485
imp 4146 4150
imp 1430 4151
all 4152
+ 2472 2836
= 4154 8
+ 58 2472
+ 51 2836
+ 4156 4157
= 4158 586
imp 4155 4159
imp 1490 4160
all 4161
all 4162
+ 58 3119
+ 4164 1528
= 4165 586
imp 3250 4166
imp 1490 4167
all 4168
all 4169
all 4170
spec 1544 2424 1557
spec 4171 2791 4172
spec 4163 54 4173
spec 4153 2791 4174
spec 4144 114 4175
mp 1430 4176 1563
+ 2627 3006
= 4178 3006
imp 3597 4179
imp 1822 4180
+ 2634 3012
= 4182 1485
imp 3603 4183
imp 1822 4184
all 4185
+ 2642 3019
= 4187 586
imp 3610 4188
imp 1841 4189
all 4190
all 4191
+ 3290 1649
= 4193 586
imp 3289 4194
imp 1841 4195
all 4196
all 4197
all 4198
spec 1870 2423 1883
spec 4199 2423 4200
spec 4192 54 4201
spec 4186 2423 4202
spec 4181 129 4203
mp 1822 4204 1889
mp 3595 4205 3699
mp 4136 4177 4206
mp 4091 4134 4207
mp 4046 4089 4208
mp 3980 4044 4209
= 129 3977
= 114 3973
+ 620 3983
= 129 4213
= 280 0
+ 4213 0
= 1306 4216
imp 4215 4217
imp 4214 4218
= 280 8
= 673 0
= 1202 11
imp 4221 4222
imp 4220 4223
all 4224
= 673 8
= 1174 11
imp 545 4227
imp 4226 4228
all 4229
all 4230
spec 706 114 1042
spec 4231 129 4232
spec 4225 3973 4233
spec 4219 3977 4234
= 0 4213
= 4213 0
spec 6 114 1042
+ 1 3972
+ 1 3983
= 4240 5
= 3983 0
+ 1 3971
+ 1 3982
= 4244 5
= 3982 0
+ 1 3970
+ 1 3981
= 4248 5
= 3981 0
+ 114 1
add0 114
law 4252
+ 114 2424
+ 129 2437
= 4255 130
refl 4254
law 4257
subst 4256 2424 1 3793 4258
= 3981 3797
spec 59 114 1042
refl 3970
law 4262
subst 4260 1389 114 4261 4263
subst 4250 4254 4251 4259 4264
subst 4250 4251 114 4253 4265
refl 4247
law 4267
subst 4249 3970 114 4266 4268
+ 0 3981
= 3982 4270
refl 3971
law 4272
subst 4271 710 1 3810 4273
subst 4246 4247 3396 4269 4274
subst 4246 3396 114 4238 4275
refl 4243
law 4277
subst 4245 3971 114 4276 4278
+ 0 3982
= 3983 4280
refl 3972
law 4282
subst 4281 620 1 3821 4283
subst 4242 4243 3396 4279 4284
subst 4242 3396 114 4238 4285
refl 4239
law 4287
subst 4241 3972 114 4286 4288
+ 0 3983
= 4213 4290
refl 3973
law 4292
subst 4291 51 1 3870 4293
subst 4237 4239 3396 4289 4294
subst 4237 3396 114 4238 4295
subst 4236 3973 114 4296 4293
mp 4212 4235 4297
+ 620 3986
= 0 4299
= 4299 0
+ 1 129
spec 6 129 1042
+ 1 3976
+ 1 3986
= 4305 5
= 3986 0
+ 1 3975
+ 1 3985
= 4309 5
= 3985 0
+ 1 3974
+ 1 3984
= 4313 5
= 3984 0
+ 1 2791
+ 1 2803
= 4317 5
= 2803 0
+ 129 1
add0 129
law 4321
+ 129 2423
+ 280 2436
+ 280 0
= 4324 4325
refl 4323
law 4327
subst 4326 2423 1 3782 4328
= 2803 3786
spec 59 129 1042
refl 2791
law 4332
subst 4330 1390 129 4331 4333
subst 4319 4323 4320 4329 4334
subst 4319 4320 129 4322 4335
refl 4316
law 4337
subst 4318 2791 129 4336 4338
+ 0 2803
= 3984 4340
refl 3974
law 4342
subst 4341 1414 1 3799 4343
subst 4315 4316 4302 4339 4344
subst 4315 4302 129 4303 4345
refl 4312
law 4347
subst 4314 3974 129 4346 4348
+ 0 3984
= 3985 4350
refl 3975
law 4352
subst 4351 710 1 3810 4353
subst 4311 4312 4302 4349 4354
subst 4311 4302 129 4303 4355
refl 4308
law 4357
subst 4310 3975 129 4356 4358
+ 0 3985
= 3986 4360
refl 3976
law 4362
subst 4361 620 1 3821 4363
subst 4307 4308 4302 4359 4364
subst 4307 4302 129 4303 4365
refl 4304
law 4367
subst 4306 3976 129 4366 4368
+ 0 3986
= 4299 4370
refl 3977
law 4372
subst 4371 51 1 3870 4373
subst 4301 4304 4302 4369 4374
subst 4301 4302 129 4303 4375
subst 4300 3977 129 4376 4373
mp 4211 4298 4377
subst 3049 3978 2795 4210 4378
mp 3045 3969 4379
subst 2785 2796 2420 3044 4380
mp 2760 2784 4381
+ 620 2440
= 0 4383
= 4383 0
+ 1 20
spec 6 20 1042
+ 1 2427
+ 1 2440
= 4389 5
= 2440 0
+ 1 2426
+ 1 2439
= 4393 5
= 2439 0
+ 20 1
add0 20
law 4397
+ 20 2425
+ 114 2438
= 4400 115
refl 4399
law 4402
subst 4401 2425 1 3804 4403
= 2439 3808
spec 59 20 1042
refl 2426
law 4407
subst 4405 1404 20 4406 4408
subst 4395 4399 4396 4404 4409
subst 4395 4396 20 4398 4410
refl 4392
law 4412
subst 4394 2426 20 4411 4413
+ 0 2439
= 2440 4415
refl 2427
law 4417
subst 4416 620 1 3821 4418
subst 4391 4392 4386 4414 4419
subst 4391 4386 20 4387 4420
refl 4388
law 4422
subst 4390 2427 20 4421 4423
+ 0 2440
= 4383 4425
refl 2428
law 4427
subst 4426 51 1 3870 4428
subst 4385 4388 4386 4424 4429
subst 4385 4386 20 4387 4430
subst 4384 2428 20 4431 4428
mp 2759 4382 4432
subst 2417 2429 1969 2758 4433
mp 2392 2416 4434
+ 1416 1971
+ 1415 4436
+ 1414 4437
+ 710 4438
+ 620 4439
+ 51 4440
+ 1391 2422
+ 1415 4442
+ 1414 4443
+ 710 4444
+ 620 4445
+ 51 4446
+ 4441 4447
+ 4440 4446
= 4449 1976
+ 1405 1988
+ 1416 4451
+ 1415 4452
+ 1414 4453
+ 710 4454
+ 1392 2435
+ 1416 4456
+ 1415 4457
+ 1414 4458
+ 710 4459
+ 4455 4460
= 4461 1993
+ 51 4455
+ 51 4460
+ 4463 4464
= 4465 1997
imp 4462 4466
imp 2299 4467
+ 1417 2009
+ 1405 4469
+ 1416 4470
+ 1415 4471
+ 1414 4472
+ 1393 2452
+ 1405 4474
+ 1416 4475
+ 1415 4476
+ 1414 4477
+ 4473 4478
= 4479 8
+ 51 4473
+ 51 4478
+ 4481 4482
= 4483 2313
imp 4480 4484
imp 2299 4485
all 4486
+ 1439 2031
+ 1417 4488
+ 1405 4489
+ 1416 4490
+ 1415 4491
+ 1431 2470
+ 1417 4493
+ 1405 4494
+ 1416 4495
+ 1415 4496
+ 4492 4497
= 4498 8
+ 51 4492
+ 51 4497
+ 4500 4501
= 4502 586
imp 4499 4503
imp 2318 4504
all 4505
all 4506
+ 1517 1
+ 1499 4508
+ 1472 4509
+ 1439 4510
+ 1417 4511
+ 1405 4512
+ 1416 4513
+ 4514 114
= 4515 8
+ 51 4514
+ 4517 1528
= 4518 586
imp 4516 4519
imp 2318 4520
all 4521
all 4522
all 4523
spec 2346 4440 2347
spec 4524 4446 4525
spec 4507 1 4526
spec 4487 1976 4527
spec 4468 0 4528
mp 2299 4529 2353
+ 4439 4445
= 4531 1975
+ 4454 4459
= 4533 1992
+ 51 4454
+ 51 4459
+ 4535 4536
= 4537 2076
imp 4534 4538
imp 2299 4539
+ 4472 4477
= 4541 8
+ 51 4472
+ 51 4477
+ 4543 4544
= 4545 2313
imp 4542 4546
imp 2299 4547
all 4548
+ 4491 4496
= 4550 8
+ 51 4491
+ 51 4496
+ 4552 4553
= 4554 586
imp 4551 4555
imp 2318 4556
all 4557
all 4558
+ 4513 114
= 4560 8
+ 51 4513
+ 4562 1528
= 4563 586
imp 4561 4564
imp 2318 4565
all 4566
all 4567
all 4568
spec 2346 4439 2347
spec 4569 4445 4570
spec 4559 1 4571
spec 4549 1975 4572
spec 4540 8 4573
mp 2299 4574 2353
+ 4438 4444
= 4576 1974
+ 4453 4458
= 4578 1991
+ 51 4453
+ 51 4458
+ 4580 4581
= 4582 2121
imp 4579 4583
imp 2299 4584
+ 4471 4476
= 4586 8
+ 51 4471
+ 51 4476
+ 4588 4589
= 4590 2313
imp 4587 4591
imp 2299 4592
all 4593
+ 4490 4495
= 4595 8
+ 51 4490
+ 51 4495
+ 4597 4598
= 4599 586
imp 4596 4600
imp 2318 4601
all 4602
all 4603
+ 4512 114
= 4605 8
+ 51 4512
+ 4607 1528
= 4608 586
imp 4606 4609
imp 2318 4610
all 4611
all 4612
all 4613
spec 2346 4438 2347
spec 4614 4444 4615
spec 4604 1 4616
spec 4594 1974 4617
spec 4585 20 4618
mp 2299 4619 2353
+ 4437 4443
= 4621 1973
+ 4452 4457
= 4623 1990
+ 51 4452
+ 51 4457
+ 4625 4626
= 4627 2166
imp 4624 4628
imp 2299 4629
+ 4470 4475
= 4631 8
+ 51 4470
+ 51 4475
+ 4633 4634
= 4635 2313
imp 4632 4636
imp 2299 4637
all 4638
+ 4489 4494
= 4640 8
+ 51 4489
+ 51 4494
+ 4642 4643
= 4644 586
imp 4641 4645
imp 2318 4646
all 4647
all 4648
+ 4511 114
= 4650 8
+ 51 4511
+ 4652 1528
= 4653 586
imp 4651 4654
imp 2318 4655
all 4656
all 4657
all 4658
spec 2346 4437 2347
spec 4659 4443 4660
spec 4649 1 4661
spec 4639 1973 4662
spec 4630 114 4663
mp 2299 4664 2353
+ 4436 4442
= 4666 1972
+ 4451 4456
= 4668 1989
+ 51 4451
+ 51 4456
+ 4670 4671
= 4672 2211
imp 4669 4673
imp 2299 4674
+ 4469 4474
= 4676 8
+ 51 4469
+ 51 4474
+ 4678 4679
= 4680 2313
imp 4677 4681
imp 2299 4682
all 4683
+ 4488 4493
= 4685 8
+ 51 4488
+ 51 4493
+ 4687 4688
= 4689 586
imp 4686 4690
imp 2318 4691
all 4692
all 4693
+ 4510 114
= 4695 8
+ 51 4510
+ 4697 1528
= 4698 586
imp 4696 4699
imp 2318 4700
all 4701
all 4702
all 4703
spec 2346 4436 2347
spec 4704 4442 4705
spec 4694 1 4706
spec 4684 1972 4707
spec 4675 129 4708
mp 2299 4709 2353
+ 1971 2422
= 4711 1971
+ 1988 2435
= 4713 1988
+ 51 1988
+ 58 2435
+ 4715 4716
= 4717 2256
imp 4714 4718
imp 1822 4719
+ 2009 2452
= 4721 8
+ 51 2009
+ 58 2452
+ 4723 4724
= 4725 1485
imp 4722 4726
imp 1822 4727
all 4728
+ 2031 2470
= 4730 8
+ 51 2031
+ 58 2470
+ 4732 4733
= 4734 586
imp 4731 4735
imp 1841 4736
all 4737
all 4738
+ 4509 114
= 4740 8
+ 51 4509
+ 4742 1649
= 4743 586
imp 4741 4744
imp 1841 4745
all 4746
all 4747
all 4748
spec 1870 1971 1883
spec 4749 2422 4750
spec 4739 54 4751
spec 4729 1971 4752
spec 4720 280 4753
mp 1822 4754 1889
+ 1970 2421
= 4756 1970
+ 1987 2434
= 4758 1987
+ 2303 2697
= 4760 2303
imp 4759 4761
imp 2299 4762
+ 2008 2451
= 4764 8
+ 2311 2704
= 4766 2313
imp 4765 4767
imp 2299 4768
all 4769
+ 2030 2469
= 4771 8
+ 2322 2712
= 4773 586
imp 4772 4774
imp 2318 4775
all 4776
all 4777
+ 4508 114
= 4779 8
+ 51 4508
+ 4781 1528
= 4782 586
imp 4780 4783
imp 2318 4784
all 4785
all 4786
all 4787
spec 2346 1970 2347
spec 4788 2421 4789
spec 4778 1 4790
spec 4770 1970 4791
spec 4763 673 4792
mp 2299 4793 2353
+ 2355 2724
= 4795 2355
imp 2299 4796
imp 1430 4797
= 4795 1485
imp 3682 4799
imp 1430 4800
all 4801
= 4795 586
imp 3682 4803
imp 1490 4804
all 4805
all 4806
+ 2355 1528
= 4808 586
imp 3397 4809
imp 1490 4810
all 4811
all 4812
all 4813
spec 1544 1 1557
spec 4814 1 4815
spec 4807 54 4816
spec 4802 1 4817
spec 4798 760 4818
mp 1430 4819 1563
mp 2299 4820 2353
mp 4757 4794 4821
mp 4712 4755 4822
mp 4667 4710 4823
mp 4622 4665 4824
mp 4577 4620 4825
mp 4532 4575 4826
mp 4450 4530 4827
= 280 4447
= 760 4441
+ 620 4455
= 734 4831
+ 4831 0
= 1309 4833
imp 4221 4834
imp 4832 4835
= 738 8
= 760 0
= 1333 11
imp 4838 4839
imp 4837 4840
all 4841
= 762 8
+ 762 20
= 4844 11
imp 545 4845
imp 4843 4846
all 4847
all 4848
spec 706 760 1042
spec 4849 280 4850
spec 4842 4441 4851
spec 4836 4447 4852
= 0 4831
= 4831 0
+ 1 760
spec 6 760 1042
+ 1 4440
+ 1 4455
= 4859 5
= 4455 0
+ 1 4439
+ 1 4454
= 4863 5
= 4454 0
+ 1 4438
+ 1 4453
= 4867 5
= 4453 0
+ 1 4437
+ 1 4452
= 4871 5
= 4452 0
+ 1 4436
+ 1 4451
= 4875 5
= 4451 0
+ 1 1971
+ 1 1988
= 4879 5
= 1988 0
+ 1 1970
+ 1 1987
= 4883 5
= 1987 0
+ 760 1
add0 760
law 4887
= 1987 2
spec 59 760 1042
refl 1970
law 4891
subst 4889 1393 760 4890 4892
subst 4885 4886 760 4888 4893
refl 4882
law 4895
subst 4884 1970 760 4894 4896
+ 0 1987
= 1988 4898
refl 1971
law 4900
subst 4899 1405 1 3766 4901
subst 4881 4882 4856 4897 4902
subst 4881 4856 760 4857 4903
refl 4878
law 4905
subst 4880 1971 760 4904 4906
+ 0 1988
= 4451 4908
refl 4436
law 4910
subst 4909 1416 1 3777 4911
subst 4877 4878 4856 4907 4912
subst 4877 4856 760 4857 4913
refl 4874
law 4915
subst 4876 4436 760 4914 4916
+ 0 4451
= 4452 4918
refl 4437
law 4920
subst 4919 1415 1 3788 4921
subst 4873 4874 4856 4917 4922
subst 4873 4856 760 4857 4923
refl 4870
law 4925
subst 4872 4437 760 4924 4926
+ 0 4452
= 4453 4928
refl 4438
law 4930
subst 4929 1414 1 3799 4931
subst 4869 4870 4856 4927 4932
subst 4869 4856 760 4857 4933
refl 4866
law 4935
subst 4868 4438 760 4934 4936
+ 0 4453
= 4454 4938
refl 4439
law 4940
subst 4939 710 1 3810 4941
subst 4865 4866 4856 4937 4942
subst 4865 4856 760 4857 4943
refl 4862
law 4945
subst 4864 4439 760 4944 4946
+ 0 4454
= 4455 4948
refl 4440
law 4950
subst 4949 620 1 3821 4951
subst 4861 4862 4856 4947 4952
subst 4861 4856 760 4857 4953
refl 4858
law 4955
subst 4860 4440 760 4954 4956
+ 0 4455
= 4831 4958
refl 4441
law 4960
subst 4959 51 1 3870 4961
subst 4855 4858 4856 4957 4962
subst 4855 4856 760 4857 4963
subst 4854 4441 760 4964 4961
mp 4830 4853 4965
+ 620 4460
= 0 4967
= 4967 0
spec 6 280 1042
+ 1 4446
+ 1 4460
= 4972 5
= 4460 0
+ 1 4445
+ 1 4459
= 4976 5
= 4459 0
+ 1 4444
+ 1 4458
= 4980 5
= 4458 0
+ 1 4443
+ 1 4457
= 4984 5
= 4457 0
+ 1 4442
+ 1 4456
= 4988 5
= 4456 0
+ 280 1
add0 280
law 4992
+ 280 2422
+ 673 2435
+ 673 0
= 4995 4996
refl 4994
law 4998
subst 4997 2422 1 3771 4999
= 4456 3775
spec 59 280 1042
refl 4442
law 5003
subst 5001 1391 280 5002 5004
subst 4990 4994 4991 5000 5005
subst 4990 4991 280 4993 5006
refl 4987
law 5008
subst 4989 4442 280 5007 5009
+ 0 4456
= 4457 5011
refl 4443
law 5013
subst 5012 1415 1 3788 5014
subst 4986 4987 1871 5010 5015
subst 4986 1871 280 4970 5016
refl 4983
law 5018
subst 4985 4443 280 5017 5019
+ 0 4457
= 4458 5021
refl 4444
law 5023
subst 5022 1414 1 3799 5024
subst 4982 4983 1871 5020 5025
subst 4982 1871 280 4970 5026
refl 4979
law 5028
subst 4981 4444 280 5027 5029
+ 0 4458
= 4459 5031
refl 4445
law 5033
subst 5032 710 1 3810 5034
subst 4978 4979 1871 5030 5035
subst 4978 1871 280 4970 5036
refl 4975
law 5038
subst 4977 4445 280 5037 5039
+ 0 4459
= 4460 5041
refl 4446
law 5043
subst 5042 620 1 3821 5044
subst 4974 4975 1871 5040 5045
subst 4974 1871 280 4970 5046
refl 4971
law 5048
subst 4973 4446 280 5047 5049
+ 0 4460
= 4967 5051
refl 4447
law 5053
subst 5052 51 1 3870 5054
subst 4969 4971 1871 5050 5055
subst 4969 1871 280 4970 5056
subst 4968 4447 280 5057 5054
mp 4829 4966 5058
subst 2395 4448 1977 4828 5059
mp 2391 4435 5060
subst 1962 1978 1413 2390 5061
mp 1932 1961 5062
+ 54 1174
+ 54 1236
= 5065 0
+ 1392 2421
+ 1416 5067
+ 1415 5068
+ 1414 5069
+ 1404 5070
+ 620 5071
+ 51 5072
+ 3076 5073
+ 3075 5072
= 5075 1424
+ 1393 2434
+ 1405 5077
+ 1416 5078
+ 1415 5079
+ 1389 5080
+ 710 5081
+ 3082 5082
= 5083 1446
+ 51 5082
+ 3086 5085
= 5086 1458
imp 5084 5087
imp 2299 5088
+ 1431 2451
+ 1417 5090
+ 1405 5091
+ 1416 5092
+ 1390 5093
+ 1414 5094
+ 3093 5095
= 5096 8
+ 51 5095
+ 3097 5098
= 5099 2313
imp 5097 5100
imp 2299 5101
all 5102
+ 1464 2469
+ 1439 5104
+ 1417 5105
+ 1405 5106
+ 1391 5107
+ 1415 5108
+ 3105 5109
= 5110 8
+ 51 5109
+ 3109 5112
= 5113 586
imp 5111 5114
imp 2318 5115
all 5116
all 5117
+ 1416 2852
+ 5119 114
= 5120 8
+ 51 5119
+ 5122 1528
= 5123 586
imp 5121 5124
imp 2318 5125
all 5126
all 5127
all 5128
spec 2346 3075 2347
spec 5129 5072 5130
spec 5118 1 5131
spec 5103 1424 5132
spec 5089 0 5133
mp 2299 5134 2353
+ 2788 5071
= 5136 1423
+ 2801 5081
= 5138 1445
+ 51 5081
+ 3144 5140
= 5141 1570
imp 5139 5142
imp 2299 5143
+ 2817 5094
= 5145 8
+ 51 5094
+ 3152 5147
= 5148 2313
imp 5146 5149
imp 2299 5150
all 5151
+ 2834 5108
= 5153 8
+ 51 5108
+ 3161 5155
= 5156 586
imp 5154 5157
imp 2318 5158
all 5159
all 5160
+ 51 2852
+ 5162 1528
= 5163 586
imp 2900 5164
imp 2318 5165
all 5166
all 5167
all 5168
spec 2346 2788 2347
spec 5169 5071 5170
spec 5161 1 5171
spec 5152 1423 5172
spec 5144 8 5173
mp 2299 5174 2353
+ 2787 5070
= 5176 1422
+ 2800 5080
= 5178 1444
+ 58 5080
+ 2919 5180
= 5181 1618
imp 5179 5182
imp 1822 5183
+ 2816 5093
= 5185 8
+ 58 5093
+ 2927 5187
= 5188 1485
imp 5186 5189
imp 1822 5190
all 5191
+ 2833 5107
= 5193 8
+ 58 5107
+ 2936 5195
= 5196 586
imp 5194 5197
imp 1841 5198
all 5199
all 5200
+ 2946 1649
= 5202 586
imp 2945 5203
imp 1841 5204
all 5205
all 5206
all 5207
spec 1870 2787 1883
spec 5208 5070 5209
spec 5201 54 5210
spec 5192 1422 5211
spec 5184 20 5212
mp 1822 5213 1889
+ 2786 5069
= 5215 1421
+ 2799 5079
= 5217 1443
+ 51 5079
+ 2964 5219
= 5220 1686
imp 5218 5221
imp 2299 5222
+ 2815 5092
= 5224 8
+ 51 5092
+ 2972 5226
= 5227 2313
imp 5225 5228
imp 2299 5229
all 5230
+ 2832 5106
= 5232 8
+ 51 5106
+ 2981 5234
= 5235 586
imp 5233 5236
imp 2318 5237
all 5238
all 5239
+ 2991 1528
= 5241 586
imp 2990 5242
imp 2318 5243
all 5244
all 5245
all 5246
spec 2346 2786 2347
spec 5247 5069 5248
spec 5240 1 5249
spec 5231 1421 5250
spec 5223 114 5251
mp 2299 5252 2353
+ 1964 5068
= 5254 1420
+ 1982 5078
= 5256 1442
+ 51 5078
+ 3005 5258
= 5259 1732
imp 5257 5260
imp 2299 5261
+ 2003 5091
= 5263 8
+ 51 5091
+ 3011 5265
= 5266 2313
imp 5264 5267
imp 2299 5268
all 5269
+ 2025 5105
= 5271 8
+ 51 5105
+ 3018 5273
= 5274 586
imp 5272 5275
imp 2318 5276
all 5277
all 5278
+ 3026 1528
= 5280 586
imp 2236 5281
imp 2318 5282
all 5283
all 5284
all 5285
spec 2346 1964 2347
spec 5286 5068 5287
spec 5279 1 5288
spec 5270 1420 5289
spec 5262 129 5290
mp 2299 5291 2353
+ 1963 5067
= 5293 1419
+ 1981 5077
= 5295 1441
+ 51 5077
+ 2255 5297
= 5298 1778
imp 5296 5299
imp 2299 5300
+ 2002 5090
= 5302 8
+ 51 5090
+ 2263 5304
= 5305 2313
imp 5303 5306
imp 2299 5307
all 5308
+ 2024 5104
= 5310 8
+ 51 5104
+ 2272 5312
= 5313 586
imp 5311 5314
imp 2318 5315
all 5316
all 5317
spec 2686 5067 2687
spec 5318 1 5319
spec 5309 1419 5320
spec 5301 280 5321
mp 2299 5322 2353
+ 58 2434
+ 2302 5324
= 5325 1826
imp 2696 5326
imp 1822 5327
+ 58 2451
+ 2310 5329
= 5330 1485
imp 2703 5331
imp 1822 5332
all 5333
+ 58 2469
+ 2321 5335
= 5336 586
imp 2711 5337
imp 1841 5338
all 5339
all 5340
+ 2331 1649
= 5342 586
imp 2330 5343
imp 1841 5344
all 5345
all 5346
all 5347
spec 1870 1418 1883
spec 5348 2421 5349
spec 5341 54 5350
spec 5334 1418 5351
spec 5328 673 5352
mp 1822 5353 1889
mp 2694 5354 2751
mp 5294 5323 5355
mp 5255 5292 5356
mp 5216 5253 5357
mp 5177 5214 5358
mp 5137 5175 5359
mp 5076 5135 5360
= 1174 5073
+ 620 3082
= 54 5363
= 1236 0
+ 5363 0
= 5065 5366
imp 5365 5367
imp 5364 5368
= 54 8
= 1271 0
+ 54 1271
= 5372 11
imp 5371 5373
imp 5370 5374
all 5375
+ 54 20
= 5377 11
imp 545 5378
imp 5370 5379
all 5380
all 5381
spec 706 54 1042
spec 5382 1174 5383
spec 5376 3076 5384
spec 5369 5073 5385
mp 3419 5386 3966
+ 710 5070
+ 620 5388
+ 51 5389
+ 5390 2428
+ 5389 2427
= 5392 5072
+ 1414 5080
+ 710 5394
+ 5395 2440
= 5396 5082
+ 51 5395
+ 5398 2444
= 5399 5085
imp 5397 5400
imp 2299 5401
+ 1415 5093
+ 1414 5403
+ 5404 2457
= 5405 8
+ 51 5404
+ 5407 2461
= 5408 2313
imp 5406 5409
imp 2299 5410
all 5411
+ 1416 5107
+ 1415 5413
+ 5414 2475
= 5415 8
+ 51 5414
+ 5417 2479
= 5418 586
imp 5416 5419
imp 2318 5420
all 5421
all 5422
+ 1491 3116
+ 1472 5424
+ 1439 5425
+ 1417 5426
+ 1405 5427
+ 1416 5428
+ 5429 114
= 5430 8
+ 51 5429
+ 5432 1528
= 5433 586
imp 5431 5434
imp 2318 5435
all 5436
all 5437
all 5438
spec 2346 5389 2347
spec 5439 2427 5440
spec 5423 1 5441
spec 5412 5072 5442
spec 5402 0 5443
mp 2299 5444 2353
+ 5388 2426
= 5446 5071
+ 5394 2439
= 5448 5081
+ 51 5394
+ 5450 2509
= 5451 5140
imp 5449 5452
imp 2299 5453
+ 5403 2456
= 5455 8
+ 51 5403
+ 5457 2517
= 5458 2313
imp 5456 5459
imp 2299 5460
all 5461
+ 5413 2474
= 5463 8
+ 51 5413
+ 5465 2526
= 5466 586
imp 5464 5467
imp 2318 5468
all 5469
all 5470
+ 5428 114
= 5472 8
+ 51 5428
+ 5474 1528
= 5475 586
imp 5473 5476
imp 2318 5477
all 5478
all 5479
all 5480
spec 2346 5388 2347
spec 5481 2426 5482
spec 5471 1 5483
spec 5462 5071 5484
spec 5454 8 5485
mp 2299 5486 2353
+ 5070 2425
= 5488 5070
+ 5080 2438
= 5490 5080
+ 51 5080
+ 5492 2554
= 5493 5180
imp 5491 5494
imp 1822 5495
+ 5093 2455
= 5497 8
+ 51 5093
+ 5499 2562
= 5500 1485
imp 5498 5501
imp 1822 5502
all 5503
+ 5107 2473
= 5505 8
+ 51 5107
+ 5507 2571
= 5508 586
imp 5506 5509
imp 1841 5510
all 5511
all 5512
+ 5427 114
= 5514 8
+ 51 5427
+ 5516 1649
= 5517 586
imp 5515 5518
imp 1841 5519
all 5520
all 5521
all 5522
spec 1870 5070 1883
spec 5523 2425 5524
spec 5513 54 5525
spec 5504 5070 5526
spec 5496 20 5527
mp 1822 5528 1889
+ 5069 2424
= 5530 5069
+ 5079 2437
= 5532 5079
+ 5219 2596
= 5534 5219
imp 5533 5535
imp 2299 5536
+ 5092 2454
= 5538 8
+ 5226 2603
= 5540 2313
imp 5539 5541
imp 2299 5542
all 5543
+ 5106 2472
= 5545 8
+ 5234 2611
= 5547 586
imp 5546 5548
imp 2318 5549
all 5550
all 5551
+ 5426 114
= 5553 8
+ 51 5426
+ 5555 1528
= 5556 586
imp 5554 5557
imp 2318 5558
all 5559
all 5560
all 5561
spec 2346 5069 2347
spec 5562 2424 5563
spec 5552 1 5564
spec 5544 5069 5565
spec 5537 114 5566
mp 2299 5567 2353
+ 5068 2423
= 5569 5068
+ 5078 2436
= 5571 5078
+ 5258 2627
= 5573 5258
imp 5572 5574
imp 2299 5575
+ 5091 2453
= 5577 8
+ 5265 2634
= 5579 2313
imp 5578 5580
imp 2299 5581
all 5582
+ 5105 2471
= 5584 8
+ 5273 2642
= 5586 586
imp 5585 5587
imp 2318 5588
all 5589
all 5590
+ 5425 114
= 5592 8
+ 51 5425
+ 5594 1528
= 5595 586
imp 5593 5596
imp 2318 5597
all 5598
all 5599
all 5600
spec 2346 5068 2347
spec 5601 2423 5602
spec 5591 1 5603
spec 5583 5068 5604
spec 5576 129 5605
mp 2299 5606 2353
+ 5067 2422
= 5608 5067
+ 5077 2435
= 5610 5077
+ 5297 2658
= 5612 5297
imp 5611 5613
imp 2299 5614
+ 5090 2452
= 5616 8
+ 5304 2665
= 5618 2313
imp 5617 5619
imp 2299 5620
all 5621
+ 5104 2470
= 5623 8
+ 5312 2673
= 5625 586
imp 5624 5626
imp 2318 5627
all 5628
all 5629
+ 5424 114
= 5631 8
+ 51 5424
+ 5633 1528
= 5634 586
imp 5632 5635
imp 2318 5636
all 5637
all 5638
all 5639
spec 2346 5067 2347
spec 5640 2422 5641
spec 5630 1 5642
spec 5622 5067 5643
spec 5615 280 5644
mp 2299 5645 2353
+ 5324 2697
= 5647 5324
imp 3653 5648
imp 1430 5649
+ 5329 2704
= 5651 1485
imp 3659 5652
imp 1430 5653
all 5654
+ 5335 2712
= 5656 586
imp 3666 5657
imp 1490 5658
all 5659
all 5660
+ 58 3116
+ 5662 1528
= 5663 586
imp 3367 5664
imp 1490 5665
all 5666
all 5667
all 5668
spec 1544 2421 1557
spec 5669 2421 5670
spec 5661 54 5671
spec 5655 2421 5672
spec 5650 673 5673
mp 1430 5674 1563
mp 3651 5675 3697
mp 5609 5646 5676
mp 5570 5607 5677
mp 5531 5568 5678
mp 5489 5529 5679
mp 5447 5487 5680
mp 5393 5445 5681
= 673 5390
+ 620 5395
= 760 5684
+ 5684 0
= 1236 5686
imp 2763 5687
imp 5685 5688
= 734 8
= 1271 11
imp 2769 5691
imp 5690 5692
all 5693
+ 738 20
= 5695 11
imp 545 5696
imp 4837 5697
all 5698
all 5699
spec 706 673 1042
spec 5700 20 5701
spec 5694 5390 5702
spec 5689 2428 5703
= 0 5684
= 5684 0
+ 1 673
spec 6 673 1042
+ 1 5389
+ 1 5395
= 5710 5
= 5395 0
+ 1 5388
+ 1 5394
= 5714 5
= 5394 0
+ 1 5070
+ 1 5080
= 5718 5
= 5080 0
+ 1 5069
+ 1 5079
= 5722 5
= 5079 0
+ 1 5068
+ 1 5078
= 5726 5
= 5078 0
+ 1 5067
+ 1 5077
= 5730 5
= 5077 0
+ 673 1
add0 673
law 5734
+ 673 2421
+ 760 2434
+ 760 0
= 5737 5738
refl 5736
law 5740
subst 5739 2421 1 3760 5741
= 5077 3764
spec 59 673 1042
refl 5067
law 5745
subst 5743 1392 673 5744 5746
subst 5732 5736 5733 5742 5747
subst 5732 5733 673 5735 5748
refl 5729
law 5750
subst 5731 5067 673 5749 5751
+ 0 5077
= 5078 5753
refl 5068
law 5755
subst 5754 1416 1 3777 5756
subst 5728 5729 5707 5752 5757
subst 5728 5707 673 5708 5758
refl 5725
law 5760
subst 5727 5068 673 5759 5761
+ 0 5078
= 5079 5763
refl 5069
law 5765
subst 5764 1415 1 3788 5766
subst 5724 5725 5707 5762 5767
subst 5724 5707 673 5708 5768
refl 5721
law 5770
subst 5723 5069 673 5769 5771
+ 0 5079
= 5080 5773
refl 5070
law 5775
subst 5774 1414 1 3799 5776
subst 5720 5721 5707 5772 5777
subst 5720 5707 673 5708 5778
refl 5717
law 5780
subst 5719 5070 673 5779 5781
+ 0 5080
= 5394 5783
refl 5388
law 5785
subst 5784 710 1 3810 5786
subst 5716 5717 5707 5782 5787
subst 5716 5707 673 5708 5788
refl 5713
law 5790
subst 5715 5388 673 5789 5791
+ 0 5394
= 5395 5793
refl 5389
law 5795
subst 5794 620 1 3821 5796
subst 5712 5713 5707 5792 5797
subst 5712 5707 673 5708 5798
refl 5709
law 5800
subst 5711 5389 673 5799 5801
+ 0 5395
= 5684 5803
refl 5390
law 5805
subst 5804 51 1 3870 5806
subst 5706 5709 5707 5802 5807
subst 5706 5707 673 5708 5808
subst 5705 5390 673 5809 5806
mp 5683 5704 5810
mp 2759 5811 4432
subst 5365 5391 5073 5682 5812
mp 5362 5387 5813
subst 5066 5074 1425 5361 5814
spec 708 1174 1042
subst 1935 5064 1425 5815 5816
mp 1931 5063 5817
subst 1403 1426 1401 1930 5818
refl 1376
law 5820
subst 1402 1376 1401 5819 5821
+ 51 3445
+ 1401 5823
+ 1400 3445
= 5825 1400
+ 1455 3451
= 5827 1455
+ 51 3451
+ 1460 5829
= 5830 1460
imp 5828 5831
imp 1430 5832
* 1387 129
+ 1464 1387
+ 1431 5835
+ 1393 5836
+ 1392 5837
+ 1391 5838
+ 5834 5839
+ 1389 5840
+ 5841 3460
= 5842 8
+ 58 5841
+ 51 3460
+ 5844 5845
= 5846 1485
imp 5843 5847
imp 1430 5848
all 5849
* 1387 280
+ 1491 1387
+ 1464 5852
+ 1431 5853
+ 1393 5854
+ 1392 5855
+ 5851 5856
+ 1390 5857
+ 5858 3470
= 5859 8
+ 58 5858
+ 51 3470
+ 5861 5862
= 5863 586
imp 5860 5864
imp 1490 5865
all 5866
all 5867
* 1387 673
+ 1517 1387
+ 1491 5870
+ 1464 5871
+ 1431 5872
+ 1393 5873
+ 5869 5874
+ 1391 5875
+ 5876 114
= 5877 8
+ 58 5876
+ 5879 1528
= 5880 586
imp 5878 5881
imp 1490 5882
all 5883
all 5884
all 5885
spec 1544 1400 1557
spec 5886 3445 5887
spec 5868 54 5888
spec 5850 1400 5889
spec 5833 0 5890
mp 1430 5891 1563
+ 1399 3072
= 5893 1399
+ 1454 3080
= 5895 1454
+ 1572 3502
= 5897 1572
imp 5896 5898
imp 1430 5899
+ 5840 3091
= 5901 8
+ 58 5840
+ 5903 3509
= 5904 1485
imp 5902 5905
imp 1430 5906
all 5907
+ 5857 3103
= 5909 8
+ 58 5857
+ 5911 3517
= 5912 586
imp 5910 5913
imp 1490 5914
all 5915
all 5916
+ 5875 114
= 5918 8
+ 58 5875
+ 5920 1528
= 5921 586
imp 5919 5922
imp 1490 5923
all 5924
all 5925
all 5926
spec 1544 1399 1557
spec 5927 3072 5928
spec 5917 54 5929
spec 5908 1399 5930
spec 5900 8 5931
mp 1430 5932 1563
+ 1398 2425
= 5934 1398
+ 1387 1
= 5936 1387
+ 1453 2438
= 5938 1453
+ 1621 3188
= 5940 1621
imp 5939 5941
imp 5937 5942
+ 5839 2455
= 5944 8
+ 1620 5839
+ 5946 3195
= 5947 1630
imp 5945 5948
imp 5937 5949
all 5950
= 5936 20
+ 5856 2473
= 5953 8
+ 1620 5856
+ 5955 3203
= 5956 586
imp 5954 5957
imp 5952 5958
all 5959
all 5960
+ 5874 114
= 5962 8
+ 1620 5874
+ 5964 1528
= 5965 586
imp 5963 5966
imp 5952 5967
all 5968
all 5969
all 5970
+ 1620 129
+ 5972 1528
= 5973 586
imp 720 5974
imp 5952 5975
all 5976
all 5977
all 5978
all 5979
+ 1387 280
= 5981 20
+ 5972 722
= 5983 586
imp 720 5984
imp 5982 5985
all 5986
all 5987
all 5988
all 5989
all 5990
spec 732 1387 1042
spec 5991 1 5992
spec 5980 1398 5993
spec 5971 2425 5994
spec 5961 1387 5995
spec 5951 1398 5996
spec 5943 20 5997
spec 3 1387 1042
mp 5937 5998 5999
+ 1397 2424
= 6001 1397
+ 1452 2437
= 6003 1452
+ 1688 2596
= 6005 1688
imp 6004 6006
imp 1430 6007
+ 5838 2454
= 6009 8
+ 58 5838
+ 6011 2603
= 6012 1485
imp 6010 6013
imp 1430 6014
all 6015
+ 5855 2472
= 6017 8
+ 58 5855
+ 6019 2611
= 6020 586
imp 6018 6021
imp 1490 6022
all 6023
all 6024
+ 5873 114
= 6026 8
+ 58 5873
+ 6028 1528
= 6029 586
imp 6027 6030
imp 1490 6031
all 6032
all 6033
all 6034
spec 1544 1397 1557
spec 6035 2424 6036
spec 6025 54 6037
spec 6016 1397 6038
spec 6008 114 6039
mp 1430 6040 1563
+ 1396 2423
= 6042 1396
+ 1451 2436
= 6044 1451
+ 1734 2627
= 6046 1734
imp 6045 6047
imp 1430 6048
+ 5837 2453
= 6050 8
+ 58 5837
+ 6052 2634
= 6053 1485
imp 6051 6054
imp 1430 6055
all 6056
+ 5854 2471
= 6058 8
+ 58 5854
+ 6060 2642
= 6061 586
imp 6059 6062
imp 1490 6063
all 6064
all 6065
+ 5872 114
= 6067 8
+ 58 5872
+ 6069 1528
= 6070 586
imp 6068 6071
imp 1490 6072
all 6073
all 6074
all 6075
spec 1544 1396 1557
spec 6076 2423 6077
spec 6066 54 6078
spec 6057 1396 6079
spec 6049 129 6080
mp 1430 6081 1563
+ 1395 2422
= 6083 1395
+ 1450 2435
= 6085 1450
+ 1780 2658
= 6087 1780
imp 6086 6088
imp 1430 6089
+ 5836 2452
= 6091 8
+ 58 5836
+ 6093 2665
= 6094 1485
imp 6092 6095
imp 1430 6096
all 6097
+ 5853 2470
= 6099 8
+ 58 5853
+ 6101 2673
= 6102 586
imp 6100 6103
imp 1490 6104
all 6105
all 6106
+ 5871 114
= 6108 8
+ 58 5871
+ 6110 1528
= 6111 586
imp 6109 6112
imp 1490 6113
all 6114
all 6115
all 6116
spec 1544 1395 1557
spec 6117 2422 6118
spec 6107 54 6119
spec 6098 1395 6120
spec 6090 280 6121
mp 1430 6122 1563
+ 1394 2421
= 6124 1394
+ 1449 2434
= 6126 1449
+ 1828 2697
= 6128 1828
imp 6127 6129
imp 1430 6130
+ 5835 2451
= 6132 8
+ 58 5835
+ 6134 2704
= 6135 1485
imp 6133 6136
imp 1430 6137
all 6138
+ 5852 2469
= 6140 8
+ 58 5852
+ 6142 2712
= 6143 586
imp 6141 6144
imp 1490 6145
all 6146
all 6147
+ 5870 114
= 6149 8
+ 58 5870
+ 6151 1528
= 6152 586
imp 6150 6153
imp 1490 6154
all 6155
all 6156
all 6157
spec 1544 1394 1557
spec 6158 2421 6159
spec 6148 54 6160
spec 6139 1394 6161
spec 6131 673 6162
mp 1430 6163 1563
+ 1894 2724
= 6165 1894
imp 5937 6166
imp 1430 6167
= 5936 8
= 6165 1485
imp 6169 6170
imp 1430 6171
all 6172
= 6165 586
imp 6169 6174
imp 1490 6175
all 6176
all 6177
+ 1387 114
= 6179 8
+ 1894 1528
= 6181 586
imp 6180 6182
imp 1490 6183
all 6184
all 6185
all 6186
spec 1544 1387 1557
spec 6187 1 6188
spec 6178 54 6189
spec 6173 1387 6190
spec 6168 760 6191
mp 1430 6192 1563
mp 5937 6193 5999
mp 6125 6164 6194
mp 6084 6123 6195
mp 6043 6082 6196
mp 6002 6041 6197
mp 5935 6000 6198
mp 5894 5933 6199
mp 5826 5892 6200
= 1 5823
= 1377 1401
+ 1386 1455
= 1293 6204
= 1 0
+ 6204 0
= 1384 6207
imp 6206 6208
imp 6205 6209
= 1328 8
+ 1328 1
= 6212 11
imp 6206 6213
imp 6211 6214
all 6215
= 1359 8
+ 1359 20
= 6218 11
imp 545 6219
imp 6217 6220
all 6221
all 6222
spec 706 1377 1042
spec 6223 1 6224
spec 6216 1401 6225
spec 6210 5823 6226
= 1293 0
+ 54 1302
+ 54 1292
= 6230 0
+ 1392 1406
+ 1391 6232
+ 1390 6233
+ 1389 6234
+ 1388 6235
+ 1386 6236
+ 58 6237
+ 3076 6238
+ 3075 6237
= 6240 1400
+ 1393 1432
+ 1392 6242
+ 1391 6243
+ 1390 6244
+ 1448 6245
+ 1404 6246
+ 3082 6247
= 6248 1455
+ 58 6247
+ 3086 6250
= 6251 1460
imp 6249 6252
imp 1822 6253
+ 1431 1465
+ 1393 6255
+ 1392 6256
+ 1391 6257
+ 5834 6258
+ 1389 6259
+ 3093 6260
= 6261 8
+ 58 6260
+ 3097 6263
= 6264 1485
imp 6262 6265
imp 1822 6266
all 6267
+ 1464 1492
+ 1431 6269
+ 1393 6270
+ 1392 6271
+ 5851 6272
+ 1390 6273
+ 3105 6274
= 6275 8
+ 58 6274
+ 3109 6277
= 6278 586
imp 6276 6279
imp 1841 6280
all 6281
all 6282
+ 5122 1649
= 6284 586
imp 5121 6285
imp 1841 6286
all 6287
all 6288
all 6289
spec 1870 3075 1883
spec 6290 6237 6291
spec 6283 54 6292
spec 6268 1400 6293
spec 6254 0 6294
mp 1822 6295 1889
+ 2788 6236
= 6297 1399
+ 2801 6246
= 6299 1454
+ 58 6246
+ 3144 6301
= 6302 1572
imp 6300 6303
imp 1822 6304
+ 2817 6259
= 6306 8
+ 58 6259
+ 3152 6308
= 6309 1485
imp 6307 6310
imp 1822 6311
all 6312
+ 2834 6273
= 6314 8
+ 58 6273
+ 3161 6316
= 6317 586
imp 6315 6318
imp 1841 6319
all 6320
all 6321
+ 5162 1649
= 6323 586
imp 2900 6324
imp 1841 6325
all 6326
all 6327
all 6328
spec 1870 2788 1883
spec 6329 6236 6330
spec 6322 54 6331
spec 6313 1399 6332
spec 6305 8 6333
mp 1822 6334 1889
+ 2787 6235
= 6336 1398
+ 1 1387
= 6338 1387
+ 2800 6245
= 6340 1453
+ 1620 6245
+ 2919 6342
= 6343 1621
imp 6341 6344
imp 6339 6345
+ 2816 6258
= 6347 8
+ 1620 6258
+ 2927 6349
= 6350 1630
imp 6348 6351
imp 6339 6352
all 6353
= 6338 20
+ 2833 6272
= 6356 8
+ 1620 6272
+ 2936 6358
= 6359 586
imp 6357 6360
imp 6355 6361
all 6362
all 6363
+ 1620 114
+ 2946 6365
= 6366 586
imp 2945 6367
imp 6355 6368
all 6369
all 6370
all 6371
+ 1862 6365
= 6373 586
imp 720 6374
imp 6355 6375
all 6376
all 6377
all 6378
all 6379
spec 1881 1387 1882
spec 6380 2787 6381
spec 6372 6235 6382
spec 6364 1387 6383
spec 6354 1398 6384
spec 6346 20 6385
spec 6 1387 1042
mp 6339 6386 6387
+ 2786 6234
= 6389 1397
+ 2799 6244
= 6391 1452
+ 58 6244
+ 2964 6393
= 6394 1688
imp 6392 6395
imp 1822 6396
+ 2815 6257
= 6398 8
+ 58 6257
+ 2972 6400
= 6401 1485
imp 6399 6402
imp 1822 6403
all 6404
+ 2832 6271
= 6406 8
+ 58 6271
+ 2981 6408
= 6409 586
imp 6407 6410
imp 1841 6411
all 6412
all 6413
spec 2998 6234 2999
spec 6414 54 6415
spec 6405 1397 6416
spec 6397 114 6417
mp 1822 6418 1889
+ 1964 6233
= 6420 1396
+ 1982 6243
= 6422 1451
+ 58 6243
+ 3005 6424
= 6425 1734
imp 6423 6426
imp 1822 6427
+ 2003 6256
= 6429 8
+ 58 6256
+ 3011 6431
= 6432 1485
imp 6430 6433
imp 1822 6434
all 6435
+ 2025 6270
= 6437 8
+ 58 6270
+ 3018 6439
= 6440 586
imp 6438 6441
imp 1841 6442
all 6443
all 6444
spec 3033 6233 3034
spec 6445 54 6446
spec 6436 1396 6447
spec 6428 129 6448
mp 1822 6449 1889
+ 1963 6232
= 6451 1395
+ 1981 6242
= 6453 1450
+ 58 6242
+ 2255 6455
= 6456 1780
imp 6454 6457
imp 1822 6458
+ 2002 6255
= 6460 8
+ 58 6255
+ 2263 6462
= 6463 1485
imp 6461 6464
imp 1822 6465
all 6466
+ 2024 6269
= 6468 8
+ 58 6269
+ 2272 6470
= 6471 586
imp 6469 6472
imp 1841 6473
all 6474
all 6475
spec 2289 6232 2290
spec 6476 54 6477
spec 6467 1395 6478
spec 6459 280 6479
mp 1822 6480 1889
+ 1418 1406
= 6482 1394
+ 1440 1432
= 6484 1449
+ 58 1432
+ 2302 6486
= 6487 1828
imp 6485 6488
imp 1822 6489
+ 1473 1465
= 6491 8
+ 58 1465
+ 2310 6493
= 6494 1485
imp 6492 6495
imp 1822 6496
all 6497
+ 1500 1492
= 6499 8
+ 58 1492
+ 2321 6501
= 6502 586
imp 6500 6503
imp 1841 6504
all 6505
all 6506
spec 5348 1406 5349
spec 6507 54 6508
spec 6498 1394 6509
spec 6490 673 6510
mp 1822 6511 1889
+ 1892 1891
= 6513 1894
imp 1614 6514
imp 1822 6515
= 6513 1485
imp 1898 6517
imp 1822 6518
all 6519
= 6513 586
imp 1898 6521
imp 1841 6522
all 6523
all 6524
spec 2376 54 2377
spec 6525 54 6526
spec 6520 1387 6527
spec 6516 760 6528
mp 1822 6529 1889
mp 1614 6530 1679
mp 6483 6512 6531
mp 6452 6481 6532
mp 6421 6450 6533
mp 6390 6419 6534
mp 6337 6388 6535
mp 6298 6335 6536
mp 6241 6296 6537
= 1302 6238
= 1292 0
= 6230 5366
imp 6540 6541
imp 5364 6542
= 1327 0
+ 54 1327
= 6545 11
imp 6544 6546
imp 5370 6547
all 6548
spec 5382 1302 5383
spec 6549 3076 6550
spec 6543 6238 6551
mp 3419 6552 3966
+ 1391 1419
+ 1415 6554
+ 1389 6555
+ 1388 6556
+ 620 6557
+ 58 6558
+ 1390 4436
+ 1414 6560
+ 710 6561
+ 1386 6562
+ 51 6563
+ 6559 6564
+ 6558 6563
= 6566 6237
+ 1392 1441
+ 1416 6568
+ 1390 6569
+ 1448 6570
+ 710 6571
+ 1391 4451
+ 1415 6573
+ 1414 6574
+ 1404 6575
+ 6572 6576
= 6577 6247
+ 58 6572
+ 51 6576
+ 6579 6580
= 6581 6250
imp 6578 6582
imp 1430 6583
+ 1393 1474
+ 1405 6585
+ 1391 6586
+ 5834 6587
+ 1414 6588
+ 1392 4469
+ 1416 6590
+ 1415 6591
+ 1389 6592
+ 6589 6593
= 6594 8
+ 58 6589
+ 51 6593
+ 6596 6597
= 6598 1485
imp 6595 6599
imp 1430 6600
all 6601
+ 1431 1501
+ 1417 6603
+ 1392 6604
+ 5851 6605
+ 1415 6606
+ 1393 4488
+ 1405 6608
+ 1416 6609
+ 1390 6610
+ 6607 6611
= 6612 8
+ 58 6607
+ 51 6611
+ 6614 6615
= 6616 586
imp 6613 6617
imp 1490 6618
all 6619
all 6620
+ 1491 2048
+ 1464 6622
+ 1439 6623
+ 1393 6624
+ 5869 6625
+ 1416 6626
+ 6627 114
= 6628 8
+ 58 6627
+ 6630 1528
= 6631 586
imp 6629 6632
imp 1490 6633
all 6634
all 6635
all 6636
spec 1544 6558 1557
spec 6637 6563 6638
spec 6621 54 6639
spec 6602 6237 6640
spec 6584 0 6641
mp 1430 6642 1563
+ 6557 6562
= 6644 6236
+ 6571 6575
= 6646 6246
+ 51 6571
+ 58 6575
+ 6648 6649
= 6650 6301
imp 6647 6651
imp 1822 6652
+ 6588 6592
= 6654 8
+ 51 6588
+ 58 6592
+ 6656 6657
= 6658 1485
imp 6655 6659
imp 1822 6660
all 6661
+ 6606 6610
= 6663 8
+ 51 6606
+ 58 6610
+ 6665 6666
= 6667 586
imp 6664 6668
imp 1841 6669
all 6670
all 6671
+ 6626 114
= 6673 8
+ 51 6626
+ 6675 1649
= 6676 586
imp 6674 6677
imp 1841 6678
all 6679
all 6680
all 6681
spec 1870 6557 1883
spec 6682 6562 6683
spec 6672 54 6684
spec 6662 6236 6685
spec 6653 8 6686
mp 1822 6687 1889
+ 6556 6561
= 6689 6235
+ 6570 6574
= 6691 6245
+ 1620 6570
+ 51 6574
+ 6693 6694
= 6695 6342
imp 6692 6696
imp 5937 6697
+ 6587 6591
= 6699 8
+ 1620 6587
+ 51 6591
+ 6701 6702
= 6703 1630
imp 6700 6704
imp 5937 6705
all 6706
+ 6605 6609
= 6708 8
+ 1620 6605
+ 51 6609
+ 6710 6711
= 6712 586
imp 6709 6713
imp 5952 6714
all 6715
all 6716
+ 6625 114
= 6718 8
+ 1620 6625
+ 6720 1528
= 6721 586
imp 6719 6722
imp 5952 6723
all 6724
all 6725
all 6726
spec 5980 6556 5993
spec 6727 6561 6728
spec 6717 1387 6729
spec 6707 6235 6730
spec 6698 20 6731
mp 5937 6732 5999
+ 6555 6560
= 6734 6234
+ 6569 6573
= 6736 6244
+ 58 6569
+ 51 6573
+ 6738 6739
= 6740 6393
imp 6737 6741
imp 1430 6742
+ 6586 6590
= 6744 8
+ 58 6586
+ 51 6590
+ 6746 6747
= 6748 1485
imp 6745 6749
imp 1430 6750
all 6751
+ 6604 6608
= 6753 8
+ 58 6604
+ 51 6608
+ 6755 6756
= 6757 586
imp 6754 6758
imp 1490 6759
all 6760
all 6761
+ 6624 114
= 6763 8
+ 58 6624
+ 6765 1528
= 6766 586
imp 6764 6767
imp 1490 6768
all 6769
all 6770
all 6771
spec 1544 6555 1557
spec 6772 6560 6773
spec 6762 54 6774
spec 6752 6234 6775
spec 6743 114 6776
mp 1430 6777 1563
+ 6554 4436
= 6779 6233
+ 6568 4451
= 6781 6243
+ 51 6568
+ 58 4451
+ 6783 6784
= 6785 6424
imp 6782 6786
imp 1822 6787
+ 6585 4469
= 6789 8
+ 51 6585
+ 58 4469
+ 6791 6792
= 6793 1485
imp 6790 6794
imp 1822 6795
all 6796
+ 6603 4488
= 6798 8
+ 51 6603
+ 58 4488
+ 6800 6801
= 6802 586
imp 6799 6803
imp 1841 6804
all 6805
all 6806
+ 6623 114
= 6808 8
+ 51 6623
+ 6810 1649
= 6811 586
imp 6809 6812
imp 1841 6813
all 6814
all 6815
all 6816
spec 1870 6554 1883
spec 6817 4436 6818
spec 6807 54 6819
spec 6797 6233 6820
spec 6788 129 6821
mp 1822 6822 1889
+ 1419 1971
= 6824 6232
+ 1441 1988
= 6826 6242
+ 58 1441
+ 6828 4715
= 6829 6455
imp 6827 6830
imp 1430 6831
+ 1474 2009
= 6833 8
+ 58 1474
+ 6835 4723
= 6836 1485
imp 6834 6837
imp 1430 6838
all 6839
+ 1501 2031
= 6841 8
+ 58 1501
+ 6843 4732
= 6844 586
imp 6842 6845
imp 1490 6846
all 6847
all 6848
+ 6622 114
= 6850 8
+ 58 6622
+ 6852 1528
= 6853 586
imp 6851 6854
imp 1490 6855
all 6856
all 6857
all 6858
spec 1544 1419 1557
spec 6859 1971 6860
spec 6849 54 6861
spec 6840 6232 6862
spec 6832 280 6863
mp 1430 6864 1563
+ 1826 2303
= 6866 6486
imp 2301 6867
imp 1430 6868
+ 1835 2311
= 6870 1485
imp 2309 6871
imp 1430 6872
all 6873
+ 1845 2322
= 6875 586
imp 2320 6876
imp 1490 6877
all 6878
all 6879
+ 58 2048
+ 6881 1528
= 6882 586
imp 2330 6883
imp 1490 6884
all 6885
all 6886
all 6887
spec 1544 1418 1557
spec 6888 1970 6889
spec 6880 54 6890
spec 6874 1406 6891
spec 6869 673 6892
mp 1430 6893 1563
mp 2297 6894 2383
mp 6825 6865 6895
mp 6780 6823 6896
mp 6735 6778 6897
mp 6690 6733 6898
mp 6645 6688 6899
mp 6567 6643 6900
= 1223 6564
= 1301 6559
+ 1386 6572
= 1291 6904
+ 6904 0
= 1292 6906
imp 1259 6907
imp 6905 6908
= 1326 8
= 1249 0
= 1327 11
imp 6911 6912
imp 6910 6913
all 6914
= 1356 8
+ 1356 20
= 6917 11
imp 545 6918
imp 6916 6919
all 6920
all 6921
spec 706 1301 1042
spec 6922 1223 6923
spec 6915 6559 6924
spec 6909 6564 6925
= 1291 0
+ 1414 6555
+ 1388 6928
+ 620 6929
+ 51 6930
+ 58 3972
+ 6931 6932
+ 6930 3972
= 6934 6558
+ 1415 6569
+ 1448 6936
+ 710 6937
+ 6938 3983
= 6939 6572
+ 51 6938
+ 58 3983
+ 6941 6942
= 6943 6579
imp 6940 6944
imp 1822 6945
+ 1416 6586
+ 5834 6947
+ 1414 6948
+ 6949 3997
= 6950 8
+ 51 6949
+ 58 3997
+ 6952 6953
= 6954 1485
imp 6951 6955
imp 1822 6956
all 6957
+ 1405 6604
+ 5851 6959
+ 1415 6960
+ 6961 4012
= 6962 8
+ 51 6961
+ 58 4012
+ 6964 6965
= 6966 586
imp 6963 6967
imp 1841 6968
all 6969
all 6970
+ 1417 6624
+ 5869 6972
+ 1416 6973
+ 6974 114
= 6975 8
+ 51 6974
+ 6977 1649
= 6978 586
imp 6976 6979
imp 1841 6980
all 6981
all 6982
all 6983
spec 1870 6930 1883
spec 6984 3972 6985
spec 6971 54 6986
spec 6958 6558 6987
spec 6946 0 6988
mp 1822 6989 1889
+ 6929 3971
= 6991 6557
+ 6937 3982
= 6993 6571
+ 51 6937
+ 6995 4049
= 6996 6648
imp 6994 6997
imp 2299 6998
+ 6948 3996
= 7000 8
+ 51 6948
+ 7002 4057
= 7003 2313
imp 7001 7004
imp 2299 7005
all 7006
+ 6960 4011
= 7008 8
+ 51 6960
+ 7010 4066
= 7011 586
imp 7009 7012
imp 2318 7013
all 7014
all 7015
+ 6973 114
= 7017 8
+ 51 6973
+ 7019 1528
= 7020 586
imp 7018 7021
imp 2318 7022
all 7023
all 7024
all 7025
spec 2346 6929 2347
spec 7026 3971 7027
spec 7016 1 7028
spec 7007 6557 7029
spec 6999 8 7030
mp 2299 7031 2353
+ 6928 3970
= 7033 6556
+ 6936 3981
= 7035 6570
+ 1620 6936
+ 7037 4094
= 7038 6693
imp 7036 7039
imp 5937 7040
+ 6947 3995
= 7042 8
+ 1620 6947
+ 7044 4102
= 7045 1630
imp 7043 7046
imp 5937 7047
all 7048
+ 6959 4010
= 7050 8
+ 1620 6959
+ 7052 4111
= 7053 586
imp 7051 7054
imp 5952 7055
all 7056
all 7057
+ 6972 114
= 7059 8
+ 1620 6972
+ 7061 1528
= 7062 586
imp 7060 7063
imp 5952 7064
all 7065
all 7066
all 7067
spec 5980 6928 5993
spec 7068 3970 7069
spec 7058 1387 7070
spec 7049 6556 7071
spec 7041 20 7072
mp 5937 7073 5999
+ 6555 2424
= 7075 6555
+ 6569 2437
= 7077 6569
+ 51 6569
+ 7079 4139
= 7080 6738
imp 7078 7081
imp 1822 7082
+ 6586 2454
= 7084 8
+ 51 6586
+ 7086 4147
= 7087 1485
imp 7085 7088
imp 1822 7089
all 7090
+ 6604 2472
= 7092 8
+ 51 6604
+ 7094 4156
= 7095 586
imp 7093 7096
imp 1841 7097
all 7098
all 7099
+ 51 6624
+ 7101 1649
= 7102 586
imp 6764 7103
imp 1841 7104
all 7105
all 7106
all 7107
spec 1870 6555 1883
spec 7108 2424 7109
spec 7100 54 7110
spec 7091 6555 7111
spec 7083 114 7112
mp 1822 7113 1889
+ 6554 2423
= 7115 6554
+ 6568 2436
= 7117 6568
+ 6783 2627
= 7119 6783
imp 7118 7120
imp 2299 7121
+ 6585 2453
= 7123 8
+ 6791 2634
= 7125 2313
imp 7124 7126
imp 2299 7127
all 7128
+ 6603 2471
= 7130 8
+ 6800 2642
= 7132 586
imp 7131 7133
imp 2318 7134
all 7135
all 7136
+ 6810 1528
= 7138 586
imp 6809 7139
imp 2318 7140
all 7141
all 7142
all 7143
spec 2346 6554 2347
spec 7144 2423 7145
spec 7137 1 7146
spec 7129 6554 7147
spec 7122 129 7148
mp 2299 7149 2353
+ 1419 2422
= 7151 1419
+ 1441 2435
= 7153 1441
+ 6828 2658
= 7155 6828
imp 7154 7156
imp 1430 7157
+ 1474 2452
= 7159 8
+ 6835 2665
= 7161 1485
imp 7160 7162
imp 1430 7163
all 7164
+ 1501 2470
= 7166 8
+ 6843 2673
= 7168 586
imp 7167 7169
imp 1490 7170
all 7171
all 7172
spec 6859 2422 6860
spec 7173 54 7174
spec 7165 1419 7175
spec 7158 280 7176
mp 1430 7177 1563
+ 1826 2697
= 7179 1826
imp 2696 7180
imp 1430 7181
+ 1835 2704
= 7183 1485
imp 2703 7184
imp 1430 7185
all 7186
+ 1845 2712
= 7188 586
imp 2711 7189
imp 1490 7190
all 7191
all 7192
spec 6888 2421 6889
spec 7193 54 7194
spec 7187 1418 7195
spec 7182 673 7196
mp 1430 7197 1563
mp 2694 7198 2751
mp 7152 7178 7199
mp 7116 7150 7200
mp 7076 7114 7201
mp 7034 7074 7202
mp 6992 7032 7203
mp 6935 6990 7204
= 1152 6932
= 1300 6931
+ 620 6938
= 1289 7208
= 1290 0
+ 7208 0
= 1291 7211
imp 7210 7212
imp 7209 7213
= 1324 8
= 1325 0
= 1326 11
imp 7216 7217
imp 7215 7218
all 7219
= 1354 8
+ 1354 20
= 7222 11
imp 545 7223
imp 7221 7224
all 7225
all 7226
spec 706 1300 1042
spec 7227 1152 7228
spec 7220 6931 7229
spec 7214 6932 7230
= 1289 0
+ 1388 2425
+ 620 7233
+ 51 7234
+ 710 6928
+ 620 7236
+ 51 7237
+ 7235 7238
+ 7234 7237
= 7240 6930
+ 1448 2438
+ 710 7242
+ 1414 6936
+ 710 7244
+ 7243 7245
= 7246 6938
+ 51 7243
+ 51 7245
+ 7248 7249
= 7250 6941
imp 7247 7251
imp 2299 7252
+ 5834 2455
+ 1414 7254
+ 1415 6947
+ 1414 7256
+ 7255 7257
= 7258 8
+ 51 7255
+ 51 7257
+ 7260 7261
= 7262 2313
imp 7259 7263
imp 2299 7264
all 7265
+ 5851 2473
+ 1415 7267
+ 1416 6959
+ 1415 7269
+ 7268 7270
= 7271 8
+ 51 7268
+ 51 7270
+ 7273 7274
= 7275 586
imp 7272 7276
imp 2318 7277
all 7278
all 7279
+ 5869 3120
+ 1416 7281
+ 7282 114
= 7283 8
+ 51 7282
+ 7285 1528
= 7286 586
imp 7284 7287
imp 2318 7288
all 7289
all 7290
all 7291
spec 2346 7234 2347
spec 7292 7237 7293
spec 7280 1 7294
spec 7266 6930 7295
spec 7253 0 7296
mp 2299 7297 2353
+ 7233 7236
= 7299 6929
+ 7242 7244
= 7301 6937
+ 51 7242
+ 51 7244
+ 7303 7304
= 7305 6995
imp 7302 7306
imp 2299 7307
+ 7254 7256
= 7309 8
+ 51 7254
+ 51 7256
+ 7311 7312
= 7313 2313
imp 7310 7314
imp 2299 7315
all 7316
+ 7267 7269
= 7318 8
+ 51 7267
+ 51 7269
+ 7320 7321
= 7322 586
imp 7319 7323
imp 2318 7324
all 7325
all 7326
+ 7281 114
= 7328 8
+ 51 7281
+ 7330 1528
= 7331 586
imp 7329 7332
imp 2318 7333
all 7334
all 7335
all 7336
spec 2346 7233 2347
spec 7337 7236 7338
spec 7327 1 7339
spec 7317 6929 7340
spec 7308 8 7341
mp 2299 7342 2353
+ 2425 6928
= 7344 6928
+ 2438 6936
= 7346 6936
+ 1620 2438
+ 51 6936
+ 7348 7349
= 7350 7037
imp 7347 7351
imp 5937 7352
+ 2455 6947
= 7354 8
+ 1620 2455
+ 51 6947
+ 7356 7357
= 7358 1630
imp 7355 7359
imp 5937 7360
all 7361
+ 2473 6959
= 7363 8
+ 1620 2473
+ 51 6959
+ 7365 7366
= 7367 586
imp 7364 7368
imp 5952 7369
all 7370
all 7371
+ 1620 3120
+ 7373 1528
= 7374 586
imp 3211 7375
imp 5952 7376
all 7377
all 7378
all 7379
spec 5980 2425 5993
spec 7380 6928 7381
spec 7372 1387 7382
spec 7362 6928 7383
spec 7353 20 7384
mp 5937 7385 5999
+ 2424 6555
= 7387 6555
+ 2437 6569
= 7389 6569
+ 2596 7079
= 7391 7079
imp 7390 7392
imp 2299 7393
+ 2454 6586
= 7395 8
+ 2603 7086
= 7397 2313
imp 7396 7398
imp 2299 7399
all 7400
+ 2472 6604
= 7402 8
+ 2611 7094
= 7404 586
imp 7403 7405
imp 2318 7406
all 7407
all 7408
spec 3258 6555 3259
spec 7409 1 7410
spec 7401 6555 7411
spec 7394 114 7412
mp 2299 7413 2353
+ 2423 6554
= 7415 6554
+ 2436 6568
= 7417 6568
+ 2627 6783
= 7419 6783
imp 7418 7420
imp 2299 7421
+ 2453 6585
= 7423 8
+ 2634 6791
= 7425 2313
imp 7424 7426
imp 2299 7427
all 7428
+ 2471 6603
= 7430 8
+ 2642 6800
= 7432 586
imp 7431 7433
imp 2318 7434
all 7435
all 7436
spec 3297 6554 3298
spec 7437 1 7438
spec 7429 6554 7439
spec 7422 129 7440
mp 2299 7441 2353
+ 2422 1419
= 7443 1419
+ 2435 1441
= 7445 1441
+ 2658 6828
= 7447 6828
imp 7446 7448
imp 1822 7449
+ 2452 1474
= 7451 8
+ 2665 6835
= 7453 1485
imp 7452 7454
imp 1822 7455
all 7456
+ 2470 1501
= 7458 8
+ 2673 6843
= 7460 586
imp 7459 7461
imp 1841 7462
all 7463
all 7464
+ 3329 1649
= 7466 586
imp 3328 7467
imp 1841 7468
all 7469
all 7470
all 7471
spec 1870 2422 1883
spec 7472 1419 7473
spec 7465 54 7474
spec 7457 1419 7475
spec 7450 280 7476
mp 1822 7477 1889
+ 2697 1826
= 7479 1826
imp 3346 7480
imp 1822 7481
+ 2704 1835
= 7483 1485
imp 3352 7484
imp 1822 7485
all 7486
+ 2712 1845
= 7488 586
imp 3359 7489
imp 1841 7490
all 7491
all 7492
+ 3368 1649
= 7494 586
imp 3367 7495
imp 1841 7496
all 7497
all 7498
all 7499
spec 1870 2421 1883
spec 7500 1418 7501
spec 7493 54 7502
spec 7487 1418 7503
spec 7482 673 7504
mp 1822 7505 1889
mp 3344 7506 3411
mp 7444 7478 7507
mp 7416 7442 7508
mp 7388 7414 7509
mp 7345 7386 7510
mp 7300 7343 7511
mp 7241 7298 7512
= 1203 7238
= 1299 7235
+ 620 7243
= 1286 7516
= 1288 0
+ 7516 0
= 1289 7519
imp 7518 7520
imp 7517 7521
= 1321 8
= 1323 0
= 1324 11
imp 7524 7525
imp 7523 7526
all 7527
= 1351 8
+ 1351 20
= 7530 11
imp 545 7531
imp 7529 7532
all 7533
all 7534
spec 706 1299 1042
spec 7535 1203 7536
spec 7528 7235 7537
spec 7522 7238 7538
= 1286 0
+ 2428 2428
+ 2427 2427
= 7542 7234
+ 2440 2440
= 7544 7243
+ 2444 2444
= 7546 7248
imp 7545 7547
imp 2299 7548
+ 2457 2457
= 7550 8
+ 2461 2461
= 7552 2313
imp 7551 7553
imp 2299 7554
all 7555
+ 2475 2475
= 7557 8
+ 2479 2479
= 7559 586
imp 7558 7560
imp 2318 7561
all 7562
all 7563
+ 1392 3120
+ 1416 7565
+ 7566 114
= 7567 8
+ 51 7566
+ 7569 1528
= 7570 586
imp 7568 7571
imp 2318 7572
all 7573
all 7574
all 7575
spec 2346 2427 2347
spec 7576 2427 7577
spec 7564 1 7578
spec 7556 7234 7579
spec 7549 0 7580
mp 2299 7581 2353
+ 2426 2426
= 7583 7233
+ 2439 2439
= 7585 7242
+ 2509 2509
= 7587 7303
imp 7586 7588
imp 2299 7589
+ 2456 2456
= 7591 8
+ 2517 2517
= 7593 2313
imp 7592 7594
imp 2299 7595
all 7596
+ 2474 2474
= 7598 8
+ 2526 2526
= 7600 586
imp 7599 7601
imp 2318 7602
all 7603
all 7604
+ 7565 114
= 7606 8
+ 51 7565
+ 7608 1528
= 7609 586
imp 7607 7610
imp 2318 7611
all 7612
all 7613
all 7614
spec 2346 2426 2347
spec 7615 2426 7616
spec 7605 1 7617
spec 7597 7233 7618
spec 7590 8 7619
mp 2299 7620 2353
+ 2554 2554
= 7622 7348
imp 3541 7623
imp 1614 7624
+ 2562 2562
= 7626 1630
imp 3547 7627
imp 1614 7628
all 7629
+ 2571 2571
= 7631 586
imp 3554 7632
imp 1635 7633
all 7634
all 7635
+ 58 3120
+ 7637 1649
= 7638 586
imp 3211 7639
imp 1635 7640
all 7641
all 7642
all 7643
spec 1664 2425 1665
spec 7644 2425 7645
spec 7636 1387 7646
spec 7630 2425 7647
spec 7625 20 7648
mp 1614 7649 1679
mp 3539 7650 3701
mp 7584 7621 7651
mp 7543 7582 7652
= 114 4383
+ 4383 0
= 1286 7655
imp 2763 7656
imp 7654 7657
= 129 8
= 1321 11
imp 2769 7660
imp 7659 7661
all 7662
= 1156 11
imp 545 7664
imp 4220 7665
all 7666
all 7667
spec 706 20 1042
spec 7668 20 7669
spec 7663 2428 7670
spec 7658 2428 7671
mp 2759 7672 4432
mp 2759 7673 4432
subst 7540 7541 7235 7653 7674
mp 7515 7539 7675
+ 1391 5067
+ 1415 7677
+ 1414 7678
+ 710 7679
+ 620 7680
+ 51 7681
+ 7682 3076
+ 7681 3075
= 7684 7237
+ 1392 5077
+ 1416 7686
+ 1415 7687
+ 1414 7688
+ 710 7689
+ 7690 3082
= 7691 7245
+ 51 7690
+ 7693 3086
= 7694 7249
imp 7692 7695
imp 2299 7696
+ 1393 5090
+ 1405 7698
+ 1416 7699
+ 1415 7700
+ 1414 7701
+ 7702 3093
= 7703 8
+ 51 7702
+ 7705 3097
= 7706 2313
imp 7704 7707
imp 2299 7708
all 7709
+ 1431 5104
+ 1417 7711
+ 1405 7712
+ 1416 7713
+ 1415 7714
+ 7715 3105
= 7716 8
+ 51 7715
+ 7718 3109
= 7719 586
imp 7717 7720
imp 2318 7721
all 7722
all 7723
+ 1464 5424
+ 1439 7725
+ 1417 7726
+ 1405 7727
+ 1416 7728
+ 7729 114
= 7730 8
+ 51 7729
+ 7732 1528
= 7733 586
imp 7731 7734
imp 2318 7735
all 7736
all 7737
all 7738
spec 2346 7681 2347
spec 7739 3075 7740
spec 7724 1 7741
spec 7710 7237 7742
spec 7697 0 7743
mp 2299 7744 2353
+ 7680 2788
= 7746 7236
+ 7689 2801
= 7748 7244
+ 51 7689
+ 7750 3144
= 7751 7304
imp 7749 7752
imp 2299 7753
+ 7701 2817
= 7755 8
+ 51 7701
+ 7757 3152
= 7758 2313
imp 7756 7759
imp 2299 7760
all 7761
+ 7714 2834
= 7763 8
+ 51 7714
+ 7765 3161
= 7766 586
imp 7764 7767
imp 2318 7768
all 7769
all 7770
+ 7728 114
= 7772 8
+ 51 7728
+ 7774 1528
= 7775 586
imp 7773 7776
imp 2318 7777
all 7778
all 7779
all 7780
spec 2346 7680 2347
spec 7781 2788 7782
spec 7771 1 7783
spec 7762 7236 7784
spec 7754 8 7785
mp 2299 7786 2353
+ 7679 2787
= 7788 6928
+ 7688 2800
= 7790 6936
+ 51 7688
+ 7792 2919
= 7793 7349
imp 7791 7794
imp 2299 7795
+ 7700 2816
= 7797 8
+ 51 7700
+ 7799 2927
= 7800 2313
imp 7798 7801
imp 2299 7802
all 7803
+ 7713 2833
= 7805 8
+ 51 7713
+ 7807 2936
= 7808 586
imp 7806 7809
imp 2318 7810
all 7811
all 7812
+ 7727 114
= 7814 8
+ 51 7727
+ 7816 1528
= 7817 586
imp 7815 7818
imp 2318 7819
all 7820
all 7821
all 7822
spec 2346 7679 2347
spec 7823 2787 7824
spec 7813 1 7825
spec 7804 6928 7826
spec 7796 20 7827
mp 2299 7828 2353
+ 7678 2786
= 7830 6555
+ 7687 2799
= 7832 6569
+ 51 7687
+ 7834 2964
= 7835 7079
imp 7833 7836
imp 2299 7837
+ 7699 2815
= 7839 8
+ 51 7699
+ 7841 2972
= 7842 2313
imp 7840 7843
imp 2299 7844
all 7845
+ 7712 2832
= 7847 8
+ 51 7712
+ 7849 2981
= 7850 586
imp 7848 7851
imp 2318 7852
all 7853
all 7854
+ 7726 114
= 7856 8
+ 51 7726
+ 7858 1528
= 7859 586
imp 7857 7860
imp 2318 7861
all 7862
all 7863
all 7864
spec 2346 7678 2347
spec 7865 2786 7866
spec 7855 1 7867
spec 7846 6555 7868
spec 7838 114 7869
mp 2299 7870 2353
+ 7677 1964
= 7872 6554
+ 7686 1982
= 7874 6568
+ 51 7686
+ 7876 3005
= 7877 6783
imp 7875 7878
imp 2299 7879
+ 7698 2003
= 7881 8
+ 51 7698
+ 7883 3011
= 7884 2313
imp 7882 7885
imp 2299 7886
all 7887
+ 7711 2025
= 7889 8
+ 51 7711
+ 7891 3018
= 7892 586
imp 7890 7893
imp 2318 7894
all 7895
all 7896
+ 7725 114
= 7898 8
+ 51 7725
+ 7900 1528
= 7901 586
imp 7899 7902
imp 2318 7903
all 7904
all 7905
all 7906
spec 2346 7677 2347
spec 7907 1964 7908
spec 7897 1 7909
spec 7888 6554 7910
spec 7880 129 7911
mp 2299 7912 2353
+ 5067 1963
= 7914 1419
+ 5077 1981
= 7916 1441
+ 58 5077
+ 7918 2255
= 7919 6828
imp 7917 7920
imp 1430 7921
+ 5090 2002
= 7923 8
+ 58 5090
+ 7925 2263
= 7926 1485
imp 7924 7927
imp 1430 7928
all 7929
+ 5104 2024
= 7931 8
+ 58 5104
+ 7933 2272
= 7934 586
imp 7932 7935
imp 1490 7936
all 7937
all 7938
+ 58 5424
+ 7940 1528
= 7941 586
imp 5632 7942
imp 1490 7943
all 7944
all 7945
all 7946
spec 1544 5067 1557
spec 7947 1963 7948
spec 7939 54 7949
spec 7930 1419 7950
spec 7922 280 7951
mp 1430 7952 1563
+ 5324 2302
= 7954 1826
imp 3346 7955
imp 1430 7956
+ 5329 2310
= 7958 1485
imp 3352 7959
imp 1430 7960
all 7961
+ 5335 2321
= 7963 586
imp 3359 7964
imp 1490 7965
all 7966
all 7967
spec 5669 1418 5670
spec 7968 54 7969
spec 7962 1418 7970
spec 7957 673 7971
mp 1430 7972 1563
mp 3344 7973 3411
mp 7915 7953 7974
mp 7873 7913 7975
mp 7831 7871 7976
mp 7789 7829 7977
mp 7747 7787 7978
mp 7685 7745 7979
= 1202 7682
+ 620 7690
= 1287 7982
+ 7982 0
= 1288 7984
imp 3423 7985
imp 7983 7986
= 1322 8
= 1323 11
imp 3423 7989
imp 7988 7990
all 7991
= 1352 8
+ 1352 20
= 7994 11
imp 545 7995
imp 7993 7996
all 7997
all 7998
spec 706 1202 1042
spec 7999 54 8000
spec 7992 7682 8001
spec 7987 3076 8002
= 1287 0
+ 4447 5390
+ 4446 5389
= 8006 7681
+ 4460 5395
= 8008 7690
+ 4464 5398
= 8010 7693
imp 8009 8011
imp 2299 8012
+ 4478 5404
= 8014 8
+ 4482 5407
= 8016 2313
imp 8015 8017
imp 2299 8018
all 8019
+ 4497 5414
= 8021 8
+ 4501 5417
= 8023 586
imp 8022 8024
imp 2318 8025
all 8026
all 8027
+ 1464 3117
+ 1439 8029
+ 1417 8030
+ 1405 8031
+ 1416 8032
+ 8033 114
= 8034 8
+ 51 8033
+ 8036 1528
= 8037 586
imp 8035 8038
imp 2318 8039
all 8040
all 8041
all 8042
spec 2346 4446 2347
spec 8043 5389 8044
spec 8028 1 8045
spec 8020 7681 8046
spec 8013 0 8047
mp 2299 8048 2353
+ 4445 5388
= 8050 7680
+ 4459 5394
= 8052 7689
+ 4536 5450
= 8054 7750
imp 8053 8055
imp 2299 8056
+ 4477 5403
= 8058 8
+ 4544 5457
= 8060 2313
imp 8059 8061
imp 2299 8062
all 8063
+ 4496 5413
= 8065 8
+ 4553 5465
= 8067 586
imp 8066 8068
imp 2318 8069
all 8070
all 8071
+ 8032 114
= 8073 8
+ 51 8032
+ 8075 1528
= 8076 586
imp 8074 8077
imp 2318 8078
all 8079
all 8080
all 8081
spec 2346 4445 2347
spec 8082 5388 8083
spec 8072 1 8084
spec 8064 7680 8085
spec 8057 8 8086
mp 2299 8087 2353
+ 4444 5070
= 8089 7679
+ 4458 5080
= 8091 7688
+ 4581 5492
= 8093 7792
imp 8092 8094
imp 2299 8095
+ 4476 5093
= 8097 8
+ 4589 5499
= 8099 2313
imp 8098 8100
imp 2299 8101
all 8102
+ 4495 5107
= 8104 8
+ 4598 5507
= 8106 586
imp 8105 8107
imp 2318 8108
all 8109
all 8110
+ 8031 114
= 8112 8
+ 51 8031
+ 8114 1528
= 8115 586
imp 8113 8116
imp 2318 8117
all 8118
all 8119
all 8120
spec 2346 4444 2347
spec 8121 5070 8122
spec 8111 1 8123
spec 8103 7679 8124
spec 8096 20 8125
mp 2299 8126 2353
+ 4443 5069
= 8128 7678
+ 4457 5079
= 8130 7687
+ 4626 5219
= 8132 7834
imp 8131 8133
imp 2299 8134
+ 4475 5092
= 8136 8
+ 4634 5226
= 8138 2313
imp 8137 8139
imp 2299 8140
all 8141
+ 4494 5106
= 8143 8
+ 4643 5234
= 8145 586
imp 8144 8146
imp 2318 8147
all 8148
all 8149
+ 8030 114
= 8151 8
+ 51 8030
+ 8153 1528
= 8154 586
imp 8152 8155
imp 2318 8156
all 8157
all 8158
all 8159
spec 2346 4443 2347
spec 8160 5069 8161
spec 8150 1 8162
spec 8142 7678 8163
spec 8135 114 8164
mp 2299 8165 2353
+ 4442 5068
= 8167 7677
+ 4456 5078
= 8169 7686
+ 4671 5258
= 8171 7876
imp 8170 8172
imp 2299 8173
+ 4474 5091
= 8175 8
+ 4679 5265
= 8177 2313
imp 8176 8178
imp 2299 8179
all 8180
+ 4493 5105
= 8182 8
+ 4688 5273
= 8184 586
imp 8183 8185
imp 2318 8186
all 8187
all 8188
+ 8029 114
= 8190 8
+ 51 8029
+ 8192 1528
= 8193 586
imp 8191 8194
imp 2318 8195
all 8196
all 8197
all 8198
spec 2346 4442 2347
spec 8199 5068 8200
spec 8189 1 8201
spec 8181 7677 8202
spec 8174 129 8203
mp 2299 8204 2353
+ 2422 5067
= 8206 5067
+ 2435 5077
= 8208 5077
+ 4716 5297
= 8210 7918
imp 8209 8211
imp 1430 8212
+ 2452 5090
= 8214 8
+ 4724 5304
= 8216 1485
imp 8215 8217
imp 1430 8218
all 8219
+ 2470 5104
= 8221 8
+ 4733 5312
= 8223 586
imp 8222 8224
imp 1490 8225
all 8226
all 8227
+ 58 3117
+ 8229 1528
= 8230 586
imp 3328 8231
imp 1490 8232
all 8233
all 8234
all 8235
spec 1544 2422 1557
spec 8236 5067 8237
spec 8228 54 8238
spec 8220 5067 8239
spec 8213 280 8240
mp 1430 8241 1563
+ 2697 5324
= 8243 5324
imp 3653 8244
imp 1822 8245
+ 2704 5329
= 8247 1485
imp 3659 8248
imp 1822 8249
all 8250
+ 2712 5335
= 8252 586
imp 3666 8253
imp 1841 8254
all 8255
all 8256
spec 7500 2421 7501
spec 8257 54 8258
spec 8251 2421 8259
spec 8246 673 8260
mp 1822 8261 1889
mp 3651 8262 3697
mp 8207 8242 8263
mp 8168 8205 8264
mp 8129 8166 8265
mp 8090 8127 8266
mp 8051 8088 8267
mp 8007 8049 8268
= 673 4967
+ 4967 0
= 1287 8271
imp 4838 8272
imp 8270 8273
= 760 8
= 734 0
= 1322 11
imp 8276 8277
imp 8275 8278
all 8279
+ 734 20
= 8281 11
imp 545 8282
imp 5690 8283
all 8284
all 8285
spec 706 280 1042
spec 8286 673 8287
spec 8280 4447 8288
spec 8274 5390 8289
mp 4829 8290 5058
mp 5683 8291 5810
subst 8004 8005 7682 8269 8292
mp 7981 8003 8293
mp 3419 8294 3966
subst 7518 7683 7238 7980 8295
mp 7514 7676 8296
subst 7232 7239 6931 7513 8297
mp 7207 7231 8298
+ 3446 3973
+ 3445 3972
= 8301 3972
+ 3451 3983
= 8303 3983
+ 3454 3989
= 8305 6942
imp 8304 8306
imp 1430 8307
+ 3460 3997
= 8309 8
+ 3463 4003
= 8311 1485
imp 8310 8312
imp 1430 8313
all 8314
+ 3470 4012
= 8316 8
+ 3473 4018
= 8318 586
imp 8317 8319
imp 1490 8320
all 8321
all 8322
spec 3491 3972 3492
spec 8323 54 8324
spec 8315 3972 8325
spec 8308 0 8326
mp 1430 8327 1563
+ 3072 3971
= 8329 3971
+ 3080 3982
= 8331 3982
+ 3502 4049
= 8333 4049
imp 8332 8334
imp 2299 8335
+ 3091 3996
= 8337 8
+ 3509 4057
= 8339 2313
imp 8338 8340
imp 2299 8341
all 8342
+ 3103 4011
= 8344 8
+ 3517 4066
= 8346 586
imp 8345 8347
imp 2318 8348
all 8349
all 8350
+ 3524 1528
= 8352 586
imp 3169 8353
imp 2318 8354
all 8355
all 8356
all 8357
spec 2346 3072 2347
spec 8358 3971 8359
spec 8351 1 8360
spec 8343 3971 8361
spec 8336 8 8362
mp 2299 8363 2353
+ 2425 3970
= 8365 3970
+ 2438 3981
= 8367 3981
+ 3188 4094
= 8369 4094
imp 8368 8370
imp 2299 8371
+ 2455 3995
= 8373 8
+ 3195 4102
= 8375 2313
imp 8374 8376
imp 2299 8377
all 8378
+ 2473 4010
= 8380 8
+ 3203 4111
= 8382 586
imp 8381 8383
imp 2318 8384
all 8385
all 8386
spec 3219 3970 3220
spec 8387 1 8388
spec 8379 3970 8389
spec 8372 20 8390
mp 2299 8391 2353
+ 2596 4139
= 8393 4139
imp 3569 8394
imp 1822 8395
+ 2603 4147
= 8397 1485
imp 3575 8398
imp 1822 8399
all 8400
+ 2611 4156
= 8402 586
imp 3582 8403
imp 1841 8404
all 8405
all 8406
+ 3251 1649
= 8408 586
imp 3250 8409
imp 1841 8410
all 8411
all 8412
all 8413
spec 1870 2424 1883
spec 8414 2424 8415
spec 8407 54 8416
spec 8401 2424 8417
spec 8396 114 8418
mp 1822 8419 1889
mp 3567 8420 3700
mp 8366 8392 8421
mp 8330 8364 8422
mp 8302 8328 8423
= 1290 3709
imp 2769 8425
imp 3708 8426
= 1325 11
imp 4215 8428
imp 40 8429
all 8430
spec 705 114 3717
spec 8431 3446 8432
spec 8427 3973 8433
mp 3706 8434 3838
mp 4212 8435 4297
subst 7210 8300 6932 8424 8436
mp 7206 8299 8437
subst 6927 6933 6559 7205 8438
mp 6903 6926 8439
+ 1386 3975
+ 51 8441
+ 8442 4441
+ 8441 4440
= 8444 6563
+ 1404 3985
+ 8446 4455
= 8447 6576
+ 51 8446
+ 8449 4463
= 8450 6580
imp 8448 8451
imp 2299 8452
+ 1389 3999
+ 8454 4473
= 8455 8
+ 51 8454
+ 8457 4481
= 8458 2313
imp 8456 8459
imp 2299 8460
all 8461
+ 1390 4014
+ 8463 4492
= 8464 8
+ 51 8463
+ 8466 4500
= 8467 586
imp 8465 8468
imp 2318 8469
all 8470
all 8471
+ 1431 3118
+ 1417 8473
+ 1405 8474
+ 1391 8475
+ 8476 114
= 8477 8
+ 51 8476
+ 8479 1528
= 8480 586
imp 8478 8481
imp 2318 8482
all 8483
all 8484
all 8485
spec 2346 8441 2347
spec 8486 4440 8487
spec 8472 1 8488
spec 8462 6563 8489
spec 8453 0 8490
mp 2299 8491 2353
+ 3975 4439
= 8493 6562
+ 3985 4454
= 8495 6575
+ 58 3985
+ 8497 4535
= 8498 6649
imp 8496 8499
imp 1430 8500
+ 3999 4472
= 8502 8
+ 58 3999
+ 8504 4543
= 8505 1485
imp 8503 8506
imp 1430 8507
all 8508
+ 4014 4491
= 8510 8
+ 58 4014
+ 8512 4552
= 8513 586
imp 8511 8514
imp 1490 8515
all 8516
all 8517
+ 8475 114
= 8519 8
+ 58 8475
+ 8521 1528
= 8522 586
imp 8520 8523
imp 1490 8524
all 8525
all 8526
all 8527
spec 1544 3975 1557
spec 8528 4439 8529
spec 8518 54 8530
spec 8509 6562 8531
spec 8501 8 8532
mp 1430 8533 1563
+ 3974 4438
= 8535 6561
+ 3984 4453
= 8537 6574
+ 4095 4580
= 8539 6694
imp 8538 8540
imp 2299 8541
+ 3998 4471
= 8543 8
+ 4103 4588
= 8545 2313
imp 8544 8546
imp 2299 8547
all 8548
+ 4013 4490
= 8550 8
+ 4112 4597
= 8552 586
imp 8551 8553
imp 2318 8554
all 8555
all 8556
+ 8474 114
= 8558 8
+ 51 8474
+ 8560 1528
= 8561 586
imp 8559 8562
imp 2318 8563
all 8564
all 8565
all 8566
spec 2346 3974 2347
spec 8567 4438 8568
spec 8557 1 8569
spec 8549 6561 8570
spec 8542 20 8571
mp 2299 8572 2353
+ 2791 4437
= 8574 6560
+ 2803 4452
= 8576 6573
+ 4140 4625
= 8578 6739
imp 8577 8579
imp 2299 8580
+ 2819 4470
= 8582 8
+ 4148 4633
= 8584 2313
imp 8583 8585
imp 2299 8586
all 8587
+ 2836 4489
= 8589 8
+ 4157 4642
= 8591 586
imp 8590 8592
imp 2318 8593
all 8594
all 8595
+ 8473 114
= 8597 8
+ 51 8473
+ 8599 1528
= 8600 586
imp 8598 8601
imp 2318 8602
all 8603
all 8604
all 8605
spec 2346 2791 2347
spec 8606 4437 8607
spec 8596 1 8608
spec 8588 6560 8609
spec 8581 114 8610
mp 2299 8611 2353
+ 2423 4436
= 8613 4436
+ 2436 4451
= 8615 4451
+ 3006 4670
= 8617 6784
imp 8616 8618
imp 1430 8619
+ 2453 4469
= 8621 8
+ 3012 4678
= 8623 1485
imp 8622 8624
imp 1430 8625
all 8626
+ 2471 4488
= 8628 8
+ 3019 4687
= 8630 586
imp 8629 8631
imp 1490 8632
all 8633
all 8634
+ 58 3118
+ 8636 1528
= 8637 586
imp 3289 8638
imp 1490 8639
all 8640
all 8641
all 8642
spec 1544 2423 1557
spec 8643 4436 8644
spec 8635 54 8645
spec 8627 4436 8646
spec 8620 129 8647
mp 1430 8648 1563
+ 2422 1971
= 8650 1971
+ 2435 1988
= 8652 1988
+ 2658 4715
= 8654 4715
imp 8653 8655
imp 2299 8656
+ 2452 2009
= 8658 8
+ 2665 4723
= 8660 2313
imp 8659 8661
imp 2299 8662
all 8663
+ 2470 2031
= 8665 8
+ 2673 4732
= 8667 586
imp 8666 8668
imp 2318 8669
all 8670
all 8671
spec 3336 1971 3337
spec 8672 1 8673
spec 8664 1971 8674
spec 8657 280 8675
mp 2299 8676 2353
+ 2421 1970
= 8678 1970
+ 2434 1987
= 8680 1987
+ 2697 2303
= 8682 2303
imp 8681 8683
imp 2299 8684
+ 2451 2008
= 8686 8
+ 2704 2311
= 8688 2313
imp 8687 8689
imp 2299 8690
all 8691
+ 2469 2030
= 8693 8
+ 2712 2322
= 8695 586
imp 8694 8696
imp 2318 8697
all 8698
all 8699
spec 3375 1970 3376
spec 8700 1 8701
spec 8692 1970 8702
spec 8685 673 8703
mp 2299 8704 2353
+ 2724 2355
= 8706 2355
imp 2299 8707
imp 1822 8708
= 8706 1485
imp 3682 8710
imp 1822 8711
all 8712
= 8706 586
imp 3682 8714
imp 1841 8715
all 8716
all 8717
+ 2724 1649
= 8719 586
imp 3397 8720
imp 1841 8721
all 8722
all 8723
all 8724
spec 1870 1 1883
spec 8725 1 8726
spec 8718 54 8727
spec 8713 1 8728
spec 8709 760 8729
mp 1822 8730 1889
mp 2299 8731 2353
mp 8679 8705 8732
mp 8651 8677 8733
mp 8614 8649 8734
mp 8575 8612 8735
mp 8536 8573 8736
mp 8494 8534 8737
mp 8445 8492 8738
= 1172 8442
+ 620 8446
= 1156 8741
+ 8741 0
= 1238 8743
imp 8276 8744
imp 8742 8745
= 1248 8
= 738 0
= 1249 11
imp 8748 8749
imp 8747 8750
all 8751
= 1093 8
+ 1093 20
= 8754 11
imp 545 8755
imp 8753 8756
all 8757
all 8758
spec 706 1172 1042
spec 8759 760 8760
spec 8752 8442 8761
spec 8746 4441 8762
= 1156 0
+ 3977 3447
+ 3976 3073
= 8766 8441
+ 3986 3081
= 8768 8446
+ 3990 3455
= 8770 8449
imp 8769 8771
imp 2299 8772
+ 4000 3092
= 8774 8
+ 4004 3464
= 8776 2313
imp 8775 8777
imp 2299 8778
all 8779
+ 4015 3104
= 8781 8
+ 4019 3474
= 8783 586
imp 8782 8784
imp 2318 8785
all 8786
all 8787
+ 1416 8475
+ 8789 114
= 8790 8
+ 51 8789
+ 8792 1528
= 8793 586
imp 8791 8794
imp 2318 8795
all 8796
all 8797
all 8798
spec 2346 3976 2347
spec 8799 3073 8800
spec 8788 1 8801
spec 8780 8441 8802
spec 8773 0 8803
mp 2299 8804 2353
+ 3975 3072
= 8806 3975
+ 3985 3080
= 8808 3985
+ 4050 3143
= 8810 8497
imp 8809 8811
imp 1822 8812
+ 3999 3091
= 8814 8
+ 4058 3151
= 8816 1485
imp 8815 8817
imp 1822 8818
all 8819
+ 4014 3103
= 8821 8
+ 4067 3160
= 8823 586
imp 8822 8824
imp 1841 8825
all 8826
all 8827
+ 51 8475
+ 8829 1649
= 8830 586
imp 8520 8831
imp 1841 8832
all 8833
all 8834
all 8835
spec 1870 3975 1883
spec 8836 3072 8837
spec 8828 54 8838
spec 8820 3975 8839
spec 8813 8 8840
mp 1822 8841 1889
+ 3974 2425
= 8843 3974
+ 3984 2438
= 8845 3984
+ 4095 3188
= 8847 4095
imp 8846 8848
imp 2299 8849
+ 3998 2455
= 8851 8
+ 4103 3195
= 8853 2313
imp 8852 8854
imp 2299 8855
all 8856
+ 4013 2473
= 8858 8
+ 4112 3203
= 8860 586
imp 8859 8861
imp 2318 8862
all 8863
all 8864
spec 8567 2425 8568
spec 8865 1 8866
spec 8857 3974 8867
spec 8850 20 8868
mp 2299 8869 2353
+ 2791 2424
= 8871 2791
+ 2803 2437
= 8873 2803
+ 4140 2596
= 8875 4140
imp 8874 8876
imp 2299 8877
+ 2819 2454
= 8879 8
+ 4148 2603
= 8881 2313
imp 8880 8882
imp 2299 8883
all 8884
+ 2836 2472
= 8886 8
+ 4157 2611
= 8888 586
imp 8887 8889
imp 2318 8890
all 8891
all 8892
spec 8606 2424 8607
spec 8893 1 8894
spec 8885 2791 8895
spec 8878 114 8896
mp 2299 8897 2353
+ 3006 2627
= 8899 3006
imp 3597 8900
imp 1430 8901
+ 3012 2634
= 8903 1485
imp 3603 8904
imp 1430 8905
all 8906
+ 3019 2642
= 8908 586
imp 3610 8909
imp 1490 8910
all 8911
all 8912
spec 8643 2423 8644
spec 8913 54 8914
spec 8907 2423 8915
spec 8902 129 8916
mp 1430 8917 1563
mp 3595 8918 3699
mp 8872 8898 8919
mp 8844 8870 8920
mp 8807 8842 8921
mp 8767 8805 8922
= 280 4299
+ 4299 0
= 1156 8925
imp 545 8926
imp 8924 8927
= 1248 11
imp 2763 8929
imp 4226 8930
all 8931
= 1191 11
imp 545 8933
imp 8275 8934
all 8935
all 8936
spec 706 129 1042
spec 8937 8 8938
spec 8932 3977 8939
spec 8928 3447 8940
mp 4211 8941 4377
mp 3705 8942 3876
subst 8764 8765 8442 8923 8943
mp 8740 8763 8944
mp 4830 8945 4965
subst 1259 8443 6564 8739 8946
mp 6902 8440 8947
subst 6540 6565 6238 6901 8948
mp 6539 6553 8949
subst 6231 6239 1401 6538 8950
spec 708 1302 1042
subst 6228 6229 1401 8951 8952
mp 6203 6227 8953
= 1 3445
= 1 3881
imp 6206 8956
spec 714 1 3884
spec 8957 3445 8958
= 1 3072
= 1 711
imp 6206 8961
spec 3893 1 3894
spec 8962 3072 8963
= 1 2425
= 1 3890
imp 6206 8966
spec 3903 1 3904
spec 8967 2425 8968
= 1 2424
= 1 3900
imp 6206 8971
spec 3913 1 3914
spec 8972 2424 8973
= 1 2423
= 1 3910
imp 6206 8976
spec 3923 1 3924
spec 8977 2423 8978
= 1 2422
= 1 3920
imp 6206 8981
spec 3933 1 3934
spec 8982 2422 8983
= 1 2421
= 1 3930
imp 6206 8986
spec 3943 1 3944
spec 8987 2421 8988
= 1 1
= 1 3940
imp 6206 8991
spec 3953 1 3954
spec 8992 1 8993
refl 1
law 8995
mp 8990 8994 8996
mp 8985 8989 8997
mp 8980 8984 8998
mp 8975 8979 8999
mp 8970 8974 9000
mp 8965 8969 9001
mp 8960 8964 9002
mp 8955 8959 9003
mp 6202 8954 9004
subst 1385 5824 1401 6201 9005
subst 1385 1401 1376 5822 9006
mp 1382 1383 9007
intro 9008
mp 1320 1380 9009
+ 1310 0
= 9011 1291
imp 9012 86
all 9013
imp 9014 86
+ 1334 0
= 9016 1326
imp 9017 86
all 9018
imp 9019 86
+ 1326 8
= 1340 9021
imp 9022 86
all 9023
imp 9024 86
imp 1277 9025
imp 9020 9026
+ 1950 0
= 9028 1356
imp 9029 86
all 9030
imp 9031 86
+ 1952 0
+ 1356 8
= 9033 9034
imp 9035 86
all 9036
imp 9037 86
imp 110 9038
imp 9032 9039
all 9040
+ 1306 54
+ 9042 1322
+ 9043 673
+ 839 738
+ 9044 9045
+ 9046 0
= 9047 114
imp 9048 86
all 9049
imp 9050 86
+ 9046 20
+ 9052 0
= 9053 137
imp 9054 86
all 9055
imp 9056 86
imp 110 9057
imp 9051 9058
all 9059
all 9060
spec 146 1374 1042
spec 9061 1301 9062
spec 9041 1375 9063
spec 9027 1223 9064
+ 1309 0
= 9066 1290
imp 9067 86
all 9068
imp 9069 86
+ 1308 0
= 9071 1289
imp 9072 86
all 9073
imp 9074 86
+ 1332 0
= 9076 1324
imp 9077 86
all 9078
imp 9079 86
+ 1333 0
= 9081 8
imp 9082 86
all 9083
imp 9084 86
+ 1324 8
= 9016 9086
imp 9087 86
all 9088
imp 9089 86
imp 9085 9090
imp 9080 9091
+ 1948 0
= 9093 1354
imp 9094 86
all 9095
imp 9096 86
+ 2407 0
+ 1354 8
= 9098 9099
imp 9100 86
all 9101
imp 9102 86
imp 110 9103
imp 9097 9104
all 9105
+ 9044 0
= 9107 114
imp 9108 86
all 9109
imp 9110 86
+ 9044 20
+ 9112 0
= 9113 137
imp 9114 86
all 9115
imp 9116 86
imp 110 9117
imp 9111 9118
all 9119
all 9120
spec 146 1373 1042
spec 9121 1300 9122
spec 9106 1221 9123
spec 9092 1152 9124
= 115 1288
imp 9126 86
all 9127
imp 9128 86
+ 1307 0
= 9130 1286
imp 9131 86
all 9132
imp 9133 86
+ 1331 0
= 9135 1321
imp 9136 86
all 9137
imp 9138 86
= 130 8
imp 9140 86
all 9141
imp 9142 86
+ 1321 8
= 9076 9144
imp 9145 86
all 9146
imp 9147 86
imp 9143 9148
imp 9139 9149
+ 1947 0
= 9151 1351
imp 9152 86
all 9153
imp 9154 86
+ 2775 0
+ 1351 8
= 9156 9157
imp 9158 86
all 9159
imp 9160 86
imp 110 9161
imp 9155 9162
all 9163
+ 9043 0
= 9165 114
imp 9166 86
all 9167
imp 9168 86
+ 9043 20
+ 9170 0
= 9171 137
imp 9172 86
all 9173
imp 9174 86
imp 110 9175
imp 9169 9176
all 9177
all 9178
spec 146 1372 1042
spec 9179 1299 9180
spec 9164 20 9181
spec 9150 1203 9182
+ 1306 0
= 9184 114
imp 9185 86
all 9186
imp 9187 86
+ 1305 0
= 9189 114
imp 9190 86
all 9191
imp 9192 86
+ 1330 0
= 9194 129
imp 9195 86
all 9196
imp 9197 86
+ 1202 0
= 9199 8
imp 9200 86
all 9201
imp 9202 86
= 9135 1172
imp 9204 86
all 9205
imp 9206 86
imp 9203 9207
imp 9198 9208
+ 1946 0
= 9210 280
imp 9211 86
all 9212
imp 9213 86
+ 3061 0
+ 280 8
= 9215 9216
imp 9217 86
all 9218
imp 9219 86
imp 110 9220
imp 9214 9221
all 9222
+ 9042 0
= 9224 114
imp 9225 86
all 9226
imp 9227 86
+ 9042 20
+ 9229 0
= 9230 137
imp 9231 86
all 9232
imp 9233 86
imp 110 9234
imp 9228 9235
all 9236
all 9237
spec 146 1111 1042
spec 9238 20 9239
spec 9223 1165 9240
spec 9209 20 9241
= 9194 8
imp 9243 86
all 9244
imp 9245 86
imp 3071 9246
spec 112 1111 1042
spec 9247 20 9248
mp 1129 9249 1042
mp 9193 9242 9250
imp 3049 9203
spec 112 1165 1042
spec 9252 20 9253
mp 1166 9254 1042
mp 9188 9251 9255
mp 9134 9183 9256
= 20 1203
imp 2763 9143
spec 112 20 1042
spec 9259 1203 9260
= 0 1288
refl 1203
law 9263
subst 9262 1203 20 1042 9264
mp 9258 9261 9265
mp 9129 9257 9266
mp 9075 9125 9267
imp 2395 9085
spec 112 1221 1042
spec 9269 1152 9270
mp 1222 9271 1042
mp 9070 9268 9272
mp 9015 9065 9273
mp 1269 9274 1042
mp 1316 9010 9275
mp 1298 1303 9276
intro 9277
mp 1270 1285 9278
mp 1247 1263 9279
s 1238
+ 9281 0
= 9282 1236
imp 9283 86
all 9284
imp 9285 86
imp 9286 86
s 1249
+ 9288 0
= 9289 8
imp 9290 86
all 9291
imp 9292 86
imp 9293 86
imp 9294 1258
spec 699 1223 1042
spec 9295 1174 9296
+ 1310 1236
s 9298
+ 9299 0
= 9300 9298
imp 9301 86
all 9302
imp 9303 86
+ 1374 1174
spec 183 9305 1042
+ 1291 9281
+ 9307 0
= 9308 9298
imp 9309 86
all 9310
imp 9311 86
= 9300 9307
imp 9313 86
all 9314
imp 9315 86
+ 1334 1271
s 9317
+ 9318 0
+ 1326 9288
= 9319 9320
imp 9321 86
all 9322
imp 9323 86
+ 9320 0
= 9325 8
imp 9326 86
all 9327
imp 9328 86
= 9319 8
imp 9330 86
all 9331
imp 9332 86
imp 9329 9333
imp 9324 9334
+ 738 280
+ 1950 9336
s 9337
+ 9338 0
= 9339 20
imp 9340 86
all 9341
imp 9342 86
= 9339 8
imp 9344 86
all 9345
imp 9346 86
imp 110 9347
imp 9343 9348
all 9349
s 1223
+ 1301 9351
s 9305
spec 127 9353 1042
spec 9350 9352 9354
spec 9335 9305 9355
+ 9353 1
= 9357 9352
spec 9314 1 1042
+ 9299 1
= 9360 0
= 0 9307
= 9307 0
+ 1416 1407
+ 1390 9364
+ 1414 9365
+ 710 9366
+ 1386 9367
+ 51 9368
+ 6559 9369
+ 6558 9368
= 9371 1400
+ 1405 1433
+ 1391 9373
+ 1415 9374
+ 1414 9375
+ 1404 9376
+ 6572 9377
= 9378 1455
+ 51 9377
+ 6579 9380
= 9381 1460
imp 9379 9382
imp 1430 9383
+ 1417 1466
+ 1392 9385
+ 1416 9386
+ 1415 9387
+ 1389 9388
+ 6589 9389
= 9390 8
+ 51 9389
+ 6596 9392
= 9393 1485
imp 9391 9394
imp 1430 9395
all 9396
+ 1439 1493
+ 1393 9398
+ 1405 9399
+ 1416 9400
+ 1390 9401
+ 6607 9402
= 9403 8
+ 51 9402
+ 6614 9405
= 9406 586
imp 9404 9407
imp 1490 9408
all 9409
all 9410
spec 6637 9368 6638
spec 9411 54 9412
spec 9397 1400 9413
spec 9384 0 9414
mp 1430 9415 1563
+ 6557 9367
= 9417 1399
+ 6571 9376
= 9419 1454
+ 58 9376
+ 6648 9421
= 9422 1572
imp 9420 9423
imp 1822 9424
+ 6588 9388
= 9426 8
+ 58 9388
+ 6656 9428
= 9429 1485
imp 9427 9430
imp 1822 9431
all 9432
+ 6606 9401
= 9434 8
+ 58 9401
+ 6665 9436
= 9437 586
imp 9435 9438
imp 1841 9439
all 9440
all 9441
spec 6682 9367 6683
spec 9442 54 9443
spec 9433 1399 9444
spec 9425 8 9445
mp 1822 9446 1889
+ 6556 9366
= 9448 1398
+ 6570 9375
= 9450 1453
+ 51 9375
+ 6693 9452
= 9453 1621
imp 9451 9454
imp 5937 9455
+ 6587 9387
= 9457 8
+ 51 9387
+ 6701 9459
= 9460 1630
imp 9458 9461
imp 5937 9462
all 9463
+ 6605 9400
= 9465 8
+ 51 9400
+ 6710 9467
= 9468 586
imp 9466 9469
imp 5952 9470
all 9471
all 9472
spec 6727 9366 6728
spec 9473 1387 9474
spec 9464 1398 9475
spec 9456 20 9476
mp 5937 9477 5999
+ 6555 9365
= 9479 1397
+ 6569 9374
= 9481 1452
+ 51 9374
+ 6738 9483
= 9484 1688
imp 9482 9485
imp 1430 9486
+ 6586 9386
= 9488 8
+ 51 9386
+ 6746 9490
= 9491 1485
imp 9489 9492
imp 1430 9493
all 9494
+ 6604 9399
= 9496 8
+ 51 9399
+ 6755 9498
= 9499 586
imp 9497 9500
imp 1490 9501
all 9502
all 9503
spec 6772 9365 6773
spec 9504 54 9505
spec 9495 1397 9506
spec 9487 114 9507
mp 1430 9508 1563
+ 6554 9364
= 9510 1396
+ 6568 9373
= 9512 1451
+ 58 9373
+ 6783 9514
= 9515 1734
imp 9513 9516
imp 1822 9517
+ 6585 9385
= 9519 8
+ 58 9385
+ 6791 9521
= 9522 1485
imp 9520 9523
imp 1822 9524
all 9525
+ 6603 9398
= 9527 8
+ 58 9398
+ 6800 9529
= 9530 586
imp 9528 9531
imp 1841 9532
all 9533
all 9534
spec 6817 9364 6818
spec 9535 54 9536
spec 9526 1396 9537
spec 9518 129 9538
mp 1822 9539 1889
+ 1419 1407
= 9541 1395
+ 1441 1433
= 9543 1450
+ 51 1433
+ 6828 9545
= 9546 1780
imp 9544 9547
imp 1430 9548
+ 1474 1466
= 9550 8
+ 51 1466
+ 6835 9552
= 9553 1485
imp 9551 9554
imp 1430 9555
all 9556
+ 1501 1493
= 9558 8
+ 51 1493
+ 6843 9560
= 9561 586
imp 9559 9562
imp 1490 9563
all 9564
all 9565
spec 6859 1407 6860
spec 9566 54 9567
spec 9557 1395 9568
spec 9549 280 9569
mp 1430 9570 1563
+ 1826 1825
= 9572 1828
imp 6485 9573
imp 1430 9574
+ 1835 1834
= 9576 1485
imp 6492 9577
imp 1430 9578
all 9579
+ 1845 1844
= 9581 586
imp 6500 9582
imp 1490 9583
all 9584
all 9585
spec 6888 1406 6889
spec 9586 54 9587
spec 9580 1394 9588
spec 9575 673 9589
mp 1430 9590 1563
mp 6483 9591 6531
mp 9542 9571 9592
mp 9511 9540 9593
mp 9480 9509 9594
mp 9449 9478 9595
mp 9418 9447 9596
mp 9372 9416 9597
= 9351 9369
= 9281 0
= 9307 6906
imp 9600 9601
imp 6905 9602
= 9288 0
= 9320 11
imp 9604 9605
imp 6910 9606
all 9607
spec 6922 9351 6923
spec 9608 6559 9609
spec 9603 9369 9610
mp 6903 9611 8439
+ 54 1223
+ 54 1238
= 9614 0
+ 3076 6564
+ 3075 6563
= 9617 9368
+ 3082 6576
= 9619 9377
+ 3086 6580
= 9621 9380
imp 9620 9622
imp 2299 9623
+ 3093 6593
= 9625 8
+ 3097 6597
= 9627 2313
imp 9626 9628
imp 2299 9629
all 9630
+ 3105 6611
= 9632 8
+ 3109 6615
= 9634 586
imp 9633 9635
imp 2318 9636
all 9637
all 9638
spec 5129 6563 5130
spec 9639 1 9640
spec 9631 9368 9641
spec 9624 0 9642
mp 2299 9643 2353
+ 2788 6562
= 9645 9367
+ 2801 6575
= 9647 9376
+ 3144 6649
= 9649 9421
imp 9648 9650
imp 1822 9651
+ 2817 6592
= 9653 8
+ 3152 6657
= 9655 1485
imp 9654 9656
imp 1822 9657
all 9658
+ 2834 6610
= 9660 8
+ 3161 6666
= 9662 586
imp 9661 9663
imp 1841 9664
all 9665
all 9666
spec 6329 6562 6330
spec 9667 54 9668
spec 9659 9367 9669
spec 9652 8 9670
mp 1822 9671 1889
+ 2787 6561
= 9673 9366
+ 2800 6574
= 9675 9375
+ 2919 6694
= 9677 9452
imp 9676 9678
imp 2299 9679
+ 2816 6591
= 9681 8
+ 2927 6702
= 9683 2313
imp 9682 9684
imp 2299 9685
all 9686
+ 2833 6609
= 9688 8
+ 2936 6711
= 9690 586
imp 9689 9691
imp 2318 9692
all 9693
all 9694
spec 2953 6561 2954
spec 9695 1 9696
spec 9687 9366 9697
spec 9680 20 9698
mp 2299 9699 2353
+ 2786 6560
= 9701 9365
+ 2799 6573
= 9703 9374
+ 2964 6739
= 9705 9483
imp 9704 9706
imp 2299 9707
+ 2815 6590
= 9709 8
+ 2972 6747
= 9711 2313
imp 9710 9712
imp 2299 9713
all 9714
+ 2832 6608
= 9716 8
+ 2981 6756
= 9718 586
imp 9717 9719
imp 2318 9720
all 9721
all 9722
spec 5247 6560 5248
spec 9723 1 9724
spec 9715 9365 9725
spec 9708 114 9726
mp 2299 9727 2353
+ 1964 4436
= 9729 9364
+ 1982 4451
= 9731 9373
+ 3005 6784
= 9733 9514
imp 9732 9734
imp 1822 9735
+ 2003 4469
= 9737 8
+ 3011 6792
= 9739 1485
imp 9738 9740
imp 1822 9741
all 9742
+ 2025 4488
= 9744 8
+ 3018 6801
= 9746 586
imp 9745 9747
imp 1841 9748
all 9749
all 9750
spec 3033 4436 3034
spec 9751 54 9752
spec 9743 9364 9753
spec 9736 129 9754
mp 1822 9755 1889
+ 2255 4715
= 9757 9545
imp 2254 9758
imp 2299 9759
+ 2263 4723
= 9761 2313
imp 2262 9762
imp 2299 9763
all 9764
+ 2272 4732
= 9766 586
imp 2271 9767
imp 2318 9768
all 9769
all 9770
spec 2686 1971 2687
spec 9771 1 9772
spec 9765 1407 9773
spec 9760 280 9774
mp 2299 9775 2353
mp 2252 9776 2384
mp 9730 9756 9777
mp 9702 9728 9778
mp 9674 9700 9779
mp 9646 9672 9780
mp 9618 9644 9781
= 9614 5366
imp 1259 9783
imp 5364 9784
+ 54 1249
= 9786 11
imp 6911 9787
imp 5370 9788
all 9789
spec 5382 1223 5383
spec 9790 3076 9791
spec 9785 6564 9792
mp 3419 9793 3966
mp 6902 9794 8947
subst 9615 9616 9369 9782 9795
spec 708 1223 1042
subst 9600 9613 9369 9796 9797
mp 9599 9612 9798
subst 9363 9370 1401 9598 9799
refl 9352
law 9801
subst 9362 9352 1401 9800 9802
= 9353 1401
= 9299 6204
= 9360 6207
imp 6206 9806
imp 9805 9807
= 9318 8
+ 9318 1
= 9810 11
imp 6206 9811
imp 9809 9812
all 9813
= 9338 8
+ 9338 20
= 9816 11
imp 545 9817
imp 9815 9818
all 9819
all 9820
spec 706 9353 1042
spec 9821 1 9822
spec 9814 1401 9823
spec 9808 5823 9824
= 9299 0
+ 54 9305
+ 54 9298
= 9828 0
= 9305 6238
= 9298 0
= 9828 5366
imp 9831 9832
imp 5364 9833
= 9317 0
+ 54 9317
= 9836 11
imp 9835 9837
imp 5370 9838
all 9839
spec 5382 9305 5383
spec 9840 3076 9841
spec 9834 6238 9842
mp 3419 9843 3966
+ 1413 5073
+ 1412 5072
= 9846 6237
+ 1438 5082
= 9848 6247
+ 1457 5085
= 9850 6250
imp 9849 9851
imp 1430 9852
+ 1471 5095
= 9854 8
+ 1482 5098
= 9856 1485
imp 9855 9857
imp 1430 9858
all 9859
+ 1498 5109
= 9861 8
+ 1509 5112
= 9863 586
imp 9862 9864
imp 1490 9865
all 9866
all 9867
spec 1535 5072 1558
spec 9868 54 9869
spec 9860 6237 9870
spec 9853 0 9871
mp 1430 9872 1563
+ 1411 5071
= 9874 6236
+ 1437 5081
= 9876 6246
+ 1569 5140
= 9878 6301
imp 9877 9879
imp 1430 9880
+ 1470 5094
= 9882 8
+ 1578 5147
= 9884 1485
imp 9883 9885
imp 1430 9886
all 9887
+ 1497 5108
= 9889 8
+ 1587 5155
= 9891 586
imp 9890 9892
imp 1490 9893
all 9894
all 9895
spec 1604 5071 1605
spec 9896 54 9897
spec 9888 6236 9898
spec 9881 8 9899
mp 1430 9900 1563
+ 1410 5070
= 9902 6235
+ 1436 5080
= 9904 6245
+ 1617 5180
= 9906 6342
imp 9905 9907
imp 1614 9908
+ 1469 5093
= 9910 8
+ 1627 5187
= 9912 1630
imp 9911 9913
imp 1614 9914
all 9915
+ 1496 5107
= 9917 8
+ 1638 5195
= 9919 586
imp 9918 9920
imp 1635 9921
all 9922
all 9923
spec 1656 5070 1666
spec 9924 1387 9925
spec 9916 6235 9926
spec 9909 20 9927
mp 1614 9928 1679
+ 1409 5069
= 9930 6234
+ 1435 5079
= 9932 6244
+ 1685 5219
= 9934 6393
imp 9933 9935
imp 1430 9936
+ 1468 5092
= 9938 8
+ 1694 5226
= 9940 1485
imp 9939 9941
imp 1430 9942
all 9943
+ 1495 5106
= 9945 8
+ 1703 5234
= 9947 586
imp 9946 9948
imp 1490 9949
all 9950
all 9951
spec 1720 5069 1721
spec 9952 54 9953
spec 9944 6234 9954
spec 9937 114 9955
mp 1430 9956 1563
+ 1408 5068
= 9958 6233
+ 1434 5078
= 9960 6243
+ 1731 5258
= 9962 6424
imp 9961 9963
imp 1430 9964
+ 1467 5091
= 9966 8
+ 1740 5265
= 9968 1485
imp 9967 9969
imp 1430 9970
all 9971
+ 1494 5105
= 9973 8
+ 1749 5273
= 9975 586
imp 9974 9976
imp 1490 9977
all 9978
all 9979
spec 1766 5068 1767
spec 9980 54 9981
spec 9972 6233 9982
spec 9965 129 9983
mp 1430 9984 1563
+ 1407 5067
= 9986 6232
+ 1433 5077
= 9988 6242
+ 1777 5297
= 9990 6455
imp 9989 9991
imp 1430 9992
+ 1466 5090
= 9994 8
+ 1786 5304
= 9996 1485
imp 9995 9997
imp 1430 9998
all 9999
+ 1493 5104
= 10001 8
+ 1795 5312
= 10003 586
imp 10002 10004
imp 1490 10005
all 10006
all 10007
spec 1812 5067 1813
spec 10008 54 10009
spec 10000 6232 10010
spec 9993 280 10011
mp 1430 10012 1563
+ 1406 2421
= 10014 1406
+ 1432 2434
= 10016 1432
+ 1825 5324
= 10018 6486
imp 10017 10019
imp 1822 10020
+ 1465 2451
= 10022 8
+ 1834 5329
= 10024 1485
imp 10023 10025
imp 1822 10026
all 10027
+ 1492 2469
= 10029 8
+ 1844 5335
= 10031 586
imp 10030 10032
imp 1841 10033
all 10034
all 10035
spec 1861 2421 1884
spec 10036 54 10037
spec 10028 1406 10038
spec 10021 673 10039
mp 1822 10040 1889
+ 1891 2724
= 10042 1891
imp 1430 10043
imp 1430 10044
= 10042 1485
imp 2360 10046
imp 1430 10047
all 10048
= 10042 586
imp 2360 10050
imp 1490 10051
all 10052
all 10053
spec 1916 1 1917
spec 10054 54 10055
spec 10049 54 10056
spec 10045 760 10057
mp 1430 10058 1563
mp 1430 10059 1563
mp 10015 10041 10060
mp 9987 10013 10061
mp 9959 9985 10062
mp 9931 9957 10063
mp 9903 9929 10064
mp 9875 9901 10065
mp 9847 9873 10066
= 9298 1936
imp 5365 10068
imp 1934 10069
= 9317 11
imp 5371 10071
imp 1940 10072
all 10073
spec 1957 1174 1958
spec 10074 1413 10075
spec 10070 5073 10076
mp 1932 10077 5062
mp 5362 10078 5813
subst 9831 9845 6238 10067 10079
mp 9830 9844 10080
subst 9829 6239 1401 6538 10081
spec 708 9305 1042
subst 9826 9827 1401 10082 10083
mp 9804 9825 10084
mp 6202 10085 9004
subst 9361 5824 1401 6201 10086
subst 9361 1401 9352 9803 10087
mp 9358 9359 10088
intro 10089
mp 9316 9356 10090
+ 1291 0
= 10092 1310
imp 10093 86
all 10094
imp 10095 86
+ 1326 0
= 10097 1334
imp 10098 86
all 10099
imp 10100 86
+ 1334 8
= 9325 10102
imp 10103 86
all 10104
imp 10105 86
imp 9293 10106
imp 10101 10107
+ 1356 0
= 10109 1950
imp 10110 86
all 10111
imp 10112 86
+ 6917 0
+ 1950 8
= 10114 10115
imp 10116 86
all 10117
imp 10118 86
imp 110 10119
imp 10113 10120
all 10121
+ 673 673
+ 738 762
+ 10124 54
+ 10123 10125
+ 129 760
+ 10126 10127
+ 10128 0
= 10129 114
imp 10130 86
all 10131
imp 10132 86
+ 10128 20
+ 10134 0
= 10135 137
imp 10136 86
all 10137
imp 10138 86
imp 110 10139
imp 10133 10140
all 10141
all 10142
spec 146 1301 1042
spec 10143 1374 10144
spec 10122 9351 10145
spec 10108 1174 10146
+ 1290 0
= 10148 1309
imp 10149 86
all 10150
imp 10151 86
+ 1289 0
= 10153 1308
imp 10154 86
all 10155
imp 10156 86
+ 1324 0
= 10158 1332
imp 10159 86
all 10160
imp 10161 86
+ 1325 0
= 10163 8
imp 10164 86
all 10165
imp 10166 86
+ 1332 8
= 10097 10168
imp 10169 86
all 10170
imp 10171 86
imp 10167 10172
imp 10162 10173
+ 1354 0
= 10175 1948
imp 10176 86
all 10177
imp 10178 86
+ 7222 0
+ 1948 8
= 10180 10181
imp 10182 86
all 10183
imp 10184 86
imp 110 10185
imp 10179 10186
all 10187
+ 10126 0
= 10189 114
imp 10190 86
all 10191
imp 10192 86
+ 10126 20
+ 10194 0
= 10195 137
imp 10196 86
all 10197
imp 10198 86
imp 110 10199
imp 10193 10200
all 10201
all 10202
spec 146 1300 1042
spec 10203 1373 10204
spec 10188 1152 10205
spec 10174 1221 10206
+ 1288 0
= 10208 114
imp 10209 86
all 10210
imp 10211 86
+ 1286 0
= 10213 1307
imp 10214 86
all 10215
imp 10216 86
+ 1321 0
= 10218 1331
imp 10219 86
all 10220
imp 10221 86
+ 1323 0
= 10223 8
imp 10224 86
all 10225
imp 10226 86
+ 1331 8
= 10158 10228
imp 10229 86
all 10230
imp 10231 86
imp 10227 10232
imp 10222 10233
+ 1351 0
= 10235 1947
imp 10236 86
all 10237
imp 10238 86
+ 7530 0
+ 1947 8
= 10240 10241
imp 10242 86
all 10243
imp 10244 86
imp 110 10245
imp 10239 10246
all 10247
+ 10123 0
= 10249 114
imp 10250 86
all 10251
imp 10252 86
+ 10123 20
+ 10254 0
= 10255 137
imp 10256 86
all 10257
imp 10258 86
imp 110 10259
imp 10253 10260
all 10261
all 10262
spec 146 1299 1042
spec 10263 1372 10264
spec 10248 1203 10265
spec 10234 20 10266
= 115 1306
imp 10268 86
all 10269
imp 10270 86
= 115 1305
imp 10272 86
all 10273
imp 10274 86
= 130 1330
imp 10276 86
all 10277
imp 10278 86
+ 1330 8
= 10218 10280
imp 10281 86
all 10282
imp 10283 86
imp 9143 10284
imp 10279 10285
= 4325 1946
imp 10287 86
all 10288
imp 10289 86
+ 1156 0
+ 1946 8
= 10291 10292
imp 10293 86
all 10294
imp 10295 86
imp 110 10296
imp 10290 10297
all 10298
= 4996 114
imp 10300 86
all 10301
imp 10302 86
+ 1174 0
= 10304 137
imp 10305 86
all 10306
imp 10307 86
imp 110 10308
imp 10303 10309
all 10310
all 10311
spec 146 20 1042
spec 10312 1111 10313
spec 10299 20 10314
spec 10286 1165 10315
= 20 1111
spec 9259 1111 9260
= 0 1305
refl 1111
law 10320
subst 10319 1111 20 1042 10321
mp 10317 10318 10322
mp 10275 10316 10323
= 20 1165
spec 9259 1165 9260
= 0 1306
refl 1165
law 10328
subst 10327 1165 20 1042 10329
mp 10325 10326 10330
mp 10271 10324 10331
mp 10217 10267 10332
imp 7518 10227
spec 112 1203 1042
spec 10334 20 10335
mp 1204 10336 1042
mp 10212 10333 10337
mp 10157 10207 10338
= 1152 1221
imp 7210 10167
spec 112 1152 1042
spec 10341 1221 10342
= 0 1309
refl 1221
law 10345
subst 10344 1221 1152 1042 10346
mp 10340 10343 10347
mp 10152 10339 10348
mp 10096 10147 10349
mp 9286 10350 1042
mp 9312 10091 10351
mp 9304 9306 10352
intro 10353
mp 9287 9297 10354
mp 1242 9280 10355
intro 10356
intro 10357
intro 10358
intro 10359
gen 10360
gen 10361
gen 10362
gen 10363
gen 10364
gen 10365
gen 10366
gen 10367
spec 1235 1056 10368
spec 1220 8 10369
spec 1201 20 10370
spec 1183 280 10371
spec 1164 673 10372
spec 1145 734 10373
spec 1128 129 10374
spec 1110 760 10375
mp 1095 10376 1042
mp 1092 10377 1042
mp 1091 10378 1042
mp 1089 10379 1042
mp 1059 1087 10380
mp 773 1055 10381
intro 10382
refl 8
law 10384
intro 10385
mp 737 1042 10386
mp 746 1042 1042
* 734 1
+ 10389 8
= 10390 8
spec 750 1 1042
* 738 1
+ 10393 20
= 10394 0
= 10394 45
mul0 734
law 10397
refl 10390
law 10399
subst 10396 10389 1 10398 10400
subst 10395 3843 8 3844 10401
mp 10391 10392 10402
intro 10403
mp 752 10388 10404
intro 10405
intro 10406
mp 756 10387 10407
intro 10408
mp 759 10383 10409
intro 10410
intro 10411
intro 10412
intro 10413
intro 10414
intro 10415
gen 10416
gen 10417
gen 10418
gen 10419
gen 10420
gen 10421
gen 10422
gen 10423
gen 10424
intro 10425
* 760 8
+ 10427 280
+ 674 129
+ 10428 10429
= 10430 0
* 717 0
+ 10432 719
* 761 8
+ 10434 779
= 10435 0
+ 73 719
+ 150 779
+ 150 0
= 10438 10439
refl 10437
law 10441
subst 10440 719 8 1042 10442
+ 67 779
= 10435 10444
refl 10433
law 10446
subst 10445 717 20 1042 10447
subst 10436 10437 586 10443 10448
* 0 280
* 0 673
+ 10451 1165
+ 10450 10452
= 0 10435
+ 10450 10451
+ 10455 1165
* 8 673
* 8 760
+ 10457 10458
+ 10459 0
+ 10458 0
+ 10457 10461
= 10460 10462
* 20 760
+ 10464 8
+ 10465 0
+ 10464 11
= 10466 10467
all 10468
spec 26 10450 1042
spec 10469 10451 10470
spec 10463 1165 10471
+ 10455 719
+ 10459 779
= 10474 10460
= 4325 1096
spec 18 129 1042
spec 10476 114 10477
refl 10473
law 10479
subst 10475 719 1165 10478 10480
+ 0 779
= 10435 10482
= 10434 0
* 1202 0
* 1287 8
= 10486 0
+ 284 676
+ 674 10427
= 10489 0
+ 10450 676
+ 10457 10427
+ 10457 0
= 10492 10493
* 760 0
* 0 760
= 10495 10496
spec 69 673 1042
spec 10497 0 10498
refl 10491
law 10500
subst 10494 676 10451 10499 10501
+ 0 10427
= 10489 10503
= 676 10451
spec 69 280 1042
spec 10505 0 10506
refl 10488
law 10508
subst 10504 284 10450 10507 10509
subst 10490 10491 10455 10502 10510
* 1287 0
+ 676 10495
= 10512 10513
* 1120 0
+ 10495 62
= 10515 10516
all 10517
spec 83 280 1042
spec 10518 673 10519
spec 10514 0 10520
subst 10487 10488 10455 10511 10521
= 10434 67
= 5738 1103
spec 18 673 1042
spec 10524 280 10525
refl 10432
law 10527
subst 10523 717 1202 10526 10528
subst 10484 10485 10455 10522 10529
subst 10483 10432 10455 10530 10447
subst 10436 10473 10456 10481 10531
subst 10436 10456 10453 10472 10532
subst 10454 10433 10453 10533 10447
+ 10451 129
+ 10450 114
+ 10535 10536
+ 10458 280
+ 10457 129
+ 10538 10539
= 10540 0
+ 10450 1165
+ 10451 10542
+ 10458 10493
= 10544 10462
* 20 734
+ 10546 11
+ 10546 0
+ 8 10548
= 10547 10549
all 10550
spec 37 10451 1042
spec 10551 10450 10552
spec 10545 1165 10553
+ 129 10536
+ 10451 10555
+ 280 10539
+ 10458 10557
= 10558 10461
= 10557 0
+ 10450 719
+ 10457 779
= 10562 10493
refl 10561
law 10564
subst 10563 719 1165 10478 10565
+ 280 10493
+ 10457 4325
= 10567 10568
+ 673 11
+ 8 4996
= 10570 10571
all 10572
spec 37 129 1042
spec 10573 10450 10574
spec 10569 114 10575
subst 10560 10561 10542 10566 10576
refl 10556
law 10578
subst 10559 10555 10542 10577 10579
+ 10538 0
+ 10458 4325
= 10581 10582
+ 10546 8
+ 10584 0
= 10585 10547
all 10586
spec 26 10451 1042
spec 10587 129 10588
spec 10583 10536 10589
subst 10541 10556 10543 10580 10590
subst 10541 10543 10453 10554 10591
+ 10535 722
+ 10538 10429
= 10594 10581
+ 0 129
= 10429 10596
refl 722
law 10598
subst 10597 284 10450 10507 10599
refl 10593
law 10601
subst 10595 722 10536 10600 10602
+ 0 10429
= 10430 10604
= 10428 1096
refl 721
law 10607
subst 10606 676 10451 10499 10608
refl 723
law 10610
subst 10605 721 10535 10609 10611
subst 10431 10593 10537 10603 10612
subst 10431 10537 10453 10592 10613
subst 10431 10453 10433 10534 10614
subst 10431 10433 586 10449 10615
intro 10616
intro 10617
gen 10618
gen 10619
gen 10620
gen 10621
gen 10622
gen 10623
gen 10624
mp 733 10426 10625
intro 10626
+ 1414 8
= 0 10628
= 10628 0
spec 6 0 1042
= 10628 16
refl 711
law 10633
subst 10632 710 1 3810 10634
subst 10630 5 0 10631 10635
subst 10629 711 0 10636 10634
subst 545 0 711 10637 1042
intro 10638
gen 10639
gen 10640
gen 10641
mp 716 10627 10642
intro 10643
= 9 0
+ 0 54
spec 18 0 1042
spec 17 54 10647
+ 8 54
= 0 10649
= 10649 0
s 2
s 3849
= 10653 195
refl 10652
law 10655
subst 10654 2 0 3724 10656
addS 0 1
law 10658
subst 10651 10652 195 10657 10659
refl 10646
law 10661
subst 10650 10646 195 10660 10662
subst 10645 10646 218 10648 10663
gen 10664
mp 709 10644 10665
intro 10666
= 719 0
= 283 28
refl 1304
law 10670
subst 10669 20 0 1042 10671
= 719 1152
refl 339
law 10674
subst 10673 114 8 1042 10675
subst 10668 1304 11 10672 10676
intro 10677
intro 10678
gen 10679
gen 10680
gen 10681
gen 10682
mp 707 10667 10683
intro 10684
imp 206 86
spec 371 0 1042
spec 370 8 10687
mp 10686 10688 1042
mp 188 1042 10689
intro 10690
dne 10691
intro 10692
gen 10693
gen 10694
mp 700 10685 10695
intro 10696
imp 637 86
+ 114 674
+ 20 676
= 10699 10700
imp 10701 86
all 10702
imp 10703 86
imp 10704 86
all 10705
imp 10706 86
+ 129 10427
+ 20 10495
= 10708 10709
imp 10710 86
all 10711
imp 10712 86
imp 10713 86
all 10714
imp 10715 86
= 524 673
imp 10717 86
all 10718
imp 10719 86
= 10 673
imp 10721 86
all 10722
imp 10723 86
imp 10724 545
imp 10720 10725
imp 10716 10726
* 734 8
+ 114 10728
* 734 0
+ 20 10730
= 10729 10731
imp 10732 86
all 10733
imp 10734 86
imp 10735 86
all 10736
imp 10737 86
= 171 760
imp 10739 86
all 10740
imp 10741 86
= 10 760
imp 10743 86
all 10744
imp 10745 86
imp 10746 106
imp 10742 10747
imp 10738 10748
all 10749
spec 395 129 1042
spec 10750 8 10751
spec 10727 0 10752
= 675 10700
imp 10754 86
all 10755
imp 10756 86
imp 10757 86
all 10758
imp 10759 86
+ 280 676
= 10699 10761
imp 10762 86
all 10763
imp 10764 86
imp 10765 86
all 10766
imp 10767 86
+ 673 10495
= 10708 10769
imp 10770 86
all 10771
imp 10772 86
imp 10773 86
all 10774
imp 10775 86
+ 673 10427
= 10777 10709
imp 10778 86
all 10779
imp 10780 86
imp 10781 86
all 10782
imp 10783 86
imp 10784 10716
imp 10776 10785
+ 280 10728
+ 114 10730
= 10787 10788
imp 10789 86
all 10790
imp 10791 86
imp 10792 86
all 10793
imp 10794 86
= 10787 10731
imp 10796 86
all 10797
imp 10798 86
imp 10799 86
all 10800
imp 10801 86
imp 10738 10802
imp 10795 10803
all 10804
* 738 8
+ 129 10806
+ 114 747
= 10807 10808
imp 10809 86
all 10810
imp 10811 86
imp 10812 86
all 10813
imp 10814 86
+ 114 10806
= 10816 1062
imp 10817 86
all 10818
imp 10819 86
imp 10820 86
all 10821
imp 10822 86
= 10807 1062
imp 10824 86
all 10825
imp 10826 86
imp 10827 86
all 10828
imp 10829 86
imp 10823 10830
imp 10815 10831
all 10832
all 10833
spec 417 129 1042
spec 10834 8 10835
spec 10805 114 10836
spec 10786 0 10837
= 280 1
= 0 129
imp 10839 10840
= 218 673
imp 10842 86
all 10843
imp 10844 86
+ 676 8
= 10846 280
imp 10847 86
all 10848
imp 10849 86
imp 10850 86
imp 10724 10851
imp 10852 86
imp 10845 10853
imp 10854 86
imp 10841 10855
imp 10856 86
+ 20 10427
= 10858 10769
imp 10859 86
all 10860
imp 10861 86
imp 10862 86
all 10863
imp 10864 86
imp 10857 10865
= 0 280
imp 460 10867
= 586 673
imp 10869 86
all 10870
imp 10871 86
imp 10872 86
imp 369 10873
imp 10874 86
imp 492 10875
imp 10876 86
imp 10868 10877
imp 10878 86
+ 760 244
= 267 10880
imp 10881 86
all 10882
imp 10883 86
imp 10884 86
all 10885
imp 10886 86
imp 10879 10887
all 10888
spec 608 114 1042
spec 10889 129 10890
spec 10866 8 10891
mp 659 10892 1042
mp 10768 10838 10893
+ 129 674
= 10895 10700
imp 10896 86
all 10897
imp 10898 86
imp 10899 86
all 10900
imp 10901 86
+ 280 10495
= 10777 10903
imp 10904 86
all 10905
imp 10906 86
imp 10907 86
all 10908
imp 10909 86
+ 280 10427
= 10911 10709
imp 10912 86
all 10913
imp 10914 86
imp 10915 86
all 10916
imp 10917 86
imp 10918 10784
imp 10910 10919
+ 760 10728
= 10921 10788
imp 10922 86
all 10923
imp 10924 86
imp 10925 86
all 10926
imp 10927 86
= 10921 10731
imp 10929 86
all 10930
imp 10931 86
imp 10932 86
all 10933
imp 10934 86
imp 10738 10935
imp 10928 10936
all 10937
spec 10834 114 10835
spec 10938 20 10939
spec 10920 0 10940
mp 684 10941 1042
+ 20 674
= 10943 677
imp 10944 86
all 10945
imp 10946 86
imp 10947 86
all 10948
imp 10949 86
+ 114 10427
= 10951 10709
imp 10952 86
all 10953
imp 10954 86
imp 10955 86
all 10956
imp 10957 86
+ 114 10495
= 10858 10959
imp 10960 86
all 10961
imp 10962 86
imp 10963 86
all 10964
imp 10965 86
imp 10958 10966
+ 20 10728
= 10968 10788
imp 10969 86
all 10970
imp 10971 86
imp 10972 86
all 10973
imp 10974 86
imp 10738 10975
all 10976
spec 329 129 1042
spec 10977 0 10978
spec 10967 20 10979
imp 10839 557
= 10846 129
imp 10982 86
all 10983
imp 10984 86
imp 10985 86
imp 10724 10986
imp 10987 86
imp 10845 10988
imp 10989 86
imp 10981 10990
imp 10991 86
= 10858 10903
imp 10993 86
all 10994
imp 10995 86
imp 10996 86
all 10997
imp 10998 86
imp 10992 10999
imp 460 10840
= 586 280
imp 11002 86
all 11003
imp 11004 86
imp 11005 86
imp 369 11006
imp 11007 86
imp 492 11008
imp 11009 86
imp 11001 11010
imp 11011 86
+ 673 244
= 267 11013
imp 11014 86
all 11015
imp 11016 86
imp 11017 86
all 11018
imp 11019 86
imp 11012 11020
all 11021
spec 608 20 1042
spec 11022 129 11023
spec 11000 0 11024
mp 672 11025 1042
mp 10950 10980 11026
mp 10902 10942 11027
mp 10760 10894 11028
mp 10707 10753 11029
mp 656 1042 1042
intro 11031
intro 11032
mp 658 1042 11033
intro 11034
dne 11035
= 1 129
imp 11037 86
= 5 280
imp 11039 86
all 11040
imp 11041 86
imp 6206 86
imp 11043 222
imp 99 11044
spec 212 1 1042
spec 11045 129 11046
spec 99 129 1042
mp 11042 11047 11048
subst 193 1 129 1042 8996
mp 637 1042 11050
intro 11051
mp 11038 11049 11052
mp 643 11036 11053
mp 647 1042 1042
intro 11055
intro 11056
mp 654 11054 11057
intro 11058
dne 11059
mp 647 11030 11060
mp 669 1042 1042
intro 11062
intro 11063
mp 671 1042 11064
intro 11065
dne 11066
mp 643 11067 11053
mp 538 1042 1042
intro 11069
intro 11070
mp 667 11068 11071
intro 11072
dne 11073
mp 538 11061 11074
mp 106 1042 11075
intro 11076
mp 660 1042 1042
intro 11078
intro 11079
mp 671 1042 11080
intro 11081
dne 11082
mp 637 11083 1042
refl 0
law 11085
subst 774 0 20 11084 11086
+ 280 620
+ 129 51
= 11088 11089
imp 11090 86
all 11091
imp 11092 86
imp 11093 86
all 11094
imp 11095 86
= 114 20
imp 11096 11097
imp 11097 11096
imp 11099 86
imp 11098 11100
+ 673 620
= 11102 622
imp 11103 86
all 11104
imp 11105 86
imp 11106 86
all 11107
imp 11108 86
imp 11109 2769
imp 2769 11109
imp 11111 86
imp 11110 11112
imp 11113 86
spec 635 114 1042
spec 11114 20 11115
mp 11098 1042 1042
intro 11117
intro 11118
mp 11101 11116 11119
intro 11120
dne 11121
+ 673 72
+ 280 73
= 11123 11124
imp 11125 86
all 11126
imp 11127 86
imp 11128 86
all 11129
imp 11130 86
subst 11131 129 1 1042 1042
mp 11096 11122 11132
subst 2769 20 0 11087 11133
mp 639 1042 1042
intro 11135
intro 11136
mp 658 1042 11137
intro 11138
dne 11139
mp 637 11140 1042
subst 545 114 0 11134 11141
mp 106 1042 11142
intro 11143
mp 10698 11077 11144
intro 11145
dne 11146
intro 11147
mp 685 1042 11148
= 10699 677
imp 11150 86
all 11151
imp 11152 86
imp 11153 86
all 11154
imp 11155 86
+ 114 676
= 675 11157
imp 11158 86
all 11159
imp 11160 86
imp 11161 86
all 11162
imp 11163 86
+ 129 10495
= 10777 11165
imp 11166 86
all 11167
imp 11168 86
imp 11169 86
all 11170
imp 11171 86
imp 10716 10784
imp 11172 11173
spec 10938 8 10939
spec 11174 20 11175
= 10858 11165
imp 11177 86
all 11178
imp 11179 86
imp 11180 86
all 11181
imp 11182 86
imp 10716 11183
spec 10977 8 10978
spec 11184 114 11185
mp 10768 11186 10893
mp 11164 11176 11187
subst 584 8 0 1042 10385
subst 10999 0 8 11189 11026
mp 11156 11188 11190
intro 11191
mp 686 11149 11192
intro 11193
intro 11194
intro 11195
gen 11196
gen 11197
gen 11198
gen 11199
gen 11200
mp 696 10697 11201
intro 11202
+ 129 710
= 11204 0
= 621 0
= 621 115
refl 622
law 11208
subst 11207 51 1 3870 11209
subst 11206 4396 20 4398 11210
subst 11205 622 20 11211 1042
= 0 11204
= 11204 130
refl 621
law 11215
subst 11214 620 1 3821 11216
subst 11205 4251 114 4253 11217
subst 11213 621 114 11218 11216
subst 2769 621 20 11212 11219
mp 11097 1042 11220
intro 11221
gen 11222
mp 625 1042 11223
intro 11224
dne 11225
mp 40 1042 11226
intro 11227
gen 11228
mp 628 1042 11229
intro 11230
dne 11231
intro 11232
mp 630 1042 11233
+ 129 620
= 11235 622
imp 11236 86
all 11237
imp 11238 86
imp 11239 86
all 11240
imp 11241 86
+ 20 620
= 11243 622
imp 11244 86
all 11245
imp 11246 86
imp 11247 86
all 11248
imp 11249 86
spec 618 1 1042
spec 11250 8 11251
subst 11242 8 0 1042 11252
intro 11253
mp 631 11234 11254
intro 11255
gen 11256
gen 11257
mp 636 11203 11258
intro 11259
* 20 1
+ 8 11261
+ 8 73
= 11262 11263
imp 11264 86
all 11265
imp 11266 86
spec 615 1 1042
* 8 1
+ 0 11269
= 11270 11270
spec 11265 1 1042
refl 11270
law 11273
mp 11271 11272 11274
intro 11275
mp 11267 11268 11276
intro 11277
gen 11278
gen 11279
mp 619 11260 11280
intro 11281
imp 459 193
= 10439 129
imp 11284 86
imp 469 11285
imp 11286 86
imp 11287 86
all 11288
imp 11289 86
imp 465 11290
imp 11291 86
imp 11283 11292
imp 11293 86
imp 11294 86
all 11295
= 445 280
imp 11297 86
imp 390 11298
imp 11299 86
imp 11300 86
all 11301
imp 11302 86
imp 492 11303
imp 11304 86
imp 488 11305
imp 11306 86
imp 11307 86
all 11308
imp 11309 86
spec 500 20 1042
spec 11310 8 11311
+ 280 309
= 308 11313
imp 11314 86
all 11315
imp 11316 86
imp 11317 86
all 11318
imp 11319 86
spec 11318 0 1042
+ 114 11261
= 11263 11322
spec 600 1 1042
= 267 0
+ 150 20
= 11326 0
* 114 1
+ 129 11328
= 0 11329
= 11329 0
= 11329 130
mul0 20
law 11333
refl 11322
law 11335
subst 11332 11261 1 11334 11336
subst 11331 4251 114 4253 11337
subst 11330 11322 114 11338 11336
imp 459 638
+ 244 20
= 11341 129
imp 11342 86
all 11343
imp 11344 86
imp 11345 86
imp 386 11346
imp 11347 86
imp 465 11348
imp 11349 86
imp 11340 11350
imp 11351 86
= 114 1
imp 11353 460
= 218 129
imp 11355 86
all 11356
imp 11357 86
= 149 280
imp 11359 86
imp 538 11360
imp 11361 86
imp 11362 86
all 11363
imp 11364 86
imp 11358 11365
imp 11366 86
imp 11354 11367
imp 11368 86
imp 11353 10840
+ 309 8
= 11371 280
imp 11372 86
all 11373
imp 11374 86
imp 11375 86
imp 469 11376
imp 11377 86
imp 11358 11378
imp 11379 86
imp 11370 11380
imp 11381 86
imp 11382 11284
imp 11369 11383
imp 637 460
* 280 20
+ 11386 0
= 11387 673
imp 11388 86
imp 10724 11389
imp 11390 86
imp 11391 86
all 11392
imp 11393 86
imp 643 11394
imp 11395 86
imp 11385 11396
imp 11397 86
imp 637 10867
= 661 673
imp 11400 86
all 11401
imp 11402 86
imp 11403 86
imp 538 11404
imp 11405 86
imp 643 11406
imp 11407 86
imp 11399 11408
imp 11409 86
imp 11410 540
imp 11398 11411
all 11412
= 471 760
imp 11414 86
imp 469 11415
imp 11416 86
imp 11417 86
all 11418
imp 11419 86
imp 465 11420
imp 11421 86
imp 461 11422
imp 11423 86
= 0 673
imp 459 11425
= 559 760
imp 11427 86
all 11428
imp 11429 86
imp 11430 86
imp 390 11431
imp 11432 86
imp 465 11433
imp 11434 86
imp 11426 11435
imp 11436 86
= 445 673
imp 11437 11438
imp 11424 11439
all 11440
all 11441
spec 582 114 1042
spec 11442 20 11443
spec 11413 0 11444
spec 11384 8 11445
mp 11294 11446 1042
mp 11352 11447 1042
subst 11327 114 11322 11339 11448
* 0 20
+ 11450 8
= 0 11326
= 11326 45
* 0 114
= 244 11454
spec 69 20 1042
spec 11455 0 11456
refl 586
law 11458
subst 11453 73 11450 11457 11459
subst 11452 586 11451 11460 11459
+ 8 11450
= 28 45
spec 18 8 1042
spec 11463 11450 11464
= 267 28
refl 11263
law 11467
subst 11466 73 11450 11457 11468
subst 11325 11462 11451 11465 11469
subst 11325 11451 586 11461 11470
subst 11325 586 11322 11449 11471
mp 11323 11324 11472
intro 11473
mp 602 11321 11474
intro 11475
mp 11320 1042 11476
intro 11477
gen 11478
mp 11296 11312 11479
intro 11480
dne 11481
intro 11482
gen 11483
gen 11484
gen 11485
mp 609 11282 11486
intro 11487
imp 459 86
imp 11353 459
+ 529 0
= 11491 280
imp 11492 86
imp 538 11493
imp 11494 86
imp 11495 86
all 11496
imp 11497 86
imp 11358 11498
imp 11499 86
imp 11490 11500
imp 11501 86
imp 11382 475
imp 11502 11503
imp 11358 11504
imp 11410 543
imp 11398 11506
imp 643 11507
all 11508
imp 11438 86
imp 390 11510
imp 11511 86
imp 11437 11512
imp 11424 11513
imp 465 11514
all 11515
all 11516
spec 576 114 1042
spec 11517 20 11518
spec 11509 8 11519
spec 11505 0 11520
= 1 20
imp 11522 86
= 5 114
imp 11524 86
all 11525
imp 11526 86
spec 11045 20 11046
spec 99 20 1042
mp 11527 11528 11529
subst 193 1 20 1042 8996
mp 459 1042 11531
intro 11532
mp 11523 11530 11533
mp 465 11521 11534
mp 482 11535 1042
mp 570 11536 1042
mp 446 1042 1042
intro 11538
intro 11539
mp 448 11537 11540
intro 11541
dne 11542
mp 446 1042 11543
intro 11544
+ 470 8
= 11546 0
mp 558 1042 1042
intro 11548
intro 11549
mp 569 1042 11550
intro 11551
dne 11552
mp 459 11553 1042
= 11546 16
= 470 0
= 470 11450
refl 72
law 11558
subst 11557 20 1 1042 11559
subst 11556 620 1 3821 11560
refl 445
law 11562
subst 11555 72 1 11561 11563
subst 11547 5 0 10631 11564
subst 11547 0 114 11554 11565
mp 446 1042 11566
intro 11567
mp 11489 11545 11568
intro 11569
dne 11570
intro 11571
intro 11572
gen 11573
gen 11574
gen 11575
gen 11576
mp 583 11488 11577
intro 11578
mp 479 1042 1042
intro 11580
intro 11581
mp 481 1042 11582
intro 11583
dne 11584
mp 465 11585 1042
= 171 129
imp 11587 86
all 11588
imp 11589 86
= 11546 129
imp 11591 86
imp 11590 11592
imp 11593 86
+ 309 20
= 11595 280
imp 11596 86
all 11597
imp 11598 86
imp 11599 86
imp 11590 11600
imp 11601 86
imp 528 11597
imp 11603 86
* 280 129
+ 11605 0
= 11606 673
imp 11607 86
imp 10724 11608
imp 11609 86
= 8 20
imp 11611 86
imp 2763 11612
+ 529 8
= 11614 280
imp 11615 86
imp 647 11616
imp 11617 86
+ 11605 20
= 11619 673
imp 11620 86
imp 10720 11621
imp 11622 86
+ 281 0
= 11624 673
imp 11625 86
imp 10724 11626
imp 11627 86
imp 7659 546
imp 11629 86
imp 11628 11630
imp 11623 11631
= 503 760
imp 11633 86
all 11634
imp 11635 86
* 673 280
+ 11637 114
= 11638 760
imp 11639 86
imp 11636 11640
imp 11641 86
+ 674 0
= 11643 760
imp 11644 86
imp 10746 11645
imp 11646 86
imp 2763 86
imp 4220 11648
imp 11649 86
imp 11647 11650
imp 11642 11651
all 11652
= 524 734
imp 11654 86
all 11655
imp 11656 86
* 760 673
+ 11658 20
= 11659 734
imp 11660 86
imp 11657 11661
imp 11662 86
= 10 734
imp 11664 86
all 11665
imp 11666 86
+ 10427 0
= 11668 734
imp 11669 86
imp 11667 11670
imp 11671 86
imp 4226 546
imp 11673 86
imp 11672 11674
imp 11663 11675
all 11676
all 11677
= 524 738
imp 11679 86
all 11680
imp 11681 86
= 1088 738
imp 11683 86
imp 11682 11684
imp 11685 86
+ 10728 0
= 11687 738
imp 11688 86
imp 785 11689
imp 11690 86
imp 11691 548
imp 11686 11692
all 11693
all 11694
all 11695
= 530 762
imp 11697 86
imp 528 11698
imp 11699 86
= 539 762
imp 11701 86
imp 538 11702
imp 11703 86
imp 11704 548
imp 11700 11705
all 11706
all 11707
all 11708
all 11709
spec 555 280 1042
spec 11710 129 11711
spec 11696 114 11712
spec 11678 8 11713
spec 11653 0 11714
spec 11632 20 11715
mp 11618 11716 1042
mp 11604 11717 1042
mp 11611 1042 1042
intro 11719
intro 11720
mp 11613 11718 11721
intro 11722
dne 11723
subst 11610 8 20 11724 1042
intro 11725
mp 528 1042 1042
mp 11596 11727 1042
intro 11728
mp 11604 11726 11729
mp 534 1042 11730
intro 11731
gen 11732
mp 11598 1042 11733
intro 11734
dne 11735
intro 11736
mp 11599 1042 1042
intro 11738
intro 11739
mp 11601 1042 11740
intro 11741
dne 11742
mp 11599 11737 11743
intro 11744
mp 11590 1042 1042
intro 11746
intro 11747
mp 11601 1042 11748
intro 11749
dne 11750
mp 11590 11745 11751
intro 11752
= 8 129
imp 11353 11754
imp 11358 11602
imp 11756 86
imp 11755 11757
mp 11756 1042 1042
intro 11759
intro 11760
mp 11758 1042 11761
intro 11762
dne 11763
mp 11358 11764 1042
mp 11602 11753 11765
intro 11766
mp 472 1042 1042
intro 11768
intro 11769
mp 474 1042 11770
intro 11771
dne 11772
mp 472 11767 11773
intro 11774
mp 469 1042 1042
intro 11776
intro 11777
mp 474 1042 11778
intro 11779
dne 11780
mp 469 11775 11781
intro 11782
mp 475 11783 1042
mp 11594 1042 11784
intro 11785
gen 11786
mp 477 11586 11787
intro 11788
dne 11789
intro 11790
intro 11791
intro 11792
gen 11793
gen 11794
gen 11795
gen 11796
mp 577 11579 11797
intro 11798
= 280 195
imp 11800 86
all 11801
spec 419 129 1042
= 218 426
imp 11804 86
all 11805
imp 11806 86
= 218 502
imp 11808 86
all 11809
imp 11810 86
= 503 8
imp 11812 86
all 11813
imp 11814 86
imp 11815 222
imp 11811 11816
imp 110 222
imp 492 11818
all 11819
spec 127 54 1042
spec 11820 170 11821
spec 11817 129 11822
imp 99 424
spec 177 1 1042
spec 11824 20 11825
mp 11527 11826 11529
mp 11807 11823 11827
intro 11727
intro 11829
mp 533 1042 11830
intro 11831
dne 11832
mp 528 11828 11833
mp 643 11803 11834
= 129 20
imp 544 86
imp 11836 11837
imp 11838 86
= 503 9
imp 11840 86
all 11841
imp 11842 86
* 195 129
+ 11844 114
= 11845 673
imp 11846 86
imp 11843 11847
imp 11848 86
* 195 20
+ 11850 8
= 11851 673
imp 11852 86
imp 175 11853
imp 11854 86
= 115 280
imp 11856 86
all 11857
imp 11858 86
= 4325 114
imp 11860 86
all 11861
imp 11862 86
= 4996 8
imp 11864 86
all 11865
imp 11866 86
= 11 673
imp 11868 86
all 11869
imp 11870 86
imp 11871 4215
imp 11867 11872
spec 216 129 1042
spec 11873 20 11874
= 524 170
imp 11876 86
all 11877
imp 11878 86
* 9 114
+ 11880 20
= 11881 760
+ 61 129
= 11883 760
= 11 129
imp 11885 86
all 11886
imp 11887 86
imp 11884 11888
imp 11882 11889
imp 11879 11890
= 503 426
imp 11892 86
all 11893
imp 11894 86
* 170 8
+ 11896 114
= 11897 734
* 170 0
+ 11899 280
= 11900 734
imp 11901 206
imp 11898 11902
imp 11895 11903
all 11904
+ 504 0
= 11906 502
imp 11907 86
all 11908
imp 11909 86
* 426 8
+ 11911 129
= 11912 738
+ 431 20
= 11914 738
imp 11915 206
imp 11913 11916
imp 11910 11917
all 11918
all 11919
= 510 762
= 513 762
imp 11922 206
imp 11921 11923
imp 508 11924
all 11925
all 11926
all 11927
= 510 839
= 513 839
imp 11930 206
imp 11929 11931
imp 508 11932
all 11933
all 11934
all 11935
all 11936
spec 522 673 1042
spec 11937 0 11938
spec 11928 8 11939
spec 11920 114 11940
spec 11905 20 11941
spec 11891 129 11942
mp 175 11943 1042
mp 11852 11944 1042
mp 11846 11945 1042
mp 11863 11875 11946
= 11906 170
imp 11948 86
all 11949
imp 11950 86
* 9 280
+ 11952 129
= 11953 760
+ 61 20
= 11955 760
imp 11956 11871
imp 11954 11957
imp 11951 11958
s 673
+ 11960 0
= 11961 426
imp 11962 86
all 11963
imp 11964 86
+ 11896 280
= 11966 734
+ 11899 114
= 11968 734
imp 11969 206
imp 11967 11970
imp 11965 11971
all 11972
s 760
+ 11974 0
= 11975 502
imp 11976 86
all 11977
imp 11978 86
+ 11911 673
= 11980 738
imp 11981 11916
imp 11979 11982
all 11983
all 11984
spec 11928 114 11939
spec 11985 8 11986
spec 11973 129 11987
spec 11959 20 11988
mp 11843 11989 1042
mp 11846 11990 1042
mp 11852 11991 1042
mp 11859 11947 11992
mp 11836 1042 11993
+ 11844 8
= 11845 11995
= 10596 45
imp 11997 11836
= 1096 16
imp 11999 4220
all 12000
spec 49 114 1042
spec 12001 8 12002
spec 11998 11844 12003
= 11953 0
= 11881 11955
refl 129
law 12007
subst 10867 129 20 11993 12008
refl 11851
law 12010
subst 12006 20 129 12009 12011
= 0 11881
subst 12013 11851 673 1042 12011
subst 4838 11851 11995 12012 12014
subst 12005 673 11995 12015 1042
mp 11996 12004 12016
mp 544 11994 12017
intro 12018
intro 12019
mp 11852 1042 1042
intro 12021
intro 12022
mp 11854 1042 12023
intro 12024
dne 12025
mp 11852 12020 12026
intro 12027
mp 175 1042 1042
intro 12029
intro 12030
mp 11854 1042 12031
intro 12032
dne 12033
mp 175 12028 12034
intro 12035
= 524 8
imp 12037 86
all 12038
imp 12039 86
+ 11454 20
= 12041 760
imp 12042 86
imp 12040 12043
imp 12044 86
subst 12045 280 195 1042 1042
mp 11855 12036 12046
intro 12047
mp 11846 1042 1042
intro 12049
intro 12050
mp 11848 1042 12051
intro 12052
dne 12053
mp 11846 12048 12054
intro 12055
mp 11843 1042 1042
intro 12057
intro 12058
mp 11848 1042 12059
intro 12060
dne 12061
mp 11843 12056 12062
intro 12063
= 11906 8
imp 12065 86
all 12066
imp 12067 86
+ 10450 129
= 12069 760
imp 12070 86
imp 12068 12071
imp 12072 86
subst 12073 280 195 1042 1042
mp 11849 12064 12074
mp 11839 1042 12075
intro 12076
gen 12077
mp 11802 11835 12078
intro 12079
dne 12080
intro 12081
intro 12082
gen 12083
gen 12084
gen 12085
gen 12086
gen 12087
gen 12088
mp 556 11799 12089
intro 12090
* 504 20
+ 12092 129
s 12093
+ 12094 0
= 12095 12093
imp 12096 86
all 12097
imp 12098 86
spec 183 510 1042
* 504 8
+ 12101 114
+ 12102 0
= 12103 12093
imp 12104 86
all 12105
imp 12106 86
= 12095 12102
imp 12108 86
all 12109
imp 12110 86
* 11960 114
+ 12112 280
s 12113
+ 12114 0
* 11960 20
+ 12116 129
= 12115 12117
imp 12118 86
all 12119
imp 12120 86
+ 12117 0
= 12122 8
imp 12123 86
all 12124
imp 12125 86
= 12115 8
imp 12127 86
all 12128
imp 12129 86
imp 12126 12130
imp 12121 12131
* 11974 129
+ 12133 673
s 12134
+ 12135 0
= 12136 20
imp 12137 86
all 12138
imp 12139 86
= 12136 8
imp 12141 86
all 12142
imp 12143 86
imp 110 12144
imp 12140 12145
all 12146
s 510
spec 127 12148 1042
spec 12147 513 12149
spec 12132 510 12150
+ 12092 504
+ 12152 0
= 12153 12102
imp 12154 86
all 12155
imp 12156 86
= 12095 12152
imp 12158 86
all 12159
imp 12160 86
+ 12112 11960
= 12115 12162
imp 12163 86
all 12164
imp 12165 86
+ 12162 0
= 12167 8
imp 12168 86
all 12169
imp 12170 86
imp 12171 12130
imp 12166 12172
+ 509 502
spec 12147 12174 12149
spec 12173 513 12175
+ 12092 502
+ 12177 0
= 12178 12152
imp 12179 86
all 12180
imp 12181 86
= 12095 12177
imp 12183 86
all 12184
imp 12185 86
+ 12112 504
= 12115 12187
imp 12188 86
all 12189
imp 12190 86
+ 12187 0
= 12192 8
imp 12193 86
all 12194
imp 12195 86
imp 12196 12130
imp 12191 12197
+ 509 426
spec 12147 12199 12149
spec 12198 12174 12200
= 12148 12199
= 12094 0
imp 12203 12130
spec 112 12148 1042
spec 12204 12199 12205
= 0 12177
addS 509 114
law 12208
refl 12199
law 12210
subst 12207 12199 12148 12209 12211
mp 12202 12206 12212
mp 12186 12201 12213
+ 12092 0
= 12215 12092
imp 12216 86
all 12217
imp 12218 86
+ 12112 0
= 12220 12112
imp 12221 86
all 12222
imp 12223 86
+ 12112 8
= 12192 12225
imp 12226 86
all 12227
imp 12228 86
imp 12068 12229
imp 12224 12230
+ 12133 0
= 12232 12133
imp 12233 86
all 12234
imp 12235 86
+ 12133 20
+ 12237 0
+ 12133 8
= 12238 12239
imp 12240 86
all 12241
imp 12242 86
imp 110 12243
imp 12236 12244
all 12245
s 734
* 12247 280
+ 12248 0
= 12249 114
imp 12250 86
all 12251
imp 12252 86
+ 12248 20
+ 12254 0
= 12255 137
imp 12256 86
all 12257
imp 12258 86
imp 110 12259
imp 12253 12260
all 12261
all 12262
spec 146 509 1042
spec 12263 509 12264
spec 12246 426 12265
spec 12231 502 12266
spec 94 509 1042
mp 12219 12267 12268
mp 508 12269 1042
mp 12182 12214 12270
mp 12161 12176 12271
+ 12101 0
= 12273 12102
imp 12274 86
all 12275
imp 12276 86
= 12153 12101
imp 12278 86
all 12279
imp 12280 86
= 12167 12116
imp 12282 86
all 12283
imp 12284 86
+ 12116 0
= 12286 8
imp 12287 86
all 12288
imp 12289 86
imp 12290 12171
imp 12285 12291
+ 12133 11974
+ 12293 0
= 12294 20
imp 12295 86
all 12296
imp 12297 86
= 12294 8
imp 12299 86
all 12300
imp 12301 86
imp 110 12302
imp 12298 12303
all 12304
spec 127 12174 1042
spec 12305 512 12306
spec 12292 513 12307
* 504 170
+ 12309 0
= 12310 12101
imp 12311 86
all 12312
imp 12313 86
= 12153 12309
imp 12315 86
all 12316
imp 12317 86
* 11960 426
= 12167 12319
imp 12320 86
all 12321
imp 12322 86
+ 12319 0
= 12324 8
imp 12325 86
all 12326
imp 12327 86
imp 12328 12171
imp 12323 12329
* 502 9
spec 12305 12331 12306
spec 12330 512 12332
= 12174 12331
= 12152 0
imp 12335 12171
spec 112 12174 1042
spec 12336 12331 12337
= 0 12309
mulS 502 8
law 12340
refl 12331
law 12342
subst 12339 12331 12174 12341 12343
mp 12334 12338 12344
mp 12318 12333 12345
= 11906 504
imp 12347 86
all 12348
imp 12349 86
= 11961 11960
imp 12351 86
all 12352
imp 12353 86
* 11960 8
= 12324 12355
imp 12356 86
all 12357
imp 12358 86
imp 12040 12359
imp 12354 12360
= 11975 11974
imp 12362 86
all 12363
imp 12364 86
* 11974 20
+ 12366 0
* 11974 8
= 12367 12368
imp 12369 86
all 12370
imp 12371 86
imp 110 12372
imp 12365 12373
all 12374
+ 12247 0
= 12376 114
imp 12377 86
all 12378
imp 12379 86
* 12247 20
+ 12381 0
= 12382 150
imp 12383 86
all 12384
imp 12385 86
imp 110 12386
imp 12380 12387
all 12388
all 12389
spec 159 502 1042
spec 12390 502 12391
spec 12375 9 12392
spec 12361 0 12393
spec 94 502 1042
mp 12350 12394 12395
mp 188 12396 1042
mp 12314 12346 12397
mp 12281 12308 12398
= 513 513
spec 12275 20 1042
refl 513
law 12402
mp 12400 12401 12403
intro 12404
mp 12277 12399 12405
mp 12157 12272 12406
mp 12111 12151 12407
= 513 510
= 12102 0
imp 12410 12126
spec 112 513 1042
spec 12411 510 12412
= 0 12093
refl 510
law 12415
subst 12414 510 280 1042 12416
subst 12410 280 510 12417 1042
mp 12409 12413 12418
mp 12107 12408 12419
mp 12099 12100 12420
intro 12421
mp 188 12422 10689
intro 12423
dne 12424
intro 12425
intro 12426
intro 12427
gen 12428
gen 12429
gen 12430
gen 12431
gen 12432
gen 12433
mp 523 12091 12434
intro 12435
= 445 129
imp 12437 86
imp 390 12438
imp 12439 86
imp 12440 86
all 12441
imp 12442 86
imp 12443 86
all 12444
imp 12445 86
imp 222 12446
spec 457 8 1042
spec 12447 0 12448
spec 11045 0 11046
spec 99 0 1042
mp 99 12450 12451
subst 193 1 0 1042 8996
mp 193 1042 12453
intro 12454
mp 11043 12452 12455
mp 222 12449 12456
imp 11296 86
imp 11353 193
imp 543 86
all 12460
imp 12461 86
imp 11358 12462
imp 12463 86
imp 12459 12464
imp 12465 86
imp 12466 86
all 12467
imp 12468 86
spec 12467 8 1042
imp 475 11502
imp 543 11398
all 12472
imp 11512 11424
all 12474
all 12475
spec 486 114 1042
spec 12476 20 12477
spec 12473 8 12478
spec 12471 0 12479
mp 449 12480 1042
mp 482 12470 12481
intro 12482
mp 12469 1042 12483
intro 12484
gen 12485
mp 451 1042 12486
intro 12487
dne 12488
mp 12458 1042 12489
intro 12490
gen 12491
mp 454 12457 12492
intro 12493
dne 12494
mp 499 1042 12495
intro 12496
imp 193 8990
+ 11269 0
= 12499 20
imp 12500 86
imp 369 12501
imp 12502 86
imp 12503 86
all 12504
imp 12505 86
imp 222 12506
imp 12507 86
imp 12498 12508
imp 12509 86
spec 497 1 1042
intro 8996
mp 12498 1042 12512
imp 222 11043
spec 191 1 1042
spec 12514 0 12515
mp 222 12516 1042
subst 774 0 1 1042 11086
mp 6206 12517 12518
intro 12519
dne 12520
intro 12521
mp 12507 12513 12522
intro 12523
mp 12510 12511 12524
intro 12525
mp 499 1042 12526
intro 12527
mp 194 12497 12528
intro 12529
dne 12530
gen 12531
gen 12532
mp 501 12436 12533
intro 12534
spec 12514 20 12515
= 218 170
imp 12537 86
all 12538
imp 12539 86
imp 188 222
imp 12540 12541
spec 11820 195 11821
spec 12542 20 12543
spec 11824 0 11825
mp 99 12545 12451
mp 424 12544 12546
mp 390 1042 1042
intro 12548
intro 12549
mp 448 1042 12550
intro 12551
dne 12552
mp 390 12547 12553
mp 465 12536 12554
refl 20
law 12556
subst 557 20 1 1042 12557
mp 11522 12555 12558
intro 12559
dne 12560
intro 12561
mp 461 1042 12562
spec 476 0 1042
mp 449 12564 1042
intro 12565
intro 12566
mp 479 12563 12567
intro 12568
intro 12569
gen 12570
gen 12571
gen 12572
gen 12573
mp 487 12535 12574
intro 12575
spec 419 0 1042
mp 222 12577 1042
imp 11290 86
all 12579
imp 12580 86
imp 11303 86
all 12582
imp 12583 86
subst 584 8 195 1042 10385
= 10 170
imp 12586 86
all 12587
imp 12588 86
+ 11899 8
= 12590 129
imp 12591 86
all 12592
imp 12593 86
imp 12594 86
imp 12589 12595
imp 12596 86
imp 12597 86
all 12598
spec 443 0 1042
spec 442 20 12600
= 10 502
imp 12602 86
all 12603
imp 12604 86
+ 11911 0
= 12606 280
imp 12607 86
imp 12605 12608
imp 12609 86
imp 12610 86
all 12611
imp 12612 86
imp 12613 86
all 12614
imp 12615 86
= 10 504
imp 12617 86
all 12618
imp 12619 86
+ 509 0
= 12621 673
imp 12622 86
imp 12620 12623
imp 12624 86
imp 12625 86
all 12626
imp 12627 86
imp 12628 86
all 12629
imp 12630 86
spec 12629 0 1042
= 171 426
imp 12633 86
all 12634
imp 12635 86
imp 12636 12592
imp 12637 86
spec 12611 8 1042
mp 12636 1042 1042
mp 12591 12640 1042
intro 12641
mp 12638 12639 12642
intro 12643
mp 12613 12632 12644
intro 12645
mp 12631 1042 12646
intro 12647
gen 12648
mp 12593 1042 12649
intro 12650
dne 12651
intro 12652
mp 12594 1042 1042
intro 12654
intro 12655
mp 12596 1042 12656
intro 12657
dne 12658
mp 12594 12653 12659
intro 12660
mp 12589 1042 1042
intro 12662
intro 12663
mp 12596 1042 12664
intro 12665
dne 12666
mp 12589 12661 12667
intro 12668
mp 12597 12669 1042
mp 12616 1042 12670
intro 12671
gen 12672
mp 12599 12601 12673
intro 12674
dne 12675
subst 12584 195 8 12585 12676
mp 12581 1042 12677
intro 12678
gen 12679
mp 198 12578 12680
intro 12681
dne 12682
intro 12683
gen 12684
gen 12685
mp 458 12576 12686
intro 12687
= 432 170
imp 12689 86
all 12690
imp 12691 86
imp 12692 86
imp 430 12693
imp 12694 86
imp 12695 86
all 12696
imp 12697 86
imp 442 12698
all 12699
= 12590 1
imp 12701 86
all 12702
imp 12703 86
imp 12704 86
imp 12589 12705
imp 12706 86
imp 12707 86
all 12708
imp 12709 86
ind 442
+ 61 1
= 12712 1
imp 12713 86
all 12714
imp 12715 86
imp 12716 86
imp 424 12717
imp 12718 86
spec 12708 1 1042
spec 424 0 1042
mp 424 1042 12721
* 195 1
+ 12723 1
= 12724 1
spec 12714 1 1042
* 9 1
+ 12727 1
= 12728 0
mul0 195
law 12730
add0 12723
law 12732
subst 12729 12723 1 12731 12733
mp 12725 12726 12734
intro 12735
mp 12716 12722 12736
intro 12737
mp 12719 12720 12738
intro 12739
mp 12710 12711 12740
+ 512 8
= 12742 426
imp 12743 86
all 12744
imp 12745 86
imp 12746 86
imp 12605 12747
imp 12748 86
imp 12749 86
all 12750
imp 12751 86
mp 436 1042 1042
intro 12753
intro 12754
mp 438 1042 12755
intro 12756
dne 12757
* 504 0
+ 12759 8
= 12760 502
imp 12761 86
all 12762
imp 12763 86
imp 12764 86
imp 12620 12765
imp 12766 86
imp 12767 86
all 12768
imp 12769 86
= 9 426
imp 12771 86
s 170
+ 12773 0
= 12774 502
imp 12775 86
all 12776
imp 12777 86
+ 512 170
= 12779 426
imp 12780 86
all 12781
imp 12782 86
imp 12783 86
imp 12778 12784
imp 12785 86
spec 12768 9 1042
= 171 502
imp 12788 86
all 12789
imp 12790 86
= 170 0
imp 12792 86
s 426
+ 12794 0
= 12795 8
imp 12796 86
all 12797
imp 12798 86
imp 12793 12799
imp 12040 12800
spec 212 9 1042
spec 12801 426 12802
mp 12791 12803 1042
mp 12772 12804 1042
mp 12778 1042 12805
+ 431 9
= 12807 170
spec 12781 0 1042
+ 509 170
= 12810 0
s 432
+ 509 20
s 12813
= 12814 195
refl 12812
law 12816
subst 12815 432 20 1042 12817
addS 431 8
law 12819
subst 12811 12812 170 12818 12820
mp 12808 12809 12821
intro 12822
mp 12783 12806 12823
intro 12824
mp 12786 12787 12825
intro 12826
mp 12770 1042 12827
intro 12828
+ 512 1
= 12830 426
imp 12831 86
all 12832
imp 12833 86
imp 12834 86
imp 11811 12835
imp 12836 86
spec 12768 1 1042
spec 424 114 1042
mp 11811 1042 12839
* 426 195
+ 12841 1
= 12842 170
spec 12832 195 1042
+ 12331 1
= 12845 0
+ 431 426
= 12174 0
+ 67 0
+ 67 170
= 12849 12850
= 0 502
= 0 170
refl 9
law 12854
subst 12853 9 426 1042 12855
refl 426
law 12857
subst 12852 426 9 12856 12858
+ 61 9
refl 12860
law 12861
subst 12851 9 426 12859 12862
subst 12848 12807 170 12821 12863
mulS 426 0
law 12865
add0 12841
law 12867
subst 12846 12841 12847 12866 12868
subst 12846 12847 170 12864 12869
mp 12843 12844 12870
intro 12871
mp 12834 12840 12872
intro 12873
mp 12837 12838 12874
intro 12875
mp 12770 1042 12876
intro 12877
mp 12772 12829 12878
intro 12879
dne 12880
mp 12770 1042 12881
intro 12882
gen 12883
mp 435 12758 12884
intro 12885
dne 12886
intro 12887
mp 430 1042 1042
intro 12889
intro 12890
mp 438 1042 12891
intro 12892
dne 12893
mp 430 12888 12894
mp 12752 1042 12895
intro 12896
gen 12897
mp 441 1042 12898
intro 12899
dne 12900
intro 12901
gen 12902
mp 12700 12741 12903
gen 12904
mp 444 12688 12905
intro 12906
gen 12546
mp 425 12907 12908
intro 12909
spec 200 0 1042
mp 194 12911 12520
intro 12912
gen 12913
mp 420 12910 12914
intro 12915
= 10911 11165
imp 12917 86
all 12918
imp 12919 86
imp 12920 86
all 12921
+ 280 10730
= 10921 12923
imp 12924 86
all 12925
imp 12926 86
imp 12927 86
all 12928
imp 12929 86
+ 734 10806
+ 673 747
= 12931 12932
imp 12933 86
all 12934
imp 12935 86
imp 12936 86
all 12937
imp 12938 86
* 734 135
+ 760 12940
= 12941 12923
imp 12942 86
all 12943
imp 12944 86
spec 12937 137 1042
* 760 137
+ 673 12947
* 760 28
+ 129 12949
= 12948 12950
spec 12943 28 1042
= 12941 0
* 760 114
+ 673 12954
+ 12955 10427
* 734 129
+ 760 12957
* 734 20
+ 12958 12959
= 12960 0
* 760 20
+ 280 12962
+ 12963 10427
+ 673 1056
+ 12965 12959
= 12966 0
+ 10911 12962
+ 673 12959
+ 12969 1056
= 12970 0
+ 11165 12962
+ 10787 1056
= 12973 0
+ 10464 129
+ 10496 12975
* 734 137
+ 280 12977
= 0 12978
= 12978 0
+ 10496 10464
+ 129 12981
* 8 734
* 114 734
+ 12983 12984
+ 280 12985
= 12986 0
+ 129 10464
+ 10496 12988
+ 280 12984
+ 12983 12990
+ 12983 0
= 12991 12992
spec 10476 10464 10477
refl 12989
law 12995
subst 12993 12988 12975 12994 12996
+ 280 12992
+ 12983 4325
= 12998 12999
spec 10573 10496 10574
spec 13000 10464 13001
subst 12987 12989 12976 12997 13002
= 12978 4325
= 12977 0
* 760 45
* 734 373
= 13007 0
+ 10495 12962
+ 10728 1056
= 13010 0
+ 10496 12962
+ 12983 1056
= 13013 12992
* 0 734
= 10730 13015
spec 69 760 1042
spec 13016 20 13017
refl 13012
law 13019
subst 13014 12962 10464 13018 13020
+ 0 1056
= 13010 13022
spec 13016 0 13017
refl 13009
law 13025
subst 13023 10495 10496 13024 13026
subst 13011 13012 12981 13021 13027
* 734 11
+ 10728 10730
= 13029 13030
* 738 11
+ 10806 747
= 13032 13033
all 13034
spec 77 760 1042
spec 13035 0 13036
spec 13031 20 13037
subst 13008 13009 12981 13028 13038
= 12977 10730
= 115 1152
spec 18 20 1042
spec 13041 0 13042
refl 12949
law 13044
subst 13040 28 45 13043 13045
subst 13005 13006 12981 13039 13046
refl 12950
law 13048
subst 13004 12949 12981 13047 13049
subst 12980 12982 12976 13003 13050
subst 12979 12950 12976 13051 13049
+ 10496 129
+ 13053 10464
+ 12983 280
+ 13055 12984
= 13056 0
+ 13055 0
= 13058 12999
* 20 738
+ 13060 8
+ 13061 0
+ 13060 11
= 13062 13063
all 13064
spec 26 10496 1042
spec 13065 129 13066
spec 13059 10464 13067
subst 13057 12989 12976 12997 13068
+ 13053 12962
+ 13055 1056
= 13071 13058
refl 13070
law 13073
subst 13072 12962 10464 13018 13074
= 12973 13022
= 10787 0
+ 129 10496
spec 10476 10496 10477
= 10787 4325
refl 11165
law 13081
subst 13080 10495 10496 13024 13082
subst 13077 13078 13053 13079 13083
refl 12972
law 13085
subst 13076 11165 13053 13084 13086
subst 12974 13070 13054 13075 13087
subst 12974 13054 12976 13069 13088
subst 12974 12976 12950 13052 13089
= 12970 13022
refl 12968
law 13092
subst 13091 10911 11165 1042 13093
subst 12971 12972 12950 13090 13094
+ 10464 280
+ 10458 13096
= 0 12970
+ 10538 10464
+ 10546 673
+ 13100 12984
= 13101 0
+ 280 10464
+ 10458 13103
+ 673 12984
+ 10546 13105
= 13106 10548
+ 0 673
= 4996 13108
spec 18 280 1042
spec 13109 10464 13110
refl 13104
law 13112
subst 13107 13103 13096 13111 13113
+ 13100 0
+ 10546 4996
= 13115 13116
* 114 738
+ 13118 8
+ 13119 0
+ 13118 11
= 13120 13121
all 13122
spec 26 10458 1042
spec 13123 280 13124
spec 13117 10464 13125
subst 13102 13104 13097 13114 13126
+ 10538 12962
+ 13100 1056
= 13129 13115
refl 13128
law 13131
subst 13130 12962 10464 13018 13132
= 12969 0
+ 280 10458
spec 13109 10458 13110
= 12969 4996
spec 13016 8 13017
refl 10911
law 13139
subst 13137 10427 10458 13138 13140
subst 13134 13135 10538 13136 13141
subst 13091 10911 10538 13142 13093
subst 12971 13128 13099 13133 13143
subst 12971 13099 13097 13127 13144
subst 13098 12968 13097 13145 13093
+ 13096 10458
+ 12984 673
+ 13148 10546
= 13149 0
+ 10464 10538
+ 12984 10548
+ 12984 0
+ 10546 13153
= 13152 13154
* 129 738
+ 13156 11
+ 13156 0
+ 8 13158
= 13157 13159
all 13160
spec 37 10464 1042
spec 13161 10458 13162
spec 13155 280 13163
+ 10464 13135
+ 673 10546
+ 12984 13166
= 13167 13153
refl 13165
law 13169
subst 13168 13135 10538 13136 13170
+ 13148 0
+ 12984 4996
= 13172 13173
+ 13156 8
+ 13175 0
= 13176 13157
all 13177
spec 26 10464 1042
spec 13178 280 13179
spec 13174 10458 13180
subst 13150 13165 13151 13171 13181
subst 13150 13151 13097 13164 13182
+ 13096 10427
+ 13148 12959
= 13185 13172
refl 13184
law 13187
subst 13186 10427 10458 13138 13188
+ 0 12959
= 12966 13190
= 12965 0
= 12965 4996
refl 12963
law 13194
subst 13193 12962 10464 13018 13195
subst 13192 13103 13096 13111 13196
refl 12964
law 13198
subst 13191 12963 13096 13197 13199
subst 12967 13184 13147 13189 13200
subst 12967 13147 13097 13183 13201
subst 12967 13097 12968 13146 13202
subst 12967 12968 12950 13095 13203
= 12960 13190
refl 12956
law 13206
subst 13205 12955 12963 1042 13207
subst 12961 12964 12950 13204 13208
* 114 760
+ 13210 673
+ 10458 13211
= 0 12960
+ 13211 10458
* 129 734
+ 13215 760
+ 13216 10546
= 13217 0
+ 10458 673
+ 13210 13219
+ 13215 10548
+ 13215 0
+ 10546 13222
= 13221 13223
* 280 738
+ 13225 11
+ 13225 0
+ 8 13227
= 13226 13228
all 13229
spec 37 13210 1042
spec 13230 10458 13231
spec 13224 673 13232
+ 673 10458
+ 13210 13234
+ 760 10546
+ 13215 13236
= 13237 13222
spec 10524 10458 10525
refl 13235
law 13240
subst 13238 13234 13219 13239 13241
+ 13216 0
+ 13215 5738
= 13243 13244
+ 13225 8
+ 13246 0
= 13247 13226
all 13248
spec 26 13210 1042
spec 13249 673 13250
spec 13245 10458 13251
subst 13218 13235 13220 13242 13252
subst 13218 13220 13212 13233 13253
+ 13211 10427
+ 13216 12959
= 13256 13243
refl 13255
law 13258
subst 13257 10427 10458 13138 13259
= 12958 0
+ 673 13210
spec 10524 13210 10525
= 12958 5738
spec 13016 114 13017
refl 12955
law 13266
subst 13264 12954 13210 13265 13267
subst 13261 13262 13211 13263 13268
subst 13205 12955 13211 13269 13207
subst 12961 13255 13214 13260 13270
subst 12961 13214 13212 13254 13271
subst 13213 12956 13212 13272 13207
+ 10458 13210
+ 673 13274
+ 10546 13215
+ 760 13276
= 13277 0
+ 10458 13262
+ 760 13215
+ 10546 13280
= 13281 10548
refl 13279
law 13283
subst 13282 13262 13211 13263 13284
+ 760 10548
+ 10546 5738
= 13286 13287
+ 734 11
+ 734 0
+ 8 13290
= 13289 13291
all 13292
spec 37 673 1042
spec 13293 10458 13294
spec 13288 13210 13295
subst 13278 13279 13212 13285 13296
= 12941 5738
= 12940 0
* 760 373
* 734 279
= 13301 0
+ 10427 12954
+ 12959 12957
= 13304 0
+ 10458 12954
+ 10546 12957
= 13307 10548
refl 13306
law 13309
subst 13308 12954 13210 13265 13310
+ 0 12957
= 13304 13312
refl 13303
law 13314
subst 13313 10427 10458 13138 13315
subst 13305 13306 13274 13311 13316
* 734 28
+ 12959 10730
= 13318 13319
spec 13035 8 13036
spec 13320 114 13321
subst 13302 13303 13274 13317 13322
= 12940 10730
= 130 10596
spec 18 114 1042
spec 13325 8 13326
refl 12947
law 13328
subst 13324 137 373 13327 13329
subst 13299 13300 13274 13323 13330
refl 12948
law 13332
subst 13298 12947 13274 13331 13333
subst 12953 13275 13212 13297 13334
subst 12953 13212 12956 13273 13335
subst 12953 12956 12950 13209 13336
mp 12951 12952 13337
intro 13338
mp 12945 12946 13339
intro 13340
mp 12939 1042 13341
intro 13342
gen 13343
mp 12919 1042 13344
intro 13345
dne 13346
mp 12930 1042 13347
intro 13348
gen 13349
mp 12922 1042 13350
intro 13351
dne 13352
mp 11172 1042 13353
intro 13354
gen 13355
mp 297 1042 13356
intro 13357
dne 13358
mp 11164 1042 13359
intro 13360
gen 13361
mp 300 1042 13362
intro 13363
dne 13364
intro 13365
intro 13366
gen 13367
gen 13368
gen 13369
gen 13370
mp 418 12916 13371
intro 13372
= 11 114
imp 13374 86
all 13375
imp 13376 86
imp 13377 545
imp 123 13378
spec 216 8 1042
spec 13379 0 13380
= 524 1290
imp 13382 86
all 13383
imp 13384 86
imp 13385 123
imp 412 13386
+ 8 280
= 171 13388
imp 13389 86
all 13390
imp 13391 86
imp 13392 110
imp 10707 13393
all 13394
spec 381 20 1042
spec 13395 8 13396
spec 13387 0 13397
mp 317 13398 1042
= 115 373
imp 13400 86
all 13401
imp 13402 86
= 524 129
imp 13404 86
all 13405
imp 13406 86
imp 9143 12040
imp 13407 13408
= 503 20
imp 13410 86
all 13411
imp 13412 86
imp 110 11815
imp 13413 13414
all 13415
spec 127 9 1042
spec 13416 20 13417
spec 13409 45 13418
mp 386 13419 1042
spec 13401 0 1042
mp 11463 13421 13043
intro 13422
mp 13403 13420 13423
mp 377 13399 13424
mp 110 13381 13425
= 10 283
imp 13427 86
all 13428
imp 13429 86
= 171 1290
imp 13431 86
all 13432
imp 13433 86
imp 13434 110
imp 405 13435
spec 13395 0 13396
spec 13436 8 13437
+ 20 281
+ 129 284
= 13439 13440
imp 13441 86
all 13442
imp 13443 86
imp 13444 86
all 13445
imp 13446 86
imp 412 13447
= 10943 11157
imp 13449 86
all 13450
imp 13451 86
imp 13452 86
all 13453
imp 13454 86
imp 10707 13455
all 13456
spec 329 20 1042
spec 13457 8 13458
spec 13448 0 13459
mp 317 13460 1042
mp 326 13438 13461
= 115 283
imp 13463 86
all 13464
imp 13465 86
imp 9143 188
imp 11590 13467
= 524 20
imp 13469 86
all 13470
imp 13471 86
imp 110 12040
imp 13472 13473
all 13474
spec 127 195 1042
spec 13475 20 13476
spec 13468 1304 13477
mp 390 13478 1042
= 21 1304
spec 13464 8 1042
spec 13041 8 13042
mp 13480 13481 13482
intro 13483
mp 13466 13479 13484
mp 13430 13462 13485
mp 206 13426 13486
intro 13487
intro 13488
intro 13489
gen 13490
gen 13491
gen 13492
mp 396 13373 13493
intro 13494
= 171 20
imp 13496 86
all 13497
imp 13498 86
spec 183 8 1042
+ 373 0
= 13501 20
imp 13502 86
all 13503
imp 13504 86
= 524 279
imp 13506 86
all 13507
imp 13508 86
+ 279 0
= 13510 8
imp 13511 86
all 13512
imp 13513 86
imp 13514 12040
imp 13509 13515
spec 13416 45 13417
spec 13516 8 13517
mp 377 13518 1042
imp 188 13514
imp 405 13520
imp 188 10167
imp 10707 13522
all 13523
spec 364 20 1042
spec 13524 0 13525
spec 13521 8 13526
mp 326 13527 13461
imp 123 86
imp 13529 390
spec 371 8 1042
spec 13530 0 13531
mp 202 13532 1042
mp 369 13528 13533
mp 13505 13519 13534
mp 13499 13500 13535
intro 13536
dne 13537
intro 13538
intro 13539
gen 13540
gen 13541
gen 13542
mp 382 13495 13543
intro 13544
imp 774 86
spec 212 0 1042
spec 211 8 13547
imp 13529 13377
spec 208 8 1042
spec 13549 0 13550
mp 202 13551 1042
mp 206 13548 13552
imp 545 123
spec 112 8 1042
spec 13554 0 13555
subst 774 0 8 1042 11086
mp 106 13556 13557
mp 110 1042 13558
intro 13559
mp 13546 13553 13560
intro 13561
gen 13562
gen 13563
mp 372 13545 13564
intro 13565
= 28 170
imp 13567 86
all 13568
imp 13569 86
= 115 426
imp 13571 86
all 13572
imp 13573 86
imp 12040 123
imp 13574 13575
= 130 20
imp 13577 86
all 13578
imp 13579 86
imp 110 9143
imp 13580 13581
all 13582
spec 127 8 1042
spec 13583 9 13584
spec 13576 0 13585
spec 104 8 1042
mp 13570 13586 13587
mp 188 13588 1042
+ 1165 0
= 13590 20
imp 13591 86
all 13592
imp 13593 86
= 161 20
imp 13595 86
all 13596
imp 13597 86
= 13590 137
imp 13599 86
all 13600
imp 13601 86
= 9184 135
imp 13603 86
all 13604
imp 13605 86
= 136 8
imp 13607 86
all 13608
imp 13609 86
= 9184 8
imp 13611 86
all 13612
imp 13613 86
imp 13610 13614
imp 13606 13615
= 9199 20
imp 13617 86
all 13618
imp 13619 86
imp 110 9203
imp 13620 13621
all 13622
spec 127 283 1042
spec 13623 28 13624
spec 13616 8 13625
= 115 114
imp 13627 86
all 13628
imp 13629 86
= 130 129
imp 13631 86
all 13632
imp 13633 86
= 4325 8
imp 13635 86
all 13636
imp 13637 86
= 9184 1172
imp 13639 86
all 13640
imp 13641 86
imp 13638 13642
imp 13634 13643
= 4325 280
imp 13645 86
all 13646
imp 13647 86
= 10291 9216
imp 13649 86
all 13650
imp 13651 86
imp 110 13652
imp 13648 13653
all 13654
spec 10312 20 10313
spec 13655 114 13656
spec 13644 0 13657
spec 94 20 1042
mp 13630 13658 13659
= 309 8
imp 13661 86
all 13662
imp 13663 86
= 284 8
imp 13665 86
all 13666
imp 13667 86
imp 194 13638
imp 13668 13669
spec 236 114 1042
spec 13670 0 13671
+ 135 284
= 293 13673
imp 13674 86
all 13675
imp 13676 86
imp 13677 86
all 13678
imp 13679 86
imp 13680 13664
imp 13664 13680
imp 13682 86
imp 13681 13683
+ 1156 676
= 675 13685
imp 13686 86
all 13687
imp 13688 86
imp 13689 86
all 13690
imp 13691 86
imp 13692 13668
imp 13668 13692
imp 13694 86
imp 13693 13695
imp 13696 86
+ 339 10495
= 10951 13698
imp 13699 86
all 13700
imp 13701 86
imp 13702 86
all 13703
imp 13704 86
= 676 8
imp 13706 86
all 13707
imp 13708 86
imp 13705 13709
imp 13709 13705
imp 13711 86
imp 13710 13712
imp 13713 86
all 13714
spec 354 114 1042
spec 13715 20 13716
spec 13697 0 13717
mp 13681 1042 1042
intro 13719
intro 13720
mp 13684 13718 13721
intro 13722
dne 13723
= 0 137
refl 28
law 13726
subst 13725 28 8 1042 13727
subst 10760 8 28 13728 1042
mp 13680 13724 13729
mp 13664 13672 13730
mp 194 13731 1042
mp 9143 13660 13732
mp 13602 13626 13733
= 137 0
imp 13735 13610
spec 112 28 1042
spec 13736 8 13737
mp 107 13738 1042
mp 13598 13734 13739
intro 13740
imp 11815 11648
spec 191 20 1042
spec 13742 8 13743
mp 13472 13744 1042
= 4251 0
= 4251 115
refl 4396
law 13748
subst 13747 1 0 12518 13749
subst 13746 28 8 1042 13750
= 0 4251
subst 13752 4396 20 4398 13749
subst 2763 4396 8 13751 13753
mp 40 13745 13754
intro 13755
mp 194 13741 13756
mp 13594 1042 13757
intro 13758
gen 13759
mp 109 13589 13760
intro 13761
dne 13762
intro 13763
intro 13764
gen 13765
gen 13766
gen 13767
mp 365 13566 13768
intro 13769
+ 1 309
= 318 13771
imp 13772 86
all 13773
imp 13774 86
imp 13775 86
all 13776
imp 13777 86
+ 1 284
= 13439 13779
imp 13780 86
all 13781
imp 13782 86
imp 13783 86
all 13784
imp 13785 86
imp 13786 13664
spec 277 20 1042
spec 13787 0 13788
+ 339 307
+ 4251 309
= 13790 13791
imp 13792 86
all 13793
imp 13794 86
imp 13795 86
all 13796
imp 13797 86
+ 283 281
+ 4396 284
= 13799 13800
imp 13801 86
all 13802
imp 13803 86
imp 13804 86
all 13805
imp 13806 86
= 397 13779
imp 13808 86
all 13809
imp 13810 86
imp 13811 86
all 13812
imp 13813 86
imp 13807 13814
+ 279 674
+ 283 676
= 13816 13817
imp 13818 86
all 13819
imp 13820 86
imp 13821 86
all 13822
imp 13823 86
= 10895 11157
imp 13825 86
all 13826
imp 13827 86
imp 13828 86
all 13829
imp 13830 86
imp 13824 13831
all 13832
+ 279 10427
+ 283 10495
= 13834 13835
imp 13836 86
all 13837
imp 13838 86
imp 13839 86
all 13840
imp 13841 86
= 10708 10959
imp 13843 86
all 13844
imp 13845 86
imp 13846 86
all 13847
imp 13848 86
imp 13842 13849
all 13850
all 13851
spec 305 20 1042
spec 13852 0 13853
spec 13833 1 13854
spec 13815 8 13855
+ 719 281
= 13857 398
imp 13858 86
all 13859
imp 13860 86
imp 13861 86
all 13862
imp 13863 86
= 0 4396
refl 3849
law 13866
subst 13865 3849 8 3851 13867
refl 11
law 13869
spec 13448 11 13459
mp 347 13871 1042
subst 13447 11 11 13870 13872
subst 13864 8 3849 13868 13873
mp 13798 13856 13874
mp 13778 13789 13875
intro 13876
mp 348 1042 13877
= 13790 319
imp 13879 86
all 13880
imp 13881 86
imp 13882 86
all 13883
imp 13884 86
+ 719 284
= 13439 13886
imp 13887 86
all 13888
imp 13889 86
imp 13890 86
all 13891
imp 13892 86
imp 13864 13893
spec 13457 11 13458
spec 13894 8 13895
+ 4320 284
= 13439 13897
imp 13898 86
all 13899
imp 13900 86
imp 13901 86
all 13902
imp 13903 86
imp 13814 13807
imp 13831 13824
all 13906
imp 13849 13842
all 13908
all 13909
spec 334 20 1042
spec 13910 0 13911
spec 13907 1 13912
spec 13905 8 13913
imp 13664 13786
spec 337 20 1042
spec 13915 0 13916
mp 256 13917 1042
mp 13778 13914 13918
subst 13904 11 11 13870 13919
subst 13864 3849 8 3851 13920
mp 13885 13896 13921
intro 13922
mp 349 13878 13923
intro 13924
gen 13925
gen 13926
gen 13927
mp 355 13770 13928
intro 13929
= 308 13771
imp 13931 86
all 13932
imp 13933 86
imp 13934 86
all 13935
imp 13936 86
+ 20 11328
= 13938 268
imp 13939 86
all 13940
imp 13941 86
spec 13935 1 1042
+ 1 73
= 11262 13944
spec 13940 0 1042
= 13938 0
= 150 0
+ 1 150
= 0 13949
= 13949 0
+ 1 11450
spec 6 11450 1042
= 13949 5
refl 13944
law 13955
subst 13954 73 11450 11457 13956
subst 13951 13952 11450 13953 13957
subst 13950 13944 11450 13958 13956
subst 13948 11450 13944 13959 11457
= 0 150
refl 73
law 13962
subst 13961 73 8 1042 13963
subst 545 73 13944 13960 13964
= 13938 28
refl 11262
law 13967
subst 13966 11261 1 11334 13968
subst 13947 3849 8 3851 13969
subst 13947 8 13944 13965 13970
mp 13945 13946 13971
intro 13972
mp 13942 13943 13973
intro 13974
mp 13937 1042 13975
intro 13976
gen 13977
mp 232 1042 13978
intro 13979
dne 13980
intro 13981
gen 13982
gen 13983
mp 338 13930 13984
intro 13985
+ 114 280
+ 13987 674
+ 1165 676
= 13988 13989
imp 13990 86
all 13991
imp 13992 86
imp 13993 86
all 13994
imp 13995 86
+ 129 673
+ 13997 10427
+ 1306 10495
= 13998 13999
imp 14000 86
all 14001
imp 14002 86
imp 14003 86
all 14004
imp 14005 86
* 673 20
+ 13987 14007
= 14008 13989
imp 14009 86
all 14010
imp 14011 86
spec 14004 8 1042
spec 14010 0 1042
= 14008 0
+ 20 293
+ 280 14007
+ 114 14017
= 14018 0
+ 20 294
+ 114 10895
= 14021 0
+ 10450 283
+ 1165 674
= 0 14024
= 14024 0
+ 283 10450
+ 1165 10457
= 14028 0
+ 20 10536
+ 114 10493
+ 10457 115
= 14031 14032
+ 129 11
+ 8 130
= 14034 14035
all 14036
spec 37 20 1042
spec 14037 10450 14038
spec 14033 114 14039
+ 114 10450
+ 20 14041
+ 129 10457
+ 114 14043
= 14044 115
spec 13325 10450 13326
refl 14042
law 14047
subst 14045 14041 10536 14046 14048
+ 114 130
= 13590 14050
+ 1172 0
= 14052 14034
all 14053
spec 26 20 1042
spec 14054 114 14055
spec 14051 10450 14056
subst 14029 14042 14030 14049 14057
subst 14029 14030 14023 14040 14058
= 14024 13590
refl 285
law 14061
subst 14060 284 10450 10507 14062
subst 14026 14027 14023 14059 14063
subst 14025 285 14023 14064 14062
= 14021 115
= 10895 0
= 10895 130
refl 294
law 14069
subst 14068 284 10450 10507 14070
subst 14067 14041 10536 14046 14071
refl 14020
law 14073
subst 14066 294 10536 14072 14074
subst 14022 14030 14023 14040 14075
subst 14022 14023 285 14065 14076
= 14018 115
refl 14016
law 14079
subst 14078 293 294 1042 14080
subst 14019 14020 285 14077 14081
* 8 280
+ 14083 279
= 0 14018
+ 14083 129
+ 20 14086
* 20 673
+ 14088 0
+ 114 14089
+ 14088 115
= 14090 14091
spec 14037 14083 14038
spec 14092 129 14093
= 14017 0
+ 129 14083
spec 10476 14083 10477
= 14017 4325
spec 10505 8 10506
refl 293
law 14100
subst 14098 281 14083 14099 14101
subst 14095 14096 14086 14097 14102
subst 14078 293 14086 14103 14080
subst 14019 14087 14084 14094 14104
subst 14085 14016 14084 14105 14080
+ 279 14083
+ 13987 14088
= 14108 0
+ 20 14096
+ 280 14088
+ 114 14111
= 14112 115
refl 14110
law 14114
subst 14113 14096 14086 14097 14115
+ 13987 0
+ 114 4325
= 14117 14118
spec 14054 129 14055
spec 14119 14083 14120
subst 14109 14110 14087 14116 14121
subst 14109 14087 14084 14094 14122
= 14008 14117
refl 282
law 14125
subst 14124 281 14083 14099 14126
subst 14015 14107 14084 14123 14127
subst 14015 14084 14016 14106 14128
subst 14015 14016 285 14082 14129
mp 286 14014 14130
intro 14131
mp 14012 14013 14132
intro 14133
mp 14006 1042 14134
intro 14135
gen 14136
mp 297 1042 14137
intro 14138
dne 14139
mp 13996 1042 14140
intro 14141
gen 14142
mp 300 1042 14143
intro 14144
dne 14145
intro 14146
gen 14147
gen 14148
gen 14149
gen 14150
mp 335 13986 14151
intro 14152
= 397 13440
imp 14154 86
all 14155
imp 14156 86
imp 14157 86
all 14158
imp 14159 86
= 10895 10761
imp 14161 86
all 14162
imp 14163 86
imp 14164 86
all 14165
imp 14166 86
spec 14165 0 1042
= 310 308
spec 14155 8 1042
+ 129 11386
= 0 14171
refl 308
law 14173
subst 14172 308 310 1042 14174
mp 14169 14170 14175
intro 14176
mp 14157 14168 14177
intro 14178
mp 14167 1042 14179
intro 14180
gen 14181
mp 313 1042 14182
intro 14183
dne 14184
mp 14160 1042 14185
intro 14186
gen 14187
mp 316 1042 14188
intro 14189
dne 14190
intro 14191
gen 14192
gen 14193
gen 14194
mp 330 14153 14195
intro 14196
= 14017 677
imp 14198 86
all 14199
imp 14200 86
spec 10908 8 1042
spec 14199 0 1042
= 14016 14020
+ 0 14017
+ 0 10895
= 14205 14206
= 14017 10895
imp 14207 14208
+ 0 12955
= 14210 16
= 12955 8
imp 14211 14212
all 14213
spec 49 293 1042
spec 14214 294 14215
spec 14209 20 14216
= 0 14021
subst 14218 14020 14023 14076 14074
subst 14026 14023 14020 14219 14064
subst 14015 285 14020 14220 1042
= 0 14008
subst 14222 282 14084 14128 14126
subst 14019 14084 282 14223 14105
subst 14019 282 14020 14221 14224
mp 14204 14217 14225
mp 295 14203 14226
intro 14227
mp 14201 14202 14228
intro 14229
mp 10910 1042 14230
intro 14231
gen 14232
mp 288 1042 14233
intro 14234
dne 14235
mp 684 1042 14236
intro 14237
gen 14238
mp 291 1042 14239
intro 14240
dne 14241
intro 14242
gen 14243
gen 14244
gen 14245
gen 14246
mp 306 14197 14247
intro 14248
= 309 114
imp 14250 86
all 14251
imp 14252 86
+ 114 148
= 309 14254
imp 14255 86
all 14256
imp 14257 86
= 309 148
imp 14259 86
all 14260
imp 14261 86
= 284 1172
imp 14263 86
all 14264
imp 14265 86
= 284 129
imp 14267 86
all 14268
imp 14269 86
imp 14266 14270
imp 13668 14271
= 676 21
imp 14273 86
all 14274
imp 14275 86
= 676 20
imp 14277 86
all 14278
imp 14279 86
imp 14276 14280
imp 13709 14281
all 14282
spec 265 114 1042
spec 14283 20 14284
spec 14272 150 14285
= 150 150
spec 14260 8 1042
refl 150
law 14289
mp 14287 14288 14290
intro 14291
mp 14262 14286 14292
= 244 267
spec 14256 0 1042
= 307 0
= 0 14254
refl 267
law 14298
subst 14297 267 268 1042 14299
+ 1 307
= 0 14301
= 14301 0
+ 1 11454
spec 6 11454 1042
= 14301 5
* 0 129
= 309 14307
spec 69 114 1042
spec 14308 0 14309
refl 268
law 14311
subst 14306 244 11454 14310 14312
subst 14303 14304 11454 14305 14313
subst 14302 268 11454 14314 14312
subst 14296 11454 268 14315 14310
subst 14296 268 267 14300 14316
mp 14294 14295 14317
intro 14318
mp 14258 14293 14319
mp 14253 1042 14320
intro 14321
gen 14322
mp 271 1042 14323
intro 14324
dne 14325
mp 248 1042 14326
intro 14327
gen 14328
mp 274 1042 14329
intro 14330
dne 14331
intro 14332
gen 14333
gen 14334
mp 278 14249 14335
intro 14336
= 244 1304
imp 14338 86
all 14339
imp 14340 86
= 309 20
imp 14342 86
all 14343
imp 14344 86
= 309 21
imp 14346 86
all 14347
imp 14348 86
imp 14349 13664
imp 14345 14350
= 284 20
imp 14352 86
all 14353
imp 14354 86
= 284 21
imp 14356 86
all 14357
imp 14358 86
imp 14359 13668
imp 14355 14360
all 14361
spec 260 20 1042
spec 14362 0 14363
spec 14351 8 14364
mp 256 14365 1042
spec 11463 0 11464
subst 13664 11 16 14367 1042
mp 14341 14366 14368
intro 14369
intro 14370
gen 14371
gen 14372
gen 14373
mp 266 14337 14374
intro 14375
= 309 339
imp 14377 86
all 14378
= 284 114
imp 14380 86
all 14381
imp 14382 86
+ 719 0
= 14384 129
imp 14385 86
all 14386
imp 14387 86
spec 89 129 1042
subst 13709 1 20 12558 14389
intro 14390
= 115 1
imp 14392 86
all 14393
imp 14394 86
spec 242 20 1042
= 13590 4302
imp 14397 86
all 14398
imp 14399 86
= 14052 3843
imp 14401 86
all 14402
imp 14403 86
= 130 1
imp 14405 86
all 14406
imp 14407 86
imp 14404 14408
+ 9216 0
= 14410 21
imp 14411 86
all 14412
imp 14413 86
= 4325 20
imp 14415 86
all 14416
imp 14417 86
imp 14414 14418
all 14419
spec 168 20 1042
spec 14420 1 14421
spec 14409 114 14422
= 14384 4302
imp 14424 86
all 14425
imp 14426 86
= 13590 719
imp 14428 86
all 14429
imp 14430 86
= 9184 779
imp 14432 86
all 14433
imp 14434 86
+ 779 0
= 14436 8
imp 14437 86
all 14438
imp 14439 86
imp 14440 13614
imp 14435 14441
spec 13623 339 13624
spec 14442 3396 14443
= 283 339
= 1165 0
imp 14446 13614
spec 112 283 1042
spec 14447 339 14448
= 0 719
spec 13325 20 13326
subst 14450 339 283 14451 10675
mp 14445 14449 14452
mp 14431 14444 14453
= 130 4302
imp 14455 86
all 14456
imp 14457 86
= 14436 280
imp 14459 86
all 14460
imp 14461 86
imp 13638 14440
imp 14462 14463
+ 717 0
= 14465 20
imp 14466 86
all 14467
imp 14468 86
= 14465 8
imp 14470 86
all 14471
imp 14472 86
imp 110 14473
imp 14469 14474
all 14475
spec 127 339 1042
spec 14476 114 14477
spec 14464 3396 14478
mp 14388 14479 1042
= 114 3396
imp 2769 13638
spec 112 114 1042
spec 14482 3396 14483
= 0 4302
refl 3396
law 14486
subst 14485 3396 114 4238 14487
mp 14481 14484 14488
mp 14458 14480 14489
mp 14427 14454 14490
mp 14400 14423 14491
mp 14395 14396 14492
mp 459 14391 14493
intro 14494
= 11624 129
imp 14496 86
all 14497
imp 14498 86
= 14384 281
imp 14500 86
all 14501
imp 14502 86
= 14436 14007
imp 14504 86
all 14505
imp 14506 86
+ 14007 0
= 14508 8
imp 14509 86
all 14510
imp 14511 86
imp 14512 14440
imp 14507 14513
spec 14476 309 14477
spec 14514 114 14515
= 339 309
imp 10668 14440
spec 112 339 1042
spec 14518 309 14519
= 0 281
refl 309
law 14522
subst 14521 309 339 1042 14523
mp 14517 14520 14524
mp 14503 14516 14525
= 11387 129
imp 14527 86
all 14528
imp 14529 86
= 11624 11386
imp 14531 86
all 14532
imp 14533 86
* 673 114
= 14508 14535
imp 14536 86
all 14537
imp 14538 86
+ 14535 0
= 14540 8
imp 14541 86
all 14542
imp 14543 86
imp 14544 14512
imp 14539 14545
+ 12954 0
= 14547 20
imp 14548 86
all 14549
imp 14550 86
= 14547 8
imp 14552 86
all 14553
imp 14554 86
imp 110 14555
imp 14551 14556
all 14557
spec 127 309 1042
spec 14558 307 14559
spec 14546 114 14560
= 4996 673
imp 14562 86
all 14563
imp 14564 86
= 14508 674
imp 14566 86
all 14567
imp 14568 86
imp 110 14569
imp 14565 14570
= 5738 760
imp 14572 86
all 14573
imp 14574 86
+ 12962 0
= 14576 10427
imp 14577 86
all 14578
imp 14579 86
imp 110 14580
imp 14575 14581
all 14582
= 13290 114
imp 14584 86
all 14585
imp 14586 86
+ 12959 0
= 14588 150
imp 14589 86
all 14590
imp 14591 86
imp 110 14592
imp 14587 14593
all 14594
all 14595
spec 159 129 1042
spec 14596 129 14597
spec 14583 0 14598
spec 14571 8 14599
spec 94 129 1042
mp 13648 14600 14601
mp 206 14602 13552
mp 14534 14561 14603
= 307 114
= 11386 0
imp 14606 14544
spec 112 307 1042
spec 14607 114 14608
mp 14605 14609 1042
mp 14530 14604 14610
mp 14499 14526 14611
mp 14388 14495 14612
mp 14383 1042 14613
intro 14614
= 676 129
imp 14616 86
all 14617
imp 14618 86
spec 14617 0 1042
= 13440 719
+ 0 674
= 14622 10596
= 674 129
imp 14623 14624
+ 0 12962
= 14626 16
= 12962 8
imp 14627 14628
all 14629
spec 49 284 1042
spec 14630 114 14631
spec 14625 129 14632
= 675 0
+ 11386 284
+ 14535 674
= 14636 0
* 280 28
* 673 137
= 14639 0
= 14639 676
refl 14638
law 14642
subst 14641 28 8 1042 14643
subst 14640 281 719 1042 14644
= 0 14639
* 673 115
+ 14535 676
= 14647 14648
* 760 11
+ 10427 10495
= 14650 14651
all 14652
spec 77 280 1042
spec 14653 20 14654
spec 14649 0 14655
subst 14646 14638 14635 14656 14643
subst 14637 14638 719 14645 14657
= 675 14622
= 0 14535
refl 11386
law 14661
subst 14660 11386 129 1042 14662
refl 13440
law 14664
subst 14659 129 11386 14663 14665
subst 14634 14635 719 14658 14666
mp 14621 14633 14667
mp 14380 14620 14668
intro 14669
mp 14619 1042 14670
intro 14671
gen 14672
mp 109 1042 14673
intro 14674
dne 14675
mp 14383 1042 14676
intro 14677
mp 202 14615 14678
intro 14679
dne 14680
mp 14383 1042 14681
intro 14682
gen 14683
mp 14379 1042 14684
intro 14685
dne 14686
mp 14345 1042 14687
intro 14688
gen 14689
mp 247 1042 14690
intro 14691
dne 14692
intro 14693
intro 14694
gen 14695
gen 14696
gen 14697
mp 261 14376 14698
intro 14699
spec 216 0 1042
spec 215 1 14701
mp 241 14702 1042
mp 99 14703 12451
intro 14704
gen 14705
mp 243 14700 14706
intro 14707
= 10439 20
imp 14709 86
all 14710
imp 14711 86
= 115 150
imp 14713 86
all 14714
imp 14715 86
= 130 148
imp 14717 86
all 14718
imp 14719 86
= 149 8
imp 14721 86
all 14722
imp 14723 86
imp 14724 9143
imp 14720 14725
imp 110 13638
imp 14418 14727
all 14728
spec 127 20 1042
spec 14729 73 14730
spec 14726 8 14731
= 130 307
imp 14733 86
all 14734
imp 14735 86
imp 222 14736
spec 228 20 1042
spec 14737 0 14738
mp 222 14739 12456
mp 14716 14732 14740
imp 13948 14724
spec 112 73 1042
spec 14742 8 14743
mp 230 14744 1042
mp 14712 14741 14745
intro 14746
= 150 244
subst 14748 0 1 1042 13963
subst 13948 11261 1 11334 14749
subst 545 73 1 14750 13964
mp 460 1042 14751
intro 14752
mp 194 14747 14753
mp 119 1042 14754
intro 14755
gen 14756
mp 232 1042 14757
intro 14758
dne 14759
intro 14760
intro 14761
gen 14762
gen 14763
mp 237 14708 14764
intro 14765
* 20 54
+ 14767 0
= 14768 72
imp 14769 86
all 14770
imp 14771 86
= 28 14767
imp 14773 86
all 14774
imp 14775 86
* 114 54
= 115 14777
imp 14778 86
all 14779
imp 14780 86
+ 14777 0
= 14782 8
imp 14783 86
all 14784
imp 14785 86
imp 14786 123
imp 14781 14787
* 8 54
spec 13583 14789 13584
spec 14788 62 14790
= 8 14789
spec 13554 14789 13555
= 0 14767
spec 56 8 1042
refl 14789
law 14796
subst 14794 14789 8 14795 14797
mp 14792 14793 14798
mp 14776 14791 14799
= 28 20
imp 14801 86
all 14802
imp 14803 86
= 14782 150
imp 14805 86
all 14806
imp 14807 86
imp 222 14808
imp 13630 14809
= 149 307
imp 14811 86
all 14812
imp 14813 86
imp 110 14814
imp 13634 14815
all 14816
= 11387 150
imp 14818 86
all 14819
imp 14820 86
imp 110 14821
imp 11863 14822
all 14823
all 14824
spec 159 8 1042
spec 14825 8 14826
spec 14817 54 14827
spec 14810 0 14828
spec 94 8 1042
mp 14804 14829 14830
mp 222 14831 1042
mp 14772 14800 14832
intro 14833
gen 14834
gen 14835
mp 229 14766 14836
intro 14837
spec 13416 0 13417
spec 13474 8 14839
imp 546 12040
imp 123 14841
spec 212 8 1042
spec 14842 0 14843
mp 110 14844 1042
mp 189 14845 1042
mp 188 14840 14846
mp 206 14847 1042
mp 13499 13500 14848
intro 14849
dne 14850
intro 14851
intro 14852
gen 14853
gen 14854
mp 217 14838 14855
intro 14856
mp 194 12911 1042
= 503 114
imp 14859 86
all 14860
imp 14861 86
spec 14860 0 1042
+ 502 8
= 14864 0
= 0 135
refl 137
law 14867
subst 14866 137 20 1042 14868
subst 557 20 137 14869 12557
= 14864 130
+ 54 1152
+ 114 195
+ 129 9
= 0 14874
= 14874 0
+ 114 218
+ 54 8
+ 129 14878
= 14879 0
+ 54 115
+ 54 1172
= 14882 218
spec 13325 0 13326
refl 14881
law 14885
subst 14883 115 1152 14884 14886
+ 129 218
+ 54 130
= 14888 14889
+ 280 11
+ 8 4325
= 14891 14892
all 14893
spec 37 114 1042
spec 14894 54 14895
spec 14890 0 14896
subst 14880 14881 14872 14887 14897
= 14874 130
refl 14873
law 14900
subst 14899 195 218 10664 14901
subst 14876 14877 14872 14898 14902
subst 14875 14873 14872 14903 14901
+ 1908 0
+ 54 129
+ 14906 8
= 14907 0
+ 14906 0
= 14909 14889
+ 14878 0
+ 54 11
= 14911 14912
all 14913
spec 26 54 1042
spec 14914 114 14915
spec 14910 0 14916
subst 14908 14881 14872 14887 14917
= 14864 16
= 502 0
+ 114 54
spec 13325 54 13326
+ 129 54
= 0 14923
= 14923 0
s 4251
s 4320
= 14927 195
refl 14926
law 14929
subst 14928 4251 114 4253 14930
addS 114 1
law 14932
subst 14925 14926 426 14931 14933
refl 14921
law 14935
subst 14924 14921 426 14934 14936
subst 14920 14921 1908 14922 14937
refl 524
law 14939
subst 14919 426 1908 14938 14940
subst 14865 14905 14872 14918 14941
subst 14865 14872 14873 14904 14942
subst 14871 195 8 12585 14943
subst 14865 137 20 14870 14944
mp 13469 14863 14945
intro 14946
mp 14862 1042 14947
intro 14948
gen 14949
mp 198 14858 14950
intro 14951
dne 14952
mp 13472 1042 14953
intro 14954
= 114 115
subst 14956 1 0 12518 13753
subst 2763 28 8 1042 14957
mp 40 1042 14958
intro 14959
dne 14960
mp 13472 1042 14961
intro 14962
mp 194 14955 14963
intro 14964
dne 14965
mp 13472 1042 14966
intro 14967
gen 14968
mp 109 1042 14969
intro 14970
dne 14971
intro 14972
intro 14973
gen 14974
gen 14975
mp 213 14857 14976
intro 14977
= 11 170
imp 14979 86
all 14980
imp 14981 86
imp 697 14982
all 14983
imp 208 14984
all 14985
imp 99 86
imp 14987 241
all 14988
ind 208
mp 99 1042 12451
intro 14991
dne 14992
intro 14993
gen 14994
mp 14989 14990 14995
= 28 426
imp 14997 86
all 14998
imp 14999 86
= 11 502
imp 15001 86
all 15002
imp 15003 86
spec 177 0 1042
spec 176 20 15005
imp 9143 86
imp 15007 11888
spec 15008 0 1042
imp 9143 11843
spec 177 20 1042
spec 15010 0 15011
mp 123 15012 1042
subst 11815 195 8 12585 15013
mp 13472 1042 15014
intro 15015
mp 13529 15009 15016
mp 13377 15006 15017
subst 15004 195 8 12585 15018
mp 15000 1042 15019
intro 15020
gen 15021
mp 198 14858 15022
intro 15023
dne 15024
mp 14982 1042 15025
intro 15026
= 11 426
imp 15028 86
all 15029
imp 15030 86
spec 99 9 1042
subst 15031 1 0 12518 15032
mp 14982 1042 15033
intro 15034
mp 194 15027 15035
intro 15036
dne 15037
intro 15038
gen 15039
intro 15040
gen 15041
mp 14986 14996 15042
mp 209 14978 15043
intro 15044
= 195 1
imp 15046 86
= 9 195
imp 15048 86
all 15049
imp 15050 86
imp 15047 15051
imp 200 15052
all 15053
imp 8990 86
= 1 195
imp 15056 86
all 15057
imp 15058 86
imp 15055 15059
ind 200
mp 8990 1042 8996
intro 15062
dne 15063
intro 15064
mp 15060 15061 15065
= 195 195
spec 15049 0 1042
refl 195
law 15069
mp 15067 15068 15070
intro 15071
intro 15072
intro 15073
gen 15074
mp 15054 15066 15075
mp 201 15045 15076
intro 15077
mp 188 14840 1042
spec 112 0 1042
spec 111 8 15080
mp 774 15081 11189
mp 206 15079 15082
mp 13499 13500 15083
intro 15084
intro 15085
gen 15086
gen 15087
mp 192 15078 15088
intro 15089
nz 0
law 15091
+ 8 195
= 15093 3849
+ 0 9
= 15095 2
= 9 1
imp 15096 15097
+ 0 170
= 15099 16
= 170 8
imp 15100 15101
all 15102
spec 49 195 1042
spec 15103 1 15104
spec 15098 8 15105
+ 20 9
= 15107 0
+ 170 8
= 15109 0
subst 15110 8 3849 13868 1042
+ 54 16
= 0 15109
+ 5377 8
= 15114 0
+ 54 21
= 15116 218
refl 14912
law 15118
subst 15117 11 16 14367 15119
+ 5377 0
+ 54 28
= 15121 15122
spec 14914 8 14915
spec 15123 0 15124
subst 15115 14912 15112 15120 15125
= 15109 16
spec 11463 54 11464
+ 20 54
= 0 15129
= 15129 0
s 4396
= 15132 195
refl 10653
law 15134
subst 15133 3849 8 3851 15135
addS 8 1
law 15137
subst 15131 10653 9 15136 15138
refl 10649
law 15140
subst 15130 10649 9 15139 15141
subst 12792 10649 14878 15128 15142
refl 10
law 15144
subst 15127 9 14878 15143 15145
subst 15110 14911 15112 15126 15146
subst 15113 10 15112 15147 15145
+ 8 218
+ 20 14878
= 15150 0
+ 20 218
= 15152 15122
+ 114 11
+ 8 115
= 15154 15155
all 15156
spec 37 8 1042
spec 15157 54 15158
spec 15153 0 15159
subst 15151 14912 15112 15120 15160
= 15107 28
refl 15093
law 15163
subst 15162 195 218 10664 15164
subst 15108 15149 15112 15161 15165
subst 15108 15112 10 15148 15166
subst 15108 10 3849 15111 15167
mp 15094 15106 15168
mp 15046 15092 15169
mp 86 1042 15170
intro 15171
gen 15172
mp 181 1042 15173
intro 15174
dne 15175
intro 15176
gen 15177
mp 184 15090 15178
intro 15179
spec 11877 0 1042
+ 426 8
= 15182 195
subst 584 8 28 13728 10385
= 15182 0
+ 54 45
s 28
s 137
= 0 15188
= 15188 0
+ 45 54
+ 373 54
= 15192 0
+ 0 5377
= 15149 14912
spec 37 0 1042
spec 36 54 15196
spec 15195 20 15197
+ 0 15129
+ 8 14921
= 15200 11
spec 13041 54 13042
refl 15199
law 15203
subst 15201 15129 5377 15202 15204
= 13501 15155
spec 26 0 1042
spec 25 20 15207
spec 15206 54 15208
subst 15193 15199 15194 15205 15209
subst 15193 15194 15186 15198 15210
s 45
= 0 15192
+ 45 1
s 15214
+ 373 1
s 15216
= 15217 195
add0 45
law 15219
refl 15215
law 15221
subst 15218 15214 45 15220 15222
addS 45 1
law 15224
subst 15193 15215 15212 15223 15225
refl 15191
law 15227
subst 15213 15191 15212 15226 15228
= 15188 195
refl 15187
law 15231
subst 15230 28 45 13043 15232
subst 15190 15212 15191 15229 15233
subst 15190 15191 15186 15211 15234
subst 15189 15187 15186 15235 15232
+ 1908 8
= 15237 0
+ 54 137
= 15239 218
refl 15122
law 15241
subst 15240 28 45 13043 15242
= 14905 14881
spec 14914 20 14915
spec 15244 0 15245
subst 15238 15122 15186 15243 15246
= 15182 16
= 426 0
= 0 14921
= 14921 0
= 14926 195
refl 15132
law 15253
subst 15252 4396 20 4398 15254
addS 20 1
law 15256
subst 15251 15132 170 15255 15257
refl 15129
law 15259
subst 15250 15129 170 15258 15260
subst 15249 15129 5377 15202 15261
refl 171
law 15263
subst 15248 170 5377 15262 15264
subst 15185 15121 15186 15247 15265
subst 15185 15186 15187 15236 15266
subst 15183 28 8 15184 15267
mp 172 15181 15268
intro 15269
mp 11879 1042 15270
intro 15271
gen 15272
mp 109 1042 15273
intro 15274
dne 15275
intro 15276
gen 15277
gen 15278
mp 178 15180 15279
intro 15280
spec 132 0 1042
+ 115 8
= 15283 21
= 14052 115
= 1172 114
imp 15285 15286
= 10291 11
= 1156 8
imp 15288 15289
all 15290
spec 43 115 1042
spec 15291 20 15292
spec 15287 8 15293
+ 1172 20
= 15295 0
+ 0 373
+ 135 8
= 0 15298
= 15298 0
+ 279 8
= 15301 0
+ 8 1152
spec 15157 0 15158
spec 35 114 15304
+ 20 1172
= 15306 28
refl 15155
law 15308
subst 15307 115 1152 14884 15309
+ 20 130
= 13510 15311
= 161 15154
all 15313
spec 26 8 1042
spec 15314 114 15315
spec 15312 0 15316
subst 15302 15155 15303 15310 15317
subst 15302 15303 15297 15305 15318
= 15298 16
refl 161
law 15321
subst 15320 137 373 13327 15322
subst 15300 13501 15297 15319 15323
subst 15299 161 15297 15324 15322
+ 1152 8
+ 1290 20
= 15327 0
+ 0 137
+ 8 135
= 15330 11
refl 15329
law 15332
subst 15331 137 373 13327 15333
= 10148 14035
spec 25 114 15207
spec 15335 8 15336
subst 15328 15329 15297 15334 15337
= 15295 45
refl 15283
law 15340
subst 15339 115 1152 14884 15341
subst 15296 15326 15297 15338 15342
subst 15296 15297 161 15325 15343
subst 15296 161 21 1042 15344
mp 15284 15294 15345
mp 116 15282 15346
intro 15347
mp 134 1042 15348
intro 15349
gen 15350
mp 164 1042 15351
intro 15352
dne 15353
intro 15354
gen 15355
gen 15356
gen 15357
mp 169 15281 15358
intro 15359
* 280 114
+ 15361 0
= 15362 148
imp 15363 86
all 15364
imp 15365 86
* 673 129
+ 15367 0
= 15368 15361
imp 15369 86
all 15370
imp 15371 86
* 8 114
+ 15373 309
+ 15361 15374
= 15375 148
spec 15370 15374 1042
* 20 129
+ 15378 67
+ 15367 15379
= 15380 11454
= 0 1174
refl 9216
law 15383
subst 15382 9216 129 1042 15384
subst 10867 129 9216 15385 12008
* 1174 8
+ 15378 15387
+ 15367 15388
* 1174 0
= 15389 15390
= 0 1172
refl 115
law 15393
subst 15392 115 20 1042 15394
subst 557 20 115 15395 12557
= 15389 0
* 114 280
+ 15373 15398
+ 10450 15399
+ 67 15400
* 9216 115
* 1174 1172
= 0 15403
= 15403 0
* 13388 1152
+ 20 673
* 15407 1290
= 15408 0
+ 67 15373
+ 10450 15398
+ 15410 15411
* 8 20
+ 15413 15378
* 129 673
+ 10457 15415
+ 15414 15416
= 15417 0
+ 15373 15411
+ 67 15419
+ 15378 15416
+ 15413 15421
+ 15413 0
= 15422 15423
+ 15378 10493
+ 15378 0
+ 10457 15426
= 15425 15427
+ 15398 11
+ 15398 0
+ 8 15430
= 15429 15431
all 15432
spec 37 15373 1042
spec 15433 10450 15434
spec 15428 15398 15435
refl 15420
law 15437
subst 15424 15419 15400 15436 15438
+ 15414 0
+ 15413 15426
= 15440 15441
* 20 114
+ 15443 8
+ 15444 0
+ 15443 11
= 15445 15446
all 15447
spec 26 67 1042
spec 15448 15373 15449
spec 15442 15411 15450
subst 15418 15420 15401 15439 15451
* 8 1152
* 280 1152
+ 15453 15454
* 20 1290
* 673 1290
+ 15456 15457
= 15458 0
+ 15410 15454
+ 15414 15457
= 15461 15440
= 15457 0
+ 284 15361
+ 674 15367
= 15465 0
+ 10450 15361
+ 10457 15367
= 15468 10493
spec 10505 114 10506
refl 15467
law 15471
subst 15469 15361 15398 15470 15472
+ 0 15367
= 15465 15474
refl 15464
law 15476
subst 15475 284 10450 10507 15477
subst 15466 15467 15411 15473 15478
* 673 11
+ 674 676
= 15480 15481
spec 14653 0 14654
spec 15482 114 15483
subst 15463 15464 15411 15479 15484
refl 15460
law 15486
subst 15462 15454 15411 15485 15487
+ 0 15457
= 15458 15489
= 15456 0
+ 62 15373
+ 72 15378
+ 0 15378
= 15493 15494
= 73 11450
spec 69 8 1042
spec 15496 0 15497
refl 15492
law 15499
subst 15495 62 67 15498 15500
* 114 11
+ 150 244
= 15502 15503
all 15504
spec 77 8 1042
spec 15505 0 15506
spec 75 114 15507
subst 15491 15492 15410 15501 15508
refl 15455
law 15510
subst 15490 15453 15410 15509 15511
subst 15459 15460 15412 15488 15512
* 15407 0
+ 73 676
= 15514 15515
* 137 0
+ 244 62
= 15517 15518
all 15519
spec 83 8 1042
spec 15520 280 15521
spec 15516 1152 15522
subst 15409 15455 15412 15513 15523
subst 15409 15412 15401 15452 15524
* 13388 115
* 15407 1172
= 15527 15514
refl 15526
law 15529
subst 15528 115 1152 14884 15530
* 0 1172
= 15403 15532
spec 13109 8 13110
refl 15402
law 15535
subst 15533 9216 13388 15534 15536
subst 15405 15526 15406 15531 15537
subst 15405 15406 15401 15525 15538
subst 15404 15402 15401 15539 15536
+ 10450 15373
+ 67 15541
+ 15398 15542
+ 10457 15378
+ 15413 15544
+ 15415 15545
= 15546 0
+ 15398 15541
+ 67 15548
+ 15415 15544
+ 15413 15550
= 15551 15423
= 15550 0
+ 15398 15373
+ 10450 15554
+ 15415 15378
+ 10457 15556
= 15557 10493
+ 15415 0
+ 0 15415
= 15559 15560
spec 18 15398 1042
spec 15561 15373 15562
refl 15555
law 15564
subst 15558 15554 15399 15563 15565
+ 15415 10493
+ 10457 15559
= 15567 15568
* 280 760
+ 15570 11
+ 15570 0
+ 8 15572
= 15571 15573
all 15574
spec 37 15398 1042
spec 15575 10450 15576
spec 15569 15373 15577
subst 15553 15555 15400 15566 15578
refl 15549
law 15580
subst 15552 15548 15400 15579 15581
+ 15415 15423
+ 15413 15559
= 15583 15584
spec 15575 67 15576
spec 15585 15541 15586
subst 15547 15549 15401 15582 15587
* 9216 0
+ 15373 15589
+ 15398 15590
+ 15415 15388
= 15592 15559
= 15388 0
+ 67 10450
+ 15373 15595
+ 15413 10457
+ 15378 15597
= 15598 0
+ 15373 10450
+ 67 15600
+ 15378 10457
+ 15413 15602
= 15603 15423
= 15426 15494
spec 18 15373 1042
spec 15605 10450 15606
refl 15601
law 15608
subst 15604 15600 15541 15607 15609
+ 15378 15423
= 15611 15441
spec 15433 67 15434
spec 15612 10450 15613
subst 15599 15601 15542 15610 15614
= 15388 15426
= 15387 0
* 13388 0
* 15407 8
= 15619 0
+ 62 284
+ 72 674
= 15622 0
+ 67 284
+ 15413 674
= 15625 15423
refl 15624
law 15627
subst 15626 284 10450 10507 15628
= 15622 14622
refl 15621
law 15631
subst 15630 62 67 15498 15632
subst 15623 15624 15595 15629 15633
spec 15516 0 15522
subst 15620 15621 15595 15634 15635
= 15387 67
refl 15589
law 15638
subst 15637 9216 13388 15534 15639
subst 15617 15618 15595 15636 15640
refl 15590
law 15642
subst 15616 15589 15595 15641 15643
subst 15594 15596 15542 15615 15644
refl 15591
law 15646
subst 15593 15590 15542 15645 15647
+ 0 15388
= 15389 15649
+ 15361 15590
refl 15651
law 15652
subst 15650 15361 15398 15470 15653
subst 15397 15591 15543 15648 15654
subst 15397 15543 15401 15588 15655
subst 15397 15401 15402 15540 15656
subst 15391 115 20 15396 15657
subst 15381 9216 129 15386 15658
mp 15376 15377 15659
intro 15660
mp 15372 1042 15661
intro 15662
gen 15663
mp 118 1042 15664
intro 15665
dne 15666
mp 15366 1042 15667
intro 15668
gen 15669
mp 133 1042 15670
intro 15671
dne 15672
intro 15673
intro 15674
gen 15675
gen 15676
gen 15677
gen 15678
mp 160 15360 15679
intro 15680
+ 280 114
+ 15682 0
= 15683 135
imp 15684 86
all 15685
imp 15686 86
+ 673 129
+ 15688 0
= 15689 15682
imp 15690 86
all 15691
imp 15692 86
+ 15682 11
= 15694 135
spec 15691 11 1042
+ 15688 21
= 15697 1152
= 15697 10304
= 15697 0
+ 8 13987
+ 0 15701
+ 9216 115
+ 1174 1172
= 0 15704
= 15704 0
+ 13388 1152
+ 15407 1290
= 15708 0
+ 0 13987
+ 8 15710
spec 35 13987 15304
+ 280 1152
+ 8 15713
+ 673 1290
+ 20 15715
= 15716 28
= 15715 0
+ 0 15682
+ 8 15688
= 15720 11
spec 13109 114 13110
refl 15719
law 15723
subst 15721 15682 13987 15722 15724
+ 760 11
+ 8 5738
= 15726 15727
all 15728
spec 37 280 1042
spec 15729 0 15730
spec 10572 114 15731
subst 15718 15719 15710 15725 15732
refl 15714
law 15734
subst 15717 15713 15710 15733 15735
+ 15407 0
+ 20 4996
= 15737 15738
spec 15314 280 15315
spec 15739 1152 15740
subst 15709 15714 15711 15736 15741
subst 15709 15711 15702 15712 15742
+ 13388 115
+ 15407 1172
= 15745 15737
refl 15744
law 15747
subst 15746 115 1152 14884 15748
+ 0 1172
= 15704 15750
refl 15703
law 15752
subst 15751 9216 13388 15534 15753
subst 15706 15744 15707 15749 15754
subst 15706 15707 15702 15743 15755
subst 15705 15703 15702 15756 15753
+ 13987 16
+ 13997 1304
= 15759 0
+ 0 13388
+ 114 15761
+ 8 15407
+ 129 15763
= 15764 0
+ 114 13388
+ 0 15766
+ 129 15407
+ 8 15768
= 15769 11
+ 129 28
= 15771 15311
spec 14894 8 14895
spec 15772 280 15773
refl 15767
law 15775
subst 15770 15766 15701 15774 15776
spec 14894 0 14895
spec 14036 13388 15778
subst 15765 15767 15702 15777 15779
+ 280 16
+ 114 15781
+ 673 1304
+ 129 15783
= 15784 130
= 15783 0
+ 0 9216
+ 8 1174
= 15788 11
refl 15787
law 15790
subst 15789 9216 13388 15534 15791
spec 10572 8 15731
subst 15786 15787 15761 15792 15793
refl 15782
law 15795
subst 15785 15781 15761 15794 15796
+ 13997 0
+ 129 4996
= 15798 15799
= 14410 14891
all 15801
spec 26 114 1042
spec 15802 280 15803
spec 15800 16 15804
subst 15760 15782 15762 15797 15805
subst 15760 15762 15702 15780 15806
+ 13987 11
+ 13997 21
= 15809 15798
refl 15808
law 15811
subst 15810 11 16 14367 15812
+ 0 21
= 15697 15814
refl 15694
law 15816
subst 15815 15682 13987 15722 15817
subst 15700 15808 15758 15813 15818
subst 15700 15758 15702 15807 15819
subst 15700 15702 15703 15757 15820
subst 15699 115 20 15396 15821
subst 15698 9216 129 15386 15822
mp 15695 15696 15823
intro 15824
mp 15693 1042 15825
intro 15826
gen 15827
mp 118 1042 15828
intro 15829
dne 15830
mp 15687 1042 15831
intro 15832
gen 15833
mp 133 1042 15834
intro 15835
dne 15836
intro 15837
intro 15838
gen 15839
gen 15840
gen 15841
gen 15842
mp 147 15681 15843
intro 15844
= 14034 20
spec 11861 11 1042
+ 280 21
= 15848 0
= 15848 16
= 0 1156
refl 1172
law 15852
subst 15851 1172 114 1042 15853
refl 114
law 15855
subst 10840 114 1172 15854 15856
+ 0 1290
+ 1156 8
= 0 15859
= 15859 0
+ 1325 8
= 15862 0
+ 8 10596
spec 35 129 15304
+ 20 9216
= 15866 28
spec 10476 0 10477
refl 14035
law 15869
subst 15867 130 10596 15868 15870
+ 20 4325
= 10163 15872
spec 15314 129 15315
spec 15873 0 15874
subst 15863 14035 15864 15871 15875
subst 15863 15864 15858 15865 15876
= 15859 16
spec 10476 8 10477
refl 14052
law 15880
subst 15878 1172 1290 15879 15881
subst 15861 10148 15858 15877 15882
subst 15860 14052 15858 15883 15881
+ 129 16
+ 280 1304
= 15886 0
+ 8 1156
= 15888 11
refl 15750
law 15890
subst 15889 1172 1290 15879 15891
spec 10573 0 10574
spec 14893 8 15893
subst 15887 15750 15858 15892 15894
= 15848 4325
refl 14034
law 15897
subst 15896 11 16 14367 15898
subst 15849 15885 15858 15895 15899
subst 15849 15858 14052 15884 15900
subst 15850 1172 114 15857 15901
subst 15849 115 20 15396 15902
mp 15846 15847 15903
intro 15904
mp 11863 1042 15905
intro 15906
gen 15907
mp 118 1042 15908
intro 15909
dne 15910
mp 13580 1042 15911
intro 15912
gen 15913
mp 118 1042 15914
intro 15915
dne 15916
intro 15917
intro 15918
gen 15919
gen 15920
gen 15921
mp 128 15845 15922
intro 15923
= 3849 0
spec 108 1 1042
= 4396 0
subst 15927 8 0 1042 3851
mp 15925 15926 15928
intro 15929
intro 15930
gen 15931
gen 15932
mp 113 15924 15933
intro 15934
= 10646 195
spec 102 54 1042
= 0 9
subst 15938 195 218 10664 15070
subst 10651 218 195 15939 10648
mp 15936 15937 15940
intro 15941
gen 15942
mp 105 15935 15943
intro 15944
spec 97 0 1042
mp 6 15946 10631
intro 15947
gen 15948
mp 100 15945 15949
intro 15950
spec 92 1 1042
mp 3 15952 3724
intro 15953
gen 15954
mp 95 15951 15955
intro 15956
* 0 1
= 15958 1
spec 87 1 1042
mul0 0
law 15961
mp 15959 15960 15962
intro 15963
gen 15964
mp 90 15957 15965
intro 15966
* 339 8
= 15968 0
* 0 21
* 8 339
= 15971 0
+ 11450 67
+ 15373 15413
= 15974 0
+ 73 67
+ 150 15413
= 15977 10439
spec 69 0 1042
spec 68 8 15979
refl 15976
law 15981
subst 15978 67 62 15980 15982
+ 0 15413
= 15974 15984
spec 68 20 15979
refl 15973
law 15987
subst 15985 11450 73 15986 15988
subst 15975 15976 80 15983 15989
* 8 115
+ 15373 62
= 15991 15992
spec 77 0 1042
spec 76 20 15994
spec 15993 8 15995
subst 15972 15973 80 15990 15996
* 339 0
* 0 339
= 15998 15999
spec 69 21 1042
spec 16000 0 16001
subst 15969 15970 80 15997 16002
gen 16003
gen 16004
gen 16005
mp 84 15967 16006
intro 16007
* 20 15093
* 20 195
+ 72 16010
= 16009 16011
imp 75 16012
all 16013
* 8 2
+ 62 11269
= 16015 16016
ind 75
* 20 3849
= 16019 0
= 72 0
+ 62 1
+ 72 1
= 16023 445
= 0 11261
mul0 8
law 16026
refl 11269
law 16028
subst 16025 11269 1 16027 16029
refl 16022
law 16031
subst 16024 1 11269 16030 16032
= 0 16023
add0 62
law 16035
subst 16034 16022 62 16036 16032
subst 16021 16022 16016 16033 16037
= 16019 73
refl 16015
law 16040
subst 16039 2 0 3724 16041
subst 16020 62 16016 16038 16042
mp 16017 16018 16043
* 114 15107
= 16045 0
* 20 12
s 21
* 114 16048
= 16049 0
+ 71 20
* 114 21
+ 16052 114
= 16053 0
+ 74 20
+ 470 150
+ 16056 114
= 16057 0
+ 73 20
+ 72 16059
+ 150 114
+ 470 16061
= 16062 471
* 114 9
= 0 16064
mulS 20 0
law 16066
refl 16010
law 16068
subst 16065 16010 16059 16067 16069
refl 16060
law 16071
subst 16063 16059 16010 16070 16072
+ 16056 0
+ 470 10439
= 16074 16075
+ 11614 0
+ 529 11
= 16077 16078
all 16079
spec 26 72 1042
spec 16080 73 16081
spec 16076 20 16082
subst 16058 16060 16011 16073 16083
= 16053 1152
refl 16051
law 16086
subst 16085 71 74 1042 16087
subst 16054 16055 16011 16084 16088
mulS 20 11
law 16090
subst 16050 16051 16011 16089 16091
= 16045 244
addS 8 0
law 16094
refl 16009
law 16096
subst 16093 15093 12 16095 16097
subst 16046 16047 16011 16092 16098
intro 16099
gen 16100
mp 16014 16044 16101
gen 16102
gen 16103
mp 78 16008 16104
intro 16105
* 8 195
* 195 8
= 16107 16108
imp 68 16109
all 16110
= 15958 51
ind 68
= 11269 0
= 0 620
refl 51
law 16116
subst 16115 51 1 3870 16117
subst 16114 1 51 16118 15962
mp 16112 16113 16119
* 20 9
= 16121 0
+ 62 8
+ 72 20
= 16124 0
+ 67 8
* 9 20
= 0 16127
spec 65 0 1042
spec 64 8 16129
refl 16108
law 16131
subst 16128 16108 16126 16130 16132
= 16124 45
refl 16123
law 16135
subst 16134 62 67 1042 16136
subst 16125 16126 16108 16133 16137
mulS 8 0
law 16139
subst 16122 16123 16108 16138 16140
intro 16141
gen 16142
mp 16111 16120 16143
gen 16144
mp 70 16106 16145
intro 16146
* 9 195
+ 16107 195
= 16148 16149
imp 64 16150
all 16151
+ 15958 1
= 12723 16153
ind 64
= 12727 0
+ 11269 1
= 0 16157
add0 15958
law 16159
refl 16153
law 16161
subst 16158 16153 15958 16160 16162
= 0 11269
refl 15958
law 16165
subst 16164 15958 1 15962 16166
subst 6206 15958 16153 16163 16167
subst 16156 1 16153 16168 12731
mp 16154 16155 16169
* 170 9
= 16171 0
+ 11896 170
= 16173 0
+ 63 9
+ 72 8
+ 16176 170
= 16177 0
+ 63 8
s 16179
+ 16176 20
s 16181
= 16182 0
+ 16123 0
s 16184
+ 16124 8
s 16186
= 16187 0
+ 16123 195
+ 16124 9
= 16190 15095
= 0 16121
refl 16107
law 16193
subst 16192 16107 16123 16140 16194
refl 16189
law 16196
subst 16191 16123 16107 16195 16197
= 0 16190
addS 16123 0
law 16200
subst 16199 16189 16185 16201 16197
subst 16188 16189 16149 16198 16202
= 16182 195
+ 16176 0
+ 445 8
= 16205 16206
+ 11546 0
+ 471 8
= 16208 16209
all 16210
spec 32 62 1042
spec 16211 0 16212
spec 16207 8 16213
refl 16180
law 16215
subst 16204 16179 16184 16214 16216
subst 16183 16185 16149 16203 16217
addS 63 8
law 16219
subst 16178 16180 16149 16218 16220
= 16173 15099
subst 16222 61 63 1042 12862
subst 16174 16175 16149 16221 16223
mulS 9 0
law 16225
subst 16172 12860 16149 16224 16226
intro 16227
gen 16228
mp 16152 16170 16229
gen 16230
mp 66 16147 16231
intro 16232
* 54 195
= 16234 195
imp 59 16235
all 16236
* 54 1
= 16238 1
ind 59
mul0 54
law 16241
mp 16239 16240 16242
* 54 9
= 16244 0
+ 1386 54
= 16246 0
s 2355
+ 1386 1
s 16249
= 16250 0
s 58
s 1386
= 16253 195
refl 16252
law 16255
subst 16254 58 0 1042 16256
= 16250 195
add0 58
law 16259
refl 16248
law 16261
subst 16258 2355 58 16260 16262
subst 16251 16252 195 16257 16263
addS 58 1
law 16265
subst 16247 16248 195 16264 16266
mulS 54 0
law 16268
subst 16245 1891 195 16267 16269
intro 16270
gen 16271
mp 16237 16243 16272
mp 60 16233 16273
intro 16274
= 14789 0
+ 15958 0
+ 11269 8
= 16278 0
= 16278 16
refl 16277
law 16281
subst 16280 15958 1 15962 16282
subst 16279 5 0 10631 16283
mulS 0 1
law 16285
subst 16276 16277 0 16284 16286
gen 16287
mp 57 16275 16288
intro 16289
* 1 195
= 16291 1
imp 52 16292
all 16293
* 1 1
= 16295 1
ind 52
mul0 1
law 16298
mp 16296 16297 16299
* 1 9
= 16301 0
+ 620 1
= 16303 0
add0 51
law 16305
subst 16304 51 1 1042 16306
mulS 1 0
law 16308
subst 16302 2724 1 16307 16309
intro 16310
gen 16311
mp 16294 16300 16312
mp 53 16290 16313
intro 16314
= 115 28
imp 16316 11097
= 130 11
imp 16318 7659
all 16319
spec 43 20 1042
spec 16320 8 16321
spec 16317 0 16322
= 373 0
spec 17 8 10647
subst 16324 16 11 16325 1042
subst 13735 45 11 16326 13043
mp 39 16323 16327
intro 16328
gen 16329
gen 16330
gen 16331
mp 50 16315 16332
intro 16333
+ 20 195
= 16335 15093
imp 16336 40
imp 41 16337
all 16338
= 3849 2
imp 16340 106
ind 41
subst 15927 2 0 3724 1042
subst 545 3849 0 16343 13868
intro 16344
mp 16341 16342 16345
= 15187 12
inj 28 11
law 16348
+ 114 9
= 16350 0
subst 16351 15093 12 16095 1042
= 0 16350
addS 20 0
law 16354
refl 16335
law 16356
subst 16353 16335 15187 16355 16357
subst 15190 16335 12 16352 16358
mp 16347 16349 16359
mp 39 1042 16360
intro 16361
intro 16362
gen 16363
mp 16339 16346 16364
gen 16365
gen 16366
mp 44 16334 16367
intro 16368
+ 114 21
= 16370 0
+ 339 8
= 16372 0
+ 1304 0
+ 20 115
= 356 16375
spec 15314 20 15315
spec 16376 0 16377
= 16372 16
refl 22
law 16380
subst 16379 21 1304 13482 16381
subst 16373 16374 34 16378 16382
= 0 16372
+ 339 0
+ 114 28
= 16385 16386
spec 14054 8 14055
spec 16387 0 16388
subst 16384 22 23 16389 16381
subst 16371 22 34 16383 16390
gen 16391
gen 16392
gen 16393
mp 38 16369 16394
intro 16395
+ 20 16
+ 137 20
= 0 16398
spec 14054 0 14055
spec 15313 8 16400
refl 29
law 16402
subst 16399 29 16397 16401 16403
= 16370 115
refl 23
law 16406
subst 16405 11 16 14367 16407
subst 16371 16397 29 16404 16408
subst 16373 23 29 16409 16389
gen 16410
gen 16411
gen 16412
mp 33 16396 16413
intro 16414
+ 21 195
+ 20 15093
= 16416 16417
imp 24 16418
all 16419
+ 11 1
+ 8 2
= 16421 16422
ind 24
+ 21 1
= 16425 0
= 21 28
= 0 3849
refl 2
law 16429
subst 16428 2 0 3724 16430
subst 16427 0 2 16431 13870
add0 11
law 16433
subst 16426 11 16422 16432 16434
mp 16423 16424 16435
+ 339 9
= 16437 0
s 22
s 16372
= 16440 0
s 23
s 16370
= 16443 0
+ 20 12
+ 114 16048
= 16446 115
= 0 15107
subst 16448 15093 12 16095 15164
refl 16445
law 16450
subst 16447 12 15093 16449 16451
= 0 16446
addS 20 11
law 16454
subst 16453 16445 16442 16455 16451
subst 16444 16445 16417 16452 16456
= 16440 195
refl 16439
law 16459
subst 16458 22 23 1042 16460
subst 16441 16442 16417 16457 16461
addS 21 0
law 16463
subst 16438 16439 16417 16462 16464
intro 16465
gen 16466
mp 16420 16436 16467
gen 16468
gen 16469
mp 27 16415 16470
intro 16471
+ 195 8
= 15093 16473
imp 17 16474
all 16475
= 2 5
ind 17
= 0 3843
refl 5
law 16480
subst 16479 5 0 10631 16481
subst 15925 0 5 16482 3724
mp 16477 16478 16483
= 16048 0
s 16
+ 9 20
= 0 16487
spec 14 0 1042
spec 13 8 16489
refl 16473
law 16491
subst 16488 16473 16486 16490 16492
= 16048 195
refl 12
law 16495
subst 16494 11 16 1042 16496
subst 16485 16486 16473 16493 16497
subst 15108 12 16473 16498 16095
intro 16499
gen 16500
mp 16476 16484 16501
gen 16502
mp 19 16472 16503
intro 16504
+ 9 195
s 15093
= 16506 16507
imp 13 16508
all 16509
+ 195 1
= 16511 10652
ind 13
+ 9 1
= 16514 0
subst 15048 0 2 16431 15070
add0 195
law 16517
subst 16515 195 10652 16516 16518
mp 16512 16513 16519
+ 170 9
= 16521 0
s 10
s 15109
= 16524 0
s 12
s 16048
= 16527 195
refl 16526
law 16529
subst 16528 12 15093 16449 16530
= 16524 195
refl 16523
law 16533
subst 16532 10 12 1042 16534
subst 16525 16526 16507 16531 16535
addS 9 0
law 16537
subst 16522 16523 16507 16536 16538
intro 16539
gen 16540
mp 16510 16520 16541
gen 16542
mp 15 16505 16543
intro 16544
+ 1 195
= 16546 195
imp 6 16547
all 16548
ind 6
mp 2299 16550 3730
+ 1 9
= 16552 0
s 5
s 3843
= 16555 195
refl 16554
law 16557
subst 16556 5 0 1042 16558
addS 1 0
law 16560
subst 16553 16554 195 16559 16561
intro 16562
gen 16563
mp 16549 16551 16564
mp 7 16545 16565
intro 16566
gen 3724
mp 4 16567 16568"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 9
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 8
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 11
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 1
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 9 result2
    (link Peanis.Theory.pa target part2.rest 8 result3
    (link Peanis.Theory.pa target part3.rest 11 result4
    (link Peanis.Theory.pa target part4.rest 1 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n1 + n4) + (Nat.succ 0)) = n0) → (((n2 + n3) = n0) → ((((n6 + n7) + (Nat.succ 0)) = n0) → (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → ((((n0 * n5) + n6) = (n1 + n2)) → (((((n0 = 0) → (n8 = (n3 + n4))) → ((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = n0) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n0) → False)) → False) → (((∀ n9 : Nat, ((((n0 * n9) + n8) = (n3 + n4)) → False)) → False) → False)) → False)) → False)) → False) → (n8 = n7)))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((n1 + n4) + (Nat.succ 0)) = n0) → (((n2 + n3) = n0) → ((((n6 + n7) + (Nat.succ 0)) = n0) → ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → ((((n0 * n5) + n6) = (n1 + n2)) → ((((n0 = 0) → (n8 = (n3 + n4))) ∧ ((∃ n9 : Nat, (((Nat.succ 0) + n9) = n0)) → ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n0)) ∧ (∃ n9 : Nat, (((n0 * n9) + n8) = (n3 + n4)))))) → (n8 = n7)))))))))))))))) :=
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
