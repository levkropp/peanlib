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
v n6
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n4
s 11
+ 12 2
= 13 5
imp 14 7
all 15
imp 16 7
v n2
s 18
+ 19 2
= 20 5
imp 21 7
all 22
imp 23 7
v n3
+ 25 18
= 26 1
z
= 1 28
s 28
= 25 30
imp 29 31
+ 30 2
= 33 5
imp 34 7
all 35
imp 36 7
* 5 2
+ 38 11
= 39 30
imp 40 7
all 41
imp 42 7
imp 43 7
imp 17 44
imp 45 7
imp 37 46
imp 47 7
imp 32 48
imp 49 7
v n1
+ 18 11
= 51 52
imp 29 53
+ 38 18
+ 25 0
= 55 56
imp 57 7
all 58
imp 59 7
imp 60 7
imp 24 61
imp 62 7
imp 37 63
imp 64 7
imp 54 65
imp 66 7
= 33 0
imp 68 7
all 69
imp 70 7
= 33 11
imp 71 72
+ 0 2
= 74 30
imp 75 7
all 76
imp 77 7
= 2 28
imp 78 79
imp 80 7
imp 73 81
imp 82 7
= 11 28
= 51 0
imp 84 85
imp 84 7
= 51 2
imp 87 88
imp 89 7
imp 86 90
imp 91 7
imp 83 92
imp 67 93
imp 50 94
imp 27 95
imp 24 96
imp 17 97
imp 10 98
all 99
all 100
all 101
all 102
all 103
all 104"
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
= 11 8
bot
imp 85 86
all 87
imp 88 86
all 89
= 5 8
imp 91 86
all 92
imp 93 86
all 94
= 8 0
= 28 8
imp 97 86
all 98
imp 99 86
imp 96 100
all 101
all 102
v n3
+ 104 0
= 105 20
imp 106 86
all 107
imp 108 86
= 105 8
imp 110 86
all 111
imp 112 86
imp 100 113
imp 109 114
all 115
all 116
all 117
v n4
+ 119 0
= 120 104
imp 121 86
all 122
imp 123 86
+ 119 20
+ 125 0
+ 104 8
= 126 127
imp 128 86
all 129
imp 130 86
imp 100 131
imp 124 132
all 133
all 134
all 135
all 136
* 119 20
+ 138 0
* 104 8
= 139 140
imp 141 86
all 142
imp 143 86
imp 100 144
imp 124 145
all 146
all 147
all 148
all 149
s 20
+ 151 0
= 152 9
imp 153 86
all 154
imp 155 86
imp 100 156
all 157
all 158
= 10 8
imp 160 86
all 161
imp 162 86
imp 163 86
all 164
= 152 8
imp 166 86
all 167
imp 168 86
imp 96 86
imp 169 170
all 171
all 172
= 0 1
imp 174 86
s 0
= 8 176
imp 177 86
all 178
imp 179 86
imp 175 180
all 181
imp 100 86
= 11 20
imp 184 86
all 185
imp 186 86
imp 183 187
all 188
all 189
imp 170 169
imp 100 191
all 192
all 193
imp 187 96
imp 100 195
all 196
all 197
= 10 20
imp 199 86
all 200
imp 201 86
imp 183 202
all 203
all 204
imp 169 86
imp 206 187
all 207
all 208
= 104 8
= 20 0
+ 104 20
= 212 11
imp 211 213
imp 210 214
all 215
all 216
all 217
all 218
+ 54 0
= 176 220
all 221
* 1 20
+ 223 0
= 8 224
imp 96 225
all 226
all 227
all 228
v n6
v n5
+ 230 231
= 232 20
+ 119 104
= 234 8
* 230 0
+ 236 119
* 231 0
+ 238 104
+ 237 239
+ 73 8
= 240 241
imp 235 242
imp 233 243
all 244
all 245
all 246
all 247
all 248
all 249
all 250
= 220 8
imp 252 86
all 253
imp 254 86
imp 255 180
all 256
s 119
+ 258 0
s 231
= 259 260
imp 261 86
all 262
imp 263 86
* 258 8
+ 265 104
= 266 231
* 258 0
+ 268 20
= 269 231
imp 270 187
imp 267 271
imp 264 272
all 273
all 274
all 275
all 276
all 277
all 278
s 104
+ 280 0
= 281 231
imp 282 86
all 283
imp 284 86
* 119 104
+ 286 20
= 287 231
imp 288 86
imp 285 289
imp 290 86
= 10 231
imp 292 86
all 293
imp 294 86
* 119 8
+ 296 0
= 297 231
imp 298 86
imp 295 299
imp 300 86
imp 211 86
imp 210 302
imp 303 86
imp 301 304
imp 291 305
all 306
all 307
all 308
all 309
all 310
all 311
= 20 1
= 8 104
imp 313 314
= 220 104
imp 316 86
all 317
imp 318 86
= 152 104
imp 320 86
all 321
imp 322 86
* 104 0
+ 324 20
= 325 119
imp 326 86
all 327
imp 328 86
imp 329 86
imp 323 330
imp 331 86
imp 319 332
imp 333 86
imp 315 334
imp 335 86
= 0 104
imp 313 337
= 10 104
imp 339 86
all 340
imp 341 86
+ 324 8
= 343 119
imp 344 86
all 345
imp 346 86
imp 347 86
imp 342 348
imp 349 86
imp 319 350
imp 351 86
imp 338 352
imp 353 86
imp 354 96
imp 336 355
all 356
all 357
all 358
all 359
= 119 1
imp 361 86
imp 362 96
= 8 231
imp 361 364
hyp
= 220 230
imp 367 86
all 368
imp 369 86
imp 370 86
+ 230 0
= 372 1
imp 373 86
all 374
imp 375 86
= 372 20
imp 377 86
all 378
imp 379 86
= 28 230
imp 381 86
all 382
imp 383 86
= 11 104
imp 385 86
all 386
imp 387 86
imp 388 211
imp 113 389
spec 197 8 366
spec 390 231 391
s 230
+ 393 0
= 394 20
imp 395 86
all 396
imp 397 86
imp 398 86
v n7
s 400
+ 401 0
= 402 8
imp 403 86
all 404
imp 405 86
imp 406 86
= 11 400
imp 408 86
all 409
imp 410 86
imp 407 411
spec 208 231 366
spec 412 8 413
+ 393 20
s 415
+ 416 0
= 417 415
imp 418 86
all 419
imp 420 86
+ 260 8
spec 164 422 366
+ 151 393
+ 424 0
= 425 415
imp 426 86
all 427
imp 428 86
= 417 424
imp 430 86
all 431
imp 432 86
+ 401 104
s 434
+ 435 0
+ 280 401
= 436 437
imp 438 86
all 439
imp 440 86
+ 437 0
= 442 8
imp 443 86
all 444
imp 445 86
= 436 8
imp 447 86
all 448
imp 449 86
imp 446 450
imp 441 451
v n8
s 453
+ 454 119
s 455
+ 456 0
= 457 20
imp 458 86
all 459
imp 460 86
= 457 8
imp 462 86
all 463
imp 464 86
imp 100 465
imp 461 466
all 467
+ 9 260
s 422
spec 117 470 366
spec 468 469 471
spec 452 422 472
+ 470 1
= 474 469
spec 431 1 366
+ 416 1
= 477 0
* 54 8
* 1 104
* 1 119
* 54 231
s 54
+ 482 483
+ 481 484
+ 480 485
+ 223 486
+ 479 487
+ 51 488
= 0 424
= 424 0
* 1 231
+ 492 54
+ 481 493
+ 480 494
+ 223 495
+ 479 496
+ 51 497
* 1 8
+ 482 54
+ 481 500
+ 480 501
+ 223 502
+ 499 503
+ 51 504
+ 498 505
+ 497 504
= 507 488
+ 1 1
= 509 1
* 54 20
* 1 230
+ 512 54
+ 492 513
+ 481 514
+ 480 515
+ 511 516
* 54 230
+ 518 54
+ 492 519
+ 481 520
+ 480 521
+ 223 522
+ 517 523
+ 518 483
+ 492 525
+ 481 526
+ 480 527
+ 511 528
= 524 529
+ 51 517
+ 51 523
+ 531 532
+ 51 529
= 533 534
imp 530 535
imp 510 536
* 54 104
* 1 400
+ 539 54
+ 512 540
+ 492 541
+ 481 542
+ 538 543
* 54 400
+ 545 54
+ 512 546
+ 492 547
+ 481 548
+ 480 549
+ 544 550
= 551 8
+ 51 544
+ 51 550
+ 553 554
+ 51 8
= 555 556
imp 552 557
imp 510 558
all 559
= 509 20
* 54 119
* 1 453
+ 563 54
+ 539 564
+ 512 565
+ 492 566
+ 562 567
* 54 453
+ 569 54
+ 539 570
+ 512 571
+ 492 572
+ 481 573
+ 568 574
= 575 8
+ 51 568
+ 51 574
+ 577 578
= 579 241
imp 576 580
imp 561 581
all 582
all 583
v n9
* 1 585
+ 586 54
+ 563 587
+ 539 588
+ 512 589
+ 482 590
+ 591 104
= 592 8
+ 51 591
+ 51 104
+ 594 595
= 596 241
imp 593 597
imp 561 598
all 599
all 600
all 601
+ 51 119
+ 603 595
= 604 241
imp 235 605
imp 561 606
all 607
all 608
all 609
all 610
+ 1 231
= 612 20
+ 603 239
= 614 241
imp 235 615
imp 613 616
all 617
all 618
all 619
all 620
all 621
spec 250 1 366
spec 622 1 623
spec 611 497 624
spec 602 504 625
spec 584 1 626
spec 560 488 627
spec 537 0 628
spec 3 1 366
mp 510 629 630
+ 496 503
= 632 487
+ 54 1
= 634 54
+ 516 522
= 636 528
+ 58 516
+ 51 522
+ 638 639
+ 58 528
= 640 641
imp 637 642
imp 635 643
+ 543 549
= 645 8
+ 58 543
+ 51 549
+ 647 648
+ 58 8
= 649 650
imp 646 651
imp 635 652
all 653
= 634 20
+ 567 573
= 656 8
+ 58 567
+ 51 573
+ 658 659
= 660 241
imp 657 661
imp 655 662
all 663
all 664
+ 590 104
= 666 8
+ 58 590
+ 668 595
= 669 241
imp 667 670
imp 655 671
all 672
all 673
all 674
+ 58 119
+ 676 595
= 677 241
imp 235 678
imp 655 679
all 680
all 681
all 682
all 683
+ 54 231
= 685 20
+ 676 239
= 687 241
imp 235 688
imp 686 689
all 690
all 691
all 692
all 693
all 694
spec 250 54 366
spec 695 1 696
spec 684 496 697
spec 675 503 698
spec 665 54 699
spec 654 487 700
spec 644 8 701
spec 3 54 366
mp 635 702 703
+ 495 502
= 705 486
+ 515 521
= 707 527
+ 51 515
+ 51 521
+ 709 710
+ 51 527
= 711 712
imp 708 713
imp 510 714
+ 542 548
= 716 8
+ 51 542
+ 51 548
+ 718 719
= 720 556
imp 717 721
imp 510 722
all 723
+ 566 572
= 725 8
+ 51 566
+ 51 572
+ 727 728
= 729 241
imp 726 730
imp 561 731
all 732
all 733
+ 589 104
= 735 8
+ 51 589
+ 737 595
= 738 241
imp 736 739
imp 561 740
all 741
all 742
all 743
spec 611 495 624
spec 744 502 745
spec 734 1 746
spec 724 486 747
spec 715 20 748
mp 510 749 630
+ 494 501
= 751 485
+ 514 520
= 753 526
+ 51 514
+ 51 520
+ 755 756
+ 51 526
= 757 758
imp 754 759
imp 510 760
+ 541 547
= 762 8
+ 51 541
+ 51 547
+ 764 765
= 766 556
imp 763 767
imp 510 768
all 769
+ 565 571
= 771 8
+ 51 565
+ 51 571
+ 773 774
= 775 241
imp 772 776
imp 561 777
all 778
all 779
+ 588 104
= 781 8
+ 51 588
+ 783 595
= 784 241
imp 782 785
imp 561 786
all 787
all 788
all 789
spec 611 494 624
spec 790 501 791
spec 780 1 792
spec 770 485 793
spec 761 104 794
mp 510 795 630
+ 493 500
= 797 484
+ 513 519
= 799 525
+ 51 513
+ 51 519
+ 801 802
+ 51 525
= 803 804
imp 800 805
imp 510 806
+ 540 546
= 808 8
+ 51 540
+ 51 546
+ 810 811
= 812 556
imp 809 813
imp 510 814
all 815
+ 564 570
= 817 8
+ 51 564
+ 51 570
+ 819 820
= 821 241
imp 818 822
imp 561 823
all 824
all 825
+ 587 104
= 827 8
+ 51 587
+ 829 595
= 830 241
imp 828 831
imp 561 832
all 833
all 834
all 835
spec 611 493 624
spec 836 500 837
spec 826 1 838
spec 816 484 839
spec 807 119 840
mp 510 841 630
+ 54 54
= 843 483
+ 1 54
= 845 54
+ 51 54
+ 58 54
+ 847 848
+ 58 483
= 849 850
imp 844 851
imp 846 852
= 843 8
= 849 650
imp 854 855
imp 846 856
all 857
= 845 20
= 849 241
imp 854 860
imp 859 861
all 862
all 863
+ 54 104
= 865 8
+ 58 104
+ 847 867
= 868 241
imp 866 869
imp 859 870
all 871
all 872
all 873
+ 603 867
= 875 241
imp 235 876
imp 859 877
all 878
all 879
all 880
all 881
spec 622 54 623
spec 882 54 883
spec 874 54 884
spec 864 54 885
spec 858 483 886
spec 853 231 887
spec 6 54 366
mp 846 888 889
= 843 0
s 634
= 892 176
refl 892
law 894
subst 893 634 54 703 895
addS 54 1
law 897
subst 891 892 483 896 898
mp 844 890 899
mp 798 842 900
mp 752 796 901
mp 706 750 902
mp 633 704 903
mp 508 631 904
= 260 505
= 9 498
+ 499 517
= 151 908
= 393 0
+ 908 0
= 424 911
imp 910 912
imp 909 913
= 280 8
= 401 0
= 437 11
imp 916 917
imp 915 918
all 919
= 258 8
+ 258 20
= 922 11
imp 211 923
imp 921 924
all 925
all 926
spec 218 9 366
spec 927 260 928
spec 920 498 929
spec 914 505 930
= 151 0
+ 54 8
+ 54 20
= 934 0
+ 499 496
+ 51 936
+ 492 1
+ 481 938
+ 480 939
+ 223 940
+ 479 941
+ 51 942
+ 937 943
+ 936 942
= 945 497
+ 223 516
+ 512 1
+ 492 948
+ 481 949
+ 480 950
+ 511 951
+ 947 952
= 953 517
+ 51 947
+ 51 952
+ 955 956
= 957 531
imp 954 958
imp 510 959
+ 480 543
+ 539 1
+ 512 962
+ 492 963
+ 481 964
+ 538 965
+ 961 966
= 967 8
+ 51 961
+ 51 966
+ 969 970
= 971 556
imp 968 972
imp 510 973
all 974
+ 481 567
+ 563 1
+ 539 977
+ 512 978
+ 492 979
+ 562 980
+ 976 981
= 982 8
+ 51 976
+ 51 981
+ 984 985
= 986 241
imp 983 987
imp 561 988
all 989
all 990
+ 492 590
+ 992 104
= 993 8
+ 51 992
+ 995 595
= 996 241
imp 994 997
imp 561 998
all 999
all 1000
all 1001
spec 611 936 624
spec 1002 942 1003
spec 991 1 1004
spec 975 497 1005
spec 960 0 1006
mp 510 1007 630
+ 496 941
= 1009 496
+ 516 951
= 1011 516
+ 51 516
+ 58 951
+ 1013 1014
= 1015 638
imp 1012 1016
imp 846 1017
+ 543 965
= 1019 8
+ 51 543
+ 58 965
+ 1021 1022
= 1023 650
imp 1020 1024
imp 846 1025
all 1026
+ 567 980
= 1028 8
+ 51 567
+ 58 980
+ 1030 1031
= 1032 241
imp 1029 1033
imp 859 1034
all 1035
all 1036
+ 51 590
+ 1038 867
= 1039 241
imp 667 1040
imp 859 1041
all 1042
all 1043
all 1044
spec 882 496 883
spec 1045 941 1046
spec 1037 54 1047
spec 1027 496 1048
spec 1018 8 1049
mp 846 1050 889
+ 495 940
= 1052 495
+ 515 950
= 1054 515
+ 51 950
+ 709 1056
= 1057 709
imp 1055 1058
imp 510 1059
+ 542 964
= 1061 8
+ 51 964
+ 718 1063
= 1064 556
imp 1062 1065
imp 510 1066
all 1067
+ 566 979
= 1069 8
+ 51 979
+ 727 1071
= 1072 241
imp 1070 1073
imp 561 1074
all 1075
all 1076
spec 744 940 745
spec 1077 1 1078
spec 1068 495 1079
spec 1060 20 1080
mp 510 1081 630
+ 494 939
= 1083 494
+ 514 949
= 1085 514
+ 51 949
+ 755 1087
= 1088 755
imp 1086 1089
imp 510 1090
+ 541 963
= 1092 8
+ 51 963
+ 764 1094
= 1095 556
imp 1093 1096
imp 510 1097
all 1098
+ 565 978
= 1100 8
+ 51 978
+ 773 1102
= 1103 241
imp 1101 1104
imp 561 1105
all 1106
all 1107
spec 790 939 791
spec 1108 1 1109
spec 1099 494 1110
spec 1091 104 1111
mp 510 1112 630
+ 493 938
= 1114 493
+ 513 948
= 1116 513
+ 51 948
+ 801 1118
= 1119 801
imp 1117 1120
imp 510 1121
+ 540 962
= 1123 8
+ 51 962
+ 810 1125
= 1126 556
imp 1124 1127
imp 510 1128
all 1129
+ 564 977
= 1131 8
+ 51 977
+ 819 1133
= 1134 241
imp 1132 1135
imp 561 1136
all 1137
all 1138
spec 836 938 837
spec 1139 1 1140
spec 1130 493 1141
spec 1122 119 1142
mp 510 1143 630
+ 51 1
+ 847 1145
= 1146 847
imp 635 1147
imp 510 1148
= 634 8
= 1146 556
imp 1150 1151
imp 510 1152
all 1153
= 1146 241
imp 1150 1155
imp 561 1156
all 1157
all 1158
+ 847 595
= 1160 241
imp 866 1161
imp 561 1162
all 1163
all 1164
all 1165
spec 611 54 624
spec 1166 1 1167
spec 1159 1 1168
spec 1154 54 1169
spec 1149 231 1170
mp 510 1171 630
mp 635 1172 703
mp 1115 1144 1173
mp 1084 1113 1174
mp 1053 1082 1175
mp 1010 1051 1176
mp 946 1008 1177
= 8 943
= 54 937
+ 499 947
= 54 1181
+ 1181 0
= 934 1183
imp 211 1184
imp 1182 1185
= 54 8
= 104 0
= 865 11
imp 1188 1189
imp 1187 1190
all 1191
= 934 11
imp 211 1193
imp 1187 1194
all 1195
all 1196
spec 218 54 366
spec 1197 8 1198
spec 1192 937 1199
spec 1186 943 1200
= 54 936
= 54 0
+ 499 0
= 54 1204
imp 1203 1205
spec 228 0 366
spec 227 54 1207
spec 1206 936 1208
= 54 496
= 54 224
imp 1203 1211
+ 480 0
= 8 1213
imp 96 1214
all 1215
spec 228 8 366
spec 1216 54 1217
spec 1212 496 1218
= 54 495
= 54 1213
imp 1203 1221
+ 481 0
= 8 1223
imp 96 1224
all 1225
spec 228 20 366
spec 1226 54 1227
spec 1222 495 1228
= 54 494
= 54 1223
imp 1203 1231
+ 492 0
= 8 1233
imp 96 1234
all 1235
spec 228 104 366
spec 1236 54 1237
spec 1232 494 1238
= 54 493
= 54 1233
imp 1203 1241
+ 512 0
= 8 1243
imp 96 1244
all 1245
spec 228 119 366
spec 1246 54 1247
spec 1242 493 1248
= 54 54
= 54 1243
imp 1203 1251
+ 539 0
= 8 1253
imp 96 1254
all 1255
spec 228 231 366
spec 1256 54 1257
spec 1252 54 1258
refl 54
law 1260
mp 1250 1259 1261
mp 1240 1249 1262
mp 1230 1239 1263
mp 1220 1229 1264
mp 1210 1219 1265
mp 1202 1209 1266
mp 1180 1201 1267
+ 499 952
= 0 1269
= 1269 0
+ 1 8
spec 6 8 366
+ 1 942
+ 1 952
= 1275 5
= 952 0
+ 8 1
add0 8
law 1279
+ 8 941
+ 20 951
= 1282 28
= 951 0
add0 1
law 1285
+ 1 940
+ 1 950
= 1288 5
= 950 0
+ 1 939
+ 1 949
= 1292 5
= 949 0
+ 1 938
+ 1 948
= 1296 5
= 948 0
= 948 2
spec 52 231 366
refl 938
law 1301
subst 1299 492 1 1300 1302
subst 1298 509 1 1286 1303
refl 1295
law 1305
subst 1297 938 1 1304 1306
+ 0 948
= 949 1308
spec 52 119 366
refl 939
law 1311
subst 1309 481 1 1310 1312
subst 1294 1295 509 1307 1313
subst 1294 509 1 1286 1314
refl 1291
law 1316
subst 1293 939 1 1315 1317
+ 0 949
= 950 1319
spec 52 104 366
refl 940
law 1322
subst 1320 480 1 1321 1323
subst 1290 1291 509 1318 1324
subst 1290 509 1 1286 1325
refl 1287
law 1327
subst 1289 940 1 1326 1328
+ 0 950
= 951 1330
spec 52 20 366
refl 941
law 1333
subst 1331 223 1 1332 1334
subst 1284 1287 509 1329 1335
subst 1284 509 1 1286 1336
refl 1281
law 1338
subst 1283 941 1 1337 1339
+ 0 951
= 952 1341
spec 59 8 366
refl 942
law 1344
subst 1342 479 8 1343 1345
subst 1277 1281 1278 1340 1346
subst 1277 1278 8 1280 1347
refl 1274
law 1349
subst 1276 942 8 1348 1350
+ 0 952
= 1269 1352
spec 52 0 366
refl 943
law 1355
subst 1353 51 1 1354 1356
subst 1271 1274 1272 1351 1357
subst 1271 1272 8 1273 1358
subst 1270 943 8 1359 1356
mp 1179 1268 1360
subst 935 944 498 1178 1361
spec 221 8 366
subst 932 933 498 1362 1363
mp 907 931 1364
+ 54 230
= 1366 0
+ 482 1
+ 481 1368
+ 480 1369
+ 223 1370
+ 499 1371
+ 51 1372
+ 937 1373
+ 936 1372
= 1375 504
+ 518 1
+ 492 1377
+ 481 1378
+ 480 1379
+ 223 1380
+ 947 1381
= 1382 523
+ 51 1381
+ 955 1384
= 1385 532
imp 1383 1386
imp 510 1387
+ 545 1
+ 512 1389
+ 492 1390
+ 481 1391
+ 480 1392
+ 961 1393
= 1394 8
+ 51 1393
+ 969 1396
= 1397 556
imp 1395 1398
imp 510 1399
all 1400
+ 569 1
+ 539 1402
+ 512 1403
+ 492 1404
+ 481 1405
+ 976 1406
= 1407 8
+ 51 1406
+ 984 1409
= 1410 241
imp 1408 1411
imp 561 1412
all 1413
all 1414
spec 1002 1372 1003
spec 1415 1 1416
spec 1401 504 1417
spec 1388 0 1418
mp 510 1419 630
+ 496 1371
= 1421 503
+ 516 1380
= 1423 522
+ 51 1380
+ 1013 1425
= 1426 639
imp 1424 1427
imp 510 1428
+ 543 1392
= 1430 8
+ 51 1392
+ 1021 1432
= 1433 556
imp 1431 1434
imp 510 1435
all 1436
+ 567 1405
= 1438 8
+ 51 1405
+ 1030 1440
= 1441 241
imp 1439 1442
imp 561 1443
all 1444
all 1445
+ 1038 595
= 1447 241
imp 667 1448
imp 561 1449
all 1450
all 1451
all 1452
spec 611 496 624
spec 1453 1371 1454
spec 1446 1 1455
spec 1437 503 1456
spec 1429 8 1457
mp 510 1458 630
+ 495 1370
= 1460 502
+ 515 1379
= 1462 521
+ 51 1379
+ 709 1464
= 1465 710
imp 1463 1466
imp 510 1467
+ 542 1391
= 1469 8
+ 51 1391
+ 718 1471
= 1472 556
imp 1470 1473
imp 510 1474
all 1475
+ 566 1404
= 1477 8
+ 51 1404
+ 727 1479
= 1480 241
imp 1478 1481
imp 561 1482
all 1483
all 1484
spec 744 1370 745
spec 1485 1 1486
spec 1476 502 1487
spec 1468 20 1488
mp 510 1489 630
+ 494 1369
= 1491 501
+ 514 1378
= 1493 520
+ 51 1378
+ 755 1495
= 1496 756
imp 1494 1497
imp 510 1498
+ 541 1390
= 1500 8
+ 51 1390
+ 764 1502
= 1503 556
imp 1501 1504
imp 510 1505
all 1506
+ 565 1403
= 1508 8
+ 51 1403
+ 773 1510
= 1511 241
imp 1509 1512
imp 561 1513
all 1514
all 1515
spec 790 1369 791
spec 1516 1 1517
spec 1507 501 1518
spec 1499 104 1519
mp 510 1520 630
+ 493 1368
= 1522 500
+ 513 1377
= 1524 519
+ 51 1377
+ 801 1526
= 1527 802
imp 1525 1528
imp 510 1529
+ 540 1389
= 1531 8
+ 51 1389
+ 810 1533
= 1534 556
imp 1532 1535
imp 510 1536
all 1537
+ 564 1402
= 1539 8
+ 51 1402
+ 819 1541
= 1542 241
imp 1540 1543
imp 561 1544
all 1545
all 1546
spec 836 1368 837
spec 1547 1 1548
spec 1538 500 1549
spec 1530 119 1550
mp 510 1551 630
+ 58 1
+ 847 1553
= 1554 848
imp 635 1555
imp 846 1556
= 1554 650
imp 1150 1558
imp 846 1559
all 1560
= 1554 241
imp 1150 1562
imp 859 1563
all 1564
all 1565
spec 874 1 884
spec 1566 54 1567
spec 1561 54 1568
spec 1557 231 1569
mp 846 1570 889
mp 635 1571 703
mp 1523 1552 1572
mp 1492 1521 1573
mp 1461 1490 1574
mp 1422 1459 1575
mp 1376 1420 1576
= 231 1373
= 230 0
= 1366 1183
imp 1579 1580
imp 1182 1581
= 400 0
+ 54 400
= 1584 11
imp 1583 1585
imp 1187 1586
all 1587
spec 1197 231 1198
spec 1588 937 1589
spec 1582 1373 1590
mp 1180 1591 1267
+ 499 1381
= 0 1593
= 1593 0
spec 6 231 366
+ 1 1372
+ 1 1381
= 1598 5
= 1381 0
+ 1 1371
+ 1 1380
= 1602 5
= 1380 0
+ 1 1370
+ 1 1379
= 1606 5
= 1379 0
+ 1 1369
+ 1 1378
= 1610 5
= 1378 0
+ 1 1368
+ 1 1377
= 1614 5
= 1377 0
+ 231 1
add0 231
law 1618
= 1377 2
spec 59 231 366
refl 1368
law 1622
subst 1620 482 231 1621 1623
subst 1616 1617 231 1619 1624
refl 1613
law 1626
subst 1615 1368 231 1625 1627
+ 0 1377
= 1378 1629
refl 1369
law 1631
subst 1630 481 1 1310 1632
subst 1612 1613 612 1628 1633
subst 1612 612 231 1596 1634
refl 1609
law 1636
subst 1611 1369 231 1635 1637
+ 0 1378
= 1379 1639
refl 1370
law 1641
subst 1640 480 1 1321 1642
subst 1608 1609 612 1638 1643
subst 1608 612 231 1596 1644
refl 1605
law 1646
subst 1607 1370 231 1645 1647
+ 0 1379
= 1380 1649
refl 1371
law 1651
subst 1650 223 1 1332 1652
subst 1604 1605 612 1648 1653
subst 1604 612 231 1596 1654
refl 1601
law 1656
subst 1603 1371 231 1655 1657
+ 0 1380
= 1381 1659
spec 52 8 366
refl 1372
law 1662
subst 1660 499 1 1661 1663
subst 1600 1601 612 1658 1664
subst 1600 612 231 1596 1665
refl 1597
law 1667
subst 1599 1372 231 1666 1668
+ 0 1381
= 1593 1670
refl 1373
law 1672
subst 1671 51 1 1354 1673
subst 1595 1597 612 1669 1674
subst 1595 612 231 1596 1675
subst 1594 1373 231 1676 1673
mp 1578 1592 1677
subst 1367 1374 505 1577 1678
spec 221 231 366
subst 910 685 505 1679 1680
mp 906 1365 1681
subst 491 506 489 905 1682
refl 469
law 1684
subst 490 469 489 1683 1685
+ 499 941
+ 51 1687
+ 489 1688
+ 488 1687
= 1690 488
+ 223 951
+ 529 1692
= 1693 529
+ 51 1692
+ 534 1695
= 1696 534
imp 1694 1697
imp 510 1698
+ 545 483
+ 512 1700
+ 492 1701
+ 481 1702
+ 538 1703
+ 480 965
+ 1704 1705
= 1706 8
+ 51 1704
+ 51 1705
+ 1708 1709
= 1710 556
imp 1707 1711
imp 510 1712
all 1713
+ 569 483
+ 539 1715
+ 512 1716
+ 492 1717
+ 562 1718
+ 481 980
+ 1719 1720
= 1721 8
+ 51 1719
+ 51 1720
+ 1723 1724
= 1725 241
imp 1722 1726
imp 561 1727
all 1728
all 1729
* 54 585
+ 1731 483
+ 563 1732
+ 539 1733
+ 512 1734
+ 482 1735
+ 1736 104
= 1737 8
+ 51 1736
+ 1739 595
= 1740 241
imp 1738 1741
imp 561 1742
all 1743
all 1744
all 1745
spec 611 488 624
spec 1746 1687 1747
spec 1730 1 1748
spec 1714 488 1749
spec 1699 0 1750
mp 510 1751 630
+ 487 941
= 1753 487
+ 528 951
= 1755 528
+ 51 951
+ 641 1757
= 1758 641
imp 1756 1759
imp 635 1760
+ 1703 965
= 1762 8
+ 58 1703
+ 51 965
+ 1764 1765
= 1766 650
imp 1763 1767
imp 635 1768
all 1769
+ 1718 980
= 1771 8
+ 58 1718
+ 51 980
+ 1773 1774
= 1775 241
imp 1772 1776
imp 655 1777
all 1778
all 1779
+ 1735 104
= 1781 8
+ 58 1735
+ 1783 595
= 1784 241
imp 1782 1785
imp 655 1786
all 1787
all 1788
all 1789
spec 684 487 697
spec 1790 941 1791
spec 1780 54 1792
spec 1770 487 1793
spec 1761 8 1794
mp 635 1795 703
+ 486 940
= 1797 486
+ 527 950
= 1799 527
+ 712 1056
= 1801 712
imp 1800 1802
imp 510 1803
+ 1702 964
= 1805 8
+ 51 1702
+ 1807 1063
= 1808 556
imp 1806 1809
imp 510 1810
all 1811
+ 1717 979
= 1813 8
+ 51 1717
+ 1815 1071
= 1816 241
imp 1814 1817
imp 561 1818
all 1819
all 1820
+ 1734 104
= 1822 8
+ 51 1734
+ 1824 595
= 1825 241
imp 1823 1826
imp 561 1827
all 1828
all 1829
all 1830
spec 611 486 624
spec 1831 940 1832
spec 1821 1 1833
spec 1812 486 1834
spec 1804 20 1835
mp 510 1836 630
+ 485 939
= 1838 485
+ 526 949
= 1840 526
+ 758 1087
= 1842 758
imp 1841 1843
imp 510 1844
+ 1701 963
= 1846 8
+ 51 1701
+ 1848 1094
= 1849 556
imp 1847 1850
imp 510 1851
all 1852
+ 1716 978
= 1854 8
+ 51 1716
+ 1856 1102
= 1857 241
imp 1855 1858
imp 561 1859
all 1860
all 1861
+ 1733 104
= 1863 8
+ 51 1733
+ 1865 595
= 1866 241
imp 1864 1867
imp 561 1868
all 1869
all 1870
all 1871
spec 611 485 624
spec 1872 939 1873
spec 1862 1 1874
spec 1853 485 1875
spec 1845 104 1876
mp 510 1877 630
+ 484 938
= 1879 484
+ 525 948
= 1881 525
+ 804 1118
= 1883 804
imp 1882 1884
imp 510 1885
+ 1700 962
= 1887 8
+ 51 1700
+ 1889 1125
= 1890 556
imp 1888 1891
imp 510 1892
all 1893
+ 1715 977
= 1895 8
+ 51 1715
+ 1897 1133
= 1898 241
imp 1896 1899
imp 561 1900
all 1901
all 1902
+ 1732 104
= 1904 8
+ 51 1732
+ 1906 595
= 1907 241
imp 1905 1908
imp 561 1909
all 1910
all 1911
all 1912
spec 611 484 624
spec 1913 938 1914
spec 1903 1 1915
spec 1894 484 1916
spec 1886 119 1917
mp 510 1918 630
+ 483 1
= 1920 483
+ 850 1145
= 1922 850
imp 1921 1923
imp 635 1924
= 1920 8
= 1922 650
imp 1926 1927
imp 635 1928
all 1929
= 1922 241
imp 1926 1931
imp 655 1932
all 1933
all 1934
+ 483 104
= 1936 8
+ 850 595
= 1938 241
imp 1937 1939
imp 655 1940
all 1941
all 1942
all 1943
spec 684 483 697
spec 1944 1 1945
spec 1935 54 1946
spec 1930 483 1947
spec 1925 231 1948
mp 635 1949 703
spec 3 483 366
mp 1921 1950 1951
mp 1880 1919 1952
mp 1839 1878 1953
mp 1798 1837 1954
mp 1754 1796 1955
mp 1691 1752 1956
= 1 1688
= 470 489
+ 499 529
= 416 1960
= 1 0
+ 1960 0
= 477 1963
imp 1962 1964
imp 1961 1965
= 435 8
+ 435 1
= 1968 11
imp 1962 1969
imp 1967 1970
all 1971
= 456 8
+ 456 20
= 1974 11
imp 211 1975
imp 1973 1976
all 1977
all 1978
spec 218 470 366
spec 1979 1 1980
spec 1972 489 1981
spec 1966 1688 1982
= 416 0
+ 54 422
+ 54 415
= 1986 0
+ 479 503
+ 51 1988
+ 937 1989
+ 936 1988
= 1991 488
+ 511 522
+ 947 1993
= 1994 529
+ 51 1993
+ 955 1996
= 1997 534
imp 1995 1998
imp 510 1999
+ 538 549
+ 961 2001
= 2002 8
+ 51 2001
+ 969 2004
= 2005 556
imp 2003 2006
imp 510 2007
all 2008
+ 562 573
+ 976 2010
= 2011 8
+ 51 2010
+ 984 2013
= 2014 241
imp 2012 2015
imp 561 2016
all 2017
all 2018
spec 1002 1988 1003
spec 2019 1 2020
spec 2009 488 2021
spec 2000 0 2022
mp 510 2023 630
+ 58 522
+ 1013 2025
= 2026 641
imp 637 2027
imp 846 2028
+ 58 549
+ 1021 2030
= 2031 650
imp 646 2032
imp 846 2033
all 2034
+ 58 573
+ 1030 2036
= 2037 241
imp 657 2038
imp 859 2039
all 2040
all 2041
spec 1045 503 1046
spec 2042 54 2043
spec 2035 487 2044
spec 2029 8 2045
mp 846 2046 889
mp 633 2047 903
mp 1992 2024 2048
= 422 1989
= 415 0
= 1986 1183
imp 2051 2052
imp 1182 2053
= 434 0
+ 54 434
= 2056 11
imp 2055 2057
imp 1187 2058
all 2059
spec 1197 422 1198
spec 2060 937 2061
spec 2054 1989 2062
mp 1180 2063 1267
+ 505 943
+ 504 942
= 2066 1988
+ 523 952
= 2068 1993
+ 532 956
= 2070 1996
imp 2069 2071
imp 510 2072
+ 550 966
= 2074 8
+ 554 970
= 2076 556
imp 2075 2077
imp 510 2078
all 2079
+ 574 981
= 2081 8
+ 578 985
= 2083 241
imp 2082 2084
imp 561 2085
all 2086
all 2087
+ 1731 54
+ 563 2089
+ 539 2090
+ 512 2091
+ 492 2092
+ 2093 104
= 2094 8
+ 51 2093
+ 2096 595
= 2097 241
imp 2095 2098
imp 561 2099
all 2100
all 2101
all 2102
spec 611 504 624
spec 2103 942 2104
spec 2088 1 2105
spec 2080 1988 2106
spec 2073 0 2107
mp 510 2108 630
+ 503 941
= 2110 503
+ 522 951
= 2112 522
+ 639 1014
= 2114 2025
imp 2113 2115
imp 846 2116
+ 549 965
= 2118 8
+ 648 1022
= 2120 650
imp 2119 2121
imp 846 2122
all 2123
+ 573 980
= 2125 8
+ 659 1031
= 2127 241
imp 2126 2128
imp 859 2129
all 2130
all 2131
+ 2092 104
= 2133 8
+ 51 2092
+ 2135 867
= 2136 241
imp 2134 2137
imp 859 2138
all 2139
all 2140
all 2141
spec 882 503 883
spec 2142 941 2143
spec 2132 54 2144
spec 2124 503 2145
spec 2117 8 2146
mp 846 2147 889
+ 502 940
= 2149 502
+ 521 950
= 2151 521
+ 710 1056
= 2153 710
imp 2152 2154
imp 510 2155
+ 548 964
= 2157 8
+ 719 1063
= 2159 556
imp 2158 2160
imp 510 2161
all 2162
+ 572 979
= 2164 8
+ 728 1071
= 2166 241
imp 2165 2167
imp 561 2168
all 2169
all 2170
+ 2091 104
= 2172 8
+ 51 2091
+ 2174 595
= 2175 241
imp 2173 2176
imp 561 2177
all 2178
all 2179
all 2180
spec 611 502 624
spec 2181 940 2182
spec 2171 1 2183
spec 2163 502 2184
spec 2156 20 2185
mp 510 2186 630
+ 501 939
= 2188 501
+ 520 949
= 2190 520
+ 756 1087
= 2192 756
imp 2191 2193
imp 510 2194
+ 547 963
= 2196 8
+ 765 1094
= 2198 556
imp 2197 2199
imp 510 2200
all 2201
+ 571 978
= 2203 8
+ 774 1102
= 2205 241
imp 2204 2206
imp 561 2207
all 2208
all 2209
+ 2090 104
= 2211 8
+ 51 2090
+ 2213 595
= 2214 241
imp 2212 2215
imp 561 2216
all 2217
all 2218
all 2219
spec 611 501 624
spec 2220 939 2221
spec 2210 1 2222
spec 2202 501 2223
spec 2195 104 2224
mp 510 2225 630
+ 500 938
= 2227 500
+ 519 948
= 2229 519
+ 802 1118
= 2231 802
imp 2230 2232
imp 510 2233
+ 546 962
= 2235 8
+ 811 1125
= 2237 556
imp 2236 2238
imp 510 2239
all 2240
+ 570 977
= 2242 8
+ 820 1133
= 2244 241
imp 2243 2245
imp 561 2246
all 2247
all 2248
+ 2089 104
= 2250 8
+ 51 2089
+ 2252 595
= 2253 241
imp 2251 2254
imp 561 2255
all 2256
all 2257
all 2258
spec 611 500 624
spec 2259 938 2260
spec 2249 1 2261
spec 2241 500 2262
spec 2234 119 2263
mp 510 2264 630
+ 848 1145
= 2266 848
imp 635 2267
imp 635 2268
= 2266 650
imp 1150 2270
imp 635 2271
all 2272
= 2266 241
imp 1150 2274
imp 655 2275
all 2276
all 2277
+ 848 595
= 2279 241
imp 866 2280
imp 655 2281
all 2282
all 2283
all 2284
spec 684 54 697
spec 2285 1 2286
spec 2278 54 2287
spec 2273 54 2288
spec 2269 231 2289
mp 635 2290 703
mp 635 2291 703
mp 2228 2265 2292
mp 2189 2226 2293
mp 2150 2187 2294
mp 2111 2148 2295
mp 2067 2109 2296
+ 499 523
= 393 2298
+ 2298 0
= 415 2300
imp 211 2301
imp 2299 2302
= 401 8
= 434 11
imp 1188 2305
imp 2304 2306
all 2307
= 454 8
+ 454 20
= 2310 11
imp 211 2311
imp 2309 2312
all 2313
all 2314
spec 218 260 366
spec 2315 8 2316
spec 2308 505 2317
spec 2303 943 2318
mp 906 2319 1681
mp 1179 2320 1360
subst 2051 2065 1989 2297 2321
mp 2050 2064 2322
subst 1987 1990 489 2049 2323
spec 221 422 366
subst 1984 1985 489 2324 2325
mp 1959 1983 2326
= 1 1687
= 1 1204
imp 1962 2329
spec 227 1 1207
spec 2330 1687 2331
= 1 941
= 1 224
imp 1962 2334
spec 1216 1 1217
spec 2335 941 2336
= 1 940
= 1 1213
imp 1962 2339
spec 1226 1 1227
spec 2340 940 2341
= 1 939
= 1 1223
imp 1962 2344
spec 1236 1 1237
spec 2345 939 2346
= 1 938
= 1 1233
imp 1962 2349
spec 1246 1 1247
spec 2350 938 2351
= 1 1
= 1 1243
imp 1962 2354
spec 1256 1 1257
spec 2355 1 2356
refl 1
law 2358
mp 2353 2357 2359
mp 2348 2352 2360
mp 2343 2347 2361
mp 2338 2342 2362
mp 2333 2337 2363
mp 2328 2332 2364
mp 1958 2327 2365
subst 478 1689 489 1957 2366
subst 478 489 469 1686 2367
mp 475 476 2368
intro 2369
mp 433 473 2370
= 152 393
imp 2372 86
all 2373
imp 2374 86
= 281 401
imp 2376 86
all 2377
imp 2378 86
+ 401 8
= 442 2380
imp 2381 86
all 2382
imp 2383 86
imp 406 2384
imp 2379 2385
= 259 454
imp 2387 86
all 2388
imp 2389 86
+ 922 0
+ 454 8
= 2391 2392
imp 2393 86
all 2394
imp 2395 86
imp 100 2396
imp 2390 2397
all 2398
+ 260 0
= 2400 104
imp 2401 86
all 2402
imp 2403 86
+ 260 20
+ 2405 0
= 2406 127
imp 2407 86
all 2408
imp 2409 86
imp 100 2410
imp 2404 2411
all 2412
all 2413
spec 136 9 366
spec 2414 260 2415
spec 2399 260 2416
spec 2386 8 2417
mp 2375 2418 366
mp 398 2419 366
mp 429 2371 2420
mp 421 423 2421
intro 2422
mp 399 414 2423
mp 384 392 2424
= 152 230
imp 2426 86
all 2427
imp 2428 86
imp 2429 86
= 281 8
imp 2431 86
all 2432
imp 2433 86
imp 2434 86
imp 2435 388
spec 208 8 366
spec 2436 231 2437
+ 1 230
s 2439
+ 2440 0
= 2441 2439
imp 2442 86
all 2443
imp 2444 86
spec 164 612 366
+ 230 151
+ 2447 0
= 2448 2439
imp 2449 86
all 2450
imp 2451 86
= 2441 2447
imp 2453 86
all 2454
imp 2455 86
+ 1 400
s 2457
+ 2458 0
+ 400 280
= 2459 2460
imp 2461 86
all 2462
imp 2463 86
+ 2460 0
= 2465 8
imp 2466 86
all 2467
imp 2468 86
= 2459 8
imp 2470 86
all 2471
imp 2472 86
imp 2469 2473
imp 2464 2474
+ 1 453
s 2476
+ 2477 0
= 2478 20
imp 2479 86
all 2480
imp 2481 86
= 2478 8
imp 2483 86
all 2484
imp 2485 86
imp 100 2486
imp 2482 2487
all 2488
+ 231 9
s 612
spec 117 2491 366
spec 2489 2490 2492
spec 2475 612 2493
+ 2491 8
= 2495 2490
spec 2454 8 366
+ 2440 20
= 2498 0
= 0 2447
= 2447 0
+ 1373 498
+ 1372 497
= 2503 1988
+ 1381 517
= 2505 1993
+ 1384 531
= 2507 1996
imp 2506 2508
imp 510 2509
+ 1393 544
= 2511 8
+ 1396 553
= 2513 556
imp 2512 2514
imp 510 2515
all 2516
+ 1406 568
= 2518 8
+ 1409 577
= 2520 241
imp 2519 2521
imp 561 2522
all 2523
all 2524
+ 1731 1
+ 563 2526
+ 539 2527
+ 512 2528
+ 492 2529
+ 2530 104
= 2531 8
+ 51 2530
+ 2533 595
= 2534 241
imp 2532 2535
imp 561 2536
all 2537
all 2538
all 2539
spec 611 1372 624
spec 2540 497 2541
spec 2525 1 2542
spec 2517 1988 2543
spec 2510 0 2544
mp 510 2545 630
+ 1371 496
= 2547 503
+ 1380 516
= 2549 522
+ 1425 638
= 2551 2025
imp 2550 2552
imp 846 2553
+ 1392 543
= 2555 8
+ 1432 647
= 2557 650
imp 2556 2558
imp 846 2559
all 2560
+ 1405 567
= 2562 8
+ 1440 658
= 2564 241
imp 2563 2565
imp 859 2566
all 2567
all 2568
+ 2529 104
= 2570 8
+ 51 2529
+ 2572 867
= 2573 241
imp 2571 2574
imp 859 2575
all 2576
all 2577
all 2578
spec 882 1371 883
spec 2579 496 2580
spec 2569 54 2581
spec 2561 503 2582
spec 2554 8 2583
mp 846 2584 889
+ 1370 495
= 2586 502
+ 1379 515
= 2588 521
+ 1464 709
= 2590 710
imp 2589 2591
imp 510 2592
+ 1391 542
= 2594 8
+ 1471 718
= 2596 556
imp 2595 2597
imp 510 2598
all 2599
+ 1404 566
= 2601 8
+ 1479 727
= 2603 241
imp 2602 2604
imp 561 2605
all 2606
all 2607
+ 2528 104
= 2609 8
+ 51 2528
+ 2611 595
= 2612 241
imp 2610 2613
imp 561 2614
all 2615
all 2616
all 2617
spec 611 1370 624
spec 2618 495 2619
spec 2608 1 2620
spec 2600 502 2621
spec 2593 20 2622
mp 510 2623 630
+ 1369 494
= 2625 501
+ 1378 514
= 2627 520
+ 1495 755
= 2629 756
imp 2628 2630
imp 510 2631
+ 1390 541
= 2633 8
+ 1502 764
= 2635 556
imp 2634 2636
imp 510 2637
all 2638
+ 1403 565
= 2640 8
+ 1510 773
= 2642 241
imp 2641 2643
imp 561 2644
all 2645
all 2646
+ 2527 104
= 2648 8
+ 51 2527
+ 2650 595
= 2651 241
imp 2649 2652
imp 561 2653
all 2654
all 2655
all 2656
spec 611 1369 624
spec 2657 494 2658
spec 2647 1 2659
spec 2639 501 2660
spec 2632 104 2661
mp 510 2662 630
+ 1368 493
= 2664 500
+ 1377 513
= 2666 519
+ 1526 801
= 2668 802
imp 2667 2669
imp 510 2670
+ 1389 540
= 2672 8
+ 1533 810
= 2674 556
imp 2673 2675
imp 510 2676
all 2677
+ 1402 564
= 2679 8
+ 1541 819
= 2681 241
imp 2680 2682
imp 561 2683
all 2684
all 2685
+ 2526 104
= 2687 8
+ 51 2526
+ 2689 595
= 2690 241
imp 2688 2691
imp 561 2692
all 2693
all 2694
all 2695
spec 611 1368 624
spec 2696 493 2697
spec 2686 1 2698
spec 2678 500 2699
spec 2671 119 2700
mp 510 2701 630
+ 1553 847
= 2703 848
imp 846 2704
imp 635 2705
= 845 8
= 2703 650
imp 2707 2708
imp 635 2709
all 2710
= 2703 241
imp 2707 2712
imp 655 2713
all 2714
all 2715
+ 1 104
= 2717 8
+ 1553 595
= 2719 241
imp 2718 2720
imp 655 2721
all 2722
all 2723
all 2724
spec 684 1 697
spec 2725 54 2726
spec 2716 54 2727
spec 2711 54 2728
spec 2706 231 2729
mp 635 2730 703
mp 846 2731 889
mp 2665 2702 2732
mp 2626 2663 2733
mp 2587 2624 2734
mp 2548 2585 2735
mp 2504 2546 2736
= 230 1593
+ 1593 0
= 2447 2739
imp 932 2740
imp 2738 2741
= 400 8
= 280 0
= 2460 11
imp 2744 2745
imp 2743 2746
all 2747
= 453 8
+ 453 20
= 2750 11
imp 211 2751
imp 2749 2752
all 2753
all 2754
spec 218 231 366
spec 2755 9 2756
spec 2748 1373 2757
spec 2742 498 2758
mp 1578 2759 1677
mp 907 2760 1364
subst 2501 2502 1989 2737 2761
refl 2490
law 2763
subst 2500 2490 1989 2762 2764
= 2491 505
= 2440 2298
= 2498 2300
imp 211 2768
imp 2767 2769
= 2458 8
+ 2458 104
= 2772 11
imp 1188 2773
imp 2771 2774
all 2775
= 2477 8
+ 2477 20
= 2778 11
imp 211 2779
imp 2777 2780
all 2781
all 2782
spec 218 2491 366
spec 2783 8 2784
spec 2776 505 2785
spec 2770 943 2786
= 2440 0
+ 54 612
+ 54 2439
= 2790 0
= 612 1373
= 2439 0
= 2790 1183
imp 2793 2794
imp 1182 2795
= 2457 0
+ 54 2457
= 2798 11
imp 2797 2799
imp 1187 2800
all 2801
spec 1197 612 1198
spec 2802 937 2803
spec 2796 1373 2804
mp 1180 2805 1267
+ 1688 1373
+ 1687 1372
= 2808 1372
+ 1692 1381
= 2810 1381
+ 1695 1384
= 2812 1384
imp 2811 2813
imp 510 2814
+ 1705 1393
= 2816 8
+ 1709 1396
= 2818 556
imp 2817 2819
imp 510 2820
all 2821
+ 1720 1406
= 2823 8
+ 1724 1409
= 2825 241
imp 2824 2826
imp 561 2827
all 2828
all 2829
+ 586 1
+ 563 2831
+ 539 2832
+ 512 2833
+ 492 2834
+ 2835 104
= 2836 8
+ 51 2835
+ 2838 595
= 2839 241
imp 2837 2840
imp 561 2841
all 2842
all 2843
all 2844
spec 611 1687 624
spec 2845 1372 2846
spec 2830 1 2847
spec 2822 1372 2848
spec 2815 0 2849
mp 510 2850 630
+ 941 1371
= 2852 1371
+ 951 1380
= 2854 1380
+ 1757 1425
= 2856 1425
imp 2855 2857
imp 510 2858
+ 965 1392
= 2860 8
+ 1765 1432
= 2862 556
imp 2861 2863
imp 510 2864
all 2865
+ 980 1405
= 2867 8
+ 1774 1440
= 2869 241
imp 2868 2870
imp 561 2871
all 2872
all 2873
+ 2834 104
= 2875 8
+ 51 2834
+ 2877 595
= 2878 241
imp 2876 2879
imp 561 2880
all 2881
all 2882
all 2883
spec 611 941 624
spec 2884 1371 2885
spec 2874 1 2886
spec 2866 1371 2887
spec 2859 8 2888
mp 510 2889 630
+ 940 1370
= 2891 1370
+ 950 1379
= 2893 1379
+ 1056 1464
= 2895 1464
imp 2894 2896
imp 510 2897
+ 964 1391
= 2899 8
+ 1063 1471
= 2901 556
imp 2900 2902
imp 510 2903
all 2904
+ 979 1404
= 2906 8
+ 1071 1479
= 2908 241
imp 2907 2909
imp 561 2910
all 2911
all 2912
+ 2833 104
= 2914 8
+ 51 2833
+ 2916 595
= 2917 241
imp 2915 2918
imp 561 2919
all 2920
all 2921
all 2922
spec 611 940 624
spec 2923 1370 2924
spec 2913 1 2925
spec 2905 1370 2926
spec 2898 20 2927
mp 510 2928 630
+ 939 1369
= 2930 1369
+ 949 1378
= 2932 1378
+ 1087 1495
= 2934 1495
imp 2933 2935
imp 510 2936
+ 963 1390
= 2938 8
+ 1094 1502
= 2940 556
imp 2939 2941
imp 510 2942
all 2943
+ 978 1403
= 2945 8
+ 1102 1510
= 2947 241
imp 2946 2948
imp 561 2949
all 2950
all 2951
+ 2832 104
= 2953 8
+ 51 2832
+ 2955 595
= 2956 241
imp 2954 2957
imp 561 2958
all 2959
all 2960
all 2961
spec 611 939 624
spec 2962 1369 2963
spec 2952 1 2964
spec 2944 1369 2965
spec 2937 104 2966
mp 510 2967 630
+ 938 1368
= 2969 1368
+ 948 1377
= 2971 1377
+ 1118 1526
= 2973 1526
imp 2972 2974
imp 510 2975
+ 962 1389
= 2977 8
+ 1125 1533
= 2979 556
imp 2978 2980
imp 510 2981
all 2982
+ 977 1402
= 2984 8
+ 1133 1541
= 2986 241
imp 2985 2987
imp 561 2988
all 2989
all 2990
+ 2831 104
= 2992 8
+ 51 2831
+ 2994 595
= 2995 241
imp 2993 2996
imp 561 2997
all 2998
all 2999
all 3000
spec 611 938 624
spec 3001 1368 3002
spec 2991 1 3003
spec 2983 1368 3004
spec 2976 119 3005
mp 510 3006 630
+ 1145 1553
= 3008 1553
imp 510 3009
imp 846 3010
= 509 8
= 3008 650
imp 3012 3013
imp 846 3014
all 3015
= 3008 241
imp 3012 3017
imp 859 3018
all 3019
all 3020
+ 1145 867
= 3022 241
imp 2718 3023
imp 859 3024
all 3025
all 3026
all 3027
spec 882 1 883
spec 3028 1 3029
spec 3021 54 3030
spec 3016 1 3031
spec 3011 231 3032
mp 846 3033 889
mp 510 3034 630
mp 2970 3007 3035
mp 2931 2968 3036
mp 2892 2929 3037
mp 2853 2890 3038
mp 2809 2851 3039
+ 499 1692
= 1 3041
+ 3041 0
= 2439 3043
imp 1579 3044
imp 3042 3045
= 1 8
= 2457 11
imp 1583 3048
imp 3047 3049
all 3050
+ 1 20
= 3052 11
imp 211 3053
imp 3047 3054
all 3055
all 3056
spec 218 1 366
spec 3057 231 3058
spec 3051 1688 3059
spec 3046 1373 3060
mp 1958 3061 2365
mp 1578 3062 1677
subst 2793 2807 1373 3040 3063
mp 2792 2806 3064
subst 2791 1374 505 1577 3065
spec 221 612 366
subst 2788 2789 505 3066 3067
mp 2766 2787 3068
mp 1179 3069 1360
subst 2499 2065 1989 2297 3070
subst 2499 1989 2490 2765 3071
mp 2496 2497 3072
intro 3073
mp 2456 2494 3074
+ 400 0
= 3076 1
imp 3077 86
all 3078
imp 3079 86
= 2465 1272
imp 3081 86
all 3082
imp 3083 86
imp 2434 3084
imp 3080 3085
+ 453 0
= 3087 1
imp 3088 86
all 3089
imp 3090 86
+ 2750 0
= 3092 1272
imp 3093 86
all 3094
imp 3095 86
imp 100 3096
imp 3091 3097
all 3098
+ 585 0
= 3100 104
imp 3101 86
all 3102
imp 3103 86
+ 585 20
+ 3105 0
= 3106 127
imp 3107 86
all 3108
imp 3109 86
imp 100 3110
imp 3104 3111
all 3112
all 3113
spec 136 231 366
spec 3114 1 3115
spec 3099 9 3116
spec 3086 231 3117
mp 376 3118 366
mp 2429 3119 366
mp 2452 3075 3120
mp 2445 2446 3121
intro 3122
mp 2430 2438 3123
mp 380 2425 3124
intro 3125
imp 255 86
= 11 1
imp 3128 86
all 3129
imp 3130 86
imp 3127 3131
spec 208 1 366
spec 3132 231 3133
mp 371 3134 366
mp 376 3126 3135
mp 364 366 3136
intro 3137
= 104 54
+ 20 119
= 8 3140
+ 119 393
+ 3142 1
+ 104 231
+ 3143 3144
+ 3145 20
s 3146
+ 3147 0
= 3148 3146
imp 3149 86
all 3150
imp 3151 86
+ 104 260
+ 3153 1
+ 3154 3140
+ 3155 8
spec 164 3156 366
+ 54 234
+ 3158 231
+ 3159 20
+ 3160 393
+ 3161 0
= 3162 3146
imp 3163 86
all 3164
imp 3165 86
= 3148 3161
imp 3167 86
all 3168
imp 3169 86
+ 231 401
+ 3171 1
+ 119 230
+ 3172 3173
+ 3174 104
s 3175
+ 3176 0
+ 231 119
+ 54 3178
+ 3179 230
+ 3180 104
+ 3181 401
= 3177 3182
imp 3183 86
all 3184
imp 3185 86
+ 3182 0
= 3187 8
imp 3188 86
all 3189
imp 3190 86
= 3177 8
imp 3192 86
all 3193
imp 3194 86
imp 3191 3195
imp 3186 3196
+ 230 454
+ 3198 1
+ 231 400
+ 3199 3200
+ 3201 119
s 3202
+ 3203 0
= 3204 20
imp 3205 86
all 3206
imp 3207 86
= 3204 8
imp 3209 86
all 3210
imp 3211 86
imp 100 3212
imp 3208 3213
all 3214
+ 54 212
+ 3216 119
+ 3217 8
+ 3218 260
s 3156
spec 117 3220 366
spec 3215 3219 3221
spec 3197 3156 3222
+ 3220 1
= 3224 3219
spec 3168 1 366
+ 3147 1
= 3227 0
+ 562 484
+ 538 3229
+ 511 3230
+ 479 3231
+ 51 3232
= 0 3161
= 3161 0
+ 562 493
+ 538 3236
+ 511 3237
+ 479 3238
+ 51 3239
+ 3240 505
+ 3239 504
= 3242 3232
+ 482 513
+ 562 3244
+ 538 3245
+ 511 3246
+ 3247 523
+ 482 525
+ 562 3249
+ 538 3250
+ 511 3251
= 3248 3252
+ 51 3247
+ 3254 532
+ 51 3252
= 3255 3256
imp 3253 3257
imp 510 3258
+ 518 540
+ 482 3260
+ 562 3261
+ 538 3262
+ 3263 550
= 3264 8
+ 51 3263
+ 3266 554
= 3267 556
imp 3265 3268
imp 510 3269
all 3270
+ 545 564
+ 518 3272
+ 482 3273
+ 562 3274
+ 3275 574
= 3276 8
+ 51 3275
+ 3278 578
= 3279 241
imp 3277 3280
imp 561 3281
all 3282
all 3283
+ 569 587
+ 545 3285
+ 518 3286
+ 482 3287
+ 3288 104
= 3289 8
+ 51 3288
+ 3291 595
= 3292 241
imp 3290 3293
imp 561 3294
all 3295
all 3296
all 3297
spec 611 3239 624
spec 3298 504 3299
spec 3284 1 3300
spec 3271 3232 3301
spec 3259 0 3302
mp 510 3303 630
+ 3238 503
= 3305 3231
+ 3246 522
= 3307 3251
+ 58 3246
+ 3309 639
+ 58 3251
= 3310 3311
imp 3308 3312
imp 635 3313
+ 3262 549
= 3315 8
+ 58 3262
+ 3317 648
= 3318 650
imp 3316 3319
imp 635 3320
all 3321
+ 3274 573
= 3323 8
+ 58 3274
+ 3325 659
= 3326 241
imp 3324 3327
imp 655 3328
all 3329
all 3330
+ 3287 104
= 3332 8
+ 58 3287
+ 3334 595
= 3335 241
imp 3333 3336
imp 655 3337
all 3338
all 3339
all 3340
spec 684 3238 697
spec 3341 503 3342
spec 3331 54 3343
spec 3322 3231 3344
spec 3314 8 3345
mp 635 3346 703
+ 3237 502
= 3348 3230
+ 3245 521
= 3350 3250
+ 58 3245
+ 3352 710
+ 58 3250
= 3353 3354
imp 3351 3355
imp 635 3356
+ 3261 548
= 3358 8
+ 58 3261
+ 3360 719
= 3361 650
imp 3359 3362
imp 635 3363
all 3364
+ 3273 572
= 3366 8
+ 58 3273
+ 3368 728
= 3369 241
imp 3367 3370
imp 655 3371
all 3372
all 3373
+ 3286 104
= 3375 8
+ 58 3286
+ 3377 595
= 3378 241
imp 3376 3379
imp 655 3380
all 3381
all 3382
all 3383
spec 684 3237 697
spec 3384 502 3385
spec 3374 54 3386
spec 3365 3230 3387
spec 3357 20 3388
mp 635 3389 703
+ 3236 501
= 3391 3229
+ 3244 520
= 3393 3249
+ 58 3244
+ 3395 756
+ 58 3249
= 3396 3397
imp 3394 3398
imp 635 3399
+ 3260 547
= 3401 8
+ 58 3260
+ 3403 765
= 3404 650
imp 3402 3405
imp 635 3406
all 3407
+ 3272 571
= 3409 8
+ 58 3272
+ 3411 774
= 3412 241
imp 3410 3413
imp 655 3414
all 3415
all 3416
+ 3285 104
= 3418 8
+ 58 3285
+ 3420 595
= 3421 241
imp 3419 3422
imp 655 3423
all 3424
all 3425
all 3426
spec 684 3236 697
spec 3427 501 3428
spec 3417 54 3429
spec 3408 3229 3430
spec 3400 104 3431
mp 635 3432 703
+ 58 513
+ 3434 802
+ 58 525
= 3435 3436
imp 800 3437
imp 635 3438
+ 58 540
+ 3440 811
= 3441 650
imp 809 3442
imp 635 3443
all 3444
+ 58 564
+ 3446 820
= 3447 241
imp 818 3448
imp 655 3449
all 3450
all 3451
+ 58 587
+ 3453 595
= 3454 241
imp 828 3455
imp 655 3456
all 3457
all 3458
all 3459
spec 684 493 697
spec 3460 500 3461
spec 3452 54 3462
spec 3445 484 3463
spec 3439 119 3464
mp 635 3465 703
mp 798 3466 900
mp 3392 3433 3467
mp 3349 3390 3468
mp 3306 3347 3469
mp 3243 3304 3470
= 3218 3240
+ 499 3247
= 3160 3473
+ 3473 0
= 3161 3475
imp 910 3476
imp 3474 3477
= 3181 8
= 3182 11
imp 916 3480
imp 3479 3481
all 3482
+ 54 232
+ 3484 400
+ 3485 119
= 3486 8
+ 3486 20
= 3488 11
imp 211 3489
imp 3487 3490
all 3491
all 3492
spec 218 3218 366
spec 3493 260 3494
spec 3483 3240 3495
spec 3478 505 3496
= 3160 0
+ 499 3238
+ 51 3499
+ 3500 943
+ 3499 942
= 3502 3239
+ 223 3246
+ 3504 952
= 3505 3247
+ 51 3504
+ 3507 956
= 3508 3254
imp 3506 3509
imp 510 3510
+ 480 3262
+ 3512 966
= 3513 8
+ 51 3512
+ 3515 970
= 3516 556
imp 3514 3517
imp 510 3518
all 3519
+ 481 3274
+ 3521 981
= 3522 8
+ 51 3521
+ 3524 985
= 3525 241
imp 3523 3526
imp 561 3527
all 3528
all 3529
+ 492 3287
+ 3531 104
= 3532 8
+ 51 3531
+ 3534 595
= 3535 241
imp 3533 3536
imp 561 3537
all 3538
all 3539
all 3540
spec 611 3499 624
spec 3541 942 3542
spec 3530 1 3543
spec 3520 3239 3544
spec 3511 0 3545
mp 510 3546 630
+ 3238 941
= 3548 3238
+ 3246 951
= 3550 3246
+ 51 3246
+ 3552 1014
= 3553 3309
imp 3551 3554
imp 846 3555
+ 3262 965
= 3557 8
+ 51 3262
+ 3559 1022
= 3560 650
imp 3558 3561
imp 846 3562
all 3563
+ 3274 980
= 3565 8
+ 51 3274
+ 3567 1031
= 3568 241
imp 3566 3569
imp 859 3570
all 3571
all 3572
+ 51 3287
+ 3574 867
= 3575 241
imp 3333 3576
imp 859 3577
all 3578
all 3579
all 3580
spec 882 3238 883
spec 3581 941 3582
spec 3573 54 3583
spec 3564 3238 3584
spec 3556 8 3585
mp 846 3586 889
+ 3237 940
= 3588 3237
+ 3245 950
= 3590 3245
+ 3352 1056
= 3592 3352
imp 3591 3593
imp 635 3594
+ 3261 964
= 3596 8
+ 3360 1063
= 3598 650
imp 3597 3599
imp 635 3600
all 3601
+ 3273 979
= 3603 8
+ 3368 1071
= 3605 241
imp 3604 3606
imp 655 3607
all 3608
all 3609
spec 3384 940 3385
spec 3610 54 3611
spec 3602 3237 3612
spec 3595 20 3613
mp 635 3614 703
+ 3236 939
= 3616 3236
+ 3244 949
= 3618 3244
+ 3395 1087
= 3620 3395
imp 3619 3621
imp 635 3622
+ 3260 963
= 3624 8
+ 3403 1094
= 3626 650
imp 3625 3627
imp 635 3628
all 3629
+ 3272 978
= 3631 8
+ 3411 1102
= 3633 241
imp 3632 3634
imp 655 3635
all 3636
all 3637
spec 3427 939 3428
spec 3638 54 3639
spec 3630 3236 3640
spec 3623 104 3641
mp 635 3642 703
+ 3434 1118
= 3644 3434
imp 1117 3645
imp 635 3646
+ 3440 1125
= 3648 650
imp 1124 3649
imp 635 3650
all 3651
+ 3446 1133
= 3653 241
imp 1132 3654
imp 655 3655
all 3656
all 3657
spec 3460 938 3461
spec 3658 54 3659
spec 3652 493 3660
spec 3647 119 3661
mp 635 3662 703
mp 1115 3663 1173
mp 3617 3643 3664
mp 3589 3615 3665
mp 3549 3587 3666
mp 3503 3547 3667
= 3217 3500
+ 499 3504
= 3159 3670
+ 3670 0
= 3160 3672
imp 211 3673
imp 3671 3674
= 3180 8
= 3181 11
imp 1188 3677
imp 3676 3678
all 3679
= 3485 8
+ 3485 20
= 3682 11
imp 211 3683
imp 3681 3684
all 3685
all 3686
spec 218 3217 366
spec 3687 8 3688
spec 3680 3500 3689
spec 3675 943 3690
= 3159 0
+ 538 494
+ 511 3693
+ 499 3694
+ 51 3695
+ 562 938
+ 480 3697
+ 223 3698
+ 499 3699
+ 51 3700
+ 3696 3701
+ 3695 3700
= 3703 3499
+ 562 514
+ 538 3705
+ 223 3706
+ 482 948
+ 481 3708
+ 480 3709
+ 223 3710
+ 3707 3711
= 3712 3504
+ 51 3707
+ 51 3711
+ 3714 3715
= 3716 3507
imp 3713 3717
imp 510 3718
+ 482 541
+ 562 3720
+ 480 3721
+ 518 962
+ 492 3723
+ 481 3724
+ 480 3725
+ 3722 3726
= 3727 8
+ 51 3722
+ 51 3726
+ 3729 3730
= 3731 556
imp 3728 3732
imp 510 3733
all 3734
+ 518 565
+ 482 3736
+ 481 3737
+ 545 977
+ 512 3739
+ 492 3740
+ 481 3741
+ 3738 3742
= 3743 8
+ 51 3738
+ 51 3742
+ 3745 3746
= 3747 241
imp 3744 3748
imp 561 3749
all 3750
all 3751
+ 545 588
+ 518 3753
+ 492 3754
+ 3755 104
= 3756 8
+ 51 3755
+ 3758 595
= 3759 241
imp 3757 3760
imp 561 3761
all 3762
all 3763
all 3764
spec 611 3695 624
spec 3765 3700 3766
spec 3752 1 3767
spec 3735 3499 3768
spec 3719 0 3769
mp 510 3770 630
+ 3694 3699
= 3772 3238
+ 3706 3710
= 3774 3246
+ 51 3706
+ 51 3710
+ 3776 3777
= 3778 3552
imp 3775 3779
imp 510 3780
+ 3721 3725
= 3782 8
+ 51 3721
+ 51 3725
+ 3784 3785
= 3786 556
imp 3783 3787
imp 510 3788
all 3789
+ 3737 3741
= 3791 8
+ 51 3737
+ 51 3741
+ 3793 3794
= 3795 241
imp 3792 3796
imp 561 3797
all 3798
all 3799
+ 3754 104
= 3801 8
+ 51 3754
+ 3803 595
= 3804 241
imp 3802 3805
imp 561 3806
all 3807
all 3808
all 3809
spec 611 3694 624
spec 3810 3699 3811
spec 3800 1 3812
spec 3790 3238 3813
spec 3781 8 3814
mp 510 3815 630
+ 3693 3698
= 3817 3237
+ 3705 3709
= 3819 3245
+ 58 3705
+ 51 3709
+ 3821 3822
= 3823 3352
imp 3820 3824
imp 635 3825
+ 3720 3724
= 3827 8
+ 58 3720
+ 51 3724
+ 3829 3830
= 3831 650
imp 3828 3832
imp 635 3833
all 3834
+ 3736 3740
= 3836 8
+ 58 3736
+ 51 3740
+ 3838 3839
= 3840 241
imp 3837 3841
imp 655 3842
all 3843
all 3844
+ 3753 104
= 3846 8
+ 58 3753
+ 3848 595
= 3849 241
imp 3847 3850
imp 655 3851
all 3852
all 3853
all 3854
spec 684 3693 697
spec 3855 3698 3856
spec 3845 54 3857
spec 3835 3237 3858
spec 3826 20 3859
mp 635 3860 703
+ 494 3697
= 3862 3236
+ 514 3708
= 3864 3244
+ 58 514
+ 51 3708
+ 3866 3867
= 3868 3395
imp 3865 3869
imp 635 3870
+ 541 3723
= 3872 8
+ 58 541
+ 51 3723
+ 3874 3875
= 3876 650
imp 3873 3877
imp 635 3878
all 3879
+ 565 3739
= 3881 8
+ 58 565
+ 51 3739
+ 3883 3884
= 3885 241
imp 3882 3886
imp 655 3887
all 3888
all 3889
+ 58 588
+ 3891 595
= 3892 241
imp 782 3893
imp 655 3894
all 3895
all 3896
all 3897
spec 684 494 697
spec 3898 3697 3899
spec 3890 54 3900
spec 3880 3236 3901
spec 3871 104 3902
mp 635 3903 703
+ 58 948
+ 801 3905
= 3906 3434
imp 1117 3907
imp 846 3908
+ 58 962
+ 810 3910
= 3911 650
imp 1124 3912
imp 846 3913
all 3914
+ 58 977
+ 819 3916
= 3917 241
imp 1132 3918
imp 859 3919
all 3920
all 3921
+ 829 867
= 3923 241
imp 828 3924
imp 859 3925
all 3926
all 3927
all 3928
spec 882 493 883
spec 3929 938 3930
spec 3922 54 3931
spec 3915 493 3932
spec 3909 119 3933
mp 846 3934 889
mp 1115 3935 1173
mp 3863 3904 3936
mp 3818 3861 3937
mp 3773 3816 3938
mp 3704 3771 3939
= 119 3701
= 3216 3696
+ 499 3707
= 3158 3943
= 231 0
+ 3943 0
= 3159 3946
imp 3945 3947
imp 3944 3948
= 3179 8
= 3180 11
imp 1579 3951
imp 3950 3952
all 3953
= 3484 8
+ 3484 20
= 3956 11
imp 211 3957
imp 3955 3958
all 3959
all 3960
spec 218 3216 366
spec 3961 119 3962
spec 3954 3696 3963
spec 3949 3701 3964
= 3158 0
+ 538 939
+ 511 3967
+ 499 3968
+ 51 3969
+ 937 3970
+ 936 3969
= 3972 3695
+ 562 949
+ 538 3974
+ 223 3975
+ 947 3976
= 3977 3707
+ 51 3976
+ 955 3979
= 3980 3714
imp 3978 3981
imp 510 3982
+ 482 963
+ 562 3984
+ 480 3985
+ 961 3986
= 3987 8
+ 51 3986
+ 969 3989
= 3990 556
imp 3988 3991
imp 510 3992
all 3993
+ 518 978
+ 482 3995
+ 481 3996
+ 976 3997
= 3998 8
+ 51 3997
+ 984 4000
= 4001 241
imp 3999 4002
imp 561 4003
all 4004
all 4005
spec 1002 3969 1003
spec 4006 1 4007
spec 3994 3695 4008
spec 3983 0 4009
mp 510 4010 630
+ 496 3968
= 4012 3694
+ 516 3975
= 4014 3706
+ 51 3975
+ 1013 4016
= 4017 3776
imp 4015 4018
imp 510 4019
+ 543 3985
= 4021 8
+ 51 3985
+ 1021 4023
= 4024 556
imp 4022 4025
imp 510 4026
all 4027
+ 567 3996
= 4029 8
+ 51 3996
+ 1030 4031
= 4032 241
imp 4030 4033
imp 561 4034
all 4035
all 4036
spec 1453 3968 1454
spec 4037 1 4038
spec 4028 3694 4039
spec 4020 8 4040
mp 510 4041 630
+ 495 3967
= 4043 3693
+ 515 3974
= 4045 3705
+ 58 3974
+ 709 4047
= 4048 3821
imp 4046 4049
imp 846 4050
+ 542 3984
= 4052 8
+ 58 3984
+ 718 4054
= 4055 650
imp 4053 4056
imp 846 4057
all 4058
+ 566 3995
= 4060 8
+ 58 3995
+ 727 4062
= 4063 241
imp 4061 4064
imp 859 4065
all 4066
all 4067
+ 737 867
= 4069 241
imp 736 4070
imp 859 4071
all 4072
all 4073
all 4074
spec 882 495 883
spec 4075 3967 4076
spec 4068 54 4077
spec 4059 3693 4078
spec 4051 20 4079
mp 846 4080 889
+ 58 949
+ 755 4082
= 4083 3866
imp 1086 4084
imp 846 4085
+ 58 963
+ 764 4087
= 4088 650
imp 1093 4089
imp 846 4090
all 4091
+ 58 978
+ 773 4093
= 4094 241
imp 1101 4095
imp 859 4096
all 4097
all 4098
+ 783 867
= 4100 241
imp 782 4101
imp 859 4102
all 4103
all 4104
all 4105
spec 882 494 883
spec 4106 939 4107
spec 4099 54 4108
spec 4092 494 4109
spec 4086 104 4110
mp 846 4111 889
mp 1084 4112 1174
mp 4044 4081 4113
mp 4013 4042 4114
mp 3973 4011 4115
= 212 3970
= 234 0
= 3158 1183
imp 4118 4119
imp 1182 4120
= 3178 0
= 3179 11
imp 4122 4123
imp 1187 4124
all 4125
spec 1197 212 1198
spec 4126 937 4127
spec 4121 3970 4128
mp 1180 4129 1267
+ 223 3967
+ 499 4131
+ 51 4132
+ 511 940
+ 499 4134
+ 51 4135
+ 4133 4136
+ 4132 4135
= 4138 3969
+ 480 3974
+ 223 4140
+ 538 950
+ 223 4142
+ 4141 4143
= 4144 3976
+ 51 4141
+ 51 4143
+ 4146 4147
= 4148 3979
imp 4145 4149
imp 510 4150
+ 481 3984
+ 480 4152
+ 562 964
+ 480 4154
+ 4153 4155
= 4156 8
+ 51 4153
+ 51 4155
+ 4158 4159
= 4160 556
imp 4157 4161
imp 510 4162
all 4163
+ 492 3995
+ 481 4165
+ 482 979
+ 481 4167
+ 4166 4168
= 4169 8
+ 51 4166
+ 51 4168
+ 4171 4172
= 4173 241
imp 4170 4174
imp 561 4175
all 4176
all 4177
+ 545 2832
+ 512 4179
+ 492 4180
+ 4181 104
= 4182 8
+ 51 4181
+ 4184 595
= 4185 241
imp 4183 4186
imp 561 4187
all 4188
all 4189
all 4190
spec 611 4132 624
spec 4191 4135 4192
spec 4178 1 4193
spec 4164 3969 4194
spec 4151 0 4195
mp 510 4196 630
+ 4131 4134
= 4198 3968
+ 4140 4142
= 4200 3975
+ 51 4140
+ 51 4142
+ 4202 4203
= 4204 4016
imp 4201 4205
imp 510 4206
+ 4152 4154
= 4208 8
+ 51 4152
+ 51 4154
+ 4210 4211
= 4212 556
imp 4209 4213
imp 510 4214
all 4215
+ 4165 4167
= 4217 8
+ 51 4165
+ 51 4167
+ 4219 4220
= 4221 241
imp 4218 4222
imp 561 4223
all 4224
all 4225
+ 4180 104
= 4227 8
+ 51 4180
+ 4229 595
= 4230 241
imp 4228 4231
imp 561 4232
all 4233
all 4234
all 4235
spec 611 4131 624
spec 4236 4134 4237
spec 4226 1 4238
spec 4216 3968 4239
spec 4207 8 4240
mp 510 4241 630
+ 3967 940
= 4243 3967
+ 3974 950
= 4245 3974
+ 51 3974
+ 58 950
+ 4247 4248
= 4249 4047
imp 4246 4250
imp 846 4251
+ 3984 964
= 4253 8
+ 51 3984
+ 58 964
+ 4255 4256
= 4257 650
imp 4254 4258
imp 846 4259
all 4260
+ 3995 979
= 4262 8
+ 51 3995
+ 58 979
+ 4264 4265
= 4266 241
imp 4263 4267
imp 859 4268
all 4269
all 4270
+ 4179 104
= 4272 8
+ 51 4179
+ 4274 867
= 4275 241
imp 4273 4276
imp 859 4277
all 4278
all 4279
all 4280
spec 882 3967 883
spec 4281 940 4282
spec 4271 54 4283
spec 4261 3967 4284
spec 4252 20 4285
mp 846 4286 889
+ 939 939
= 4288 939
+ 949 949
= 4290 949
+ 4082 1087
= 4292 4082
imp 4291 4293
imp 635 4294
+ 963 963
= 4296 8
+ 4087 1094
= 4298 650
imp 4297 4299
imp 635 4300
all 4301
+ 978 978
= 4303 8
+ 4093 1102
= 4305 241
imp 4304 4306
imp 655 4307
all 4308
all 4309
+ 58 2832
+ 4311 595
= 4312 241
imp 2954 4313
imp 655 4314
all 4315
all 4316
all 4317
spec 684 939 697
spec 4318 939 4319
spec 4310 54 4320
spec 4302 939 4321
spec 4295 104 4322
mp 635 4323 703
+ 938 938
= 4325 938
+ 948 948
= 4327 948
+ 1118 1118
= 4329 1118
imp 4328 4330
imp 510 4331
+ 962 962
= 4333 8
+ 1125 1125
= 4335 556
imp 4334 4336
imp 510 4337
all 4338
+ 977 977
= 4340 8
+ 1133 1133
= 4342 241
imp 4341 4343
imp 561 4344
all 4345
all 4346
spec 3001 938 3002
spec 4347 1 4348
spec 4339 938 4349
spec 4332 119 4350
mp 510 4351 630
+ 1145 1145
= 4353 1145
imp 510 4354
imp 510 4355
= 4353 556
imp 3012 4357
imp 510 4358
all 4359
= 4353 241
imp 3012 4361
imp 561 4362
all 4363
all 4364
+ 1145 595
= 4366 241
imp 2718 4367
imp 561 4368
all 4369
all 4370
all 4371
spec 611 1 624
spec 4372 1 4373
spec 4365 1 4374
spec 4360 1 4375
spec 4356 231 4376
mp 510 4377 630
mp 510 4378 630
mp 4326 4352 4379
mp 4289 4324 4380
mp 4244 4287 4381
mp 4199 4242 4382
mp 4139 4197 4383
= 20 4136
= 104 4133
+ 499 4141
= 119 4387
+ 4387 0
= 234 4389
imp 1188 4390
imp 4388 4391
= 231 8
= 119 0
= 3178 11
imp 4394 4395
imp 4393 4396
all 4397
= 230 8
+ 230 20
= 4400 11
imp 211 4401
imp 4399 4402
all 4403
all 4404
spec 218 104 366
spec 4405 20 4406
spec 4398 4133 4407
spec 4392 4136 4408
= 0 4387
= 4387 0
spec 6 104 366
+ 1 4132
+ 1 4141
= 4414 5
= 4141 0
+ 1 4131
+ 1 4140
= 4418 5
= 4140 0
+ 1 3967
+ 1 3974
= 4422 5
= 3974 0
+ 104 1
add0 104
law 4426
+ 104 939
+ 119 949
= 4429 120
refl 4428
law 4431
subst 4430 939 1 1315 4432
= 3974 1319
spec 59 104 366
refl 3967
law 4436
subst 4434 538 104 4435 4437
subst 4424 4428 4425 4433 4438
subst 4424 4425 104 4427 4439
refl 4421
law 4441
subst 4423 3967 104 4440 4442
+ 0 3974
= 4140 4444
refl 4131
law 4446
subst 4445 223 1 1332 4447
subst 4420 4421 2717 4443 4448
subst 4420 2717 104 4412 4449
refl 4417
law 4451
subst 4419 4131 104 4450 4452
+ 0 4140
= 4141 4454
refl 4132
law 4456
subst 4455 499 1 1661 4457
subst 4416 4417 2717 4453 4458
subst 4416 2717 104 4412 4459
refl 4413
law 4461
subst 4415 4132 104 4460 4462
+ 0 4141
= 4387 4464
refl 4133
law 4466
subst 4465 51 1 1354 4467
subst 4411 4413 2717 4463 4468
subst 4411 2717 104 4412 4469
subst 4410 4133 104 4470 4467
mp 4386 4409 4471
+ 499 4143
= 0 4473
= 4473 0
spec 6 20 366
+ 1 4135
+ 1 4143
= 4478 5
= 4143 0
+ 1 4134
+ 1 4142
= 4482 5
= 4142 0
+ 20 1
add0 20
law 4486
+ 20 940
+ 104 950
= 4489 105
refl 4488
law 4491
subst 4490 940 1 1326 4492
= 4142 1330
spec 59 20 366
refl 4134
law 4496
subst 4494 511 20 4495 4497
subst 4484 4488 4485 4493 4498
subst 4484 4485 20 4487 4499
refl 4481
law 4501
subst 4483 4134 20 4500 4502
+ 0 4142
= 4143 4504
refl 4135
law 4506
subst 4505 499 1 1661 4507
subst 4480 4481 3052 4503 4508
subst 4480 3052 20 4476 4509
refl 4477
law 4511
subst 4479 4135 20 4510 4512
+ 0 4143
= 4473 4514
refl 4136
law 4516
subst 4515 51 1 1354 4517
subst 4475 4477 3052 4513 4518
subst 4475 3052 20 4476 4519
subst 4474 4136 20 4520 4517
mp 4385 4472 4521
subst 4118 4137 3970 4384 4522
mp 4117 4130 4523
subst 3966 3971 3696 4116 4524
mp 3942 3965 4525
+ 499 3711
= 0 4527
= 4527 0
+ 1 119
spec 6 119 366
+ 1 3700
+ 1 3711
= 4533 5
= 3711 0
+ 1 3699
+ 1 3710
= 4537 5
= 3710 0
+ 1 3698
+ 1 3709
= 4541 5
= 3709 0
+ 1 3697
+ 1 3708
= 4545 5
= 3708 0
+ 119 1
add0 119
law 4549
+ 119 938
+ 231 948
+ 231 0
= 4552 4553
refl 4551
law 4555
subst 4554 938 1 1304 4556
= 3708 1308
spec 59 119 366
refl 3697
law 4560
subst 4558 562 119 4559 4561
subst 4547 4551 4548 4557 4562
subst 4547 4548 119 4550 4563
refl 4544
law 4565
subst 4546 3697 119 4564 4566
+ 0 3708
= 3709 4568
refl 3698
law 4570
subst 4569 480 1 1321 4571
subst 4543 4544 4530 4567 4572
subst 4543 4530 119 4531 4573
refl 4540
law 4575
subst 4542 3698 119 4574 4576
+ 0 3709
= 3710 4578
refl 3699
law 4580
subst 4579 223 1 1332 4581
subst 4539 4540 4530 4577 4582
subst 4539 4530 119 4531 4583
refl 4536
law 4585
subst 4538 3699 119 4584 4586
+ 0 3710
= 3711 4588
refl 3700
law 4590
subst 4589 499 1 1661 4591
subst 4535 4536 4530 4587 4592
subst 4535 4530 119 4531 4593
refl 4532
law 4595
subst 4534 3700 119 4594 4596
+ 0 3711
= 4527 4598
refl 3701
law 4600
subst 4599 51 1 1354 4601
subst 4529 4532 4530 4597 4602
subst 4529 4530 119 4531 4603
subst 4528 3701 119 4604 4601
mp 3941 4526 4605
subst 3692 3702 3500 3940 4606
mp 3669 3691 4607
mp 1179 4608 1360
subst 3498 3501 3240 3668 4609
mp 3472 3497 4610
mp 906 4611 1681
subst 3235 3241 3233 3471 4612
refl 3219
law 4614
subst 3234 3219 3233 4613 4615
+ 3233 1688
+ 3232 1687
= 4618 3232
+ 3252 1692
= 4620 3252
+ 3256 1695
= 4622 3256
imp 4621 4623
imp 510 4624
+ 518 1700
+ 482 4626
+ 562 4627
+ 538 4628
+ 4629 1705
= 4630 8
+ 51 4629
+ 4632 1709
= 4633 556
imp 4631 4634
imp 510 4635
all 4636
+ 545 1715
+ 518 4638
+ 482 4639
+ 562 4640
+ 4641 1720
= 4642 8
+ 51 4641
+ 4644 1724
= 4645 241
imp 4643 4646
imp 561 4647
all 4648
all 4649
+ 569 1732
+ 545 4651
+ 518 4652
+ 482 4653
+ 4654 104
= 4655 8
+ 51 4654
+ 4657 595
= 4658 241
imp 4656 4659
imp 561 4660
all 4661
all 4662
all 4663
spec 611 3232 624
spec 4664 1687 4665
spec 4650 1 4666
spec 4637 3232 4667
spec 4625 0 4668
mp 510 4669 630
+ 3231 941
= 4671 3231
+ 3251 951
= 4673 3251
+ 3311 1757
= 4675 3311
imp 4674 4676
imp 635 4677
+ 4628 965
= 4679 8
+ 58 4628
+ 4681 1765
= 4682 650
imp 4680 4683
imp 635 4684
all 4685
+ 4640 980
= 4687 8
+ 58 4640
+ 4689 1774
= 4690 241
imp 4688 4691
imp 655 4692
all 4693
all 4694
+ 4653 104
= 4696 8
+ 58 4653
+ 4698 595
= 4699 241
imp 4697 4700
imp 655 4701
all 4702
all 4703
all 4704
spec 684 3231 697
spec 4705 941 4706
spec 4695 54 4707
spec 4686 3231 4708
spec 4678 8 4709
mp 635 4710 703
+ 3230 940
= 4712 3230
+ 3250 950
= 4714 3250
+ 3354 1056
= 4716 3354
imp 4715 4717
imp 635 4718
+ 4627 964
= 4720 8
+ 58 4627
+ 4722 1063
= 4723 650
imp 4721 4724
imp 635 4725
all 4726
+ 4639 979
= 4728 8
+ 58 4639
+ 4730 1071
= 4731 241
imp 4729 4732
imp 655 4733
all 4734
all 4735
+ 4652 104
= 4737 8
+ 58 4652
+ 4739 595
= 4740 241
imp 4738 4741
imp 655 4742
all 4743
all 4744
all 4745
spec 684 3230 697
spec 4746 940 4747
spec 4736 54 4748
spec 4727 3230 4749
spec 4719 20 4750
mp 635 4751 703
+ 3229 939
= 4753 3229
+ 3249 949
= 4755 3249
+ 3397 1087
= 4757 3397
imp 4756 4758
imp 635 4759
+ 4626 963
= 4761 8
+ 58 4626
+ 4763 1094
= 4764 650
imp 4762 4765
imp 635 4766
all 4767
+ 4638 978
= 4769 8
+ 58 4638
+ 4771 1102
= 4772 241
imp 4770 4773
imp 655 4774
all 4775
all 4776
+ 4651 104
= 4778 8
+ 58 4651
+ 4780 595
= 4781 241
imp 4779 4782
imp 655 4783
all 4784
all 4785
all 4786
spec 684 3229 697
spec 4787 939 4788
spec 4777 54 4789
spec 4768 3229 4790
spec 4760 104 4791
mp 635 4792 703
+ 3436 1118
= 4794 3436
imp 1882 4795
imp 635 4796
+ 58 1700
+ 4798 1125
= 4799 650
imp 1888 4800
imp 635 4801
all 4802
+ 58 1715
+ 4804 1133
= 4805 241
imp 1896 4806
imp 655 4807
all 4808
all 4809
+ 58 1732
+ 4811 595
= 4812 241
imp 1905 4813
imp 655 4814
all 4815
all 4816
all 4817
spec 684 484 697
spec 4818 938 4819
spec 4810 54 4820
spec 4803 484 4821
spec 4797 119 4822
mp 635 4823 703
mp 1880 4824 1952
mp 4754 4793 4825
mp 4713 4752 4826
mp 4672 4711 4827
mp 4619 4670 4828
= 3220 3233
+ 499 3252
= 3147 4831
+ 4831 0
= 3227 4833
imp 1962 4834
imp 4832 4835
= 3176 8
+ 3176 1
= 4838 11
imp 1962 4839
imp 4837 4840
all 4841
= 3203 8
+ 3203 20
= 4844 11
imp 211 4845
imp 4843 4846
all 4847
all 4848
spec 218 3220 366
spec 4849 1 4850
spec 4842 3233 4851
spec 4836 1688 4852
= 3147 0
+ 54 3156
+ 54 3146
= 4856 0
+ 562 500
+ 538 4858
+ 511 4859
+ 479 4860
+ 51 4861
+ 937 4862
+ 936 4861
= 4864 3232
+ 482 519
+ 562 4866
+ 538 4867
+ 511 4868
+ 947 4869
= 4870 3252
+ 51 4869
+ 955 4872
= 4873 3256
imp 4871 4874
imp 510 4875
+ 518 546
+ 482 4877
+ 562 4878
+ 538 4879
+ 961 4880
= 4881 8
+ 51 4880
+ 969 4883
= 4884 556
imp 4882 4885
imp 510 4886
all 4887
+ 545 570
+ 518 4889
+ 482 4890
+ 562 4891
+ 976 4892
= 4893 8
+ 51 4892
+ 984 4895
= 4896 241
imp 4894 4897
imp 561 4898
all 4899
all 4900
spec 1002 4861 1003
spec 4901 1 4902
spec 4888 3232 4903
spec 4876 0 4904
mp 510 4905 630
+ 496 4860
= 4907 3231
+ 516 4868
= 4909 3251
+ 58 4868
+ 1013 4911
= 4912 3311
imp 4910 4913
imp 846 4914
+ 543 4879
= 4916 8
+ 58 4879
+ 1021 4918
= 4919 650
imp 4917 4920
imp 846 4921
all 4922
+ 567 4891
= 4924 8
+ 58 4891
+ 1030 4926
= 4927 241
imp 4925 4928
imp 859 4929
all 4930
all 4931
spec 1045 4860 1046
spec 4932 54 4933
spec 4923 3231 4934
spec 4915 8 4935
mp 846 4936 889
+ 495 4859
= 4938 3230
+ 515 4867
= 4940 3250
+ 58 4867
+ 709 4942
= 4943 3354
imp 4941 4944
imp 846 4945
+ 542 4878
= 4947 8
+ 58 4878
+ 718 4949
= 4950 650
imp 4948 4951
imp 846 4952
all 4953
+ 566 4890
= 4955 8
+ 58 4890
+ 727 4957
= 4958 241
imp 4956 4959
imp 859 4960
all 4961
all 4962
spec 4075 4859 4076
spec 4963 54 4964
spec 4954 3230 4965
spec 4946 20 4966
mp 846 4967 889
+ 494 4858
= 4969 3229
+ 514 4866
= 4971 3249
+ 58 4866
+ 755 4973
= 4974 3397
imp 4972 4975
imp 846 4976
+ 541 4877
= 4978 8
+ 58 4877
+ 764 4980
= 4981 650
imp 4979 4982
imp 846 4983
all 4984
+ 565 4889
= 4986 8
+ 58 4889
+ 773 4988
= 4989 241
imp 4987 4990
imp 859 4991
all 4992
all 4993
spec 4106 4858 4107
spec 4994 54 4995
spec 4985 3229 4996
spec 4977 104 4997
mp 846 4998 889
+ 58 519
+ 801 5000
= 5001 3436
imp 800 5002
imp 846 5003
+ 58 546
+ 810 5005
= 5006 650
imp 809 5007
imp 846 5008
all 5009
+ 58 570
+ 819 5011
= 5012 241
imp 818 5013
imp 859 5014
all 5015
all 5016
spec 3929 500 3930
spec 5017 54 5018
spec 5010 484 5019
spec 5004 119 5020
mp 846 5021 889
mp 798 5022 900
mp 4970 4999 5023
mp 4939 4968 5024
mp 4908 4937 5025
mp 4865 4906 5026
= 3156 4862
= 3146 0
= 4856 1183
imp 5029 5030
imp 1182 5031
= 3175 0
+ 54 3175
= 5034 11
imp 5033 5035
imp 1187 5036
all 5037
spec 1197 3156 1198
spec 5038 937 5039
spec 5032 4862 5040
mp 1180 5041 1267
+ 499 4860
+ 51 5043
+ 5044 943
+ 5043 942
= 5046 4861
+ 223 4868
+ 5048 952
= 5049 4869
+ 51 5048
+ 5051 956
= 5052 4872
imp 5050 5053
imp 510 5054
+ 480 4879
+ 5056 966
= 5057 8
+ 51 5056
+ 5059 970
= 5060 556
imp 5058 5061
imp 510 5062
all 5063
+ 481 4891
+ 5065 981
= 5066 8
+ 51 5065
+ 5068 985
= 5069 241
imp 5067 5070
imp 561 5071
all 5072
all 5073
+ 569 2089
+ 545 5075
+ 518 5076
+ 492 5077
+ 5078 104
= 5079 8
+ 51 5078
+ 5081 595
= 5082 241
imp 5080 5083
imp 561 5084
all 5085
all 5086
all 5087
spec 611 5043 624
spec 5088 942 5089
spec 5074 1 5090
spec 5064 4861 5091
spec 5055 0 5092
mp 510 5093 630
+ 4860 941
= 5095 4860
+ 4868 951
= 5097 4868
+ 51 4868
+ 5099 1014
= 5100 4911
imp 5098 5101
imp 846 5102
+ 4879 965
= 5104 8
+ 51 4879
+ 5106 1022
= 5107 650
imp 5105 5108
imp 846 5109
all 5110
+ 4891 980
= 5112 8
+ 51 4891
+ 5114 1031
= 5115 241
imp 5113 5116
imp 859 5117
all 5118
all 5119
+ 5077 104
= 5121 8
+ 51 5077
+ 5123 867
= 5124 241
imp 5122 5125
imp 859 5126
all 5127
all 5128
all 5129
spec 882 4860 883
spec 5130 941 5131
spec 5120 54 5132
spec 5111 4860 5133
spec 5103 8 5134
mp 846 5135 889
+ 4859 940
= 5137 4859
+ 4867 950
= 5139 4867
+ 4942 1056
= 5141 4942
imp 5140 5142
imp 635 5143
+ 4878 964
= 5145 8
+ 4949 1063
= 5147 650
imp 5146 5148
imp 635 5149
all 5150
+ 4890 979
= 5152 8
+ 4957 1071
= 5154 241
imp 5153 5155
imp 655 5156
all 5157
all 5158
+ 5076 104
= 5160 8
+ 58 5076
+ 5162 595
= 5163 241
imp 5161 5164
imp 655 5165
all 5166
all 5167
all 5168
spec 684 4859 697
spec 5169 940 5170
spec 5159 54 5171
spec 5151 4859 5172
spec 5144 20 5173
mp 635 5174 703
+ 4858 939
= 5176 4858
+ 4866 949
= 5178 4866
+ 4973 1087
= 5180 4973
imp 5179 5181
imp 635 5182
+ 4877 963
= 5184 8
+ 4980 1094
= 5186 650
imp 5185 5187
imp 635 5188
all 5189
+ 4889 978
= 5191 8
+ 4988 1102
= 5193 241
imp 5192 5194
imp 655 5195
all 5196
all 5197
+ 5075 104
= 5199 8
+ 58 5075
+ 5201 595
= 5202 241
imp 5200 5203
imp 655 5204
all 5205
all 5206
all 5207
spec 684 4858 697
spec 5208 939 5209
spec 5198 54 5210
spec 5190 4858 5211
spec 5183 104 5212
mp 635 5213 703
+ 5000 1118
= 5215 5000
imp 2230 5216
imp 635 5217
+ 5005 1125
= 5219 650
imp 2236 5220
imp 635 5221
all 5222
+ 5011 1133
= 5224 241
imp 2243 5225
imp 655 5226
all 5227
all 5228
+ 58 2089
+ 5230 595
= 5231 241
imp 2251 5232
imp 655 5233
all 5234
all 5235
all 5236
spec 684 500 697
spec 5237 938 5238
spec 5229 54 5239
spec 5223 500 5240
spec 5218 119 5241
mp 635 5242 703
mp 2228 5243 2292
mp 5177 5214 5244
mp 5138 5175 5245
mp 5096 5136 5246
mp 5047 5094 5247
= 3155 5044
+ 499 5048
= 3145 5250
+ 5250 0
= 3146 5252
imp 211 5253
imp 5251 5254
= 3174 8
= 3175 11
imp 1188 5257
imp 5256 5258
all 5259
= 3201 8
+ 3201 20
= 5262 11
imp 211 5263
imp 5261 5264
all 5265
all 5266
spec 218 3155 366
spec 5267 8 5268
spec 5260 5044 5269
spec 5255 943 5270
= 3145 0
+ 538 501
+ 223 5273
+ 499 5274
+ 51 5275
+ 511 3698
+ 499 5277
+ 51 5278
+ 5276 5279
+ 5275 5278
= 5281 5043
+ 562 520
+ 480 5283
+ 223 5284
+ 538 3709
+ 223 5286
+ 5285 5287
= 5288 5048
+ 51 5285
+ 51 5287
+ 5290 5291
= 5292 5051
imp 5289 5293
imp 510 5294
+ 482 547
+ 481 5296
+ 480 5297
+ 562 3724
+ 480 5299
+ 5298 5300
= 5301 8
+ 51 5298
+ 51 5300
+ 5303 5304
= 5305 556
imp 5302 5306
imp 510 5307
all 5308
+ 518 571
+ 492 5310
+ 481 5311
+ 482 3740
+ 481 5313
+ 5312 5314
= 5315 8
+ 51 5312
+ 51 5314
+ 5317 5318
= 5319 241
imp 5316 5320
imp 561 5321
all 5322
all 5323
+ 545 2090
+ 512 5325
+ 492 5326
+ 5327 104
= 5328 8
+ 51 5327
+ 5330 595
= 5331 241
imp 5329 5332
imp 561 5333
all 5334
all 5335
all 5336
spec 611 5275 624
spec 5337 5278 5338
spec 5324 1 5339
spec 5309 5043 5340
spec 5295 0 5341
mp 510 5342 630
+ 5274 5277
= 5344 4860
+ 5284 5286
= 5346 4868
+ 51 5284
+ 51 5286
+ 5348 5349
= 5350 5099
imp 5347 5351
imp 510 5352
+ 5297 5299
= 5354 8
+ 51 5297
+ 51 5299
+ 5356 5357
= 5358 556
imp 5355 5359
imp 510 5360
all 5361
+ 5311 5313
= 5363 8
+ 51 5311
+ 51 5313
+ 5365 5366
= 5367 241
imp 5364 5368
imp 561 5369
all 5370
all 5371
+ 5326 104
= 5373 8
+ 51 5326
+ 5375 595
= 5376 241
imp 5374 5377
imp 561 5378
all 5379
all 5380
all 5381
spec 611 5274 624
spec 5382 5277 5383
spec 5372 1 5384
spec 5362 4860 5385
spec 5353 8 5386
mp 510 5387 630
+ 5273 3698
= 5389 4859
+ 5283 3709
= 5391 4867
+ 51 5283
+ 58 3709
+ 5393 5394
= 5395 4942
imp 5392 5396
imp 846 5397
+ 5296 3724
= 5399 8
+ 51 5296
+ 58 3724
+ 5401 5402
= 5403 650
imp 5400 5404
imp 846 5405
all 5406
+ 5310 3740
= 5408 8
+ 51 5310
+ 58 3740
+ 5410 5411
= 5412 241
imp 5409 5413
imp 859 5414
all 5415
all 5416
+ 5325 104
= 5418 8
+ 51 5325
+ 5420 867
= 5421 241
imp 5419 5422
imp 859 5423
all 5424
all 5425
all 5426
spec 882 5273 883
spec 5427 3698 5428
spec 5417 54 5429
spec 5407 4859 5430
spec 5398 20 5431
mp 846 5432 889
+ 501 3697
= 5434 4858
+ 520 3708
= 5436 4866
+ 58 520
+ 5438 3867
= 5439 4973
imp 5437 5440
imp 635 5441
+ 547 3723
= 5443 8
+ 58 547
+ 5445 3875
= 5446 650
imp 5444 5447
imp 635 5448
all 5449
+ 571 3739
= 5451 8
+ 58 571
+ 5453 3884
= 5454 241
imp 5452 5455
imp 655 5456
all 5457
all 5458
+ 58 2090
+ 5460 595
= 5461 241
imp 2212 5462
imp 655 5463
all 5464
all 5465
all 5466
spec 684 501 697
spec 5467 3697 5468
spec 5459 54 5469
spec 5450 4858 5470
spec 5442 104 5471
mp 635 5472 703
+ 802 3905
= 5474 5000
imp 2230 5475
imp 846 5476
+ 811 3910
= 5478 650
imp 2236 5479
imp 846 5480
all 5481
+ 820 3916
= 5483 241
imp 2243 5484
imp 859 5485
all 5486
all 5487
+ 2252 867
= 5489 241
imp 2251 5490
imp 859 5491
all 5492
all 5493
all 5494
spec 882 500 883
spec 5495 938 5496
spec 5488 54 5497
spec 5482 500 5498
spec 5477 119 5499
mp 846 5500 889
mp 2228 5501 2292
mp 5435 5473 5502
mp 5390 5433 5503
mp 5345 5388 5504
mp 5282 5343 5505
= 3140 5279
= 3154 5276
+ 499 5285
= 3143 5509
= 3144 0
+ 5509 0
= 3145 5512
imp 5511 5513
imp 5510 5514
= 3172 8
= 3173 0
= 3174 11
imp 5517 5518
imp 5516 5519
all 5520
= 3199 8
+ 3199 20
= 5523 11
imp 211 5524
imp 5522 5525
all 5526
all 5527
spec 218 3154 366
spec 5528 3140 5529
spec 5521 5276 5530
spec 5515 5279 5531
= 3143 0
+ 5276 1688
+ 5275 1687
= 5535 5275
+ 5285 1692
= 5537 5285
+ 5290 1695
= 5539 5290
imp 5538 5540
imp 510 5541
+ 5298 1705
= 5543 8
+ 5303 1709
= 5545 556
imp 5544 5546
imp 510 5547
all 5548
+ 5312 1720
= 5550 8
+ 5317 1724
= 5552 241
imp 5551 5553
imp 561 5554
all 5555
all 5556
spec 5337 1687 5338
spec 5557 1 5558
spec 5549 5275 5559
spec 5542 0 5560
mp 510 5561 630
+ 5274 941
= 5563 5274
+ 5284 951
= 5565 5284
+ 5348 1757
= 5567 5348
imp 5566 5568
imp 510 5569
+ 5297 965
= 5571 8
+ 5356 1765
= 5573 556
imp 5572 5574
imp 510 5575
all 5576
+ 5311 980
= 5578 8
+ 5365 1774
= 5580 241
imp 5579 5581
imp 561 5582
all 5583
all 5584
spec 5382 941 5383
spec 5585 1 5586
spec 5577 5274 5587
spec 5570 8 5588
mp 510 5589 630
+ 5273 940
= 5591 5273
+ 5283 950
= 5593 5283
+ 5393 1056
= 5595 5393
imp 5594 5596
imp 510 5597
+ 5296 964
= 5599 8
+ 5401 1063
= 5601 556
imp 5600 5602
imp 510 5603
all 5604
+ 5310 979
= 5606 8
+ 5410 1071
= 5608 241
imp 5607 5609
imp 561 5610
all 5611
all 5612
+ 5420 595
= 5614 241
imp 5419 5615
imp 561 5616
all 5617
all 5618
all 5619
spec 611 5273 624
spec 5620 940 5621
spec 5613 1 5622
spec 5605 5273 5623
spec 5598 20 5624
mp 510 5625 630
+ 5438 1087
= 5627 5438
imp 2191 5628
imp 635 5629
+ 5445 1094
= 5631 650
imp 2197 5632
imp 635 5633
all 5634
+ 5453 1102
= 5636 241
imp 2204 5637
imp 655 5638
all 5639
all 5640
spec 5467 939 5468
spec 5641 54 5642
spec 5635 501 5643
spec 5630 104 5644
mp 635 5645 703
mp 2189 5646 2293
mp 5592 5626 5647
mp 5564 5590 5648
mp 5536 5562 5649
= 3153 5276
= 3142 5509
= 3143 5512
imp 1962 5653
imp 5652 5654
= 3171 8
= 3172 11
imp 1962 5657
imp 5656 5658
all 5659
= 3198 8
+ 3198 20
= 5662 11
imp 211 5663
imp 5661 5664
all 5665
all 5666
spec 218 3153 366
spec 5667 1 5668
spec 5660 5276 5669
spec 5655 1688 5670
= 3142 0
+ 4133 505
+ 4132 504
= 5674 5275
+ 4141 523
= 5676 5285
+ 4146 532
= 5678 5290
imp 5677 5679
imp 510 5680
+ 4153 550
= 5682 8
+ 4158 554
= 5684 556
imp 5683 5685
imp 510 5686
all 5687
+ 4166 574
= 5689 8
+ 4171 578
= 5691 241
imp 5690 5692
imp 561 5693
all 5694
all 5695
spec 4191 504 4192
spec 5696 1 5697
spec 5688 5275 5698
spec 5681 0 5699
mp 510 5700 630
+ 4131 503
= 5702 5274
+ 4140 522
= 5704 5284
+ 4202 639
= 5706 5348
imp 5705 5707
imp 510 5708
+ 4152 549
= 5710 8
+ 4210 648
= 5712 556
imp 5711 5713
imp 510 5714
all 5715
+ 4165 573
= 5717 8
+ 4219 659
= 5719 241
imp 5718 5720
imp 561 5721
all 5722
all 5723
spec 4236 503 4237
spec 5724 1 5725
spec 5716 5274 5726
spec 5709 8 5727
mp 510 5728 630
+ 3967 502
= 5730 5273
+ 3974 521
= 5732 5283
+ 4247 710
= 5734 5393
imp 5733 5735
imp 510 5736
+ 3984 548
= 5738 8
+ 4255 719
= 5740 556
imp 5739 5741
imp 510 5742
all 5743
+ 3995 572
= 5745 8
+ 4264 728
= 5747 241
imp 5746 5748
imp 561 5749
all 5750
all 5751
+ 4274 595
= 5753 241
imp 4273 5754
imp 561 5755
all 5756
all 5757
all 5758
spec 611 3967 624
spec 5759 502 5760
spec 5752 1 5761
spec 5744 5273 5762
spec 5737 20 5763
mp 510 5764 630
+ 939 501
= 5766 501
+ 949 520
= 5768 520
+ 4082 756
= 5770 5438
imp 5769 5771
imp 635 5772
+ 963 547
= 5774 8
+ 4087 765
= 5776 650
imp 5775 5777
imp 635 5778
all 5779
+ 978 571
= 5781 8
+ 4093 774
= 5783 241
imp 5782 5784
imp 655 5785
all 5786
all 5787
spec 4318 501 4319
spec 5788 54 5789
spec 5780 501 5790
spec 5773 104 5791
mp 635 5792 703
+ 938 500
= 5794 500
+ 948 519
= 5796 519
+ 1118 802
= 5798 802
imp 5797 5799
imp 510 5800
+ 962 546
= 5802 8
+ 1125 811
= 5804 556
imp 5803 5805
imp 510 5806
all 5807
+ 977 570
= 5809 8
+ 1133 820
= 5811 241
imp 5810 5812
imp 561 5813
all 5814
all 5815
spec 3001 500 3002
spec 5816 1 5817
spec 5808 500 5818
spec 5801 119 5819
mp 510 5820 630
+ 1145 848
= 5822 848
imp 846 5823
imp 846 5824
= 5822 650
imp 2707 5826
imp 846 5827
all 5828
= 5822 241
imp 2707 5830
imp 859 5831
all 5832
all 5833
spec 3028 54 3029
spec 5834 54 5835
spec 5829 54 5836
spec 5825 231 5837
mp 846 5838 889
mp 846 5839 889
mp 5795 5821 5840
mp 5767 5793 5841
mp 5731 5765 5842
mp 5703 5729 5843
mp 5675 5701 5844
= 3142 4389
imp 910 5846
imp 4388 5847
= 3171 11
imp 916 5849
imp 4393 5850
all 5851
spec 4405 260 4406
spec 5852 4133 5853
spec 5848 505 5854
mp 4386 5855 4471
mp 906 5856 1681
subst 5672 5673 5276 5845 5857
mp 5651 5671 5858
mp 1958 5859 2365
subst 5533 5534 5276 5650 5860
mp 5508 5532 5861
+ 4136 3701
+ 4135 3700
= 5864 5278
+ 4143 3711
= 5866 5287
+ 4147 3715
= 5868 5291
imp 5867 5869
imp 510 5870
+ 4155 3726
= 5872 8
+ 4159 3730
= 5874 556
imp 5873 5875
imp 510 5876
all 5877
+ 4168 3742
= 5879 8
+ 4172 3746
= 5881 241
imp 5880 5882
imp 561 5883
all 5884
all 5885
+ 518 2833
+ 492 5887
+ 5888 104
= 5889 8
+ 51 5888
+ 5891 595
= 5892 241
imp 5890 5893
imp 561 5894
all 5895
all 5896
all 5897
spec 611 4135 624
spec 5898 3700 5899
spec 5886 1 5900
spec 5878 5278 5901
spec 5871 0 5902
mp 510 5903 630
+ 4134 3699
= 5905 5277
+ 4142 3710
= 5907 5286
+ 4203 3777
= 5909 5349
imp 5908 5910
imp 510 5911
+ 4154 3725
= 5913 8
+ 4211 3785
= 5915 556
imp 5914 5916
imp 510 5917
all 5918
+ 4167 3741
= 5920 8
+ 4220 3794
= 5922 241
imp 5921 5923
imp 561 5924
all 5925
all 5926
+ 5887 104
= 5928 8
+ 51 5887
+ 5930 595
= 5931 241
imp 5929 5932
imp 561 5933
all 5934
all 5935
all 5936
spec 611 4134 624
spec 5937 3699 5938
spec 5927 1 5939
spec 5919 5277 5940
spec 5912 8 5941
mp 510 5942 630
+ 940 3698
= 5944 3698
+ 950 3709
= 5946 3709
+ 4248 3822
= 5948 5394
imp 5947 5949
imp 635 5950
+ 964 3724
= 5952 8
+ 4256 3830
= 5954 650
imp 5953 5955
imp 635 5956
all 5957
+ 979 3740
= 5959 8
+ 4265 3839
= 5961 241
imp 5960 5962
imp 655 5963
all 5964
all 5965
+ 58 2833
+ 5967 595
= 5968 241
imp 2915 5969
imp 655 5970
all 5971
all 5972
all 5973
spec 684 940 697
spec 5974 3698 5975
spec 5966 54 5976
spec 5958 3698 5977
spec 5951 20 5978
mp 635 5979 703
+ 939 3697
= 5981 3697
+ 949 3708
= 5983 3708
+ 1087 3867
= 5985 3867
imp 5984 5986
imp 510 5987
+ 963 3723
= 5989 8
+ 1094 3875
= 5991 556
imp 5990 5992
imp 510 5993
all 5994
+ 978 3739
= 5996 8
+ 1102 3884
= 5998 241
imp 5997 5999
imp 561 6000
all 6001
all 6002
spec 2962 3697 2963
spec 6003 1 6004
spec 5995 3697 6005
spec 5988 104 6006
mp 510 6007 630
+ 1118 3905
= 6009 3905
imp 4328 6010
imp 846 6011
+ 1125 3910
= 6013 650
imp 4334 6014
imp 846 6015
all 6016
+ 1133 3916
= 6018 241
imp 4341 6019
imp 859 6020
all 6021
all 6022
+ 2994 867
= 6024 241
imp 2993 6025
imp 859 6026
all 6027
all 6028
all 6029
spec 882 938 883
spec 6030 938 6031
spec 6023 54 6032
spec 6017 938 6033
spec 6012 119 6034
mp 846 6035 889
mp 4326 6036 4379
mp 5982 6008 6037
mp 5945 5980 6038
mp 5906 5943 6039
mp 5865 5904 6040
= 104 4473
+ 4473 0
= 3144 6043
imp 3945 6044
imp 6042 6045
= 119 8
= 3173 11
imp 1579 6048
imp 6047 6049
all 6050
+ 231 20
= 6052 11
imp 211 6053
imp 4393 6054
all 6055
all 6056
spec 218 20 366
spec 6057 119 6058
spec 6051 4136 6059
spec 6046 3701 6060
mp 4385 6061 4521
mp 3941 6062 4605
subst 5511 5863 5279 6041 6063
mp 5507 5862 6064
subst 5272 5280 5044 5506 6065
mp 5249 5271 6066
mp 1179 6067 1360
subst 5029 5045 4862 5248 6068
mp 5028 5042 6069
subst 4857 4863 3233 5027 6070
spec 221 3156 366
subst 4854 4855 3233 6071 6072
mp 4830 4853 6073
mp 1958 6074 2365
subst 3228 4617 3233 4829 6075
subst 3228 3233 3219 4616 6076
mp 3225 3226 6077
intro 6078
mp 3170 3223 6079
+ 3160 0
= 6081 3145
imp 6082 86
all 6083
imp 6084 86
+ 3181 0
= 6086 3174
imp 6087 86
all 6088
imp 6089 86
+ 3174 8
= 3187 6091
imp 6092 86
all 6093
imp 6094 86
imp 406 6095
imp 6090 6096
+ 3486 0
= 6098 3201
imp 6099 86
all 6100
imp 6101 86
+ 3488 0
+ 3201 8
= 6103 6104
imp 6105 86
all 6106
imp 6107 86
imp 100 6108
imp 6102 6109
all 6110
+ 400 230
+ 54 6112
+ 6113 453
+ 6114 231
+ 6115 0
= 6116 104
imp 6117 86
all 6118
imp 6119 86
+ 6115 20
+ 6121 0
= 6122 127
imp 6123 86
all 6124
imp 6125 86
imp 100 6126
imp 6120 6127
all 6128
all 6129
spec 136 3218 366
spec 6130 3155 6131
spec 6111 260 6132
spec 6097 8 6133
= 28 3144
imp 6135 86
all 6136
imp 6137 86
+ 3159 0
= 6139 3143
imp 6140 86
all 6141
imp 6142 86
+ 3180 0
= 6144 3172
imp 6145 86
all 6146
imp 6147 86
+ 3172 8
= 6086 6149
imp 6150 86
all 6151
imp 6152 86
imp 113 6153
imp 6148 6154
+ 3485 0
= 6156 3199
imp 6157 86
all 6158
imp 6159 86
+ 3682 0
+ 3199 8
= 6161 6162
imp 6163 86
all 6164
imp 6165 86
imp 100 6166
imp 6160 6167
all 6168
+ 6114 0
= 6170 104
imp 6171 86
all 6172
imp 6173 86
+ 6114 20
+ 6175 0
= 6176 127
imp 6177 86
all 6178
imp 6179 86
imp 100 6180
imp 6174 6181
all 6182
all 6183
spec 136 3217 366
spec 6184 3154 6185
spec 6169 8 6186
spec 6155 3140 6187
= 4553 1
imp 6189 86
all 6190
imp 6191 86
+ 3158 0
= 6193 3142
imp 6194 86
all 6195
imp 6196 86
+ 3179 0
= 6198 3171
imp 6199 86
all 6200
imp 6201 86
= 372 8
imp 6203 86
all 6204
imp 6205 86
+ 3171 8
= 6144 6207
imp 6208 86
all 6209
imp 6210 86
imp 6206 6211
imp 6202 6212
+ 3484 0
= 6214 3198
imp 6215 86
all 6216
imp 6217 86
+ 3956 0
+ 3198 8
= 6219 6220
imp 6221 86
all 6222
imp 6223 86
imp 100 6224
imp 6218 6225
all 6226
+ 6113 0
= 6228 104
imp 6229 86
all 6230
imp 6231 86
+ 6113 20
+ 6233 0
= 6234 127
imp 6235 86
all 6236
imp 6237 86
imp 100 6238
imp 6232 6239
all 6240
all 6241
spec 136 3216 366
spec 6242 3153 6243
spec 6227 119 6244
spec 6213 1 6245
+ 234 0
= 6247 393
imp 6248 86
all 6249
imp 6250 86
= 220 119
imp 6252 86
all 6253
imp 6254 86
= 220 231
imp 6256 86
all 6257
imp 6258 86
+ 3178 0
= 6260 8
imp 6261 86
all 6262
imp 6263 86
+ 231 8
= 6198 6265
imp 6266 86
all 6267
imp 6268 86
imp 6264 6269
imp 6259 6270
+ 934 0
+ 230 8
= 6272 6273
imp 6274 86
all 6275
imp 6276 86
imp 100 6277
imp 370 6278
all 6279
= 6272 127
imp 6281 86
all 6282
imp 6283 86
imp 100 6284
imp 319 6285
all 6286
all 6287
spec 136 54 366
spec 6288 104 6289
spec 6280 212 6290
spec 6271 260 6291
= 54 104
imp 1203 255
spec 102 54 366
spec 6294 104 6295
= 0 119
refl 104
law 6298
subst 6297 104 54 366 6299
mp 6293 6296 6300
mp 6255 6292 6301
= 212 260
imp 4118 6264
spec 102 212 366
spec 6304 260 6305
mp 6303 6306 366
mp 6251 6302 6307
mp 6197 6246 6308
imp 3945 6206
spec 102 119 366
spec 6310 1 6311
mp 361 6312 366
mp 6192 6309 6313
mp 6143 6188 6314
imp 211 113
spec 102 8 366
spec 6316 3140 6317
mp 3141 6318 366
mp 6138 6315 6319
mp 6085 6134 6320
mp 398 6321 366
mp 3166 6080 6322
mp 3152 3157 6323
intro 6324
mp 399 414 6325
mp 384 392 6326
+ 3158 20
+ 6328 230
s 6329
+ 6330 0
= 6331 6329
imp 6332 86
all 6333
imp 6334 86
+ 3216 8
+ 6336 231
spec 164 6337 366
+ 3142 3144
+ 6339 151
+ 6340 0
= 6341 6329
imp 6342 86
all 6343
imp 6344 86
= 6331 6340
imp 6346 86
all 6347
imp 6348 86
+ 3179 104
+ 6350 400
s 6351
+ 6352 0
+ 3171 3173
+ 6354 280
= 6353 6355
imp 6356 86
all 6357
imp 6358 86
+ 6355 0
= 6360 8
imp 6361 86
all 6362
imp 6363 86
= 6353 8
imp 6365 86
all 6366
imp 6367 86
imp 6364 6368
imp 6359 6369
+ 3484 119
+ 6371 453
s 6372
+ 6373 0
= 6374 20
imp 6375 86
all 6376
imp 6377 86
= 6374 8
imp 6379 86
all 6380
imp 6381 86
imp 100 6382
imp 6378 6383
all 6384
+ 3153 3140
+ 6386 9
s 6337
spec 117 6388 366
spec 6385 6387 6389
spec 6370 6337 6390
+ 6388 119
= 6392 6387
spec 6347 119 366
+ 6330 231
= 6395 0
= 0 6340
= 6340 0
+ 5044 498
+ 5043 497
= 6400 3232
+ 5048 517
= 6402 3252
+ 5051 531
= 6404 3256
imp 6403 6405
imp 510 6406
+ 5056 544
= 6408 8
+ 5059 553
= 6410 556
imp 6409 6411
imp 510 6412
all 6413
+ 5065 568
= 6415 8
+ 5068 577
= 6417 241
imp 6416 6418
imp 561 6419
all 6420
all 6421
spec 5088 497 5089
spec 6422 1 6423
spec 6414 3232 6424
spec 6407 0 6425
mp 510 6426 630
+ 4860 496
= 6428 3231
+ 4868 516
= 6430 3251
+ 5099 638
= 6432 3311
imp 6431 6433
imp 846 6434
+ 4879 543
= 6436 8
+ 5106 647
= 6438 650
imp 6437 6439
imp 846 6440
all 6441
+ 4891 567
= 6443 8
+ 5114 658
= 6445 241
imp 6444 6446
imp 859 6447
all 6448
all 6449
spec 5130 496 5131
spec 6450 54 6451
spec 6442 3231 6452
spec 6435 8 6453
mp 846 6454 889
+ 4859 495
= 6456 3230
+ 4867 515
= 6458 3250
+ 4942 709
= 6460 3354
imp 6459 6461
imp 635 6462
+ 4878 542
= 6464 8
+ 4949 718
= 6466 650
imp 6465 6467
imp 635 6468
all 6469
+ 4890 566
= 6471 8
+ 4957 727
= 6473 241
imp 6472 6474
imp 655 6475
all 6476
all 6477
spec 5169 495 5170
spec 6478 54 6479
spec 6470 3230 6480
spec 6463 20 6481
mp 635 6482 703
+ 4858 494
= 6484 3229
+ 4866 514
= 6486 3249
+ 4973 755
= 6488 3397
imp 6487 6489
imp 635 6490
+ 4877 541
= 6492 8
+ 4980 764
= 6494 650
imp 6493 6495
imp 635 6496
all 6497
+ 4889 565
= 6499 8
+ 4988 773
= 6501 241
imp 6500 6502
imp 655 6503
all 6504
all 6505
spec 5208 494 5209
spec 6506 54 6507
spec 6498 3229 6508
spec 6491 104 6509
mp 635 6510 703
+ 500 493
= 6512 484
+ 519 513
= 6514 525
+ 5000 801
= 6516 3436
imp 6515 6517
imp 635 6518
+ 546 540
= 6520 8
+ 5005 810
= 6522 650
imp 6521 6523
imp 635 6524
all 6525
+ 570 564
= 6527 8
+ 5011 819
= 6529 241
imp 6528 6530
imp 655 6531
all 6532
all 6533
spec 5237 493 5238
spec 6534 54 6535
spec 6526 484 6536
spec 6519 119 6537
mp 635 6538 703
+ 848 847
= 6540 850
imp 844 6541
imp 635 6542
= 6540 650
imp 854 6544
imp 635 6545
all 6546
= 6540 241
imp 854 6548
imp 655 6549
all 6550
all 6551
spec 2285 54 2286
spec 6552 54 6553
spec 6547 483 6554
spec 6543 231 6555
mp 635 6556 703
mp 844 6557 899
mp 6513 6539 6558
mp 6485 6511 6559
mp 6457 6483 6560
mp 6429 6455 6561
mp 6401 6427 6562
= 6386 5044
= 6339 5250
= 6340 5252
imp 932 6566
imp 6565 6567
= 6354 8
= 6355 11
imp 2744 6570
imp 6569 6571
all 6572
+ 3198 3200
= 6574 8
+ 6574 20
= 6576 11
imp 211 6577
imp 6575 6578
all 6579
all 6580
spec 218 6386 366
spec 6581 9 6582
spec 6573 5044 6583
spec 6568 498 6584
= 6339 0
= 6339 5512
imp 5511 6587
imp 5652 6588
= 6354 11
imp 5517 6590
imp 5656 6591
all 6592
spec 5667 3140 5668
spec 6593 5276 6594
spec 6589 5279 6595
mp 5651 6596 5858
mp 5507 6597 6064
subst 6586 5280 5044 5506 6598
mp 6564 6585 6599
mp 907 6600 1364
subst 6398 6399 3233 6563 6601
refl 6387
law 6603
subst 6397 6387 3233 6602 6604
+ 538 485
+ 511 6606
+ 479 6607
+ 51 6608
+ 6609 3701
+ 6608 3700
= 6611 3232
+ 562 526
+ 538 6613
+ 511 6614
+ 6615 3711
= 6616 3252
+ 51 6615
+ 6618 3715
= 6619 3256
imp 6617 6620
imp 510 6621
+ 482 1701
+ 562 6623
+ 538 6624
+ 6625 3726
= 6626 8
+ 51 6625
+ 6628 3730
= 6629 556
imp 6627 6630
imp 510 6631
all 6632
+ 518 1716
+ 482 6634
+ 562 6635
+ 6636 3742
= 6637 8
+ 51 6636
+ 6639 3746
= 6640 241
imp 6638 6641
imp 561 6642
all 6643
all 6644
+ 545 1733
+ 518 6646
+ 482 6647
+ 6648 104
= 6649 8
+ 51 6648
+ 6651 595
= 6652 241
imp 6650 6653
imp 561 6654
all 6655
all 6656
all 6657
spec 611 6608 624
spec 6658 3700 6659
spec 6645 1 6660
spec 6633 3232 6661
spec 6622 0 6662
mp 510 6663 630
+ 6607 3699
= 6665 3231
+ 6614 3710
= 6667 3251
+ 58 6614
+ 6669 3777
= 6670 3311
imp 6668 6671
imp 635 6672
+ 6624 3725
= 6674 8
+ 58 6624
+ 6676 3785
= 6677 650
imp 6675 6678
imp 635 6679
all 6680
+ 6635 3741
= 6682 8
+ 58 6635
+ 6684 3794
= 6685 241
imp 6683 6686
imp 655 6687
all 6688
all 6689
+ 6647 104
= 6691 8
+ 58 6647
+ 6693 595
= 6694 241
imp 6692 6695
imp 655 6696
all 6697
all 6698
all 6699
spec 684 6607 697
spec 6700 3699 6701
spec 6690 54 6702
spec 6681 3231 6703
spec 6673 8 6704
mp 635 6705 703
+ 6606 3698
= 6707 3230
+ 6613 3709
= 6709 3250
+ 58 6613
+ 6711 3822
= 6712 3354
imp 6710 6713
imp 635 6714
+ 6623 3724
= 6716 8
+ 58 6623
+ 6718 3830
= 6719 650
imp 6717 6720
imp 635 6721
all 6722
+ 6634 3740
= 6724 8
+ 58 6634
+ 6726 3839
= 6727 241
imp 6725 6728
imp 655 6729
all 6730
all 6731
+ 6646 104
= 6733 8
+ 58 6646
+ 6735 595
= 6736 241
imp 6734 6737
imp 655 6738
all 6739
all 6740
all 6741
spec 684 6606 697
spec 6742 3698 6743
spec 6732 54 6744
spec 6723 3230 6745
spec 6715 20 6746
mp 635 6747 703
+ 485 3697
= 6749 3229
+ 526 3708
= 6751 3249
+ 58 526
+ 6753 3867
= 6754 3397
imp 6752 6755
imp 635 6756
+ 1701 3723
= 6758 8
+ 58 1701
+ 6760 3875
= 6761 650
imp 6759 6762
imp 635 6763
all 6764
+ 1716 3739
= 6766 8
+ 58 1716
+ 6768 3884
= 6769 241
imp 6767 6770
imp 655 6771
all 6772
all 6773
+ 58 1733
+ 6775 595
= 6776 241
imp 1864 6777
imp 655 6778
all 6779
all 6780
all 6781
spec 684 485 697
spec 6782 3697 6783
spec 6774 54 6784
spec 6765 3229 6785
spec 6757 104 6786
mp 635 6787 703
+ 804 3905
= 6789 3436
imp 1882 6790
imp 846 6791
+ 1889 3910
= 6793 650
imp 1888 6794
imp 846 6795
all 6796
+ 1897 3916
= 6798 241
imp 1896 6799
imp 859 6800
all 6801
all 6802
+ 1906 867
= 6804 241
imp 1905 6805
imp 859 6806
all 6807
all 6808
all 6809
spec 882 484 883
spec 6810 938 6811
spec 6803 54 6812
spec 6797 484 6813
spec 6792 119 6814
mp 846 6815 889
mp 1880 6816 1952
mp 6750 6788 6817
mp 6708 6748 6818
mp 6666 6706 6819
mp 6612 6664 6820
= 6388 6609
+ 499 6615
= 6330 6823
+ 6823 0
= 6395 6825
imp 3945 6826
imp 6824 6827
= 6352 8
+ 6352 230
= 6830 11
imp 1579 6831
imp 6829 6832
all 6833
= 6373 8
+ 6373 20
= 6836 11
imp 211 6837
imp 6835 6838
all 6839
all 6840
spec 218 6388 366
spec 6841 119 6842
spec 6834 6609 6843
spec 6828 3701 6844
= 6330 0
+ 54 6337
+ 54 6329
= 6848 0
+ 511 5273
+ 479 6850
+ 51 6851
+ 937 6852
+ 936 6851
= 6854 6608
+ 538 5283
+ 511 6856
+ 947 6857
= 6858 6615
+ 51 6857
+ 955 6860
= 6861 6618
imp 6859 6862
imp 510 6863
+ 562 5296
+ 538 6865
+ 961 6866
= 6867 8
+ 51 6866
+ 969 6869
= 6870 556
imp 6868 6871
imp 510 6872
all 6873
+ 482 5310
+ 562 6875
+ 976 6876
= 6877 8
+ 51 6876
+ 984 6879
= 6880 241
imp 6878 6881
imp 561 6882
all 6883
all 6884
spec 1002 6851 1003
spec 6885 1 6886
spec 6874 6608 6887
spec 6864 0 6888
mp 510 6889 630
+ 496 6850
= 6891 6607
+ 516 6856
= 6893 6614
+ 58 6856
+ 1013 6895
= 6896 6669
imp 6894 6897
imp 846 6898
+ 543 6865
= 6900 8
+ 58 6865
+ 1021 6902
= 6903 650
imp 6901 6904
imp 846 6905
all 6906
+ 567 6875
= 6908 8
+ 58 6875
+ 1030 6910
= 6911 241
imp 6909 6912
imp 859 6913
all 6914
all 6915
spec 1045 6850 1046
spec 6916 54 6917
spec 6907 6607 6918
spec 6899 8 6919
mp 846 6920 889
+ 495 5273
= 6922 6606
+ 515 5283
= 6924 6613
+ 58 5283
+ 709 6926
= 6927 6711
imp 6925 6928
imp 846 6929
+ 542 5296
= 6931 8
+ 58 5296
+ 718 6933
= 6934 650
imp 6932 6935
imp 846 6936
all 6937
+ 566 5310
= 6939 8
+ 58 5310
+ 727 6941
= 6942 241
imp 6940 6943
imp 859 6944
all 6945
all 6946
spec 4075 5273 4076
spec 6947 54 6948
spec 6938 6606 6949
spec 6930 20 6950
mp 846 6951 889
+ 755 5438
= 6953 6753
imp 754 6954
imp 846 6955
+ 764 5445
= 6957 650
imp 763 6958
imp 846 6959
all 6960
+ 773 5453
= 6962 241
imp 772 6963
imp 859 6964
all 6965
all 6966
spec 4106 501 4107
spec 6967 54 6968
spec 6961 485 6969
spec 6956 104 6970
mp 846 6971 889
mp 752 6972 901
mp 6923 6952 6973
mp 6892 6921 6974
mp 6855 6890 6975
= 6337 6852
= 6329 0
= 6848 1183
imp 6978 6979
imp 1182 6980
= 6351 0
+ 54 6351
= 6983 11
imp 6982 6984
imp 1187 6985
all 6986
spec 1197 6337 1198
spec 6987 937 6988
spec 6981 6852 6989
mp 1180 6990 1267
+ 479 3694
+ 51 6992
+ 6993 1373
+ 6992 1372
= 6995 6851
+ 511 3706
+ 6997 1381
= 6998 6857
+ 51 6997
+ 7000 1384
= 7001 6860
imp 6999 7002
imp 510 7003
+ 538 3721
+ 7005 1393
= 7006 8
+ 51 7005
+ 7008 1396
= 7009 556
imp 7007 7010
imp 510 7011
all 7012
+ 562 3737
+ 7014 1406
= 7015 8
+ 51 7014
+ 7017 1409
= 7018 241
imp 7016 7019
imp 561 7020
all 7021
all 7022
+ 482 3754
+ 7024 104
= 7025 8
+ 51 7024
+ 7027 595
= 7028 241
imp 7026 7029
imp 561 7030
all 7031
all 7032
all 7033
spec 611 6992 624
spec 7034 1372 7035
spec 7023 1 7036
spec 7013 6851 7037
spec 7004 0 7038
mp 510 7039 630
+ 3694 1371
= 7041 6850
+ 3706 1380
= 7043 6856
+ 58 3706
+ 7045 1425
= 7046 6895
imp 7044 7047
imp 635 7048
+ 3721 1392
= 7050 8
+ 58 3721
+ 7052 1432
= 7053 650
imp 7051 7054
imp 635 7055
all 7056
+ 3737 1405
= 7058 8
+ 58 3737
+ 7060 1440
= 7061 241
imp 7059 7062
imp 655 7063
all 7064
all 7065
+ 58 3754
+ 7067 595
= 7068 241
imp 3802 7069
imp 655 7070
all 7071
all 7072
all 7073
spec 684 3694 697
spec 7074 1371 7075
spec 7066 54 7076
spec 7057 6850 7077
spec 7049 8 7078
mp 635 7079 703
+ 3693 1370
= 7081 5273
+ 3705 1379
= 7083 5283
+ 3821 1464
= 7085 6926
imp 7084 7086
imp 635 7087
+ 3720 1391
= 7089 8
+ 3829 1471
= 7091 650
imp 7090 7092
imp 635 7093
all 7094
+ 3736 1404
= 7096 8
+ 3838 1479
= 7098 241
imp 7097 7099
imp 655 7100
all 7101
all 7102
spec 3855 1370 3856
spec 7103 54 7104
spec 7095 5273 7105
spec 7088 20 7106
mp 635 7107 703
+ 3866 1495
= 7109 5438
imp 1494 7110
imp 635 7111
+ 3874 1502
= 7113 650
imp 1501 7114
imp 635 7115
all 7116
+ 3883 1510
= 7118 241
imp 1509 7119
imp 655 7120
all 7121
all 7122
spec 3898 1369 3899
spec 7123 54 7124
spec 7117 501 7125
spec 7112 104 7126
mp 635 7127 703
mp 1492 7128 1573
mp 7082 7108 7129
mp 7042 7080 7130
mp 6996 7040 7131
= 6336 6993
+ 499 6997
= 6328 7134
+ 7134 0
= 6329 7136
imp 1579 7137
imp 7135 7138
= 6350 8
= 6351 11
imp 1583 7141
imp 7140 7142
all 7143
= 6371 8
+ 6371 20
= 7146 11
imp 211 7147
imp 7145 7148
all 7149
all 7150
spec 218 6336 366
spec 7151 231 7152
spec 7144 6993 7153
spec 7139 1373 7154
= 6328 0
+ 3696 943
+ 3695 942
= 7158 6992
+ 3707 952
= 7160 6997
+ 3714 956
= 7162 7000
imp 7161 7163
imp 510 7164
+ 3722 966
= 7166 8
+ 3729 970
= 7168 556
imp 7167 7169
imp 510 7170
all 7171
+ 3738 981
= 7173 8
+ 3745 985
= 7175 241
imp 7174 7176
imp 561 7177
all 7178
all 7179
spec 3765 942 3766
spec 7180 1 7181
spec 7172 6992 7182
spec 7165 0 7183
mp 510 7184 630
+ 3694 941
= 7186 3694
+ 3706 951
= 7188 3706
+ 3776 1014
= 7190 7045
imp 7189 7191
imp 846 7192
+ 3721 965
= 7194 8
+ 3784 1022
= 7196 650
imp 7195 7197
imp 846 7198
all 7199
+ 3737 980
= 7201 8
+ 3793 1031
= 7203 241
imp 7202 7204
imp 859 7205
all 7206
all 7207
+ 3803 867
= 7209 241
imp 3802 7210
imp 859 7211
all 7212
all 7213
all 7214
spec 882 3694 883
spec 7215 941 7216
spec 7208 54 7217
spec 7200 3694 7218
spec 7193 8 7219
mp 846 7220 889
+ 3693 940
= 7222 3693
+ 3705 950
= 7224 3705
+ 3821 1056
= 7226 3821
imp 7225 7227
imp 635 7228
+ 3720 964
= 7230 8
+ 3829 1063
= 7232 650
imp 7231 7233
imp 635 7234
all 7235
+ 3736 979
= 7237 8
+ 3838 1071
= 7239 241
imp 7238 7240
imp 655 7241
all 7242
all 7243
spec 3855 940 3856
spec 7244 54 7245
spec 7236 3693 7246
spec 7229 20 7247
mp 635 7248 703
+ 3866 1087
= 7250 3866
imp 1086 7251
imp 635 7252
+ 3874 1094
= 7254 650
imp 1093 7255
imp 635 7256
all 7257
+ 3883 1102
= 7259 241
imp 1101 7260
imp 655 7261
all 7262
all 7263
spec 3898 939 3899
spec 7264 54 7265
spec 7258 494 7266
spec 7253 104 7267
mp 635 7268 703
mp 1084 7269 1174
mp 7223 7249 7270
mp 7187 7221 7271
mp 7159 7185 7272
= 6328 3946
imp 211 7274
imp 3944 7275
= 6350 11
imp 1188 7277
imp 3950 7278
all 7279
spec 3961 8 3962
spec 7280 3696 7281
spec 7276 943 7282
mp 3942 7283 4525
mp 1179 7284 1360
subst 7156 7157 6993 7273 7285
mp 7133 7155 7286
mp 1578 7287 1677
subst 6978 6994 6852 7132 7288
mp 6977 6991 7289
subst 6849 6853 6609 6976 7290
spec 221 6337 366
subst 6846 6847 6609 7291 7292
mp 6822 6845 7293
mp 3941 7294 4605
subst 6396 6610 3233 6821 7295
subst 6396 3233 6387 6605 7296
mp 6393 6394 7297
intro 7298
mp 6349 6391 7299
+ 6339 0
= 7301 6328
imp 7302 86
all 7303
imp 7304 86
+ 6354 0
= 7306 6350
imp 7307 86
all 7308
imp 7309 86
+ 6350 8
= 6360 7311
imp 7312 86
all 7313
imp 7314 86
imp 2434 7315
imp 7310 7316
+ 6574 0
= 7318 6371
imp 7319 86
all 7320
imp 7321 86
+ 6576 0
+ 6371 8
= 7323 7324
imp 7325 86
all 7326
imp 7327 86
imp 100 7328
imp 7322 7329
all 7330
s 585
+ 400 7332
+ 230 453
+ 7333 7334
+ 7335 0
= 7336 104
imp 7337 86
all 7338
imp 7339 86
+ 7335 20
+ 7341 0
= 7342 127
imp 7343 86
all 7344
imp 7345 86
imp 100 7346
imp 7340 7347
all 7348
all 7349
spec 136 6386 366
spec 7350 6336 7351
spec 7331 9 7352
spec 7317 231 7353
+ 3144 0
= 7355 20
imp 7356 86
all 7357
imp 7358 86
+ 3142 0
= 7360 3158
imp 7361 86
all 7362
imp 7363 86
+ 3171 0
= 7365 3179
imp 7366 86
all 7367
imp 7368 86
+ 3173 0
= 7370 8
imp 7371 86
all 7372
imp 7373 86
+ 3179 8
= 7306 7375
imp 7376 86
all 7377
imp 7378 86
imp 7374 7379
imp 7369 7380
+ 3198 0
= 7382 3484
imp 7383 86
all 7384
imp 7385 86
+ 5662 0
+ 3484 8
= 7387 7388
imp 7389 86
all 7390
imp 7391 86
imp 100 7392
imp 7386 7393
all 7394
+ 7333 0
= 7396 104
imp 7397 86
all 7398
imp 7399 86
+ 7333 20
+ 7401 0
= 7402 127
imp 7403 86
all 7404
imp 7405 86
imp 100 7406
imp 7400 7407
all 7408
all 7409
spec 136 3153 366
spec 7410 3216 7411
spec 7395 3140 7412
spec 7381 8 7413
= 394 234
imp 7415 86
all 7416
imp 7417 86
= 120 54
imp 7419 86
all 7420
imp 7421 86
= 4553 54
imp 7423 86
all 7424
imp 7425 86
= 7365 933
imp 7427 86
all 7428
imp 7429 86
imp 406 7430
imp 7426 7431
= 372 54
imp 7433 86
all 7434
imp 7435 86
+ 4400 0
= 7437 933
imp 7438 86
all 7439
imp 7440 86
imp 100 7441
imp 7436 7442
all 7443
= 3076 104
imp 7445 86
all 7446
imp 7447 86
+ 400 20
+ 7449 0
= 7450 127
imp 7451 86
all 7452
imp 7453 86
imp 100 7454
imp 7448 7455
all 7456
all 7457
spec 136 104 366
spec 7458 54 7459
spec 7444 260 7460
spec 7432 212 7461
= 4553 8
imp 7463 86
all 7464
imp 7465 86
imp 4394 7466
spec 102 104 366
spec 7467 54 7468
mp 3139 7469 366
mp 7422 7462 7470
= 260 212
imp 910 406
spec 102 260 366
spec 7473 212 7474
= 0 234
refl 212
law 7477
subst 7476 212 260 366 7478
mp 7472 7475 7479
mp 7418 7471 7480
mp 7364 7414 7481
= 3140 8
imp 5511 7374
spec 102 3140 366
spec 7484 8 7485
= 0 20
refl 8
law 7488
subst 7487 8 3140 366 7489
mp 7483 7486 7490
mp 7359 7482 7491
mp 7305 7354 7492
mp 2429 7493 366
mp 6345 7300 7494
mp 6335 6338 7495
intro 7496
mp 2430 2438 7497
mp 380 6327 7498
intro 7499
s 3144
+ 7501 0
= 7502 393
imp 7503 86
all 7504
imp 7505 86
= 260 1
= 3140 3140
imp 7507 7508
= 220 393
imp 7510 86
all 7511
imp 7512 86
* 393 0
+ 7514 3144
= 7515 3144
imp 7516 86
all 7517
imp 7518 86
imp 7519 86
imp 7506 7520
imp 7521 86
imp 7513 7522
imp 7523 86
imp 7509 7524
imp 7525 86
imp 7507 3141
+ 7514 20
= 7528 3144
imp 7529 86
all 7530
imp 7531 86
imp 7532 86
imp 2375 7533
imp 7534 86
imp 7513 7535
imp 7536 86
imp 7527 7537
imp 7538 86
= 393 1
= 20 3144
imp 7540 7541
= 220 401
imp 7543 86
all 7544
imp 7545 86
* 401 0
+ 7547 104
= 7548 3173
imp 7549 86
all 7550
imp 7551 86
imp 7552 86
imp 2379 7553
imp 7554 86
imp 7546 7555
imp 7556 86
imp 7542 7557
imp 7558 86
= 0 3144
imp 7540 7560
= 10 401
imp 7562 86
all 7563
imp 7564 86
+ 7547 8
= 7566 3173
imp 7567 86
all 7568
imp 7569 86
imp 7570 86
imp 7565 7571
imp 7572 86
imp 7546 7573
imp 7574 86
imp 7561 7575
imp 7576 86
imp 7577 211
imp 7559 7578
= 401 1
= 8 3173
imp 7580 7581
= 220 454
imp 7583 86
all 7584
imp 7585 86
= 152 454
imp 7587 86
all 7588
imp 7589 86
* 454 0
+ 7591 20
= 7592 3200
imp 7593 86
all 7594
imp 7595 86
imp 7596 86
imp 7590 7597
imp 7598 86
imp 7586 7599
imp 7600 86
imp 7582 7601
imp 7602 86
= 0 3173
imp 7580 7604
= 10 454
imp 7606 86
all 7607
imp 7608 86
+ 7591 8
= 7610 3200
imp 7611 86
all 7612
imp 7613 86
imp 7614 86
imp 7609 7615
imp 7616 86
imp 7586 7617
imp 7618 86
imp 7605 7619
imp 7620 86
imp 7621 96
imp 7603 7622
all 7623
= 8 3200
imp 313 7625
= 325 7334
imp 7627 86
all 7628
imp 7629 86
imp 7630 86
imp 323 7631
imp 7632 86
imp 319 7633
imp 7634 86
imp 7626 7635
imp 7636 86
= 0 3200
imp 313 7638
= 343 7334
imp 7640 86
all 7641
imp 7642 86
imp 7643 86
imp 342 7644
imp 7645 86
imp 319 7646
imp 7647 86
imp 7639 7648
imp 7649 86
imp 7650 96
imp 7637 7651
all 7652
all 7653
spec 359 3140 366
spec 7654 260 7655
spec 7624 8 7656
spec 7579 3140 7657
mp 7539 7658 366
mp 7526 7659 366
intro 7660
refl 3140
law 7662
intro 7663
mp 7509 366 7664
mp 7506 366 366
* 260 1
+ 7667 3140
= 7668 3140
spec 7517 1 366
* 393 1
+ 7671 3144
= 7672 0
+ 1 3140
spec 6 3140 366
+ 0 3144
= 7672 7676
= 7671 0
* 685 1
mul0 685
law 7680
* 0 1
= 7671 7682
+ 231 54
+ 0 230
= 372 7685
spec 18 231 366
spec 7686 54 7687
+ 230 54
= 0 7689
= 7689 0
s 1617
+ 230 1
s 7693
= 7694 176
refl 7692
law 7696
subst 7695 1617 231 1619 7697
addS 231 1
law 7699
subst 7691 7692 260 7698 7700
refl 7684
law 7702
subst 7690 7684 260 7701 7703
subst 910 7684 685 7688 7704
refl 7667
law 7706
subst 7683 260 685 7705 7707
subst 7678 7679 1 7681 7708
refl 7668
law 7710
subst 7677 7667 1 7709 7711
subst 7673 7674 3140 7675 7712
mp 7669 7670 7713
intro 7714
mp 7519 7666 7715
intro 7716
intro 7717
mp 7523 7665 7718
intro 7719
mp 7526 7661 7720
intro 7721
= 394 3144
imp 7723 86
all 7724
imp 7725 86
imp 7726 86
imp 407 7565
spec 204 260 366
spec 7728 3140 7729
s 3145
+ 7731 0
= 7732 3145
imp 7733 86
all 7734
imp 7735 86
spec 164 3155 366
+ 3159 393
+ 7738 0
= 7739 3145
imp 7740 86
all 7741
imp 7742 86
= 7732 7738
imp 7744 86
all 7745
imp 7746 86
s 3174
+ 7748 0
+ 3180 401
= 7749 7750
imp 7751 86
all 7752
imp 7753 86
+ 7750 0
= 7755 8
imp 7756 86
all 7757
imp 7758 86
= 7749 8
imp 7760 86
all 7761
imp 7762 86
imp 7759 7763
imp 7754 7764
s 3201
+ 7766 0
= 7767 20
imp 7768 86
all 7769
imp 7770 86
= 7767 8
imp 7772 86
all 7773
imp 7774 86
imp 100 7775
imp 7771 7776
all 7777
+ 3217 260
s 3155
spec 117 7780 366
spec 7778 7779 7781
spec 7765 3155 7782
+ 7780 1
= 7784 7779
spec 7745 1 366
+ 7731 1
= 7787 0
+ 499 3231
+ 51 7789
= 0 7738
= 7738 0
+ 3500 505
+ 3499 504
= 7794 7789
+ 3504 523
+ 223 3251
= 7796 7797
+ 3507 532
+ 51 7797
= 7799 7800
imp 7798 7801
imp 510 7802
+ 3512 550
= 7804 8
+ 3515 554
= 7806 556
imp 7805 7807
imp 510 7808
all 7809
+ 3521 574
= 7811 8
+ 3524 578
= 7813 241
imp 7812 7814
imp 561 7815
all 7816
all 7817
spec 3541 504 3542
spec 7818 1 7819
spec 7810 7789 7820
spec 7803 0 7821
mp 510 7822 630
+ 3552 639
+ 51 3251
= 7824 7825
imp 3308 7826
imp 510 7827
+ 3559 648
= 7829 556
imp 3316 7830
imp 510 7831
all 7832
+ 3567 659
= 7834 241
imp 3324 7835
imp 561 7836
all 7837
all 7838
+ 3574 595
= 7840 241
imp 3333 7841
imp 561 7842
all 7843
all 7844
all 7845
spec 611 3238 624
spec 7846 503 7847
spec 7839 1 7848
spec 7833 3231 7849
spec 7828 8 7850
mp 510 7851 630
mp 3306 7852 3469
mp 7795 7823 7853
= 7738 3672
imp 910 7855
imp 3671 7856
= 7750 11
imp 916 7858
imp 3676 7859
all 7860
spec 3687 260 3688
spec 7861 3500 7862
spec 7857 505 7863
mp 3669 7864 4607
mp 906 7865 1681
subst 7792 7793 7790 7854 7866
refl 7779
law 7868
subst 7791 7779 7790 7867 7869
+ 7790 1688
+ 7789 1687
= 7872 7789
+ 7797 1692
= 7874 7797
+ 7800 1695
= 7876 7800
imp 7875 7877
imp 510 7878
+ 480 4628
+ 7880 1705
= 7881 8
+ 51 7880
+ 7883 1709
= 7884 556
imp 7882 7885
imp 510 7886
all 7887
+ 481 4640
+ 7889 1720
= 7890 8
+ 51 7889
+ 7892 1724
= 7893 241
imp 7891 7894
imp 561 7895
all 7896
all 7897
+ 492 4653
+ 7899 104
= 7900 8
+ 51 7899
+ 7902 595
= 7903 241
imp 7901 7904
imp 561 7905
all 7906
all 7907
all 7908
spec 611 7789 624
spec 7909 1687 7910
spec 7898 1 7911
spec 7888 7789 7912
spec 7879 0 7913
mp 510 7914 630
+ 7825 1757
= 7916 7825
imp 4674 7917
imp 510 7918
+ 51 4628
+ 7920 1765
= 7921 556
imp 4680 7922
imp 510 7923
all 7924
+ 51 4640
+ 7926 1774
= 7927 241
imp 4688 7928
imp 561 7929
all 7930
all 7931
+ 51 4653
+ 7933 595
= 7934 241
imp 4697 7935
imp 561 7936
all 7937
all 7938
all 7939
spec 611 3231 624
spec 7940 941 7941
spec 7932 1 7942
spec 7925 3231 7943
spec 7919 8 7944
mp 510 7945 630
mp 4672 7946 4827
mp 7873 7915 7947
= 7780 7790
+ 499 7797
= 7731 7950
+ 7950 0
= 7787 7952
imp 1962 7953
imp 7951 7954
= 7748 8
+ 7748 1
= 7957 11
imp 1962 7958
imp 7956 7959
all 7960
= 7766 8
+ 7766 20
= 7963 11
imp 211 7964
imp 7962 7965
all 7966
all 7967
spec 218 7780 366
spec 7968 1 7969
spec 7961 7790 7970
spec 7955 1688 7971
= 7731 0
+ 54 3155
+ 54 3145
= 7975 0
+ 937 5044
+ 936 5043
= 7978 7789
+ 947 5048
= 7980 7797
+ 955 5051
= 7982 7800
imp 7981 7983
imp 510 7984
+ 961 5056
= 7986 8
+ 969 5059
= 7988 556
imp 7987 7989
imp 510 7990
all 7991
+ 976 5065
= 7993 8
+ 984 5068
= 7995 241
imp 7994 7996
imp 561 7997
all 7998
all 7999
spec 1002 5043 1003
spec 8000 1 8001
spec 7992 7789 8002
spec 7985 0 8003
mp 510 8004 630
+ 1013 5099
= 8006 7825
imp 4910 8007
imp 510 8008
+ 1021 5106
= 8010 556
imp 4917 8011
imp 510 8012
all 8013
+ 1030 5114
= 8015 241
imp 4925 8016
imp 561 8017
all 8018
all 8019
spec 1453 4860 1454
spec 8020 1 8021
spec 8014 3231 8022
spec 8009 8 8023
mp 510 8024 630
mp 4908 8025 5025
mp 7979 8005 8026
= 7975 1183
imp 5272 8028
imp 1182 8029
= 3174 0
+ 54 3174
= 8032 11
imp 8031 8033
imp 1187 8034
all 8035
spec 1197 3155 1198
spec 8036 937 8037
spec 8030 5044 8038
mp 1180 8039 1267
mp 5249 8040 6066
subst 7976 7977 7790 8027 8041
spec 221 3155 366
subst 7973 7974 7790 8042 8043
mp 7949 7972 8044
mp 1958 8045 2365
subst 7788 7871 7790 7948 8046
subst 7788 7790 7779 7870 8047
mp 7785 7786 8048
intro 8049
mp 7747 7783 8050
= 7755 6149
imp 8052 86
all 8053
imp 8054 86
imp 406 8055
imp 6148 8056
spec 6169 260 6186
spec 8057 3140 8058
mp 6143 8059 6314
mp 7726 8060 366
mp 7743 8051 8061
mp 7736 7737 8062
intro 8063
mp 7727 7730 8064
mp 7506 7722 8065
mp 3141 7500 8066
intro 8067
+ 483 0
= 8069 393
imp 8070 86
all 8071
imp 8072 86
imp 7507 1250
+ 7514 54
= 8075 54
imp 8076 86
all 8077
imp 8078 86
imp 8079 86
imp 8073 8080
imp 8081 86
imp 7513 8082
imp 8083 86
imp 8074 8084
imp 8085 86
imp 7507 3139
= 259 393
imp 8088 86
all 8089
imp 8090 86
+ 7514 119
= 8092 54
imp 8093 86
all 8094
imp 8095 86
imp 8096 86
imp 8091 8097
imp 8098 86
imp 7513 8099
imp 8100 86
imp 8087 8101
imp 8102 86
= 119 54
imp 7540 8104
= 2400 401
imp 8106 86
all 8107
imp 8108 86
+ 7547 231
= 8110 54
imp 8111 86
all 8112
imp 8113 86
imp 8114 86
imp 8109 8115
imp 8116 86
imp 7546 8117
imp 8118 86
imp 8105 8119
imp 8120 86
= 0 54
imp 7540 8122
= 7566 54
imp 8124 86
all 8125
imp 8126 86
imp 8127 86
imp 7565 8128
imp 8129 86
imp 7546 8130
imp 8131 86
imp 8123 8132
imp 8133 86
imp 8134 4394
imp 8121 8135
= 8 54
imp 7580 8137
= 7592 54
imp 8139 86
all 8140
imp 8141 86
imp 8142 86
imp 7590 8143
imp 8144 86
imp 7586 8145
imp 8146 86
imp 8138 8147
imp 8148 86
imp 7580 8122
= 7610 54
imp 8151 86
all 8152
imp 8153 86
imp 8154 86
imp 7609 8155
imp 8156 86
imp 7586 8157
imp 8158 86
imp 8150 8159
imp 8160 86
imp 8161 96
imp 8149 8162
all 8163
imp 313 8137
= 325 54
imp 8166 86
all 8167
imp 8168 86
imp 8169 86
imp 323 8170
imp 8171 86
imp 319 8172
imp 8173 86
imp 8165 8174
imp 8175 86
imp 313 8122
= 343 54
imp 8178 86
all 8179
imp 8180 86
imp 8181 86
imp 342 8182
imp 8183 86
imp 319 8184
imp 8185 86
imp 8177 8186
imp 8187 86
imp 8188 96
imp 8176 8189
all 8190
all 8191
spec 359 54 366
spec 8192 260 8193
spec 8164 104 8194
spec 8136 54 8195
mp 8103 8196 366
mp 8086 8197 366
intro 8198
intro 1261
mp 8074 366 8200
mp 8073 366 366
+ 7667 54
= 8203 54
spec 8077 1 366
+ 7671 54
= 8206 0
+ 0 54
= 8206 8208
refl 8203
law 8210
subst 8209 7667 1 7709 8211
subst 8207 845 54 889 8212
mp 8204 8205 8213
intro 8214
mp 8079 8202 8215
intro 8216
intro 8217
mp 8083 8201 8218
intro 8219
mp 8086 8199 8220
intro 8221
= 394 54
imp 8223 86
all 8224
imp 8225 86
imp 8226 86
spec 7728 54 7729
s 7689
+ 8229 0
= 8230 7689
imp 8231 86
all 8232
imp 8233 86
spec 164 7684 366
+ 54 393
+ 8236 0
= 8237 7689
imp 8238 86
all 8239
imp 8240 86
= 8230 8236
imp 8242 86
all 8243
imp 8244 86
+ 400 54
s 8246
+ 8247 0
+ 54 401
= 8248 8249
imp 8250 86
all 8251
imp 8252 86
+ 8249 0
= 8254 8
imp 8255 86
all 8256
imp 8257 86
= 8248 8
imp 8259 86
all 8260
imp 8261 86
imp 8258 8262
imp 8253 8263
+ 453 54
s 8265
+ 8266 0
= 8267 20
imp 8268 86
all 8269
imp 8270 86
= 8267 8
imp 8272 86
all 8273
imp 8274 86
imp 100 8275
imp 8271 8276
all 8277
+ 54 260
s 7684
spec 117 8280 366
spec 8278 8279 8281
spec 8264 7684 8282
+ 8280 1
= 8284 8279
spec 8243 1 366
+ 8229 1
= 8287 0
+ 499 487
+ 51 8289
= 0 8236
= 8236 0
+ 937 505
+ 936 504
= 8294 8289
+ 947 523
+ 223 528
= 8296 8297
+ 955 532
+ 51 8297
= 8299 8300
imp 8298 8301
imp 510 8302
+ 961 550
= 8304 8
+ 969 554
= 8306 556
imp 8305 8307
imp 510 8308
all 8309
+ 976 574
= 8311 8
+ 984 578
= 8313 241
imp 8312 8314
imp 561 8315
all 8316
all 8317
spec 1002 504 1003
spec 8318 1 8319
spec 8310 8289 8320
spec 8303 0 8321
mp 510 8322 630
+ 1013 639
+ 51 528
= 8324 8325
imp 637 8326
imp 510 8327
+ 1021 648
= 8329 556
imp 646 8330
imp 510 8331
all 8332
+ 1030 659
= 8334 241
imp 657 8335
imp 561 8336
all 8337
all 8338
spec 1453 503 1454
spec 8339 1 8340
spec 8333 487 8341
spec 8328 8 8342
mp 510 8343 630
mp 633 8344 903
mp 8295 8323 8345
= 8236 1183
imp 910 8347
imp 1182 8348
= 8249 11
imp 916 8350
imp 1187 8351
all 8352
spec 1197 260 1198
spec 8353 937 8354
spec 8349 505 8355
= 634 0
+ 937 1688
+ 936 1687
= 8359 936
+ 947 1692
= 8361 947
+ 955 1695
= 8363 955
imp 8362 8364
imp 510 8365
+ 961 1705
= 8367 8
+ 969 1709
= 8369 556
imp 8368 8370
imp 510 8371
all 8372
+ 976 1720
= 8374 8
+ 984 1724
= 8376 241
imp 8375 8377
imp 561 8378
all 8379
all 8380
spec 1002 1687 1003
spec 8381 1 8382
spec 8373 936 8383
spec 8366 0 8384
mp 510 8385 630
+ 1013 1757
= 8387 1013
imp 1012 8388
imp 510 8389
+ 1021 1765
= 8391 556
imp 1020 8392
imp 510 8393
all 8394
+ 1030 1774
= 8396 241
imp 1029 8397
imp 561 8398
all 8399
all 8400
spec 1453 941 1454
spec 8401 1 8402
spec 8395 496 8403
spec 8390 8 8404
mp 510 8405 630
mp 1010 8406 1176
mp 8360 8386 8407
= 634 1183
imp 1962 8409
imp 1182 8410
= 634 11
imp 1962 8412
imp 1187 8413
all 8414
spec 1197 1 1198
spec 8415 937 8416
spec 8411 1688 8417
mp 1180 8418 1267
mp 1958 8419 2365
subst 8357 8358 937 8408 8420
spec 221 1 366
subst 1203 634 937 8421 8422
mp 1180 8356 8423
mp 906 8424 1681
subst 8292 8293 8290 8346 8425
refl 8279
law 8427
subst 8291 8279 8290 8426 8428
+ 8290 1688
+ 8289 1687
= 8431 8289
+ 8297 1692
= 8433 8297
+ 8300 1695
= 8435 8300
imp 8434 8436
imp 510 8437
+ 480 1703
+ 8439 1705
= 8440 8
+ 51 8439
+ 8442 1709
= 8443 556
imp 8441 8444
imp 510 8445
all 8446
+ 481 1718
+ 8448 1720
= 8449 8
+ 51 8448
+ 8451 1724
= 8452 241
imp 8450 8453
imp 561 8454
all 8455
all 8456
+ 492 1735
+ 8458 104
= 8459 8
+ 51 8458
+ 8461 595
= 8462 241
imp 8460 8463
imp 561 8464
all 8465
all 8466
all 8467
spec 611 8289 624
spec 8468 1687 8469
spec 8457 1 8470
spec 8447 8289 8471
spec 8438 0 8472
mp 510 8473 630
+ 8325 1757
= 8475 8325
imp 1756 8476
imp 510 8477
+ 51 1703
+ 8479 1765
= 8480 556
imp 1763 8481
imp 510 8482
all 8483
+ 51 1718
+ 8485 1774
= 8486 241
imp 1772 8487
imp 561 8488
all 8489
all 8490
+ 51 1735
+ 8492 595
= 8493 241
imp 1782 8494
imp 561 8495
all 8496
all 8497
all 8498
spec 611 487 624
spec 8499 941 8500
spec 8491 1 8501
spec 8484 487 8502
spec 8478 8 8503
mp 510 8504 630
mp 1754 8505 1955
mp 8432 8474 8506
= 8280 8290
+ 499 8297
= 8229 8509
+ 8509 0
= 8287 8511
imp 1962 8512
imp 8510 8513
= 8247 8
+ 8247 1
= 8516 11
imp 1962 8517
imp 8515 8518
all 8519
= 8266 8
+ 8266 20
= 8522 11
imp 211 8523
imp 8521 8524
all 8525
all 8526
spec 218 8280 366
spec 8527 1 8528
spec 8520 8290 8529
spec 8514 1688 8530
= 8229 0
+ 54 7684
+ 54 7689
= 8534 0
= 7684 505
= 8534 1183
imp 7691 8537
imp 1182 8538
= 8246 0
+ 54 8246
= 8541 11
imp 8540 8542
imp 1187 8543
all 8544
spec 1197 7684 1198
spec 8545 937 8546
spec 8539 505 8547
mp 1180 8548 1267
+ 1373 937
+ 1372 936
= 8551 504
+ 1381 947
= 8553 523
+ 1384 955
= 8555 532
imp 8554 8556
imp 510 8557
+ 1393 961
= 8559 8
+ 1396 969
= 8561 556
imp 8560 8562
imp 510 8563
all 8564
+ 1406 976
= 8566 8
+ 1409 984
= 8568 241
imp 8567 8569
imp 561 8570
all 8571
all 8572
spec 2540 936 2541
spec 8573 1 8574
spec 8565 504 8575
spec 8558 0 8576
mp 510 8577 630
+ 1425 1013
= 8579 639
imp 2550 8580
imp 510 8581
+ 1432 1021
= 8583 556
imp 2556 8584
imp 510 8585
all 8586
+ 1440 1030
= 8588 241
imp 2563 8589
imp 561 8590
all 8591
all 8592
+ 2572 595
= 8594 241
imp 2571 8595
imp 561 8596
all 8597
all 8598
all 8599
spec 611 1371 624
spec 8600 496 8601
spec 8593 1 8602
spec 8587 503 8603
spec 8582 8 8604
mp 510 8605 630
mp 2548 8606 2735
mp 8552 8578 8607
= 7689 2739
imp 1203 8609
imp 2738 8610
= 8246 11
imp 1203 8612
imp 2743 8613
all 8614
spec 2755 54 2756
spec 8615 1373 8616
spec 8611 937 8617
mp 1578 8618 1677
mp 1180 8619 1267
subst 7691 8550 505 8608 8620
mp 8536 8549 8621
subst 8535 8293 8290 8346 8622
spec 221 7684 366
subst 8532 8533 8290 8623 8624
mp 8508 8531 8625
mp 1958 8626 2365
subst 8288 8430 8290 8507 8627
subst 8288 8290 8279 8429 8628
mp 8285 8286 8629
intro 8630
mp 8245 8283 8631
= 220 400
imp 8633 86
all 8634
imp 8635 86
+ 400 8
= 8254 8637
imp 8638 86
all 8639
imp 8640 86
imp 406 8641
imp 8636 8642
= 220 453
imp 8644 86
all 8645
imp 8646 86
+ 453 8
= 6272 8648
imp 8649 86
all 8650
imp 8651 86
imp 100 8652
imp 8647 8653
all 8654
spec 6288 231 6289
spec 8655 260 8656
spec 8643 54 8657
mp 370 8658 366
mp 8226 8659 366
mp 8241 8632 8660
mp 8234 8235 8661
intro 8662
mp 8227 8228 8663
mp 8073 8222 8664
mp 3139 8068 8665
mp 364 366 8666
intro 8667
mp 371 3138 8668
intro 8669
dne 8670
intro 8671
mp 365 366 8672
= 2400 3140
= 10 393
imp 8675 86
all 8676
imp 8677 86
= 0 3140
imp 7507 8679
+ 7514 8
= 8681 3144
imp 8682 86
all 8683
imp 8684 86
imp 8685 86
imp 8678 8686
imp 8687 86
imp 7513 8688
imp 8689 86
imp 8680 8690
imp 8691 86
spec 7579 0 7657
mp 7539 8693 366
mp 8692 8694 366
intro 8695
= 7355 8
imp 8697 86
all 8698
imp 8699 86
= 11 3144
imp 8701 86
all 8702
imp 8703 86
spec 197 0 366
spec 196 3140 8705
= 7502 8
imp 8707 86
all 8708
imp 8709 86
imp 8710 86
s 3173
+ 8712 0
= 8713 8
imp 8714 86
all 8715
imp 8716 86
imp 8717 86
= 11 3173
imp 8719 86
all 8720
imp 8721 86
imp 8718 8722
spec 208 3140 366
spec 8723 0 8724
= 220 1
imp 8726 86
all 8727
imp 8728 86
spec 164 1 366
= 394 1
imp 8731 86
all 8732
imp 8733 86
imp 406 255
imp 7546 8735
= 220 20
imp 8737 86
all 8738
imp 8739 86
imp 100 255
imp 8740 8741
all 8742
spec 117 54 366
spec 8743 260 8744
spec 8736 1 8745
= 685 260
spec 7511 231 366
= 0 393
refl 260
law 8750
subst 8749 260 505 1681 8751
mp 1180 1591 8423
mp 1578 8753 1677
subst 1367 1374 505 1577 8754
subst 1367 505 260 8752 8755
mp 8747 8748 8756
intro 8757
mp 7513 8746 8758
spec 7473 1 7474
mp 7507 8760 366
mp 8734 8759 8761
mp 8729 8730 8762
intro 8763
mp 8711 8725 8764
mp 8704 8706 8765
= 10 3144
imp 8767 86
all 8768
imp 8769 86
imp 8770 86
spec 208 0 366
spec 207 3140 8772
mp 8771 8773 8764
mp 8700 8766 8774
intro 8775
mp 8680 366 8776
mp 8678 366 366
* 260 54
+ 8779 0
= 8780 3140
spec 8683 54 366
* 393 54
+ 8783 8
= 8784 0
+ 0 231
+ 54 8786
+ 393 8
= 0 8788
= 8788 0
+ 685 0
+ 1366 8
= 8792 0
+ 54 4553
+ 54 6273
= 8795 220
spec 7686 0 7687
refl 8794
law 8798
subst 8796 4553 8786 8797 8799
+ 1366 0
+ 54 372
= 8801 8802
+ 933 0
+ 54 11
= 8804 8805
all 8806
spec 26 54 366
spec 8807 231 8808
spec 8803 0 8809
subst 8793 8794 8787 8800 8810
= 8788 16
refl 2400
law 8813
subst 8812 260 685 7705 8814
subst 8790 8791 8787 8811 8815
subst 8789 2400 8787 8816 8814
= 8784 16
= 8783 0
* 685 54
* 1366 54
= 8821 0
* 54 54
* 231 54
+ 8823 8824
* 230 54
+ 8823 8826
= 8827 0
+ 54 8824
+ 54 8826
= 8830 220
spec 56 231 366
refl 8829
law 8833
subst 8831 8824 231 8832 8834
+ 0 8826
= 8827 8836
spec 59 54 366
refl 8825
law 8839
subst 8837 8823 54 8838 8840
subst 8828 8829 685 8835 8841
* 1366 0
+ 58 236
= 8843 8844
* 933 0
+ 58 62
= 8846 8847
all 8848
spec 83 54 366
spec 8849 231 8850
spec 8845 54 8851
subst 8822 8825 685 8842 8852
= 8783 55
refl 8779
law 8855
subst 8854 260 685 7705 8856
subst 8819 8820 685 8853 8857
refl 8780
law 8859
subst 8818 8779 685 8858 8860
subst 8785 8791 8787 8811 8861
subst 8785 8787 2400 8817 8862
subst 8785 2400 3140 366 8863
mp 8781 8782 8864
intro 8865
mp 8685 8778 8866
intro 8867
intro 8868
mp 8689 8777 8869
intro 8870
mp 8692 8696 8871
intro 8872
= 394 8
imp 8874 86
all 8875
imp 8876 86
imp 8877 86
spec 7728 0 7729
+ 393 231
+ 8880 8
s 8881
+ 8882 0
= 8883 8881
imp 8884 86
all 8885
imp 8886 86
+ 260 119
+ 8888 0
spec 164 8889 366
+ 260 933
+ 8891 393
+ 8892 0
= 8893 8881
imp 8894 86
all 8895
imp 8896 86
= 8883 8892
imp 8898 86
all 8899
imp 8900 86
+ 401 230
+ 8902 20
s 8903
+ 8904 0
+ 393 934
+ 8906 401
= 8905 8907
imp 8908 86
all 8909
imp 8910 86
+ 8907 0
= 8912 8
imp 8913 86
all 8914
imp 8915 86
= 8905 8
imp 8917 86
all 8918
imp 8919 86
imp 8916 8920
imp 8911 8921
+ 454 400
+ 8923 104
s 8924
+ 8925 0
= 8926 20
imp 8927 86
all 8928
imp 8929 86
= 8926 8
imp 8931 86
all 8932
imp 8933 86
imp 100 8934
imp 8930 8935
all 8936
+ 258 220
+ 8938 260
s 8889
spec 117 8940 366
spec 8937 8939 8941
spec 8922 8889 8942
+ 8940 54
= 8944 8939
spec 8899 54 366
+ 8882 54
= 8947 0
s 483
+ 482 8949
+ 562 8950
+ 480 8951
+ 223 8952
+ 499 8953
+ 58 8954
= 0 8892
= 8892 0
+ 492 483
+ 562 8958
+ 480 8959
+ 223 8960
+ 499 8961
+ 58 8962
+ 8963 505
+ 8962 504
= 8965 8954
+ 512 483
+ 482 8967
+ 481 8968
+ 480 8969
+ 223 8970
+ 8971 523
+ 518 8949
+ 482 8973
+ 481 8974
+ 480 8975
+ 223 8976
= 8972 8977
+ 58 8971
+ 8979 532
+ 58 8977
= 8980 8981
imp 8978 8982
imp 635 8983
+ 539 483
+ 518 8985
+ 492 8986
+ 481 8987
+ 480 8988
+ 8989 550
= 8990 8
+ 58 8989
+ 8992 554
= 8993 650
imp 8991 8994
imp 635 8995
all 8996
+ 563 483
+ 545 8998
+ 512 8999
+ 492 9000
+ 481 9001
+ 9002 574
= 9003 8
+ 58 9002
+ 9005 578
= 9006 241
imp 9004 9007
imp 655 9008
all 9009
all 9010
+ 586 483
+ 569 9012
+ 539 9013
+ 512 9014
+ 492 9015
+ 9016 104
= 9017 8
+ 58 9016
+ 9019 595
= 9020 241
imp 9018 9021
imp 655 9022
all 9023
all 9024
all 9025
spec 684 8962 697
spec 9026 504 9027
spec 9011 54 9028
spec 8997 8954 9029
spec 8984 0 9030
mp 635 9031 703
+ 8961 503
= 9033 8953
+ 8970 522
= 9035 8976
+ 51 8970
+ 9037 639
+ 51 8976
= 9038 9039
imp 9036 9040
imp 510 9041
+ 8988 549
= 9043 8
+ 51 8988
+ 9045 648
= 9046 556
imp 9044 9047
imp 510 9048
all 9049
+ 9001 573
= 9051 8
+ 51 9001
+ 9053 659
= 9054 241
imp 9052 9055
imp 561 9056
all 9057
all 9058
+ 9015 104
= 9060 8
+ 51 9015
+ 9062 595
= 9063 241
imp 9061 9064
imp 561 9065
all 9066
all 9067
all 9068
spec 611 8961 624
spec 9069 503 9070
spec 9059 1 9071
spec 9050 8953 9072
spec 9042 8 9073
mp 510 9074 630
+ 8960 502
= 9076 8952
+ 8969 521
= 9078 8975
+ 51 8969
+ 9080 710
+ 51 8975
= 9081 9082
imp 9079 9083
imp 510 9084
+ 8987 548
= 9086 8
+ 51 8987
+ 9088 719
= 9089 556
imp 9087 9090
imp 510 9091
all 9092
+ 9000 572
= 9094 8
+ 51 9000
+ 9096 728
= 9097 241
imp 9095 9098
imp 561 9099
all 9100
all 9101
+ 9014 104
= 9103 8
+ 51 9014
+ 9105 595
= 9106 241
imp 9104 9107
imp 561 9108
all 9109
all 9110
all 9111
spec 611 8960 624
spec 9112 502 9113
spec 9102 1 9114
spec 9093 8952 9115
spec 9085 20 9116
mp 510 9117 630
+ 8959 501
= 9119 8951
+ 8968 520
= 9121 8974
+ 51 8968
+ 9123 756
+ 51 8974
= 9124 9125
imp 9122 9126
imp 510 9127
+ 8986 547
= 9129 8
+ 51 8986
+ 9131 765
= 9132 556
imp 9130 9133
imp 510 9134
all 9135
+ 8999 571
= 9137 8
+ 51 8999
+ 9139 774
= 9140 241
imp 9138 9141
imp 561 9142
all 9143
all 9144
+ 9013 104
= 9146 8
+ 51 9013
+ 9148 595
= 9149 241
imp 9147 9150
imp 561 9151
all 9152
all 9153
all 9154
spec 611 8959 624
spec 9155 501 9156
spec 9145 1 9157
spec 9136 8951 9158
spec 9128 104 9159
mp 510 9160 630
+ 8958 500
= 9162 8950
+ 8967 519
= 9164 8973
+ 58 8967
+ 9166 802
+ 58 8973
= 9167 9168
imp 9165 9169
imp 635 9170
+ 8985 546
= 9172 8
+ 58 8985
+ 9174 811
= 9175 650
imp 9173 9176
imp 635 9177
all 9178
+ 8998 570
= 9180 8
+ 58 8998
+ 9182 820
= 9183 241
imp 9181 9184
imp 655 9185
all 9186
all 9187
+ 9012 104
= 9189 8
+ 58 9012
+ 9191 595
= 9192 241
imp 9190 9193
imp 655 9194
all 9195
all 9196
all 9197
spec 684 8958 697
spec 9198 500 9199
spec 9188 54 9200
spec 9179 8950 9201
spec 9171 119 9202
mp 635 9203 703
+ 483 54
= 9205 8949
+ 51 483
+ 9207 848
+ 58 8949
= 9208 9209
imp 9206 9210
imp 846 9211
= 9205 8
= 9208 650
imp 9213 9214
imp 846 9215
all 9216
= 9208 241
imp 9213 9218
imp 859 9219
all 9220
all 9221
+ 9207 867
= 9223 241
imp 1937 9224
imp 859 9225
all 9226
all 9227
all 9228
spec 882 483 883
spec 9229 54 9230
spec 9222 54 9231
spec 9217 8949 9232
spec 9212 231 9233
mp 846 9234 889
= 9205 0
s 1920
= 9237 176
refl 9237
law 9239
subst 9238 1920 483 1951 9240
addS 483 1
law 9242
subst 9236 9237 8949 9241 9243
mp 9206 9235 9244
mp 9163 9204 9245
mp 9120 9161 9246
mp 9077 9118 9247
mp 9034 9075 9248
mp 8966 9032 9249
= 8938 8963
+ 479 8971
= 8891 9252
+ 9252 0
= 8892 9254
imp 910 9255
imp 9253 9256
= 8906 8
= 8907 11
imp 916 9259
imp 9258 9260
all 9261
+ 401 865
= 9263 8
+ 9263 20
= 9265 11
imp 211 9266
imp 9264 9267
all 9268
all 9269
spec 218 8938 366
spec 9270 260 9271
spec 9262 8963 9272
spec 9257 505 9273
= 8891 0
+ 480 3236
+ 223 9276
+ 499 9277
+ 51 9278
+ 58 936
+ 9279 9280
+ 9278 936
= 9282 8962
+ 481 3244
+ 480 9284
+ 223 9285
+ 9286 947
= 9287 8971
+ 51 9286
+ 58 947
+ 9289 9290
= 9291 8979
imp 9288 9292
imp 846 9293
+ 492 3260
+ 481 9295
+ 480 9296
+ 9297 961
= 9298 8
+ 51 9297
+ 58 961
+ 9300 9301
= 9302 650
imp 9299 9303
imp 846 9304
all 9305
+ 512 3272
+ 492 9307
+ 481 9308
+ 9309 976
= 9310 8
+ 51 9309
+ 58 976
+ 9312 9313
= 9314 241
imp 9311 9315
imp 859 9316
all 9317
all 9318
+ 539 3285
+ 512 9320
+ 492 9321
+ 9322 104
= 9323 8
+ 51 9322
+ 9325 867
= 9326 241
imp 9324 9327
imp 859 9328
all 9329
all 9330
all 9331
spec 882 9278 883
spec 9332 936 9333
spec 9319 54 9334
spec 9306 8962 9335
spec 9294 0 9336
mp 846 9337 889
+ 9277 496
= 9339 8961
+ 9285 516
= 9341 8970
+ 51 9285
+ 9343 1013
= 9344 9037
imp 9342 9345
imp 510 9346
+ 9296 543
= 9348 8
+ 51 9296
+ 9350 1021
= 9351 556
imp 9349 9352
imp 510 9353
all 9354
+ 9308 567
= 9356 8
+ 51 9308
+ 9358 1030
= 9359 241
imp 9357 9360
imp 561 9361
all 9362
all 9363
+ 9321 104
= 9365 8
+ 51 9321
+ 9367 595
= 9368 241
imp 9366 9369
imp 561 9370
all 9371
all 9372
all 9373
spec 611 9277 624
spec 9374 496 9375
spec 9364 1 9376
spec 9355 8961 9377
spec 9347 8 9378
mp 510 9379 630
+ 9276 495
= 9381 8960
+ 9284 515
= 9383 8969
+ 51 9284
+ 9385 709
= 9386 9080
imp 9384 9387
imp 510 9388
+ 9295 542
= 9390 8
+ 51 9295
+ 9392 718
= 9393 556
imp 9391 9394
imp 510 9395
all 9396
+ 9307 566
= 9398 8
+ 51 9307
+ 9400 727
= 9401 241
imp 9399 9402
imp 561 9403
all 9404
all 9405
+ 9320 104
= 9407 8
+ 51 9320
+ 9409 595
= 9410 241
imp 9408 9411
imp 561 9412
all 9413
all 9414
all 9415
spec 611 9276 624
spec 9416 495 9417
spec 9406 1 9418
spec 9397 8960 9419
spec 9389 20 9420
mp 510 9421 630
+ 3236 494
= 9423 8959
+ 3244 514
= 9425 8968
+ 51 3244
+ 9427 755
= 9428 9123
imp 9426 9429
imp 510 9430
+ 3260 541
= 9432 8
+ 51 3260
+ 9434 764
= 9435 556
imp 9433 9436
imp 510 9437
all 9438
+ 3272 565
= 9440 8
+ 51 3272
+ 9442 773
= 9443 241
imp 9441 9444
imp 561 9445
all 9446
all 9447
+ 51 3285
+ 9449 595
= 9450 241
imp 3419 9451
imp 561 9452
all 9453
all 9454
all 9455
spec 611 3236 624
spec 9456 494 9457
spec 9448 1 9458
spec 9439 8959 9459
spec 9431 104 9460
mp 510 9461 630
+ 493 493
= 9463 8958
+ 513 513
= 9465 8967
+ 3434 801
= 9467 9166
imp 9466 9468
imp 635 9469
+ 540 540
= 9471 8
+ 3440 810
= 9473 650
imp 9472 9474
imp 635 9475
all 9476
+ 564 564
= 9478 8
+ 3446 819
= 9480 241
imp 9479 9481
imp 655 9482
all 9483
all 9484
spec 3460 493 3461
spec 9485 54 9486
spec 9477 8958 9487
spec 9470 119 9488
mp 635 9489 703
+ 847 847
= 9491 9207
imp 844 9492
imp 510 9493
= 9491 556
imp 854 9495
imp 510 9496
all 9497
= 9491 241
imp 854 9499
imp 561 9500
all 9501
all 9502
spec 1166 54 1167
spec 9503 1 9504
spec 9498 483 9505
spec 9494 231 9506
mp 510 9507 630
mp 844 9508 899
mp 9464 9490 9509
mp 9424 9462 9510
mp 9382 9422 9511
mp 9340 9380 9512
mp 9283 9338 9513
= 220 9280
= 258 9279
+ 499 9286
= 260 9517
= 933 0
+ 9517 0
= 8891 9520
imp 9519 9521
imp 9518 9522
= 393 8
= 8906 11
imp 935 9525
imp 9524 9526
all 9527
+ 401 20
= 9529 11
imp 211 9530
imp 2304 9531
all 9532
all 9533
spec 218 258 366
spec 9534 220 9535
spec 9528 9279 9536
spec 9523 9280 9537
= 260 0
+ 54 119
= 685 0
+ 937 3701
+ 936 3700
= 9543 9278
+ 947 3711
= 9545 9286
+ 955 3715
= 9547 9289
imp 9546 9548
imp 510 9549
+ 961 3726
= 9551 8
+ 969 3730
= 9553 556
imp 9552 9554
imp 510 9555
all 9556
+ 976 3742
= 9558 8
+ 984 3746
= 9560 241
imp 9559 9561
imp 561 9562
all 9563
all 9564
spec 1002 3700 1003
spec 9565 1 9566
spec 9557 9278 9567
spec 9550 0 9568
mp 510 9569 630
+ 496 3699
= 9571 9277
+ 516 3710
= 9573 9285
+ 1013 3777
= 9575 9343
imp 9574 9576
imp 510 9577
+ 543 3725
= 9579 8
+ 1021 3785
= 9581 556
imp 9580 9582
imp 510 9583
all 9584
+ 567 3741
= 9586 8
+ 1030 3794
= 9588 241
imp 9587 9589
imp 561 9590
all 9591
all 9592
spec 1453 3699 1454
spec 9593 1 9594
spec 9585 9277 9595
spec 9578 8 9596
mp 510 9597 630
+ 495 3698
= 9599 9276
+ 515 3709
= 9601 9284
+ 709 3822
= 9603 9385
imp 9602 9604
imp 510 9605
+ 542 3724
= 9607 8
+ 718 3830
= 9609 556
imp 9608 9610
imp 510 9611
all 9612
+ 566 3740
= 9614 8
+ 727 3839
= 9616 241
imp 9615 9617
imp 561 9618
all 9619
all 9620
spec 744 3698 745
spec 9621 1 9622
spec 9613 9276 9623
spec 9606 20 9624
mp 510 9625 630
+ 755 3867
= 9627 9427
imp 3865 9628
imp 510 9629
+ 764 3875
= 9631 556
imp 3873 9632
imp 510 9633
all 9634
+ 773 3884
= 9636 241
imp 3882 9637
imp 561 9638
all 9639
all 9640
spec 790 3697 791
spec 9641 1 9642
spec 9635 3236 9643
spec 9630 104 9644
mp 510 9645 630
mp 3863 9646 3936
mp 9600 9626 9647
mp 9572 9598 9648
mp 9544 9570 9649
= 685 1183
imp 3945 9651
imp 1182 9652
= 1366 11
imp 1579 9654
imp 1187 9655
all 9656
spec 1197 119 1198
spec 9657 937 9658
spec 9653 3701 9659
mp 1180 9660 1267
mp 3941 9661 4605
subst 9541 9542 9279 9650 9662
spec 221 119 366
subst 9539 9540 9279 9663 9664
mp 9516 9538 9665
+ 58 1687
+ 937 9667
+ 58 1692
+ 955 9669
= 9670 9290
imp 8362 9671
imp 846 9672
+ 58 1705
+ 969 9674
= 9675 650
imp 8368 9676
imp 846 9677
all 9678
+ 58 1720
+ 984 9680
= 9681 241
imp 8375 9682
imp 859 9683
all 9684
all 9685
+ 995 867
= 9687 241
imp 994 9688
imp 859 9689
all 9690
all 9691
all 9692
spec 882 936 883
spec 9693 1687 9694
spec 9686 54 9695
spec 9679 936 9696
spec 9673 0 9697
mp 846 9698 889
mp 8360 9699 8407
= 0 9667
= 933 1183
imp 96 9702
imp 1182 9703
spec 1197 0 1198
spec 1196 937 9705
spec 9704 9667 9706
mp 1180 9707 1267
+ 479 1692
= 0 9709
= 9709 0
add0 0
law 9712
+ 0 1687
+ 8 1692
= 9715 11
= 1692 0
+ 1 941
+ 1 951
= 9719 5
refl 9718
law 9721
subst 9720 941 1 1337 9722
= 1692 1341
refl 1687
law 9725
subst 9724 499 1 1661 9726
subst 9717 9718 509 9723 9727
subst 9717 509 1 1286 9728
refl 9714
law 9730
subst 9716 1687 1 9729 9731
+ 0 1692
= 9709 9733
spec 59 0 366
refl 9667
law 9736
subst 9734 58 0 9735 9737
subst 9711 9714 2 9732 9738
subst 9711 2 0 9713 9739
subst 9710 9667 0 9740 9737
mp 9701 9708 9741
subst 9519 9668 9280 9700 9742
mp 9515 9666 9743
subst 9275 9281 8963 9514 9744
mp 9251 9274 9745
mp 906 9746 1681
subst 8957 8964 8955 9250 9747
refl 8939
law 9749
subst 8956 8939 8955 9748 9750
+ 480 3229
+ 223 9752
+ 499 9753
+ 58 9754
+ 9755 937
+ 9754 936
= 9757 8954
+ 481 3249
+ 480 9759
+ 223 9760
+ 9761 947
= 9762 8977
+ 58 9761
+ 9764 955
= 9765 8981
imp 9763 9766
imp 635 9767
+ 492 4626
+ 481 9769
+ 480 9770
+ 9771 961
= 9772 8
+ 58 9771
+ 9774 969
= 9775 650
imp 9773 9776
imp 635 9777
all 9778
+ 512 4638
+ 492 9780
+ 481 9781
+ 9782 976
= 9783 8
+ 58 9782
+ 9785 984
= 9786 241
imp 9784 9787
imp 655 9788
all 9789
all 9790
+ 539 4651
+ 512 9792
+ 492 9793
+ 9794 104
= 9795 8
+ 58 9794
+ 9797 595
= 9798 241
imp 9796 9799
imp 655 9800
all 9801
all 9802
all 9803
spec 684 9754 697
spec 9804 936 9805
spec 9791 54 9806
spec 9779 8954 9807
spec 9768 0 9808
mp 635 9809 703
+ 9753 496
= 9811 8953
+ 9760 516
= 9813 8976
+ 51 9760
+ 9815 1013
= 9816 9039
imp 9814 9817
imp 510 9818
+ 9770 543
= 9820 8
+ 51 9770
+ 9822 1021
= 9823 556
imp 9821 9824
imp 510 9825
all 9826
+ 9781 567
= 9828 8
+ 51 9781
+ 9830 1030
= 9831 241
imp 9829 9832
imp 561 9833
all 9834
all 9835
+ 9793 104
= 9837 8
+ 51 9793
+ 9839 595
= 9840 241
imp 9838 9841
imp 561 9842
all 9843
all 9844
all 9845
spec 611 9753 624
spec 9846 496 9847
spec 9836 1 9848
spec 9827 8953 9849
spec 9819 8 9850
mp 510 9851 630
+ 9752 495
= 9853 8952
+ 9759 515
= 9855 8975
+ 51 9759
+ 9857 709
= 9858 9082
imp 9856 9859
imp 510 9860
+ 9769 542
= 9862 8
+ 51 9769
+ 9864 718
= 9865 556
imp 9863 9866
imp 510 9867
all 9868
+ 9780 566
= 9870 8
+ 51 9780
+ 9872 727
= 9873 241
imp 9871 9874
imp 561 9875
all 9876
all 9877
+ 9792 104
= 9879 8
+ 51 9792
+ 9881 595
= 9882 241
imp 9880 9883
imp 561 9884
all 9885
all 9886
all 9887
spec 611 9752 624
spec 9888 495 9889
spec 9878 1 9890
spec 9869 8952 9891
spec 9861 20 9892
mp 510 9893 630
+ 3229 494
= 9895 8951
+ 3249 514
= 9897 8974
+ 51 3249
+ 9899 755
= 9900 9125
imp 9898 9901
imp 510 9902
+ 4626 541
= 9904 8
+ 51 4626
+ 9906 764
= 9907 556
imp 9905 9908
imp 510 9909
all 9910
+ 4638 565
= 9912 8
+ 51 4638
+ 9914 773
= 9915 241
imp 9913 9916
imp 561 9917
all 9918
all 9919
+ 51 4651
+ 9921 595
= 9922 241
imp 4779 9923
imp 561 9924
all 9925
all 9926
all 9927
spec 611 3229 624
spec 9928 494 9929
spec 9920 1 9930
spec 9911 8951 9931
spec 9903 104 9932
mp 510 9933 630
+ 484 493
= 9935 8950
+ 525 513
= 9937 8973
+ 3436 801
= 9939 9168
imp 9938 9940
imp 635 9941
+ 1700 540
= 9943 8
+ 4798 810
= 9945 650
imp 9944 9946
imp 635 9947
all 9948
+ 1715 564
= 9950 8
+ 4804 819
= 9952 241
imp 9951 9953
imp 655 9954
all 9955
all 9956
spec 4818 493 4819
spec 9957 54 9958
spec 9949 8950 9959
spec 9942 119 9960
mp 635 9961 703
+ 850 847
= 9963 9209
imp 9206 9964
imp 635 9965
= 9963 650
imp 9213 9967
imp 635 9968
all 9969
= 9963 241
imp 9213 9971
imp 655 9972
all 9973
all 9974
spec 1944 54 1945
spec 9975 54 9976
spec 9970 8949 9977
spec 9966 231 9978
mp 635 9979 703
mp 9206 9980 9244
mp 9936 9962 9981
mp 9896 9934 9982
mp 9854 9894 9983
mp 9812 9852 9984
mp 9758 9810 9985
= 8940 9755
+ 479 9761
= 8882 9988
+ 9988 0
= 8947 9990
imp 1203 9991
imp 9989 9992
= 8904 8
+ 8904 54
= 9995 11
imp 1203 9996
imp 9994 9997
all 9998
= 8925 8
+ 8925 20
= 10001 11
imp 211 10002
imp 10000 10003
all 10004
all 10005
spec 218 8940 366
spec 10006 54 10007
spec 9999 9755 10008
spec 9993 937 10009
= 8882 0
+ 54 8889
+ 54 8881
= 10013 0
+ 480 4858
+ 223 10015
+ 499 10016
+ 58 10017
+ 937 10018
+ 936 10017
= 10020 9754
+ 481 4866
+ 480 10022
+ 223 10023
+ 947 10024
= 10025 9761
+ 58 10024
+ 955 10027
= 10028 9764
imp 10026 10029
imp 846 10030
+ 492 4877
+ 481 10032
+ 480 10033
+ 961 10034
= 10035 8
+ 58 10034
+ 969 10037
= 10038 650
imp 10036 10039
imp 846 10040
all 10041
+ 512 4889
+ 492 10043
+ 481 10044
+ 976 10045
= 10046 8
+ 58 10045
+ 984 10048
= 10049 241
imp 10047 10050
imp 859 10051
all 10052
all 10053
spec 9693 10017 9694
spec 10054 54 10055
spec 10042 9754 10056
spec 10031 0 10057
mp 846 10058 889
+ 496 10016
= 10060 9753
+ 516 10023
= 10062 9760
+ 51 10023
+ 1013 10064
= 10065 9815
imp 10063 10066
imp 510 10067
+ 543 10033
= 10069 8
+ 51 10033
+ 1021 10071
= 10072 556
imp 10070 10073
imp 510 10074
all 10075
+ 567 10044
= 10077 8
+ 51 10044
+ 1030 10079
= 10080 241
imp 10078 10081
imp 561 10082
all 10083
all 10084
spec 1453 10016 1454
spec 10085 1 10086
spec 10076 9753 10087
spec 10068 8 10088
mp 510 10089 630
+ 495 10015
= 10091 9752
+ 515 10022
= 10093 9759
+ 51 10022
+ 709 10095
= 10096 9857
imp 10094 10097
imp 510 10098
+ 542 10032
= 10100 8
+ 51 10032
+ 718 10102
= 10103 556
imp 10101 10104
imp 510 10105
all 10106
+ 566 10043
= 10108 8
+ 51 10043
+ 727 10110
= 10111 241
imp 10109 10112
imp 561 10113
all 10114
all 10115
spec 744 10015 745
spec 10116 1 10117
spec 10107 9752 10118
spec 10099 20 10119
mp 510 10120 630
+ 51 4866
+ 755 10122
= 10123 9899
imp 4972 10124
imp 510 10125
+ 51 4877
+ 764 10127
= 10128 556
imp 4979 10129
imp 510 10130
all 10131
+ 51 4889
+ 773 10133
= 10134 241
imp 4987 10135
imp 561 10136
all 10137
all 10138
spec 790 4858 791
spec 10139 1 10140
spec 10132 3229 10141
spec 10126 104 10142
mp 510 10143 630
mp 4970 10144 5023
mp 10092 10121 10145
mp 10061 10090 10146
mp 10021 10059 10147
= 8889 10018
= 8881 0
= 10013 1183
imp 10150 10151
imp 1182 10152
= 8903 0
+ 54 8903
= 10155 11
imp 10154 10156
imp 1187 10157
all 10158
spec 1197 8889 1198
spec 10159 937 10160
spec 10153 10018 10161
mp 1180 10162 1267
+ 51 10017
+ 10164 9667
+ 10017 1687
= 10166 10017
+ 10024 1692
= 10168 10024
+ 51 10024
+ 10170 9669
= 10171 10027
imp 10169 10172
imp 846 10173
+ 10034 1705
= 10175 8
+ 51 10034
+ 10177 9674
= 10178 650
imp 10176 10179
imp 846 10180
all 10181
+ 10045 1720
= 10183 8
+ 51 10045
+ 10185 9680
= 10186 241
imp 10184 10187
imp 859 10188
all 10189
all 10190
+ 539 5075
+ 512 10192
+ 492 10193
+ 10194 104
= 10195 8
+ 51 10194
+ 10197 867
= 10198 241
imp 10196 10199
imp 859 10200
all 10201
all 10202
all 10203
spec 882 10017 883
spec 10204 1687 10205
spec 10191 54 10206
spec 10182 10017 10207
spec 10174 0 10208
mp 846 10209 889
+ 10016 941
= 10211 10016
+ 10023 951
= 10213 10023
+ 10064 1757
= 10215 10064
imp 10214 10216
imp 510 10217
+ 10033 965
= 10219 8
+ 10071 1765
= 10221 556
imp 10220 10222
imp 510 10223
all 10224
+ 10044 980
= 10226 8
+ 10079 1774
= 10228 241
imp 10227 10229
imp 561 10230
all 10231
all 10232
+ 10193 104
= 10234 8
+ 51 10193
+ 10236 595
= 10237 241
imp 10235 10238
imp 561 10239
all 10240
all 10241
all 10242
spec 611 10016 624
spec 10243 941 10244
spec 10233 1 10245
spec 10225 10016 10246
spec 10218 8 10247
mp 510 10248 630
+ 10015 940
= 10250 10015
+ 10022 950
= 10252 10022
+ 10095 1056
= 10254 10095
imp 10253 10255
imp 510 10256
+ 10032 964
= 10258 8
+ 10102 1063
= 10260 556
imp 10259 10261
imp 510 10262
all 10263
+ 10043 979
= 10265 8
+ 10110 1071
= 10267 241
imp 10266 10268
imp 561 10269
all 10270
all 10271
+ 10192 104
= 10273 8
+ 51 10192
+ 10275 595
= 10276 241
imp 10274 10277
imp 561 10278
all 10279
all 10280
all 10281
spec 611 10015 624
spec 10282 940 10283
spec 10272 1 10284
spec 10264 10015 10285
spec 10257 20 10286
mp 510 10287 630
+ 10122 1087
= 10289 10122
imp 5179 10290
imp 510 10291
+ 10127 1094
= 10293 556
imp 5185 10294
imp 510 10295
all 10296
+ 10133 1102
= 10298 241
imp 5192 10299
imp 561 10300
all 10301
all 10302
+ 51 5075
+ 10304 595
= 10305 241
imp 5200 10306
imp 561 10307
all 10308
all 10309
all 10310
spec 611 4858 624
spec 10311 939 10312
spec 10303 1 10313
spec 10297 4858 10314
spec 10292 104 10315
mp 510 10316 630
mp 5177 10317 5244
mp 10251 10288 10318
mp 10212 10249 10319
mp 10167 10210 10320
= 8888 10164
+ 499 10024
= 8880 10323
+ 10323 0
= 8881 10325
imp 96 10326
imp 10324 10327
= 8902 8
= 8903 11
imp 211 10330
imp 10329 10331
all 10332
= 8923 8
+ 8923 20
= 10335 11
imp 211 10336
imp 10334 10337
all 10338
all 10339
spec 218 8888 366
spec 10340 0 10341
spec 10333 10164 10342
spec 10328 9667 10343
= 8880 0
+ 505 3701
+ 504 3700
= 10347 10017
+ 523 3711
= 10349 10024
+ 532 3715
= 10351 10170
imp 10350 10352
imp 510 10353
+ 550 3726
= 10355 8
+ 554 3730
= 10357 556
imp 10356 10358
imp 510 10359
all 10360
+ 574 3742
= 10362 8
+ 578 3746
= 10364 241
imp 10363 10365
imp 561 10366
all 10367
all 10368
spec 2103 3700 2104
spec 10369 1 10370
spec 10361 10017 10371
spec 10354 0 10372
mp 510 10373 630
+ 503 3699
= 10375 10016
+ 522 3710
= 10377 10023
+ 639 3777
= 10379 10064
imp 10378 10380
imp 510 10381
+ 549 3725
= 10383 8
+ 648 3785
= 10385 556
imp 10384 10386
imp 510 10387
all 10388
+ 573 3741
= 10390 8
+ 659 3794
= 10392 241
imp 10391 10393
imp 561 10394
all 10395
all 10396
+ 2135 595
= 10398 241
imp 2134 10399
imp 561 10400
all 10401
all 10402
all 10403
spec 611 503 624
spec 10404 3699 10405
spec 10397 1 10406
spec 10389 10016 10407
spec 10382 8 10408
mp 510 10409 630
+ 502 3698
= 10411 10015
+ 521 3709
= 10413 10022
+ 710 3822
= 10415 10095
imp 10414 10416
imp 510 10417
+ 548 3724
= 10419 8
+ 719 3830
= 10421 556
imp 10420 10422
imp 510 10423
all 10424
+ 572 3740
= 10426 8
+ 728 3839
= 10428 241
imp 10427 10429
imp 561 10430
all 10431
all 10432
spec 2181 3698 2182
spec 10433 1 10434
spec 10425 10015 10435
spec 10418 20 10436
mp 510 10437 630
+ 756 3867
= 10439 10122
imp 5437 10440
imp 510 10441
+ 765 3875
= 10443 556
imp 5444 10444
imp 510 10445
all 10446
+ 774 3884
= 10448 241
imp 5452 10449
imp 561 10450
all 10451
all 10452
spec 2220 3697 2221
spec 10453 1 10454
spec 10447 4858 10455
spec 10442 104 10456
mp 510 10457 630
mp 5435 10458 5502
mp 10412 10438 10459
mp 10376 10410 10460
mp 10348 10374 10461
= 8880 2300
imp 3945 10463
imp 2299 10464
= 8902 11
imp 1579 10466
imp 2304 10467
all 10468
spec 2315 119 2316
spec 10469 505 10470
spec 10465 3701 10471
mp 906 10472 1681
mp 3941 10473 4605
subst 10345 10346 10164 10462 10474
mp 10322 10344 10475
mp 9701 10476 9741
subst 10150 10165 10018 10321 10477
mp 10149 10163 10478
subst 10014 10019 9755 10148 10479
spec 221 8889 366
subst 10011 10012 9755 10480 10481
mp 9987 10010 10482
mp 1180 10483 1267
subst 8948 9756 8955 9986 10484
subst 8948 8955 8939 9751 10485
mp 8945 8946 10486
intro 10487
mp 8901 8943 10488
+ 8891 0
= 10490 8880
imp 10491 86
all 10492
imp 10493 86
+ 8906 0
= 10495 8902
imp 10496 86
all 10497
imp 10498 86
+ 8902 8
= 8912 10500
imp 10501 86
all 10502
imp 10503 86
imp 406 10504
imp 10499 10505
+ 9263 0
= 10507 8923
imp 10508 86
all 10509
imp 10510 86
+ 9265 0
+ 8923 8
= 10512 10513
imp 10514 86
all 10515
imp 10516 86
imp 100 10517
imp 10511 10518
all 10519
+ 454 9540
+ 10521 0
= 10522 104
imp 10523 86
all 10524
imp 10525 86
+ 10521 20
+ 10527 0
= 10528 127
imp 10529 86
all 10530
imp 10531 86
imp 100 10532
imp 10526 10533
all 10534
all 10535
spec 136 8938 366
spec 10536 8888 10537
spec 10520 260 10538
spec 10506 0 10539
= 8804 231
imp 10541 86
all 10542
imp 10543 86
= 2400 393
imp 10545 86
all 10546
imp 10547 86
= 394 401
imp 10549 86
all 10550
imp 10551 86
= 6272 8
imp 10553 86
all 10554
imp 10555 86
= 10495 2380
imp 10557 86
all 10558
imp 10559 86
imp 10556 10560
imp 10552 10561
= 402 454
imp 10563 86
all 10564
imp 10565 86
+ 9529 0
= 10567 2392
imp 10568 86
all 10569
imp 10570 86
imp 100 10571
imp 10566 10572
all 10573
+ 454 0
= 10575 104
imp 10576 86
all 10577
imp 10578 86
+ 2310 0
= 10580 127
imp 10581 86
all 10582
imp 10583 86
imp 100 10584
imp 10579 10585
all 10586
all 10587
spec 136 258 366
spec 10588 260 10589
spec 10574 220 10590
spec 10562 119 10591
mp 10548 10592 366
imp 9519 10556
spec 102 220 366
spec 10594 119 10595
mp 6252 10596 366
mp 10544 10593 10597
mp 10494 10540 10598
mp 8877 10599 366
mp 8897 10489 10600
mp 8887 8890 10601
intro 10602
mp 8878 8879 10603
mp 8678 8873 10604
intro 10605
= 7355 8788
imp 10607 86
all 10608
imp 10609 86
+ 8788 0
= 10611 3144
imp 10612 86
all 10613
imp 10614 86
= 10567 8
imp 10616 86
all 10617
imp 10618 86
= 11 9529
imp 10620 86
all 10621
imp 10622 86
imp 10623 8790
imp 10619 10624
spec 197 2400 366
spec 10625 3140 10626
= 7502 8788
imp 10628 86
all 10629
imp 10630 86
imp 10631 86
spec 8723 2400 8724
+ 3159 8788
s 10634
+ 10635 0
= 10636 10634
imp 10637 86
all 10638
imp 10639 86
+ 3217 2400
spec 164 10641 366
+ 3142 933
+ 10643 7501
+ 10644 0
= 10645 10634
imp 10646 86
all 10647
imp 10648 86
= 10636 10644
imp 10650 86
all 10651
imp 10652 86
+ 3180 9529
s 10654
+ 10655 0
+ 3171 934
+ 10657 8712
= 10656 10658
imp 10659 86
all 10660
imp 10661 86
+ 10658 0
= 10663 8
imp 10664 86
all 10665
imp 10666 86
= 10656 8
imp 10668 86
all 10669
imp 10670 86
imp 10667 10671
imp 10662 10672
+ 454 104
+ 3485 10674
s 10675
+ 10676 0
= 10677 20
imp 10678 86
all 10679
imp 10680 86
= 10677 8
imp 10682 86
all 10683
imp 10684 86
imp 100 10685
imp 10681 10686
all 10687
+ 3153 220
s 3140
+ 10689 10690
s 10641
spec 117 10692 366
spec 10688 10691 10693
spec 10673 10641 10694
+ 10692 1
= 10696 10691
spec 10651 1 366
+ 10635 1
= 10699 0
+ 538 8951
+ 511 10701
+ 499 10702
+ 58 10703
= 0 10644
= 10644 0
+ 223 6606
+ 499 10707
+ 58 10708
+ 511 9276
+ 499 10710
+ 51 10711
+ 10709 10712
+ 10708 10711
= 10714 10703
+ 480 6613
+ 223 10716
+ 538 9284
+ 223 10718
+ 10717 10719
+ 562 8974
+ 538 10721
+ 223 10722
= 10720 10723
+ 58 10717
+ 51 10719
+ 10725 10726
+ 58 10723
= 10727 10728
imp 10724 10729
imp 635 10730
+ 481 6623
+ 480 10732
+ 562 9295
+ 480 10734
+ 10733 10735
= 10736 8
+ 58 10733
+ 51 10735
+ 10738 10739
= 10740 650
imp 10737 10741
imp 635 10742
all 10743
+ 492 6634
+ 481 10745
+ 482 9307
+ 481 10747
+ 10746 10748
= 10749 8
+ 58 10746
+ 51 10748
+ 10751 10752
= 10753 241
imp 10750 10754
imp 655 10755
all 10756
all 10757
+ 512 6646
+ 492 10759
+ 10760 104
= 10761 8
+ 58 10760
+ 10763 595
= 10764 241
imp 10762 10765
imp 655 10766
all 10767
all 10768
all 10769
spec 684 10708 697
spec 10770 10711 10771
spec 10758 54 10772
spec 10744 10703 10773
spec 10731 0 10774
mp 635 10775 703
+ 10707 10710
= 10777 10702
+ 10716 10718
= 10779 10722
+ 51 10716
+ 51 10718
+ 10781 10782
+ 51 10722
= 10783 10784
imp 10780 10785
imp 510 10786
+ 10732 10734
= 10788 8
+ 51 10732
+ 51 10734
+ 10790 10791
= 10792 556
imp 10789 10793
imp 510 10794
all 10795
+ 10745 10747
= 10797 8
+ 51 10745
+ 51 10747
+ 10799 10800
= 10801 241
imp 10798 10802
imp 561 10803
all 10804
all 10805
+ 10759 104
= 10807 8
+ 51 10759
+ 10809 595
= 10810 241
imp 10808 10811
imp 561 10812
all 10813
all 10814
all 10815
spec 611 10707 624
spec 10816 10710 10817
spec 10806 1 10818
spec 10796 10702 10819
spec 10787 8 10820
mp 510 10821 630
+ 6606 9276
= 10823 10701
+ 6613 9284
= 10825 10721
+ 51 6613
+ 58 9284
+ 10827 10828
+ 58 10721
= 10829 10830
imp 10826 10831
imp 846 10832
+ 6623 9295
= 10834 8
+ 51 6623
+ 58 9295
+ 10836 10837
= 10838 650
imp 10835 10839
imp 846 10840
all 10841
+ 6634 9307
= 10843 8
+ 51 6634
+ 58 9307
+ 10845 10846
= 10847 241
imp 10844 10848
imp 859 10849
all 10850
all 10851
+ 51 6646
+ 10853 867
= 10854 241
imp 6734 10855
imp 859 10856
all 10857
all 10858
all 10859
spec 882 6606 883
spec 10860 9276 10861
spec 10852 54 10862
spec 10842 10701 10863
spec 10833 20 10864
mp 846 10865 889
+ 485 3236
= 10867 8951
+ 526 3244
= 10869 8974
+ 6753 9427
+ 58 8974
= 10871 10872
imp 10870 10873
imp 635 10874
+ 1701 3260
= 10876 8
+ 6760 9434
= 10878 650
imp 10877 10879
imp 635 10880
all 10881
+ 1716 3272
= 10883 8
+ 6768 9442
= 10885 241
imp 10884 10886
imp 655 10887
all 10888
all 10889
spec 6782 3236 6783
spec 10890 54 10891
spec 10882 8951 10892
spec 10875 104 10893
mp 635 10894 703
+ 804 3434
= 10896 9168
imp 9938 10897
imp 846 10898
+ 1889 3440
= 10900 650
imp 9944 10901
imp 846 10902
all 10903
+ 1897 3446
= 10905 241
imp 9951 10906
imp 859 10907
all 10908
all 10909
spec 6810 493 6811
spec 10910 54 10911
spec 10904 8950 10912
spec 10899 119 10913
mp 846 10914 889
mp 9936 10915 9981
mp 10868 10895 10916
mp 10824 10866 10917
mp 10778 10822 10918
mp 10715 10776 10919
= 10690 10712
= 10689 10709
+ 479 10717
= 10643 10923
= 7501 0
+ 10923 0
= 10644 10926
imp 10925 10927
imp 10924 10928
= 10657 8
= 8712 0
= 10658 11
imp 10931 10932
imp 10930 10933
all 10934
+ 3198 865
= 10936 8
+ 10936 20
= 10938 11
imp 211 10939
imp 10937 10940
all 10941
all 10942
spec 218 10689 366
spec 10943 10690 10944
spec 10935 10709 10945
spec 10929 10712 10946
= 10643 0
+ 5276 9280
+ 5275 936
= 10950 10708
+ 5285 947
= 10952 10717
+ 5290 9290
= 10954 10725
imp 10953 10955
imp 846 10956
+ 5298 961
= 10958 8
+ 5303 9301
= 10960 650
imp 10959 10961
imp 846 10962
all 10963
+ 5312 976
= 10965 8
+ 5317 9313
= 10967 241
imp 10966 10968
imp 859 10969
all 10970
all 10971
+ 5330 867
= 10973 241
imp 5329 10974
imp 859 10975
all 10976
all 10977
all 10978
spec 882 5275 883
spec 10979 936 10980
spec 10972 54 10981
spec 10964 10708 10982
spec 10957 0 10983
mp 846 10984 889
+ 5274 496
= 10986 10707
+ 5284 516
= 10988 10716
+ 5348 1013
= 10990 10781
imp 10989 10991
imp 510 10992
+ 5297 543
= 10994 8
+ 5356 1021
= 10996 556
imp 10995 10997
imp 510 10998
all 10999
+ 5311 567
= 11001 8
+ 5365 1030
= 11003 241
imp 11002 11004
imp 561 11005
all 11006
all 11007
spec 5382 496 5383
spec 11008 1 11009
spec 11000 10707 11010
spec 10993 8 11011
mp 510 11012 630
+ 5273 495
= 11014 6606
+ 5283 515
= 11016 6613
+ 5393 709
= 11018 10827
imp 11017 11019
imp 510 11020
+ 5296 542
= 11022 8
+ 5401 718
= 11024 556
imp 11023 11025
imp 510 11026
all 11027
+ 5310 566
= 11029 8
+ 5410 727
= 11031 241
imp 11030 11032
imp 561 11033
all 11034
all 11035
spec 5620 495 5621
spec 11036 1 11037
spec 11028 6606 11038
spec 11021 20 11039
mp 510 11040 630
+ 501 494
= 11042 485
+ 520 514
= 11044 526
+ 5438 755
= 11046 6753
imp 11045 11047
imp 635 11048
+ 547 541
= 11050 8
+ 5445 764
= 11052 650
imp 11051 11053
imp 635 11054
all 11055
+ 571 565
= 11057 8
+ 5453 773
= 11059 241
imp 11058 11060
imp 655 11061
all 11062
all 11063
spec 5467 494 5468
spec 11064 54 11065
spec 11056 485 11066
spec 11049 104 11067
mp 635 11068 703
+ 802 801
= 11070 804
imp 6515 11071
imp 510 11072
+ 811 810
= 11074 556
imp 6521 11075
imp 510 11076
all 11077
+ 820 819
= 11079 241
imp 6528 11080
imp 561 11081
all 11082
all 11083
spec 2259 493 2260
spec 11084 1 11085
spec 11078 484 11086
spec 11073 119 11087
mp 510 11088 630
mp 6513 11089 6558
mp 11043 11069 11090
mp 11015 11041 11091
mp 10987 11013 11092
mp 10951 10985 11093
= 10643 5512
imp 9519 11095
imp 5652 11096
= 10657 11
imp 935 11098
imp 5656 11099
all 11100
spec 5667 220 5668
spec 11101 5276 11102
spec 11097 9280 11103
mp 5651 11104 5858
mp 9515 11105 9743
subst 10948 10949 10709 11094 11106
mp 10922 10947 11107
+ 54 3140
+ 54 3144
= 11110 0
+ 937 5279
+ 936 5278
= 11113 10711
+ 947 5287
= 11115 10719
+ 955 5291
= 11117 10726
imp 11116 11118
imp 510 11119
+ 961 5300
= 11121 8
+ 969 5304
= 11123 556
imp 11122 11124
imp 510 11125
all 11126
+ 976 5314
= 11128 8
+ 984 5318
= 11130 241
imp 11129 11131
imp 561 11132
all 11133
all 11134
spec 1002 5278 1003
spec 11135 1 11136
spec 11127 10711 11137
spec 11120 0 11138
mp 510 11139 630
+ 496 5277
= 11141 10710
+ 516 5286
= 11143 10718
+ 1013 5349
= 11145 10782
imp 11144 11146
imp 510 11147
+ 543 5299
= 11149 8
+ 1021 5357
= 11151 556
imp 11150 11152
imp 510 11153
all 11154
+ 567 5313
= 11156 8
+ 1030 5366
= 11158 241
imp 11157 11159
imp 561 11160
all 11161
all 11162
spec 1453 5277 1454
spec 11163 1 11164
spec 11155 10710 11165
spec 11148 8 11166
mp 510 11167 630
+ 709 5394
= 11169 10828
imp 9602 11170
imp 846 11171
+ 718 5402
= 11173 650
imp 9608 11174
imp 846 11175
all 11176
+ 727 5411
= 11178 241
imp 9615 11179
imp 859 11180
all 11181
all 11182
spec 4075 3698 4076
spec 11183 54 11184
spec 11177 9276 11185
spec 11172 20 11186
mp 846 11187 889
mp 9600 11188 9647
mp 11142 11168 11189
mp 11114 11140 11190
= 11110 1183
imp 5511 11192
imp 1182 11193
+ 54 3173
= 11195 11
imp 5517 11196
imp 1187 11197
all 11198
spec 1197 3140 1198
spec 11199 937 11200
spec 11194 5279 11201
mp 1180 11202 1267
mp 5507 11203 6064
subst 11111 11112 10712 11191 11204
spec 221 3140 366
subst 10925 11109 10712 11205 11206
mp 10921 11108 11207
subst 10706 10713 10704 10920 11208
refl 10691
law 11210
subst 10705 10691 10704 11209 11211
+ 10704 1688
+ 10703 1687
= 11214 10703
+ 10723 1692
= 11216 10723
+ 10728 1695
= 11218 10728
imp 11217 11219
imp 635 11220
+ 545 8949
+ 518 11222
+ 482 11223
+ 562 11224
+ 480 11225
+ 11226 1705
= 11227 8
+ 58 11226
+ 11229 1709
= 11230 650
imp 11228 11231
imp 635 11232
all 11233
+ 569 8949
+ 545 11235
+ 518 11236
+ 482 11237
+ 481 11238
+ 11239 1720
= 11240 8
+ 58 11239
+ 11242 1724
= 11243 241
imp 11241 11244
imp 655 11245
all 11246
all 11247
+ 1731 8949
+ 569 11249
+ 545 11250
+ 518 11251
+ 492 11252
+ 11253 104
= 11254 8
+ 58 11253
+ 11256 595
= 11257 241
imp 11255 11258
imp 655 11259
all 11260
all 11261
all 11262
spec 684 10703 697
spec 11263 1687 11264
spec 11248 54 11265
spec 11234 10703 11266
spec 11221 0 11267
mp 635 11268 703
+ 10702 941
= 11270 10702
+ 10722 951
= 11272 10722
+ 10784 1757
= 11274 10784
imp 11273 11275
imp 510 11276
+ 11225 965
= 11278 8
+ 51 11225
+ 11280 1765
= 11281 556
imp 11279 11282
imp 510 11283
all 11284
+ 11238 980
= 11286 8
+ 51 11238
+ 11288 1774
= 11289 241
imp 11287 11290
imp 561 11291
all 11292
all 11293
+ 11252 104
= 11295 8
+ 51 11252
+ 11297 595
= 11298 241
imp 11296 11299
imp 561 11300
all 11301
all 11302
all 11303
spec 611 10702 624
spec 11304 941 11305
spec 11294 1 11306
spec 11285 10702 11307
spec 11277 8 11308
mp 510 11309 630
+ 10701 940
= 11311 10701
+ 10721 950
= 11313 10721
+ 10830 1056
= 11315 10830
imp 11314 11316
imp 635 11317
+ 11224 964
= 11319 8
+ 58 11224
+ 11321 1063
= 11322 650
imp 11320 11323
imp 635 11324
all 11325
+ 11237 979
= 11327 8
+ 58 11237
+ 11329 1071
= 11330 241
imp 11328 11331
imp 655 11332
all 11333
all 11334
+ 11251 104
= 11336 8
+ 58 11251
+ 11338 595
= 11339 241
imp 11337 11340
imp 655 11341
all 11342
all 11343
all 11344
spec 684 10701 697
spec 11345 940 11346
spec 11335 54 11347
spec 11326 10701 11348
spec 11318 20 11349
mp 635 11350 703
+ 8951 939
= 11352 8951
+ 8974 949
= 11354 8974
+ 10872 1087
= 11356 10872
imp 11355 11357
imp 635 11358
+ 11223 963
= 11360 8
+ 58 11223
+ 11362 1094
= 11363 650
imp 11361 11364
imp 635 11365
all 11366
+ 11236 978
= 11368 8
+ 58 11236
+ 11370 1102
= 11371 241
imp 11369 11372
imp 655 11373
all 11374
all 11375
+ 11250 104
= 11377 8
+ 58 11250
+ 11379 595
= 11380 241
imp 11378 11381
imp 655 11382
all 11383
all 11384
all 11385
spec 684 8951 697
spec 11386 939 11387
spec 11376 54 11388
spec 11367 8951 11389
spec 11359 104 11390
mp 635 11391 703
+ 8950 938
= 11393 8950
+ 8973 948
= 11395 8973
+ 9168 1118
= 11397 9168
imp 11396 11398
imp 635 11399
+ 11222 962
= 11401 8
+ 58 11222
+ 11403 1125
= 11404 650
imp 11402 11405
imp 635 11406
all 11407
+ 11235 977
= 11409 8
+ 58 11235
+ 11411 1133
= 11412 241
imp 11410 11413
imp 655 11414
all 11415
all 11416
+ 11249 104
= 11418 8
+ 58 11249
+ 11420 595
= 11421 241
imp 11419 11422
imp 655 11423
all 11424
all 11425
all 11426
spec 684 8950 697
spec 11427 938 11428
spec 11417 54 11429
spec 11408 8950 11430
spec 11400 119 11431
mp 635 11432 703
+ 8949 1
= 11434 8949
+ 9209 1145
= 11436 9209
imp 11435 11437
imp 635 11438
= 11434 8
= 11436 650
imp 11440 11441
imp 635 11442
all 11443
= 11436 241
imp 11440 11445
imp 655 11446
all 11447
all 11448
+ 8949 104
= 11450 8
+ 9209 595
= 11452 241
imp 11451 11453
imp 655 11454
all 11455
all 11456
all 11457
spec 684 8949 697
spec 11458 1 11459
spec 11449 54 11460
spec 11444 8949 11461
spec 11439 231 11462
mp 635 11463 703
spec 3 8949 366
mp 11435 11464 11465
mp 11394 11433 11466
mp 11353 11392 11467
mp 11312 11351 11468
mp 11271 11310 11469
mp 11215 11269 11470
= 10692 10704
+ 479 10723
= 10635 11473
+ 11473 0
= 10699 11475
imp 1962 11476
imp 11474 11477
= 10655 8
+ 10655 1
= 11480 11
imp 1962 11481
imp 11479 11482
all 11483
= 10676 8
+ 10676 20
= 11486 11
imp 211 11487
imp 11485 11488
all 11489
all 11490
spec 218 10692 366
spec 11491 1 11492
spec 11484 10704 11493
spec 11478 1688 11494
= 10635 0
+ 54 10641
+ 54 10634
= 11498 0
+ 58 7789
+ 937 11500
+ 936 7789
= 11502 10703
+ 947 7797
= 11504 10723
+ 58 7797
+ 955 11506
= 11507 10728
imp 11505 11508
imp 846 11509
+ 961 7880
= 11511 8
+ 58 7880
+ 969 11513
= 11514 650
imp 11512 11515
imp 846 11516
all 11517
+ 976 7889
= 11519 8
+ 58 7889
+ 984 11521
= 11522 241
imp 11520 11523
imp 859 11524
all 11525
all 11526
spec 9693 7789 9694
spec 11527 54 11528
spec 11518 10703 11529
spec 11510 0 11530
mp 846 11531 889
+ 496 3231
= 11533 10702
+ 516 3251
= 11535 10722
+ 1013 7825
= 11537 10784
imp 11536 11538
imp 510 11539
+ 543 4628
= 11541 8
+ 1021 7920
= 11543 556
imp 11542 11544
imp 510 11545
all 11546
+ 567 4640
= 11548 8
+ 1030 7926
= 11550 241
imp 11549 11551
imp 561 11552
all 11553
all 11554
spec 1453 3231 1454
spec 11555 1 11556
spec 11547 10702 11557
spec 11540 8 11558
mp 510 11559 630
+ 495 3230
= 11561 10701
+ 515 3250
= 11563 10721
+ 709 3354
= 11565 10830
imp 11564 11566
imp 846 11567
+ 542 4627
= 11569 8
+ 718 4722
= 11571 650
imp 11570 11572
imp 846 11573
all 11574
+ 566 4639
= 11576 8
+ 727 4730
= 11578 241
imp 11577 11579
imp 859 11580
all 11581
all 11582
spec 4075 3230 4076
spec 11583 54 11584
spec 11575 10701 11585
spec 11568 20 11586
mp 846 11587 889
+ 494 3229
= 11589 8951
+ 514 3249
= 11591 8974
+ 755 3397
= 11593 10872
imp 11592 11594
imp 846 11595
+ 541 4626
= 11597 8
+ 764 4763
= 11599 650
imp 11598 11600
imp 846 11601
all 11602
+ 565 4638
= 11604 8
+ 773 4771
= 11606 241
imp 11605 11607
imp 859 11608
all 11609
all 11610
spec 4106 3229 4107
spec 11611 54 11612
spec 11603 8951 11613
spec 11596 104 11614
mp 846 11615 889
+ 493 484
= 11617 8950
+ 513 525
= 11619 8973
+ 801 3436
= 11621 9168
imp 11620 11622
imp 846 11623
+ 540 1700
= 11625 8
+ 810 4798
= 11627 650
imp 11626 11628
imp 846 11629
all 11630
+ 564 1715
= 11632 8
+ 819 4804
= 11634 241
imp 11633 11635
imp 859 11636
all 11637
all 11638
spec 3929 484 3930
spec 11639 54 11640
spec 11631 8950 11641
spec 11624 119 11642
mp 846 11643 889
+ 54 483
= 11645 8949
+ 847 850
= 11647 9209
imp 11646 11648
imp 846 11649
= 11645 8
= 11647 650
imp 11651 11652
imp 846 11653
all 11654
= 11647 241
imp 11651 11656
imp 859 11657
all 11658
all 11659
spec 874 483 884
spec 11660 54 11661
spec 11655 8949 11662
spec 11650 231 11663
mp 846 11664 889
= 11645 0
= 220 8208
spec 18 54 366
spec 11667 483 11668
subst 11666 9205 8949 9244 11669
mp 11646 11665 11670
mp 11618 11644 11671
mp 11590 11616 11672
mp 11562 11588 11673
mp 11534 11560 11674
mp 11503 11532 11675
= 10641 11500
= 10634 0
= 11498 1183
imp 11678 11679
imp 1182 11680
= 10654 0
+ 54 10654
= 11683 11
imp 11682 11684
imp 1187 11685
all 11686
spec 1197 10641 1198
spec 11687 937 11688
spec 11681 11500 11689
mp 1180 11690 1267
+ 58 504
+ 3500 11692
+ 58 523
+ 3507 11694
= 11695 11506
imp 7798 11696
imp 846 11697
+ 58 550
+ 3515 11699
= 11700 650
imp 7805 11701
imp 846 11702
all 11703
+ 58 574
+ 3524 11705
= 11706 241
imp 7812 11707
imp 859 11708
all 11709
all 11710
+ 3534 867
= 11712 241
imp 3533 11713
imp 859 11714
all 11715
all 11716
all 11717
spec 882 3499 883
spec 11718 504 11719
spec 11711 54 11720
spec 11704 7789 11721
spec 11698 0 11722
mp 846 11723 889
mp 7795 11724 7853
= 2400 11692
= 10634 3672
imp 8790 11727
imp 3671 11728
= 9529 0
= 10654 11
imp 11730 11731
imp 3676 11732
all 11733
spec 3687 2400 3688
spec 11734 3500 11735
spec 11729 11692 11736
mp 3669 11737 4607
+ 505 9667
+ 504 1687
= 11740 504
+ 523 1692
= 11742 523
+ 532 9669
= 11744 11694
imp 11743 11745
imp 846 11746
+ 550 1705
= 11748 8
+ 554 9674
= 11750 650
imp 11749 11751
imp 846 11752
all 11753
+ 574 1720
= 11755 8
+ 578 9680
= 11757 241
imp 11756 11758
imp 859 11759
all 11760
all 11761
+ 2096 867
= 11763 241
imp 2095 11764
imp 859 11765
all 11766
all 11767
all 11768
spec 882 504 883
spec 11769 1687 11770
spec 11762 54 11771
spec 11754 504 11772
spec 11747 0 11773
mp 846 11774 889
+ 639 1757
= 11776 639
imp 2113 11777
imp 510 11778
+ 648 1765
= 11780 556
imp 2119 11781
imp 510 11782
all 11783
+ 659 1774
= 11785 241
imp 2126 11786
imp 561 11787
all 11788
all 11789
spec 10404 941 10405
spec 11790 1 11791
spec 11784 503 11792
spec 11779 8 11793
mp 510 11794 630
mp 2111 11795 2295
mp 11741 11775 11796
= 8788 2300
imp 96 11798
imp 2299 11799
spec 2315 0 2316
spec 9533 505 11801
spec 11800 9667 11802
mp 906 11803 1681
mp 9701 11804 9741
subst 8790 11739 11692 11797 11805
mp 11726 11738 11806
subst 11678 11693 11500 11725 11807
mp 11677 11691 11808
subst 11499 11501 10704 11676 11809
spec 221 10641 366
subst 11496 11497 10704 11810 11811
mp 11472 11495 11812
mp 1958 11813 2365
subst 10700 11213 10704 11471 11814
subst 10700 10704 10691 11212 11815
mp 10697 10698 11816
intro 11817
mp 10653 10695 11818
+ 10643 0
= 11820 3159
imp 11821 86
all 11822
imp 11823 86
+ 10657 0
= 11825 3180
imp 11826 86
all 11827
imp 11828 86
+ 3180 8
= 10663 11830
imp 11831 86
all 11832
imp 11833 86
imp 8717 11834
imp 11829 11835
+ 10936 0
= 11837 3485
imp 11838 86
all 11839
imp 11840 86
+ 10938 0
+ 3485 8
= 11842 11843
imp 11844 86
all 11845
imp 11846 86
imp 100 11847
imp 11841 11848
all 11849
+ 7333 9540
+ 11851 0
= 11852 104
imp 11853 86
all 11854
imp 11855 86
+ 11851 20
+ 11857 0
= 11858 127
imp 11859 86
all 11860
imp 11861 86
imp 100 11862
imp 11856 11863
all 11864
all 11865
spec 136 10689 366
spec 11866 3217 11867
spec 11850 10690 11868
spec 11836 2400 11869
= 11825 7375
imp 11871 86
all 11872
imp 11873 86
imp 10556 11874
imp 7369 11875
spec 7395 220 7412
spec 11876 119 11877
mp 7364 11878 7481
mp 10544 11879 10597
mp 11824 11870 11880
mp 10631 11881 366
mp 10649 11819 11882
mp 10640 10642 11883
intro 11884
mp 10632 10633 11885
mp 10615 10627 11886
s 8788
+ 11888 0
= 11889 3144
imp 11890 86
all 11891
imp 11892 86
imp 11893 86
s 9529
+ 11895 0
= 11896 8
imp 11897 86
all 11898
imp 11899 86
imp 11900 86
imp 11901 10623
spec 208 2400 366
spec 11902 3140 11903
+ 10643 3144
s 11905
+ 11906 0
= 11907 11905
imp 11908 86
all 11909
imp 11910 86
+ 10689 3140
spec 164 11912 366
+ 3159 11888
+ 11914 0
= 11915 11905
imp 11916 86
all 11917
imp 11918 86
= 11907 11914
imp 11920 86
all 11921
imp 11922 86
+ 10657 3173
s 11924
+ 11925 0
+ 3180 11895
= 11926 11927
imp 11928 86
all 11929
imp 11930 86
+ 11927 0
= 11932 8
imp 11933 86
all 11934
imp 11935 86
= 11926 8
imp 11937 86
all 11938
imp 11939 86
imp 11936 11940
imp 11931 11941
+ 10936 3200
s 11943
+ 11944 0
= 11945 20
imp 11946 86
all 11947
imp 11948 86
= 11945 8
imp 11950 86
all 11951
imp 11952 86
imp 100 11953
imp 11949 11954
all 11955
s 2400
+ 3217 11957
s 11912
spec 117 11959 366
spec 11956 11958 11960
spec 11942 11912 11961
+ 11959 1
= 11963 11958
spec 11921 1 366
+ 11906 1
= 11966 0
= 0 11914
= 11914 0
+ 58 8289
+ 3500 11970
+ 3499 8289
= 11972 10703
+ 3504 8297
= 11974 10723
+ 58 8297
+ 3507 11976
= 11977 10728
imp 11975 11978
imp 846 11979
+ 3512 8439
= 11981 8
+ 58 8439
+ 3515 11983
= 11984 650
imp 11982 11985
imp 846 11986
all 11987
+ 3521 8448
= 11989 8
+ 58 8448
+ 3524 11991
= 11992 241
imp 11990 11993
imp 859 11994
all 11995
all 11996
spec 11718 8289 11719
spec 11997 54 11998
spec 11988 10703 11999
spec 11980 0 12000
mp 846 12001 889
+ 3238 487
= 12003 10702
+ 3246 528
= 12005 10722
+ 3552 8325
= 12007 10784
imp 12006 12008
imp 510 12009
+ 3262 1703
= 12011 8
+ 3559 8479
= 12013 556
imp 12012 12014
imp 510 12015
all 12016
+ 3274 1718
= 12018 8
+ 3567 8485
= 12020 241
imp 12019 12021
imp 561 12022
all 12023
all 12024
spec 7846 487 7847
spec 12025 1 12026
spec 12017 10702 12027
spec 12010 8 12028
mp 510 12029 630
+ 3237 486
= 12031 10701
+ 3245 527
= 12033 10721
+ 3352 712
= 12035 10830
imp 12034 12036
imp 635 12037
+ 3261 1702
= 12039 8
+ 3360 1807
= 12041 650
imp 12040 12042
imp 635 12043
all 12044
+ 3273 1717
= 12046 8
+ 3368 1815
= 12048 241
imp 12047 12049
imp 655 12050
all 12051
all 12052
spec 3384 486 3385
spec 12053 54 12054
spec 12045 10701 12055
spec 12038 20 12056
mp 635 12057 703
+ 3236 485
= 12059 8951
+ 3244 526
= 12061 8974
+ 3395 758
= 12063 10872
imp 12062 12064
imp 635 12065
+ 3260 1701
= 12067 8
+ 3403 1848
= 12069 650
imp 12068 12070
imp 635 12071
all 12072
+ 3272 1716
= 12074 8
+ 3411 1856
= 12076 241
imp 12075 12077
imp 655 12078
all 12079
all 12080
spec 3427 485 3428
spec 12081 54 12082
spec 12073 8951 12083
spec 12066 104 12084
mp 635 12085 703
+ 3434 804
= 12087 9168
imp 11620 12088
imp 635 12089
+ 3440 1889
= 12091 650
imp 11626 12092
imp 635 12093
all 12094
+ 3446 1897
= 12096 241
imp 11633 12097
imp 655 12098
all 12099
all 12100
spec 3460 484 3461
spec 12101 54 12102
spec 12095 8950 12103
spec 12090 119 12104
mp 635 12105 703
mp 11618 12106 11671
mp 12060 12086 12107
mp 12032 12058 12108
mp 12004 12030 12109
mp 11973 12002 12110
= 11957 11970
= 11888 0
= 11914 3672
imp 12113 12114
imp 3671 12115
= 11895 0
= 11927 11
imp 12117 12118
imp 3676 12119
all 12120
spec 3687 11957 3688
spec 12121 3500 12122
spec 12116 11970 12123
mp 3669 12124 4607
+ 54 2400
+ 54 8788
= 12127 0
+ 937 11692
+ 955 11694
= 12130 11976
imp 8298 12131
imp 846 12132
+ 969 11699
= 12134 650
imp 8305 12135
imp 846 12136
all 12137
+ 984 11705
= 12139 241
imp 8312 12140
imp 859 12141
all 12142
all 12143
spec 9693 504 9694
spec 12144 54 12145
spec 12138 8289 12146
spec 12133 0 12147
mp 846 12148 889
mp 8295 12149 8345
= 12127 1183
imp 8790 12151
imp 1182 12152
+ 54 9529
= 12154 11
imp 11730 12155
imp 1187 12156
all 12157
spec 1197 2400 1198
spec 12158 937 12159
spec 12153 11692 12160
mp 1180 12161 1267
mp 11726 12162 11806
subst 12128 12129 11970 12150 12163
spec 221 2400 366
subst 12113 12126 11970 12164 12165
mp 12112 12125 12166
subst 11969 11971 10704 12111 12167
refl 11958
law 12169
subst 11968 11958 10704 12168 12170
= 11959 10704
= 11906 11473
= 11966 11475
imp 1962 12174
imp 12173 12175
= 11925 8
+ 11925 1
= 12178 11
imp 1962 12179
imp 12177 12180
all 12181
= 11944 8
+ 11944 20
= 12184 11
imp 211 12185
imp 12183 12186
all 12187
all 12188
spec 218 11959 366
spec 12189 1 12190
spec 12182 10704 12191
spec 12176 1688 12192
= 11906 0
+ 54 11912
+ 54 11905
= 12196 0
= 11912 11500
= 11905 0
= 12196 1183
imp 12199 12200
imp 1182 12201
= 11924 0
+ 54 11924
= 12204 11
imp 12203 12205
imp 1187 12206
all 12207
spec 1197 11912 1198
spec 12208 937 12209
spec 12202 11500 12210
mp 1180 12211 1267
+ 10709 5279
+ 10708 5278
= 12214 7789
+ 10717 5287
= 12216 7797
+ 10725 5291
= 12218 11506
imp 12217 12219
imp 635 12220
+ 10733 5300
= 12222 8
+ 10738 5304
= 12224 650
imp 12223 12225
imp 635 12226
all 12227
+ 10746 5314
= 12229 8
+ 10751 5318
= 12231 241
imp 12230 12232
imp 655 12233
all 12234
all 12235
spec 10770 5278 10771
spec 12236 54 12237
spec 12228 7789 12238
spec 12221 0 12239
mp 635 12240 703
+ 10707 5277
= 12242 3231
+ 10716 5286
= 12244 3251
+ 10781 5349
= 12246 7825
imp 12245 12247
imp 510 12248
+ 10732 5299
= 12250 8
+ 10790 5357
= 12252 556
imp 12251 12253
imp 510 12254
all 12255
+ 10745 5313
= 12257 8
+ 10799 5366
= 12259 241
imp 12258 12260
imp 561 12261
all 12262
all 12263
spec 10816 5277 10817
spec 12264 1 12265
spec 12256 3231 12266
spec 12249 8 12267
mp 510 12268 630
+ 10827 5394
= 12270 3354
imp 6710 12271
imp 846 12272
+ 10836 5402
= 12274 650
imp 6717 12275
imp 846 12276
all 12277
+ 10845 5411
= 12279 241
imp 6725 12280
imp 859 12281
all 12282
all 12283
spec 10860 3698 10861
spec 12284 54 12285
spec 12278 3230 12286
spec 12273 20 12287
mp 846 12288 889
mp 6708 12289 6818
mp 12243 12269 12290
mp 12215 12241 12291
= 11905 10926
imp 5511 12293
imp 10924 12294
= 11924 11
imp 5517 12296
imp 10930 12297
all 12298
spec 10943 3140 10944
spec 12299 10709 12300
spec 12295 5279 12301
mp 10922 12302 11107
mp 5507 12303 6064
subst 12199 12213 11500 12292 12304
mp 12198 12212 12305
subst 12197 11501 10704 11676 12306
spec 221 11912 366
subst 12194 12195 10704 12307 12308
mp 12172 12193 12309
mp 1958 12310 2365
subst 11967 11213 10704 11471 12311
subst 11967 10704 11958 12171 12312
mp 11964 11965 12313
intro 12314
mp 11923 11962 12315
= 6139 10643
imp 12317 86
all 12318
imp 12319 86
= 6144 10657
imp 12321 86
all 12322
imp 12323 86
+ 10657 8
= 11932 12325
imp 12326 86
all 12327
imp 12328 86
imp 11900 12329
imp 12324 12330
= 6156 10936
imp 12332 86
all 12333
imp 12334 86
+ 10936 8
= 6161 12336
imp 12337 86
all 12338
imp 12339 86
imp 100 12340
imp 12335 12341
all 12342
spec 6184 10689 6185
spec 12343 11957 12344
spec 12331 3140 12345
= 4553 933
imp 12347 86
all 12348
imp 12349 86
spec 6213 220 6245
mp 6197 12351 6308
= 119 220
spec 6310 220 6311
= 0 933
refl 220
law 12356
subst 12355 220 119 366 12357
mp 12353 12354 12358
mp 12350 12352 12359
mp 12320 12346 12360
mp 11893 12361 366
mp 11919 12316 12362
mp 11911 11913 12363
intro 12364
mp 11894 11904 12365
mp 10610 11887 12366
mp 8674 10606 12367
intro 12368
imp 6259 6252
imp 7426 174
imp 12371 86
imp 12370 12372
mp 12370 366 366
intro 12374
intro 12375
mp 12373 366 12376
intro 12377
dne 12378
mp 6259 12379 366
mp 6252 12369 12380
intro 12381
= 2400 54
imp 12383 86
all 12384
imp 12385 86
imp 12386 86
= 11 230
imp 12388 86
all 12389
imp 12390 86
imp 8878 12391
spec 208 119 366
spec 12392 54 12393
+ 8280 0
= 12395 7684
imp 12396 86
all 12397
imp 12398 86
+ 119 54
spec 164 12400 366
+ 8279 0
= 12402 7684
imp 12403 86
all 12404
imp 12405 86
= 12395 8279
imp 12407 86
all 12408
imp 12409 86
= 8237 8
imp 12411 86
all 12412
imp 12413 86
= 8230 8
imp 12415 86
all 12416
imp 12417 86
imp 12414 12418
imp 8245 12419
= 8248 20
imp 12421 86
all 12422
imp 12423 86
imp 100 8262
imp 12424 12425
all 12426
+ 54 258
s 12400
spec 117 12429 366
spec 12427 12428 12430
spec 12420 12400 12431
+ 12429 1
= 12433 12428
spec 12408 1 366
= 8284 0
+ 51 8962
= 0 8279
= 8279 0
+ 937 9279
+ 936 9278
= 12441 8962
+ 947 9286
= 12443 8971
+ 955 9289
+ 51 8971
= 12445 12446
imp 12444 12447
imp 510 12448
+ 961 9297
= 12450 8
+ 969 9300
= 12452 556
imp 12451 12453
imp 510 12454
all 12455
+ 976 9309
= 12457 8
+ 984 9312
= 12459 241
imp 12458 12460
imp 561 12461
all 12462
all 12463
spec 1002 9278 1003
spec 12464 1 12465
spec 12456 8962 12466
spec 12449 0 12467
mp 510 12468 630
+ 496 9277
= 12470 8961
+ 516 9285
= 12472 8970
+ 1013 9343
= 12474 9037
imp 12473 12475
imp 510 12476
+ 543 9296
= 12478 8
+ 1021 9350
= 12480 556
imp 12479 12481
imp 510 12482
all 12483
+ 567 9308
= 12485 8
+ 1030 9358
= 12487 241
imp 12486 12488
imp 561 12489
all 12490
all 12491
spec 1453 9277 1454
spec 12492 1 12493
spec 12484 8961 12494
spec 12477 8 12495
mp 510 12496 630
+ 495 9276
= 12498 8960
+ 515 9284
= 12500 8969
+ 709 9385
= 12502 9080
imp 12501 12503
imp 510 12504
+ 542 9295
= 12506 8
+ 718 9392
= 12508 556
imp 12507 12509
imp 510 12510
all 12511
+ 566 9307
= 12513 8
+ 727 9400
= 12515 241
imp 12514 12516
imp 561 12517
all 12518
all 12519
spec 744 9276 745
spec 12520 1 12521
spec 12512 8960 12522
spec 12505 20 12523
mp 510 12524 630
+ 494 3236
= 12526 8959
+ 514 3244
= 12528 8968
+ 755 9427
= 12530 9123
imp 12529 12531
imp 510 12532
+ 541 3260
= 12534 8
+ 764 9434
= 12536 556
imp 12535 12537
imp 510 12538
all 12539
+ 565 3272
= 12541 8
+ 773 9442
= 12543 241
imp 12542 12544
imp 561 12545
all 12546
all 12547
spec 790 3236 791
spec 12548 1 12549
spec 12540 8959 12550
spec 12533 104 12551
mp 510 12552 630
+ 801 3434
= 12554 9166
imp 9466 12555
imp 846 12556
+ 810 3440
= 12558 650
imp 9472 12559
imp 846 12560
all 12561
+ 819 3446
= 12563 241
imp 9479 12564
imp 859 12565
all 12566
all 12567
spec 3929 493 3930
spec 12568 54 12569
spec 12562 8958 12570
spec 12557 119 12571
mp 846 12572 889
mp 9464 12573 9509
mp 12527 12553 12574
mp 12499 12525 12575
mp 12471 12497 12576
mp 12442 12469 12577
= 8279 1183
imp 9539 12579
imp 1182 12580
= 8236 11
imp 910 12582
imp 1187 12583
all 12584
spec 1197 258 1198
spec 12585 937 12586
spec 12581 9279 12587
mp 1180 12588 8423
mp 9516 12589 9665
subst 12439 12440 12437 12578 12590
refl 12428
law 12592
subst 12438 12428 12437 12591 12593
+ 12437 1688
+ 8962 1687
= 12596 8962
+ 8971 1692
= 12598 8971
+ 12446 1695
= 12600 12446
imp 12599 12601
imp 510 12602
+ 8989 1705
= 12604 8
+ 51 8989
+ 12606 1709
= 12607 556
imp 12605 12608
imp 510 12609
all 12610
+ 9002 1720
= 12612 8
+ 51 9002
+ 12614 1724
= 12615 241
imp 12613 12616
imp 561 12617
all 12618
all 12619
+ 51 9016
+ 12621 595
= 12622 241
imp 9018 12623
imp 561 12624
all 12625
all 12626
all 12627
spec 611 8962 624
spec 12628 1687 12629
spec 12620 1 12630
spec 12611 8962 12631
spec 12603 0 12632
mp 510 12633 630
+ 8961 941
= 12635 8961
+ 8970 951
= 12637 8970
+ 9037 1757
= 12639 9037
imp 12638 12640
imp 510 12641
+ 8988 965
= 12643 8
+ 9045 1765
= 12645 556
imp 12644 12646
imp 510 12647
all 12648
+ 9001 980
= 12650 8
+ 9053 1774
= 12652 241
imp 12651 12653
imp 561 12654
all 12655
all 12656
spec 9069 941 9070
spec 12657 1 12658
spec 12649 8961 12659
spec 12642 8 12660
mp 510 12661 630
+ 8960 940
= 12663 8960
+ 8969 950
= 12665 8969
+ 9080 1056
= 12667 9080
imp 12666 12668
imp 510 12669
+ 8987 964
= 12671 8
+ 9088 1063
= 12673 556
imp 12672 12674
imp 510 12675
all 12676
+ 9000 979
= 12678 8
+ 9096 1071
= 12680 241
imp 12679 12681
imp 561 12682
all 12683
all 12684
spec 9112 940 9113
spec 12685 1 12686
spec 12677 8960 12687
spec 12670 20 12688
mp 510 12689 630
+ 8959 939
= 12691 8959
+ 8968 949
= 12693 8968
+ 9123 1087
= 12695 9123
imp 12694 12696
imp 510 12697
+ 8986 963
= 12699 8
+ 9131 1094
= 12701 556
imp 12700 12702
imp 510 12703
all 12704
+ 8999 978
= 12706 8
+ 9139 1102
= 12708 241
imp 12707 12709
imp 561 12710
all 12711
all 12712
spec 9155 939 9156
spec 12713 1 12714
spec 12705 8959 12715
spec 12698 104 12716
mp 510 12717 630
+ 8958 938
= 12719 8958
+ 8967 948
= 12721 8967
+ 9166 1118
= 12723 9166
imp 12722 12724
imp 635 12725
+ 8985 962
= 12727 8
+ 9174 1125
= 12729 650
imp 12728 12730
imp 635 12731
all 12732
+ 8998 977
= 12734 8
+ 9182 1133
= 12736 241
imp 12735 12737
imp 655 12738
all 12739
all 12740
spec 9198 938 9199
spec 12741 54 12742
spec 12733 8958 12743
spec 12726 119 12744
mp 635 12745 703
+ 9207 1145
= 12747 9207
imp 1921 12748
imp 510 12749
= 12747 556
imp 1926 12751
imp 510 12752
all 12753
= 12747 241
imp 1926 12755
imp 561 12756
all 12757
all 12758
+ 9207 595
= 12760 241
imp 1937 12761
imp 561 12762
all 12763
all 12764
all 12765
spec 611 483 624
spec 12766 1 12767
spec 12759 1 12768
spec 12754 483 12769
spec 12750 231 12770
mp 510 12771 630
mp 1921 12772 1951
mp 12720 12746 12773
mp 12692 12718 12774
mp 12664 12690 12775
mp 12636 12662 12776
mp 12597 12634 12777
= 12429 12437
+ 499 8971
= 8280 12780
+ 12780 0
= 8284 12782
imp 1962 12783
imp 12781 12784
= 8229 8
= 8287 11
imp 1962 12787
imp 12786 12788
all 12789
+ 8247 20
= 12791 11
imp 211 12792
imp 8515 12793
all 12794
all 12795
spec 218 12429 366
spec 12796 1 12797
spec 12790 12437 12798
spec 12785 1688 12799
= 8280 0
+ 54 12400
= 8533 0
= 12400 9279
= 7684 0
= 8533 1183
imp 12805 12806
imp 1182 12807
= 8534 11
imp 7691 12809
imp 1187 12810
all 12811
spec 1197 12400 1198
spec 12812 937 12813
spec 12808 9279 12814
mp 1180 12815 1267
+ 3701 937
+ 3700 936
= 12818 9278
+ 3711 947
= 12820 9286
+ 3715 955
= 12822 9289
imp 12821 12823
imp 510 12824
+ 3726 961
= 12826 8
+ 3730 969
= 12828 556
imp 12827 12829
imp 510 12830
all 12831
+ 3742 976
= 12833 8
+ 3746 984
= 12835 241
imp 12834 12836
imp 561 12837
all 12838
all 12839
+ 569 2831
+ 539 12841
+ 512 12842
+ 492 12843
+ 12844 104
= 12845 8
+ 51 12844
+ 12847 595
= 12848 241
imp 12846 12849
imp 561 12850
all 12851
all 12852
all 12853
spec 611 3700 624
spec 12854 936 12855
spec 12840 1 12856
spec 12832 9278 12857
spec 12825 0 12858
mp 510 12859 630
+ 3699 496
= 12861 9277
+ 3710 516
= 12863 9285
+ 3777 1013
= 12865 9343
imp 12864 12866
imp 510 12867
+ 3725 543
= 12869 8
+ 3785 1021
= 12871 556
imp 12870 12872
imp 510 12873
all 12874
+ 3741 567
= 12876 8
+ 3794 1030
= 12878 241
imp 12877 12879
imp 561 12880
all 12881
all 12882
+ 12843 104
= 12884 8
+ 51 12843
+ 12886 595
= 12887 241
imp 12885 12888
imp 561 12889
all 12890
all 12891
all 12892
spec 611 3699 624
spec 12893 496 12894
spec 12883 1 12895
spec 12875 9277 12896
spec 12868 8 12897
mp 510 12898 630
+ 3698 495
= 12900 9276
+ 3709 515
= 12902 9284
+ 3822 709
= 12904 9385
imp 12903 12905
imp 510 12906
+ 3724 542
= 12908 8
+ 3830 718
= 12910 556
imp 12909 12911
imp 510 12912
all 12913
+ 3740 566
= 12915 8
+ 3839 727
= 12917 241
imp 12916 12918
imp 561 12919
all 12920
all 12921
+ 12842 104
= 12923 8
+ 51 12842
+ 12925 595
= 12926 241
imp 12924 12927
imp 561 12928
all 12929
all 12930
all 12931
spec 611 3698 624
spec 12932 495 12933
spec 12922 1 12934
spec 12914 9276 12935
spec 12907 20 12936
mp 510 12937 630
+ 3697 494
= 12939 3236
+ 3708 514
= 12941 3244
+ 3867 755
= 12943 9427
imp 12942 12944
imp 510 12945
+ 3723 541
= 12947 8
+ 3875 764
= 12949 556
imp 12948 12950
imp 510 12951
all 12952
+ 3739 565
= 12954 8
+ 3884 773
= 12956 241
imp 12955 12957
imp 561 12958
all 12959
all 12960
+ 12841 104
= 12962 8
+ 51 12841
+ 12964 595
= 12965 241
imp 12963 12966
imp 561 12967
all 12968
all 12969
all 12970
spec 611 3697 624
spec 12971 494 12972
spec 12961 1 12973
spec 12953 3236 12974
spec 12946 104 12975
mp 510 12976 630
+ 938 493
= 12978 493
+ 948 513
= 12980 513
+ 3905 801
= 12982 3434
imp 12981 12983
imp 635 12984
+ 962 540
= 12986 8
+ 3910 810
= 12988 650
imp 12987 12989
imp 635 12990
all 12991
+ 977 564
= 12993 8
+ 3916 819
= 12995 241
imp 12994 12996
imp 655 12997
all 12998
all 12999
+ 58 2831
+ 13001 595
= 13002 241
imp 2993 13003
imp 655 13004
all 13005
all 13006
all 13007
spec 684 938 697
spec 13008 493 13009
spec 13000 54 13010
spec 12992 493 13011
spec 12985 119 13012
mp 635 13013 703
+ 1145 847
= 13015 847
imp 846 13016
imp 510 13017
= 13015 556
imp 2707 13019
imp 510 13020
all 13021
= 13015 241
imp 2707 13023
imp 561 13024
all 13025
all 13026
spec 4372 54 4373
spec 13027 1 13028
spec 13022 54 13029
spec 13018 231 13030
mp 510 13031 630
mp 846 13032 889
mp 12979 13014 13033
mp 12940 12977 13034
mp 12901 12938 13035
mp 12862 12899 13036
mp 12819 12860 13037
= 231 4527
+ 4527 0
= 7684 13040
imp 1203 13041
imp 13039 13042
= 7689 11
imp 1203 13044
imp 4399 13045
all 13046
= 7449 11
imp 211 13048
imp 2743 13049
all 13050
all 13051
spec 218 119 366
spec 13052 54 13053
spec 13047 3701 13054
spec 13043 937 13055
mp 3941 13056 4605
mp 1180 13057 1267
subst 12805 12817 9279 13038 13058
mp 12804 12816 13059
subst 12803 12440 12437 12578 13060
spec 221 12400 366
subst 12801 12802 12437 13061 13062
mp 12779 12800 13063
mp 1958 13064 2365
subst 12436 12595 12437 12778 13065
subst 12436 12437 12428 12594 13066
mp 12434 12435 13067
intro 13068
mp 12410 12432 13069
= 8237 6273
imp 13071 86
all 13072
imp 13073 86
imp 8877 13074
imp 370 13075
= 6272 8637
imp 13077 86
all 13078
imp 13079 86
imp 100 13080
imp 8636 13081
all 13082
spec 6288 119 6289
spec 13083 258 13084
spec 13076 54 13085
mp 6259 13086 366
mp 12386 13087 366
mp 12406 13070 13088
mp 12399 12401 13089
intro 13090
mp 12387 12394 13091
mp 6259 12382 13092
intro 13093
mp 3139 13094 8665
intro 13095
imp 376 86
= 3076 8
imp 13098 86
all 13099
imp 13100 86
imp 13101 86
= 10 400
imp 13103 86
all 13104
imp 13105 86
imp 13102 13106
spec 204 231 366
spec 13107 1 13108
+ 231 393
+ 13110 1
s 13111
+ 13112 0
= 13113 13111
imp 13114 86
all 13115
imp 13116 86
+ 119 260
+ 13118 1
spec 164 13119 366
+ 8279 230
+ 13121 0
= 13122 13111
imp 13123 86
all 13124
imp 13125 86
= 13113 13121
imp 13127 86
all 13128
imp 13129 86
+ 230 401
+ 13131 1
s 13132
+ 13133 0
+ 8236 400
= 13134 13135
imp 13136 86
all 13137
imp 13138 86
+ 13135 0
= 13140 8
imp 13141 86
all 13142
imp 13143 86
= 13134 8
imp 13145 86
all 13146
imp 13147 86
imp 13144 13148
imp 13139 13149
+ 400 454
+ 13151 1
s 13152
+ 13153 0
= 13154 20
imp 13155 86
all 13156
imp 13157 86
= 13154 8
imp 13159 86
all 13160
imp 13161 86
imp 100 13162
imp 13158 13163
all 13164
+ 12428 231
s 13119
spec 117 13167 366
spec 13165 13166 13168
spec 13150 13119 13169
+ 13167 1
= 13171 13166
spec 13128 1 366
+ 13112 1
= 13174 0
+ 51 9754
= 0 13121
= 13121 0
+ 12437 1373
+ 8962 1372
= 13180 9754
+ 8971 1381
= 13182 9761
+ 12446 1384
+ 51 9761
= 13184 13185
imp 13183 13186
imp 510 13187
+ 8989 1393
= 13189 8
+ 12606 1396
= 13191 556
imp 13190 13192
imp 510 13193
all 13194
+ 9002 1406
= 13196 8
+ 12614 1409
= 13198 241
imp 13197 13199
imp 561 13200
all 13201
all 13202
spec 12628 1372 12629
spec 13203 1 13204
spec 13195 9754 13205
spec 13188 0 13206
mp 510 13207 630
+ 8961 1371
= 13209 9753
+ 8970 1380
= 13211 9760
+ 9037 1425
= 13213 9815
imp 13212 13214
imp 510 13215
+ 8988 1392
= 13217 8
+ 9045 1432
= 13219 556
imp 13218 13220
imp 510 13221
all 13222
+ 9001 1405
= 13224 8
+ 9053 1440
= 13226 241
imp 13225 13227
imp 561 13228
all 13229
all 13230
spec 9069 1371 9070
spec 13231 1 13232
spec 13223 9753 13233
spec 13216 8 13234
mp 510 13235 630
+ 8960 1370
= 13237 9752
+ 8969 1379
= 13239 9759
+ 9080 1464
= 13241 9857
imp 13240 13242
imp 510 13243
+ 8987 1391
= 13245 8
+ 9088 1471
= 13247 556
imp 13246 13248
imp 510 13249
all 13250
+ 9000 1404
= 13252 8
+ 9096 1479
= 13254 241
imp 13253 13255
imp 561 13256
all 13257
all 13258
spec 9112 1370 9113
spec 13259 1 13260
spec 13251 9752 13261
spec 13244 20 13262
mp 510 13263 630
+ 8959 1369
= 13265 3229
+ 8968 1378
= 13267 3249
+ 9123 1495
= 13269 9899
imp 13268 13270
imp 510 13271
+ 8986 1390
= 13273 8
+ 9131 1502
= 13275 556
imp 13274 13276
imp 510 13277
all 13278
+ 8999 1403
= 13280 8
+ 9139 1510
= 13282 241
imp 13281 13283
imp 561 13284
all 13285
all 13286
spec 9155 1369 9156
spec 13287 1 13288
spec 13279 3229 13289
spec 13272 104 13290
mp 510 13291 630
+ 8958 1368
= 13293 484
+ 8967 1377
= 13295 525
+ 9166 1526
= 13297 3436
imp 13296 13298
imp 635 13299
+ 8985 1389
= 13301 8
+ 9174 1533
= 13303 650
imp 13302 13304
imp 635 13305
all 13306
+ 8998 1402
= 13308 8
+ 9182 1541
= 13310 241
imp 13309 13311
imp 655 13312
all 13313
all 13314
spec 9198 1368 9199
spec 13315 54 13316
spec 13307 484 13317
spec 13300 119 13318
mp 635 13319 703
+ 9207 1553
= 13321 850
imp 1921 13322
imp 846 13323
= 13321 650
imp 1926 13325
imp 846 13326
all 13327
= 13321 241
imp 1926 13329
imp 859 13330
all 13331
all 13332
spec 9229 1 9230
spec 13333 54 13334
spec 13328 483 13335
spec 13324 231 13336
mp 846 13337 889
mp 1921 13338 1951
mp 13294 13320 13339
mp 13266 13292 13340
mp 13238 13264 13341
mp 13210 13236 13342
mp 13181 13208 13343
= 12428 12437
= 8279 12780
= 13121 12782
imp 1579 13347
imp 13346 13348
= 8236 8
= 13135 11
imp 1583 13351
imp 13350 13352
all 13353
= 8249 8
+ 8249 20
= 13356 11
imp 211 13357
imp 13355 13358
all 13359
all 13360
spec 218 12428 366
spec 13361 231 13362
spec 13354 12437 13363
spec 13349 1373 13364
mp 13345 13365 12591
mp 1578 13366 1677
subst 13178 13179 13176 13344 13367
refl 13166
law 13369
subst 13177 13166 13176 13368 13370
+ 13176 1688
+ 9754 1687
= 13373 9754
+ 9761 1692
= 13375 9761
+ 13185 1695
= 13377 13185
imp 13376 13378
imp 510 13379
+ 9771 1705
= 13381 8
+ 51 9771
+ 13383 1709
= 13384 556
imp 13382 13385
imp 510 13386
all 13387
+ 9782 1720
= 13389 8
+ 51 9782
+ 13391 1724
= 13392 241
imp 13390 13393
imp 561 13394
all 13395
all 13396
+ 51 9794
+ 13398 595
= 13399 241
imp 9796 13400
imp 561 13401
all 13402
all 13403
all 13404
spec 611 9754 624
spec 13405 1687 13406
spec 13397 1 13407
spec 13388 9754 13408
spec 13380 0 13409
mp 510 13410 630
+ 9753 941
= 13412 9753
+ 9760 951
= 13414 9760
+ 9815 1757
= 13416 9815
imp 13415 13417
imp 510 13418
+ 9770 965
= 13420 8
+ 9822 1765
= 13422 556
imp 13421 13423
imp 510 13424
all 13425
+ 9781 980
= 13427 8
+ 9830 1774
= 13429 241
imp 13428 13430
imp 561 13431
all 13432
all 13433
spec 9846 941 9847
spec 13434 1 13435
spec 13426 9753 13436
spec 13419 8 13437
mp 510 13438 630
+ 9752 940
= 13440 9752
+ 9759 950
= 13442 9759
+ 9857 1056
= 13444 9857
imp 13443 13445
imp 510 13446
+ 9769 964
= 13448 8
+ 9864 1063
= 13450 556
imp 13449 13451
imp 510 13452
all 13453
+ 9780 979
= 13455 8
+ 9872 1071
= 13457 241
imp 13456 13458
imp 561 13459
all 13460
all 13461
spec 9888 940 9889
spec 13462 1 13463
spec 13454 9752 13464
spec 13447 20 13465
mp 510 13466 630
+ 9899 1087
= 13468 9899
imp 4756 13469
imp 510 13470
+ 9906 1094
= 13472 556
imp 4762 13473
imp 510 13474
all 13475
+ 9914 1102
= 13477 241
imp 4770 13478
imp 561 13479
all 13480
all 13481
spec 9928 939 9929
spec 13482 1 13483
spec 13476 3229 13484
spec 13471 104 13485
mp 510 13486 630
mp 4754 13487 4825
mp 13441 13467 13488
mp 13413 13439 13489
mp 13374 13411 13490
= 13167 13176
+ 499 9761
= 13112 13493
+ 13493 0
= 13174 13495
imp 1962 13496
imp 13494 13497
= 13133 8
+ 13133 1
= 13500 11
imp 1962 13501
imp 13499 13502
all 13503
= 13153 8
+ 13153 20
= 13506 11
imp 211 13507
imp 13505 13508
all 13509
all 13510
spec 218 13167 366
spec 13511 1 13512
spec 13504 13176 13513
spec 13498 1688 13514
= 13112 0
+ 54 13119
+ 54 13111
= 13518 0
+ 937 10164
+ 955 10170
= 13521 13185
imp 10026 13522
imp 510 13523
+ 969 10177
= 13525 556
imp 10036 13526
imp 510 13527
all 13528
+ 984 10185
= 13530 241
imp 10047 13531
imp 561 13532
all 13533
all 13534
spec 1002 10017 1003
spec 13535 1 13536
spec 13529 9754 13537
spec 13524 0 13538
mp 510 13539 630
mp 10021 13540 10147
= 13119 10164
= 13111 0
= 13518 1183
imp 13543 13544
imp 1182 13545
= 13132 0
+ 54 13132
= 13548 11
imp 13547 13549
imp 1187 13550
all 13551
spec 1197 13119 1198
spec 13552 937 13553
spec 13546 10164 13554
mp 1180 13555 1267
+ 10164 1688
+ 10170 1695
= 13558 10170
imp 10169 13559
imp 510 13560
+ 10177 1709
= 13562 556
imp 10176 13563
imp 510 13564
all 13565
+ 10185 1724
= 13567 241
imp 10184 13568
imp 561 13569
all 13570
all 13571
+ 10197 595
= 13573 241
imp 10196 13574
imp 561 13575
all 13576
all 13577
all 13578
spec 611 10017 624
spec 13579 1687 13580
spec 13572 1 13581
spec 13566 10017 13582
spec 13561 0 13583
mp 510 13584 630
mp 10167 13585 10320
= 13118 10164
= 13110 10323
= 13111 10325
imp 1962 13589
imp 13588 13590
= 13131 8
= 13132 11
imp 1962 13593
imp 13592 13594
all 13595
= 13151 8
+ 13151 20
= 13598 11
imp 211 13599
imp 13597 13600
all 13601
all 13602
spec 218 13118 366
spec 13603 1 13604
spec 13596 10164 13605
spec 13591 1688 13606
= 13110 0
+ 3701 505
+ 3700 504
= 13610 10017
+ 3711 523
= 13612 10024
+ 3715 532
= 13614 10170
imp 13613 13615
imp 510 13616
+ 3726 550
= 13618 8
+ 3730 554
= 13620 556
imp 13619 13621
imp 510 13622
all 13623
+ 3742 574
= 13625 8
+ 3746 578
= 13627 241
imp 13626 13628
imp 561 13629
all 13630
all 13631
spec 12854 504 12855
spec 13632 1 13633
spec 13624 10017 13634
spec 13617 0 13635
mp 510 13636 630
+ 3699 503
= 13638 10016
+ 3710 522
= 13640 10023
+ 3777 639
= 13642 10064
imp 13641 13643
imp 510 13644
+ 3725 549
= 13646 8
+ 3785 648
= 13648 556
imp 13647 13649
imp 510 13650
all 13651
+ 3741 573
= 13653 8
+ 3794 659
= 13655 241
imp 13654 13656
imp 561 13657
all 13658
all 13659
spec 12893 503 12894
spec 13660 1 13661
spec 13652 10016 13662
spec 13645 8 13663
mp 510 13664 630
+ 3698 502
= 13666 10015
+ 3709 521
= 13668 10022
+ 3822 710
= 13670 10095
imp 13669 13671
imp 510 13672
+ 3724 548
= 13674 8
+ 3830 719
= 13676 556
imp 13675 13677
imp 510 13678
all 13679
+ 3740 572
= 13681 8
+ 3839 728
= 13683 241
imp 13682 13684
imp 561 13685
all 13686
all 13687
spec 12932 502 12933
spec 13688 1 13689
spec 13680 10015 13690
spec 13673 20 13691
mp 510 13692 630
+ 3697 501
= 13694 4858
+ 3708 520
= 13696 4866
+ 3867 756
= 13698 10122
imp 13697 13699
imp 510 13700
+ 3723 547
= 13702 8
+ 3875 765
= 13704 556
imp 13703 13705
imp 510 13706
all 13707
+ 3739 571
= 13709 8
+ 3884 774
= 13711 241
imp 13710 13712
imp 561 13713
all 13714
all 13715
spec 12971 501 12972
spec 13716 1 13717
spec 13708 4858 13718
spec 13701 104 13719
mp 510 13720 630
+ 3905 802
= 13722 5000
imp 5797 13723
imp 635 13724
+ 3910 811
= 13726 650
imp 5803 13727
imp 635 13728
all 13729
+ 3916 820
= 13731 241
imp 5810 13732
imp 655 13733
all 13734
all 13735
spec 13008 500 13009
spec 13736 54 13737
spec 13730 500 13738
spec 13725 119 13739
mp 635 13740 703
mp 5795 13741 5840
mp 13695 13721 13742
mp 13667 13693 13743
mp 13639 13665 13744
mp 13611 13637 13745
= 13110 13040
imp 910 13747
imp 13039 13748
= 13131 11
imp 916 13750
imp 4399 13751
all 13752
spec 13052 260 13053
spec 13753 3701 13754
spec 13749 505 13755
mp 3941 13756 4605
mp 906 13757 1681
subst 13608 13609 10164 13746 13758
mp 13587 13607 13759
mp 1958 13760 2365
subst 13543 13557 10164 13586 13761
mp 13542 13556 13762
subst 13519 13520 13176 13541 13763
spec 221 13119 366
subst 13516 13517 13176 13764 13765
mp 13492 13515 13766
mp 1958 13767 2365
subst 13175 13372 13176 13491 13768
subst 13175 13176 13166 13371 13769
mp 13172 13173 13770
intro 13771
mp 13130 13170 13772
= 12402 13110
imp 13774 86
all 13775
imp 13776 86
= 8237 13131
imp 13778 86
all 13779
imp 13780 86
+ 13131 8
= 13140 13782
imp 13783 86
all 13784
imp 13785 86
imp 13101 13786
imp 13781 13787
= 8254 13151
imp 13789 86
all 13790
imp 13791 86
+ 13356 0
+ 13151 8
= 13793 13794
imp 13795 86
all 13796
imp 13797 86
imp 100 13798
imp 13792 13799
all 13800
+ 54 454
+ 13802 0
= 13803 104
imp 13804 86
all 13805
imp 13806 86
+ 13802 20
+ 13808 0
= 13809 127
imp 13810 86
all 13811
imp 13812 86
imp 100 13813
imp 13807 13814
all 13815
all 13816
spec 136 12428 366
spec 13817 13118 13818
spec 13801 231 13819
spec 13788 1 13820
spec 13076 260 13085
mp 6259 13822 366
mp 10548 13823 366
mp 13777 13821 13824
mp 376 13825 366
mp 13126 13773 13826
mp 13117 13120 13827
intro 13828
mp 13097 13109 13829
mp 370 13096 13830
intro 13831
imp 6192 86
imp 6206 86
= 10 230
imp 13835 86
all 13836
imp 13837 86
imp 13834 13838
spec 204 119 366
spec 13839 1 13840
= 5 231
imp 13842 86
all 13843
imp 13844 86
imp 12391 3945
imp 6206 13846
spec 197 119 366
spec 13847 1 13848
imp 6259 86
spec 3132 119 3133
+ 2491 0
= 13852 612
imp 13853 86
all 13854
imp 13855 86
spec 164 4530 366
+ 7684 0
= 13858 612
imp 13859 86
all 13860
imp 13861 86
= 13852 7684
imp 13863 86
all 13864
imp 13865 86
= 2441 7689
imp 13867 86
all 13868
imp 13869 86
+ 7689 0
= 13871 8
imp 13872 86
all 13873
imp 13874 86
= 2441 8
imp 13876 86
all 13877
imp 13878 86
imp 13875 13879
imp 13870 13880
= 2459 20
imp 13882 86
all 13883
imp 13884 86
imp 100 2473
imp 13885 13886
all 13887
s 4530
spec 117 13889 366
spec 13888 12400 13890
spec 13881 4530 13891
+ 13889 1
= 13893 12400
spec 13864 1 366
+ 2491 1
= 13896 0
= 0 7684
mp 1180 13057 8423
subst 12805 12817 9279 13038 13899
refl 12400
law 13901
subst 13898 12400 9279 13900 13902
+ 9279 1688
+ 9278 1687
= 13905 9278
+ 9286 1692
= 13907 9286
+ 9289 1695
= 13909 9289
imp 13908 13910
imp 510 13911
+ 9297 1705
= 13913 8
+ 9300 1709
= 13915 556
imp 13914 13916
imp 510 13917
all 13918
+ 9309 1720
= 13920 8
+ 9312 1724
= 13922 241
imp 13921 13923
imp 561 13924
all 13925
all 13926
+ 9325 595
= 13928 241
imp 9324 13929
imp 561 13930
all 13931
all 13932
all 13933
spec 611 9278 624
spec 13934 1687 13935
spec 13927 1 13936
spec 13919 9278 13937
spec 13912 0 13938
mp 510 13939 630
+ 9277 941
= 13941 9277
+ 9285 951
= 13943 9285
+ 9343 1757
= 13945 9343
imp 13944 13946
imp 510 13947
+ 9296 965
= 13949 8
+ 9350 1765
= 13951 556
imp 13950 13952
imp 510 13953
all 13954
+ 9308 980
= 13956 8
+ 9358 1774
= 13958 241
imp 13957 13959
imp 561 13960
all 13961
all 13962
spec 9374 941 9375
spec 13963 1 13964
spec 13955 9277 13965
spec 13948 8 13966
mp 510 13967 630
+ 9276 940
= 13969 9276
+ 9284 950
= 13971 9284
+ 9385 1056
= 13973 9385
imp 13972 13974
imp 510 13975
+ 9295 964
= 13977 8
+ 9392 1063
= 13979 556
imp 13978 13980
imp 510 13981
all 13982
+ 9307 979
= 13984 8
+ 9400 1071
= 13986 241
imp 13985 13987
imp 561 13988
all 13989
all 13990
spec 9416 940 9417
spec 13991 1 13992
spec 13983 9276 13993
spec 13976 20 13994
mp 510 13995 630
+ 9427 1087
= 13997 9427
imp 3619 13998
imp 510 13999
+ 9434 1094
= 14001 556
imp 3625 14002
imp 510 14003
all 14004
+ 9442 1102
= 14006 241
imp 3632 14007
imp 561 14008
all 14009
all 14010
spec 9456 939 9457
spec 14011 1 14012
spec 14005 3236 14013
spec 14000 104 14014
mp 510 14015 630
mp 3617 14016 3664
mp 13970 13996 14017
mp 13942 13968 14018
mp 13906 13940 14019
= 13889 9279
= 2491 9517
= 13896 9520
imp 1962 14023
imp 14022 14024
= 2440 8
+ 2440 1
= 14027 11
imp 1962 14028
imp 14026 14029
all 14030
+ 2458 20
= 14032 11
imp 211 14033
imp 2771 14034
all 14035
all 14036
spec 218 13889 366
spec 14037 1 14038
spec 14031 9279 14039
spec 14025 1688 14040
= 2491 0
+ 54 4530
= 2789 0
= 4530 3701
= 612 0
= 2789 1183
imp 14046 14047
imp 1182 14048
= 2790 11
imp 2793 14050
imp 1187 14051
all 14052
spec 1197 4530 1198
spec 14053 937 14054
spec 14049 3701 14055
mp 1180 14056 1267
+ 1688 3701
+ 1687 3700
= 14059 3700
+ 1692 3711
= 14061 3711
+ 1695 3715
= 14063 3715
imp 14062 14064
imp 510 14065
+ 1705 3726
= 14067 8
+ 1709 3730
= 14069 556
imp 14068 14070
imp 510 14071
all 14072
+ 1720 3742
= 14074 8
+ 1724 3746
= 14076 241
imp 14075 14077
imp 561 14078
all 14079
all 14080
spec 2845 3700 2846
spec 14081 1 14082
spec 14073 3700 14083
spec 14066 0 14084
mp 510 14085 630
+ 941 3699
= 14087 3699
+ 951 3710
= 14089 3710
+ 1757 3777
= 14091 3777
imp 14090 14092
imp 510 14093
+ 965 3725
= 14095 8
+ 1765 3785
= 14097 556
imp 14096 14098
imp 510 14099
all 14100
+ 980 3741
= 14102 8
+ 1774 3794
= 14104 241
imp 14103 14105
imp 561 14106
all 14107
all 14108
spec 2884 3699 2885
spec 14109 1 14110
spec 14101 3699 14111
spec 14094 8 14112
mp 510 14113 630
+ 1056 3822
= 14115 3822
imp 5947 14116
imp 510 14117
+ 1063 3830
= 14119 556
imp 5953 14120
imp 510 14121
all 14122
+ 1071 3839
= 14124 241
imp 5960 14125
imp 561 14126
all 14127
all 14128
spec 2923 3698 2924
spec 14129 1 14130
spec 14123 3698 14131
spec 14118 20 14132
mp 510 14133 630
mp 5945 14134 6038
mp 14088 14114 14135
mp 14060 14086 14136
= 612 3043
imp 3945 14138
imp 3042 14139
= 2439 11
imp 1579 14141
imp 3047 14142
all 14143
spec 3057 119 3058
spec 14144 1688 14145
spec 14140 3701 14146
mp 1958 14147 2365
mp 3941 14148 4605
subst 14046 14058 3701 14137 14149
mp 14045 14057 14150
subst 14044 9542 9279 9650 14151
spec 221 4530 366
subst 14042 14043 9279 14152 14153
mp 14021 14041 14154
mp 1958 14155 2365
subst 13897 13904 9279 14020 14156
subst 13897 9279 12400 13903 14157
mp 13894 13895 14158
intro 14159
mp 13866 13892 14160
= 13871 1272
imp 14162 86
all 14163
imp 14164 86
imp 255 14165
imp 376 14166
= 7450 1272
imp 14168 86
all 14169
imp 14170 86
imp 100 14171
imp 3080 14172
all 14173
= 3087 104
imp 14175 86
all 14176
imp 14177 86
= 3092 127
imp 14179 86
all 14180
imp 14181 86
imp 100 14182
imp 14178 14183
all 14184
all 14185
spec 136 119 366
spec 14186 1 14187
spec 14174 54 14188
spec 14167 119 14189
mp 6192 14190 366
mp 6259 14191 366
mp 13862 14161 14192
mp 13856 13857 14193
intro 14194
mp 13850 13851 14195
mp 6192 13849 14196
= 2400 1
imp 14198 86
all 14199
imp 14200 86
imp 14201 86
spec 12392 1 12393
= 220 260
imp 14204 86
all 14205
imp 14206 86
imp 8877 255
imp 7513 14208
spec 8743 258 8744
spec 14209 1 14210
= 9540 258
spec 14205 119 366
= 0 260
refl 258
law 14215
subst 14214 258 9279 9665 14216
mp 1180 9660 8423
mp 3941 14218 4605
subst 9541 9542 9279 9650 14219
subst 9541 9279 258 14217 14220
mp 14212 14213 14221
intro 14222
mp 14207 14211 14223
mp 14201 14224 366
mp 8729 8730 14225
intro 14226
mp 14202 14203 14227
mp 13845 14197 14228
mp 361 366 14229
intro 14230
mp 13833 13841 14231
mp 6259 13832 14232
intro 14233
mp 363 8673 14234
intro 14235
intro 14236
intro 14237
intro 14238
intro 14239
intro 14240
intro 14241
intro 14242
gen 14243
gen 14244
gen 14245
gen 14246
gen 14247
gen 14248
intro 14249
imp 313 86
= 281 119
imp 14252 86
all 14253
imp 14254 86
imp 14255 327
imp 14256 86
= 152 119
imp 14258 86
all 14259
imp 14260 86
* 119 0
+ 14262 20
= 14263 231
imp 14264 86
all 14265
imp 14266 86
imp 14267 86
imp 14261 14268
imp 14269 86
= 104 20
imp 285 14265
imp 14272 86
imp 14271 86
imp 96 14274
= 259 231
imp 14276 86
all 14277
imp 14278 86
+ 296 104
= 14280 231
imp 14281 86
imp 14279 14282
imp 14283 86
= 2400 230
imp 14285 86
all 14286
imp 14287 86
* 231 20
+ 14289 119
= 14290 230
imp 14291 86
imp 14288 14292
imp 14293 86
* 231 8
+ 14295 0
= 14296 230
imp 14297 86
imp 13838 14298
imp 14299 86
imp 4394 86
imp 40 14301
imp 14302 86
imp 14300 14303
imp 14294 14304
= 394 400
imp 14306 86
all 14307
imp 14308 86
* 230 104
+ 14310 231
= 14311 400
imp 14312 86
imp 14309 14313
imp 14314 86
* 230 8
+ 14316 0
= 14317 400
imp 14318 86
imp 13106 14319
imp 14320 86
imp 3945 86
imp 210 14322
imp 14323 86
imp 14321 14324
imp 14315 14325
all 14326
= 281 453
imp 14328 86
all 14329
imp 14330 86
* 400 119
+ 14332 20
= 14333 453
imp 14334 86
imp 14331 14335
imp 14336 86
= 10 453
imp 14338 86
all 14339
imp 14340 86
* 400 8
+ 14342 0
= 14343 453
imp 14344 86
imp 14341 14345
imp 14346 86
imp 6047 302
imp 14348 86
imp 14347 14349
imp 14337 14350
all 14351
all 14352
= 281 585
imp 14354 86
all 14355
imp 14356 86
* 453 104
+ 14358 20
= 14359 585
imp 14360 86
imp 14357 14361
imp 14362 86
= 10 585
imp 14364 86
all 14365
imp 14366 86
* 453 8
+ 14368 0
= 14369 585
imp 14370 86
imp 14367 14371
imp 14372 86
imp 14373 304
imp 14363 14374
all 14375
all 14376
all 14377
v n10
= 287 14379
imp 14380 86
imp 285 14381
imp 14382 86
= 297 14379
imp 14384 86
imp 295 14385
imp 14386 86
imp 14387 304
imp 14383 14388
all 14389
all 14390
all 14391
all 14392
spec 311 231 366
spec 14393 119 14394
spec 14378 8 14395
spec 14353 104 14396
spec 14327 0 14397
spec 14305 20 14398
mp 14284 14399 366
mp 14273 14400 366
mp 14271 366 366
intro 14402
intro 14403
mp 14275 14401 14404
intro 14405
dne 14406
intro 14407
mp 285 366 366
mp 14264 14409 366
intro 14410
mp 14273 14408 14411
mp 14271 366 14412
intro 14413
gen 14414
mp 14266 366 14415
intro 14416
dne 14417
intro 14418
mp 14267 366 366
intro 14420
intro 14421
mp 14269 366 14422
intro 14423
dne 14424
mp 14267 14419 14425
intro 14426
mp 14261 366 366
intro 14428
intro 14429
mp 14269 366 14430
intro 14431
dne 14432
mp 14261 14427 14433
intro 14434
= 104 1
= 8 119
imp 14436 14437
imp 6255 14270
imp 14439 86
imp 14438 14440
mp 14439 366 366
intro 14442
intro 14443
mp 14441 366 14444
intro 14445
dne 14446
= 1 104
imp 14448 86
= 5 119
imp 14450 86
all 14451
imp 14452 86
imp 1962 86
imp 14454 255
imp 94 14455
spec 193 1 366
spec 14456 104 14457
spec 94 104 366
mp 14453 14458 14459
subst 174 1 104 366 2359
mp 14436 366 14461
intro 14462
mp 14449 14460 14463
mp 6255 14447 14464
mp 14270 14435 14465
intro 14466
mp 14255 366 366
mp 326 14468 366
intro 14469
mp 14257 14467 14470
mp 40 366 14471
intro 14472
gen 14473
mp 328 366 14474
intro 14475
dne 14476
intro 14477
mp 329 366 366
intro 14479
intro 14480
mp 331 366 14481
intro 14482
dne 14483
mp 329 14478 14484
intro 14485
mp 323 366 366
intro 14487
intro 14488
mp 331 366 14489
intro 14490
dne 14491
mp 323 14486 14492
intro 14493
mp 333 366 366
intro 14495
intro 14496
mp 335 366 14497
intro 14498
dne 14499
= 1 20
imp 14501 86
= 5 104
imp 14503 86
all 14504
imp 14505 86
spec 14456 20 14457
spec 94 20 366
mp 14506 14507 14508
subst 174 1 20 366 2359
mp 313 366 14510
intro 14511
mp 14502 14509 14512
mp 319 14500 14513
mp 332 14494 14514
mp 96 366 14515
intro 14516
= 0 8
mp 338 366 366
intro 14519
intro 14520
mp 353 366 14521
intro 14522
dne 14523
mp 313 14524 366
refl 0
law 14526
subst 14518 0 104 14525 14527
mp 315 366 366
intro 14529
intro 14530
mp 335 366 14531
intro 14532
dne 14533
mp 313 14534 366
subst 211 104 0 14528 14535
mp 96 366 14536
intro 14537
mp 14251 14517 14538
intro 14539
dne 14540
intro 14541
intro 14542
gen 14543
gen 14544
gen 14545
gen 14546
mp 360 14250 14547
intro 14548
= 231 176
imp 14550 86
all 14551
spec 256 119 366
= 220 280
imp 14554 86
all 14555
imp 14556 86
= 220 258
imp 14558 86
all 14559
imp 14560 86
= 259 8
imp 14562 86
all 14563
imp 14564 86
imp 14565 255
imp 14561 14566
spec 8743 151 8744
spec 14567 119 14568
= 220 9
imp 14570 86
all 14571
imp 14572 86
imp 94 14573
spec 158 1 366
spec 14574 20 14575
mp 14506 14576 14508
mp 14557 14569 14577
intro 14409
intro 14579
mp 290 366 14580
intro 14581
dne 14582
mp 285 14578 14583
mp 6259 14553 14584
= 119 20
imp 210 86
imp 14586 14587
imp 14588 86
= 259 9
imp 14590 86
all 14591
imp 14592 86
* 176 119
+ 14594 104
= 14595 230
imp 14596 86
imp 14593 14597
imp 14598 86
* 176 20
+ 14600 8
= 14601 230
imp 14602 86
imp 156 14603
imp 14604 86
= 105 231
imp 14606 86
all 14607
imp 14608 86
= 4553 104
imp 14610 86
all 14611
imp 14612 86
spec 13847 20 13848
= 281 151
imp 14615 86
all 14616
imp 14617 86
* 9 104
+ 14619 20
= 14620 400
+ 61 119
= 14622 400
= 11 119
imp 14624 86
all 14625
imp 14626 86
imp 14623 14627
imp 14621 14628
imp 14618 14629
= 259 280
imp 14631 86
all 14632
imp 14633 86
* 151 8
+ 14635 104
= 14636 453
* 151 0
+ 14638 231
= 14639 453
imp 14640 187
imp 14637 14641
imp 14634 14642
all 14643
= 2400 258
imp 14645 86
all 14646
imp 14647 86
* 280 8
+ 14649 119
= 14650 585
* 280 0
+ 14652 20
= 14653 585
imp 14654 187
imp 14651 14655
imp 14648 14656
all 14657
all 14658
= 266 14379
= 269 14379
imp 14661 187
imp 14660 14662
imp 264 14663
all 14664
all 14665
all 14666
v n11
= 266 14668
= 269 14668
imp 14670 187
imp 14669 14671
imp 264 14672
all 14673
all 14674
all 14675
all 14676
spec 278 230 366
spec 14677 0 14678
spec 14667 8 14679
spec 14659 104 14680
spec 14644 20 14681
spec 14630 119 14682
mp 156 14683 366
mp 14602 14684 366
mp 14596 14685 366
mp 14613 14614 14686
= 2400 151
imp 14688 86
all 14689
imp 14690 86
* 9 231
+ 14692 119
= 14693 400
+ 61 20
= 14695 400
imp 14696 12391
imp 14694 14697
imp 14691 14698
= 394 280
imp 14700 86
all 14701
imp 14702 86
+ 14635 231
= 14704 453
+ 14638 104
= 14706 453
imp 14707 187
imp 14705 14708
imp 14703 14709
all 14710
= 402 258
imp 14712 86
all 14713
imp 14714 86
+ 14649 230
= 14716 585
imp 14717 14655
imp 14715 14718
all 14719
all 14720
spec 14667 104 14679
spec 14721 8 14722
spec 14711 119 14723
spec 14699 20 14724
mp 14593 14725 366
mp 14596 14726 366
mp 14602 14727 366
mp 14609 14687 14728
mp 14586 366 14729
+ 14594 8
= 14595 14731
+ 0 119
= 14733 45
imp 14734 14586
= 8786 16
imp 14736 4393
all 14737
spec 49 104 366
spec 14738 8 14739
spec 14735 14594 14740
= 14693 0
= 14620 14695
= 0 231
refl 119
law 14745
subst 14744 119 20 14729 14746
refl 14601
law 14748
subst 14743 20 119 14747 14749
= 0 14620
subst 14751 14601 230 366 14749
subst 1583 14601 14731 14750 14752
subst 14742 230 14731 14753 366
mp 14732 14741 14754
mp 210 14730 14755
intro 14756
intro 14757
mp 14602 366 366
intro 14759
intro 14760
mp 14604 366 14761
intro 14762
dne 14763
mp 14602 14758 14764
intro 14765
mp 156 366 366
intro 14767
intro 14768
mp 14604 366 14769
intro 14770
dne 14771
mp 156 14766 14772
intro 14773
* 0 104
+ 14775 20
= 14776 400
imp 14777 86
imp 2434 14778
imp 14779 86
subst 14780 231 176 366 366
mp 14605 14774 14781
intro 14782
mp 14596 366 366
intro 14784
intro 14785
mp 14598 366 14786
intro 14787
dne 14788
mp 14596 14783 14789
intro 14790
mp 14593 366 366
intro 14792
intro 14793
mp 14598 366 14794
intro 14795
dne 14796
mp 14593 14791 14797
intro 14798
= 2400 8
imp 14800 86
all 14801
imp 14802 86
* 0 231
+ 14804 119
= 14805 400
imp 14806 86
imp 14803 14807
imp 14808 86
subst 14809 231 176 366 366
mp 14599 14799 14810
mp 14589 366 14811
intro 14812
gen 14813
mp 14552 14585 14814
intro 14815
dne 14816
intro 14817
intro 14818
gen 14819
gen 14820
gen 14821
gen 14822
gen 14823
gen 14824
mp 312 14549 14825
intro 14826
* 260 20
+ 14828 119
s 14829
+ 14830 0
= 14831 14829
imp 14832 86
all 14833
imp 14834 86
spec 164 266 366
* 260 8
+ 14837 104
+ 14838 0
= 14839 14829
imp 14840 86
all 14841
imp 14842 86
= 14831 14838
imp 14844 86
all 14845
imp 14846 86
* 393 104
+ 14848 231
s 14849
+ 14850 0
* 393 20
+ 14852 119
= 14851 14853
imp 14854 86
all 14855
imp 14856 86
+ 14853 0
= 14858 8
imp 14859 86
all 14860
imp 14861 86
= 14851 8
imp 14863 86
all 14864
imp 14865 86
imp 14862 14866
imp 14857 14867
* 401 119
+ 14869 230
s 14870
+ 14871 0
= 14872 20
imp 14873 86
all 14874
imp 14875 86
= 14872 8
imp 14877 86
all 14878
imp 14879 86
imp 100 14880
imp 14876 14881
all 14882
s 266
spec 117 14884 366
spec 14883 269 14885
spec 14868 266 14886
+ 14828 260
+ 14888 0
= 14889 14838
imp 14890 86
all 14891
imp 14892 86
= 14831 14888
imp 14894 86
all 14895
imp 14896 86
+ 14848 393
= 14851 14898
imp 14899 86
all 14900
imp 14901 86
+ 14898 0
= 14903 8
imp 14904 86
all 14905
imp 14906 86
imp 14907 14866
imp 14902 14908
+ 265 258
spec 14883 14910 14885
spec 14909 269 14911
+ 14828 258
+ 14913 0
= 14914 14888
imp 14915 86
all 14916
imp 14917 86
= 14831 14913
imp 14919 86
all 14920
imp 14921 86
+ 14848 260
= 14851 14923
imp 14924 86
all 14925
imp 14926 86
+ 14923 0
= 14928 8
imp 14929 86
all 14930
imp 14931 86
imp 14932 14866
imp 14927 14933
+ 265 280
spec 14883 14935 14885
spec 14934 14910 14936
= 14884 14935
= 14830 0
imp 14939 14866
spec 102 14884 366
spec 14940 14935 14941
= 0 14913
addS 265 104
law 14944
refl 14935
law 14946
subst 14943 14935 14884 14945 14947
mp 14938 14942 14948
mp 14922 14937 14949
+ 14828 0
= 14951 14828
imp 14952 86
all 14953
imp 14954 86
+ 14848 0
= 14956 14848
imp 14957 86
all 14958
imp 14959 86
+ 14848 8
= 14928 14961
imp 14962 86
all 14963
imp 14964 86
imp 14803 14965
imp 14960 14966
+ 14869 0
= 14968 14869
imp 14969 86
all 14970
imp 14971 86
+ 14869 20
+ 14973 0
+ 14869 8
= 14974 14975
imp 14976 86
all 14977
imp 14978 86
imp 100 14979
imp 14972 14980
all 14981
* 454 231
+ 14983 0
= 14984 104
imp 14985 86
all 14986
imp 14987 86
+ 14983 20
+ 14989 0
= 14990 127
imp 14991 86
all 14992
imp 14993 86
imp 100 14994
imp 14988 14995
all 14996
all 14997
spec 136 265 366
spec 14998 265 14999
spec 14982 280 15000
spec 14967 258 15001
spec 89 265 366
mp 14955 15002 15003
mp 264 15004 366
mp 14918 14950 15005
mp 14897 14912 15006
+ 14837 0
= 15008 14838
imp 15009 86
all 15010
imp 15011 86
= 14889 14837
imp 15013 86
all 15014
imp 15015 86
= 14903 14852
imp 15017 86
all 15018
imp 15019 86
+ 14852 0
= 15021 8
imp 15022 86
all 15023
imp 15024 86
imp 15025 14907
imp 15020 15026
+ 14869 401
+ 15028 0
= 15029 20
imp 15030 86
all 15031
imp 15032 86
= 15029 8
imp 15034 86
all 15035
imp 15036 86
imp 100 15037
imp 15033 15038
all 15039
spec 117 14910 366
spec 15040 268 15041
spec 15027 269 15042
* 260 151
+ 15044 0
= 15045 14837
imp 15046 86
all 15047
imp 15048 86
= 14889 15044
imp 15050 86
all 15051
imp 15052 86
* 393 280
= 14903 15054
imp 15055 86
all 15056
imp 15057 86
+ 15054 0
= 15059 8
imp 15060 86
all 15061
imp 15062 86
imp 15063 14907
imp 15058 15064
* 258 9
spec 15040 15066 15041
spec 15065 268 15067
= 14910 15066
= 14888 0
imp 15070 14907
spec 102 14910 366
spec 15071 15066 15072
= 0 15044
mulS 258 8
law 15075
refl 15066
law 15077
subst 15074 15066 14910 15076 15078
mp 15069 15073 15079
mp 15053 15068 15080
= 2400 260
imp 15082 86
all 15083
imp 15084 86
= 394 393
imp 15086 86
all 15087
imp 15088 86
* 393 8
= 15059 15090
imp 15091 86
all 15092
imp 15093 86
imp 2434 15094
imp 15089 15095
= 402 401
imp 15097 86
all 15098
imp 15099 86
* 401 20
+ 15101 0
* 401 8
= 15102 15103
imp 15104 86
all 15105
imp 15106 86
imp 100 15107
imp 15100 15108
all 15109
* 454 20
+ 15111 0
= 15112 140
imp 15113 86
all 15114
imp 15115 86
imp 100 15116
imp 10579 15117
all 15118
all 15119
spec 149 258 366
spec 15120 258 15121
spec 15110 9 15122
spec 15096 0 15123
spec 89 258 366
mp 15085 15124 15125
mp 169 15126 366
mp 15049 15081 15127
mp 15016 15043 15128
= 269 269
spec 15010 20 366
refl 269
law 15132
mp 15130 15131 15133
intro 15134
mp 15012 15129 15135
mp 14893 15007 15136
mp 14847 14887 15137
= 269 266
= 14838 0
imp 15140 14862
spec 102 269 366
spec 15141 266 15142
= 0 14829
refl 266
law 15145
subst 15144 266 231 366 15146
subst 15140 231 266 15147 366
mp 15139 15143 15148
mp 14843 15138 15149
mp 14835 14836 15150
intro 15151
imp 187 86
spec 204 0 366
spec 203 8 15154
mp 15153 15155 366
mp 169 15152 15156
intro 15157
dne 15158
intro 15159
intro 15160
intro 15161
gen 15162
gen 15163
gen 15164
gen 15165
gen 15166
gen 15167
mp 279 14827 15168
intro 15169
spec 181 0 366
imp 255 14454
spec 172 1 366
spec 15172 0 15173
mp 255 15174 366
subst 14518 0 1 366 14527
mp 1962 15175 15176
intro 15177
mp 175 15171 15178
intro 15179
gen 15180
mp 257 15170 15181
intro 15182
+ 14342 231
+ 14316 119
+ 15184 15185
= 15186 0
* 232 0
+ 15188 234
* 6112 8
+ 15190 3178
= 15191 0
+ 73 234
+ 140 3178
+ 140 0
= 15194 15195
refl 15193
law 15197
subst 15196 234 8 366 15198
+ 67 3178
= 15191 15200
refl 15189
law 15202
subst 15201 232 20 366 15203
subst 15192 15193 241 15199 15204
* 0 230
+ 104 119
+ 15206 15207
+ 14804 15208
= 0 15191
+ 14804 15206
+ 15211 15207
* 8 230
* 8 400
+ 15213 15214
+ 15215 0
+ 15214 0
+ 15213 15217
= 15216 15218
* 20 400
+ 15220 8
+ 15221 0
+ 15220 11
= 15222 15223
all 15224
spec 26 14804 366
spec 15225 15206 15226
spec 15219 15207 15227
+ 15211 234
+ 15215 3178
= 15230 15216
= 4553 8786
spec 18 119 366
spec 15232 104 15233
refl 15229
law 15235
subst 15231 234 15207 15234 15236
+ 0 3178
= 15191 15238
= 15190 0
+ 231 230
* 15241 0
+ 230 400
* 15243 8
= 15244 0
+ 238 236
+ 14316 14342
= 15247 0
+ 14804 236
+ 15213 14342
+ 15213 0
= 15250 15251
* 400 0
* 0 400
= 15253 15254
spec 69 230 366
spec 15255 0 15256
refl 15249
law 15258
subst 15252 236 15206 15257 15259
+ 0 14342
= 15247 15261
= 236 15206
spec 69 231 366
spec 15263 0 15264
refl 15246
law 15266
subst 15262 238 14804 15265 15267
subst 15248 15249 15211 15260 15268
* 15243 0
+ 236 15253
= 15270 15271
* 8637 0
+ 15253 62
= 15273 15274
all 15275
spec 83 231 366
spec 15276 230 15277
spec 15272 0 15278
subst 15245 15246 15211 15269 15279
= 15190 67
+ 0 400
= 3076 15282
spec 18 230 366
spec 15283 231 15284
refl 15188
law 15286
subst 15281 232 15241 15285 15287
subst 15240 15242 15211 15280 15288
subst 15239 15188 15211 15289 15203
subst 15192 15229 15212 15237 15290
subst 15192 15212 15209 15228 15291
subst 15210 15189 15209 15292 15203
+ 15206 119
+ 14804 104
+ 15294 15295
+ 15214 231
+ 15213 119
+ 15297 15298
= 15299 0
+ 14804 15207
+ 15206 15301
+ 15214 15251
= 15303 15218
* 20 453
+ 15305 11
+ 15305 0
+ 8 15307
= 15306 15308
all 15309
spec 37 15206 366
spec 15310 14804 15311
spec 15304 15207 15312
+ 119 15295
+ 15206 15314
+ 231 15298
+ 15214 15316
= 15317 15217
= 15316 0
+ 14804 234
+ 15213 3178
= 15321 15251
refl 15320
law 15323
subst 15322 234 15207 15234 15324
+ 231 15251
+ 15213 4553
= 15326 15327
+ 230 11
+ 8 372
= 15329 15330
all 15331
spec 37 119 366
spec 15332 14804 15333
spec 15328 104 15334
subst 15319 15320 15301 15325 15335
refl 15315
law 15337
subst 15318 15314 15301 15336 15338
+ 15297 0
+ 15214 4553
= 15340 15341
+ 15305 8
+ 15343 0
= 15344 15306
all 15345
spec 26 15206 366
spec 15346 119 15347
spec 15342 15295 15348
subst 15300 15315 15302 15339 15349
subst 15300 15302 15209 15313 15350
+ 15294 239
+ 15297 15185
= 15353 15340
= 15185 14733
refl 239
law 15356
subst 15355 238 14804 15265 15357
refl 15352
law 15359
subst 15354 239 15295 15358 15360
+ 0 15185
= 15186 15362
= 15184 8786
refl 237
law 15365
subst 15364 236 15206 15257 15366
refl 240
law 15368
subst 15363 237 15294 15367 15369
subst 15187 15352 15296 15361 15370
subst 15187 15296 15209 15351 15371
subst 15187 15209 15189 15293 15372
subst 15187 15189 241 15205 15373
intro 15374
intro 15375
gen 15376
gen 15377
gen 15378
gen 15379
gen 15380
gen 15381
gen 15382
mp 251 15183 15383
intro 15384
+ 480 8
= 0 15386
= 15386 0
spec 6 0 366
= 15386 16
refl 224
law 15391
subst 15390 223 1 1332 15392
subst 15388 5 0 15389 15393
subst 15387 224 0 15394 15392
subst 211 0 224 15395 366
intro 15396
gen 15397
gen 15398
gen 15399
mp 229 15385 15400
intro 15401
= 9 0
spec 18 0 366
spec 17 54 15404
+ 8 54
= 0 15406
= 15406 0
s 2
s 1278
= 15410 176
refl 15409
law 15412
subst 15411 2 0 9713 15413
addS 0 1
law 15415
subst 15408 15409 176 15414 15416
refl 8208
law 15418
subst 15407 8208 176 15417 15419
subst 15403 8208 220 15405 15420
gen 15421
mp 222 15402 15422
intro 15423
+ 8 20
+ 20 104
= 15426 28
refl 15425
law 15428
subst 15427 20 0 366 15429
+ 0 104
= 234 15431
subst 15432 104 8 366 7478
subst 4118 15425 11 15430 15433
intro 15434
intro 15435
gen 15436
gen 15437
gen 15438
gen 15439
mp 219 15424 15440
intro 15441
mp 169 366 15156
intro 15443
dne 15444
intro 15445
gen 15446
gen 15447
mp 209 15442 15448
intro 15449
imp 14518 86
spec 193 0 366
spec 192 8 15452
imp 113 86
imp 15454 388
spec 189 8 366
spec 15455 0 15456
mp 183 15457 366
mp 187 15453 15458
spec 6316 0 6317
subst 14518 0 8 366 14527
mp 96 15460 15461
mp 100 366 15462
intro 15463
mp 15451 15459 15464
intro 15465
gen 15466
gen 15467
mp 205 15450 15468
intro 15469
= 152 20
imp 15471 86
all 15472
imp 15473 86
spec 164 8 366
= 281 20
imp 15476 86
all 15477
imp 15478 86
imp 100 2434
imp 15479 15480
= 259 20
imp 15482 86
all 15483
imp 15484 86
imp 100 14565
imp 15485 15486
all 15487
spec 117 9 366
spec 15488 0 15489
spec 15481 8 15490
imp 302 2434
imp 113 15492
spec 193 8 366
spec 15493 0 15494
mp 100 15495 366
mp 170 15496 366
mp 169 15491 15497
mp 187 15498 366
mp 15474 15475 15499
intro 15500
dne 15501
intro 15502
intro 15503
gen 15504
gen 15505
mp 198 15470 15506
intro 15507
mp 175 15171 366
= 259 104
imp 15510 86
all 15511
imp 15512 86
spec 15511 0 366
+ 258 8
= 15515 0
= 0 125
refl 127
law 15518
subst 15517 127 20 366 15519
refl 20
law 15521
subst 337 20 127 15520 15522
= 15515 120
subst 7487 8 176 366 7489
+ 54 15431
+ 104 176
+ 119 9
= 0 15528
= 15528 0
+ 104 220
+ 119 933
= 15532 0
+ 54 105
+ 119 8
+ 54 15535
= 15536 220
= 120 14733
spec 18 104 366
spec 15538 0 15539
refl 15534
law 15541
subst 15537 105 15431 15540 15542
+ 119 220
+ 54 120
= 15544 15545
+ 231 11
+ 8 4553
= 15547 15548
all 15549
spec 37 104 366
spec 15550 54 15551
spec 15546 0 15552
subst 15533 15534 15526 15543 15553
= 15528 120
refl 15527
law 15556
subst 15555 176 220 15421 15557
subst 15530 15531 15526 15554 15558
subst 15529 15527 15526 15559 15557
+ 865 0
+ 9540 8
= 15562 0
+ 9540 0
= 15564 15545
spec 8807 104 8808
spec 15565 0 15566
subst 15563 15534 15526 15543 15567
= 15515 16
= 258 0
+ 104 54
spec 15538 54 15539
= 0 12400
= 12400 0
s 4425
s 4548
= 15576 176
refl 15575
law 15578
subst 15577 4425 104 4427 15579
addS 104 1
law 15581
subst 15574 15575 280 15580 15582
refl 15571
law 15584
subst 15573 15571 280 15583 15585
subst 15570 15571 865 15572 15586
refl 281
law 15588
subst 15569 280 865 15587 15589
subst 15516 15561 15526 15568 15590
subst 15516 15526 15527 15560 15591
subst 15524 176 8 15525 15592
subst 15516 127 20 15523 15593
mp 15476 15514 15594
intro 15595
mp 15513 366 15596
intro 15597
gen 15598
mp 179 15509 15599
intro 15600
dne 15601
mp 15479 366 15602
intro 15603
= 104 105
= 0 4425
refl 4485
law 15607
subst 15606 4485 20 4487 15608
subst 15605 1 0 15176 15609
subst 1188 28 8 366 15610
mp 40 366 15611
intro 15612
dne 15613
mp 15479 366 15614
intro 15615
mp 175 15604 15616
intro 15617
dne 15618
mp 15479 366 15619
intro 15620
gen 15621
mp 99 366 15622
intro 15623
dne 15624
intro 15625
intro 15626
gen 15627
gen 15628
mp 194 15508 15629
intro 15630
= 11 151
imp 15632 86
all 15633
imp 15634 86
imp 206 15635
all 15636
imp 189 15637
all 15638
imp 94 86
imp 15640 3131
all 15641
ind 189
spec 94 0 366
mp 94 366 15644
intro 15645
dne 15646
intro 15647
gen 15648
mp 15642 15643 15649
= 28 280
imp 15651 86
all 15652
imp 15653 86
= 11 258
imp 15655 86
all 15656
imp 15657 86
spec 158 0 366
spec 157 20 15659
= 120 8
imp 15661 86
all 15662
imp 15663 86
imp 15664 86
imp 15665 14627
spec 15666 0 366
imp 15664 14593
spec 158 20 366
spec 15668 0 15669
mp 113 15670 366
subst 14565 176 8 15525 15671
mp 15479 366 15672
intro 15673
mp 15454 15667 15674
mp 388 15660 15675
subst 15658 176 8 15525 15676
mp 15654 366 15677
intro 15678
gen 15679
mp 179 15509 15680
intro 15681
dne 15682
mp 15635 366 15683
intro 15684
= 11 280
imp 15686 86
all 15687
imp 15688 86
spec 94 9 366
subst 15689 1 0 15176 15690
mp 15635 366 15691
intro 15692
mp 175 15685 15693
intro 15694
dne 15695
intro 15696
gen 15697
intro 15698
gen 15699
mp 15639 15650 15700
mp 190 15631 15701
intro 15702
= 176 1
imp 15704 86
= 9 176
imp 15706 86
all 15707
imp 15708 86
imp 15705 15709
imp 181 15710
all 15711
imp 2353 86
= 1 176
imp 15714 86
all 15715
imp 15716 86
imp 15713 15717
ind 181
mp 2353 366 2359
intro 15720
dne 15721
intro 15722
mp 15718 15719 15723
= 176 176
spec 15707 0 366
refl 176
law 15727
mp 15725 15726 15728
intro 15729
intro 15730
intro 15731
gen 15732
mp 15712 15724 15733
mp 182 15703 15734
intro 15735
mp 169 15491 366
spec 102 0 366
spec 101 8 15738
subst 7487 8 0 366 7489
mp 14518 15739 15740
mp 187 15737 15741
mp 15474 15475 15742
intro 15743
intro 15744
gen 15745
gen 15746
mp 173 15736 15747
intro 15748
nz 0
law 15750
+ 8 176
= 15752 1278
+ 0 9
= 15754 2
= 9 1
imp 15755 15756
+ 0 151
= 15758 16
= 151 8
imp 15759 15760
all 15761
spec 49 176 366
spec 15762 1 15763
spec 15757 8 15764
+ 20 9
= 15766 0
+ 151 8
= 15768 0
= 0 4485
refl 1278
law 15771
subst 15770 1278 8 1280 15772
subst 15769 8 1278 15773 366
+ 54 16
= 0 15768
+ 934 8
= 15777 0
+ 54 21
= 15779 220
= 28 45
spec 18 8 366
spec 15781 0 15782
refl 8805
law 15784
subst 15780 11 16 15783 15785
+ 54 28
= 6272 15787
spec 8807 8 8808
spec 15788 0 15789
subst 15778 8805 15775 15786 15790
= 15768 16
spec 15781 54 15782
+ 20 54
= 0 15794
= 15794 0
s 4485
= 15797 176
refl 15410
law 15799
subst 15798 1278 8 1280 15800
addS 8 1
law 15802
subst 15796 15410 9 15801 15803
refl 15406
law 15805
subst 15795 15406 9 15804 15806
subst 932 15406 933 15793 15807
refl 10
law 15809
subst 15792 9 933 15808 15810
subst 15769 8804 15775 15791 15811
subst 15776 10 15775 15812 15810
+ 8 220
+ 20 933
= 15815 0
+ 20 220
= 15817 15787
+ 104 11
+ 8 105
= 15819 15820
all 15821
spec 37 8 366
spec 15822 54 15823
spec 15818 0 15824
subst 15816 8805 15775 15786 15825
= 15766 28
refl 15752
law 15828
subst 15827 176 220 15421 15829
subst 15767 15814 15775 15826 15830
subst 15767 15775 10 15813 15831
subst 15767 10 1278 15774 15832
mp 15753 15765 15833
mp 15704 15751 15834
mp 86 366 15835
intro 15836
gen 15837
mp 162 366 15838
intro 15839
dne 15840
intro 15841
gen 15842
mp 165 15749 15843
intro 15844
spec 14616 0 366
+ 280 8
= 15847 176
= 0 127
refl 28
law 15850
subst 15849 28 8 366 15851
subst 7487 8 28 15852 7489
= 15847 0
+ 54 45
s 28
s 127
= 0 15857
= 15857 0
+ 45 54
+ 8 104
+ 15861 54
= 15862 0
+ 0 934
= 15814 8805
spec 37 0 366
spec 36 54 15866
spec 15865 20 15867
+ 0 15794
+ 8 15571
= 15870 11
= 105 15431
spec 18 20 366
spec 15872 54 15873
refl 15869
law 15875
subst 15871 15794 934 15874 15876
+ 15861 0
= 15878 15820
spec 26 0 366
spec 25 20 15880
spec 15879 54 15881
subst 15863 15869 15864 15877 15882
subst 15863 15864 15855 15868 15883
s 45
= 0 15862
+ 45 1
s 15887
+ 15861 1
s 15889
= 15890 176
add0 45
law 15892
refl 15888
law 15894
subst 15891 15887 45 15893 15895
addS 45 1
law 15897
subst 15863 15888 15885 15896 15898
refl 15860
law 15900
subst 15886 15860 15885 15899 15901
= 15857 176
spec 15872 0 15873
refl 15856
law 15905
subst 15903 28 45 15904 15906
subst 15859 15885 15860 15902 15907
subst 15859 15860 15855 15884 15908
subst 15858 15856 15855 15909 15906
+ 865 8
= 15911 0
+ 54 127
= 15913 220
refl 15787
law 15915
subst 15914 28 45 15904 15916
= 15561 15534
spec 8807 20 8808
spec 15918 0 15919
subst 15912 15787 15855 15917 15920
= 15847 16
= 0 15571
= 15571 0
= 15575 176
refl 15797
law 15926
subst 15925 4485 20 4487 15927
addS 20 1
law 15929
subst 15924 15797 151 15928 15930
refl 15794
law 15932
subst 15923 15794 151 15931 15933
subst 2744 15794 934 15874 15934
refl 152
law 15936
subst 15922 151 934 15935 15937
subst 15854 6272 15855 15921 15938
subst 15854 15855 15856 15910 15939
subst 15848 28 8 15853 15940
mp 153 15846 15941
intro 15942
mp 14618 366 15943
intro 15944
gen 15945
mp 99 366 15946
intro 15947
dne 15948
intro 15949
gen 15950
gen 15951
mp 159 15845 15952
intro 15953
* 231 104
+ 15955 0
= 15956 138
imp 15957 86
all 15958
imp 15959 86
* 230 119
+ 15961 0
= 15962 15955
imp 15963 86
all 15964
imp 15965 86
* 8 104
+ 15967 14262
+ 15955 15968
= 15969 138
spec 15964 15968 366
* 20 119
+ 15972 67
+ 15961 15973
= 15974 14775
= 0 4400
refl 6265
law 15977
subst 15976 6265 119 366 15978
subst 14744 119 6265 15979 14746
* 4400 8
+ 15972 15981
+ 15961 15982
* 4400 0
= 15983 15984
= 0 15535
refl 105
law 15987
subst 15986 105 20 366 15988
subst 337 20 105 15989 15522
= 15983 0
* 104 231
+ 15967 15992
+ 14804 15993
+ 67 15994
* 6265 105
* 4400 15535
= 0 15997
= 15997 0
+ 8 231
* 16000 15431
+ 20 230
+ 8 119
* 16002 16003
= 16004 0
+ 67 15967
+ 14804 15992
+ 16006 16007
* 8 20
+ 16009 15972
* 119 230
+ 15213 16011
+ 16010 16012
= 16013 0
+ 15967 16007
+ 67 16015
+ 15972 16012
+ 16009 16017
+ 16009 0
= 16018 16019
+ 15972 15251
+ 15972 0
+ 15213 16022
= 16021 16023
+ 15992 11
+ 15992 0
+ 8 16026
= 16025 16027
all 16028
spec 37 15967 366
spec 16029 14804 16030
spec 16024 15992 16031
refl 16016
law 16033
subst 16020 16015 15994 16032 16034
+ 16010 0
+ 16009 16022
= 16036 16037
* 20 104
+ 16039 8
+ 16040 0
+ 16039 11
= 16041 16042
all 16043
spec 26 67 366
spec 16044 15967 16045
spec 16038 16007 16046
subst 16014 16016 15995 16035 16047
* 8 15431
* 231 15431
+ 16049 16050
* 20 16003
* 230 16003
+ 16052 16053
= 16054 0
+ 16006 16050
+ 16010 16053
= 16057 16036
= 16053 0
+ 238 15955
+ 14316 15961
= 16061 0
+ 14804 15955
+ 15213 15961
= 16064 15251
spec 15263 104 15264
refl 16063
law 16067
subst 16065 15955 15992 16066 16068
+ 0 15961
= 16061 16070
refl 16060
law 16072
subst 16071 238 14804 15265 16073
subst 16062 16063 16007 16069 16074
* 230 11
+ 14316 236
= 16076 16077
* 400 11
+ 14342 15253
= 16079 16080
all 16081
spec 77 231 366
spec 16082 0 16083
spec 16078 104 16084
subst 16059 16060 16007 16075 16085
refl 16056
law 16087
subst 16058 16050 16007 16086 16088
+ 0 16053
= 16054 16090
= 16052 0
+ 62 15967
+ 72 15972
+ 0 15972
= 16094 16095
* 0 20
= 73 16097
spec 69 8 366
spec 16098 0 16099
refl 16093
law 16101
subst 16096 62 67 16100 16102
* 104 11
+ 140 324
= 16104 16105
all 16106
spec 77 8 366
spec 16107 0 16108
spec 75 104 16109
subst 16092 16093 16006 16103 16110
refl 16051
law 16112
subst 16091 16049 16006 16111 16113
subst 16055 16056 16008 16089 16114
* 16002 0
+ 73 236
= 16116 16117
* 127 0
+ 324 62
= 16119 16120
all 16121
spec 83 8 366
spec 16122 231 16123
spec 16118 15431 16124
subst 16005 16051 16008 16115 16125
subst 16005 16008 15995 16048 16126
* 16000 105
* 16002 15535
= 16129 16116
refl 16128
law 16131
subst 16130 105 15431 15540 16132
* 0 15535
= 15997 16134
spec 7686 8 7687
refl 15996
law 16137
subst 16135 6265 16000 16136 16138
subst 15999 16128 16001 16133 16139
subst 15999 16001 15995 16127 16140
subst 15998 15996 15995 16141 16138
+ 14804 15967
+ 67 16143
+ 15992 16144
+ 15213 15972
+ 16009 16146
+ 16011 16147
= 16148 0
+ 15992 16143
+ 67 16150
+ 16011 16146
+ 16009 16152
= 16153 16019
= 16152 0
+ 15992 15967
+ 14804 16156
+ 16011 15972
+ 15213 16158
= 16159 15251
+ 16011 0
+ 0 16011
= 16161 16162
spec 18 15992 366
spec 16163 15967 16164
refl 16157
law 16166
subst 16160 16156 15993 16165 16167
+ 16011 15251
+ 15213 16161
= 16169 16170
* 231 400
+ 16172 11
+ 16172 0
+ 8 16174
= 16173 16175
all 16176
spec 37 15992 366
spec 16177 14804 16178
spec 16171 15967 16179
subst 16155 16157 15994 16168 16180
refl 16151
law 16182
subst 16154 16150 15994 16181 16183
+ 16011 16019
+ 16009 16161
= 16185 16186
spec 16177 67 16178
spec 16187 16143 16188
subst 16149 16151 15995 16184 16189
* 6265 0
+ 15967 16191
+ 15992 16192
+ 16011 15982
= 16194 16161
= 15982 0
+ 67 14804
+ 15967 16197
+ 16009 15213
+ 15972 16199
= 16200 0
+ 15967 14804
+ 67 16202
+ 15972 15213
+ 16009 16204
= 16205 16019
= 16022 16095
spec 18 15967 366
spec 16207 14804 16208
refl 16203
law 16210
subst 16206 16202 16143 16209 16211
+ 15972 16019
= 16213 16037
spec 16029 67 16030
spec 16214 14804 16215
subst 16201 16203 16144 16212 16216
= 15982 16022
= 15981 0
* 16000 0
* 16002 8
= 16221 0
+ 62 238
+ 72 14316
= 16224 0
+ 67 238
+ 16009 14316
= 16227 16019
refl 16226
law 16229
subst 16228 238 14804 15265 16230
+ 0 14316
= 16224 16232
refl 16223
law 16234
subst 16233 62 67 16100 16235
subst 16225 16226 16197 16231 16236
spec 16118 0 16124
subst 16222 16223 16197 16237 16238
= 15981 67
refl 16191
law 16241
subst 16240 6265 16000 16136 16242
subst 16219 16220 16197 16239 16243
refl 16192
law 16245
subst 16218 16191 16197 16244 16246
subst 16196 16198 16144 16217 16247
refl 16193
law 16249
subst 16195 16192 16144 16248 16250
+ 0 15982
= 15983 16252
+ 15955 16192
refl 16254
law 16255
subst 16253 15955 15992 16066 16256
subst 15991 16193 16145 16251 16257
subst 15991 16145 15995 16190 16258
subst 15991 15995 15996 16142 16259
subst 15985 105 20 15990 16260
subst 15975 6265 119 15980 16261
mp 15970 15971 16262
intro 16263
mp 15966 366 16264
intro 16265
gen 16266
mp 108 366 16267
intro 16268
dne 16269
mp 15960 366 16270
intro 16271
gen 16272
mp 123 366 16273
intro 16274
dne 16275
intro 16276
intro 16277
gen 16278
gen 16279
gen 16280
gen 16281
mp 150 15954 16282
intro 16283
+ 231 104
+ 16285 0
= 16286 125
imp 16287 86
all 16288
imp 16289 86
+ 230 119
+ 16291 0
= 16292 16285
imp 16293 86
all 16294
imp 16295 86
+ 16285 11
= 16297 125
spec 16294 11 366
+ 16291 21
= 16300 15431
= 16300 7437
= 16300 0
+ 8 3144
+ 0 16304
+ 6265 105
+ 4400 15535
= 0 16307
= 16307 0
+ 16000 15431
+ 16002 16003
= 16311 0
+ 8 7676
spec 15822 0 15823
spec 35 3144 16314
+ 231 15431
+ 8 16316
+ 230 16003
+ 20 16318
= 16319 28
= 16318 0
+ 0 16285
+ 8 16291
= 16323 11
spec 7686 104 7687
refl 16322
law 16326
subst 16324 16285 3144 16325 16327
+ 400 11
+ 8 3076
= 16329 16330
all 16331
spec 37 231 366
spec 16332 0 16333
spec 15331 104 16334
subst 16321 16322 7676 16328 16335
refl 16317
law 16337
subst 16320 16316 7676 16336 16338
+ 16002 0
+ 20 372
= 16340 16341
+ 127 0
= 16343 15819
all 16344
spec 26 8 366
spec 16345 231 16346
spec 16342 15431 16347
subst 16312 16317 16313 16339 16348
subst 16312 16313 16305 16315 16349
+ 16000 105
+ 16002 15535
= 16352 16340
refl 16351
law 16354
subst 16353 105 15431 15540 16355
+ 0 15535
= 16307 16357
refl 16306
law 16359
subst 16358 6265 16000 16136 16360
subst 16309 16351 16310 16356 16361
subst 16309 16310 16305 16350 16362
subst 16308 16306 16305 16363 16360
+ 3144 16
+ 3173 15425
= 16366 0
+ 0 16000
+ 104 16368
+ 8 16002
+ 119 16370
= 16371 0
+ 104 16000
+ 0 16373
+ 119 16002
+ 8 16375
= 16376 11
+ 119 28
+ 20 120
= 16378 16379
spec 15550 8 15551
spec 16380 231 16381
refl 16374
law 16383
subst 16377 16373 16304 16382 16384
+ 119 11
+ 8 120
= 16386 16387
spec 15550 0 15551
spec 16388 16000 16389
subst 16372 16374 16305 16385 16390
+ 231 16
+ 104 16392
+ 230 15425
+ 119 16394
= 16395 120
= 16394 0
+ 0 6265
+ 8 4400
= 16399 11
refl 16398
law 16401
subst 16400 6265 16000 16136 16402
spec 15331 8 16334
subst 16397 16398 16368 16403 16404
refl 16393
law 16406
subst 16396 16392 16368 16405 16407
+ 119 372
= 7370 16409
+ 6265 0
= 16411 15547
all 16412
spec 26 104 366
spec 16413 231 16414
spec 16410 16 16415
subst 16367 16393 16369 16408 16416
subst 16367 16369 16305 16391 16417
+ 3144 11
+ 3173 21
= 16420 7370
refl 16419
law 16422
subst 16421 11 16 15783 16423
+ 0 21
= 16300 16425
refl 16297
law 16427
subst 16426 16285 3144 16325 16428
subst 16303 16419 16365 16424 16429
subst 16303 16365 16305 16418 16430
subst 16303 16305 16306 16364 16431
subst 16302 105 20 15990 16432
subst 16301 6265 119 15980 16433
mp 16298 16299 16434
intro 16435
mp 16296 366 16436
intro 16437
gen 16438
mp 108 366 16439
intro 16440
dne 16441
mp 16290 366 16442
intro 16443
gen 16444
mp 123 366 16445
intro 16446
dne 16447
intro 16448
intro 16449
gen 16450
gen 16451
gen 16452
gen 16453
mp 137 16284 16454
intro 16455
= 120 20
imp 16457 86
all 16458
imp 16459 86
= 16386 20
spec 14611 11 366
+ 231 21
= 16463 0
= 16463 16
= 0 6052
refl 15535
law 16467
subst 16466 15535 104 366 16468
subst 6297 104 15535 16469 6299
+ 0 16003
+ 15535 0
+ 6052 8
= 0 16473
= 16473 0
+ 16003 0
+ 20 231
+ 16477 8
= 16478 0
+ 8 14733
spec 35 119 16314
+ 20 6265
= 16482 28
spec 15232 0 15233
refl 16387
law 16485
subst 16483 120 14733 16484 16486
+ 16477 0
+ 20 4553
= 16488 16489
spec 16345 119 16346
spec 16490 0 16491
subst 16479 16387 16480 16487 16492
subst 16479 16480 16471 16481 16493
= 16473 16
spec 15232 8 15233
refl 16472
law 16497
subst 16495 15535 16003 16496 16498
subst 16475 16476 16471 16494 16499
subst 16474 16472 16471 16500 16498
+ 119 16
+ 231 15425
= 16503 0
+ 8 6052
= 16505 11
refl 16357
law 16507
subst 16506 15535 16003 16496 16508
spec 15332 0 15333
spec 15549 8 16510
subst 16504 16357 16471 16509 16511
= 16463 4553
refl 16386
law 16514
subst 16513 11 16 15783 16515
subst 16464 16502 16471 16512 16516
subst 16464 16471 16472 16501 16517
subst 16465 15535 104 16470 16518
subst 16464 105 20 15990 16519
mp 16461 16462 16520
intro 16521
mp 14613 366 16522
intro 16523
gen 16524
mp 108 366 16525
intro 16526
dne 16527
mp 16460 366 16528
intro 16529
gen 16530
mp 108 366 16531
intro 16532
dne 16533
intro 16534
intro 16535
gen 16536
gen 16537
gen 16538
mp 118 16456 16539
intro 16540
= 1278 0
spec 98 1 366
= 4485 0
subst 16544 8 0 366 1280
mp 16542 16543 16545
intro 16546
intro 16547
gen 16548
gen 16549
mp 103 16541 16550
intro 16551
spec 92 0 366
mp 6 16553 15389
intro 16554
gen 16555
mp 95 16552 16556
intro 16557
spec 87 1 366
mp 3 16559 9713
intro 16560
gen 16561
mp 90 16558 16562
intro 16563
* 212 8
= 16565 0
* 0 21
* 8 212
= 16568 0
+ 16097 67
+ 15967 16009
= 16571 0
+ 73 67
+ 140 16009
= 16574 15195
spec 69 0 366
spec 68 8 16576
refl 16573
law 16578
subst 16575 67 62 16577 16579
+ 0 16009
= 16571 16581
spec 68 20 16576
refl 16570
law 16584
subst 16582 16097 73 16583 16585
subst 16572 16573 80 16580 16586
* 8 105
+ 15967 62
= 16588 16589
spec 77 0 366
spec 76 20 16591
spec 16590 8 16592
subst 16569 16570 80 16587 16593
* 212 0
* 0 212
= 16595 16596
spec 69 21 366
spec 16597 0 16598
subst 16566 16567 80 16594 16599
gen 16600
gen 16601
gen 16602
mp 84 16564 16603
intro 16604
* 20 15752
* 20 176
+ 72 16607
= 16606 16608
imp 75 16609
all 16610
* 8 2
* 8 1
+ 62 16613
= 16612 16614
ind 75
* 20 1278
= 16617 0
= 72 0
+ 62 1
+ 72 1
+ 72 0
= 16621 16622
* 20 1
= 0 16624
mul0 8
law 16626
refl 16613
law 16628
subst 16625 16613 1 16627 16629
refl 16620
law 16631
subst 16623 1 16613 16630 16632
= 0 16621
add0 62
law 16635
subst 16634 16620 62 16636 16632
subst 16619 16620 16614 16633 16637
= 16617 73
refl 16612
law 16640
subst 16639 2 0 9713 16641
subst 16618 62 16614 16638 16642
mp 16615 16616 16643
* 104 15766
= 16645 0
* 20 12
s 21
* 104 16648
= 16649 0
+ 71 20
* 104 21
+ 16652 104
= 16653 0
+ 74 20
* 104 20
+ 16656 140
+ 16657 104
= 16658 0
+ 73 20
+ 72 16660
+ 140 104
+ 16656 16662
+ 16656 0
= 16663 16664
* 104 9
= 0 16666
mulS 20 0
law 16668
refl 16607
law 16670
subst 16667 16607 16660 16669 16671
refl 16661
law 16673
subst 16665 16660 16607 16672 16674
+ 16657 0
+ 16656 15195
= 16676 16677
+ 286 8
+ 16679 0
+ 286 11
= 16680 16681
all 16682
spec 26 72 366
spec 16683 73 16684
spec 16678 20 16685
subst 16659 16661 16608 16675 16686
= 16653 15431
refl 16651
law 16689
subst 16688 71 74 366 16690
subst 16654 16655 16608 16687 16691
mulS 20 11
law 16693
subst 16650 16651 16608 16692 16694
= 16645 324
addS 8 0
law 16697
refl 16606
law 16699
subst 16696 15752 12 16698 16700
subst 16646 16647 16608 16695 16701
intro 16702
gen 16703
mp 16611 16644 16704
gen 16705
gen 16706
mp 78 16605 16707
intro 16708
* 8 176
* 176 8
= 16710 16711
imp 68 16712
all 16713
= 7682 51
ind 68
= 16613 0
= 0 499
refl 51
law 16719
subst 16718 51 1 1354 16720
mul0 0
law 16722
subst 16717 1 51 16721 16723
mp 16715 16716 16724
* 20 9
= 16726 0
+ 62 8
+ 72 20
= 16729 0
+ 67 8
* 9 20
= 0 16732
spec 65 0 366
spec 64 8 16734
refl 16711
law 16736
subst 16733 16711 16731 16735 16737
= 16729 45
refl 16728
law 16740
subst 16739 62 67 366 16741
subst 16730 16731 16711 16738 16742
mulS 8 0
law 16744
subst 16727 16728 16711 16743 16745
intro 16746
gen 16747
mp 16714 16725 16748
gen 16749
mp 70 16709 16750
intro 16751
* 9 176
+ 16710 176
= 16753 16754
imp 64 16755
all 16756
* 176 1
+ 7682 1
= 16758 16759
ind 64
* 9 1
= 16762 0
+ 16613 1
= 0 16764
add0 7682
law 16766
refl 16759
law 16768
subst 16765 16759 7682 16767 16769
= 0 16613
refl 7682
law 16772
subst 16771 7682 1 16723 16773
subst 1962 7682 16759 16770 16774
mul0 176
law 16776
subst 16763 1 16759 16775 16777
mp 16760 16761 16778
* 151 9
= 16780 0
+ 61 9
+ 14635 151
= 16783 0
+ 63 9
+ 72 8
+ 16786 151
= 16787 0
+ 63 8
s 16789
+ 16786 20
s 16791
= 16792 0
+ 16728 0
s 16794
+ 16729 8
s 16796
= 16797 0
+ 16728 176
+ 16729 9
= 16800 15754
= 0 16726
refl 16710
law 16803
subst 16802 16710 16728 16745 16804
refl 16799
law 16806
subst 16801 16728 16710 16805 16807
= 0 16800
addS 16728 0
law 16810
subst 16809 16799 16795 16811 16807
subst 16798 16799 16754 16808 16812
= 16792 176
+ 16786 0
+ 16622 8
= 16815 16816
+ 16656 8
+ 16818 0
+ 16664 8
= 16819 16820
all 16821
spec 32 62 366
spec 16822 0 16823
spec 16817 8 16824
refl 16790
law 16826
subst 16814 16789 16794 16825 16827
subst 16793 16795 16754 16813 16828
addS 63 8
law 16830
subst 16788 16790 16754 16829 16831
= 16783 15758
refl 16782
law 16834
subst 16833 61 63 366 16835
subst 16784 16785 16754 16832 16836
mulS 9 0
law 16838
subst 16781 16782 16754 16837 16839
intro 16840
gen 16841
mp 16757 16779 16842
gen 16843
mp 66 16752 16844
intro 16845
* 54 176
= 16847 176
imp 59 16848
all 16849
* 54 1
= 16851 1
ind 59
mul0 54
law 16854
mp 16852 16853 16855
* 54 9
= 16857 0
+ 479 54
= 16859 0
s 1553
+ 479 1
s 16862
= 16863 0
s 58
s 479
= 16866 176
refl 16865
law 16868
subst 16867 58 0 366 16869
= 16863 176
add0 58
law 16872
refl 16861
law 16874
subst 16871 1553 58 16873 16875
subst 16864 16865 176 16870 16876
addS 58 1
law 16878
subst 16860 16861 176 16877 16879
mulS 54 0
law 16881
subst 16858 848 176 16880 16882
intro 16883
gen 16884
mp 16850 16856 16885
mp 60 16846 16886
intro 16887
* 8 54
= 16889 0
+ 7682 0
+ 16613 8
= 16892 0
= 16892 16
refl 16891
law 16895
subst 16894 7682 1 16723 16896
subst 16893 5 0 15389 16897
mulS 0 1
law 16899
subst 16890 16891 0 16898 16900
gen 16901
mp 57 16888 16902
intro 16903
* 1 176
= 16905 1
imp 52 16906
all 16907
* 1 1
= 16909 1
ind 52
mul0 1
law 16912
mp 16910 16911 16913
* 1 9
= 16915 0
+ 499 1
= 16917 0
add0 51
law 16919
subst 16918 51 1 366 16920
mulS 1 0
law 16922
subst 16916 1145 1 16921 16923
intro 16924
gen 16925
mp 16908 16914 16926
mp 53 16904 16927
intro 16928
= 105 28
imp 16930 14271
= 120 11
imp 16932 6047
all 16933
spec 43 20 366
spec 16934 8 16935
spec 16931 0 16936
= 127 0
= 15861 0
spec 17 8 15404
subst 16939 16 11 16940 366
subst 16938 45 11 16941 15904
mp 39 16937 16942
intro 16943
gen 16944
gen 16945
gen 16946
mp 50 16929 16947
intro 16948
+ 20 176
= 16950 15752
imp 16951 40
imp 41 16952
all 16953
= 1278 2
imp 16955 96
ind 41
subst 16544 2 0 9713 366
subst 211 1278 0 16958 15773
intro 16959
mp 16956 16957 16960
= 15856 12
inj 28 11
law 16963
+ 104 9
= 16965 0
subst 16966 15752 12 16698 366
= 0 16965
addS 20 0
law 16969
refl 16950
law 16971
subst 16968 16950 15856 16970 16972
subst 15859 16950 12 16967 16973
mp 16962 16964 16974
mp 39 366 16975
intro 16976
intro 16977
gen 16978
mp 16954 16961 16979
gen 16980
gen 16981
mp 44 16949 16982
intro 16983
+ 104 21
= 16985 0
+ 212 8
= 16987 0
+ 15425 0
+ 15426 0
+ 20 105
= 16990 16991
spec 16345 20 16346
spec 16992 0 16993
= 16987 16
spec 15872 8 15873
refl 22
law 16997
subst 16995 21 15425 16996 16998
subst 16988 16989 34 16994 16999
= 0 16987
+ 212 0
+ 104 28
= 17002 17003
= 16472 16386
all 17005
spec 26 20 366
spec 17006 8 17007
spec 17004 0 17008
subst 17001 22 23 17009 16998
subst 16986 22 34 17000 17010
gen 17011
gen 17012
gen 17013
mp 38 16984 17014
intro 17015
+ 20 16
+ 127 20
= 0 17018
spec 17006 0 17007
spec 16344 8 17020
refl 29
law 17022
subst 17019 29 17017 17021 17023
= 16985 105
refl 23
law 17026
subst 17025 11 16 15783 17027
subst 16986 17017 29 17024 17028
subst 16988 23 29 17029 17009
gen 17030
gen 17031
gen 17032
mp 33 17016 17033
intro 17034
+ 21 176
+ 20 15752
= 17036 17037
imp 24 17038
all 17039
+ 11 1
+ 8 2
= 17041 17042
ind 24
+ 21 1
= 17045 0
= 21 28
= 0 1278
refl 2
law 17049
subst 17048 2 0 9713 17050
refl 11
law 17052
subst 17047 0 2 17051 17053
add0 11
law 17055
subst 17046 11 17042 17054 17056
mp 17043 17044 17057
+ 212 9
= 17059 0
s 22
s 16987
= 17062 0
s 23
s 16985
= 17065 0
+ 20 12
+ 104 16648
= 17068 105
= 0 15766
subst 17070 15752 12 16698 15829
refl 17067
law 17072
subst 17069 12 15752 17071 17073
= 0 17068
addS 20 11
law 17076
subst 17075 17067 17064 17077 17073
subst 17066 17067 17037 17074 17078
= 17062 176
refl 17061
law 17081
subst 17080 22 23 366 17082
subst 17063 17064 17037 17079 17083
addS 21 0
law 17085
subst 17060 17061 17037 17084 17086
intro 17087
gen 17088
mp 17040 17058 17089
gen 17090
gen 17091
mp 27 17035 17092
intro 17093
+ 176 8
= 15752 17095
imp 17 17096
all 17097
= 2 5
ind 17
= 0 1272
refl 5
law 17102
subst 17101 5 0 15389 17103
subst 16542 0 5 17104 9713
mp 17099 17100 17105
= 16648 0
s 16
+ 9 20
= 0 17109
spec 14 0 366
spec 13 8 17111
refl 17095
law 17113
subst 17110 17095 17108 17112 17114
= 16648 176
refl 12
law 17117
subst 17116 11 16 366 17118
subst 17107 17108 17095 17115 17119
subst 15767 12 17095 17120 16698
intro 17121
gen 17122
mp 17098 17106 17123
gen 17124
mp 19 17094 17125
intro 17126
+ 9 176
s 15752
= 17128 17129
imp 13 17130
all 17131
+ 176 1
= 17133 15409
ind 13
+ 9 1
= 17136 0
subst 15706 0 2 17051 15728
add0 176
law 17139
subst 17137 176 15409 17138 17140
mp 17134 17135 17141
+ 151 9
= 17143 0
s 10
s 15768
= 17146 0
s 12
s 16648
= 17149 176
refl 17148
law 17151
subst 17150 12 15752 17071 17152
= 17146 176
refl 17145
law 17155
subst 17154 10 12 366 17156
subst 17147 17148 17129 17153 17157
addS 9 0
law 17159
subst 17144 17145 17129 17158 17160
intro 17161
gen 17162
mp 17132 17142 17163
gen 17164
mp 15 17127 17165
intro 17166
+ 1 176
= 17168 176
imp 6 17169
all 17170
ind 6
mp 510 17172 1286
+ 1 9
= 17174 0
s 5
s 1272
= 17177 176
refl 17176
law 17179
subst 17178 5 0 366 17180
addS 1 0
law 17182
subst 17175 17176 176 17181 17183
intro 17184
gen 17185
mp 17171 17173 17186
mp 7 17167 17187
intro 17188
gen 9713
mp 4 17189 17190"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 1
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 1 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((n2 + n3) = (Nat.succ n0)) → ((((((Nat.succ n0) = 0) → (n2 = (Nat.succ 0))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ n0)) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ n0) * n6) + n2) = (Nat.succ 0)) → False)) → False) → False)) → False)) → False)) → False) → ((((((Nat.succ n0) = 0) → (n4 = (n3 + n1))) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ n0)) → False)) → False) → ((((∀ n6 : Nat, ((((Nat.succ n4) + n6) = (Nat.succ n0)) → False)) → False) → (((∀ n6 : Nat, (((((Nat.succ n0) * n6) + n4) = (n3 + n1)) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n5) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((n1 = 0) → (n4 = n0)) → ((((n1 = 0) → False) → (n4 = n5)) → False)) → False)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) → (((n2 + n3) = (Nat.succ n0)) → (((((Nat.succ n0) = 0) → (n2 = (Nat.succ 0))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ n0))) ∧ (∃ n6 : Nat, ((((Nat.succ n0) * n6) + n2) = (Nat.succ 0)))))) → (((((Nat.succ n0) = 0) → (n4 = (n3 + n1))) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ n0))) → ((∃ n6 : Nat, (((Nat.succ n4) + n6) = (Nat.succ n0))) ∧ (∃ n6 : Nat, ((((Nat.succ n0) * n6) + n4) = (n3 + n1)))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n5) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n5 = 0))) → (((n1 = 0) → (n4 = n0)) ∧ (((n1 = 0) → False) → (n4 = n5)))))))))))))))) :=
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
