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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
= 12 4
imp 13 6
all 14
imp 15 6
= 3 10
imp 17 6
all 18
imp 19 6
v n3
+ 0 21
s 22
+ 23 2
+ 10 21
= 24 25
imp 26 6
all 27
imp 28 6
imp 20 29
imp 16 30
imp 9 31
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
= 10 20
imp 171 83
all 172
imp 173 83
imp 154 174
all 175
all 176
= 96 8
= 20 0
+ 96 20
= 180 11
imp 179 181
imp 178 182
all 183
all 184
all 185
all 186
+ 54 0
= 147 188
all 189
* 1 20
+ 191 0
= 8 192
imp 88 193
all 194
all 195
all 196
v n6
v n5
+ 198 199
= 200 20
+ 111 96
= 202 8
* 198 0
+ 204 111
* 199 0
+ 206 96
+ 205 207
+ 70 8
= 208 209
imp 203 210
imp 201 211
all 212
all 213
all 214
all 215
all 216
all 217
all 218
+ 8 96
+ 220 0
+ 20 96
= 221 222
imp 223 83
all 224
imp 225 83
imp 226 83
+ 20 111
+ 228 0
= 229 8
imp 230 83
all 231
imp 232 83
imp 233 83
= 10 228
imp 235 83
all 236
imp 237 83
imp 234 238
+ 8 20
hyp
spec 176 45 241
spec 239 240 242
+ 8 222
s 244
+ 245 0
= 246 244
imp 247 83
all 248
imp 249 83
+ 0 240
spec 143 251 241
+ 130 220
+ 253 0
= 254 244
imp 255 83
all 256
imp 257 83
= 246 253
imp 259 83
all 260
imp 261 83
+ 96 111
+ 20 263
s 264
+ 265 0
s 96
+ 267 228
= 266 268
imp 269 83
all 270
imp 271 83
+ 268 0
= 273 8
imp 274 83
all 275
imp 276 83
= 266 8
imp 278 83
all 279
imp 280 83
imp 277 281
imp 272 282
+ 111 199
+ 96 284
s 285
+ 286 0
= 287 20
imp 288 83
all 289
imp 290 83
= 287 8
imp 292 83
all 293
imp 294 83
imp 92 295
imp 291 296
all 297
+ 9 45
s 251
spec 109 300 241
spec 298 299 301
spec 283 251 302
+ 300 1
= 304 299
spec 260 1 241
+ 245 1
= 307 0
* 54 8
* 54 20
* 1 96
+ 311 54
+ 310 312
+ 309 313
+ 55 314
= 0 253
= 253 0
+ 191 312
+ 309 318
+ 51 319
* 1 8
+ 311 1
+ 310 322
+ 321 323
+ 55 324
+ 320 325
+ 319 324
= 327 314
+ 1 54
= 329 54
* 1 111
+ 331 54
+ 311 332
+ 310 333
* 54 96
+ 331 1
+ 335 336
+ 191 337
+ 334 338
+ 335 332
+ 310 340
= 339 341
+ 51 334
+ 55 338
+ 343 344
+ 55 341
= 345 346
imp 342 347
imp 330 348
* 1 199
+ 350 54
+ 331 351
+ 335 352
* 54 111
+ 350 1
+ 354 355
+ 311 356
+ 353 357
= 358 8
+ 51 353
+ 55 357
+ 360 361
+ 55 8
= 362 363
imp 359 364
imp 330 365
all 366
= 329 20
* 1 198
+ 369 54
+ 350 370
+ 354 371
* 54 199
+ 369 1
+ 373 374
+ 331 375
+ 372 376
= 377 8
+ 51 372
+ 55 376
+ 379 380
= 381 209
imp 378 382
imp 368 383
all 384
all 385
v n7
* 1 387
+ 388 54
+ 369 389
+ 373 390
+ 391 96
= 392 8
+ 51 391
+ 55 96
+ 394 395
= 396 209
imp 393 397
imp 368 398
all 399
all 400
all 401
+ 51 111
+ 403 395
= 404 209
imp 203 405
imp 368 406
all 407
all 408
all 409
all 410
+ 1 199
= 412 20
+ 403 207
= 414 209
imp 203 415
imp 413 416
all 417
all 418
all 419
all 420
all 421
spec 218 1 241
spec 422 54 423
spec 411 319 424
spec 402 324 425
spec 386 54 426
spec 367 314 427
spec 349 0 428
spec 6 54 241
mp 330 429 430
+ 318 323
= 432 313
+ 54 1
= 434 54
+ 333 337
= 436 340
+ 55 333
+ 51 337
+ 438 439
+ 55 340
= 440 441
imp 437 442
imp 435 443
+ 352 356
= 445 8
+ 55 352
+ 51 356
+ 447 448
= 449 363
imp 446 450
imp 435 451
all 452
= 434 20
+ 371 375
= 455 8
+ 55 371
+ 51 375
+ 457 458
= 459 209
imp 456 460
imp 454 461
all 462
all 463
+ 390 96
= 465 8
+ 55 390
+ 51 96
+ 467 468
= 469 209
imp 466 470
imp 454 471
all 472
all 473
all 474
+ 55 111
+ 476 468
= 477 209
imp 203 478
imp 454 479
all 480
all 481
all 482
all 483
+ 54 199
= 485 20
+ 476 207
= 487 209
imp 203 488
imp 486 489
all 490
all 491
all 492
all 493
all 494
spec 218 54 241
spec 495 1 496
spec 484 318 497
spec 475 323 498
spec 464 54 499
spec 453 313 500
spec 444 8 501
spec 3 54 241
mp 435 502 503
+ 312 322
= 505 312
+ 332 336
= 507 332
+ 51 332
+ 55 336
+ 509 510
+ 55 332
= 511 512
imp 508 513
imp 330 514
+ 351 355
= 516 8
+ 51 351
+ 55 355
+ 518 519
= 520 363
imp 517 521
imp 330 522
all 523
+ 370 374
= 525 8
+ 51 370
+ 55 374
+ 527 528
= 529 209
imp 526 530
imp 368 531
all 532
all 533
+ 389 96
= 535 8
+ 51 389
+ 537 395
= 538 209
imp 536 539
imp 368 540
all 541
all 542
all 543
spec 411 312 424
spec 544 322 545
spec 534 54 546
spec 524 312 547
spec 515 20 548
mp 330 549 430
+ 1 1
= 551 1
+ 51 54
+ 51 1
+ 553 554
= 555 553
imp 435 556
imp 552 557
= 434 8
+ 51 8
= 555 560
imp 559 561
imp 552 562
all 563
= 551 20
= 555 209
imp 559 566
imp 565 567
all 568
all 569
+ 54 96
= 571 8
+ 553 468
= 573 209
imp 572 574
imp 565 575
all 576
all 577
all 578
+ 403 468
= 580 209
imp 203 581
imp 565 582
all 583
all 584
all 585
all 586
spec 422 1 423
spec 587 54 588
spec 579 1 589
spec 570 1 590
spec 564 54 591
spec 558 96 592
spec 3 1 241
mp 552 593 594
mp 435 595 503
mp 506 550 596
mp 433 504 597
mp 328 431 598
= 45 325
= 9 320
+ 321 334
= 130 602
= 220 0
+ 602 0
= 253 605
imp 604 606
imp 603 607
= 267 8
= 228 0
= 268 11
imp 610 611
imp 609 612
all 613
s 111
= 615 8
+ 615 20
= 617 11
imp 179 618
imp 616 619
all 620
all 621
spec 186 9 241
spec 622 45 623
spec 614 320 624
spec 608 325 625
= 130 0
+ 54 8
+ 54 20
= 629 0
+ 321 318
+ 51 631
+ 191 322
+ 309 633
+ 51 634
+ 632 635
+ 631 634
= 637 319
+ 191 333
+ 311 336
+ 310 640
+ 639 641
= 642 334
+ 51 639
+ 51 641
+ 644 645
= 646 343
imp 643 647
imp 552 648
+ 311 352
+ 331 355
+ 335 651
+ 650 652
= 653 8
+ 51 650
+ 51 652
+ 655 656
= 657 560
imp 654 658
imp 552 659
all 660
+ 331 371
+ 350 374
+ 354 663
+ 662 664
= 665 8
+ 51 662
+ 51 664
+ 667 668
= 669 209
imp 666 670
imp 565 671
all 672
all 673
+ 350 390
+ 675 96
= 676 8
+ 51 675
+ 678 468
= 679 209
imp 677 680
imp 565 681
all 682
all 683
all 684
spec 587 631 588
spec 685 634 686
spec 674 1 687
spec 661 319 688
spec 649 0 689
mp 552 690 594
+ 318 633
= 692 318
+ 333 640
= 694 333
+ 51 333
+ 55 640
+ 696 697
= 698 438
imp 695 699
imp 330 700
+ 352 651
= 702 8
+ 51 352
+ 55 651
+ 704 705
= 706 363
imp 703 707
imp 330 708
all 709
+ 371 663
= 711 8
+ 51 371
+ 55 663
+ 713 714
= 715 209
imp 712 716
imp 368 717
all 718
all 719
+ 51 390
+ 721 395
= 722 209
imp 466 723
imp 368 724
all 725
all 726
all 727
spec 411 318 424
spec 728 633 729
spec 720 54 730
spec 710 318 731
spec 701 8 732
mp 330 733 430
+ 51 336
+ 509 735
= 736 509
imp 508 737
imp 552 738
+ 51 355
+ 518 740
= 741 560
imp 517 742
imp 552 743
all 744
+ 51 374
+ 527 746
= 747 209
imp 526 748
imp 565 749
all 750
all 751
+ 537 468
= 753 209
imp 536 754
imp 565 755
all 756
all 757
all 758
spec 587 312 588
spec 759 322 760
spec 752 1 761
spec 745 312 762
spec 739 20 763
mp 552 764 594
mp 506 765 596
mp 693 734 766
mp 638 691 767
= 8 635
= 54 632
+ 321 639
= 54 771
+ 771 0
= 629 773
imp 179 774
imp 772 775
= 54 8
= 96 0
= 571 11
imp 778 779
imp 777 780
all 781
= 629 11
imp 179 783
imp 777 784
all 785
all 786
spec 186 54 241
spec 787 8 788
spec 782 632 789
spec 776 635 790
= 54 631
= 54 0
+ 321 0
= 54 794
imp 793 795
spec 196 0 241
spec 195 54 797
spec 796 631 798
= 54 318
= 54 192
imp 793 801
+ 311 0
= 8 803
imp 88 804
all 805
spec 196 8 241
spec 806 54 807
spec 802 318 808
= 54 312
= 54 803
imp 793 811
+ 331 0
= 8 813
imp 88 814
all 815
spec 196 20 241
spec 816 54 817
spec 812 312 818
= 54 54
= 54 813
imp 793 821
+ 350 0
= 8 823
imp 88 824
all 825
spec 196 96 241
spec 826 54 827
spec 822 54 828
refl 54
law 830
mp 820 829 831
mp 810 819 832
mp 800 809 833
mp 792 799 834
mp 770 791 835
+ 321 641
= 0 837
= 837 0
+ 1 8
spec 6 8 241
+ 1 634
+ 1 641
= 843 5
= 641 0
+ 8 1
add0 8
law 847
+ 8 633
+ 20 640
= 850 28
= 640 0
add0 1
law 853
+ 1 322
+ 1 336
= 856 5
= 336 0
= 336 2
spec 52 96 241
refl 322
law 861
subst 859 311 1 860 862
subst 858 551 1 854 863
refl 855
law 865
subst 857 322 1 864 866
+ 0 336
= 640 868
spec 52 20 241
refl 633
law 871
subst 869 191 1 870 872
subst 852 855 551 867 873
subst 852 551 1 854 874
refl 849
law 876
subst 851 633 1 875 877
+ 0 640
= 641 879
spec 56 8 241
refl 634
law 882
subst 880 309 8 881 883
subst 845 849 846 878 884
subst 845 846 8 848 885
refl 842
law 887
subst 844 634 8 886 888
+ 0 641
= 837 890
spec 52 0 241
refl 635
law 893
subst 891 51 1 892 894
subst 839 842 840 889 895
subst 839 840 8 841 896
subst 838 635 8 897 894
mp 769 836 898
subst 630 636 320 768 899
spec 189 8 241
subst 627 628 320 900 901
mp 601 626 902
+ 321 633
+ 55 904
+ 51 324
+ 905 906
+ 904 324
= 908 324
+ 191 640
+ 910 338
= 911 338
+ 55 910
+ 51 338
+ 913 914
= 915 344
imp 912 916
imp 435 917
+ 311 651
+ 919 357
= 920 8
+ 55 919
+ 51 357
+ 922 923
= 924 363
imp 921 925
imp 435 926
all 927
+ 331 663
+ 929 376
= 930 8
+ 55 929
+ 51 376
+ 932 933
= 934 209
imp 931 935
imp 454 936
all 937
all 938
+ 388 1
+ 369 940
+ 350 941
+ 942 96
= 943 8
+ 55 942
+ 945 468
= 946 209
imp 944 947
imp 454 948
all 949
all 950
all 951
spec 484 904 497
spec 952 324 953
spec 939 54 954
spec 928 324 955
spec 918 0 956
mp 435 957 503
+ 633 323
= 959 323
+ 640 337
= 961 337
+ 51 640
+ 963 439
= 964 439
imp 962 965
imp 552 966
+ 651 356
= 968 8
+ 51 651
+ 970 448
= 971 560
imp 969 972
imp 552 973
all 974
+ 663 375
= 976 8
+ 51 663
+ 978 458
= 979 209
imp 977 980
imp 565 981
all 982
all 983
+ 941 96
= 985 8
+ 51 941
+ 987 468
= 988 209
imp 986 989
imp 565 990
all 991
all 992
all 993
spec 587 633 588
spec 994 323 995
spec 984 1 996
spec 975 323 997
spec 967 8 998
mp 552 999 594
+ 322 322
= 1001 322
+ 336 336
= 1003 336
+ 735 510
= 1005 510
imp 1004 1006
imp 330 1007
+ 355 355
= 1009 8
+ 740 519
= 1011 363
imp 1010 1012
imp 330 1013
all 1014
+ 374 374
= 1016 8
+ 746 528
= 1018 209
imp 1017 1019
imp 368 1020
all 1021
all 1022
+ 940 96
= 1024 8
+ 51 940
+ 1026 395
= 1027 209
imp 1025 1028
imp 368 1029
all 1030
all 1031
all 1032
spec 411 322 424
spec 1033 322 1034
spec 1023 54 1035
spec 1015 322 1036
spec 1008 20 1037
mp 330 1038 430
+ 554 554
= 1040 554
imp 552 1041
imp 552 1042
= 551 8
= 1040 560
imp 1044 1045
imp 552 1046
all 1047
= 1040 209
imp 1044 1049
imp 565 1050
all 1051
all 1052
+ 1 96
= 1054 8
+ 554 468
= 1056 209
imp 1055 1057
imp 565 1058
all 1059
all 1060
all 1061
spec 587 1 588
spec 1062 1 1063
spec 1053 1 1064
spec 1048 1 1065
spec 1043 96 1066
mp 552 1067 594
mp 552 1068 594
mp 1002 1039 1069
mp 960 1000 1070
mp 909 958 1071
= 20 906
= 0 905
+ 309 910
= 8 1075
+ 1075 0
= 220 1077
imp 778 1078
imp 1076 1079
= 111 0
= 228 11
imp 1081 1082
imp 40 1083
all 1084
spec 186 0 241
spec 185 20 1086
spec 1085 905 1087
spec 1080 906 1088
= 0 1075
= 1075 0
add0 0
law 1092
+ 0 904
+ 8 910
= 1095 11
= 910 0
+ 1 633
+ 1 640
= 1099 5
refl 1098
law 1101
subst 1100 633 1 875 1102
= 910 879
spec 52 8 241
refl 904
law 1106
subst 1104 321 1 1105 1107
subst 1097 1098 551 1103 1108
subst 1097 551 1 854 1109
refl 1094
law 1111
subst 1096 904 1 1110 1112
+ 0 910
= 1075 1114
spec 56 0 241
refl 905
law 1117
subst 1115 55 0 1116 1118
subst 1091 1094 2 1113 1119
subst 1091 2 0 1093 1120
subst 1090 905 0 1121 1118
mp 1074 1089 1122
+ 321 338
= 0 1124
= 1124 0
+ 1 20
spec 6 20 241
+ 1 324
+ 1 338
= 1130 5
= 338 0
+ 1 323
+ 1 337
= 1134 5
= 337 0
+ 20 1
add0 20
law 1138
+ 20 322
+ 96 336
= 1141 97
refl 1140
law 1143
subst 1142 322 1 864 1144
= 337 868
spec 56 20 241
refl 323
law 1148
subst 1146 310 20 1147 1149
subst 1136 1140 1137 1145 1150
subst 1136 1137 20 1139 1151
refl 1133
law 1153
subst 1135 323 20 1152 1154
+ 0 337
= 338 1156
refl 324
law 1158
subst 1157 321 1 1105 1159
subst 1132 1133 1127 1155 1160
subst 1132 1127 20 1128 1161
refl 1129
law 1163
subst 1131 324 20 1162 1164
+ 0 338
= 1124 1166
refl 906
law 1168
subst 1167 51 1 892 1169
subst 1126 1129 1127 1165 1170
subst 1126 1127 20 1128 1171
subst 1125 906 20 1172 1169
mp 1073 1123 1173
subst 604 907 325 1072 1174
mp 600 903 1175
subst 317 326 315 599 1176
refl 299
law 1178
subst 316 299 315 1177 1179
+ 51 904
+ 315 1181
+ 314 904
= 1183 314
+ 341 910
= 1185 341
+ 51 910
+ 346 1187
= 1188 346
imp 1186 1189
imp 435 1190
+ 354 351
+ 335 1192
+ 1193 919
= 1194 8
+ 55 1193
+ 51 919
+ 1196 1197
= 1198 363
imp 1195 1199
imp 435 1200
all 1201
+ 373 370
+ 354 1203
+ 1204 929
= 1205 8
+ 55 1204
+ 51 929
+ 1207 1208
= 1209 209
imp 1206 1210
imp 454 1211
all 1212
all 1213
* 54 198
+ 1215 389
+ 373 1216
+ 1217 96
= 1218 8
+ 55 1217
+ 1220 468
= 1221 209
imp 1219 1222
imp 454 1223
all 1224
all 1225
all 1226
spec 484 314 497
spec 1227 904 1228
spec 1214 54 1229
spec 1202 314 1230
spec 1191 0 1231
mp 435 1232 503
+ 313 633
= 1234 313
+ 340 640
= 1236 340
+ 441 963
= 1238 441
imp 1237 1239
imp 435 1240
+ 1192 651
= 1242 8
+ 55 1192
+ 1244 970
= 1245 363
imp 1243 1246
imp 435 1247
all 1248
+ 1203 663
= 1250 8
+ 55 1203
+ 1252 978
= 1253 209
imp 1251 1254
imp 454 1255
all 1256
all 1257
+ 1216 96
= 1259 8
+ 55 1216
+ 1261 468
= 1262 209
imp 1260 1263
imp 454 1264
all 1265
all 1266
all 1267
spec 484 313 497
spec 1268 633 1269
spec 1258 54 1270
spec 1249 313 1271
spec 1241 8 1272
mp 435 1273 503
+ 512 735
= 1275 512
imp 508 1276
imp 435 1277
+ 55 351
+ 1279 740
= 1280 363
imp 517 1281
imp 435 1282
all 1283
+ 55 370
+ 1285 746
= 1286 209
imp 526 1287
imp 454 1288
all 1289
all 1290
+ 55 389
+ 1292 468
= 1293 209
imp 536 1294
imp 454 1295
all 1296
all 1297
all 1298
spec 484 312 497
spec 1299 322 1300
spec 1291 54 1301
spec 1284 312 1302
spec 1278 20 1303
mp 435 1304 503
mp 506 1305 596
mp 1235 1274 1306
mp 1184 1233 1307
= 1 1181
= 300 315
+ 309 341
= 245 1311
= 1 0
+ 1311 0
= 307 1314
imp 1313 1315
imp 1312 1316
= 265 8
+ 265 1
= 1319 11
imp 1313 1320
imp 1318 1321
all 1322
= 286 8
+ 286 20
= 1325 11
imp 179 1326
imp 1324 1327
all 1328
all 1329
spec 186 300 241
spec 1330 1 1331
spec 1323 315 1332
spec 1317 1181 1333
= 245 0
+ 54 251
+ 54 244
= 1337 0
+ 309 323
+ 55 1339
+ 632 1340
+ 631 1339
= 1342 314
+ 310 337
+ 639 1344
= 1345 341
+ 55 1344
+ 644 1347
= 1348 346
imp 1346 1349
imp 330 1350
+ 335 356
+ 650 1352
= 1353 8
+ 55 1352
+ 655 1355
= 1356 363
imp 1354 1357
imp 330 1358
all 1359
+ 354 375
+ 662 1361
= 1362 8
+ 55 1361
+ 667 1364
= 1365 209
imp 1363 1366
imp 368 1367
all 1368
all 1369
+ 678 395
= 1371 209
imp 677 1372
imp 368 1373
all 1374
all 1375
all 1376
spec 411 631 424
spec 1377 1339 1378
spec 1370 54 1379
spec 1360 314 1380
spec 1351 0 1381
mp 330 1382 430
+ 55 337
+ 696 1384
= 1385 441
imp 437 1386
imp 330 1387
+ 55 356
+ 704 1389
= 1390 363
imp 446 1391
imp 330 1392
all 1393
+ 55 375
+ 713 1395
= 1396 209
imp 456 1397
imp 368 1398
all 1399
all 1400
spec 728 323 729
spec 1401 54 1402
spec 1394 313 1403
spec 1388 8 1404
mp 330 1405 430
mp 433 1406 597
mp 1343 1383 1407
= 251 1340
= 244 0
= 1337 773
imp 1410 1411
imp 772 1412
= 264 0
+ 54 264
= 1415 11
imp 1414 1416
imp 777 1417
all 1418
spec 787 251 788
spec 1419 632 1420
spec 1413 1340 1421
mp 770 1422 835
+ 51 1339
+ 905 1424
+ 904 1339
= 1426 1339
+ 910 1344
= 1428 1344
+ 51 1344
+ 913 1430
= 1431 1347
imp 1429 1432
imp 435 1433
+ 919 1352
= 1435 8
+ 51 1352
+ 922 1437
= 1438 363
imp 1436 1439
imp 435 1440
all 1441
+ 929 1361
= 1443 8
+ 51 1361
+ 932 1445
= 1446 209
imp 1444 1447
imp 454 1448
all 1449
all 1450
spec 952 1339 953
spec 1451 54 1452
spec 1442 1339 1453
spec 1434 0 1454
mp 435 1455 503
+ 963 1384
= 1457 1384
imp 962 1458
imp 330 1459
+ 970 1389
= 1461 363
imp 969 1462
imp 330 1463
all 1464
+ 978 1395
= 1466 209
imp 977 1467
imp 368 1468
all 1469
all 1470
+ 987 395
= 1472 209
imp 986 1473
imp 368 1474
all 1475
all 1476
all 1477
spec 411 633 424
spec 1478 323 1479
spec 1471 54 1480
spec 1465 323 1481
spec 1460 8 1482
mp 330 1483 430
mp 960 1484 1070
mp 1427 1456 1485
= 240 1424
= 222 0
= 244 1077
imp 1488 1489
imp 1076 1490
= 263 0
= 264 11
imp 1492 1493
imp 40 1494
all 1495
spec 185 240 1086
spec 1496 905 1497
spec 1491 1424 1498
mp 1074 1499 1122
+ 635 906
+ 634 324
= 1502 1339
+ 641 338
= 1504 1344
+ 645 914
= 1506 1430
imp 1505 1507
imp 552 1508
+ 652 357
= 1510 8
+ 656 923
= 1512 560
imp 1511 1513
imp 552 1514
all 1515
+ 664 376
= 1517 8
+ 668 933
= 1519 209
imp 1518 1520
imp 565 1521
all 1522
all 1523
+ 373 941
+ 1525 96
= 1526 8
+ 51 1525
+ 1528 468
= 1529 209
imp 1527 1530
imp 565 1531
all 1532
all 1533
all 1534
spec 587 634 588
spec 1535 324 1536
spec 1524 1 1537
spec 1516 1339 1538
spec 1509 0 1539
mp 552 1540 594
+ 697 439
= 1542 1384
imp 962 1543
imp 435 1544
+ 705 448
= 1546 363
imp 969 1547
imp 435 1548
all 1549
+ 714 458
= 1551 209
imp 977 1552
imp 454 1553
all 1554
all 1555
+ 55 941
+ 1557 468
= 1558 209
imp 986 1559
imp 454 1560
all 1561
all 1562
all 1563
spec 484 633 497
spec 1564 323 1565
spec 1556 54 1566
spec 1550 323 1567
spec 1545 8 1568
mp 435 1569 503
mp 960 1570 1070
mp 1503 1541 1571
= 20 837
+ 837 0
= 222 1574
imp 778 1575
imp 1573 1576
= 263 11
imp 1081 1578
imp 178 1579
all 1580
= 111 8
= 117 11
imp 179 1583
imp 1582 1584
all 1585
all 1586
spec 186 8 241
spec 1587 20 1588
spec 1581 635 1589
spec 1577 906 1590
mp 769 1591 898
mp 1073 1592 1173
subst 1488 1501 1424 1572 1593
mp 1487 1500 1594
subst 1410 1425 1340 1486 1595
mp 1409 1423 1596
subst 1338 1341 315 1408 1597
spec 189 251 241
subst 1335 1336 315 1598 1599
mp 1310 1334 1600
= 1 904
= 1 794
imp 1313 1603
spec 195 1 797
spec 1604 904 1605
= 1 633
= 1 192
imp 1313 1608
spec 806 1 807
spec 1609 633 1610
= 1 322
= 1 803
imp 1313 1613
spec 816 1 817
spec 1614 322 1615
= 1 1
= 1 813
imp 1313 1618
spec 826 1 827
spec 1619 1 1620
refl 1
law 1622
mp 1617 1621 1623
mp 1612 1616 1624
mp 1607 1611 1625
mp 1602 1606 1626
mp 1309 1601 1627
subst 308 1182 315 1308 1628
subst 308 315 299 1180 1629
mp 305 306 1630
intro 1631
mp 262 303 1632
+ 267 0
= 1634 20
imp 1635 83
all 1636
imp 1637 83
= 273 21
imp 1639 83
all 1640
imp 1641 83
imp 233 1642
imp 1638 1643
+ 615 0
= 1645 96
imp 1646 83
all 1647
imp 1648 83
+ 617 0
= 1650 119
imp 1651 83
all 1652
imp 1653 83
imp 92 1654
imp 1649 1655
all 1656
s 199
+ 1658 0
= 1659 96
imp 1660 83
all 1661
imp 1662 83
+ 1658 20
+ 1664 0
= 1665 119
imp 1666 83
all 1667
imp 1668 83
imp 92 1669
imp 1663 1670
all 1671
all 1672
spec 128 9 241
spec 1673 0 1674
spec 1657 45 1675
spec 1644 240 1676
mp 166 1677 241
mp 226 1678 241
mp 258 1633 1679
mp 250 252 1680
intro 1681
mp 227 243 1682
intro 1683
intro 1684
intro 1685
gen 1686
gen 1687
gen 1688
gen 1689
intro 1690
* 387 8
+ 1692 199
* 198 8
+ 1694 111
+ 1693 1695
= 1696 0
* 200 0
+ 1698 202
+ 387 198
* 1700 8
+ 199 111
+ 1701 1702
= 1703 0
+ 70 202
* 96 8
+ 1706 1702
+ 1706 0
= 1707 1708
refl 1705
law 1710
subst 1709 202 8 241 1711
+ 64 1702
= 1703 1713
refl 1699
law 1715
subst 1714 200 20 241 1716
subst 1704 1705 209 1712 1717
* 0 199
* 0 198
+ 1720 263
+ 1719 1721
= 0 1703
+ 1719 1720
+ 1724 263
* 8 198
* 8 387
+ 1726 1727
+ 1728 0
+ 1727 0
+ 1726 1730
= 1729 1731
* 20 387
+ 1733 8
+ 1734 0
+ 1733 11
= 1735 1736
all 1737
spec 26 1719 241
spec 1738 1720 1739
spec 1732 263 1740
+ 1724 202
+ 1728 1702
= 1743 1729
+ 199 0
+ 0 199
= 1745 1746
spec 18 111 241
spec 1747 96 1748
refl 1742
law 1750
subst 1744 202 263 1749 1751
+ 0 1702
= 1703 1753
= 1701 0
+ 199 198
* 1756 0
+ 198 387
* 1758 8
= 1759 0
+ 206 204
+ 1694 1692
= 1762 0
+ 1719 204
+ 1726 1692
+ 1726 0
= 1765 1766
* 387 0
* 0 387
= 1768 1769
spec 66 198 241
spec 1770 0 1771
refl 1764
law 1773
subst 1767 204 1720 1772 1774
+ 0 1692
= 1762 1776
= 204 1720
spec 66 199 241
spec 1778 0 1779
refl 1761
law 1781
subst 1777 206 1719 1780 1782
subst 1763 1764 1724 1775 1783
* 1758 0
+ 204 1768
= 1785 1786
+ 387 8
* 1788 0
+ 1768 59
= 1789 1790
all 1791
spec 80 199 241
spec 1792 198 1793
spec 1787 0 1794
subst 1760 1761 1724 1784 1795
= 1701 64
+ 387 0
+ 0 387
= 1798 1799
spec 18 198 241
spec 1800 199 1801
refl 1698
law 1803
subst 1797 200 1756 1802 1804
subst 1755 1757 1724 1796 1805
subst 1754 1698 1724 1806 1716
subst 1704 1742 1725 1752 1807
subst 1704 1725 1722 1741 1808
subst 1723 1699 1722 1809 1716
+ 1720 111
+ 1719 96
+ 1811 1812
+ 1727 199
+ 1726 111
+ 1814 1815
= 1816 0
+ 1719 263
+ 1720 1818
+ 1727 1766
= 1820 1731
v n8
* 20 1822
+ 1823 11
+ 1823 0
+ 8 1825
= 1824 1826
all 1827
spec 37 1720 241
spec 1828 1719 1829
spec 1821 263 1830
+ 111 1812
+ 1720 1832
+ 199 1815
+ 1727 1834
= 1835 1730
= 1834 0
+ 1719 202
+ 1726 1702
= 1839 1766
refl 1838
law 1841
subst 1840 202 263 1749 1842
+ 199 1766
+ 1726 1745
= 1844 1845
+ 198 11
+ 198 0
+ 8 1848
= 1847 1849
all 1850
spec 37 111 241
spec 1851 1719 1852
spec 1846 96 1853
subst 1837 1838 1818 1843 1854
refl 1833
law 1856
subst 1836 1832 1818 1855 1857
+ 1814 0
+ 1727 1745
= 1859 1860
+ 1823 8
+ 1862 0
= 1863 1824
all 1864
spec 26 1720 241
spec 1865 111 1866
spec 1861 1812 1867
subst 1817 1833 1819 1858 1868
subst 1817 1819 1722 1831 1869
+ 1811 207
+ 1814 1695
= 1872 1859
+ 0 111
= 1695 1874
refl 207
law 1876
subst 1875 206 1719 1780 1877
refl 1871
law 1879
subst 1873 207 1812 1878 1880
+ 0 1695
= 1696 1882
= 1693 1746
refl 205
law 1885
subst 1884 204 1720 1772 1886
refl 208
law 1888
subst 1883 205 1811 1887 1889
subst 1697 1871 1813 1881 1890
subst 1697 1813 1722 1870 1891
subst 1697 1722 1699 1810 1892
subst 1697 1699 209 1718 1893
intro 1894
intro 1895
gen 1896
gen 1897
gen 1898
gen 1899
gen 1900
gen 1901
gen 1902
mp 219 1691 1903
intro 1904
+ 311 8
= 0 1906
= 1906 0
spec 6 0 241
= 1906 16
refl 192
law 1911
subst 1910 191 1 870 1912
subst 1908 5 0 1909 1913
subst 1907 192 0 1914 1912
subst 179 0 192 1915 241
intro 1916
gen 1917
gen 1918
gen 1919
mp 197 1905 1920
intro 1921
= 9 0
+ 0 54
spec 18 0 241
spec 17 54 1925
+ 8 54
= 0 1927
= 1927 0
s 2
s 846
= 1931 147
refl 1930
law 1933
subst 1932 2 0 1093 1934
addS 0 1
law 1936
subst 1929 1930 147 1935 1937
refl 1924
law 1939
subst 1928 1924 147 1938 1940
subst 1923 1924 188 1926 1941
gen 1942
mp 190 1922 1943
intro 1944
= 202 0
= 222 28
refl 240
law 1948
subst 1947 20 0 241 1949
+ 0 96
= 202 1951
refl 180
law 1953
subst 1952 96 8 241 1954
subst 1946 240 11 1950 1955
intro 1956
intro 1957
gen 1958
gen 1959
gen 1960
gen 1961
mp 187 1945 1962
intro 1963
= 0 8
imp 1965 83
spec 169 0 241
spec 168 8 1967
imp 105 83
= 11 96
imp 1970 83
all 1971
imp 1972 83
imp 1969 1973
spec 160 8 241
spec 1974 0 1975
mp 154 1976 241
mp 158 1968 1977
imp 179 105
spec 94 8 241
spec 1979 0 1980
refl 0
law 1982
subst 1965 0 8 241 1983
mp 88 1981 1984
mp 92 241 1985
intro 1986
mp 1966 1978 1987
intro 1988
gen 1989
gen 1990
mp 177 1964 1991
intro 1992
spec 152 0 241
mp 146 1994 241
spec 1647 0 241
+ 615 8
= 1997 0
= 0 96
= 0 117
refl 119
law 2001
subst 2000 119 20 241 2002
refl 20
law 2004
subst 1999 20 119 2003 2005
= 1997 112
= 0 20
refl 8
law 2009
subst 2008 8 147 241 2010
+ 54 1951
+ 96 147
+ 111 9
= 0 2014
= 2014 0
+ 96 188
+ 111 628
= 2018 0
+ 54 97
+ 111 8
+ 54 2021
= 2022 188
= 112 1874
spec 18 96 241
spec 2024 0 2025
refl 2020
law 2027
subst 2023 97 1951 2026 2028
+ 111 188
+ 54 112
= 2030 2031
+ 199 11
+ 8 1745
= 2033 2034
all 2035
spec 37 96 241
spec 2036 54 2037
spec 2032 0 2038
subst 2019 2020 2012 2029 2039
= 2014 112
refl 2013
law 2042
subst 2041 147 188 1942 2043
subst 2016 2017 2012 2040 2044
subst 2015 2013 2012 2045 2043
+ 571 0
+ 54 111
+ 2048 8
= 2049 0
+ 2048 0
= 2051 2031
+ 628 0
+ 54 11
= 2053 2054
all 2055
spec 26 54 241
spec 2056 96 2057
spec 2052 0 2058
subst 2050 2020 2012 2029 2059
= 1997 16
= 615 0
+ 96 54
spec 2024 54 2025
+ 111 54
= 0 2065
= 2065 0
+ 96 1
s 2068
+ 111 1
s 2070
= 2071 147
add0 96
law 2073
refl 2069
law 2075
subst 2072 2068 96 2074 2076
addS 96 1
law 2078
subst 2067 2069 267 2077 2079
refl 2063
law 2081
subst 2066 2063 267 2080 2082
subst 2062 2063 571 2064 2083
refl 1634
law 2085
subst 2061 267 571 2084 2086
subst 1998 2047 2012 2060 2087
subst 1998 2012 2013 2046 2088
subst 2007 147 8 2011 2089
subst 1998 119 20 2006 2090
mp 1635 1996 2091
intro 2092
mp 1649 241 2093
intro 2094
gen 2095
mp 150 1995 2096
intro 2097
dne 2098
mp 1638 241 2099
intro 2100
= 96 97
subst 1965 0 1 241 1983
= 0 2068
refl 1137
law 2105
subst 2104 1137 20 1139 2106
subst 2102 1 0 2103 2107
subst 778 28 8 241 2108
mp 40 241 2109
intro 2110
dne 2111
mp 1638 241 2112
intro 2113
mp 146 2101 2114
intro 2115
dne 2116
mp 1638 241 2117
intro 2118
gen 2119
mp 91 241 2120
intro 2121
dne 2122
intro 2123
intro 2124
gen 2125
gen 2126
mp 170 1993 2127
intro 2128
imp 166 83
= 11 130
imp 2131 83
all 2132
imp 2133 83
imp 2130 2134
all 2135
imp 160 2136
all 2137
imp 86 83
= 11 1
imp 2140 83
all 2141
imp 2142 83
imp 2139 2143
all 2144
ind 160
spec 86 0 241
mp 86 241 2147
intro 2148
dne 2149
intro 2150
gen 2151
mp 2145 2146 2152
= 28 267
imp 2154 83
all 2155
imp 2156 83
= 11 615
imp 2158 83
all 2159
imp 2160 83
spec 137 0 241
spec 136 20 2162
= 112 8
imp 2164 83
all 2165
imp 2166 83
imp 2167 83
= 11 111
imp 2169 83
all 2170
imp 2171 83
imp 2168 2172
spec 2173 0 241
= 1645 8
imp 2175 83
all 2176
imp 2177 83
= 1645 9
imp 2179 83
all 2180
imp 2181 83
imp 2167 2182
spec 137 20 241
spec 2183 0 2184
mp 105 2185 241
subst 2178 147 8 2011 2186
mp 1638 241 2187
intro 2188
mp 1969 2174 2189
mp 1973 2163 2190
subst 2161 147 8 2011 2191
mp 2157 241 2192
intro 2193
gen 2194
mp 150 1995 2195
intro 2196
dne 2197
mp 2134 241 2198
intro 2199
= 11 267
imp 2201 83
all 2202
imp 2203 83
spec 86 9 241
subst 2204 1 0 2103 2205
mp 2134 241 2206
intro 2207
mp 146 2200 2208
intro 2209
dne 2210
intro 2211
gen 2212
intro 2213
gen 2214
mp 2138 2153 2215
mp 161 2129 2216
intro 2217
= 147 1
imp 2219 83
= 9 147
imp 2221 83
all 2222
imp 2223 83
imp 2220 2224
imp 152 2225
all 2226
imp 1617 83
= 1 147
imp 2229 83
all 2230
imp 2231 83
imp 2228 2232
ind 152
mp 1617 241 1623
intro 2235
dne 2236
intro 2237
mp 2233 2234 2238
= 147 147
spec 2222 0 241
refl 147
law 2242
mp 2240 2241 2243
intro 2244
intro 2245
intro 2246
gen 2247
mp 2227 2239 2248
mp 153 2218 2249
intro 2250
nz 0
law 2252
+ 8 147
= 2254 846
+ 0 9
= 2256 2
= 9 1
imp 2257 2258
+ 0 130
= 2260 16
= 130 8
imp 2261 2262
all 2263
spec 49 147 241
spec 2264 1 2265
spec 2259 8 2266
+ 20 9
= 2268 0
+ 130 8
= 2270 0
= 0 1137
refl 846
law 2273
subst 2272 846 8 848 2274
subst 2271 8 846 2275 241
+ 54 16
= 0 2270
+ 629 8
= 2279 0
+ 54 21
= 2281 188
= 28 45
spec 18 8 241
spec 2283 0 2284
refl 2054
law 2286
subst 2282 11 16 2285 2287
+ 629 0
+ 54 28
= 2289 2290
spec 2056 8 2057
spec 2291 0 2292
subst 2280 2054 2277 2288 2293
= 2270 16
spec 2283 54 2284
+ 20 54
= 0 2297
= 2297 0
s 1137
= 2300 147
refl 1931
law 2302
subst 2301 846 8 848 2303
addS 8 1
law 2305
subst 2299 1931 9 2304 2306
refl 1927
law 2308
subst 2298 1927 9 2307 2309
subst 627 1927 628 2296 2310
refl 10
law 2312
subst 2295 9 628 2311 2313
subst 2271 2053 2277 2294 2314
subst 2278 10 2277 2315 2313
+ 8 188
+ 20 628
= 2318 0
+ 20 188
= 2320 2290
+ 96 11
+ 8 97
= 2322 2323
all 2324
spec 37 8 241
spec 2325 54 2326
spec 2321 0 2327
subst 2319 2054 2277 2288 2328
= 2268 28
refl 2254
law 2331
subst 2330 147 188 1942 2332
subst 2269 2317 2277 2329 2333
subst 2269 2277 10 2316 2334
subst 2269 10 846 2276 2335
mp 2255 2267 2336
mp 2219 2253 2337
mp 83 241 2338
intro 2339
gen 2340
mp 141 241 2341
intro 2342
dne 2343
intro 2344
gen 2345
mp 144 2251 2346
intro 2347
= 1634 130
imp 2349 83
all 2350
imp 2351 83
spec 2350 0 241
+ 267 8
= 2354 147
= 0 119
refl 28
law 2357
subst 2356 28 8 241 2358
subst 2008 8 28 2359 2010
= 2354 0
+ 54 45
s 28
s 119
= 0 2364
= 2364 0
+ 45 54
+ 220 54
= 2368 0
+ 0 629
= 2317 2054
spec 37 0 241
spec 36 54 2372
spec 2371 20 2373
+ 0 2297
+ 8 2063
= 2376 11
= 97 1951
spec 18 20 241
spec 2378 54 2379
refl 2375
law 2381
subst 2377 2297 629 2380 2382
= 221 2323
spec 26 0 241
spec 25 20 2385
spec 2384 54 2386
subst 2369 2375 2370 2383 2387
subst 2369 2370 2362 2374 2388
s 45
= 0 2368
+ 45 1
s 2392
+ 220 1
s 2394
= 2395 147
add0 45
law 2397
refl 2393
law 2399
subst 2396 2392 45 2398 2400
addS 45 1
law 2402
subst 2369 2393 2390 2401 2403
refl 2367
law 2405
subst 2391 2367 2390 2404 2406
= 2364 147
spec 2378 0 2379
refl 2363
law 2410
subst 2408 28 45 2409 2411
subst 2366 2390 2367 2407 2412
subst 2366 2367 2362 2389 2413
subst 2365 2363 2362 2414 2411
+ 571 8
= 2416 0
+ 54 119
= 2418 188
refl 2290
law 2420
subst 2419 28 45 2409 2421
= 2047 2020
spec 2056 20 2057
spec 2423 0 2424
subst 2417 2290 2362 2422 2425
= 2354 16
= 267 0
= 0 2063
= 2063 0
= 2069 147
refl 2300
law 2432
subst 2431 1137 20 1139 2433
addS 20 1
law 2435
subst 2430 2300 130 2434 2436
refl 2297
law 2438
subst 2429 2297 130 2437 2439
subst 2428 2297 629 2380 2440
refl 131
law 2442
subst 2427 130 629 2441 2443
subst 2361 2289 2362 2426 2444
subst 2361 2362 2363 2415 2445
subst 2355 28 8 2360 2446
mp 132 2353 2447
intro 2448
mp 2352 241 2449
intro 2450
gen 2451
mp 91 241 2452
intro 2453
dne 2454
intro 2455
gen 2456
gen 2457
mp 138 2348 2458
intro 2459
+ 199 96
+ 2461 0
= 2462 117
imp 2463 83
all 2464
imp 2465 83
+ 198 111
+ 2467 0
= 2468 2461
imp 2469 83
all 2470
imp 2471 83
+ 2461 11
= 2473 117
spec 2470 11 241
+ 2467 21
= 2476 1951
+ 199 8
= 0 199
+ 198 20
= 0 2480
refl 2478
law 2482
subst 2481 2478 111 241 2483
refl 111
law 2485
subst 2479 111 2478 2484 2486
+ 2480 0
= 2476 2488
= 0 2021
refl 97
law 2491
subst 2490 97 20 241 2492
subst 1999 20 97 2493 2005
= 2476 0
+ 96 199
+ 8 2496
+ 0 2497
+ 2478 97
+ 2480 2021
= 0 2500
= 2500 0
+ 8 199
+ 2503 1951
+ 20 198
+ 8 111
+ 2505 2506
= 2507 0
+ 0 2496
+ 8 2509
spec 2325 0 2326
spec 35 2496 2511
+ 199 1951
+ 8 2513
+ 198 2506
+ 20 2515
= 2516 28
= 2515 0
+ 0 2461
+ 8 2467
= 2520 11
+ 0 198
= 1848 2522
spec 18 199 241
spec 2523 96 2524
refl 2519
law 2526
subst 2521 2461 2496 2525 2527
+ 387 11
+ 8 1798
= 2529 2530
all 2531
spec 37 199 241
spec 2532 0 2533
spec 1850 96 2534
subst 2518 2519 2509 2528 2535
refl 2514
law 2537
subst 2517 2513 2509 2536 2538
+ 2505 0
+ 20 1848
= 2540 2541
+ 119 0
= 2543 2322
all 2544
spec 26 8 241
spec 2545 199 2546
spec 2542 1951 2547
subst 2508 2514 2510 2539 2548
subst 2508 2510 2498 2512 2549
+ 2503 97
+ 2505 2021
= 2552 2540
refl 2551
law 2554
subst 2553 97 1951 2026 2555
+ 0 2021
= 2500 2557
spec 2523 8 2524
refl 2499
law 2560
subst 2558 2478 2503 2559 2561
subst 2502 2551 2504 2556 2562
subst 2502 2504 2498 2550 2563
subst 2501 2499 2498 2564 2561
+ 2496 16
+ 111 198
+ 2567 240
= 2568 0
+ 0 2503
+ 96 2570
+ 8 2505
+ 111 2572
= 2573 0
+ 96 2503
+ 0 2575
+ 111 2505
+ 8 2577
= 2578 11
+ 111 28
+ 20 112
= 2580 2581
spec 2036 8 2037
spec 2582 199 2583
refl 2576
law 2585
subst 2579 2575 2497 2584 2586
+ 111 11
+ 8 112
= 2588 2589
spec 2036 0 2037
spec 2590 2503 2591
subst 2574 2576 2498 2587 2592
+ 199 16
+ 96 2594
+ 198 240
+ 111 2596
= 2597 112
= 2596 0
+ 0 2478
+ 8 2480
= 2601 11
refl 2600
law 2603
subst 2602 2478 2503 2559 2604
spec 1850 8 2534
subst 2599 2600 2570 2605 2606
refl 2595
law 2608
subst 2598 2594 2570 2607 2609
+ 2567 0
+ 111 1848
= 2611 2612
+ 2478 0
= 2614 2033
all 2615
spec 26 96 241
spec 2616 199 2617
spec 2613 16 2618
subst 2569 2595 2571 2610 2619
subst 2569 2571 2498 2593 2620
+ 2496 11
+ 2567 21
= 2623 2611
refl 2622
law 2625
subst 2624 11 16 2285 2626
+ 0 21
= 2476 2628
refl 2473
law 2630
subst 2629 2461 2496 2525 2631
subst 2495 2622 2566 2627 2632
subst 2495 2566 2498 2621 2633
subst 2495 2498 2499 2565 2634
subst 2489 97 20 2494 2635
subst 2477 2478 111 2487 2636
mp 2474 2475 2637
intro 2638
mp 2472 241 2639
intro 2640
gen 2641
mp 100 241 2642
intro 2643
dne 2644
mp 2466 241 2645
intro 2646
gen 2647
mp 115 241 2648
intro 2649
dne 2650
intro 2651
intro 2652
gen 2653
gen 2654
gen 2655
gen 2656
mp 129 2460 2657
intro 2658
= 112 20
imp 2660 83
all 2661
imp 2662 83
= 1745 96
imp 2664 83
all 2665
imp 2666 83
= 2588 20
spec 2665 11 241
+ 199 21
= 2670 0
= 2670 16
= 0 111
+ 199 20
= 0 2674
refl 2021
law 2676
subst 2675 2021 96 241 2677
refl 96
law 2679
subst 2673 96 2021 2678 2680
+ 0 2506
+ 2021 0
+ 2674 8
= 0 2684
= 2684 0
+ 2506 0
+ 20 199
+ 2688 8
= 2689 0
+ 8 1874
spec 35 111 2511
+ 20 2478
= 2693 28
spec 1747 0 1748
refl 2589
law 2696
subst 2694 112 1874 2695 2697
+ 2688 0
+ 20 1745
= 2699 2700
spec 2545 111 2546
spec 2701 0 2702
subst 2690 2589 2691 2698 2703
subst 2690 2691 2682 2692 2704
= 2684 16
spec 1747 8 1748
refl 2683
law 2708
subst 2706 2021 2506 2707 2709
subst 2686 2687 2682 2705 2710
subst 2685 2683 2682 2711 2709
+ 111 16
+ 199 240
= 2714 0
+ 8 2674
= 2716 11
refl 2557
law 2718
subst 2717 2021 2506 2707 2719
spec 1851 0 1852
spec 2035 8 2721
subst 2715 2557 2682 2720 2722
= 2670 1745
refl 2588
law 2725
subst 2724 11 16 2285 2726
subst 2671 2713 2682 2723 2727
subst 2671 2682 2683 2712 2728
subst 2672 2021 96 2681 2729
subst 2671 97 20 2494 2730
mp 2668 2669 2731
intro 2732
mp 2667 241 2733
intro 2734
gen 2735
mp 100 241 2736
intro 2737
dne 2738
mp 2663 241 2739
intro 2740
gen 2741
mp 100 241 2742
intro 2743
dne 2744
intro 2745
intro 2746
gen 2747
gen 2748
gen 2749
mp 110 2659 2750
intro 2751
= 846 0
spec 90 1 241
= 1137 0
subst 2755 8 0 241 848
mp 2753 2754 2756
intro 2757
intro 2758
gen 2759
gen 2760
mp 95 2752 2761
intro 2762
spec 84 0 241
mp 6 2764 1909
intro 2765
gen 2766
mp 87 2763 2767
intro 2768
* 180 8
= 2770 0
* 0 21
* 8 180
= 2773 0
* 0 20
+ 2775 64
* 8 96
* 8 20
+ 2777 2778
= 2779 0
+ 70 64
+ 1706 2778
= 2782 1708
spec 66 0 241
spec 65 8 2784
refl 2781
law 2786
subst 2783 64 59 2785 2787
+ 0 2778
= 2779 2789
spec 65 20 2784
refl 2776
law 2792
subst 2790 2775 70 2791 2793
subst 2780 2781 77 2788 2794
* 8 97
+ 2777 59
= 2796 2797
spec 74 0 241
spec 73 20 2799
spec 2798 8 2800
subst 2774 2776 77 2795 2801
* 180 0
* 0 180
= 2803 2804
spec 66 21 241
spec 2805 0 2806
subst 2771 2772 77 2802 2807
gen 2808
gen 2809
gen 2810
mp 81 2769 2811
intro 2812
* 20 2254
* 20 147
+ 69 2815
= 2814 2816
imp 72 2817
all 2818
* 8 2
* 8 1
+ 59 2821
= 2820 2822
ind 72
* 20 846
= 2825 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2829 2830
* 20 1
= 0 2832
mul0 8
law 2834
refl 2821
law 2836
subst 2833 2821 1 2835 2837
refl 2828
law 2839
subst 2831 1 2821 2838 2840
= 0 2829
add0 59
law 2843
subst 2842 2828 59 2844 2840
subst 2827 2828 2822 2841 2845
= 2825 70
refl 2820
law 2848
subst 2847 2 0 1093 2849
subst 2826 59 2822 2846 2850
mp 2823 2824 2851
* 96 2268
= 2853 0
* 20 12
s 21
* 96 2856
= 2857 0
+ 68 20
* 96 21
+ 2860 96
= 2861 0
+ 71 20
* 96 20
+ 2864 1706
+ 2865 96
= 2866 0
+ 70 20
+ 69 2868
+ 1706 96
+ 2864 2870
+ 2864 0
= 2871 2872
* 96 9
= 0 2874
mulS 20 0
law 2876
refl 2815
law 2878
subst 2875 2815 2868 2877 2879
refl 2869
law 2881
subst 2873 2868 2815 2880 2882
+ 2865 0
+ 2864 1708
= 2884 2885
* 111 96
+ 2887 8
+ 2888 0
+ 2887 11
= 2889 2890
all 2891
spec 26 69 241
spec 2892 70 2893
spec 2886 20 2894
subst 2867 2869 2816 2883 2895
= 2861 1951
refl 2859
law 2898
subst 2897 68 71 241 2899
subst 2862 2863 2816 2896 2900
mulS 20 11
law 2902
subst 2858 2859 2816 2901 2903
* 96 0
= 2853 2905
addS 8 0
law 2907
refl 2814
law 2909
subst 2906 2254 12 2908 2910
subst 2854 2855 2816 2904 2911
intro 2912
gen 2913
mp 2819 2852 2914
gen 2915
gen 2916
mp 75 2813 2917
intro 2918
* 8 147
* 147 8
= 2920 2921
imp 65 2922
all 2923
* 0 1
= 2925 51
ind 65
= 2821 0
= 0 321
refl 51
law 2930
subst 2929 51 1 892 2931
mul0 0
law 2933
subst 2928 1 51 2932 2934
mp 2926 2927 2935
* 20 9
= 2937 0
+ 59 8
+ 69 20
= 2940 0
+ 64 8
* 9 20
= 0 2943
spec 62 0 241
spec 61 8 2945
refl 2921
law 2947
subst 2944 2921 2942 2946 2948
= 2940 45
refl 2939
law 2951
subst 2950 59 64 241 2952
subst 2941 2942 2921 2949 2953
mulS 8 0
law 2955
subst 2938 2939 2921 2954 2956
intro 2957
gen 2958
mp 2924 2936 2959
gen 2960
mp 67 2919 2961
intro 2962
* 9 147
+ 2920 147
= 2964 2965
imp 61 2966
all 2967
* 147 1
+ 2925 1
= 2969 2970
ind 61
* 9 1
= 2973 0
+ 2821 1
= 0 2975
add0 2925
law 2977
refl 2970
law 2979
subst 2976 2970 2925 2978 2980
= 0 2821
refl 2925
law 2983
subst 2982 2925 1 2934 2984
subst 1313 2925 2970 2981 2985
mul0 147
law 2987
subst 2974 1 2970 2986 2988
mp 2971 2972 2989
* 130 9
= 2991 0
+ 58 9
* 130 8
+ 2994 130
= 2995 0
+ 60 9
+ 69 8
+ 2998 130
= 2999 0
+ 60 8
s 3001
+ 2998 20
s 3003
= 3004 0
+ 2939 0
s 3006
+ 2940 8
s 3008
= 3009 0
+ 2939 147
+ 2940 9
= 3012 2256
= 0 2937
refl 2920
law 3015
subst 3014 2920 2939 2956 3016
refl 3011
law 3018
subst 3013 2939 2920 3017 3019
= 0 3012
addS 2939 0
law 3022
subst 3021 3011 3007 3023 3019
subst 3010 3011 2965 3020 3024
= 3004 147
+ 2998 0
+ 2830 8
= 3027 3028
+ 2864 8
+ 3030 0
+ 2872 8
= 3031 3032
all 3033
spec 32 59 241
spec 3034 0 3035
spec 3029 8 3036
refl 3002
law 3038
subst 3026 3001 3006 3037 3039
subst 3005 3007 2965 3025 3040
addS 60 8
law 3042
subst 3000 3002 2965 3041 3043
= 2995 2260
refl 2993
law 3046
subst 3045 58 60 241 3047
subst 2996 2997 2965 3044 3048
mulS 9 0
law 3050
subst 2992 2993 2965 3049 3051
intro 3052
gen 3053
mp 2968 2990 3054
gen 3055
mp 63 2963 3056
intro 3057
* 54 147
= 3059 147
imp 56 3060
all 3061
* 54 1
= 3063 1
ind 56
mul0 54
law 3066
mp 3064 3065 3067
* 54 9
= 3069 0
+ 55 54
+ 309 54
= 3072 0
+ 55 1
s 3074
+ 309 1
s 3076
= 3077 0
s 55
s 309
= 3080 147
refl 3079
law 3082
subst 3081 55 0 241 3083
= 3077 147
add0 55
law 3086
refl 3075
law 3088
subst 3085 3074 55 3087 3089
subst 3078 3079 147 3084 3090
addS 55 1
law 3092
subst 3073 3075 147 3091 3093
mulS 54 0
law 3095
subst 3070 3071 147 3094 3096
intro 3097
gen 3098
mp 3062 3068 3099
mp 57 3058 3100
intro 3101
* 1 147
= 3103 1
imp 52 3104
all 3105
* 1 1
= 3107 1
ind 52
mul0 1
law 3110
mp 3108 3109 3111
* 1 9
= 3113 0
+ 321 1
= 3115 0
add0 51
law 3117
subst 3116 51 1 241 3118
mulS 1 0
law 3120
subst 3114 554 1 3119 3121
intro 3122
gen 3123
mp 3106 3112 3124
mp 53 3102 3125
intro 3126
= 97 28
= 96 20
imp 3128 3129
= 112 11
imp 3131 1582
all 3132
spec 43 20 241
spec 3133 8 3134
spec 3130 0 3135
= 119 0
spec 17 8 1925
subst 604 16 11 3138 241
subst 3137 45 11 3139 2409
mp 39 3136 3140
intro 3141
gen 3142
gen 3143
gen 3144
mp 50 3127 3145
intro 3146
+ 20 147
= 3148 2254
imp 3149 40
imp 41 3150
all 3151
= 846 2
imp 3153 88
ind 41
subst 2755 2 0 1093 241
subst 179 846 0 3156 2275
intro 3157
mp 3154 3155 3158
= 2363 12
inj 28 11
law 3161
+ 96 9
= 3163 0
subst 3164 2254 12 2908 241
= 0 3163
addS 20 0
law 3167
refl 3148
law 3169
subst 3166 3148 2363 3168 3170
subst 2366 3148 12 3165 3171
mp 3160 3162 3172
mp 39 241 3173
intro 3174
intro 3175
gen 3176
mp 3152 3159 3177
gen 3178
gen 3179
mp 44 3147 3180
intro 3181
+ 96 21
= 3183 0
+ 180 8
= 3185 0
+ 240 0
+ 222 0
+ 20 97
= 3188 3189
spec 2545 20 2546
spec 3190 0 3191
= 3185 16
spec 2378 8 2379
refl 22
law 3195
subst 3193 21 240 3194 3196
subst 3186 3187 34 3192 3197
= 0 3185
+ 180 0
+ 96 28
= 3200 3201
= 2683 2588
all 3203
spec 26 20 241
spec 3204 8 3205
spec 3202 0 3206
subst 3199 22 23 3207 3196
subst 3184 22 34 3198 3208
gen 3209
gen 3210
gen 3211
mp 38 3182 3212
intro 3213
+ 20 16
+ 119 20
= 0 3216
spec 3204 0 3205
spec 2544 8 3218
refl 29
law 3220
subst 3217 29 3215 3219 3221
= 3183 97
refl 23
law 3224
subst 3223 11 16 2285 3225
subst 3184 3215 29 3222 3226
subst 3186 23 29 3227 3207
gen 3228
gen 3229
gen 3230
mp 33 3214 3231
intro 3232
+ 21 147
+ 20 2254
= 3234 3235
imp 24 3236
all 3237
+ 11 1
+ 8 2
= 3239 3240
ind 24
+ 21 1
= 3243 0
= 21 28
= 0 846
refl 2
law 3247
subst 3246 2 0 1093 3248
refl 11
law 3250
subst 3245 0 2 3249 3251
add0 11
law 3253
subst 3244 11 3240 3252 3254
mp 3241 3242 3255
+ 180 9
= 3257 0
s 22
s 3185
= 3260 0
s 23
s 3183
= 3263 0
+ 20 12
+ 96 2856
= 3266 97
= 0 2268
subst 3268 2254 12 2908 2332
refl 3265
law 3270
subst 3267 12 2254 3269 3271
= 0 3266
addS 20 11
law 3274
subst 3273 3265 3262 3275 3271
subst 3264 3265 3235 3272 3276
= 3260 147
refl 3259
law 3279
subst 3278 22 23 241 3280
subst 3261 3262 3235 3277 3281
addS 21 0
law 3283
subst 3258 3259 3235 3282 3284
intro 3285
gen 3286
mp 3238 3256 3287
gen 3288
gen 3289
mp 27 3233 3290
intro 3291
+ 147 8
= 2254 3293
imp 17 3294
all 3295
= 2 5
ind 17
= 0 840
refl 5
law 3300
subst 3299 5 0 1909 3301
subst 2753 0 5 3302 1093
mp 3297 3298 3303
= 2856 0
s 16
+ 9 20
= 0 3307
spec 14 0 241
spec 13 8 3309
refl 3293
law 3311
subst 3308 3293 3306 3310 3312
= 2856 147
refl 12
law 3315
subst 3314 11 16 241 3316
subst 3305 3306 3293 3313 3317
subst 2269 12 3293 3318 2908
intro 3319
gen 3320
mp 3296 3304 3321
gen 3322
mp 19 3292 3323
intro 3324
+ 9 147
s 2254
= 3326 3327
imp 13 3328
all 3329
+ 147 1
= 3331 1930
ind 13
+ 9 1
= 3334 0
subst 2221 0 2 3249 2243
add0 147
law 3337
subst 3335 147 1930 3336 3338
mp 3332 3333 3339
+ 130 9
= 3341 0
s 10
s 2270
= 3344 0
s 12
s 2856
= 3347 147
refl 3346
law 3349
subst 3348 12 2254 3269 3350
= 3344 147
refl 3343
law 3353
subst 3352 10 12 241 3354
subst 3345 3346 3327 3351 3355
addS 9 0
law 3357
subst 3342 3343 3327 3356 3358
intro 3359
gen 3360
mp 3330 3340 3361
gen 3362
mp 15 3325 3363
intro 3364
+ 1 147
= 3366 147
imp 6 3367
all 3368
ind 6
mp 552 3370 854
+ 1 9
= 3372 0
s 5
s 840
= 3375 147
refl 3374
law 3377
subst 3376 5 0 241 3378
addS 1 0
law 3380
subst 3373 3374 147 3379 3381
intro 3382
gen 3383
mp 3369 3371 3384
mp 7 3365 3385
intro 3386
gen 1093
mp 4 3387 3388"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 6
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 6 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n3) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ (n2 + n1)) + n4) = (n3 + n1)) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n3) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)) → (∃ n4 : Nat, (((Nat.succ (n2 + n1)) + n4) = (n3 + n1)))))))))) :=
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
