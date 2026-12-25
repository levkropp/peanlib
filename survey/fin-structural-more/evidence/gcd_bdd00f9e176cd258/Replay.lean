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
z
s 21
+ 0 22
s 23
+ 24 2
+ 10 22
= 25 26
imp 27 6
all 28
imp 29 6
imp 20 30
imp 16 31
imp 9 32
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
+ 8 54
+ 220 0
+ 20 54
= 221 222
imp 223 83
all 224
imp 225 83
imp 226 83
+ 222 0
= 228 8
imp 229 83
all 230
imp 231 83
imp 232 83
= 10 222
imp 234 83
all 235
imp 236 83
imp 233 237
+ 0 54
hyp
spec 176 239 240
spec 238 220 241
+ 8 222
s 243
+ 244 0
= 245 243
imp 246 83
all 247
imp 248 83
+ 0 220
spec 143 250 240
+ 130 220
+ 252 0
= 253 243
imp 254 83
all 255
imp 256 83
= 245 252
imp 258 83
all 259
imp 260 83
+ 96 54
+ 20 262
s 263
+ 264 0
s 96
+ 266 222
= 265 267
imp 268 83
all 269
imp 270 83
+ 267 0
= 272 8
imp 273 83
all 274
imp 275 83
= 265 8
imp 277 83
all 278
imp 279 83
imp 276 280
imp 271 281
+ 111 54
+ 96 283
s 284
+ 285 0
= 286 20
imp 287 83
all 288
imp 289 83
= 286 8
imp 291 83
all 292
imp 293 83
imp 92 294
imp 290 295
all 296
+ 9 239
s 250
spec 109 299 240
spec 297 298 300
spec 282 250 301
+ 299 1
= 303 298
spec 259 1 240
+ 244 1
= 306 0
* 54 8
s 54
+ 191 309
+ 308 310
+ 55 311
= 0 252
= 252 0
+ 191 54
+ 308 315
+ 51 316
* 1 8
+ 318 315
+ 55 319
+ 317 320
+ 316 319
= 322 311
+ 1 54
= 324 54
* 54 20
* 1 96
+ 327 54
+ 326 328
+ 191 328
+ 329 330
+ 327 309
+ 326 332
= 331 333
+ 51 329
+ 55 330
+ 335 336
+ 55 333
= 337 338
imp 334 339
imp 325 340
* 54 96
* 1 111
+ 343 54
+ 342 344
+ 327 344
+ 345 346
= 347 8
+ 51 345
+ 55 346
+ 349 350
+ 55 8
= 351 352
imp 348 353
imp 325 354
all 355
= 324 20
* 54 111
* 1 199
+ 359 54
+ 358 360
+ 343 360
+ 361 362
= 363 8
+ 51 361
+ 55 362
+ 365 366
= 367 209
imp 364 368
imp 357 369
all 370
all 371
* 54 199
* 1 198
+ 374 54
+ 373 375
+ 376 96
= 377 8
+ 51 376
+ 55 96
+ 379 380
= 381 209
imp 378 382
imp 357 383
all 384
all 385
all 386
+ 51 111
+ 388 380
= 389 209
imp 203 390
imp 357 391
all 392
all 393
all 394
all 395
+ 1 199
= 397 20
+ 388 207
= 399 209
imp 203 400
imp 398 401
all 402
all 403
all 404
all 405
all 406
spec 218 1 240
spec 407 54 408
spec 396 316 409
spec 387 319 410
spec 372 54 411
spec 356 311 412
spec 341 0 413
spec 6 54 240
mp 325 414 415
+ 315 315
= 417 310
+ 54 1
= 419 54
+ 328 328
= 421 332
+ 55 328
+ 51 328
+ 423 424
+ 55 332
= 425 426
imp 422 427
imp 420 428
+ 344 344
= 430 8
+ 55 344
+ 51 344
+ 432 433
= 434 352
imp 431 435
imp 420 436
all 437
= 419 20
+ 360 360
= 440 8
+ 55 360
+ 51 360
+ 442 443
= 444 209
imp 441 445
imp 439 446
all 447
all 448
+ 375 96
= 450 8
+ 55 375
+ 51 96
+ 452 453
= 454 209
imp 451 455
imp 439 456
all 457
all 458
all 459
+ 55 111
+ 461 453
= 462 209
imp 203 463
imp 439 464
all 465
all 466
all 467
all 468
+ 54 199
= 470 20
+ 461 207
= 472 209
imp 203 473
imp 471 474
all 475
all 476
all 477
all 478
all 479
spec 218 54 240
spec 480 1 481
spec 469 315 482
spec 460 315 483
spec 449 54 484
spec 438 310 485
spec 429 8 486
spec 3 54 240
mp 420 487 488
+ 54 54
= 490 309
+ 1 1
= 492 1
+ 51 54
+ 494 494
+ 51 309
= 495 496
imp 491 497
imp 493 498
= 490 8
+ 51 8
= 495 501
imp 500 502
imp 493 503
all 504
= 492 20
= 495 209
imp 500 507
imp 506 508
all 509
all 510
+ 54 96
= 512 8
+ 494 453
= 514 209
imp 513 515
imp 506 516
all 517
all 518
all 519
+ 388 453
= 521 209
imp 203 522
imp 506 523
all 524
all 525
all 526
all 527
spec 407 1 408
spec 528 54 529
spec 520 54 530
spec 511 1 531
spec 505 309 532
spec 499 20 533
spec 3 1 240
mp 493 534 535
= 490 0
s 419
= 538 147
refl 538
law 540
subst 539 419 54 488 541
addS 54 1
law 543
subst 537 538 309 542 544
mp 491 536 545
mp 418 489 546
mp 323 416 547
= 239 320
= 9 317
+ 318 329
= 130 551
= 220 0
+ 551 0
= 252 554
imp 553 555
imp 552 556
= 266 8
= 222 0
= 267 11
imp 559 560
imp 558 561
all 562
s 111
= 564 8
+ 564 20
= 566 11
imp 179 567
imp 565 568
all 569
all 570
spec 186 9 240
spec 571 239 572
spec 563 317 573
spec 557 320 574
= 130 0
+ 54 8
+ 54 20
= 578 0
+ 51 319
+ 191 1
+ 308 581
+ 51 582
+ 580 583
+ 319 582
= 585 316
+ 327 1
+ 326 587
+ 330 588
= 589 329
+ 51 330
+ 51 588
+ 591 592
= 593 335
imp 590 594
imp 493 595
+ 343 1
+ 342 597
+ 346 598
= 599 8
+ 51 346
+ 51 598
+ 601 602
= 603 501
imp 600 604
imp 493 605
all 606
+ 359 1
+ 358 608
+ 362 609
= 610 8
+ 51 362
+ 51 609
+ 612 613
= 614 209
imp 611 615
imp 506 616
all 617
all 618
+ 359 375
+ 620 96
= 621 8
+ 51 620
+ 623 453
= 624 209
imp 622 625
imp 506 626
all 627
all 628
all 629
spec 528 319 529
spec 630 582 631
spec 619 1 632
spec 607 316 633
spec 596 0 634
mp 493 635 535
+ 315 581
= 637 315
+ 328 587
= 639 328
+ 55 587
+ 424 641
= 642 423
imp 640 643
imp 325 644
+ 344 597
= 646 8
+ 55 597
+ 433 648
= 649 352
imp 647 650
imp 325 651
all 652
+ 360 608
= 654 8
+ 55 608
+ 443 656
= 657 209
imp 655 658
imp 357 659
all 660
all 661
+ 51 375
+ 663 380
= 664 209
imp 451 665
imp 357 666
all 667
all 668
all 669
spec 396 315 409
spec 670 581 671
spec 662 54 672
spec 653 315 673
spec 645 8 674
mp 325 675 415
+ 51 1
+ 494 677
= 678 494
imp 420 679
imp 493 680
= 419 8
= 678 501
imp 682 683
imp 493 684
all 685
= 678 209
imp 682 687
imp 506 688
all 689
all 690
spec 520 1 530
spec 691 1 692
spec 686 54 693
spec 681 20 694
mp 493 695 535
mp 420 696 488
mp 638 676 697
mp 586 636 698
= 8 583
= 54 580
+ 318 330
= 54 702
+ 702 0
= 578 704
imp 179 705
imp 703 706
= 54 8
= 96 0
= 512 11
imp 709 710
imp 708 711
all 712
= 578 11
imp 179 714
imp 708 715
all 716
all 717
spec 186 54 240
spec 718 8 719
spec 713 580 720
spec 707 583 721
= 54 319
= 54 0
+ 318 0
= 54 725
imp 724 726
spec 196 0 240
spec 195 54 728
spec 727 319 729
= 54 315
= 54 192
imp 724 732
+ 327 0
= 8 734
imp 88 735
all 736
spec 196 8 240
spec 737 54 738
spec 733 315 739
= 54 54
= 54 734
imp 724 742
+ 343 0
= 8 744
imp 88 745
all 746
spec 196 20 240
spec 747 54 748
spec 743 54 749
refl 54
law 751
mp 741 750 752
mp 731 740 753
mp 723 730 754
mp 701 722 755
+ 318 588
= 0 757
= 757 0
+ 1 8
spec 6 8 240
+ 1 582
+ 1 588
= 763 5
= 588 0
+ 8 1
add0 8
law 767
+ 8 581
+ 20 587
= 770 28
= 587 0
add0 1
law 773
= 587 2
spec 52 20 240
refl 581
law 777
subst 775 191 1 776 778
subst 772 492 1 774 779
refl 769
law 781
subst 771 581 1 780 782
+ 0 587
= 588 784
spec 56 8 240
refl 582
law 787
subst 785 308 8 786 788
subst 765 769 766 783 789
subst 765 766 8 768 790
refl 762
law 792
subst 764 582 8 791 793
+ 0 588
= 757 795
spec 52 0 240
refl 583
law 798
subst 796 51 1 797 799
subst 759 762 760 794 800
subst 759 760 8 761 801
subst 758 583 8 802 799
mp 700 756 803
subst 579 584 317 699 804
spec 189 8 240
subst 576 577 317 805 806
mp 550 575 807
+ 318 581
+ 55 809
+ 810 580
+ 809 319
= 812 319
+ 191 587
+ 814 330
= 815 330
+ 55 814
+ 817 591
= 818 336
imp 816 819
imp 420 820
+ 327 597
+ 822 346
= 823 8
+ 55 822
+ 825 601
= 826 352
imp 824 827
imp 420 828
all 829
+ 343 608
+ 831 362
= 832 8
+ 55 831
+ 834 612
= 835 209
imp 833 836
imp 439 837
all 838
all 839
+ 374 1
+ 359 841
+ 842 96
= 843 8
+ 55 842
+ 845 453
= 846 209
imp 844 847
imp 439 848
all 849
all 850
all 851
spec 469 809 482
spec 852 319 853
spec 840 54 854
spec 830 319 855
spec 821 0 856
mp 420 857 488
+ 581 315
= 859 315
+ 587 328
= 861 328
+ 51 587
+ 863 424
= 864 424
imp 862 865
imp 493 866
+ 597 344
= 868 8
+ 51 597
+ 870 433
= 871 501
imp 869 872
imp 493 873
all 874
+ 608 360
= 876 8
+ 51 608
+ 878 443
= 879 209
imp 877 880
imp 506 881
all 882
all 883
+ 841 96
= 885 8
+ 51 841
+ 887 453
= 888 209
imp 886 889
imp 506 890
all 891
all 892
all 893
spec 528 581 529
spec 894 315 895
spec 884 1 896
spec 875 315 897
spec 867 8 898
mp 493 899 535
+ 677 494
= 901 494
imp 325 902
imp 493 903
= 324 8
= 901 501
imp 905 906
imp 493 907
all 908
= 901 209
imp 905 910
imp 506 911
all 912
all 913
+ 1 96
= 915 8
+ 677 453
= 917 209
imp 916 918
imp 506 919
all 920
all 921
all 922
spec 528 1 529
spec 923 54 924
spec 914 1 925
spec 909 54 926
spec 904 20 927
mp 493 928 535
mp 325 929 415
mp 860 900 930
mp 813 858 931
= 0 810
+ 308 814
= 8 934
+ 934 0
= 220 936
imp 724 937
imp 935 938
= 222 11
imp 724 940
imp 40 941
all 942
spec 186 0 240
spec 185 54 944
spec 943 810 945
spec 939 580 946
= 0 934
= 934 0
add0 0
law 950
+ 0 809
+ 8 814
= 953 11
= 814 0
+ 1 581
+ 1 587
= 957 5
refl 956
law 959
subst 958 581 1 780 960
= 814 784
spec 52 8 240
refl 809
law 964
subst 962 318 1 963 965
subst 955 956 492 961 966
subst 955 492 1 774 967
refl 952
law 969
subst 954 809 1 968 970
+ 0 814
= 934 972
spec 56 0 240
refl 810
law 975
subst 973 55 0 974 976
subst 949 952 2 971 977
subst 949 2 0 951 978
subst 948 810 0 979 976
mp 933 947 980
mp 701 981 755
subst 553 811 320 932 982
mp 549 808 983
subst 314 321 312 548 984
refl 298
law 986
subst 313 298 312 985 987
+ 51 809
+ 312 989
+ 311 809
= 991 311
+ 333 814
= 993 333
+ 51 814
+ 338 995
= 996 338
imp 994 997
imp 420 998
+ 343 309
+ 342 1000
+ 1001 822
= 1002 8
+ 55 1001
+ 51 822
+ 1004 1005
= 1006 352
imp 1003 1007
imp 420 1008
all 1009
+ 359 309
+ 358 1011
+ 1012 831
= 1013 8
+ 55 1012
+ 51 831
+ 1015 1016
= 1017 209
imp 1014 1018
imp 439 1019
all 1020
all 1021
+ 374 309
+ 373 1023
+ 1024 96
= 1025 8
+ 55 1024
+ 1027 453
= 1028 209
imp 1026 1029
imp 439 1030
all 1031
all 1032
all 1033
spec 469 311 482
spec 1034 809 1035
spec 1022 54 1036
spec 1010 311 1037
spec 999 0 1038
mp 420 1039 488
+ 310 581
= 1041 310
+ 332 587
= 1043 332
+ 426 863
= 1045 426
imp 1044 1046
imp 420 1047
+ 1000 597
= 1049 8
+ 55 1000
+ 1051 870
= 1052 352
imp 1050 1053
imp 420 1054
all 1055
+ 1011 608
= 1057 8
+ 55 1011
+ 1059 878
= 1060 209
imp 1058 1061
imp 439 1062
all 1063
all 1064
+ 1023 96
= 1066 8
+ 55 1023
+ 1068 453
= 1069 209
imp 1067 1070
imp 439 1071
all 1072
all 1073
all 1074
spec 469 310 482
spec 1075 581 1076
spec 1065 54 1077
spec 1056 310 1078
spec 1048 8 1079
mp 420 1080 488
+ 309 1
= 1082 309
+ 496 677
= 1084 496
imp 1083 1085
imp 493 1086
= 1082 8
= 1084 501
imp 1088 1089
imp 493 1090
all 1091
= 1084 209
imp 1088 1093
imp 506 1094
all 1095
all 1096
+ 309 96
= 1098 8
+ 496 453
= 1100 209
imp 1099 1101
imp 506 1102
all 1103
all 1104
all 1105
spec 528 309 529
spec 1106 1 1107
spec 1097 1 1108
spec 1092 309 1109
spec 1087 20 1110
mp 493 1111 535
spec 3 309 240
mp 1083 1112 1113
mp 1042 1081 1114
mp 992 1040 1115
= 1 989
= 299 312
+ 308 333
= 244 1119
= 1 0
+ 1119 0
= 306 1122
imp 1121 1123
imp 1120 1124
= 264 8
+ 264 1
= 1127 11
imp 1121 1128
imp 1126 1129
all 1130
= 285 8
+ 285 20
= 1133 11
imp 179 1134
imp 1132 1135
all 1136
all 1137
spec 186 299 240
spec 1138 1 1139
spec 1131 312 1140
spec 1125 989 1141
= 244 0
+ 54 250
+ 54 243
= 1145 0
+ 55 316
+ 580 1147
+ 319 316
= 1149 311
+ 330 329
= 1151 333
+ 55 329
+ 591 1153
= 1154 338
imp 1152 1155
imp 325 1156
+ 346 345
= 1158 8
+ 55 345
+ 601 1160
= 1161 352
imp 1159 1162
imp 325 1163
all 1164
+ 362 361
= 1166 8
+ 55 361
+ 612 1168
= 1169 209
imp 1167 1170
imp 357 1171
all 1172
all 1173
+ 623 380
= 1175 209
imp 622 1176
imp 357 1177
all 1178
all 1179
all 1180
spec 396 319 409
spec 1181 316 1182
spec 1174 54 1183
spec 1165 311 1184
spec 1157 0 1185
mp 325 1186 415
+ 424 423
= 1188 426
imp 422 1189
imp 325 1190
+ 433 432
= 1192 352
imp 431 1193
imp 325 1194
all 1195
+ 443 442
= 1197 209
imp 441 1198
imp 357 1199
all 1200
all 1201
spec 670 315 671
spec 1202 54 1203
spec 1196 310 1204
spec 1191 8 1205
mp 325 1206 415
mp 418 1207 546
mp 1150 1187 1208
= 250 1147
= 243 0
= 1145 704
imp 1211 1212
imp 703 1213
= 263 0
+ 54 263
= 1216 11
imp 1215 1217
imp 708 1218
all 1219
spec 718 250 719
spec 1220 580 1221
spec 1214 1147 1222
mp 701 1223 755
+ 810 317
+ 809 316
= 1226 316
+ 814 329
= 1228 329
+ 817 335
= 1230 1153
imp 1229 1231
imp 420 1232
+ 822 345
= 1234 8
+ 825 349
= 1236 352
imp 1235 1237
imp 420 1238
all 1239
+ 831 361
= 1241 8
+ 834 365
= 1243 209
imp 1242 1244
imp 439 1245
all 1246
all 1247
spec 852 316 853
spec 1248 54 1249
spec 1240 316 1250
spec 1233 0 1251
mp 420 1252 488
+ 863 423
= 1254 423
imp 862 1255
imp 325 1256
+ 870 432
= 1258 352
imp 869 1259
imp 325 1260
all 1261
+ 878 442
= 1263 209
imp 877 1264
imp 357 1265
all 1266
all 1267
+ 887 380
= 1269 209
imp 886 1270
imp 357 1271
all 1272
all 1273
all 1274
spec 396 581 409
spec 1275 315 1276
spec 1268 54 1277
spec 1262 315 1278
spec 1257 8 1279
mp 325 1280 415
mp 860 1281 930
mp 1227 1253 1282
= 220 317
= 243 936
imp 559 1285
imp 935 1286
= 262 0
= 263 11
imp 1288 1289
imp 40 1290
all 1291
spec 185 220 944
spec 1292 810 1293
spec 1287 317 1294
mp 933 1295 980
+ 583 580
+ 582 319
= 1298 316
+ 588 330
= 1300 329
+ 592 591
= 1302 335
imp 1301 1303
imp 493 1304
+ 598 346
= 1306 8
+ 602 601
= 1308 501
imp 1307 1309
imp 493 1310
all 1311
+ 609 362
= 1313 8
+ 613 612
= 1315 209
imp 1314 1316
imp 506 1317
all 1318
all 1319
+ 373 841
+ 1321 96
= 1322 8
+ 51 1321
+ 1324 453
= 1325 209
imp 1323 1326
imp 506 1327
all 1328
all 1329
all 1330
spec 528 582 529
spec 1331 319 1332
spec 1320 1 1333
spec 1312 316 1334
spec 1305 0 1335
mp 493 1336 535
+ 641 424
= 1338 423
imp 862 1339
imp 420 1340
+ 648 433
= 1342 352
imp 869 1343
imp 420 1344
all 1345
+ 656 443
= 1347 209
imp 877 1348
imp 439 1349
all 1350
all 1351
+ 55 841
+ 1353 453
= 1354 209
imp 886 1355
imp 439 1356
all 1357
all 1358
all 1359
spec 469 581 482
spec 1360 315 1361
spec 1352 54 1362
spec 1346 315 1363
spec 1341 8 1364
mp 420 1365 488
mp 860 1366 930
mp 1299 1337 1367
= 20 757
+ 757 0
= 222 1370
imp 724 1371
imp 1369 1372
= 262 11
imp 724 1374
imp 178 1375
all 1376
= 111 8
= 117 11
imp 179 1379
imp 1378 1380
all 1381
all 1382
spec 186 8 240
spec 1383 54 1384
spec 1377 583 1385
spec 1373 580 1386
mp 700 1387 803
mp 701 1388 755
subst 559 1297 317 1368 1389
mp 1284 1296 1390
subst 1211 1225 1147 1283 1391
mp 1210 1224 1392
subst 1146 1148 312 1209 1393
spec 189 250 240
subst 1143 1144 312 1394 1395
mp 1118 1142 1396
= 1 809
= 1 725
imp 1121 1399
spec 195 1 728
spec 1400 809 1401
= 1 581
= 1 192
imp 1121 1404
spec 737 1 738
spec 1405 581 1406
= 1 1
= 1 734
imp 1121 1409
spec 747 1 748
spec 1410 1 1411
refl 1
law 1413
mp 1408 1412 1414
mp 1403 1407 1415
mp 1398 1402 1416
mp 1117 1397 1417
subst 307 990 312 1116 1418
subst 307 312 298 988 1419
mp 304 305 1420
intro 1421
mp 261 302 1422
+ 266 0
= 1424 20
imp 1425 83
all 1426
imp 1427 83
= 272 21
imp 1429 83
all 1430
imp 1431 83
imp 232 1432
imp 1428 1433
+ 564 0
= 1435 96
imp 1436 83
all 1437
imp 1438 83
+ 566 0
= 1440 119
imp 1441 83
all 1442
imp 1443 83
imp 92 1444
imp 1439 1445
all 1446
s 199
+ 1448 0
= 1449 96
imp 1450 83
all 1451
imp 1452 83
+ 1448 20
+ 1454 0
= 1455 119
imp 1456 83
all 1457
imp 1458 83
imp 92 1459
imp 1453 1460
all 1461
all 1462
spec 128 9 240
spec 1463 0 1464
spec 1447 239 1465
spec 1434 220 1466
mp 166 1467 240
mp 226 1468 240
mp 257 1423 1469
mp 249 251 1470
intro 1471
mp 227 242 1472
intro 1473
intro 1474
intro 1475
gen 1476
gen 1477
gen 1478
intro 1479
v n7
* 1481 8
+ 1482 199
* 198 8
+ 1484 111
+ 1483 1485
= 1486 0
* 200 0
+ 1488 202
+ 1481 198
* 1490 8
+ 199 111
+ 1491 1492
= 1493 0
+ 70 202
* 96 8
+ 1496 1492
+ 1496 0
= 1497 1498
refl 1495
law 1500
subst 1499 202 8 240 1501
+ 64 1492
= 1493 1503
refl 1489
law 1505
subst 1504 200 20 240 1506
subst 1494 1495 209 1502 1507
* 0 199
* 0 198
+ 96 111
+ 1510 1511
+ 1509 1512
= 0 1493
+ 1509 1510
+ 1515 1511
* 8 198
* 8 1481
+ 1517 1518
+ 1519 0
+ 1518 0
+ 1517 1521
= 1520 1522
* 20 1481
+ 1524 8
+ 1525 0
+ 1524 11
= 1526 1527
all 1528
spec 26 1509 240
spec 1529 1510 1530
spec 1523 1511 1531
+ 1515 202
+ 1519 1492
= 1534 1520
+ 199 0
+ 0 199
= 1536 1537
spec 18 111 240
spec 1538 96 1539
refl 1533
law 1541
subst 1535 202 1511 1540 1542
+ 0 1492
= 1493 1544
= 1491 0
+ 199 198
* 1547 0
+ 198 1481
* 1549 8
= 1550 0
+ 206 204
+ 1484 1482
= 1553 0
+ 1509 204
+ 1517 1482
+ 1517 0
= 1556 1557
* 1481 0
* 0 1481
= 1559 1560
spec 66 198 240
spec 1561 0 1562
refl 1555
law 1564
subst 1558 204 1510 1563 1565
+ 0 1482
= 1553 1567
= 204 1510
spec 66 199 240
spec 1569 0 1570
refl 1552
law 1572
subst 1568 206 1509 1571 1573
subst 1554 1555 1515 1566 1574
* 1549 0
+ 204 1559
= 1576 1577
+ 1481 8
* 1579 0
+ 1559 59
= 1580 1581
all 1582
spec 80 199 240
spec 1583 198 1584
spec 1578 0 1585
subst 1551 1552 1515 1575 1586
= 1491 64
+ 1481 0
+ 0 1481
= 1589 1590
spec 18 198 240
spec 1591 199 1592
refl 1488
law 1594
subst 1588 200 1547 1593 1595
subst 1546 1548 1515 1587 1596
subst 1545 1488 1515 1597 1506
subst 1494 1533 1516 1543 1598
subst 1494 1516 1513 1532 1599
subst 1514 1489 1513 1600 1506
+ 1510 111
+ 1509 96
+ 1602 1603
+ 1518 199
+ 1517 111
+ 1605 1606
= 1607 0
+ 1509 1511
+ 1510 1609
+ 1518 1557
= 1611 1522
v n8
* 20 1613
+ 1614 11
+ 1614 0
+ 8 1616
= 1615 1617
all 1618
spec 37 1510 240
spec 1619 1509 1620
spec 1612 1511 1621
+ 111 1603
+ 1510 1623
+ 199 1606
+ 1518 1625
= 1626 1521
= 1625 0
+ 1509 202
+ 1517 1492
= 1630 1557
refl 1629
law 1632
subst 1631 202 1511 1540 1633
+ 199 1557
+ 1517 1536
= 1635 1636
+ 198 11
+ 198 0
+ 8 1639
= 1638 1640
all 1641
spec 37 111 240
spec 1642 1509 1643
spec 1637 96 1644
subst 1628 1629 1609 1634 1645
refl 1624
law 1647
subst 1627 1623 1609 1646 1648
+ 1605 0
+ 1518 1536
= 1650 1651
+ 1614 8
+ 1653 0
= 1654 1615
all 1655
spec 26 1510 240
spec 1656 111 1657
spec 1652 1603 1658
subst 1608 1624 1610 1649 1659
subst 1608 1610 1513 1622 1660
+ 1602 207
+ 1605 1485
= 1663 1650
+ 0 111
= 1485 1665
refl 207
law 1667
subst 1666 206 1509 1571 1668
refl 1662
law 1670
subst 1664 207 1603 1669 1671
+ 0 1485
= 1486 1673
= 1483 1537
refl 205
law 1676
subst 1675 204 1510 1563 1677
refl 208
law 1679
subst 1674 205 1602 1678 1680
subst 1487 1662 1604 1672 1681
subst 1487 1604 1513 1661 1682
subst 1487 1513 1489 1601 1683
subst 1487 1489 209 1508 1684
intro 1685
intro 1686
gen 1687
gen 1688
gen 1689
gen 1690
gen 1691
gen 1692
gen 1693
mp 219 1480 1694
intro 1695
+ 327 8
= 0 1697
= 1697 0
spec 6 0 240
= 1697 16
refl 192
law 1702
subst 1701 191 1 776 1703
subst 1699 5 0 1700 1704
subst 1698 192 0 1705 1703
subst 179 0 192 1706 240
intro 1707
gen 1708
gen 1709
gen 1710
mp 197 1696 1711
intro 1712
= 9 0
spec 18 0 240
spec 17 54 1715
= 0 220
s 2
s 766
= 1719 147
refl 1718
law 1721
subst 1720 2 0 951 1722
addS 0 1
law 1724
subst 553 1718 147 1723 1725
refl 239
law 1727
subst 1717 239 147 1726 1728
subst 1714 239 188 1716 1729
gen 1730
mp 190 1713 1731
intro 1732
= 202 0
+ 8 20
+ 20 96
= 1736 28
refl 1735
law 1738
subst 1737 20 0 240 1739
+ 0 96
= 202 1741
refl 180
law 1743
subst 1742 96 8 240 1744
subst 1734 1735 11 1740 1745
intro 1746
intro 1747
gen 1748
gen 1749
gen 1750
gen 1751
mp 187 1733 1752
intro 1753
= 0 8
imp 1755 83
spec 169 0 240
spec 168 8 1757
imp 105 83
= 11 96
imp 1760 83
all 1761
imp 1762 83
imp 1759 1763
spec 160 8 240
spec 1764 0 1765
mp 154 1766 240
mp 158 1758 1767
imp 179 105
spec 94 8 240
spec 1769 0 1770
refl 0
law 1772
subst 1755 0 8 240 1773
mp 88 1771 1774
mp 92 240 1775
intro 1776
mp 1756 1768 1777
intro 1778
gen 1779
gen 1780
mp 177 1754 1781
intro 1782
spec 152 0 240
mp 146 1784 240
spec 1437 0 240
+ 564 8
= 1787 0
= 0 96
= 0 117
refl 119
law 1791
subst 1790 119 20 240 1792
refl 20
law 1794
subst 1789 20 119 1793 1795
= 1787 112
= 0 20
refl 8
law 1799
subst 1798 8 147 240 1800
+ 54 1741
+ 96 147
+ 111 9
= 0 1804
= 1804 0
+ 96 188
+ 111 577
= 1808 0
+ 54 97
+ 111 8
+ 54 1811
= 1812 188
= 112 1665
spec 18 96 240
spec 1814 0 1815
refl 1810
law 1817
subst 1813 97 1741 1816 1818
+ 111 188
+ 54 112
= 1820 1821
+ 199 11
+ 8 1536
= 1823 1824
all 1825
spec 37 96 240
spec 1826 54 1827
spec 1822 0 1828
subst 1809 1810 1802 1819 1829
= 1804 112
refl 1803
law 1832
subst 1831 147 188 1730 1833
subst 1806 1807 1802 1830 1834
subst 1805 1803 1802 1835 1833
+ 512 0
+ 54 111
+ 1838 8
= 1839 0
+ 1838 0
= 1841 1821
+ 577 0
+ 54 11
= 1843 1844
all 1845
spec 26 54 240
spec 1846 96 1847
spec 1842 0 1848
subst 1840 1810 1802 1819 1849
= 1787 16
= 564 0
spec 1814 54 1815
= 0 283
= 283 0
+ 96 1
s 1856
+ 111 1
s 1858
= 1859 147
add0 96
law 1861
refl 1857
law 1863
subst 1860 1856 96 1862 1864
addS 96 1
law 1866
subst 1855 1857 266 1865 1867
refl 262
law 1869
subst 1854 262 266 1868 1870
subst 1852 262 512 1853 1871
refl 1424
law 1873
subst 1851 266 512 1872 1874
subst 1788 1837 1802 1850 1875
subst 1788 1802 1803 1836 1876
subst 1797 147 8 1801 1877
subst 1788 119 20 1796 1878
mp 1425 1786 1879
intro 1880
mp 1439 240 1881
intro 1882
gen 1883
mp 150 1785 1884
intro 1885
dne 1886
mp 1428 240 1887
intro 1888
= 96 97
subst 1755 0 1 240 1773
= 0 1856
+ 20 1
add0 20
law 1894
refl 1893
law 1896
subst 1892 1893 20 1895 1897
subst 1890 1 0 1891 1898
subst 709 28 8 240 1899
mp 40 240 1900
intro 1901
dne 1902
mp 1428 240 1903
intro 1904
mp 146 1889 1905
intro 1906
dne 1907
mp 1428 240 1908
intro 1909
gen 1910
mp 91 240 1911
intro 1912
dne 1913
intro 1914
intro 1915
gen 1916
gen 1917
mp 170 1783 1918
intro 1919
imp 166 83
= 11 130
imp 1922 83
all 1923
imp 1924 83
imp 1921 1925
all 1926
imp 160 1927
all 1928
imp 86 83
= 11 1
imp 1931 83
all 1932
imp 1933 83
imp 1930 1934
all 1935
ind 160
spec 86 0 240
mp 86 240 1938
intro 1939
dne 1940
intro 1941
gen 1942
mp 1936 1937 1943
= 28 266
imp 1945 83
all 1946
imp 1947 83
= 11 564
imp 1949 83
all 1950
imp 1951 83
spec 137 0 240
spec 136 20 1953
= 112 8
imp 1955 83
all 1956
imp 1957 83
imp 1958 83
= 11 111
imp 1960 83
all 1961
imp 1962 83
imp 1959 1963
spec 1964 0 240
= 1435 8
imp 1966 83
all 1967
imp 1968 83
= 1435 9
imp 1970 83
all 1971
imp 1972 83
imp 1958 1973
spec 137 20 240
spec 1974 0 1975
mp 105 1976 240
subst 1969 147 8 1801 1977
mp 1428 240 1978
intro 1979
mp 1759 1965 1980
mp 1763 1954 1981
subst 1952 147 8 1801 1982
mp 1948 240 1983
intro 1984
gen 1985
mp 150 1785 1986
intro 1987
dne 1988
mp 1925 240 1989
intro 1990
= 11 266
imp 1992 83
all 1993
imp 1994 83
spec 86 9 240
subst 1995 1 0 1891 1996
mp 1925 240 1997
intro 1998
mp 146 1991 1999
intro 2000
dne 2001
intro 2002
gen 2003
intro 2004
gen 2005
mp 1929 1944 2006
mp 161 1920 2007
intro 2008
= 147 1
imp 2010 83
= 9 147
imp 2012 83
all 2013
imp 2014 83
imp 2011 2015
imp 152 2016
all 2017
imp 1408 83
= 1 147
imp 2020 83
all 2021
imp 2022 83
imp 2019 2023
ind 152
mp 1408 240 1414
intro 2026
dne 2027
intro 2028
mp 2024 2025 2029
= 147 147
spec 2013 0 240
refl 147
law 2033
mp 2031 2032 2034
intro 2035
intro 2036
intro 2037
gen 2038
mp 2018 2030 2039
mp 153 2009 2040
intro 2041
nz 0
law 2043
+ 8 147
= 2045 766
+ 0 9
= 2047 2
= 9 1
imp 2048 2049
+ 0 130
= 2051 16
= 130 8
imp 2052 2053
all 2054
spec 49 147 240
spec 2055 1 2056
spec 2050 8 2057
+ 20 9
= 2059 0
+ 130 8
= 2061 0
= 0 1893
refl 766
law 2064
subst 2063 766 8 768 2065
subst 2062 8 766 2066 240
+ 54 16
= 0 2061
+ 578 8
= 2070 0
+ 54 21
= 2072 188
= 28 45
spec 18 8 240
spec 2074 0 2075
refl 1844
law 2077
subst 2073 11 16 2076 2078
+ 578 0
+ 54 28
= 2080 2081
spec 1846 8 1847
spec 2082 0 2083
subst 2071 1844 2068 2079 2084
= 2061 16
spec 2074 54 2075
= 0 222
s 1893
= 2089 147
refl 1719
law 2091
subst 2090 766 8 768 2092
addS 8 1
law 2094
subst 559 1719 9 2093 2095
refl 220
law 2097
subst 2088 220 9 2096 2098
subst 576 220 577 2087 2099
refl 10
law 2101
subst 2086 9 577 2100 2102
subst 2062 1843 2068 2085 2103
subst 2069 10 2068 2104 2102
+ 8 188
+ 20 577
= 2107 0
+ 20 188
= 2109 2081
+ 96 11
+ 8 97
= 2111 2112
all 2113
spec 37 8 240
spec 2114 54 2115
spec 2110 0 2116
subst 2108 1844 2068 2079 2117
= 2059 28
refl 2045
law 2120
subst 2119 147 188 1730 2121
subst 2060 2106 2068 2118 2122
subst 2060 2068 10 2105 2123
subst 2060 10 766 2067 2124
mp 2046 2058 2125
mp 2010 2044 2126
mp 83 240 2127
intro 2128
gen 2129
mp 141 240 2130
intro 2131
dne 2132
intro 2133
gen 2134
mp 144 2042 2135
intro 2136
= 1424 130
imp 2138 83
all 2139
imp 2140 83
spec 2139 0 240
+ 266 8
= 2143 147
= 0 119
refl 28
law 2146
subst 2145 28 8 240 2147
subst 1798 8 28 2148 1800
= 2143 0
+ 54 45
s 28
s 119
= 0 2153
= 2153 0
+ 45 54
+ 8 96
+ 2157 54
= 2158 0
+ 0 578
= 2106 1844
spec 37 0 240
spec 36 54 2162
spec 2161 20 2163
+ 0 222
+ 8 262
= 2166 11
= 97 1741
spec 18 20 240
spec 2168 54 2169
refl 2165
law 2171
subst 2167 222 578 2170 2172
+ 2157 0
= 2174 2112
spec 26 0 240
spec 25 20 2176
spec 2175 54 2177
subst 2159 2165 2160 2173 2178
subst 2159 2160 2151 2164 2179
s 45
= 0 2158
+ 45 1
s 2183
+ 2157 1
s 2185
= 2186 147
add0 45
law 2188
refl 2184
law 2190
subst 2187 2183 45 2189 2191
addS 45 1
law 2193
subst 2159 2184 2181 2192 2194
refl 2156
law 2196
subst 2182 2156 2181 2195 2197
= 2153 147
spec 2168 0 2169
refl 2152
law 2201
subst 2199 28 45 2200 2202
subst 2155 2181 2156 2198 2203
subst 2155 2156 2151 2180 2204
subst 2154 2152 2151 2205 2202
+ 512 8
= 2207 0
+ 54 119
= 2209 188
refl 2081
law 2211
subst 2210 28 45 2200 2212
= 1837 1810
spec 1846 20 1847
spec 2214 0 2215
subst 2208 2081 2151 2213 2216
= 2143 16
= 266 0
= 0 262
= 1857 147
refl 2089
law 2222
subst 2221 1893 20 1895 2223
addS 20 1
law 2225
subst 1288 2089 130 2224 2226
refl 222
law 2228
subst 2220 222 130 2227 2229
subst 2219 222 578 2170 2230
refl 131
law 2232
subst 2218 130 578 2231 2233
subst 2150 2080 2151 2217 2234
subst 2150 2151 2152 2206 2235
subst 2144 28 8 2149 2236
mp 132 2142 2237
intro 2238
mp 2141 240 2239
intro 2240
gen 2241
mp 91 240 2242
intro 2243
dne 2244
intro 2245
gen 2246
gen 2247
mp 138 2137 2248
intro 2249
+ 199 96
+ 2251 0
= 2252 117
imp 2253 83
all 2254
imp 2255 83
+ 198 111
+ 2257 0
= 2258 2251
imp 2259 83
all 2260
imp 2261 83
+ 2251 11
= 2263 117
spec 2260 11 240
+ 2257 21
= 2266 1741
+ 199 8
= 0 199
+ 198 20
= 0 2270
refl 2268
law 2272
subst 2271 2268 111 240 2273
refl 111
law 2275
subst 2269 111 2268 2274 2276
+ 2270 0
= 2266 2278
= 0 1811
refl 97
law 2281
subst 2280 97 20 240 2282
subst 1789 20 97 2283 1795
= 2266 0
+ 96 199
+ 8 2286
+ 0 2287
+ 2268 97
+ 2270 1811
= 0 2290
= 2290 0
+ 8 199
+ 2293 1741
+ 20 198
+ 8 111
+ 2295 2296
= 2297 0
+ 0 2286
+ 8 2299
spec 2114 0 2115
spec 35 2286 2301
+ 199 1741
+ 8 2303
+ 198 2296
+ 20 2305
= 2306 28
= 2305 0
+ 0 2251
+ 8 2257
= 2310 11
+ 0 198
= 1639 2312
spec 18 199 240
spec 2313 96 2314
refl 2309
law 2316
subst 2311 2251 2286 2315 2317
+ 1481 11
+ 8 1589
= 2319 2320
all 2321
spec 37 199 240
spec 2322 0 2323
spec 1641 96 2324
subst 2308 2309 2299 2318 2325
refl 2304
law 2327
subst 2307 2303 2299 2326 2328
+ 2295 0
+ 20 1639
= 2330 2331
+ 119 0
= 2333 2111
all 2334
spec 26 8 240
spec 2335 199 2336
spec 2332 1741 2337
subst 2298 2304 2300 2329 2338
subst 2298 2300 2288 2302 2339
+ 2293 97
+ 2295 1811
= 2342 2330
refl 2341
law 2344
subst 2343 97 1741 1816 2345
+ 0 1811
= 2290 2347
spec 2313 8 2314
refl 2289
law 2350
subst 2348 2268 2293 2349 2351
subst 2292 2341 2294 2346 2352
subst 2292 2294 2288 2340 2353
subst 2291 2289 2288 2354 2351
+ 2286 16
+ 111 198
+ 2357 1735
= 2358 0
+ 0 2293
+ 96 2360
+ 8 2295
+ 111 2362
= 2363 0
+ 96 2293
+ 0 2365
+ 111 2295
+ 8 2367
= 2368 11
+ 111 28
+ 20 112
= 2370 2371
spec 1826 8 1827
spec 2372 199 2373
refl 2366
law 2375
subst 2369 2365 2287 2374 2376
+ 111 11
+ 8 112
= 2378 2379
spec 1826 0 1827
spec 2380 2293 2381
subst 2364 2366 2288 2377 2382
+ 199 16
+ 96 2384
+ 198 1735
+ 111 2386
= 2387 112
= 2386 0
+ 0 2268
+ 8 2270
= 2391 11
refl 2390
law 2393
subst 2392 2268 2293 2349 2394
spec 1641 8 2324
subst 2389 2390 2360 2395 2396
refl 2385
law 2398
subst 2388 2384 2360 2397 2399
+ 2357 0
+ 111 1639
= 2401 2402
+ 2268 0
= 2404 1823
all 2405
spec 26 96 240
spec 2406 199 2407
spec 2403 16 2408
subst 2359 2385 2361 2400 2409
subst 2359 2361 2288 2383 2410
+ 2286 11
+ 2357 21
= 2413 2401
refl 2412
law 2415
subst 2414 11 16 2076 2416
+ 0 21
= 2266 2418
refl 2263
law 2420
subst 2419 2251 2286 2315 2421
subst 2285 2412 2356 2417 2422
subst 2285 2356 2288 2411 2423
subst 2285 2288 2289 2355 2424
subst 2279 97 20 2284 2425
subst 2267 2268 111 2277 2426
mp 2264 2265 2427
intro 2428
mp 2262 240 2429
intro 2430
gen 2431
mp 100 240 2432
intro 2433
dne 2434
mp 2256 240 2435
intro 2436
gen 2437
mp 115 240 2438
intro 2439
dne 2440
intro 2441
intro 2442
gen 2443
gen 2444
gen 2445
gen 2446
mp 129 2250 2447
intro 2448
= 112 20
imp 2450 83
all 2451
imp 2452 83
= 1536 96
imp 2454 83
all 2455
imp 2456 83
= 2378 20
spec 2455 11 240
+ 199 21
= 2460 0
= 2460 16
= 0 111
+ 199 20
= 0 2464
refl 1811
law 2466
subst 2465 1811 96 240 2467
refl 96
law 2469
subst 2463 96 1811 2468 2470
+ 0 2296
+ 1811 0
+ 2464 8
= 0 2474
= 2474 0
+ 2296 0
+ 20 199
+ 2478 8
= 2479 0
+ 8 1665
spec 35 111 2301
+ 20 2268
= 2483 28
spec 1538 0 1539
refl 2379
law 2486
subst 2484 112 1665 2485 2487
+ 2478 0
+ 20 1536
= 2489 2490
spec 2335 111 2336
spec 2491 0 2492
subst 2480 2379 2481 2488 2493
subst 2480 2481 2472 2482 2494
= 2474 16
spec 1538 8 1539
refl 2473
law 2498
subst 2496 1811 2296 2497 2499
subst 2476 2477 2472 2495 2500
subst 2475 2473 2472 2501 2499
+ 111 16
+ 199 1735
= 2504 0
+ 8 2464
= 2506 11
refl 2347
law 2508
subst 2507 1811 2296 2497 2509
spec 1642 0 1643
spec 1825 8 2511
subst 2505 2347 2472 2510 2512
= 2460 1536
refl 2378
law 2515
subst 2514 11 16 2076 2516
subst 2461 2503 2472 2513 2517
subst 2461 2472 2473 2502 2518
subst 2462 1811 96 2471 2519
subst 2461 97 20 2284 2520
mp 2458 2459 2521
intro 2522
mp 2457 240 2523
intro 2524
gen 2525
mp 100 240 2526
intro 2527
dne 2528
mp 2453 240 2529
intro 2530
gen 2531
mp 100 240 2532
intro 2533
dne 2534
intro 2535
intro 2536
gen 2537
gen 2538
gen 2539
mp 110 2449 2540
intro 2541
= 766 0
spec 90 1 240
= 1893 0
subst 2545 8 0 240 768
mp 2543 2544 2546
intro 2547
intro 2548
gen 2549
gen 2550
mp 95 2542 2551
intro 2552
spec 84 0 240
mp 6 2554 1700
intro 2555
gen 2556
mp 87 2553 2557
intro 2558
* 180 8
= 2560 0
* 0 21
* 8 180
= 2563 0
* 0 20
+ 2565 64
* 8 96
* 8 20
+ 2567 2568
= 2569 0
+ 70 64
+ 1496 2568
= 2572 1498
spec 66 0 240
spec 65 8 2574
refl 2571
law 2576
subst 2573 64 59 2575 2577
+ 0 2568
= 2569 2579
spec 65 20 2574
refl 2566
law 2582
subst 2580 2565 70 2581 2583
subst 2570 2571 77 2578 2584
* 8 97
+ 2567 59
= 2586 2587
spec 74 0 240
spec 73 20 2589
spec 2588 8 2590
subst 2564 2566 77 2585 2591
* 180 0
* 0 180
= 2593 2594
spec 66 21 240
spec 2595 0 2596
subst 2561 2562 77 2592 2597
gen 2598
gen 2599
gen 2600
mp 81 2559 2601
intro 2602
* 20 2045
* 20 147
+ 69 2605
= 2604 2606
imp 72 2607
all 2608
* 8 2
* 8 1
+ 59 2611
= 2610 2612
ind 72
* 20 766
= 2615 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2619 2620
* 20 1
= 0 2622
mul0 8
law 2624
refl 2611
law 2626
subst 2623 2611 1 2625 2627
refl 2618
law 2629
subst 2621 1 2611 2628 2630
= 0 2619
add0 59
law 2633
subst 2632 2618 59 2634 2630
subst 2617 2618 2612 2631 2635
= 2615 70
refl 2610
law 2638
subst 2637 2 0 951 2639
subst 2616 59 2612 2636 2640
mp 2613 2614 2641
* 96 2059
= 2643 0
* 20 12
s 21
* 96 2646
= 2647 0
+ 68 20
* 96 21
+ 2650 96
= 2651 0
+ 71 20
* 96 20
+ 2654 1496
+ 2655 96
= 2656 0
+ 70 20
+ 69 2658
+ 1496 96
+ 2654 2660
+ 2654 0
= 2661 2662
* 96 9
= 0 2664
mulS 20 0
law 2666
refl 2605
law 2668
subst 2665 2605 2658 2667 2669
refl 2659
law 2671
subst 2663 2658 2605 2670 2672
+ 2655 0
+ 2654 1498
= 2674 2675
* 111 96
+ 2677 8
+ 2678 0
+ 2677 11
= 2679 2680
all 2681
spec 26 69 240
spec 2682 70 2683
spec 2676 20 2684
subst 2657 2659 2606 2673 2685
= 2651 1741
refl 2649
law 2688
subst 2687 68 71 240 2689
subst 2652 2653 2606 2686 2690
mulS 20 11
law 2692
subst 2648 2649 2606 2691 2693
* 96 0
= 2643 2695
addS 8 0
law 2697
refl 2604
law 2699
subst 2696 2045 12 2698 2700
subst 2644 2645 2606 2694 2701
intro 2702
gen 2703
mp 2609 2642 2704
gen 2705
gen 2706
mp 75 2603 2707
intro 2708
* 8 147
* 147 8
= 2710 2711
imp 65 2712
all 2713
* 0 1
= 2715 51
ind 65
= 2611 0
= 0 318
refl 51
law 2720
subst 2719 51 1 797 2721
mul0 0
law 2723
subst 2718 1 51 2722 2724
mp 2716 2717 2725
* 20 9
= 2727 0
+ 59 8
+ 69 20
= 2730 0
+ 64 8
* 9 20
= 0 2733
spec 62 0 240
spec 61 8 2735
refl 2711
law 2737
subst 2734 2711 2732 2736 2738
= 2730 45
refl 2729
law 2741
subst 2740 59 64 240 2742
subst 2731 2732 2711 2739 2743
mulS 8 0
law 2745
subst 2728 2729 2711 2744 2746
intro 2747
gen 2748
mp 2714 2726 2749
gen 2750
mp 67 2709 2751
intro 2752
* 9 147
+ 2710 147
= 2754 2755
imp 61 2756
all 2757
* 147 1
+ 2715 1
= 2759 2760
ind 61
* 9 1
= 2763 0
+ 2611 1
= 0 2765
add0 2715
law 2767
refl 2760
law 2769
subst 2766 2760 2715 2768 2770
= 0 2611
refl 2715
law 2773
subst 2772 2715 1 2724 2774
subst 1121 2715 2760 2771 2775
mul0 147
law 2777
subst 2764 1 2760 2776 2778
mp 2761 2762 2779
* 130 9
= 2781 0
+ 58 9
* 130 8
+ 2784 130
= 2785 0
+ 60 9
+ 69 8
+ 2788 130
= 2789 0
+ 60 8
s 2791
+ 2788 20
s 2793
= 2794 0
+ 2729 0
s 2796
+ 2730 8
s 2798
= 2799 0
+ 2729 147
+ 2730 9
= 2802 2047
= 0 2727
refl 2710
law 2805
subst 2804 2710 2729 2746 2806
refl 2801
law 2808
subst 2803 2729 2710 2807 2809
= 0 2802
addS 2729 0
law 2812
subst 2811 2801 2797 2813 2809
subst 2800 2801 2755 2810 2814
= 2794 147
+ 2788 0
+ 2620 8
= 2817 2818
+ 2654 8
+ 2820 0
+ 2662 8
= 2821 2822
all 2823
spec 32 59 240
spec 2824 0 2825
spec 2819 8 2826
refl 2792
law 2828
subst 2816 2791 2796 2827 2829
subst 2795 2797 2755 2815 2830
addS 60 8
law 2832
subst 2790 2792 2755 2831 2833
= 2785 2051
refl 2783
law 2836
subst 2835 58 60 240 2837
subst 2786 2787 2755 2834 2838
mulS 9 0
law 2840
subst 2782 2783 2755 2839 2841
intro 2842
gen 2843
mp 2758 2780 2844
gen 2845
mp 63 2753 2846
intro 2847
* 54 147
= 2849 147
imp 56 2850
all 2851
* 54 1
= 2853 1
ind 56
mul0 54
law 2856
mp 2854 2855 2857
* 54 9
= 2859 0
+ 55 54
+ 308 54
= 2862 0
+ 55 1
s 2864
+ 308 1
s 2866
= 2867 0
s 55
s 308
= 2870 147
refl 2869
law 2872
subst 2871 55 0 240 2873
= 2867 147
add0 55
law 2876
refl 2865
law 2878
subst 2875 2864 55 2877 2879
subst 2868 2869 147 2874 2880
addS 55 1
law 2882
subst 2863 2865 147 2881 2883
mulS 54 0
law 2885
subst 2860 2861 147 2884 2886
intro 2887
gen 2888
mp 2852 2858 2889
mp 57 2848 2890
intro 2891
* 1 147
= 2893 1
imp 52 2894
all 2895
* 1 1
= 2897 1
ind 52
mul0 1
law 2900
mp 2898 2899 2901
* 1 9
= 2903 0
+ 318 1
= 2905 0
add0 51
law 2907
subst 2906 51 1 240 2908
mulS 1 0
law 2910
subst 2904 677 1 2909 2911
intro 2912
gen 2913
mp 2896 2902 2914
mp 53 2892 2915
intro 2916
= 97 28
= 96 20
imp 2918 2919
= 112 11
imp 2921 1378
all 2922
spec 43 20 240
spec 2923 8 2924
spec 2920 0 2925
= 119 0
= 2157 0
spec 17 8 1715
subst 2928 16 11 2929 240
subst 2927 45 11 2930 2200
mp 39 2926 2931
intro 2932
gen 2933
gen 2934
gen 2935
mp 50 2917 2936
intro 2937
+ 20 147
= 2939 2045
imp 2940 40
imp 41 2941
all 2942
= 766 2
imp 2944 88
ind 41
subst 2545 2 0 951 240
subst 179 766 0 2947 2066
intro 2948
mp 2945 2946 2949
= 2152 12
inj 28 11
law 2952
+ 96 9
= 2954 0
subst 2955 2045 12 2698 240
= 0 2954
addS 20 0
law 2958
refl 2939
law 2960
subst 2957 2939 2152 2959 2961
subst 2155 2939 12 2956 2962
mp 2951 2953 2963
mp 39 240 2964
intro 2965
intro 2966
gen 2967
mp 2943 2950 2968
gen 2969
gen 2970
mp 44 2938 2971
intro 2972
+ 96 21
= 2974 0
+ 180 8
= 2976 0
+ 1735 0
+ 1736 0
+ 20 97
= 2979 2980
spec 2335 20 2336
spec 2981 0 2982
= 2976 16
spec 2168 8 2169
refl 22
law 2986
subst 2984 21 1735 2985 2987
subst 2977 2978 34 2983 2988
= 0 2976
+ 180 0
+ 96 28
= 2991 2992
= 2473 2378
all 2994
spec 26 20 240
spec 2995 8 2996
spec 2993 0 2997
subst 2990 22 23 2998 2987
subst 2975 22 34 2989 2999
gen 3000
gen 3001
gen 3002
mp 38 2973 3003
intro 3004
+ 20 16
+ 119 20
= 0 3007
spec 2995 0 2996
spec 2334 8 3009
refl 29
law 3011
subst 3008 29 3006 3010 3012
= 2974 97
refl 23
law 3015
subst 3014 11 16 2076 3016
subst 2975 3006 29 3013 3017
subst 2977 23 29 3018 2998
gen 3019
gen 3020
gen 3021
mp 33 3005 3022
intro 3023
+ 21 147
+ 20 2045
= 3025 3026
imp 24 3027
all 3028
+ 11 1
+ 8 2
= 3030 3031
ind 24
+ 21 1
= 3034 0
= 21 28
= 0 766
refl 2
law 3038
subst 3037 2 0 951 3039
refl 11
law 3041
subst 3036 0 2 3040 3042
add0 11
law 3044
subst 3035 11 3031 3043 3045
mp 3032 3033 3046
+ 180 9
= 3048 0
s 22
s 2976
= 3051 0
s 23
s 2974
= 3054 0
+ 20 12
+ 96 2646
= 3057 97
= 0 2059
subst 3059 2045 12 2698 2121
refl 3056
law 3061
subst 3058 12 2045 3060 3062
= 0 3057
addS 20 11
law 3065
subst 3064 3056 3053 3066 3062
subst 3055 3056 3026 3063 3067
= 3051 147
refl 3050
law 3070
subst 3069 22 23 240 3071
subst 3052 3053 3026 3068 3072
addS 21 0
law 3074
subst 3049 3050 3026 3073 3075
intro 3076
gen 3077
mp 3029 3047 3078
gen 3079
gen 3080
mp 27 3024 3081
intro 3082
+ 147 8
= 2045 3084
imp 17 3085
all 3086
= 2 5
ind 17
= 0 760
refl 5
law 3091
subst 3090 5 0 1700 3092
subst 2543 0 5 3093 951
mp 3088 3089 3094
= 2646 0
s 16
+ 9 20
= 0 3098
spec 14 0 240
spec 13 8 3100
refl 3084
law 3102
subst 3099 3084 3097 3101 3103
= 2646 147
refl 12
law 3106
subst 3105 11 16 240 3107
subst 3096 3097 3084 3104 3108
subst 2060 12 3084 3109 2698
intro 3110
gen 3111
mp 3087 3095 3112
gen 3113
mp 19 3083 3114
intro 3115
+ 9 147
s 2045
= 3117 3118
imp 13 3119
all 3120
+ 147 1
= 3122 1718
ind 13
+ 9 1
= 3125 0
subst 2012 0 2 3040 2034
add0 147
law 3128
subst 3126 147 1718 3127 3129
mp 3123 3124 3130
+ 130 9
= 3132 0
s 10
s 2061
= 3135 0
s 12
s 2646
= 3138 147
refl 3137
law 3140
subst 3139 12 2045 3060 3141
= 3135 147
refl 3134
law 3144
subst 3143 10 12 240 3145
subst 3136 3137 3118 3142 3146
addS 9 0
law 3148
subst 3133 3134 3118 3147 3149
intro 3150
gen 3151
mp 3121 3131 3152
gen 3153
mp 15 3116 3154
intro 3155
+ 1 147
= 3157 147
imp 6 3158
all 3159
ind 6
mp 493 3161 774
+ 1 9
= 3163 0
s 5
s 760
= 3166 147
refl 3165
law 3168
subst 3167 5 0 240 3169
addS 1 0
law 3171
subst 3164 3165 147 3170 3172
intro 3173
gen 3174
mp 3160 3162 3175
mp 7 3156 3176
intro 3177
gen 951
mp 4 3178 3179"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n2) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ (n1 + (Nat.succ 0))) + n3) = (n2 + (Nat.succ 0))) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n2) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = n2)) → (∃ n3 : Nat, (((Nat.succ (n1 + (Nat.succ 0))) + n3) = (n2 + (Nat.succ 0)))))))))) :=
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
