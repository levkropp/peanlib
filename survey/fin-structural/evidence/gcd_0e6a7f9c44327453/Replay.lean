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
z
s 1
+ 0 2
v n0
+ 3 4
v n5
= 5 6
bot
imp 7 8
all 9
imp 10 8
v n2
+ 12 2
v n1
+ 13 14
v n4
= 15 16
imp 11 17
+ 6 4
= 19 3
imp 20 8
all 21
imp 22 8
= 14 1
imp 23 24
imp 25 8
imp 18 26
imp 27 8
+ 16 2
+ 29 4
= 30 6
imp 31 8
all 32
imp 33 8
= 5 16
imp 34 35
= 19 29
imp 37 8
all 38
imp 39 8
= 4 1
imp 40 41
imp 42 8
imp 36 43
imp 44 8
s 16
+ 46 4
= 47 6
imp 48 8
all 49
imp 50 8
s 0
+ 52 4
= 53 6
imp 54 8
all 55
imp 56 8
= 47 0
imp 58 8
all 59
imp 60 8
s 12
+ 62 4
= 63 14
imp 64 8
all 65
imp 66 8
imp 61 67
imp 57 68
imp 51 69
imp 45 70
imp 28 71
all 72
all 73
all 74
all 75
all 76"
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
= 28 96
imp 171 83
all 172
imp 173 83
imp 174 155
imp 101 145
imp 176 83
imp 175 177
imp 178 83
= 11 96
imp 180 83
all 181
imp 182 83
imp 179 183
all 184
all 185
all 186
= 10 20
imp 188 83
all 189
imp 190 83
imp 154 191
all 192
all 193
imp 166 83
imp 195 158
all 196
all 197
= 96 8
= 20 0
+ 96 20
= 201 11
imp 200 202
imp 199 203
all 204
all 205
all 206
all 207
+ 54 0
= 147 209
all 210
* 1 20
+ 212 0
= 8 213
imp 88 214
all 215
all 216
all 217
v n6
v n5
+ 219 220
= 221 20
+ 111 96
= 223 8
* 219 0
+ 225 111
* 220 0
+ 227 96
+ 226 228
+ 70 8
= 229 230
imp 224 231
imp 222 232
all 233
all 234
all 235
all 236
all 237
all 238
all 239
= 28 220
imp 241 83
all 242
imp 243 83
= 11 220
imp 245 83
all 246
imp 247 83
+ 96 54
+ 249 0
= 250 220
imp 251 83
all 252
imp 253 83
+ 20 54
+ 255 8
= 256 111
imp 254 257
+ 220 0
= 259 249
imp 260 83
all 261
imp 262 83
= 8 1
imp 263 264
+ 111 54
+ 266 0
= 267 220
imp 268 83
all 269
imp 270 83
= 250 111
imp 271 272
= 259 266
imp 274 83
all 275
imp 276 83
imp 277 145
imp 158 83
hyp
spec 193 0 280
spec 192 8 281
+ 96 220
+ 266 8
+ 283 284
+ 285 20
s 286
+ 287 0
= 288 286
imp 289 83
all 290
imp 291 83
+ 20 111
+ 293 250
+ 294 8
spec 143 295 280
s 111
+ 249 20
+ 297 298
+ 299 220
+ 300 8
+ 301 0
= 302 286
imp 303 83
all 304
imp 305 83
= 288 301
imp 307 83
all 308
imp 309 83
+ 111 219
+ 220 54
+ 312 20
+ 311 313
+ 314 96
s 315
+ 316 0
s 220
+ 266 96
+ 318 319
+ 320 219
+ 321 20
= 317 322
imp 323 83
all 324
imp 325 83
+ 322 0
= 327 8
imp 328 83
all 329
imp 330 83
= 317 8
imp 332 83
all 333
imp 334 83
imp 331 335
imp 326 336
v n7
+ 220 338
+ 219 54
+ 340 96
+ 339 341
+ 342 111
s 343
+ 344 0
= 345 20
imp 346 83
all 347
imp 348 83
= 345 8
imp 350 83
all 351
imp 352 83
imp 92 353
imp 349 354
all 355
s 96
+ 357 256
+ 358 111
+ 359 0
s 295
spec 109 361 280
spec 356 360 362
spec 337 295 363
+ 361 1
= 365 360
spec 308 1 280
+ 287 1
= 368 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 373 374
+ 372 375
+ 371 376
+ 370 377
+ 55 378
= 0 301
= 301 0
+ 51 378
* 1 8
* 1 96
* 1 111
+ 385 1
+ 384 386
+ 212 387
+ 383 388
+ 55 389
+ 382 390
+ 378 389
= 392 378
+ 1 54
= 394 54
* 54 220
+ 396 374
+ 373 397
+ 372 398
+ 371 399
* 1 220
+ 401 1
+ 385 402
+ 384 403
+ 212 404
+ 400 405
= 406 400
+ 51 400
+ 55 405
+ 408 409
+ 55 400
= 410 411
imp 407 412
imp 395 413
* 54 219
+ 415 374
+ 396 416
+ 373 417
+ 372 418
* 1 219
+ 420 1
+ 401 421
+ 385 422
+ 384 423
+ 419 424
= 425 8
+ 51 419
+ 55 424
+ 427 428
+ 55 8
= 429 430
imp 426 431
imp 395 432
all 433
= 394 20
* 54 338
+ 436 374
+ 415 437
+ 396 438
+ 373 439
* 1 338
+ 441 1
+ 420 442
+ 401 443
+ 385 444
+ 440 445
= 446 8
+ 51 440
+ 55 445
+ 448 449
= 450 230
imp 447 451
imp 435 452
all 453
all 454
v n8
* 54 456
+ 457 374
+ 436 458
+ 415 459
+ 396 460
+ 461 96
= 462 8
+ 51 461
+ 55 96
+ 464 465
= 466 230
imp 463 467
imp 435 468
all 469
all 470
all 471
+ 51 111
+ 473 465
= 474 230
imp 224 475
imp 435 476
all 477
all 478
all 479
all 480
+ 1 220
= 482 20
+ 473 228
= 484 230
imp 224 485
imp 483 486
all 487
all 488
all 489
all 490
all 491
spec 239 1 280
spec 492 54 493
spec 481 378 494
spec 472 389 495
spec 455 54 496
spec 434 378 497
spec 414 0 498
spec 6 54 280
mp 395 499 500
+ 377 388
= 502 377
+ 54 1
= 504 54
+ 399 404
= 506 399
+ 55 399
+ 51 404
+ 508 509
= 510 508
imp 507 511
imp 505 512
+ 418 423
= 514 8
+ 55 418
+ 51 423
+ 516 517
= 518 430
imp 515 519
imp 505 520
all 521
= 504 20
+ 439 444
= 524 8
+ 55 439
+ 51 444
+ 526 527
= 528 230
imp 525 529
imp 523 530
all 531
all 532
+ 460 96
= 534 8
+ 55 460
+ 51 96
+ 536 537
= 538 230
imp 535 539
imp 523 540
all 541
all 542
all 543
+ 55 111
+ 545 537
= 546 230
imp 224 547
imp 523 548
all 549
all 550
all 551
all 552
+ 54 220
= 554 20
+ 545 228
= 556 230
imp 224 557
imp 555 558
all 559
all 560
all 561
all 562
all 563
spec 239 54 280
spec 564 1 565
spec 553 377 566
spec 544 388 567
spec 533 54 568
spec 522 377 569
spec 513 8 570
spec 3 54 280
mp 505 571 572
+ 376 387
= 574 376
+ 398 403
= 576 398
+ 55 398
+ 51 403
+ 578 579
= 580 578
imp 577 581
imp 505 582
+ 417 422
= 584 8
+ 55 417
+ 51 422
+ 586 587
= 588 430
imp 585 589
imp 505 590
all 591
+ 438 443
= 593 8
+ 55 438
+ 51 443
+ 595 596
= 597 230
imp 594 598
imp 523 599
all 600
all 601
+ 459 96
= 603 8
+ 55 459
+ 605 537
= 606 230
imp 604 607
imp 523 608
all 609
all 610
all 611
spec 553 376 566
spec 612 387 613
spec 602 54 614
spec 592 376 615
spec 583 20 616
mp 505 617 572
+ 375 386
= 619 375
+ 397 402
= 621 397
+ 55 397
+ 51 402
+ 623 624
= 625 623
imp 622 626
imp 505 627
+ 416 421
= 629 8
+ 55 416
+ 51 421
+ 631 632
= 633 430
imp 630 634
imp 505 635
all 636
+ 437 442
= 638 8
+ 55 437
+ 51 442
+ 640 641
= 642 230
imp 639 643
imp 523 644
all 645
all 646
+ 458 96
= 648 8
+ 55 458
+ 650 537
= 651 230
imp 649 652
imp 523 653
all 654
all 655
all 656
spec 553 375 566
spec 657 386 658
spec 647 54 659
spec 637 375 660
spec 628 96 661
mp 505 662 572
+ 374 1
= 664 374
+ 55 374
+ 51 1
+ 666 667
= 668 666
imp 665 669
imp 505 670
= 664 8
= 668 430
imp 672 673
imp 505 674
all 675
= 668 230
imp 672 677
imp 523 678
all 679
all 680
+ 374 96
= 682 8
+ 666 537
= 684 230
imp 683 685
imp 523 686
all 687
all 688
all 689
spec 553 374 566
spec 690 1 691
spec 681 54 692
spec 676 374 693
spec 671 111 694
mp 505 695 572
spec 3 374 280
mp 665 696 697
mp 620 663 698
mp 575 618 699
mp 503 573 700
mp 393 501 701
= 0 390
= 359 382
+ 383 400
= 300 705
+ 705 0
= 301 707
imp 88 708
imp 706 709
= 321 8
= 322 11
imp 200 712
imp 711 713
all 714
s 219
+ 312 111
+ 716 717
+ 718 338
= 719 8
+ 719 20
= 721 11
imp 200 722
imp 720 723
all 724
all 725
spec 207 359 280
spec 726 0 727
spec 715 382 728
spec 710 390 729
= 300 0
+ 385 374
+ 372 732
+ 371 733
+ 370 734
+ 51 735
+ 373 1
+ 384 737
+ 212 738
+ 383 739
+ 51 740
+ 736 741
+ 735 740
= 743 378
+ 1 1
= 745 1
+ 401 374
+ 373 747
+ 372 748
+ 371 749
+ 396 1
+ 385 751
+ 384 752
+ 212 753
+ 750 754
= 755 400
+ 51 750
+ 51 754
+ 757 758
= 759 408
imp 756 760
imp 746 761
+ 420 374
+ 396 763
+ 373 764
+ 372 765
+ 415 1
+ 401 767
+ 385 768
+ 384 769
+ 766 770
= 771 8
+ 51 766
+ 51 770
+ 773 774
+ 51 8
= 775 776
imp 772 777
imp 746 778
all 779
= 745 20
+ 441 374
+ 415 782
+ 396 783
+ 373 784
+ 436 1
+ 420 786
+ 401 787
+ 385 788
+ 785 789
= 790 8
+ 51 785
+ 51 789
+ 792 793
= 794 230
imp 791 795
imp 781 796
all 797
all 798
* 1 456
+ 800 374
+ 436 801
+ 415 802
+ 396 803
+ 804 96
= 805 8
+ 51 804
+ 807 537
= 808 230
imp 806 809
imp 781 810
all 811
all 812
all 813
+ 473 537
= 815 230
imp 224 816
imp 781 817
all 818
all 819
all 820
all 821
spec 492 1 493
spec 822 735 823
spec 814 740 824
spec 799 1 825
spec 780 378 826
spec 762 0 827
spec 3 1 280
mp 746 828 829
+ 734 739
= 831 377
+ 749 753
= 833 399
+ 55 749
+ 51 753
+ 835 836
= 837 508
imp 834 838
imp 505 839
+ 765 769
= 841 8
+ 55 765
+ 51 769
+ 843 844
= 845 430
imp 842 846
imp 505 847
all 848
+ 784 788
= 850 8
+ 55 784
+ 51 788
+ 852 853
= 854 230
imp 851 855
imp 523 856
all 857
all 858
+ 803 96
= 860 8
+ 55 803
+ 862 537
= 863 230
imp 861 864
imp 523 865
all 866
all 867
all 868
spec 553 734 566
spec 869 739 870
spec 859 54 871
spec 849 377 872
spec 840 8 873
mp 505 874 572
+ 733 738
= 876 376
+ 748 752
= 878 398
+ 55 748
+ 51 752
+ 880 881
= 882 578
imp 879 883
imp 505 884
+ 764 768
= 886 8
+ 55 764
+ 51 768
+ 888 889
= 890 430
imp 887 891
imp 505 892
all 893
+ 783 787
= 895 8
+ 55 783
+ 51 787
+ 897 898
= 899 230
imp 896 900
imp 523 901
all 902
all 903
+ 802 96
= 905 8
+ 55 802
+ 907 537
= 908 230
imp 906 909
imp 523 910
all 911
all 912
all 913
spec 553 733 566
spec 914 738 915
spec 904 54 916
spec 894 376 917
spec 885 20 918
mp 505 919 572
+ 732 737
= 921 375
+ 747 751
= 923 397
+ 55 747
+ 51 751
+ 925 926
= 927 623
imp 924 928
imp 505 929
+ 763 767
= 931 8
+ 55 763
+ 51 767
+ 933 934
= 935 430
imp 932 936
imp 505 937
all 938
+ 782 786
= 940 8
+ 55 782
+ 51 786
+ 942 943
= 944 230
imp 941 945
imp 523 946
all 947
all 948
+ 801 96
= 950 8
+ 55 801
+ 952 537
= 953 230
imp 951 954
imp 523 955
all 956
all 957
all 958
spec 553 732 566
spec 959 737 960
spec 949 54 961
spec 939 375 962
spec 930 96 963
mp 505 964 572
+ 51 374
+ 55 1
+ 966 967
= 968 666
imp 665 969
imp 395 970
= 968 430
imp 672 972
imp 395 973
all 974
= 968 230
imp 672 976
imp 435 977
all 978
all 979
+ 966 465
= 981 230
imp 683 982
imp 435 983
all 984
all 985
all 986
spec 481 374 494
spec 987 1 988
spec 980 54 989
spec 975 374 990
spec 971 111 991
mp 395 992 500
mp 665 993 697
mp 922 965 994
mp 877 920 995
mp 832 875 996
mp 744 830 997
= 111 741
= 358 736
+ 383 750
= 299 1001
= 220 0
+ 1001 0
= 300 1004
imp 1003 1005
imp 1002 1006
= 320 8
= 219 0
= 321 11
imp 1009 1010
imp 1008 1011
all 1012
= 718 8
+ 718 20
= 1015 11
imp 200 1016
imp 1014 1017
all 1018
all 1019
spec 207 358 280
spec 1020 111 1021
spec 1013 736 1022
spec 1007 741 1023
= 299 0
+ 385 54
+ 372 1026
+ 212 1027
+ 383 1028
+ 51 1029
+ 384 1026
+ 371 1031
+ 370 1032
+ 51 1033
+ 1030 1034
+ 1029 1033
= 1036 735
+ 401 54
+ 373 1038
+ 384 1039
+ 212 1040
+ 385 1038
+ 372 1042
+ 371 1043
+ 1041 1044
= 1045 750
+ 51 1041
+ 51 1044
+ 1047 1048
= 1049 757
imp 1046 1050
imp 746 1051
+ 420 54
+ 396 1053
+ 385 1054
+ 384 1055
+ 401 1053
+ 373 1057
+ 372 1058
+ 1056 1059
= 1060 8
+ 51 1056
+ 51 1059
+ 1062 1063
= 1064 776
imp 1061 1065
imp 746 1066
all 1067
+ 441 54
+ 415 1069
+ 401 1070
+ 385 1071
+ 420 1069
+ 396 1073
+ 373 1074
+ 1072 1075
= 1076 8
+ 51 1072
+ 51 1075
+ 1078 1079
= 1080 230
imp 1077 1081
imp 781 1082
all 1083
all 1084
+ 800 54
+ 436 1086
+ 420 1087
+ 401 1088
+ 1089 96
= 1090 8
+ 51 1089
+ 1092 537
= 1093 230
imp 1091 1094
imp 781 1095
all 1096
all 1097
all 1098
spec 822 1029 823
spec 1099 1033 1100
spec 1085 1 1101
spec 1068 735 1102
spec 1052 0 1103
mp 746 1104 829
+ 1028 1032
= 1106 734
+ 1040 1043
= 1108 749
+ 51 1040
+ 55 1043
+ 1110 1111
= 1112 835
imp 1109 1113
imp 395 1114
+ 1055 1058
= 1116 8
+ 51 1055
+ 55 1058
+ 1118 1119
= 1120 430
imp 1117 1121
imp 395 1122
all 1123
+ 1071 1074
= 1125 8
+ 51 1071
+ 55 1074
+ 1127 1128
= 1129 230
imp 1126 1130
imp 435 1131
all 1132
all 1133
+ 1088 96
= 1135 8
+ 51 1088
+ 1137 465
= 1138 230
imp 1136 1139
imp 435 1140
all 1141
all 1142
all 1143
spec 481 1028 494
spec 1144 1032 1145
spec 1134 54 1146
spec 1124 734 1147
spec 1115 8 1148
mp 395 1149 500
+ 1027 1031
= 1151 733
+ 1039 1042
= 1153 748
+ 51 1039
+ 55 1042
+ 1155 1156
= 1157 880
imp 1154 1158
imp 395 1159
+ 1054 1057
= 1161 8
+ 51 1054
+ 55 1057
+ 1163 1164
= 1165 430
imp 1162 1166
imp 395 1167
all 1168
+ 1070 1073
= 1170 8
+ 51 1070
+ 55 1073
+ 1172 1173
= 1174 230
imp 1171 1175
imp 435 1176
all 1177
all 1178
+ 1087 96
= 1180 8
+ 51 1087
+ 1182 465
= 1183 230
imp 1181 1184
imp 435 1185
all 1186
all 1187
all 1188
spec 481 1027 494
spec 1189 1031 1190
spec 1179 54 1191
spec 1169 733 1192
spec 1160 20 1193
mp 395 1194 500
+ 1026 1026
= 1196 732
+ 1038 1038
= 1198 747
+ 55 1038
+ 51 1038
+ 1200 1201
= 1202 925
imp 1199 1203
imp 505 1204
+ 1053 1053
= 1206 8
+ 55 1053
+ 51 1053
+ 1208 1209
= 1210 430
imp 1207 1211
imp 505 1212
all 1213
+ 1069 1069
= 1215 8
+ 55 1069
+ 51 1069
+ 1217 1218
= 1219 230
imp 1216 1220
imp 523 1221
all 1222
all 1223
+ 1086 96
= 1225 8
+ 55 1086
+ 1227 537
= 1228 230
imp 1226 1229
imp 523 1230
all 1231
all 1232
all 1233
spec 553 1026 566
spec 1234 1026 1235
spec 1224 54 1236
spec 1214 732 1237
spec 1205 96 1238
mp 505 1239 572
+ 54 54
= 1241 374
+ 51 54
+ 1243 1243
= 1244 966
imp 1242 1245
imp 746 1246
= 1241 8
= 1244 776
imp 1248 1249
imp 746 1250
all 1251
= 1244 230
imp 1248 1253
imp 781 1254
all 1255
all 1256
+ 54 96
= 1258 8
+ 1243 537
= 1260 230
imp 1259 1261
imp 781 1262
all 1263
all 1264
all 1265
spec 822 54 823
spec 1266 54 1267
spec 1257 1 1268
spec 1252 374 1269
spec 1247 111 1270
mp 746 1271 829
= 1241 0
s 504
= 1274 147
refl 1274
law 1276
subst 1275 504 54 572 1277
addS 54 1
law 1279
subst 1273 1274 374 1278 1280
mp 1242 1272 1281
mp 1197 1240 1282
mp 1152 1195 1283
mp 1107 1150 1284
mp 1037 1105 1285
= 256 1034
= 357 1030
+ 383 1041
= 297 1289
= 298 0
+ 1289 0
= 299 1292
imp 1291 1293
imp 1290 1294
= 318 8
= 319 0
= 320 11
imp 1297 1298
imp 1296 1299
all 1300
= 716 8
+ 716 20
= 1303 11
imp 200 1304
imp 1302 1305
all 1306
all 1307
spec 207 357 280
spec 1308 256 1309
spec 1301 1030 1310
spec 1295 1034 1311
= 297 0
+ 54 111
= 1314 0
+ 212 1031
+ 383 1316
+ 51 1317
+ 372 386
+ 212 1319
+ 383 1320
+ 51 1321
+ 1318 1322
+ 1317 1321
= 1324 1029
+ 384 1042
+ 212 1326
+ 373 402
+ 384 1328
+ 212 1329
+ 1327 1330
= 1331 1041
+ 51 1327
+ 51 1330
+ 1333 1334
= 1335 1047
imp 1332 1336
imp 746 1337
+ 385 1057
+ 384 1339
+ 396 421
+ 385 1341
+ 384 1342
+ 1340 1343
= 1344 8
+ 51 1340
+ 51 1343
+ 1346 1347
= 1348 776
imp 1345 1349
imp 746 1350
all 1351
+ 401 1073
+ 385 1353
+ 415 442
+ 401 1355
+ 385 1356
+ 1354 1357
= 1358 8
+ 51 1354
+ 51 1357
+ 1360 1361
= 1362 230
imp 1359 1363
imp 781 1364
all 1365
all 1366
+ 441 1086
+ 420 1368
+ 401 1369
+ 1370 96
= 1371 8
+ 51 1370
+ 1373 537
= 1374 230
imp 1372 1375
imp 781 1376
all 1377
all 1378
all 1379
spec 822 1317 823
spec 1380 1321 1381
spec 1367 1 1382
spec 1352 1029 1383
spec 1338 0 1384
mp 746 1385 829
+ 1316 1320
= 1387 1028
+ 1326 1329
= 1389 1040
+ 51 1326
+ 51 1329
+ 1391 1392
= 1393 1110
imp 1390 1394
imp 746 1395
+ 1339 1342
= 1397 8
+ 51 1339
+ 51 1342
+ 1399 1400
= 1401 776
imp 1398 1402
imp 746 1403
all 1404
+ 1353 1356
= 1406 8
+ 51 1353
+ 51 1356
+ 1408 1409
= 1410 230
imp 1407 1411
imp 781 1412
all 1413
all 1414
+ 1369 96
= 1416 8
+ 51 1369
+ 1418 537
= 1419 230
imp 1417 1420
imp 781 1421
all 1422
all 1423
all 1424
spec 822 1316 823
spec 1425 1320 1426
spec 1415 1 1427
spec 1405 1028 1428
spec 1396 8 1429
mp 746 1430 829
+ 1031 1319
= 1432 1027
+ 1042 1328
= 1434 1039
+ 51 1042
+ 51 1328
+ 1436 1437
= 1438 1155
imp 1435 1439
imp 746 1440
+ 1057 1341
= 1442 8
+ 51 1057
+ 51 1341
+ 1444 1445
= 1446 776
imp 1443 1447
imp 746 1448
all 1449
+ 1073 1355
= 1451 8
+ 51 1073
+ 51 1355
+ 1453 1454
= 1455 230
imp 1452 1456
imp 781 1457
all 1458
all 1459
+ 1368 96
= 1461 8
+ 51 1368
+ 1463 537
= 1464 230
imp 1462 1465
imp 781 1466
all 1467
all 1468
all 1469
spec 822 1031 823
spec 1470 1319 1471
spec 1460 1 1472
spec 1450 1027 1473
spec 1441 20 1474
mp 746 1475 829
+ 1026 386
= 1477 1026
+ 1038 402
= 1479 1038
+ 55 402
+ 1201 1481
= 1482 1200
imp 1480 1483
imp 395 1484
+ 1053 421
= 1486 8
+ 55 421
+ 1209 1488
= 1489 430
imp 1487 1490
imp 395 1491
all 1492
+ 1069 442
= 1494 8
+ 55 442
+ 1218 1496
= 1497 230
imp 1495 1498
imp 435 1499
all 1500
all 1501
+ 51 1086
+ 1503 465
= 1504 230
imp 1226 1505
imp 435 1506
all 1507
all 1508
all 1509
spec 481 1026 494
spec 1510 386 1511
spec 1502 54 1512
spec 1493 1026 1513
spec 1485 96 1514
mp 395 1515 500
+ 1243 667
= 1517 1243
imp 505 1518
imp 746 1519
= 504 8
= 1517 776
imp 1521 1522
imp 746 1523
all 1524
= 1517 230
imp 1521 1526
imp 781 1527
all 1528
all 1529
spec 1266 1 1267
spec 1530 1 1531
spec 1525 54 1532
spec 1520 111 1533
mp 746 1534 829
mp 505 1535 572
mp 1478 1516 1536
mp 1433 1476 1537
mp 1388 1431 1538
mp 1325 1386 1539
= 96 1322
= 54 1318
+ 383 1327
= 54 1543
= 111 0
+ 1543 0
= 1314 1546
imp 1545 1547
imp 1544 1548
= 54 8
= 554 11
imp 1003 1551
imp 1550 1552
all 1553
+ 54 20
= 1555 11
imp 200 1556
imp 1550 1557
all 1558
all 1559
spec 207 54 280
spec 1560 96 1561
spec 1554 1318 1562
spec 1549 1322 1563
= 54 1317
= 54 0
+ 383 0
= 54 1567
imp 1566 1568
spec 217 0 280
spec 216 54 1570
spec 1569 1317 1571
= 54 1316
= 54 213
imp 1566 1574
+ 384 0
= 8 1576
imp 88 1577
all 1578
spec 217 8 280
spec 1579 54 1580
spec 1575 1316 1581
= 54 1031
= 54 1576
imp 1566 1584
+ 385 0
= 8 1586
imp 88 1587
all 1588
spec 217 20 280
spec 1589 54 1590
spec 1585 1031 1591
= 54 1026
= 54 1586
imp 1566 1594
+ 401 0
= 8 1596
imp 88 1597
all 1598
spec 217 96 280
spec 1599 54 1600
spec 1595 1026 1601
= 54 54
= 54 1596
imp 1566 1604
+ 420 0
= 8 1606
imp 88 1607
all 1608
spec 217 111 280
spec 1609 54 1610
spec 1605 54 1611
refl 54
law 1613
mp 1603 1612 1614
mp 1593 1602 1615
mp 1583 1592 1616
mp 1573 1582 1617
mp 1565 1572 1618
mp 1542 1564 1619
+ 383 1330
= 0 1621
= 1621 0
+ 1 96
spec 6 96 280
+ 1 1321
+ 1 1330
= 1627 5
= 1330 0
+ 1 1320
+ 1 1329
= 1631 5
= 1329 0
+ 1 1319
+ 1 1328
= 1635 5
= 1328 0
+ 96 1
add0 96
law 1639
+ 96 386
+ 111 402
= 1642 112
= 402 0
add0 1
law 1645
= 402 2
spec 52 111 280
refl 386
law 1649
subst 1647 385 1 1648 1650
subst 1644 745 1 1646 1651
refl 1641
law 1653
subst 1643 386 1 1652 1654
+ 0 402
= 1328 1656
spec 56 96 280
refl 1319
law 1659
subst 1657 372 96 1658 1660
subst 1637 1641 1638 1655 1661
subst 1637 1638 96 1640 1662
refl 1634
law 1664
subst 1636 1319 96 1663 1665
+ 0 1328
= 1329 1667
spec 52 20 280
refl 1320
law 1670
subst 1668 212 1 1669 1671
subst 1633 1634 1624 1666 1672
subst 1633 1624 96 1625 1673
refl 1630
law 1675
subst 1632 1320 96 1674 1676
+ 0 1329
= 1330 1678
spec 52 8 280
refl 1321
law 1681
subst 1679 383 1 1680 1682
subst 1629 1630 1624 1677 1683
subst 1629 1624 96 1625 1684
refl 1626
law 1686
subst 1628 1321 96 1685 1687
+ 0 1330
= 1621 1689
spec 52 0 280
refl 1322
law 1692
subst 1690 51 1 1691 1693
subst 1623 1626 1624 1688 1694
subst 1623 1624 96 1625 1695
subst 1622 1322 96 1696 1693
mp 1541 1620 1697
subst 1315 1323 1030 1540 1698
spec 210 96 280
subst 1313 1258 1030 1699 1700
mp 1288 1312 1701
+ 383 1032
+ 51 1703
+ 370 388
+ 51 1705
+ 1704 1706
+ 1703 1705
= 1708 1033
+ 212 1043
+ 371 404
+ 1710 1711
= 1712 1044
+ 51 1710
+ 51 1711
+ 1714 1715
= 1716 1048
imp 1713 1717
imp 746 1718
+ 384 1058
+ 372 423
+ 1720 1721
= 1722 8
+ 51 1720
+ 51 1721
+ 1724 1725
= 1726 776
imp 1723 1727
imp 746 1728
all 1729
+ 385 1074
+ 373 444
+ 1731 1732
= 1733 8
+ 51 1731
+ 51 1732
+ 1735 1736
= 1737 230
imp 1734 1738
imp 781 1739
all 1740
all 1741
+ 415 1368
+ 401 1743
+ 1744 96
= 1745 8
+ 51 1744
+ 1747 537
= 1748 230
imp 1746 1749
imp 781 1750
all 1751
all 1752
all 1753
spec 822 1703 823
spec 1754 1705 1755
spec 1742 1 1756
spec 1730 1033 1757
spec 1719 0 1758
mp 746 1759 829
+ 1032 388
= 1761 1032
+ 1043 404
= 1763 1043
+ 51 1043
+ 55 404
+ 1765 1766
= 1767 1111
imp 1764 1768
imp 395 1769
+ 1058 423
= 1771 8
+ 51 1058
+ 55 423
+ 1773 1774
= 1775 430
imp 1772 1776
imp 395 1777
all 1778
+ 1074 444
= 1780 8
+ 51 1074
+ 55 444
+ 1782 1783
= 1784 230
imp 1781 1785
imp 435 1786
all 1787
all 1788
+ 1743 96
= 1790 8
+ 51 1743
+ 1792 465
= 1793 230
imp 1791 1794
imp 435 1795
all 1796
all 1797
all 1798
spec 481 1032 494
spec 1799 388 1800
spec 1789 54 1801
spec 1779 1032 1802
spec 1770 8 1803
mp 395 1804 500
+ 1031 387
= 1806 1031
+ 1042 403
= 1808 1042
+ 1156 579
= 1810 1156
imp 1809 1811
imp 505 1812
+ 1057 422
= 1814 8
+ 1164 587
= 1816 430
imp 1815 1817
imp 505 1818
all 1819
+ 1073 443
= 1821 8
+ 1173 596
= 1823 230
imp 1822 1824
imp 523 1825
all 1826
all 1827
+ 55 1368
+ 1829 537
= 1830 230
imp 1462 1831
imp 523 1832
all 1833
all 1834
all 1835
spec 553 1031 566
spec 1836 387 1837
spec 1828 54 1838
spec 1820 1031 1839
spec 1813 20 1840
mp 505 1841 572
+ 1201 624
= 1843 1201
imp 1480 1844
imp 746 1845
+ 1209 632
= 1847 776
imp 1487 1848
imp 746 1849
all 1850
+ 1218 641
= 1852 230
imp 1495 1853
imp 781 1854
all 1855
all 1856
+ 1503 537
= 1858 230
imp 1226 1859
imp 781 1860
all 1861
all 1862
all 1863
spec 822 1026 823
spec 1864 386 1865
spec 1857 1 1866
spec 1851 1026 1867
spec 1846 96 1868
mp 746 1869 829
mp 1478 1870 1536
mp 1807 1842 1871
mp 1762 1805 1872
mp 1709 1760 1873
= 8 1706
= 255 1704
+ 383 1710
= 249 1877
+ 1877 0
= 298 1879
imp 200 1880
imp 1878 1881
= 266 8
= 96 0
= 319 11
imp 1884 1885
imp 1883 1886
all 1887
= 312 8
= 313 11
imp 200 1890
imp 1889 1891
all 1892
all 1893
spec 207 255 280
spec 1894 8 1895
spec 1888 1704 1896
spec 1882 1706 1897
= 249 0
+ 371 387
+ 383 1900
+ 51 1901
+ 1902 1318
+ 1901 1317
= 1904 1703
+ 372 403
+ 212 1906
+ 1907 1327
= 1908 1710
+ 51 1907
+ 1910 1333
= 1911 1714
imp 1909 1912
imp 746 1913
+ 373 422
+ 384 1915
+ 1916 1340
= 1917 8
+ 51 1916
+ 1919 1346
= 1920 776
imp 1918 1921
imp 746 1922
all 1923
+ 396 443
+ 385 1925
+ 1926 1354
= 1927 8
+ 51 1926
+ 1929 1360
= 1930 230
imp 1928 1931
imp 781 1932
all 1933
all 1934
+ 800 1
+ 441 1936
+ 415 1937
+ 401 1938
+ 1939 96
= 1940 8
+ 51 1939
+ 1942 537
= 1943 230
imp 1941 1944
imp 781 1945
all 1946
all 1947
all 1948
spec 822 1901 823
spec 1949 1317 1950
spec 1935 1 1951
spec 1924 1703 1952
spec 1914 0 1953
mp 746 1954 829
+ 1900 1316
= 1956 1032
+ 1906 1326
= 1958 1043
+ 51 1906
+ 1960 1391
= 1961 1765
imp 1959 1962
imp 746 1963
+ 1915 1339
= 1965 8
+ 51 1915
+ 1967 1399
= 1968 776
imp 1966 1969
imp 746 1970
all 1971
+ 1925 1353
= 1973 8
+ 51 1925
+ 1975 1408
= 1976 230
imp 1974 1977
imp 781 1978
all 1979
all 1980
+ 1938 96
= 1982 8
+ 51 1938
+ 1984 537
= 1985 230
imp 1983 1986
imp 781 1987
all 1988
all 1989
all 1990
spec 822 1900 823
spec 1991 1316 1992
spec 1981 1 1993
spec 1972 1032 1994
spec 1964 8 1995
mp 746 1996 829
+ 387 1031
= 1998 1031
+ 403 1042
= 2000 1042
+ 55 403
+ 2002 1436
= 2003 1156
imp 2001 2004
imp 505 2005
+ 422 1057
= 2007 8
+ 55 422
+ 2009 1444
= 2010 430
imp 2008 2011
imp 505 2012
all 2013
+ 443 1073
= 2015 8
+ 55 443
+ 2017 1453
= 2018 230
imp 2016 2019
imp 523 2020
all 2021
all 2022
+ 1937 96
= 2024 8
+ 55 1937
+ 2026 537
= 2027 230
imp 2025 2028
imp 523 2029
all 2030
all 2031
all 2032
spec 553 387 566
spec 2033 1031 2034
spec 2023 54 2035
spec 2014 1031 2036
spec 2006 20 2037
mp 505 2038 572
+ 386 1026
= 2040 1026
+ 402 1038
= 2042 1038
+ 624 1201
= 2044 1201
imp 2043 2045
imp 746 2046
+ 421 1053
= 2048 8
+ 632 1209
= 2050 776
imp 2049 2051
imp 746 2052
all 2053
+ 442 1069
= 2055 8
+ 641 1218
= 2057 230
imp 2056 2058
imp 781 2059
all 2060
all 2061
+ 1936 96
= 2063 8
+ 51 1936
+ 2065 537
= 2066 230
imp 2064 2067
imp 781 2068
all 2069
all 2070
all 2071
spec 822 386 823
spec 2072 1026 2073
spec 2062 1 2074
spec 2054 1026 2075
spec 2047 96 2076
mp 746 2077 829
+ 667 1243
= 2079 1243
imp 395 2080
imp 746 2081
= 394 8
= 2079 776
imp 2083 2084
imp 746 2085
all 2086
= 2079 230
imp 2083 2088
imp 781 2089
all 2090
all 2091
= 1624 8
+ 667 537
= 2094 230
imp 2093 2095
imp 781 2096
all 2097
all 2098
all 2099
spec 822 1 823
spec 2100 54 2101
spec 2092 1 2102
spec 2087 54 2103
spec 2082 111 2104
mp 746 2105 829
mp 395 2106 500
mp 2041 2078 2107
mp 1999 2039 2108
mp 1957 1997 2109
mp 1905 1955 2110
= 20 1902
+ 383 1907
= 96 2113
+ 2113 0
= 249 2115
imp 1566 2116
imp 2114 2117
= 111 8
= 266 11
imp 1566 2120
imp 2119 2121
all 2122
= 220 8
+ 220 20
= 2125 11
imp 200 2126
imp 2124 2127
all 2128
all 2129
spec 207 20 280
spec 2130 54 2131
spec 2123 1902 2132
spec 2118 1318 2133
= 0 2113
= 2113 0
+ 1 20
spec 6 20 280
+ 1 1901
+ 1 1907
= 2140 5
= 1907 0
+ 1 1900
+ 1 1906
= 2144 5
= 1906 0
+ 20 1
add0 20
law 2148
+ 20 387
+ 96 403
= 2151 97
= 403 0
+ 1 386
+ 1 402
= 2155 5
refl 2154
law 2157
subst 2156 386 1 1652 2158
= 403 1656
spec 52 96 280
refl 387
law 2162
subst 2160 384 1 2161 2163
subst 2153 2154 745 2159 2164
subst 2153 745 1 1646 2165
refl 2150
law 2167
subst 2152 387 1 2166 2168
+ 0 403
= 1906 2170
spec 56 20 280
refl 1900
law 2173
subst 2171 371 20 2172 2174
subst 2146 2150 2147 2169 2175
subst 2146 2147 20 2149 2176
refl 2143
law 2178
subst 2145 1900 20 2177 2179
+ 0 1906
= 1907 2181
refl 1901
law 2183
subst 2182 383 1 1680 2184
subst 2142 2143 2137 2180 2185
subst 2142 2137 20 2138 2186
refl 2139
law 2188
subst 2141 1901 20 2187 2189
+ 0 1907
= 2113 2191
refl 1902
law 2193
subst 2192 51 1 1691 2194
subst 2136 2139 2137 2190 2195
subst 2136 2137 20 2138 2196
subst 2135 1902 20 2197 2194
mp 2112 2134 2198
mp 1542 2199 1619
subst 1899 1903 1704 2111 2200
mp 1876 1898 2201
+ 383 1711
= 0 2203
= 2203 0
+ 1 8
spec 6 8 280
+ 1 1705
+ 1 1711
= 2209 5
= 1711 0
+ 8 1
add0 8
law 2213
+ 8 388
+ 20 404
= 2216 28
= 404 0
+ 1 387
+ 1 403
= 2220 5
refl 2219
law 2222
subst 2221 387 1 2166 2223
= 404 2170
refl 388
law 2226
subst 2225 212 1 1669 2227
subst 2218 2219 745 2224 2228
subst 2218 745 1 1646 2229
refl 2215
law 2231
subst 2217 388 1 2230 2232
+ 0 404
= 1711 2234
spec 56 8 280
refl 1705
law 2237
subst 2235 370 8 2236 2238
subst 2211 2215 2212 2233 2239
subst 2211 2212 8 2214 2240
refl 2208
law 2242
subst 2210 1705 8 2241 2243
+ 0 1711
= 2203 2245
refl 1706
law 2247
subst 2246 51 1 1691 2248
subst 2205 2208 2206 2244 2249
subst 2205 2206 8 2207 2250
subst 2204 1706 8 2251 2248
mp 1875 2202 2252
subst 1291 1707 1034 1874 2253
mp 1287 1702 2254
subst 1025 1035 736 1286 2255
mp 1000 1024 2256
+ 383 754
= 0 2258
= 2258 0
+ 1 111
spec 6 111 280
+ 1 740
+ 1 754
= 2264 5
= 754 0
+ 1 739
+ 1 753
= 2268 5
= 753 0
+ 1 738
+ 1 752
= 2272 5
= 752 0
+ 1 737
+ 1 751
= 2276 5
= 751 0
+ 111 1
add0 111
law 2280
= 751 2
spec 56 111 280
refl 737
law 2284
subst 2282 373 111 2283 2285
subst 2278 2279 111 2281 2286
refl 2275
law 2288
subst 2277 737 111 2287 2289
+ 0 751
= 752 2291
refl 738
law 2293
subst 2292 384 1 2161 2294
subst 2274 2275 2261 2290 2295
subst 2274 2261 111 2262 2296
refl 2271
law 2298
subst 2273 738 111 2297 2299
+ 0 752
= 753 2301
refl 739
law 2303
subst 2302 212 1 1669 2304
subst 2270 2271 2261 2300 2305
subst 2270 2261 111 2262 2306
refl 2267
law 2308
subst 2269 739 111 2307 2309
+ 0 753
= 754 2311
refl 740
law 2313
subst 2312 383 1 1680 2314
subst 2266 2267 2261 2310 2315
subst 2266 2261 111 2262 2316
refl 2263
law 2318
subst 2265 740 111 2317 2319
+ 0 754
= 2258 2321
refl 741
law 2323
subst 2322 51 1 1691 2324
subst 2260 2263 2261 2320 2325
subst 2260 2261 111 2262 2326
subst 2259 741 111 2327 2324
mp 999 2257 2328
subst 731 742 382 998 2329
mp 704 730 2330
+ 370 405
= 0 2332
= 2332 0
add0 0
law 2335
+ 0 389
+ 8 405
= 2338 11
= 405 0
+ 1 388
+ 1 404
= 2342 5
refl 2341
law 2344
subst 2343 388 1 2230 2345
= 405 2234
refl 389
law 2348
subst 2347 383 1 1680 2349
subst 2340 2341 745 2346 2350
subst 2340 745 1 1646 2351
refl 2337
law 2353
subst 2339 389 1 2352 2354
+ 0 405
= 2332 2356
spec 56 0 280
refl 390
law 2359
subst 2357 55 0 2358 2360
subst 2334 2337 2 2355 2361
subst 2334 2 0 2336 2362
subst 2333 390 0 2363 2360
mp 703 2331 2364
subst 381 391 379 702 2365
refl 360
law 2367
subst 380 360 379 2366 2368
+ 51 389
+ 379 2370
+ 51 405
+ 411 2372
= 2373 411
imp 407 2374
imp 505 2375
+ 55 419
+ 51 424
+ 2377 2378
= 2379 430
imp 426 2380
imp 505 2381
all 2382
+ 55 440
+ 51 445
+ 2384 2385
= 2386 230
imp 447 2387
imp 523 2388
all 2389
all 2390
+ 55 461
+ 2392 537
= 2393 230
imp 463 2394
imp 523 2395
all 2396
all 2397
all 2398
spec 553 378 566
spec 2399 389 2400
spec 2391 54 2401
spec 2383 378 2402
spec 2376 0 2403
mp 505 2404 572
mp 393 2405 701
= 1 2370
= 361 379
+ 370 400
= 287 2409
= 1 0
+ 2409 0
= 368 2412
imp 2411 2413
imp 2410 2414
= 316 8
+ 316 1
= 2417 11
imp 2411 2418
imp 2416 2419
all 2420
= 344 8
+ 344 20
= 2423 11
imp 200 2424
imp 2422 2425
all 2426
all 2427
spec 207 361 280
spec 2428 1 2429
spec 2421 379 2430
spec 2415 2370 2431
= 287 0
+ 54 295
+ 54 286
= 2435 0
+ 373 54
+ 372 2437
+ 371 2438
+ 370 2439
+ 55 2440
+ 1318 2441
+ 1317 2440
= 2443 378
+ 396 54
+ 373 2445
+ 372 2446
+ 371 2447
+ 1327 2448
= 2449 400
+ 55 2448
+ 1333 2451
= 2452 411
imp 2450 2453
imp 395 2454
+ 415 54
+ 396 2456
+ 373 2457
+ 372 2458
+ 1340 2459
= 2460 8
+ 55 2459
+ 1346 2462
= 2463 430
imp 2461 2464
imp 395 2465
all 2466
+ 436 54
+ 415 2468
+ 396 2469
+ 373 2470
+ 1354 2471
= 2472 8
+ 55 2471
+ 1360 2474
= 2475 230
imp 2473 2476
imp 435 2477
all 2478
all 2479
+ 1373 465
= 2481 230
imp 1372 2482
imp 435 2483
all 2484
all 2485
all 2486
spec 481 1317 494
spec 2487 2440 2488
spec 2480 54 2489
spec 2467 378 2490
spec 2455 0 2491
mp 395 2492 500
+ 1316 2439
= 2494 377
+ 1326 2447
= 2496 399
+ 55 2447
+ 1391 2498
= 2499 508
imp 2497 2500
imp 395 2501
+ 1339 2458
= 2503 8
+ 55 2458
+ 1399 2505
= 2506 430
imp 2504 2507
imp 395 2508
all 2509
+ 1353 2470
= 2511 8
+ 55 2470
+ 1408 2513
= 2514 230
imp 2512 2515
imp 435 2516
all 2517
all 2518
+ 1418 465
= 2520 230
imp 1417 2521
imp 435 2522
all 2523
all 2524
all 2525
spec 481 1316 494
spec 2526 2439 2527
spec 2519 54 2528
spec 2510 377 2529
spec 2502 8 2530
mp 395 2531 500
+ 1031 2438
= 2533 376
+ 1042 2446
= 2535 398
+ 55 2446
+ 1436 2537
= 2538 578
imp 2536 2539
imp 395 2540
+ 1057 2457
= 2542 8
+ 55 2457
+ 1444 2544
= 2545 430
imp 2543 2546
imp 395 2547
all 2548
+ 1073 2469
= 2550 8
+ 55 2469
+ 1453 2552
= 2553 230
imp 2551 2554
imp 435 2555
all 2556
all 2557
+ 1463 465
= 2559 230
imp 1462 2560
imp 435 2561
all 2562
all 2563
all 2564
spec 481 1031 494
spec 2565 2438 2566
spec 2558 54 2567
spec 2549 376 2568
spec 2541 20 2569
mp 395 2570 500
+ 1026 2437
= 2572 375
+ 1038 2445
= 2574 397
+ 55 2445
+ 1201 2576
= 2577 623
imp 2575 2578
imp 395 2579
+ 1053 2456
= 2581 8
+ 55 2456
+ 1209 2583
= 2584 430
imp 2582 2585
imp 395 2586
all 2587
+ 1069 2468
= 2589 8
+ 55 2468
+ 1218 2591
= 2592 230
imp 2590 2593
imp 435 2594
all 2595
all 2596
spec 1510 2437 1511
spec 2597 54 2598
spec 2588 375 2599
spec 2580 96 2600
mp 395 2601 500
+ 55 54
+ 1243 2603
= 2604 666
imp 1242 2605
imp 395 2606
= 2604 430
imp 1248 2608
imp 395 2609
all 2610
= 2604 230
imp 1248 2612
imp 435 2613
all 2614
all 2615
+ 1243 465
= 2617 230
imp 1259 2618
imp 435 2619
all 2620
all 2621
all 2622
spec 481 54 494
spec 2623 54 2624
spec 2616 54 2625
spec 2611 374 2626
spec 2607 111 2627
mp 395 2628 500
mp 1242 2629 1281
mp 2573 2602 2630
mp 2534 2571 2631
mp 2495 2532 2632
mp 2444 2493 2633
= 295 2441
= 286 0
= 2435 1546
imp 2636 2637
imp 1544 2638
= 315 0
+ 54 315
= 2641 11
imp 2640 2642
imp 1550 2643
all 2644
spec 1560 295 1561
spec 2645 1318 2646
spec 2639 2441 2647
mp 1542 2648 1619
+ 383 2439
+ 55 2650
+ 2651 1706
+ 2650 1705
= 2653 2440
+ 212 2447
+ 2655 1711
= 2656 2448
+ 55 2655
+ 2658 1715
= 2659 2451
imp 2657 2660
imp 505 2661
+ 384 2458
+ 2663 1721
= 2664 8
+ 55 2663
+ 2666 1725
= 2667 430
imp 2665 2668
imp 505 2669
all 2670
+ 385 2470
+ 2672 1732
= 2673 8
+ 55 2672
+ 2675 1736
= 2676 230
imp 2674 2677
imp 523 2678
all 2679
all 2680
+ 457 54
+ 436 2682
+ 415 2683
+ 401 2684
+ 2685 96
= 2686 8
+ 55 2685
+ 2688 537
= 2689 230
imp 2687 2690
imp 523 2691
all 2692
all 2693
all 2694
spec 553 2650 566
spec 2695 1705 2696
spec 2681 54 2697
spec 2671 2440 2698
spec 2662 0 2699
mp 505 2700 572
+ 2439 388
= 2702 2439
+ 2447 404
= 2704 2447
+ 51 2447
+ 2706 1766
= 2707 2498
imp 2705 2708
imp 395 2709
+ 2458 423
= 2711 8
+ 51 2458
+ 2713 1774
= 2714 430
imp 2712 2715
imp 395 2716
all 2717
+ 2470 444
= 2719 8
+ 51 2470
+ 2721 1783
= 2722 230
imp 2720 2723
imp 435 2724
all 2725
all 2726
+ 2684 96
= 2728 8
+ 51 2684
+ 2730 465
= 2731 230
imp 2729 2732
imp 435 2733
all 2734
all 2735
all 2736
spec 481 2439 494
spec 2737 388 2738
spec 2727 54 2739
spec 2718 2439 2740
spec 2710 8 2741
mp 395 2742 500
+ 2438 387
= 2744 2438
+ 2446 403
= 2746 2446
+ 2537 579
= 2748 2537
imp 2747 2749
imp 505 2750
+ 2457 422
= 2752 8
+ 2544 587
= 2754 430
imp 2753 2755
imp 505 2756
all 2757
+ 2469 443
= 2759 8
+ 2552 596
= 2761 230
imp 2760 2762
imp 523 2763
all 2764
all 2765
+ 2683 96
= 2767 8
+ 55 2683
+ 2769 537
= 2770 230
imp 2768 2771
imp 523 2772
all 2773
all 2774
all 2775
spec 553 2438 566
spec 2776 387 2777
spec 2766 54 2778
spec 2758 2438 2779
spec 2751 20 2780
mp 505 2781 572
+ 2437 386
= 2783 2437
+ 2445 402
= 2785 2445
+ 2576 624
= 2787 2576
imp 2786 2788
imp 505 2789
+ 2456 421
= 2791 8
+ 2583 632
= 2793 430
imp 2792 2794
imp 505 2795
all 2796
+ 2468 442
= 2798 8
+ 2591 641
= 2800 230
imp 2799 2801
imp 523 2802
all 2803
all 2804
+ 2682 96
= 2806 8
+ 55 2682
+ 2808 537
= 2809 230
imp 2807 2810
imp 523 2811
all 2812
all 2813
all 2814
spec 553 2437 566
spec 2815 386 2816
spec 2805 54 2817
spec 2797 2437 2818
spec 2790 96 2819
mp 505 2820 572
+ 2603 667
= 2822 2603
imp 505 2823
imp 505 2824
= 2822 430
imp 1521 2826
imp 505 2827
all 2828
= 2822 230
imp 1521 2830
imp 523 2831
all 2832
all 2833
+ 2603 537
= 2835 230
imp 1259 2836
imp 523 2837
all 2838
all 2839
all 2840
spec 553 54 566
spec 2841 1 2842
spec 2834 54 2843
spec 2829 54 2844
spec 2825 111 2845
mp 505 2846 572
mp 505 2847 572
mp 2784 2821 2848
mp 2745 2782 2849
mp 2703 2743 2850
mp 2654 2701 2851
= 294 2651
+ 370 2655
= 285 2854
+ 2854 0
= 286 2856
imp 200 2857
imp 2855 2858
= 314 8
= 315 11
imp 1884 2861
imp 2860 2862
all 2863
= 342 8
+ 342 20
= 2866 11
imp 200 2867
imp 2865 2868
all 2869
all 2870
spec 207 294 280
spec 2871 8 2872
spec 2864 2651 2873
spec 2859 1706 2874
= 285 0
+ 371 738
+ 383 2877
+ 51 2878
+ 55 1029
+ 2879 2880
+ 2878 1029
= 2882 2650
+ 372 752
+ 212 2884
+ 2885 1041
= 2886 2655
+ 51 2885
+ 55 1041
+ 2888 2889
= 2890 2658
imp 2887 2891
imp 395 2892
+ 373 768
+ 384 2894
+ 2895 1056
= 2896 8
+ 51 2895
+ 55 1056
+ 2898 2899
= 2900 430
imp 2897 2901
imp 395 2902
all 2903
+ 396 787
+ 385 2905
+ 2906 1072
= 2907 8
+ 51 2906
+ 55 1072
+ 2909 2910
= 2911 230
imp 2908 2912
imp 435 2913
all 2914
all 2915
+ 457 1
+ 441 2917
+ 415 2918
+ 401 2919
+ 2920 96
= 2921 8
+ 51 2920
+ 2923 465
= 2924 230
imp 2922 2925
imp 435 2926
all 2927
all 2928
all 2929
spec 481 2878 494
spec 2930 1029 2931
spec 2916 54 2932
spec 2904 2650 2933
spec 2893 0 2934
mp 395 2935 500
+ 2877 1028
= 2937 2439
+ 2884 1040
= 2939 2447
+ 51 2884
+ 2941 1110
= 2942 2706
imp 2940 2943
imp 746 2944
+ 2894 1055
= 2946 8
+ 51 2894
+ 2948 1118
= 2949 776
imp 2947 2950
imp 746 2951
all 2952
+ 2905 1071
= 2954 8
+ 51 2905
+ 2956 1127
= 2957 230
imp 2955 2958
imp 781 2959
all 2960
all 2961
+ 2919 96
= 2963 8
+ 51 2919
+ 2965 537
= 2966 230
imp 2964 2967
imp 781 2968
all 2969
all 2970
all 2971
spec 822 2877 823
spec 2972 1028 2973
spec 2962 1 2974
spec 2953 2439 2975
spec 2945 8 2976
mp 746 2977 829
+ 738 1027
= 2979 2438
+ 752 1039
= 2981 2446
+ 55 752
+ 2983 1155
= 2984 2537
imp 2982 2985
imp 505 2986
+ 768 1054
= 2988 8
+ 55 768
+ 2990 1163
= 2991 430
imp 2989 2992
imp 505 2993
all 2994
+ 787 1070
= 2996 8
+ 55 787
+ 2998 1172
= 2999 230
imp 2997 3000
imp 523 3001
all 3002
all 3003
+ 2918 96
= 3005 8
+ 55 2918
+ 3007 537
= 3008 230
imp 3006 3009
imp 523 3010
all 3011
all 3012
all 3013
spec 553 738 566
spec 3014 1027 3015
spec 3004 54 3016
spec 2995 2438 3017
spec 2987 20 3018
mp 505 3019 572
+ 737 1026
= 3021 2437
+ 751 1038
= 3023 2445
+ 926 1200
= 3025 2576
imp 3024 3026
imp 395 3027
+ 767 1053
= 3029 8
+ 934 1208
= 3031 430
imp 3030 3032
imp 395 3033
all 3034
+ 786 1069
= 3036 8
+ 943 1217
= 3038 230
imp 3037 3039
imp 435 3040
all 3041
all 3042
+ 2917 96
= 3044 8
+ 51 2917
+ 3046 465
= 3047 230
imp 3045 3048
imp 435 3049
all 3050
all 3051
all 3052
spec 481 737 494
spec 3053 1026 3054
spec 3043 54 3055
spec 3035 2437 3056
spec 3028 96 3057
mp 395 3058 500
+ 967 1243
= 3060 2603
imp 395 3061
imp 505 3062
= 3060 430
imp 2083 3064
imp 505 3065
all 3066
= 3060 230
imp 2083 3068
imp 523 3069
all 3070
all 3071
+ 967 537
= 3073 230
imp 2093 3074
imp 523 3075
all 3076
all 3077
all 3078
spec 553 1 566
spec 3079 54 3080
spec 3072 54 3081
spec 3067 54 3082
spec 3063 111 3083
mp 505 3084 572
mp 395 3085 500
mp 3022 3059 3086
mp 2980 3020 3087
mp 2938 2978 3088
mp 2883 2936 3089
= 250 2880
= 293 2879
+ 383 2885
= 283 3093
= 284 0
+ 3093 0
= 285 3096
imp 3095 3097
imp 3094 3098
= 311 8
= 313 0
= 314 11
imp 3101 3102
imp 3100 3103
all 3104
= 339 8
+ 339 20
= 3107 11
imp 200 3108
imp 3106 3109
all 3110
all 3111
spec 207 293 280
spec 3112 250 3113
spec 3105 2879 3114
spec 3099 2880 3115
= 283 0
+ 1902 741
+ 1901 740
= 3119 2878
+ 1907 754
= 3121 2885
+ 1910 758
= 3123 2888
imp 3122 3124
imp 746 3125
+ 1916 770
= 3127 8
+ 1919 774
= 3129 776
imp 3128 3130
imp 746 3131
all 3132
+ 1926 789
= 3134 8
+ 1929 793
= 3136 230
imp 3135 3137
imp 781 3138
all 3139
all 3140
spec 1949 740 1950
spec 3141 1 3142
spec 3133 2878 3143
spec 3126 0 3144
mp 746 3145 829
+ 1900 739
= 3147 2877
+ 1906 753
= 3149 2884
+ 1960 836
= 3151 2941
imp 3150 3152
imp 746 3153
+ 1915 769
= 3155 8
+ 1967 844
= 3157 776
imp 3156 3158
imp 746 3159
all 3160
+ 1925 788
= 3162 8
+ 1975 853
= 3164 230
imp 3163 3165
imp 781 3166
all 3167
all 3168
spec 1991 739 1992
spec 3169 1 3170
spec 3161 2877 3171
spec 3154 8 3172
mp 746 3173 829
+ 387 738
= 3175 738
+ 403 752
= 3177 752
+ 2002 881
= 3179 2983
imp 3178 3180
imp 505 3181
+ 422 768
= 3183 8
+ 2009 889
= 3185 430
imp 3184 3186
imp 505 3187
all 3188
+ 443 787
= 3190 8
+ 2017 898
= 3192 230
imp 3191 3193
imp 523 3194
all 3195
all 3196
spec 2033 738 2034
spec 3197 54 3198
spec 3189 738 3199
spec 3182 20 3200
mp 505 3201 572
+ 386 737
= 3203 737
+ 402 751
= 3205 751
+ 624 926
= 3207 926
imp 3206 3208
imp 746 3209
+ 421 767
= 3211 8
+ 632 934
= 3213 776
imp 3212 3214
imp 746 3215
all 3216
+ 442 786
= 3218 8
+ 641 943
= 3220 230
imp 3219 3221
imp 781 3222
all 3223
all 3224
spec 2072 737 2073
spec 3225 1 3226
spec 3217 737 3227
spec 3210 96 3228
mp 746 3229 829
+ 667 967
= 3231 967
imp 746 3232
imp 395 3233
= 745 8
= 3231 430
imp 3235 3236
imp 395 3237
all 3238
= 3231 230
imp 3235 3240
imp 435 3241
all 3242
all 3243
+ 667 465
= 3245 230
imp 2093 3246
imp 435 3247
all 3248
all 3249
all 3250
spec 481 1 494
spec 3251 1 3252
spec 3244 54 3253
spec 3239 1 3254
spec 3234 111 3255
mp 395 3256 500
mp 746 3257 829
mp 3204 3230 3258
mp 3176 3202 3259
mp 3148 3174 3260
mp 3120 3146 3261
= 283 2115
imp 1003 3263
imp 2114 3264
= 311 11
imp 1009 3266
imp 2119 3267
all 3268
spec 2130 111 2131
spec 3269 1902 3270
spec 3265 741 3271
mp 2112 3272 2198
mp 999 3273 2328
subst 3117 3118 2879 3262 3274
mp 3092 3116 3275
+ 1030 390
+ 1029 389
= 3278 1029
+ 1041 405
= 3280 1041
+ 1047 409
= 3282 2889
imp 3281 3283
imp 395 3284
+ 1056 424
= 3286 8
+ 1062 428
= 3288 430
imp 3287 3289
imp 395 3290
all 3291
+ 1072 445
= 3293 8
+ 1078 449
= 3295 230
imp 3294 3296
imp 435 3297
all 3298
all 3299
+ 1092 465
= 3301 230
imp 1091 3302
imp 435 3303
all 3304
all 3305
all 3306
spec 481 1029 494
spec 3307 389 3308
spec 3300 54 3309
spec 3292 1029 3310
spec 3285 0 3311
mp 395 3312 500
+ 1028 388
= 3314 1028
+ 1040 404
= 3316 1040
+ 1110 509
= 3318 1110
imp 3317 3319
imp 746 3320
+ 1055 423
= 3322 8
+ 1118 517
= 3324 776
imp 3323 3325
imp 746 3326
all 3327
+ 1071 444
= 3329 8
+ 1127 527
= 3331 230
imp 3330 3332
imp 781 3333
all 3334
all 3335
+ 1137 537
= 3337 230
imp 1136 3338
imp 781 3339
all 3340
all 3341
all 3342
spec 822 1028 823
spec 3343 388 3344
spec 3336 1 3345
spec 3328 1028 3346
spec 3321 8 3347
mp 746 3348 829
+ 1027 387
= 3350 1027
+ 1039 403
= 3352 1039
+ 1155 579
= 3354 1155
imp 3353 3355
imp 746 3356
+ 1054 422
= 3358 8
+ 1163 587
= 3360 776
imp 3359 3361
imp 746 3362
all 3363
+ 1070 443
= 3365 8
+ 1172 596
= 3367 230
imp 3366 3368
imp 781 3369
all 3370
all 3371
+ 1182 537
= 3373 230
imp 1181 3374
imp 781 3375
all 3376
all 3377
all 3378
spec 822 1027 823
spec 3379 387 3380
spec 3372 1 3381
spec 3364 1027 3382
spec 3357 20 3383
mp 746 3384 829
+ 1200 624
= 3386 1200
imp 1480 3387
imp 505 3388
+ 1208 632
= 3390 430
imp 1487 3391
imp 505 3392
all 3393
+ 1217 641
= 3395 230
imp 1495 3396
imp 523 3397
all 3398
all 3399
spec 1234 386 1235
spec 3400 54 3401
spec 3394 1026 3402
spec 3389 96 3403
mp 505 3404 572
mp 1478 3405 1536
mp 3351 3385 3406
mp 3315 3349 3407
mp 3279 3313 3408
= 249 1030
= 266 1289
= 284 1292
imp 88 3412
imp 3411 3413
= 340 8
+ 340 20
= 3416 11
imp 200 3417
imp 3415 3418
all 3419
all 3420
spec 207 249 280
spec 3421 0 3422
spec 1893 1030 3423
spec 3414 390 3424
= 266 0
+ 1322 1318
+ 1321 1317
= 3428 1029
+ 1330 1327
= 3430 1041
+ 1334 1333
= 3432 1047
imp 3431 3433
imp 746 3434
+ 1343 1340
= 3436 8
+ 1347 1346
= 3438 776
imp 3437 3439
imp 746 3440
all 3441
+ 1357 1354
= 3443 8
+ 1361 1360
= 3445 230
imp 3444 3446
imp 781 3447
all 3448
all 3449
+ 436 1936
+ 420 3451
+ 401 3452
+ 3453 96
= 3454 8
+ 51 3453
+ 3456 537
= 3457 230
imp 3455 3458
imp 781 3459
all 3460
all 3461
all 3462
spec 822 1321 823
spec 3463 1317 3464
spec 3450 1 3465
spec 3442 1029 3466
spec 3435 0 3467
mp 746 3468 829
+ 1320 1316
= 3470 1028
+ 1329 1326
= 3472 1040
+ 1392 1391
= 3474 1110
imp 3473 3475
imp 746 3476
+ 1342 1339
= 3478 8
+ 1400 1399
= 3480 776
imp 3479 3481
imp 746 3482
all 3483
+ 1356 1353
= 3485 8
+ 1409 1408
= 3487 230
imp 3486 3488
imp 781 3489
all 3490
all 3491
+ 3452 96
= 3493 8
+ 51 3452
+ 3495 537
= 3496 230
imp 3494 3497
imp 781 3498
all 3499
all 3500
all 3501
spec 822 1320 823
spec 3502 1316 3503
spec 3492 1 3504
spec 3484 1028 3505
spec 3477 8 3506
mp 746 3507 829
+ 1319 1031
= 3509 1027
+ 1328 1042
= 3511 1039
+ 1437 1436
= 3513 1155
imp 3512 3514
imp 746 3515
+ 1341 1057
= 3517 8
+ 1445 1444
= 3519 776
imp 3518 3520
imp 746 3521
all 3522
+ 1355 1073
= 3524 8
+ 1454 1453
= 3526 230
imp 3525 3527
imp 781 3528
all 3529
all 3530
+ 3451 96
= 3532 8
+ 51 3451
+ 3534 537
= 3535 230
imp 3533 3536
imp 781 3537
all 3538
all 3539
all 3540
spec 822 1319 823
spec 3541 1031 3542
spec 3531 1 3543
spec 3523 1027 3544
spec 3516 20 3545
mp 746 3546 829
+ 1481 1201
= 3548 1200
imp 2043 3549
imp 505 3550
+ 1488 1209
= 3552 430
imp 2049 3553
imp 505 3554
all 3555
+ 1496 1218
= 3557 230
imp 2056 3558
imp 523 3559
all 3560
all 3561
+ 55 1936
+ 3563 537
= 3564 230
imp 2064 3565
imp 523 3566
all 3567
all 3568
all 3569
spec 553 386 566
spec 3570 1026 3571
spec 3562 54 3572
spec 3556 1026 3573
spec 3551 96 3574
mp 505 3575 572
mp 2041 3576 2107
mp 3510 3547 3577
mp 3471 3508 3578
mp 3429 3469 3579
= 111 1621
+ 1621 0
= 266 3582
imp 1566 3583
imp 3581 3584
= 312 11
imp 1566 3586
imp 2124 3587
all 3588
= 219 8
+ 219 20
= 3591 11
imp 200 3592
imp 3590 3593
all 3594
all 3595
spec 207 96 280
spec 3596 54 3597
spec 3589 1322 3598
spec 3585 1318 3599
mp 1541 3600 1697
mp 1542 3601 1619
subst 3426 3427 1030 3580 3602
mp 3410 3425 3603
mp 703 3604 2364
subst 3095 3277 2880 3409 3605
mp 3091 3276 3606
subst 2876 2881 2651 3090 3607
mp 2853 2875 3608
mp 1875 3609 2252
subst 2636 2652 2441 2852 3610
mp 2635 2649 3611
subst 2436 2442 379 2634 3612
spec 210 295 280
subst 2433 2434 379 3613 3614
mp 2408 2432 3615
= 1 389
= 1 1567
imp 2411 3618
spec 216 1 1570
spec 3619 389 3620
= 1 388
= 1 213
imp 2411 3623
spec 1579 1 1580
spec 3624 388 3625
= 1 387
= 1 1576
imp 2411 3628
spec 1589 1 1590
spec 3629 387 3630
= 1 386
= 1 1586
imp 2411 3633
spec 1599 1 1600
spec 3634 386 3635
= 1 1
= 1 1596
imp 2411 3638
spec 1609 1 1610
spec 3639 1 3640
refl 1
law 3642
mp 3637 3641 3643
mp 3632 3636 3644
mp 3627 3631 3645
mp 3622 3626 3646
mp 3617 3621 3647
mp 2407 3616 3648
subst 369 2371 379 2406 3649
subst 369 379 360 2369 3650
mp 366 367 3651
intro 3652
mp 310 364 3653
+ 300 0
= 3655 285
imp 3656 83
all 3657
imp 3658 83
+ 321 0
= 3660 314
imp 3661 83
all 3662
imp 3663 83
+ 314 8
= 327 3665
imp 3666 83
all 3667
imp 3668 83
imp 92 3669
imp 3664 3670
+ 719 0
= 3672 342
imp 3673 83
all 3674
imp 3675 83
+ 721 0
+ 342 8
= 3677 3678
imp 3679 83
all 3680
imp 3681 83
imp 92 3682
imp 3676 3683
all 3684
s 338
+ 340 220
+ 3686 3687
+ 3688 456
+ 3689 0
= 3690 96
imp 3691 83
all 3692
imp 3693 83
+ 3689 20
+ 3695 0
= 3696 119
imp 3697 83
all 3698
imp 3699 83
imp 92 3700
imp 3694 3701
all 3702
all 3703
spec 128 359 280
spec 3704 294 3705
spec 3685 0 3706
spec 3671 8 3707
= 259 284
imp 3709 83
all 3710
imp 3711 83
+ 299 0
= 3713 283
imp 3714 83
all 3715
imp 3716 83
+ 320 0
= 3718 311
imp 3719 83
all 3720
imp 3721 83
+ 219 0
= 3723 8
imp 3724 83
all 3725
imp 3726 83
+ 311 8
= 3660 3728
imp 3729 83
all 3730
imp 3731 83
imp 3727 3732
imp 3722 3733
+ 718 0
= 3735 339
imp 3736 83
all 3737
imp 3738 83
+ 1015 0
+ 339 8
= 3740 3741
imp 3742 83
all 3743
imp 3744 83
imp 92 3745
imp 3739 3746
all 3747
+ 3688 0
= 3749 96
imp 3750 83
all 3751
imp 3752 83
+ 3688 20
+ 3754 0
= 3755 119
imp 3756 83
all 3757
imp 3758 83
imp 92 3759
imp 3753 3760
all 3761
all 3762
spec 128 358 280
spec 3763 293 3764
spec 3748 111 3765
spec 3734 250 3766
+ 298 0
= 3768 220
imp 3769 83
all 3770
imp 3771 83
+ 297 0
= 3773 96
imp 3774 83
all 3775
imp 3776 83
+ 318 0
= 3778 111
imp 3779 83
all 3780
imp 3781 83
+ 319 0
= 3783 8
imp 3784 83
all 3785
imp 3786 83
+ 111 8
= 3718 3788
imp 3789 83
all 3790
imp 3791 83
imp 3787 3792
imp 3782 3793
+ 716 0
= 3795 220
imp 3796 83
all 3797
imp 3798 83
+ 1303 0
+ 220 8
= 3800 3801
imp 3802 83
all 3803
imp 3804 83
imp 92 3805
imp 3799 3806
all 3807
+ 3686 0
= 3809 96
imp 3810 83
all 3811
imp 3812 83
+ 3686 20
+ 3814 0
= 3815 119
imp 3816 83
all 3817
imp 3818 83
imp 92 3819
imp 3813 3820
all 3821
all 3822
spec 128 357 280
spec 3823 20 3824
spec 3808 256 3825
spec 3794 111 3826
mp 3777 3827 280
imp 1291 3787
spec 94 256 280
spec 3829 111 3830
mp 257 3831 280
mp 3772 3828 3832
mp 3717 3767 3833
= 111 250
imp 1003 3727
spec 94 111 280
spec 3836 250 3837
= 0 284
refl 250
law 3840
subst 3839 250 111 280 3841
mp 3835 3838 3842
mp 3712 3834 3843
mp 3659 3708 3844
mp 158 3845 280
mp 306 3654 3846
mp 292 296 3847
intro 3848
mp 279 282 3849
intro 3850
= 3778 266
imp 3852 83
all 3853
imp 3854 83
imp 3855 83
= 3795 8
imp 3857 83
all 3858
imp 3859 83
imp 3860 83
= 11 219
imp 3862 83
all 3863
imp 3864 83
imp 3861 3865
spec 197 111 280
spec 3866 249 3867
+ 220 266
s 3869
+ 3870 0
= 3871 3869
imp 3872 83
all 3873
imp 3874 83
+ 111 249
spec 143 3876 280
+ 297 318
+ 3878 0
= 3879 3869
imp 3880 83
all 3881
imp 3882 83
= 3871 3878
imp 3884 83
all 3885
imp 3886 83
+ 219 312
s 3888
+ 3889 0
+ 318 716
= 3890 3891
imp 3892 83
all 3893
imp 3894 83
+ 3891 0
= 3896 8
imp 3897 83
all 3898
imp 3899 83
= 3890 8
imp 3901 83
all 3902
imp 3903 83
imp 3900 3904
imp 3895 3905
+ 338 340
s 3907
+ 3908 0
= 3909 20
imp 3910 83
all 3911
imp 3912 83
= 3909 8
imp 3914 83
all 3915
imp 3916 83
imp 92 3917
imp 3913 3918
all 3919
+ 357 297
s 3876
spec 109 3922 280
spec 3920 3921 3923
spec 3906 3876 3924
+ 3922 1
= 3926 3921
spec 3885 1 280
+ 3870 1
= 3929 0
+ 212 376
+ 383 3931
+ 51 3932
= 0 3878
= 3878 0
+ 384 2437
+ 212 3936
+ 383 3937
+ 51 3938
+ 1030 3939
+ 1029 3938
= 3941 3932
+ 385 2445
+ 384 3943
+ 212 3944
+ 1041 3945
+ 384 398
+ 212 3947
= 3946 3948
+ 51 3945
+ 1047 3950
+ 51 3948
= 3951 3952
imp 3949 3953
imp 746 3954
+ 401 2456
+ 385 3956
+ 384 3957
+ 1056 3958
= 3959 8
+ 51 3958
+ 1062 3961
= 3962 776
imp 3960 3963
imp 746 3964
all 3965
+ 420 2468
+ 401 3967
+ 385 3968
+ 1072 3969
= 3970 8
+ 51 3969
+ 1078 3972
= 3973 230
imp 3971 3974
imp 781 3975
all 3976
all 3977
spec 1099 3938 1100
spec 3978 1 3979
spec 3966 3932 3980
spec 3955 0 3981
mp 746 3982 829
+ 1028 3937
= 3984 3931
+ 1040 3944
= 3986 3947
+ 51 3944
+ 1110 3988
+ 51 3947
= 3989 3990
imp 3987 3991
imp 746 3992
+ 1055 3957
= 3994 8
+ 51 3957
+ 1118 3996
= 3997 776
imp 3995 3998
imp 746 3999
all 4000
+ 1071 3968
= 4002 8
+ 51 3968
+ 1127 4004
= 4005 230
imp 4003 4006
imp 781 4007
all 4008
all 4009
spec 3343 3937 3344
spec 4010 1 4011
spec 4001 3931 4012
spec 3993 8 4013
mp 746 4014 829
+ 1027 3936
= 4016 376
+ 1039 3943
= 4018 398
+ 51 3943
+ 1155 4020
+ 51 398
= 4021 4022
imp 4019 4023
imp 746 4024
+ 1054 3956
= 4026 8
+ 51 3956
+ 1163 4028
= 4029 776
imp 4027 4030
imp 746 4031
all 4032
+ 1070 3967
= 4034 8
+ 51 3967
+ 1172 4036
= 4037 230
imp 4035 4038
imp 781 4039
all 4040
all 4041
spec 3379 3936 3380
spec 4042 1 4043
spec 4033 376 4044
spec 4025 20 4045
mp 746 4046 829
+ 51 2445
+ 1200 4048
= 4049 623
imp 2575 4050
imp 505 4051
+ 51 2456
+ 1208 4053
= 4054 430
imp 2582 4055
imp 505 4056
all 4057
+ 51 2468
+ 1217 4059
= 4060 230
imp 2590 4061
imp 523 4062
all 4063
all 4064
spec 1234 2437 1235
spec 4065 54 4066
spec 4058 375 4067
spec 4052 96 4068
mp 505 4069 572
mp 2573 4070 2630
mp 4017 4047 4071
mp 3985 4015 4072
mp 3942 3983 4073
= 297 3939
= 318 0
= 3878 1292
imp 4076 4077
imp 1290 4078
= 716 0
= 3891 11
imp 4080 4081
imp 1296 4082
all 4083
spec 1308 297 1309
spec 4084 1030 4085
spec 4079 3939 4086
mp 1288 4087 1701
= 554 0
+ 1318 741
+ 1317 740
= 4091 3938
+ 1327 754
= 4093 3945
+ 1333 758
= 4095 3950
imp 4094 4096
imp 746 4097
+ 1340 770
= 4099 8
+ 1346 774
= 4101 776
imp 4100 4102
imp 746 4103
all 4104
+ 1354 789
= 4106 8
+ 1360 793
= 4108 230
imp 4107 4109
imp 781 4110
all 4111
all 4112
spec 1380 740 1381
spec 4113 1 4114
spec 4105 3938 4115
spec 4098 0 4116
mp 746 4117 829
+ 1316 739
= 4119 3937
+ 1326 753
= 4121 3944
+ 1391 836
= 4123 3988
imp 4122 4124
imp 746 4125
+ 1339 769
= 4127 8
+ 1399 844
= 4129 776
imp 4128 4130
imp 746 4131
all 4132
+ 1353 788
= 4134 8
+ 1408 853
= 4136 230
imp 4135 4137
imp 781 4138
all 4139
all 4140
spec 1425 739 1426
spec 4141 1 4142
spec 4133 3937 4143
spec 4126 8 4144
mp 746 4145 829
+ 1031 738
= 4147 3936
+ 1042 752
= 4149 3943
+ 1436 881
= 4151 4020
imp 4150 4152
imp 746 4153
+ 1057 768
= 4155 8
+ 1444 889
= 4157 776
imp 4156 4158
imp 746 4159
all 4160
+ 1073 787
= 4162 8
+ 1453 898
= 4164 230
imp 4163 4165
imp 781 4166
all 4167
all 4168
spec 1470 738 1471
spec 4169 1 4170
spec 4161 3936 4171
spec 4154 20 4172
mp 746 4173 829
+ 1026 737
= 4175 2437
+ 1038 751
= 4177 2445
+ 1201 926
= 4179 4048
imp 4178 4180
imp 746 4181
+ 1053 767
= 4183 8
+ 1209 934
= 4185 776
imp 4184 4186
imp 746 4187
all 4188
+ 1069 786
= 4190 8
+ 1218 943
= 4192 230
imp 4191 4193
imp 781 4194
all 4195
all 4196
spec 1864 737 1865
spec 4197 1 4198
spec 4189 2437 4199
spec 4182 96 4200
mp 746 4201 829
+ 1243 967
= 4203 2603
imp 505 4204
imp 395 4205
= 4203 430
imp 1521 4207
imp 395 4208
all 4209
= 4203 230
imp 1521 4211
imp 435 4212
all 4213
all 4214
spec 2623 1 2624
spec 4215 54 4216
spec 4210 54 4217
spec 4206 111 4218
mp 395 4219 500
mp 505 4220 572
mp 4176 4202 4221
mp 4148 4174 4222
mp 4120 4146 4223
mp 4092 4118 4224
= 554 1546
imp 1003 4226
imp 1544 4227
+ 54 219
= 4229 11
imp 1009 4230
imp 1550 4231
all 4232
spec 1560 111 1561
spec 4233 1318 4234
spec 4228 741 4235
mp 1542 4236 1619
mp 999 4237 2328
subst 4089 4090 3939 4225 4238
spec 210 111 280
subst 4076 1314 3939 4239 4240
mp 4075 4088 4241
subst 3935 3940 3933 4074 4242
refl 3921
law 4244
subst 3934 3921 3933 4243 4245
+ 3933 2370
+ 3932 389
= 4248 3932
+ 3948 405
= 4250 3948
+ 3952 2372
= 4252 3952
imp 4251 4253
imp 746 4254
+ 385 417
+ 384 4256
+ 4257 424
= 4258 8
+ 51 4257
+ 4260 2378
= 4261 776
imp 4259 4262
imp 746 4263
all 4264
+ 401 438
+ 385 4266
+ 4267 445
= 4268 8
+ 51 4267
+ 4270 2385
= 4271 230
imp 4269 4272
imp 781 4273
all 4274
all 4275
+ 420 459
+ 401 4277
+ 4278 96
= 4279 8
+ 51 4278
+ 4281 537
= 4282 230
imp 4280 4283
imp 781 4284
all 4285
all 4286
all 4287
spec 822 3932 823
spec 4288 389 4289
spec 4276 1 4290
spec 4265 3932 4291
spec 4255 0 4292
mp 746 4293 829
+ 3931 388
= 4295 3931
+ 3947 404
= 4297 3947
+ 3990 509
= 4299 3990
imp 4298 4300
imp 746 4301
+ 4256 423
= 4303 8
+ 51 4256
+ 4305 517
= 4306 776
imp 4304 4307
imp 746 4308
all 4309
+ 4266 444
= 4311 8
+ 51 4266
+ 4313 527
= 4314 230
imp 4312 4315
imp 781 4316
all 4317
all 4318
+ 4277 96
= 4320 8
+ 51 4277
+ 4322 537
= 4323 230
imp 4321 4324
imp 781 4325
all 4326
all 4327
all 4328
spec 822 3931 823
spec 4329 388 4330
spec 4319 1 4331
spec 4310 3931 4332
spec 4302 8 4333
mp 746 4334 829
+ 4022 579
= 4336 4022
imp 577 4337
imp 746 4338
+ 51 417
+ 4340 587
= 4341 776
imp 585 4342
imp 746 4343
all 4344
+ 51 438
+ 4346 596
= 4347 230
imp 594 4348
imp 781 4349
all 4350
all 4351
+ 51 459
+ 4353 537
= 4354 230
imp 604 4355
imp 781 4356
all 4357
all 4358
all 4359
spec 822 376 823
spec 4360 387 4361
spec 4352 1 4362
spec 4345 376 4363
spec 4339 20 4364
mp 746 4365 829
mp 575 4366 699
mp 4296 4335 4367
mp 4249 4294 4368
= 3922 3933
+ 383 3948
= 3870 4371
+ 4371 0
= 3929 4373
imp 2411 4374
imp 4372 4375
= 3889 8
+ 3889 1
= 4378 11
imp 2411 4379
imp 4377 4380
all 4381
= 3908 8
+ 3908 20
= 4384 11
imp 200 4385
imp 4383 4386
all 4387
all 4388
spec 207 3922 280
spec 4389 1 4390
spec 4382 3933 4391
spec 4376 2370 4392
= 3870 0
+ 54 3876
+ 54 3869
= 4396 0
+ 212 2438
+ 383 4398
+ 51 4399
+ 1318 4400
+ 1317 4399
= 4402 3932
+ 384 2446
+ 212 4404
+ 1327 4405
= 4406 3948
+ 51 4405
+ 1333 4408
= 4409 3952
imp 4407 4410
imp 746 4411
+ 385 2457
+ 384 4413
+ 1340 4414
= 4415 8
+ 51 4414
+ 1346 4417
= 4418 776
imp 4416 4419
imp 746 4420
all 4421
+ 401 2469
+ 385 4423
+ 1354 4424
= 4425 8
+ 51 4424
+ 1360 4427
= 4428 230
imp 4426 4429
imp 781 4430
all 4431
all 4432
spec 1380 4399 1381
spec 4433 1 4434
spec 4422 3932 4435
spec 4412 0 4436
mp 746 4437 829
+ 1316 4398
= 4439 3931
+ 1326 4404
= 4441 3947
+ 51 4404
+ 1391 4443
= 4444 3990
imp 4442 4445
imp 746 4446
+ 1339 4413
= 4448 8
+ 51 4413
+ 1399 4450
= 4451 776
imp 4449 4452
imp 746 4453
all 4454
+ 1353 4423
= 4456 8
+ 51 4423
+ 1408 4458
= 4459 230
imp 4457 4460
imp 781 4461
all 4462
all 4463
spec 1425 4398 1426
spec 4464 1 4465
spec 4455 3931 4466
spec 4447 8 4467
mp 746 4468 829
+ 51 2446
+ 1436 4470
= 4471 4022
imp 2536 4472
imp 746 4473
+ 51 2457
+ 1444 4475
= 4476 776
imp 2543 4477
imp 746 4478
all 4479
+ 51 2469
+ 1453 4481
= 4482 230
imp 2551 4483
imp 781 4484
all 4485
all 4486
spec 1470 2438 1471
spec 4487 1 4488
spec 4480 376 4489
spec 4474 20 4490
mp 746 4491 829
mp 2534 4492 2631
mp 4440 4469 4493
mp 4403 4438 4494
= 3876 4400
= 3869 0
= 4396 1546
imp 4497 4498
imp 1544 4499
= 3888 0
+ 54 3888
= 4502 11
imp 4501 4503
imp 1550 4504
all 4505
spec 1560 3876 1561
spec 4506 1318 4507
spec 4500 4400 4508
mp 1542 4509 1619
+ 741 1030
+ 740 1029
= 4512 4399
+ 754 1041
= 4514 4405
+ 758 1047
= 4516 4408
imp 4515 4517
imp 746 4518
+ 770 1056
= 4520 8
+ 774 1062
= 4522 776
imp 4521 4523
imp 746 4524
all 4525
+ 789 1072
= 4527 8
+ 793 1078
= 4529 230
imp 4528 4530
imp 781 4531
all 4532
all 4533
+ 420 2918
+ 401 4535
+ 4536 96
= 4537 8
+ 51 4536
+ 4539 537
= 4540 230
imp 4538 4541
imp 781 4542
all 4543
all 4544
all 4545
spec 822 740 823
spec 4546 1029 4547
spec 4534 1 4548
spec 4526 4399 4549
spec 4519 0 4550
mp 746 4551 829
+ 739 1028
= 4553 4398
+ 753 1040
= 4555 4404
+ 836 1110
= 4557 4443
imp 4556 4558
imp 746 4559
+ 769 1055
= 4561 8
+ 844 1118
= 4563 776
imp 4562 4564
imp 746 4565
all 4566
+ 788 1071
= 4568 8
+ 853 1127
= 4570 230
imp 4569 4571
imp 781 4572
all 4573
all 4574
+ 4535 96
= 4576 8
+ 51 4535
+ 4578 537
= 4579 230
imp 4577 4580
imp 781 4581
all 4582
all 4583
all 4584
spec 822 739 823
spec 4585 1028 4586
spec 4575 1 4587
spec 4567 4398 4588
spec 4560 8 4589
mp 746 4590 829
+ 881 1155
= 4592 4470
imp 2982 4593
imp 746 4594
+ 889 1163
= 4596 776
imp 2989 4597
imp 746 4598
all 4599
+ 898 1172
= 4601 230
imp 2997 4602
imp 781 4603
all 4604
all 4605
+ 51 2918
+ 4607 537
= 4608 230
imp 3006 4609
imp 781 4610
all 4611
all 4612
all 4613
spec 822 738 823
spec 4614 1027 4615
spec 4606 1 4616
spec 4600 2438 4617
spec 4595 20 4618
mp 746 4619 829
mp 2980 4620 3087
mp 4554 4591 4621
mp 4513 4552 4622
= 220 2258
+ 2258 0
= 3869 4625
imp 3426 4626
imp 4624 4627
= 312 0
= 3888 11
imp 4629 4630
imp 3590 4631
all 4632
= 338 8
+ 338 20
= 4635 11
imp 200 4636
imp 4634 4637
all 4638
all 4639
spec 207 111 280
spec 4640 249 4641
spec 4633 741 4642
spec 4628 1030 4643
mp 999 4644 2328
mp 3410 4645 3603
subst 4497 4511 4400 4623 4646
mp 4496 4510 4647
subst 4397 4401 3933 4495 4648
spec 210 3876 280
subst 4394 4395 3933 4649 4650
mp 4370 4393 4651
mp 2407 4652 3648
subst 3930 4247 3933 4369 4653
subst 3930 3933 3921 4246 4654
mp 3927 3928 4655
intro 4656
mp 3887 3925 4657
= 3773 220
imp 4659 83
all 4660
imp 4661 83
= 3778 219
imp 4663 83
all 4664
imp 4665 83
+ 219 8
= 3896 4667
imp 4668 83
all 4669
imp 4670 83
imp 3860 4671
imp 4666 4672
= 3795 338
imp 4674 83
all 4675
imp 4676 83
+ 338 8
= 3800 4678
imp 4679 83
all 4680
imp 4681 83
imp 92 4682
imp 4677 4683
all 4684
spec 3823 111 3824
spec 4685 297 4686
spec 4673 249 4687
mp 4662 4688 280
mp 3855 4689 280
mp 3883 4658 4690
mp 3875 3877 4691
intro 4692
mp 3856 3868 4693
mp 271 280 4694
mp 272 3851 4695
intro 4696
= 3778 249
imp 4698 83
all 4699
imp 4700 83
imp 4701 83
spec 3866 255 3867
+ 220 249
s 4704
+ 4705 0
= 4706 4704
imp 4707 83
all 4708
imp 4709 83
+ 111 255
spec 143 4711 280
+ 357 318
+ 4713 0
= 4714 4704
imp 4715 83
all 4716
imp 4717 83
= 4706 4713
imp 4719 83
all 4720
imp 4721 83
+ 219 266
s 4723
+ 4724 0
+ 297 716
= 4725 4726
imp 4727 83
all 4728
imp 4729 83
+ 4726 0
= 4731 8
imp 4732 83
all 4733
imp 4734 83
= 4725 8
imp 4736 83
all 4737
imp 4738 83
imp 4735 4739
imp 4730 4740
+ 338 312
s 4742
+ 4743 0
= 4744 20
imp 4745 83
all 4746
imp 4747 83
= 4744 8
imp 4749 83
all 4750
imp 4751 83
imp 92 4752
imp 4748 4753
all 4754
+ 130 297
s 4711
spec 109 4757 280
spec 4755 4756 4758
spec 4741 4711 4759
+ 4757 1
= 4761 4756
spec 4720 1 280
+ 4705 1
= 4764 0
+ 384 375
+ 371 4766
+ 383 4767
+ 51 4768
= 0 4713
= 4713 0
+ 1704 3939
+ 1703 3938
= 4773 4768
+ 1710 3945
+ 385 397
+ 372 4776
+ 212 4777
= 4775 4778
+ 1714 3950
+ 51 4778
= 4780 4781
imp 4779 4782
imp 746 4783
+ 1720 3958
= 4785 8
+ 1724 3961
= 4787 776
imp 4786 4788
imp 746 4789
all 4790
+ 1731 3969
= 4792 8
+ 1735 3972
= 4794 230
imp 4793 4795
imp 781 4796
all 4797
all 4798
spec 1754 3938 1755
spec 4799 1 4800
spec 4791 4768 4801
spec 4784 0 4802
mp 746 4803 829
+ 1032 3937
= 4805 4767
+ 1043 3944
= 4807 4777
+ 1765 3988
+ 51 4777
= 4809 4810
imp 4808 4811
imp 746 4812
+ 1058 3957
= 4814 8
+ 1773 3996
= 4816 776
imp 4815 4817
imp 746 4818
all 4819
+ 1074 3968
= 4821 8
+ 1782 4004
= 4823 230
imp 4822 4824
imp 781 4825
all 4826
all 4827
+ 1792 537
= 4829 230
imp 1791 4830
imp 781 4831
all 4832
all 4833
all 4834
spec 822 1032 823
spec 4835 3937 4836
spec 4828 1 4837
spec 4820 4767 4838
spec 4813 8 4839
mp 746 4840 829
+ 1031 3936
= 4842 4766
+ 1042 3943
= 4844 4776
+ 1156 4020
+ 55 4776
= 4846 4847
imp 4845 4848
imp 505 4849
+ 1057 3956
= 4851 8
+ 1164 4028
= 4853 430
imp 4852 4854
imp 505 4855
all 4856
+ 1073 3967
= 4858 8
+ 1173 4036
= 4860 230
imp 4859 4861
imp 523 4862
all 4863
all 4864
spec 1836 3936 1837
spec 4865 54 4866
spec 4857 4766 4867
spec 4850 20 4868
mp 505 4869 572
+ 1201 4048
+ 51 397
= 4871 4872
imp 2575 4873
imp 746 4874
+ 1209 4053
= 4876 776
imp 2582 4877
imp 746 4878
all 4879
+ 1218 4059
= 4881 230
imp 2590 4882
imp 781 4883
all 4884
all 4885
spec 1864 2437 1865
spec 4886 1 4887
spec 4880 375 4888
spec 4875 96 4889
mp 746 4890 829
mp 2573 4891 2630
mp 4843 4870 4892
mp 4806 4841 4893
mp 4774 4804 4894
= 130 1704
= 357 1877
= 4713 1879
imp 4076 4898
imp 4897 4899
= 297 8
= 4726 11
imp 4080 4902
imp 4901 4903
all 4904
+ 318 20
= 4906 11
imp 200 4907
imp 1296 4908
all 4909
all 4910
spec 207 130 280
spec 4911 297 4912
spec 4905 1704 4913
spec 4900 3939 4914
= 357 0
= 1258 0
+ 1318 1902
+ 1317 1901
= 4919 1703
+ 1327 1907
= 4921 1710
+ 1333 1910
= 4923 1714
imp 4922 4924
imp 746 4925
+ 1340 1916
= 4927 8
+ 1346 1919
= 4929 776
imp 4928 4930
imp 746 4931
all 4932
+ 1354 1926
= 4934 8
+ 1360 1929
= 4936 230
imp 4935 4937
imp 781 4938
all 4939
all 4940
spec 1380 1901 1381
spec 4941 1 4942
spec 4933 1703 4943
spec 4926 0 4944
mp 746 4945 829
+ 1316 1900
= 4947 1032
+ 1326 1906
= 4949 1043
+ 1391 1960
= 4951 1765
imp 4950 4952
imp 746 4953
+ 1339 1915
= 4955 8
+ 1399 1967
= 4957 776
imp 4956 4958
imp 746 4959
all 4960
+ 1353 1925
= 4962 8
+ 1408 1975
= 4964 230
imp 4963 4965
imp 781 4966
all 4967
all 4968
spec 1425 1900 1426
spec 4969 1 4970
spec 4961 1032 4971
spec 4954 8 4972
mp 746 4973 829
+ 1436 2002
= 4975 1156
imp 1809 4976
imp 395 4977
+ 1444 2009
= 4979 430
imp 1815 4980
imp 395 4981
all 4982
+ 1453 2017
= 4984 230
imp 1822 4985
imp 435 4986
all 4987
all 4988
spec 2565 387 2566
spec 4989 54 4990
spec 4983 1031 4991
spec 4978 20 4992
mp 395 4993 500
mp 1807 4994 1871
mp 4948 4974 4995
mp 4920 4946 4996
= 1258 1546
imp 1884 4998
imp 1544 4999
= 1314 11
imp 1545 5001
imp 1550 5002
all 5003
spec 1560 20 1561
spec 5004 1318 5005
spec 5000 1902 5006
mp 1542 5007 1619
mp 2112 5008 2198
subst 4917 4918 1704 4997 5009
spec 210 20 280
subst 4916 1555 1704 5010 5011
mp 4896 4915 5012
mp 4075 5013 4241
subst 4771 4772 4769 4895 5014
refl 4756
law 5016
subst 4770 4756 4769 5015 5017
+ 4769 2370
+ 4768 389
= 5020 4768
+ 4778 405
= 5022 4778
+ 4781 2372
= 5024 4781
imp 5023 5025
imp 746 5026
+ 401 416
+ 373 5028
+ 384 5029
+ 5030 424
= 5031 8
+ 51 5030
+ 5033 2378
= 5034 776
imp 5032 5035
imp 746 5036
all 5037
+ 420 437
+ 396 5039
+ 385 5040
+ 5041 445
= 5042 8
+ 51 5041
+ 5044 2385
= 5045 230
imp 5043 5046
imp 781 5047
all 5048
all 5049
+ 441 458
+ 415 5051
+ 401 5052
+ 5053 96
= 5054 8
+ 51 5053
+ 5056 537
= 5057 230
imp 5055 5058
imp 781 5059
all 5060
all 5061
all 5062
spec 822 4768 823
spec 5063 389 5064
spec 5050 1 5065
spec 5038 4768 5066
spec 5027 0 5067
mp 746 5068 829
+ 4767 388
= 5070 4767
+ 4777 404
= 5072 4777
+ 4810 509
= 5074 4810
imp 5073 5075
imp 746 5076
+ 5029 423
= 5078 8
+ 51 5029
+ 5080 517
= 5081 776
imp 5079 5082
imp 746 5083
all 5084
+ 5040 444
= 5086 8
+ 51 5040
+ 5088 527
= 5089 230
imp 5087 5090
imp 781 5091
all 5092
all 5093
+ 5052 96
= 5095 8
+ 51 5052
+ 5097 537
= 5098 230
imp 5096 5099
imp 781 5100
all 5101
all 5102
all 5103
spec 822 4767 823
spec 5104 388 5105
spec 5094 1 5106
spec 5085 4767 5107
spec 5077 8 5108
mp 746 5109 829
+ 4766 387
= 5111 4766
+ 4776 403
= 5113 4776
+ 4847 579
= 5115 4847
imp 5114 5116
imp 505 5117
+ 5028 422
= 5119 8
+ 55 5028
+ 5121 587
= 5122 430
imp 5120 5123
imp 505 5124
all 5125
+ 5039 443
= 5127 8
+ 55 5039
+ 5129 596
= 5130 230
imp 5128 5131
imp 523 5132
all 5133
all 5134
+ 5051 96
= 5136 8
+ 55 5051
+ 5138 537
= 5139 230
imp 5137 5140
imp 523 5141
all 5142
all 5143
all 5144
spec 553 4766 566
spec 5145 387 5146
spec 5135 54 5147
spec 5126 4766 5148
spec 5118 20 5149
mp 505 5150 572
+ 4872 624
= 5152 4872
imp 622 5153
imp 746 5154
+ 51 416
+ 5156 632
= 5157 776
imp 630 5158
imp 746 5159
all 5160
+ 51 437
+ 5162 641
= 5163 230
imp 639 5164
imp 781 5165
all 5166
all 5167
+ 51 458
+ 5169 537
= 5170 230
imp 649 5171
imp 781 5172
all 5173
all 5174
all 5175
spec 822 375 823
spec 5176 386 5177
spec 5168 1 5178
spec 5161 375 5179
spec 5155 96 5180
mp 746 5181 829
mp 620 5182 698
mp 5112 5151 5183
mp 5071 5110 5184
mp 5021 5069 5185
= 4757 4769
+ 383 4778
= 4705 5188
+ 5188 0
= 4764 5190
imp 2411 5191
imp 5189 5192
= 4724 8
+ 4724 1
= 5195 11
imp 2411 5196
imp 5194 5197
all 5198
= 4743 8
+ 4743 20
= 5201 11
imp 200 5202
imp 5200 5203
all 5204
all 5205
spec 207 4757 280
spec 5206 1 5207
spec 5199 4769 5208
spec 5193 2370 5209
= 4705 0
+ 54 4711
+ 54 4704
= 5213 0
+ 371 3936
+ 383 5215
+ 51 5216
+ 1318 5217
+ 1317 5216
= 5219 4768
+ 372 3943
+ 212 5221
+ 1327 5222
= 5223 4778
+ 51 5222
+ 1333 5225
= 5226 4781
imp 5224 5227
imp 746 5228
+ 373 3956
+ 384 5230
+ 1340 5231
= 5232 8
+ 51 5231
+ 1346 5234
= 5235 776
imp 5233 5236
imp 746 5237
all 5238
+ 396 3967
+ 385 5240
+ 1354 5241
= 5242 8
+ 51 5241
+ 1360 5244
= 5245 230
imp 5243 5246
imp 781 5247
all 5248
all 5249
spec 1380 5216 1381
spec 5250 1 5251
spec 5239 4768 5252
spec 5229 0 5253
mp 746 5254 829
+ 1316 5215
= 5256 4767
+ 1326 5221
= 5258 4777
+ 51 5221
+ 1391 5260
= 5261 4810
imp 5259 5262
imp 746 5263
+ 1339 5230
= 5265 8
+ 51 5230
+ 1399 5267
= 5268 776
imp 5266 5269
imp 746 5270
all 5271
+ 1353 5240
= 5273 8
+ 51 5240
+ 1408 5275
= 5276 230
imp 5274 5277
imp 781 5278
all 5279
all 5280
spec 1425 5215 1426
spec 5281 1 5282
spec 5272 4767 5283
spec 5264 8 5284
mp 746 5285 829
+ 55 3943
+ 1436 5287
= 5288 4847
imp 4845 5289
imp 395 5290
+ 55 3956
+ 1444 5292
= 5293 430
imp 4852 5294
imp 395 5295
all 5296
+ 55 3967
+ 1453 5298
= 5299 230
imp 4859 5300
imp 435 5301
all 5302
all 5303
spec 2565 3936 2566
spec 5304 54 5305
spec 5297 4766 5306
spec 5291 20 5307
mp 395 5308 500
mp 4843 5309 4892
mp 5257 5286 5310
mp 5220 5255 5311
= 4711 5217
= 4704 0
= 5213 1546
imp 5314 5315
imp 1544 5316
= 4723 0
+ 54 4723
= 5319 11
imp 5318 5320
imp 1550 5321
all 5322
spec 1560 4711 1561
spec 5323 1318 5324
spec 5317 5217 5325
mp 1542 5326 1619
+ 741 1704
+ 740 1703
= 5329 5216
+ 754 1710
= 5331 5222
+ 758 1714
= 5333 5225
imp 5332 5334
imp 746 5335
+ 770 1720
= 5337 8
+ 774 1724
= 5339 776
imp 5338 5340
imp 746 5341
all 5342
+ 789 1731
= 5344 8
+ 793 1735
= 5346 230
imp 5345 5347
imp 781 5348
all 5349
all 5350
spec 4546 1703 4547
spec 5351 1 5352
spec 5343 5216 5353
spec 5336 0 5354
mp 746 5355 829
+ 739 1032
= 5357 5215
+ 753 1043
= 5359 5221
+ 836 1765
= 5361 5260
imp 5360 5362
imp 746 5363
+ 769 1058
= 5365 8
+ 844 1773
= 5367 776
imp 5366 5368
imp 746 5369
all 5370
+ 788 1074
= 5372 8
+ 853 1782
= 5374 230
imp 5373 5375
imp 781 5376
all 5377
all 5378
spec 4585 1032 4586
spec 5379 1 5380
spec 5371 5215 5381
spec 5364 8 5382
mp 746 5383 829
+ 738 1031
= 5385 3936
+ 752 1042
= 5387 3943
+ 881 1156
= 5389 5287
imp 5388 5390
imp 395 5391
+ 768 1057
= 5393 8
+ 889 1164
= 5395 430
imp 5394 5396
imp 395 5397
all 5398
+ 787 1073
= 5400 8
+ 898 1173
= 5402 230
imp 5401 5403
imp 435 5404
all 5405
all 5406
+ 4607 465
= 5408 230
imp 3006 5409
imp 435 5410
all 5411
all 5412
all 5413
spec 481 738 494
spec 5414 1031 5415
spec 5407 54 5416
spec 5399 3936 5417
spec 5392 20 5418
mp 395 5419 500
+ 926 1201
= 5421 4048
imp 3024 5422
imp 746 5423
+ 934 1209
= 5425 776
imp 3030 5426
imp 746 5427
all 5428
+ 943 1218
= 5430 230
imp 3037 5431
imp 781 5432
all 5433
all 5434
+ 3046 537
= 5436 230
imp 3045 5437
imp 781 5438
all 5439
all 5440
all 5441
spec 822 737 823
spec 5442 1026 5443
spec 5435 1 5444
spec 5429 2437 5445
spec 5424 96 5446
mp 746 5447 829
mp 3022 5448 3086
mp 5386 5420 5449
mp 5358 5384 5450
mp 5330 5356 5451
= 4704 4625
imp 1899 5453
imp 4624 5454
= 4723 11
imp 3426 5456
imp 3590 5457
all 5458
spec 4640 255 4641
spec 5459 741 5460
spec 5455 1704 5461
mp 999 5462 2328
mp 1876 5463 2201
subst 5314 5328 5217 5452 5464
mp 5313 5327 5465
subst 5214 5218 4769 5312 5466
spec 210 4711 280
subst 5211 5212 4769 5467 5468
mp 5187 5210 5469
mp 2407 5470 3648
subst 4765 5019 4769 5186 5471
subst 4765 4769 4756 5018 5472
mp 4762 4763 5473
intro 5474
mp 4722 4760 5475
+ 357 0
= 5477 220
imp 5478 83
all 5479
imp 5480 83
= 3773 219
imp 5482 83
all 5483
imp 5484 83
= 4731 4667
imp 5486 83
all 5487
imp 5488 83
imp 3860 5489
imp 5485 5490
= 3778 338
imp 5492 83
all 5493
imp 5494 83
+ 4906 0
= 5496 4678
imp 5497 83
all 5498
imp 5499 83
imp 92 5500
imp 5495 5501
all 5502
= 3795 96
imp 5504 83
all 5505
imp 5506 83
= 3800 119
imp 5508 83
all 5509
imp 5510 83
imp 92 5511
imp 5507 5512
all 5513
all 5514
spec 128 130 280
spec 5515 111 5516
spec 5503 297 5517
spec 5491 255 5518
mp 5481 5519 280
mp 4701 5520 280
mp 4718 5476 5521
mp 4710 4712 5522
intro 5523
mp 4702 4703 5524
mp 254 280 5525
mp 257 4697 5526
intro 5527
imp 278 83
imp 273 5529
mp 278 280 280
intro 5531
intro 5532
mp 5530 280 5533
intro 5534
dne 5535
mp 278 5528 5536
intro 5537
mp 273 280 280
intro 5539
intro 5540
mp 5530 280 5541
intro 5542
dne 5543
mp 273 5538 5544
intro 5545
imp 265 83
imp 258 5547
mp 265 280 280
intro 5549
intro 5550
mp 5548 280 5551
intro 5552
dne 5553
mp 265 5546 5554
intro 5555
mp 258 280 280
intro 5557
intro 5558
mp 5548 280 5559
intro 5560
dne 5561
mp 258 5556 5562
intro 5563
imp 5530 83
+ 312 0
= 5566 219
imp 5567 83
all 5568
imp 5569 83
imp 5570 268
= 3723 312
imp 5572 83
all 5573
imp 5574 83
imp 5575 145
imp 5576 83
imp 5571 5577
imp 5578 83
imp 5579 3865
= 28 338
imp 5581 83
all 5582
imp 5583 83
imp 5584 3862
+ 338 0
= 5586 20
imp 5587 83
all 5588
imp 5589 83
imp 5590 145
imp 5591 83
imp 5585 5592
imp 5593 83
= 11 338
imp 5595 83
all 5596
imp 5597 83
imp 5594 5598
all 5599
spec 186 111 280
spec 5600 249 5601
spec 5580 0 5602
mp 5565 5603 280
mp 248 5564 5604
intro 5605
imp 5548 83
= 267 219
imp 5608 83
all 5609
imp 5610 83
imp 5611 251
= 3723 266
imp 5613 83
all 5614
imp 5615 83
imp 5616 145
imp 5617 83
imp 5612 5618
imp 5619 83
imp 5620 3865
spec 5600 255 5601
spec 5621 8 5622
mp 5607 5623 280
mp 244 5606 5624
intro 5625
intro 5626
intro 5627
intro 5628
intro 5629
gen 5630
gen 5631
gen 5632
gen 5633
gen 5634
intro 5635
* 338 8
+ 5637 220
* 219 8
+ 5639 111
+ 5638 5640
= 5641 0
* 221 0
+ 5643 223
+ 338 219
* 5645 8
+ 220 111
+ 5646 5647
= 5648 0
+ 70 223
* 96 8
+ 5651 5647
+ 5651 0
= 5652 5653
refl 5650
law 5655
subst 5654 223 8 280 5656
+ 64 5647
= 5648 5658
refl 5644
law 5660
subst 5659 221 20 280 5661
subst 5649 5650 230 5657 5662
* 0 220
* 0 219
+ 96 111
+ 5665 5666
+ 5664 5667
= 0 5648
+ 5664 5665
+ 5670 5666
* 8 219
* 8 338
+ 5672 5673
+ 5674 0
+ 5673 0
+ 5672 5676
= 5675 5677
* 20 338
+ 5679 8
+ 5680 0
+ 5679 11
= 5681 5682
all 5683
spec 26 5664 280
spec 5684 5665 5685
spec 5678 5666 5686
+ 5670 223
+ 5674 5647
= 5689 5675
+ 0 220
= 259 5691
spec 18 111 280
spec 5692 96 5693
refl 5688
law 5695
subst 5690 223 5666 5694 5696
+ 0 5647
= 5648 5698
= 5646 0
+ 220 219
* 5701 0
+ 219 338
* 5703 8
= 5704 0
+ 227 225
+ 5639 5637
= 5707 0
+ 5664 225
+ 5672 5637
+ 5672 0
= 5710 5711
* 338 0
* 0 338
= 5713 5714
spec 66 219 280
spec 5715 0 5716
refl 5709
law 5718
subst 5712 225 5665 5717 5719
+ 0 5637
= 5707 5721
= 225 5665
spec 66 220 280
spec 5723 0 5724
refl 5706
law 5726
subst 5722 227 5664 5725 5727
subst 5708 5709 5670 5720 5728
* 5703 0
+ 225 5713
= 5730 5731
* 4678 0
+ 5713 59
= 5733 5734
all 5735
spec 80 220 280
spec 5736 219 5737
spec 5732 0 5738
subst 5705 5706 5670 5729 5739
= 5646 64
+ 0 338
= 5586 5742
spec 18 219 280
spec 5743 220 5744
refl 5643
law 5746
subst 5741 221 5701 5745 5747
subst 5700 5702 5670 5740 5748
subst 5699 5643 5670 5749 5661
subst 5649 5688 5671 5697 5750
subst 5649 5671 5668 5687 5751
subst 5669 5644 5668 5752 5661
+ 5665 111
+ 5664 96
+ 5754 5755
+ 5673 220
+ 5672 111
+ 5757 5758
= 5759 0
+ 5664 5666
+ 5665 5761
+ 5673 5711
= 5763 5677
* 20 456
+ 5765 11
+ 5765 0
+ 8 5767
= 5766 5768
all 5769
spec 37 5665 280
spec 5770 5664 5771
spec 5764 5666 5772
+ 111 5755
+ 5665 5774
+ 220 5758
+ 5673 5776
= 5777 5676
= 5776 0
+ 5664 223
+ 5672 5647
= 5781 5711
refl 5780
law 5783
subst 5782 223 5666 5694 5784
+ 220 5711
+ 5672 259
= 5786 5787
+ 219 11
+ 8 3723
= 5789 5790
all 5791
spec 37 111 280
spec 5792 5664 5793
spec 5788 96 5794
subst 5779 5780 5761 5785 5795
refl 5775
law 5797
subst 5778 5774 5761 5796 5798
+ 5757 0
+ 5673 259
= 5800 5801
+ 5765 8
+ 5803 0
= 5804 5766
all 5805
spec 26 5665 280
spec 5806 111 5807
spec 5802 5755 5808
subst 5760 5775 5762 5799 5809
subst 5760 5762 5668 5773 5810
+ 5754 228
+ 5757 5640
= 5813 5800
+ 0 111
= 5640 5815
refl 228
law 5817
subst 5816 227 5664 5725 5818
refl 5812
law 5820
subst 5814 228 5755 5819 5821
+ 0 5640
= 5641 5823
= 5638 5691
refl 226
law 5826
subst 5825 225 5665 5717 5827
refl 229
law 5829
subst 5824 226 5754 5828 5830
subst 5642 5812 5756 5822 5831
subst 5642 5756 5668 5811 5832
subst 5642 5668 5644 5753 5833
subst 5642 5644 230 5663 5834
intro 5835
intro 5836
gen 5837
gen 5838
gen 5839
gen 5840
gen 5841
gen 5842
gen 5843
mp 240 5636 5844
intro 5845
+ 384 8
= 0 5847
= 5847 0
spec 6 0 280
= 5847 16
refl 213
law 5852
subst 5851 212 1 1669 5853
subst 5849 5 0 5850 5854
subst 5848 213 0 5855 5853
subst 200 0 213 5856 280
intro 5857
gen 5858
gen 5859
gen 5860
mp 218 5846 5861
intro 5862
= 9 0
+ 0 54
spec 18 0 280
spec 17 54 5866
+ 8 54
= 0 5868
= 5868 0
s 2
s 2212
= 5872 147
refl 5871
law 5874
subst 5873 2 0 2336 5875
addS 0 1
law 5877
subst 5870 5871 147 5876 5878
refl 5865
law 5880
subst 5869 5865 147 5879 5881
subst 5864 5865 209 5867 5882
gen 5883
mp 211 5863 5884
intro 5885
= 223 0
+ 8 20
+ 20 96
= 5889 28
refl 5888
law 5891
subst 5890 20 0 280 5892
+ 0 96
= 223 5894
refl 201
law 5896
subst 5895 96 8 280 5897
subst 5887 5888 11 5893 5898
intro 5899
intro 5900
gen 5901
gen 5902
gen 5903
gen 5904
mp 208 5886 5905
intro 5906
mp 279 282 280
mp 166 280 5908
intro 5909
dne 5910
intro 5911
gen 5912
gen 5913
mp 198 5907 5914
intro 5915
= 0 8
imp 5917 83
spec 169 0 280
spec 168 8 5919
imp 105 83
imp 5921 183
spec 160 8 280
spec 5922 0 5923
mp 154 5924 280
mp 158 5920 5925
imp 200 105
spec 94 8 280
spec 5927 0 5928
refl 0
law 5930
subst 5917 0 8 280 5931
mp 88 5929 5932
mp 92 280 5933
intro 5934
mp 5918 5926 5935
intro 5936
gen 5937
gen 5938
mp 194 5916 5939
intro 5940
imp 101 83
= 16 20
spec 181 8 280
= 5888 0
mp 175 280 280
intro 5946
intro 5947
mp 178 280 5948
intro 5949
dne 5950
= 112 8
imp 5952 83
all 5953
imp 5954 83
imp 5955 83
= 11 111
imp 5957 83
all 5958
imp 5959 83
imp 5956 5960
spec 160 20 280
spec 5961 8 5962
mp 5942 5963 280
mp 174 5951 5964
spec 17 8 5866
subst 5945 11 20 5965 5966
mp 5943 5944 5967
intro 5968
mp 183 280 5969
intro 5970
mp 176 280 280
intro 5972
intro 5973
mp 178 280 5974
intro 5975
dne 5976
mp 101 5977 280
subst 5917 0 1 5978 5931
spec 86 20 280
subst 5960 1 0 5979 5980
mp 183 280 5981
intro 5982
mp 5942 5971 5983
intro 5984
dne 5985
intro 5986
gen 5987
gen 5988
gen 5989
mp 187 5941 5990
intro 5991
= 5477 20
imp 5993 83
all 5994
imp 5995 83
spec 152 0 280
mp 146 5997 280
spec 3775 0 280
+ 297 8
= 6000 0
= 0 96
= 0 117
refl 119
law 6004
subst 6003 119 20 280 6005
refl 20
law 6007
subst 6002 20 119 6006 6008
= 6000 112
= 0 20
refl 8
law 6012
subst 6011 8 147 280 6013
+ 54 5894
+ 96 147
+ 111 9
= 0 6017
= 6017 0
+ 96 209
+ 54 8
+ 111 6021
= 6022 0
+ 54 97
+ 54 3788
= 6025 209
= 112 5815
spec 18 96 280
spec 6027 0 6028
refl 6024
law 6030
subst 6026 97 5894 6029 6031
+ 111 209
+ 54 112
= 6033 6034
+ 220 11
+ 8 259
= 6036 6037
all 6038
spec 37 96 280
spec 6039 54 6040
spec 6035 0 6041
subst 6023 6024 6015 6032 6042
= 6017 112
refl 6016
law 6045
subst 6044 147 209 5883 6046
subst 6019 6020 6015 6043 6047
subst 6018 6016 6015 6048 6046
+ 1258 0
+ 1314 8
= 6051 0
+ 1314 0
= 6053 6034
+ 6021 0
+ 54 11
= 6055 6056
all 6057
spec 26 54 280
spec 6058 96 6059
spec 6054 0 6060
subst 6052 6024 6015 6032 6061
= 6000 16
spec 6027 54 6028
= 0 266
s 1638
s 2279
= 6067 147
refl 6066
law 6069
subst 6068 1638 96 1640 6070
addS 96 1
law 6072
subst 3426 6066 357 6071 6073
refl 249
law 6075
subst 6065 249 357 6074 6076
subst 1313 249 1258 6064 6077
refl 5477
law 6079
subst 6063 357 1258 6078 6080
subst 6001 6050 6015 6062 6081
subst 6001 6015 6016 6049 6082
subst 6010 147 8 6014 6083
subst 6001 119 20 6009 6084
mp 5993 5999 6085
intro 6086
mp 3777 280 6087
intro 6088
gen 6089
mp 150 5998 6090
intro 6091
dne 6092
mp 5996 280 6093
intro 6094
= 96 97
subst 5917 0 1 280 5931
= 0 1638
refl 2147
law 6099
subst 6098 2147 20 2149 6100
subst 6096 1 0 6097 6101
subst 1884 28 8 280 6102
mp 40 280 6103
intro 6104
dne 6105
mp 5996 280 6106
intro 6107
mp 146 6095 6108
intro 6109
dne 6110
mp 5996 280 6111
intro 6112
gen 6113
mp 91 280 6114
intro 6115
dne 6116
intro 6117
intro 6118
gen 6119
gen 6120
mp 170 5992 6121
intro 6122
= 11 130
imp 6124 83
all 6125
imp 6126 83
imp 195 6127
all 6128
imp 160 6129
all 6130
imp 86 83
= 11 1
imp 6133 83
all 6134
imp 6135 83
imp 6132 6136
all 6137
ind 160
spec 86 0 280
mp 86 280 6140
intro 6141
dne 6142
intro 6143
gen 6144
mp 6138 6139 6145
= 28 357
imp 6147 83
all 6148
imp 6149 83
= 11 297
imp 6151 83
all 6152
imp 6153 83
spec 137 0 280
spec 136 20 6155
spec 5961 0 280
= 3773 8
imp 6158 83
all 6159
imp 6160 83
= 3773 9
imp 6162 83
all 6163
imp 6164 83
imp 5955 6165
spec 137 20 280
spec 6166 0 6167
mp 105 6168 280
subst 6161 147 8 6014 6169
mp 5996 280 6170
intro 6171
mp 5921 6157 6172
mp 183 6156 6173
subst 6154 147 8 6014 6174
mp 6150 280 6175
intro 6176
gen 6177
mp 150 5998 6178
intro 6179
dne 6180
mp 6127 280 6181
intro 6182
= 11 357
imp 6184 83
all 6185
imp 6186 83
spec 86 9 280
subst 6187 1 0 6097 6188
mp 6127 280 6189
intro 6190
mp 146 6183 6191
intro 6192
dne 6193
intro 6194
gen 6195
intro 6196
gen 6197
mp 6131 6146 6198
mp 161 6123 6199
intro 6200
= 147 1
imp 6202 83
= 9 147
imp 6204 83
all 6205
imp 6206 83
imp 6203 6207
imp 152 6208
all 6209
imp 3637 83
= 1 147
imp 6212 83
all 6213
imp 6214 83
imp 6211 6215
ind 152
mp 3637 280 3643
intro 6218
dne 6219
intro 6220
mp 6216 6217 6221
= 147 147
spec 6205 0 280
refl 147
law 6225
mp 6223 6224 6226
intro 6227
intro 6228
intro 6229
gen 6230
mp 6210 6222 6231
mp 153 6201 6232
intro 6233
nz 0
law 6235
+ 8 147
= 6237 2212
+ 0 9
= 6239 2
= 9 1
imp 6240 6241
+ 0 130
= 6243 16
= 130 8
imp 6244 6245
all 6246
spec 49 147 280
spec 6247 1 6248
spec 6242 8 6249
+ 20 9
= 6251 0
+ 130 8
= 6253 0
= 0 2147
refl 2212
law 6256
subst 6255 2212 8 2214 6257
subst 6254 8 2212 6258 280
+ 54 16
= 0 6253
+ 1555 8
= 6262 0
+ 54 21
= 6264 209
= 28 45
spec 18 8 280
spec 6266 0 6267
refl 6056
law 6269
subst 6265 11 16 6268 6270
+ 1555 0
+ 54 28
= 6272 6273
spec 6058 8 6059
spec 6274 0 6275
subst 6263 6056 6260 6271 6276
= 6253 16
= 130 0
spec 6266 54 6267
= 0 255
= 255 0
s 2147
= 6283 147
refl 5872
law 6285
subst 6284 2212 8 2214 6286
addS 8 1
law 6288
subst 6282 5872 9 6287 6289
refl 5868
law 6291
subst 6281 5868 9 6290 6292
subst 6279 5868 6021 6280 6293
refl 10
law 6295
subst 6278 9 6021 6294 6296
subst 6254 6055 6260 6277 6297
subst 6261 10 6260 6298 6296
+ 8 209
+ 20 6021
= 6301 0
+ 20 209
= 6303 6273
+ 96 11
+ 8 97
= 6305 6306
all 6307
spec 37 8 280
spec 6308 54 6309
spec 6304 0 6310
subst 6302 6056 6260 6271 6311
= 6251 28
refl 6237
law 6314
subst 6313 147 209 5883 6315
subst 6252 6300 6260 6312 6316
subst 6252 6260 10 6299 6317
subst 6252 10 2212 6259 6318
mp 6238 6250 6319
mp 6202 6236 6320
mp 83 280 6321
intro 6322
gen 6323
mp 141 280 6324
intro 6325
dne 6326
intro 6327
gen 6328
mp 144 6234 6329
intro 6330
= 5477 130
imp 6332 83
all 6333
imp 6334 83
spec 6333 0 280
+ 357 8
= 6337 147
= 0 119
refl 28
law 6340
subst 6339 28 8 280 6341
subst 6011 8 28 6342 6013
= 6337 0
+ 54 45
s 28
s 119
= 0 6347
= 6347 0
+ 45 54
+ 8 96
+ 6351 54
= 6352 0
+ 0 1555
= 6300 6056
spec 37 0 280
spec 36 54 6356
spec 6355 20 6357
+ 0 255
+ 8 249
= 6360 11
= 97 5894
spec 18 20 280
spec 6362 54 6363
refl 6359
law 6365
subst 6361 255 1555 6364 6366
+ 6351 0
= 6368 6306
spec 26 0 280
spec 25 20 6370
spec 6369 54 6371
subst 6353 6359 6354 6367 6372
subst 6353 6354 6345 6358 6373
s 45
= 0 6352
+ 45 1
s 6377
+ 6351 1
s 6379
= 6380 147
add0 45
law 6382
refl 6378
law 6384
subst 6381 6377 45 6383 6385
addS 45 1
law 6387
subst 6353 6378 6375 6386 6388
refl 6350
law 6390
subst 6376 6350 6375 6389 6391
= 6347 147
spec 6362 0 6363
refl 6346
law 6395
subst 6393 28 45 6394 6396
subst 6349 6375 6350 6392 6397
subst 6349 6350 6345 6374 6398
subst 6348 6346 6345 6399 6396
+ 1258 8
= 6401 0
+ 54 119
= 6403 209
refl 6273
law 6405
subst 6404 28 45 6394 6406
= 6050 6024
spec 6058 20 6059
spec 6408 0 6409
subst 6402 6273 6345 6407 6410
= 6337 16
= 0 249
= 6066 147
refl 6283
law 6415
subst 6414 2147 20 2149 6416
addS 20 1
law 6418
subst 1899 6283 130 6417 6419
refl 255
law 6421
subst 6413 255 130 6420 6422
subst 4916 255 1555 6364 6423
refl 131
law 6425
subst 6412 130 1555 6424 6426
subst 6344 6272 6345 6411 6427
subst 6344 6345 6346 6400 6428
subst 6338 28 8 6343 6429
mp 132 6336 6430
intro 6431
mp 6335 280 6432
intro 6433
gen 6434
mp 91 280 6435
intro 6436
dne 6437
intro 6438
gen 6439
gen 6440
mp 138 6331 6441
intro 6442
+ 220 96
+ 6444 0
= 6445 117
imp 6446 83
all 6447
imp 6448 83
+ 219 111
+ 6450 0
= 6451 6444
imp 6452 83
all 6453
imp 6454 83
+ 6444 11
= 6456 117
spec 6453 11 280
+ 6450 21
= 6459 5894
= 0 220
= 0 3591
refl 3801
law 6463
subst 6462 3801 111 280 6464
refl 111
law 6466
subst 6461 111 3801 6465 6467
+ 3591 0
= 6459 6469
= 0 3788
refl 97
law 6472
subst 6471 97 20 280 6473
subst 6002 20 97 6474 6008
= 6459 0
+ 8 283
+ 0 6477
+ 3801 97
+ 3591 3788
= 0 6480
= 6480 0
+ 8 220
+ 6483 5894
+ 20 219
+ 8 111
+ 6485 6486
= 6487 0
+ 0 283
+ 8 6489
spec 6308 0 6309
spec 35 283 6491
+ 220 5894
+ 8 6493
+ 219 6486
+ 20 6495
= 6496 28
= 6495 0
+ 0 6444
+ 8 6450
= 6500 11
+ 0 219
= 3723 6502
spec 18 220 280
spec 6503 96 6504
refl 6499
law 6506
subst 6501 6444 283 6505 6507
+ 338 11
+ 8 5586
= 6509 6510
all 6511
spec 37 220 280
spec 6512 0 6513
spec 5791 96 6514
subst 6498 6499 6489 6508 6515
refl 6494
law 6517
subst 6497 6493 6489 6516 6518
+ 6485 0
+ 20 3723
= 6520 6521
+ 119 0
= 6523 6305
all 6524
spec 26 8 280
spec 6525 220 6526
spec 6522 5894 6527
subst 6488 6494 6490 6519 6528
subst 6488 6490 6478 6492 6529
+ 6483 97
+ 6485 3788
= 6532 6520
refl 6531
law 6534
subst 6533 97 5894 6029 6535
+ 0 3788
= 6480 6537
spec 6503 8 6504
refl 6479
law 6540
subst 6538 3801 6483 6539 6541
subst 6482 6531 6484 6536 6542
subst 6482 6484 6478 6530 6543
subst 6481 6479 6478 6544 6541
+ 283 16
+ 311 5888
= 6547 0
+ 0 6483
+ 96 6549
+ 8 6485
+ 111 6551
= 6552 0
+ 96 6483
+ 0 6554
+ 111 6485
+ 8 6556
= 6557 11
+ 111 28
+ 20 112
= 6559 6560
spec 6039 8 6040
spec 6561 220 6562
refl 6555
law 6564
subst 6558 6554 6477 6563 6565
+ 111 11
+ 8 112
= 6567 6568
spec 6039 0 6040
spec 6569 6483 6570
subst 6553 6555 6478 6566 6571
+ 220 16
+ 96 6573
+ 219 5888
+ 111 6575
= 6576 112
= 6575 0
+ 0 3801
+ 8 3591
= 6580 11
refl 6579
law 6582
subst 6581 3801 6483 6539 6583
spec 5791 8 6514
subst 6578 6579 6549 6584 6585
refl 6574
law 6587
subst 6577 6573 6549 6586 6588
+ 311 0
+ 111 3723
= 6590 6591
+ 3801 0
= 6593 6036
all 6594
spec 26 96 280
spec 6595 220 6596
spec 6592 16 6597
subst 6548 6574 6550 6589 6598
subst 6548 6550 6478 6572 6599
+ 283 11
+ 311 21
= 6602 6590
refl 6601
law 6604
subst 6603 11 16 6268 6605
+ 0 21
= 6459 6607
refl 6456
law 6609
subst 6608 6444 283 6505 6610
subst 6476 6601 6546 6606 6611
subst 6476 6546 6478 6600 6612
subst 6476 6478 6479 6545 6613
subst 6470 97 20 6475 6614
subst 6460 3801 111 6468 6615
mp 6457 6458 6616
intro 6617
mp 6455 280 6618
intro 6619
gen 6620
mp 100 280 6621
intro 6622
dne 6623
mp 6449 280 6624
intro 6625
gen 6626
mp 115 280 6627
intro 6628
dne 6629
intro 6630
intro 6631
gen 6632
gen 6633
gen 6634
gen 6635
mp 129 6443 6636
intro 6637
= 112 20
imp 6639 83
all 6640
imp 6641 83
= 259 96
imp 6643 83
all 6644
imp 6645 83
= 6567 20
spec 6644 11 280
+ 220 21
= 6649 0
= 6649 16
= 0 111
= 0 2125
refl 3788
law 6654
subst 6653 3788 96 280 6655
refl 96
law 6657
subst 6652 96 3788 6656 6658
+ 0 6486
+ 3788 0
+ 2125 8
= 0 6662
= 6662 0
+ 6486 0
+ 20 220
+ 6666 8
= 6667 0
+ 8 5815
spec 35 111 6491
+ 20 3801
= 6671 28
spec 5692 0 5693
refl 6568
law 6674
subst 6672 112 5815 6673 6675
+ 6666 0
+ 20 259
= 6677 6678
spec 6525 111 6526
spec 6679 0 6680
subst 6668 6568 6669 6676 6681
subst 6668 6669 6660 6670 6682
= 6662 16
spec 5692 8 5693
refl 6661
law 6686
subst 6684 3788 6486 6685 6687
subst 6664 6665 6660 6683 6688
subst 6663 6661 6660 6689 6687
+ 111 16
+ 220 5888
= 6692 0
+ 8 2125
= 6694 11
refl 6537
law 6696
subst 6695 3788 6486 6685 6697
spec 5792 0 5793
spec 6038 8 6699
subst 6693 6537 6660 6698 6700
= 6649 259
refl 6567
law 6703
subst 6702 11 16 6268 6704
subst 6650 6691 6660 6701 6705
subst 6650 6660 6661 6690 6706
subst 6651 3788 96 6659 6707
subst 6650 97 20 6475 6708
mp 6647 6648 6709
intro 6710
mp 6646 280 6711
intro 6712
gen 6713
mp 100 280 6714
intro 6715
dne 6716
mp 6642 280 6717
intro 6718
gen 6719
mp 100 280 6720
intro 6721
dne 6722
intro 6723
intro 6724
gen 6725
gen 6726
gen 6727
mp 110 6638 6728
intro 6729
= 2212 0
spec 90 1 280
= 2147 0
subst 6733 8 0 280 2214
mp 6731 6732 6734
intro 6735
intro 6736
gen 6737
gen 6738
mp 95 6730 6739
intro 6740
spec 84 0 280
mp 6 6742 5850
intro 6743
gen 6744
mp 87 6741 6745
intro 6746
* 201 8
= 6748 0
* 0 21
* 8 201
= 6751 0
* 0 20
+ 6753 64
* 8 96
* 8 20
+ 6755 6756
= 6757 0
+ 70 64
+ 5651 6756
= 6760 5653
spec 66 0 280
spec 65 8 6762
refl 6759
law 6764
subst 6761 64 59 6763 6765
+ 0 6756
= 6757 6767
spec 65 20 6762
refl 6754
law 6770
subst 6768 6753 70 6769 6771
subst 6758 6759 77 6766 6772
* 8 97
+ 6755 59
= 6774 6775
spec 74 0 280
spec 73 20 6777
spec 6776 8 6778
subst 6752 6754 77 6773 6779
* 201 0
* 0 201
= 6781 6782
spec 66 21 280
spec 6783 0 6784
subst 6749 6750 77 6780 6785
gen 6786
gen 6787
gen 6788
mp 81 6747 6789
intro 6790
* 20 6237
* 20 147
+ 69 6793
= 6792 6794
imp 72 6795
all 6796
* 8 2
* 8 1
+ 59 6799
= 6798 6800
ind 72
* 20 2212
= 6803 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 6807 6808
* 20 1
= 0 6810
mul0 8
law 6812
refl 6799
law 6814
subst 6811 6799 1 6813 6815
refl 6806
law 6817
subst 6809 1 6799 6816 6818
= 0 6807
add0 59
law 6821
subst 6820 6806 59 6822 6818
subst 6805 6806 6800 6819 6823
= 6803 70
refl 6798
law 6826
subst 6825 2 0 2336 6827
subst 6804 59 6800 6824 6828
mp 6801 6802 6829
* 96 6251
= 6831 0
* 20 12
s 21
* 96 6834
= 6835 0
+ 68 20
* 96 21
+ 6838 96
= 6839 0
+ 71 20
* 96 20
+ 6842 5651
+ 6843 96
= 6844 0
+ 70 20
+ 69 6846
+ 5651 96
+ 6842 6848
+ 6842 0
= 6849 6850
* 96 9
= 0 6852
mulS 20 0
law 6854
refl 6793
law 6856
subst 6853 6793 6846 6855 6857
refl 6847
law 6859
subst 6851 6846 6793 6858 6860
+ 6843 0
+ 6842 5653
= 6862 6863
* 111 96
+ 6865 8
+ 6866 0
+ 6865 11
= 6867 6868
all 6869
spec 26 69 280
spec 6870 70 6871
spec 6864 20 6872
subst 6845 6847 6794 6861 6873
= 6839 5894
refl 6837
law 6876
subst 6875 68 71 280 6877
subst 6840 6841 6794 6874 6878
mulS 20 11
law 6880
subst 6836 6837 6794 6879 6881
* 96 0
= 6831 6883
addS 8 0
law 6885
refl 6792
law 6887
subst 6884 6237 12 6886 6888
subst 6832 6833 6794 6882 6889
intro 6890
gen 6891
mp 6797 6830 6892
gen 6893
gen 6894
mp 75 6791 6895
intro 6896
* 8 147
* 147 8
= 6898 6899
imp 65 6900
all 6901
* 0 1
= 6903 51
ind 65
= 6799 0
= 0 383
refl 51
law 6908
subst 6907 51 1 1691 6909
mul0 0
law 6911
subst 6906 1 51 6910 6912
mp 6904 6905 6913
* 20 9
= 6915 0
+ 59 8
+ 69 20
= 6918 0
+ 64 8
* 9 20
= 0 6921
spec 62 0 280
spec 61 8 6923
refl 6899
law 6925
subst 6922 6899 6920 6924 6926
= 6918 45
refl 6917
law 6929
subst 6928 59 64 280 6930
subst 6919 6920 6899 6927 6931
mulS 8 0
law 6933
subst 6916 6917 6899 6932 6934
intro 6935
gen 6936
mp 6902 6914 6937
gen 6938
mp 67 6897 6939
intro 6940
* 9 147
+ 6898 147
= 6942 6943
imp 61 6944
all 6945
* 147 1
+ 6903 1
= 6947 6948
ind 61
* 9 1
= 6951 0
+ 6799 1
= 0 6953
add0 6903
law 6955
refl 6948
law 6957
subst 6954 6948 6903 6956 6958
= 0 6799
refl 6903
law 6961
subst 6960 6903 1 6912 6962
subst 2411 6903 6948 6959 6963
mul0 147
law 6965
subst 6952 1 6948 6964 6966
mp 6949 6950 6967
* 130 9
= 6969 0
+ 58 9
* 130 8
+ 6972 130
= 6973 0
+ 60 9
+ 69 8
+ 6976 130
= 6977 0
+ 60 8
s 6979
+ 6976 20
s 6981
= 6982 0
+ 6917 0
s 6984
+ 6918 8
s 6986
= 6987 0
+ 6917 147
+ 6918 9
= 6990 6239
= 0 6915
refl 6898
law 6993
subst 6992 6898 6917 6934 6994
refl 6989
law 6996
subst 6991 6917 6898 6995 6997
= 0 6990
addS 6917 0
law 7000
subst 6999 6989 6985 7001 6997
subst 6988 6989 6943 6998 7002
= 6982 147
+ 6976 0
+ 6808 8
= 7005 7006
+ 6842 8
+ 7008 0
+ 6850 8
= 7009 7010
all 7011
spec 32 59 280
spec 7012 0 7013
spec 7007 8 7014
refl 6980
law 7016
subst 7004 6979 6984 7015 7017
subst 6983 6985 6943 7003 7018
addS 60 8
law 7020
subst 6978 6980 6943 7019 7021
= 6973 6243
refl 6971
law 7024
subst 7023 58 60 280 7025
subst 6974 6975 6943 7022 7026
mulS 9 0
law 7028
subst 6970 6971 6943 7027 7029
intro 7030
gen 7031
mp 6946 6968 7032
gen 7033
mp 63 6941 7034
intro 7035
* 54 147
= 7037 147
imp 56 7038
all 7039
* 54 1
= 7041 1
ind 56
mul0 54
law 7044
mp 7042 7043 7045
* 54 9
= 7047 0
+ 370 54
= 7049 0
s 967
+ 370 1
s 7052
= 7053 0
s 55
s 370
= 7056 147
refl 7055
law 7058
subst 7057 55 0 280 7059
= 7053 147
add0 55
law 7062
refl 7051
law 7064
subst 7061 967 55 7063 7065
subst 7054 7055 147 7060 7066
addS 55 1
law 7068
subst 7050 7051 147 7067 7069
mulS 54 0
law 7071
subst 7048 2603 147 7070 7072
intro 7073
gen 7074
mp 7040 7046 7075
mp 57 7036 7076
intro 7077
* 1 147
= 7079 1
imp 52 7080
all 7081
* 1 1
= 7083 1
ind 52
mul0 1
law 7086
mp 7084 7085 7087
* 1 9
= 7089 0
+ 383 1
= 7091 0
add0 51
law 7093
subst 7092 51 1 280 7094
mulS 1 0
law 7096
subst 7090 667 1 7095 7097
intro 7098
gen 7099
mp 7082 7088 7100
mp 53 7078 7101
intro 7102
= 97 28
= 96 20
imp 7104 7105
= 112 11
imp 7107 2119
all 7108
spec 43 20 280
spec 7109 8 7110
spec 7106 0 7111
= 119 0
= 6351 0
subst 7114 16 11 5966 280
subst 7113 45 11 7115 6394
mp 39 7112 7116
intro 7117
gen 7118
gen 7119
gen 7120
mp 50 7103 7121
intro 7122
+ 20 147
= 7124 6237
imp 7125 40
imp 41 7126
all 7127
= 2212 2
imp 7129 88
ind 41
subst 6733 2 0 2336 280
subst 200 2212 0 7132 6258
intro 7133
mp 7130 7131 7134
= 6346 12
inj 28 11
law 7137
+ 96 9
= 7139 0
subst 7140 6237 12 6886 280
= 0 7139
addS 20 0
law 7143
refl 7124
law 7145
subst 7142 7124 6346 7144 7146
subst 6349 7124 12 7141 7147
mp 7136 7138 7148
mp 39 280 7149
intro 7150
intro 7151
gen 7152
mp 7128 7135 7153
gen 7154
gen 7155
mp 44 7123 7156
intro 7157
+ 96 21
= 7159 0
+ 201 8
= 7161 0
+ 5888 0
+ 5889 0
+ 20 97
= 7164 7165
spec 6525 20 6526
spec 7166 0 7167
= 7161 16
spec 6362 8 6363
refl 22
law 7171
subst 7169 21 5888 7170 7172
subst 7162 7163 34 7168 7173
= 0 7161
+ 201 0
+ 96 28
= 7176 7177
= 6661 6567
all 7179
spec 26 20 280
spec 7180 8 7181
spec 7178 0 7182
subst 7175 22 23 7183 7172
subst 7160 22 34 7174 7184
gen 7185
gen 7186
gen 7187
mp 38 7158 7188
intro 7189
+ 20 16
+ 119 20
= 0 7192
spec 7180 0 7181
spec 6524 8 7194
refl 29
law 7196
subst 7193 29 7191 7195 7197
= 7159 97
refl 23
law 7200
subst 7199 11 16 6268 7201
subst 7160 7191 29 7198 7202
subst 7162 23 29 7203 7183
gen 7204
gen 7205
gen 7206
mp 33 7190 7207
intro 7208
+ 21 147
+ 20 6237
= 7210 7211
imp 24 7212
all 7213
+ 11 1
+ 8 2
= 7215 7216
ind 24
+ 21 1
= 7219 0
= 21 28
= 0 2212
refl 2
law 7223
subst 7222 2 0 2336 7224
refl 11
law 7226
subst 7221 0 2 7225 7227
add0 11
law 7229
subst 7220 11 7216 7228 7230
mp 7217 7218 7231
+ 201 9
= 7233 0
s 22
s 7161
= 7236 0
s 23
s 7159
= 7239 0
+ 20 12
+ 96 6834
= 7242 97
= 0 6251
subst 7244 6237 12 6886 6315
refl 7241
law 7246
subst 7243 12 6237 7245 7247
= 0 7242
addS 20 11
law 7250
subst 7249 7241 7238 7251 7247
subst 7240 7241 7211 7248 7252
= 7236 147
refl 7235
law 7255
subst 7254 22 23 280 7256
subst 7237 7238 7211 7253 7257
addS 21 0
law 7259
subst 7234 7235 7211 7258 7260
intro 7261
gen 7262
mp 7214 7232 7263
gen 7264
gen 7265
mp 27 7209 7266
intro 7267
+ 147 8
= 6237 7269
imp 17 7270
all 7271
= 2 5
ind 17
= 0 2206
refl 5
law 7276
subst 7275 5 0 5850 7277
subst 6731 0 5 7278 2336
mp 7273 7274 7279
= 6834 0
s 16
+ 9 20
= 0 7283
spec 14 0 280
spec 13 8 7285
refl 7269
law 7287
subst 7284 7269 7282 7286 7288
= 6834 147
refl 12
law 7291
subst 7290 11 16 280 7292
subst 7281 7282 7269 7289 7293
subst 6252 12 7269 7294 6886
intro 7295
gen 7296
mp 7272 7280 7297
gen 7298
mp 19 7268 7299
intro 7300
+ 9 147
s 6237
= 7302 7303
imp 13 7304
all 7305
+ 147 1
= 7307 5871
ind 13
+ 9 1
= 7310 0
subst 6204 0 2 7225 6226
add0 147
law 7313
subst 7311 147 5871 7312 7314
mp 7308 7309 7315
+ 130 9
= 7317 0
s 10
s 6253
= 7320 0
s 12
s 6834
= 7323 147
refl 7322
law 7325
subst 7324 12 6237 7245 7326
= 7320 147
refl 7319
law 7329
subst 7328 10 12 280 7330
subst 7321 7322 7303 7327 7331
addS 9 0
law 7333
subst 7318 7319 7303 7332 7334
intro 7335
gen 7336
mp 7306 7316 7337
gen 7338
mp 15 7301 7339
intro 7340
+ 1 147
= 7342 147
imp 6 7343
all 7344
ind 6
mp 746 7346 1646
+ 1 9
= 7348 0
s 5
s 2206
= 7351 147
refl 7350
law 7353
subst 7352 5 0 280 7354
addS 1 0
law 7356
subst 7349 7350 147 7355 7357
intro 7358
gen 7359
mp 7345 7347 7360
mp 7 7341 7361
intro 7362
gen 2336
mp 4 7363 7364"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n4) → False)) → False))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n2)) → (∃ n5 : Nat, (((Nat.succ n3) + n5) = n4)))))))))))) :=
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
