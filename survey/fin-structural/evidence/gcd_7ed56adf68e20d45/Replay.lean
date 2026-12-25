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
v n3
+ 12 2
v n1
+ 13 14
= 15 0
imp 11 16
+ 6 4
= 18 3
imp 19 8
all 20
imp 21 8
= 14 1
imp 22 23
imp 24 8
imp 17 25
imp 26 8
+ 13 4
= 28 6
imp 29 8
all 30
imp 31 8
v n2
+ 33 2
+ 34 4
= 35 0
imp 32 36
= 18 13
imp 38 8
all 39
imp 40 8
= 4 1
imp 41 42
imp 43 8
imp 37 44
imp 45 8
s 0
+ 47 4
= 48 6
imp 49 8
all 50
imp 51 8
s 12
+ 53 4
= 54 6
imp 55 8
all 56
imp 57 8
= 14 4
= 12 33
imp 59 60
imp 58 61
imp 52 62
imp 46 63
imp 27 64
all 65
all 66
all 67
all 68
all 69"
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
= 28 96
imp 175 83
all 176
imp 177 83
imp 178 155
imp 101 145
imp 180 83
imp 179 181
imp 182 83
= 11 96
imp 184 83
all 185
imp 186 83
imp 183 187
all 188
all 189
all 190
= 5 20
imp 192 83
all 193
imp 194 83
imp 195 82
= 28 1
imp 197 83
all 198
imp 199 83
imp 200 145
imp 201 83
imp 196 202
imp 203 83
= 0 8
imp 204 205
all 206
all 207
= 10 20
imp 209 83
all 210
imp 211 83
imp 154 212
all 213
all 214
imp 166 83
imp 216 158
all 217
all 218
= 96 8
= 20 0
+ 96 20
= 222 11
imp 221 223
imp 220 224
all 225
all 226
all 227
all 228
+ 54 0
= 147 230
all 231
* 1 20
+ 233 0
= 8 234
imp 88 235
all 236
all 237
all 238
v n6
v n5
+ 240 241
= 242 20
+ 111 96
= 244 8
* 240 0
+ 246 111
* 241 0
+ 248 96
+ 247 249
+ 70 8
= 250 251
imp 245 252
imp 243 253
all 254
all 255
all 256
all 257
all 258
all 259
all 260
= 28 241
imp 262 83
all 263
imp 264 83
= 11 241
imp 266 83
all 267
imp 268 83
= 5 96
imp 270 83
all 271
imp 272 83
+ 1 96
= 274 20
imp 273 275
= 97 1
imp 277 83
all 278
imp 279 83
= 96 1
imp 280 281
imp 282 83
imp 276 283
imp 284 83
= 5 111
imp 286 83
all 287
imp 288 83
imp 289 270
= 112 1
imp 291 83
all 292
imp 293 83
imp 294 145
imp 295 83
imp 290 296
imp 297 83
= 0 96
imp 298 299
hyp
spec 207 20 301
spec 300 96 302
+ 111 54
+ 304 0
= 305 241
imp 306 83
all 307
imp 308 83
+ 96 54
+ 310 8
= 311 111
imp 309 312
+ 241 0
= 314 304
imp 315 83
all 316
imp 317 83
= 8 1
imp 318 319
+ 310 0
= 321 241
imp 322 83
all 323
imp 324 83
+ 20 54
+ 326 0
= 327 111
imp 325 328
= 314 310
imp 330 83
all 331
imp 332 83
imp 333 145
+ 1 111
= 97 335
imp 336 83
all 337
imp 338 83
+ 335 0
= 340 96
imp 341 83
all 342
imp 343 83
+ 1 241
+ 345 0
= 346 8
imp 347 83
all 348
imp 349 83
= 11 345
imp 351 83
all 352
imp 353 83
= 335 0
imp 354 355
imp 350 356
spec 173 274 301
spec 357 20 358
s 96
+ 360 0
= 361 335
imp 362 83
all 363
imp 364 83
imp 365 83
s 111
+ 367 0
= 368 8
imp 369 83
all 370
imp 371 83
imp 372 83
= 11 111
imp 374 83
all 375
imp 376 83
imp 373 377
spec 218 20 301
spec 378 274 379
+ 20 241
+ 381 311
+ 382 335
s 383
+ 384 0
= 385 383
imp 386 83
all 387
imp 388 83
+ 8 111
+ 390 327
+ 391 274
spec 143 392 301
+ 304 20
+ 8 394
+ 395 241
+ 396 360
+ 397 0
= 398 383
imp 399 83
all 400
imp 401 83
= 385 397
imp 403 83
all 404
imp 405 83
+ 96 240
+ 407 394
+ 408 345
s 409
+ 410 0
+ 241 54
+ 412 96
+ 20 413
+ 414 240
+ 415 367
= 411 416
imp 417 83
all 418
imp 419 83
+ 416 0
= 421 8
imp 422 83
all 423
imp 424 83
= 411 8
imp 426 83
all 427
imp 428 83
imp 425 429
imp 420 430
v n7
+ 111 432
+ 433 413
+ 1 240
+ 434 435
s 436
+ 437 0
= 438 20
imp 439 83
all 440
imp 441 83
= 438 8
imp 443 83
all 444
imp 445 83
imp 92 446
imp 442 447
all 448
+ 0 311
+ 450 111
+ 451 130
s 392
spec 109 453 301
spec 449 452 454
spec 431 392 455
+ 453 1
= 457 452
spec 404 1 301
+ 384 1
= 460 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 465 466
+ 464 467
+ 463 468
+ 462 469
+ 55 470
= 0 397
= 397 0
+ 465 54
+ 464 474
+ 233 475
+ 462 476
+ 55 477
* 1 8
* 1 96
* 1 111
+ 481 54
+ 480 482
+ 463 483
+ 479 484
+ 51 485
+ 478 486
+ 477 485
= 488 470
+ 54 1
= 490 54
* 54 241
+ 492 54
+ 465 493
+ 480 494
+ 463 495
* 1 241
+ 497 54
+ 481 498
+ 464 499
+ 233 500
+ 496 501
+ 492 466
+ 465 503
+ 464 504
+ 463 505
= 502 506
+ 55 496
+ 51 501
+ 508 509
+ 55 506
= 510 511
imp 507 512
imp 491 513
* 54 240
+ 515 54
+ 492 516
+ 481 517
+ 464 518
* 1 240
+ 520 54
+ 497 521
+ 465 522
+ 480 523
+ 519 524
= 525 8
+ 55 519
+ 51 524
+ 527 528
+ 55 8
= 529 530
imp 526 531
imp 491 532
all 533
= 490 20
* 54 432
+ 536 54
+ 515 537
+ 497 538
+ 465 539
* 1 432
+ 541 54
+ 520 542
+ 492 543
+ 481 544
+ 540 545
= 546 8
+ 55 540
+ 51 545
+ 548 549
= 550 251
imp 547 551
imp 535 552
all 553
all 554
v n8
* 54 556
+ 557 54
+ 536 558
+ 520 559
+ 492 560
+ 561 96
= 562 8
+ 55 561
+ 51 96
+ 564 565
= 566 251
imp 563 567
imp 535 568
all 569
all 570
all 571
+ 55 111
+ 573 565
= 574 251
imp 245 575
imp 535 576
all 577
all 578
all 579
all 580
+ 54 241
= 582 20
+ 573 249
= 584 251
imp 245 585
imp 583 586
all 587
all 588
all 589
all 590
all 591
spec 260 54 301
spec 592 1 593
spec 581 477 594
spec 572 485 595
spec 555 54 596
spec 534 470 597
spec 514 0 598
spec 3 54 301
mp 491 599 600
+ 476 484
= 602 469
+ 495 500
= 604 505
+ 55 495
+ 51 500
+ 606 607
+ 55 505
= 608 609
imp 605 610
imp 491 611
+ 518 523
= 613 8
+ 55 518
+ 51 523
+ 615 616
= 617 530
imp 614 618
imp 491 619
all 620
+ 539 544
= 622 8
+ 55 539
+ 51 544
+ 624 625
= 626 251
imp 623 627
imp 535 628
all 629
all 630
+ 560 96
= 632 8
+ 55 560
+ 634 565
= 635 251
imp 633 636
imp 535 637
all 638
all 639
all 640
spec 581 476 594
spec 641 484 642
spec 631 54 643
spec 621 469 644
spec 612 8 645
mp 491 646 600
+ 475 483
= 648 468
+ 1 54
= 650 54
+ 494 499
= 652 504
+ 51 494
+ 55 499
+ 654 655
+ 55 504
= 656 657
imp 653 658
imp 651 659
+ 517 522
= 661 8
+ 51 517
+ 55 522
+ 663 664
= 665 530
imp 662 666
imp 651 667
all 668
= 650 20
+ 538 543
= 671 8
+ 51 538
+ 55 543
+ 673 674
= 675 251
imp 672 676
imp 670 677
all 678
all 679
+ 559 96
= 681 8
+ 51 559
+ 55 96
+ 683 684
= 685 251
imp 682 686
imp 670 687
all 688
all 689
all 690
+ 51 111
+ 692 684
= 693 251
imp 245 694
imp 670 695
all 696
all 697
all 698
all 699
= 345 20
+ 692 249
= 702 251
imp 245 703
imp 701 704
all 705
all 706
all 707
all 708
all 709
spec 260 1 301
spec 710 54 711
spec 700 475 712
spec 691 483 713
spec 680 54 714
spec 669 468 715
spec 660 20 716
spec 6 54 301
mp 651 717 718
+ 474 482
= 720 467
+ 493 498
= 722 503
+ 55 493
+ 51 498
+ 724 725
+ 55 503
= 726 727
imp 723 728
imp 491 729
+ 516 521
= 731 8
+ 55 516
+ 51 521
+ 733 734
= 735 530
imp 732 736
imp 491 737
all 738
+ 537 542
= 740 8
+ 55 537
+ 51 542
+ 742 743
= 744 251
imp 741 745
imp 535 746
all 747
all 748
+ 558 96
= 750 8
+ 55 558
+ 752 565
= 753 251
imp 751 754
imp 535 755
all 756
all 757
all 758
spec 581 474 594
spec 759 482 760
spec 749 54 761
spec 739 467 762
spec 730 96 763
mp 491 764 600
+ 54 54
= 766 466
+ 55 54
+ 51 54
+ 768 769
+ 55 466
= 770 771
imp 767 772
imp 491 773
= 766 8
= 770 530
imp 775 776
imp 491 777
all 778
= 770 251
imp 775 780
imp 535 781
all 782
all 783
+ 54 96
= 785 8
+ 768 565
= 787 251
imp 786 788
imp 535 789
all 790
all 791
all 792
spec 581 54 594
spec 793 54 794
spec 784 54 795
spec 779 466 796
spec 774 111 797
mp 491 798 600
= 766 0
s 490
= 801 147
refl 801
law 803
subst 802 490 54 600 804
addS 54 1
law 806
subst 800 801 466 805 807
mp 767 799 808
mp 721 765 809
mp 649 719 810
mp 603 647 811
mp 489 601 812
= 130 486
= 451 478
+ 462 496
= 396 816
= 360 0
+ 816 0
= 397 819
imp 818 820
imp 817 821
= 415 8
= 367 0
= 416 11
imp 824 825
imp 823 826
all 827
+ 240 54
+ 829 111
+ 96 830
+ 831 432
= 832 8
+ 832 20
= 834 11
imp 221 835
imp 833 836
all 837
all 838
spec 228 451 301
spec 839 130 840
spec 828 478 841
spec 822 486 842
= 396 0
+ 464 482
+ 233 845
+ 462 846
+ 55 847
+ 465 1
+ 480 849
+ 233 850
+ 479 851
+ 51 852
+ 848 853
+ 847 852
= 855 477
+ 465 498
+ 480 857
+ 463 858
+ 492 1
+ 481 860
+ 480 861
+ 233 862
+ 859 863
= 864 496
+ 55 859
+ 51 863
+ 866 867
= 868 508
imp 865 869
imp 491 870
+ 492 521
+ 481 872
+ 464 873
+ 515 1
+ 497 875
+ 481 876
+ 480 877
+ 874 878
= 879 8
+ 55 874
+ 51 878
+ 881 882
= 883 530
imp 880 884
imp 491 885
all 886
+ 515 542
+ 497 888
+ 465 889
+ 536 1
+ 520 891
+ 497 892
+ 481 893
+ 890 894
= 895 8
+ 55 890
+ 51 894
+ 897 898
= 899 251
imp 896 900
imp 535 901
all 902
all 903
* 1 556
+ 905 54
+ 536 906
+ 520 907
+ 492 908
+ 909 96
= 910 8
+ 55 909
+ 912 565
= 913 251
imp 911 914
imp 535 915
all 916
all 917
all 918
spec 581 847 594
spec 919 852 920
spec 904 54 921
spec 887 477 922
spec 871 0 923
mp 491 924 600
+ 846 851
= 926 476
+ 858 862
= 928 495
+ 55 858
+ 51 862
+ 930 931
= 932 606
imp 929 933
imp 491 934
+ 873 877
= 936 8
+ 55 873
+ 51 877
+ 938 939
= 940 530
imp 937 941
imp 491 942
all 943
+ 889 893
= 945 8
+ 55 889
+ 51 893
+ 947 948
= 949 251
imp 946 950
imp 535 951
all 952
all 953
+ 908 96
= 955 8
+ 55 908
+ 957 565
= 958 251
imp 956 959
imp 535 960
all 961
all 962
all 963
spec 581 846 594
spec 964 851 965
spec 954 54 966
spec 944 476 967
spec 935 8 968
mp 491 969 600
+ 845 850
= 971 475
+ 1 1
= 973 1
+ 857 861
= 975 494
+ 51 857
+ 51 861
+ 977 978
= 979 654
imp 976 980
imp 974 981
+ 872 876
= 983 8
+ 51 872
+ 51 876
+ 985 986
+ 51 8
= 987 988
imp 984 989
imp 974 990
all 991
= 973 20
+ 888 892
= 994 8
+ 51 888
+ 51 892
+ 996 997
= 998 251
imp 995 999
imp 993 1000
all 1001
all 1002
+ 907 96
= 1004 8
+ 51 907
+ 1006 565
= 1007 251
imp 1005 1008
imp 993 1009
all 1010
all 1011
all 1012
+ 692 565
= 1014 251
imp 245 1015
imp 993 1016
all 1017
all 1018
all 1019
all 1020
spec 710 1 711
spec 1021 845 1022
spec 1013 850 1023
spec 1003 1 1024
spec 992 475 1025
spec 982 20 1026
spec 3 1 301
mp 974 1027 1028
+ 482 849
= 1030 474
+ 498 860
= 1032 493
+ 55 498
+ 51 860
+ 1034 1035
= 1036 724
imp 1033 1037
imp 491 1038
+ 521 875
= 1040 8
+ 55 521
+ 51 875
+ 1042 1043
= 1044 530
imp 1041 1045
imp 491 1046
all 1047
+ 542 891
= 1049 8
+ 55 542
+ 51 891
+ 1051 1052
= 1053 251
imp 1050 1054
imp 535 1055
all 1056
all 1057
+ 906 96
= 1059 8
+ 55 906
+ 1061 565
= 1062 251
imp 1060 1063
imp 535 1064
all 1065
all 1066
all 1067
spec 581 482 594
spec 1068 849 1069
spec 1058 54 1070
spec 1048 474 1071
spec 1039 96 1072
mp 491 1073 600
+ 55 1
+ 769 1075
= 1076 768
imp 491 1077
imp 651 1078
= 490 8
= 1076 530
imp 1080 1081
imp 651 1082
all 1083
= 1076 251
imp 1080 1085
imp 670 1086
all 1087
all 1088
+ 769 684
= 1090 251
imp 786 1091
imp 670 1092
all 1093
all 1094
all 1095
spec 700 54 712
spec 1096 1 1097
spec 1089 54 1098
spec 1084 54 1099
spec 1079 111 1100
mp 651 1101 718
mp 491 1102 600
mp 1031 1074 1103
mp 972 1029 1104
mp 927 970 1105
mp 856 925 1106
= 111 853
= 450 848
+ 462 859
= 395 1110
= 241 0
+ 1110 0
= 396 1113
imp 1112 1114
imp 1111 1115
= 414 8
= 240 0
= 415 11
imp 1118 1119
imp 1117 1120
all 1121
= 831 8
+ 831 20
= 1124 11
imp 221 1125
imp 1123 1126
all 1127
all 1128
spec 228 450 301
spec 1129 111 1130
spec 1122 848 1131
spec 1116 853 1132
= 395 0
+ 481 1
+ 480 1135
+ 233 1136
+ 479 1137
+ 55 1138
+ 51 847
+ 1139 1140
+ 1138 847
= 1142 847
+ 497 1
+ 481 1144
+ 480 1145
+ 233 1146
+ 1147 859
= 1148 859
+ 55 1147
+ 51 859
+ 1150 1151
= 1152 866
imp 1149 1153
imp 491 1154
+ 520 1
+ 497 1156
+ 481 1157
+ 480 1158
+ 1159 874
= 1160 8
+ 55 1159
+ 51 874
+ 1162 1163
= 1164 530
imp 1161 1165
imp 491 1166
all 1167
+ 541 1
+ 520 1169
+ 497 1170
+ 481 1171
+ 1172 890
= 1173 8
+ 55 1172
+ 51 890
+ 1175 1176
= 1177 251
imp 1174 1178
imp 535 1179
all 1180
all 1181
+ 905 1
+ 541 1183
+ 520 1184
+ 497 1185
+ 1186 96
= 1187 8
+ 55 1186
+ 1189 565
= 1190 251
imp 1188 1191
imp 535 1192
all 1193
all 1194
all 1195
spec 581 1138 594
spec 1196 847 1197
spec 1182 54 1198
spec 1168 847 1199
spec 1155 0 1200
mp 491 1201 600
+ 1137 846
= 1203 846
+ 1146 858
= 1205 858
+ 51 1146
+ 1207 930
= 1208 930
imp 1206 1209
imp 651 1210
+ 1158 873
= 1212 8
+ 51 1158
+ 1214 938
= 1215 530
imp 1213 1216
imp 651 1217
all 1218
+ 1171 889
= 1220 8
+ 51 1171
+ 1222 947
= 1223 251
imp 1221 1224
imp 670 1225
all 1226
all 1227
+ 1185 96
= 1229 8
+ 51 1185
+ 1231 684
= 1232 251
imp 1230 1233
imp 670 1234
all 1235
all 1236
all 1237
spec 700 1137 712
spec 1238 846 1239
spec 1228 54 1240
spec 1219 846 1241
spec 1211 8 1242
mp 651 1243 718
+ 1136 845
= 1245 845
+ 1145 857
= 1247 857
+ 51 1145
+ 1249 977
= 1250 977
imp 1248 1251
imp 974 1252
+ 1157 872
= 1254 8
+ 51 1157
+ 1256 985
= 1257 988
imp 1255 1258
imp 974 1259
all 1260
+ 1170 888
= 1262 8
+ 51 1170
+ 1264 996
= 1265 251
imp 1263 1266
imp 993 1267
all 1268
all 1269
+ 1184 96
= 1271 8
+ 51 1184
+ 1273 565
= 1274 251
imp 1272 1275
imp 993 1276
all 1277
all 1278
all 1279
spec 1021 1136 1022
spec 1280 845 1281
spec 1270 1 1282
spec 1261 845 1283
spec 1253 20 1284
mp 974 1285 1028
+ 1135 482
= 1287 482
+ 1144 498
= 1289 498
+ 51 1144
+ 1291 1034
= 1292 1034
imp 1290 1293
imp 651 1294
+ 1156 521
= 1296 8
+ 51 1156
+ 1298 1042
= 1299 530
imp 1297 1300
imp 651 1301
all 1302
+ 1169 542
= 1304 8
+ 51 1169
+ 1306 1051
= 1307 251
imp 1305 1308
imp 670 1309
all 1310
all 1311
+ 1183 96
= 1313 8
+ 51 1183
+ 1315 684
= 1316 251
imp 1314 1317
imp 670 1318
all 1319
all 1320
all 1321
spec 700 1135 712
spec 1322 482 1323
spec 1312 54 1324
spec 1303 482 1325
spec 1295 96 1326
mp 651 1327 718
+ 51 1
+ 1329 769
= 1330 769
imp 651 1331
imp 974 1332
= 650 8
= 1330 988
imp 1334 1335
imp 974 1336
all 1337
= 1330 251
imp 1334 1339
imp 993 1340
all 1341
all 1342
= 274 8
+ 1329 565
= 1345 251
imp 1344 1346
imp 993 1347
all 1348
all 1349
all 1350
spec 1021 1 1022
spec 1351 54 1352
spec 1343 1 1353
spec 1338 54 1354
spec 1333 111 1355
mp 974 1356 1028
mp 651 1357 718
mp 1288 1328 1358
mp 1246 1286 1359
mp 1204 1244 1360
mp 1143 1202 1361
= 311 1140
= 0 1139
+ 462 1147
= 8 1365
= 394 0
+ 1365 0
= 395 1368
imp 1367 1369
imp 1366 1370
= 413 0
= 414 11
imp 1372 1373
imp 40 1374
all 1375
spec 228 0 301
spec 227 311 1377
spec 1376 1139 1378
spec 1371 1140 1379
= 0 1365
= 1365 0
add0 0
law 1383
+ 0 1138
+ 8 1147
= 1386 11
= 1147 0
add0 1
law 1389
+ 1 1137
+ 1 1146
= 1392 5
= 1146 0
+ 1 1136
+ 1 1145
= 1396 5
= 1145 0
+ 1 1135
+ 1 1144
= 1400 5
= 1144 0
= 1144 2
spec 52 111 301
refl 1135
law 1405
subst 1403 481 1 1404 1406
subst 1402 973 1 1390 1407
refl 1399
law 1409
subst 1401 1135 1 1408 1410
+ 0 1144
= 1145 1412
spec 52 96 301
refl 1136
law 1415
subst 1413 480 1 1414 1416
subst 1398 1399 973 1411 1417
subst 1398 973 1 1390 1418
refl 1395
law 1420
subst 1397 1136 1 1419 1421
+ 0 1145
= 1146 1423
spec 52 20 301
refl 1137
law 1426
subst 1424 233 1 1425 1427
subst 1394 1395 973 1422 1428
subst 1394 973 1 1390 1429
refl 1391
law 1431
subst 1393 1137 1 1430 1432
+ 0 1146
= 1147 1434
spec 52 8 301
refl 1138
law 1437
subst 1435 479 1 1436 1438
subst 1388 1391 973 1433 1439
subst 1388 973 1 1390 1440
refl 1385
law 1442
subst 1387 1138 1 1441 1443
+ 0 1147
= 1365 1445
spec 56 0 301
refl 1139
law 1448
subst 1446 55 0 1447 1449
subst 1382 1385 2 1444 1450
subst 1382 2 0 1384 1451
subst 1381 1139 0 1452 1449
mp 1364 1380 1453
+ 479 846
+ 51 1455
+ 462 1137
+ 51 1457
+ 1456 1458
+ 1455 1457
= 1460 847
+ 233 858
+ 463 1146
+ 1462 1463
= 1464 859
+ 51 1462
+ 51 1463
+ 1466 1467
= 1468 1151
imp 1465 1469
imp 974 1470
+ 480 873
+ 464 1158
+ 1472 1473
= 1474 8
+ 51 1472
+ 51 1473
+ 1476 1477
= 1478 988
imp 1475 1479
imp 974 1480
all 1481
+ 481 889
+ 465 1171
+ 1483 1484
= 1485 8
+ 51 1483
+ 51 1484
+ 1487 1488
= 1489 251
imp 1486 1490
imp 993 1491
all 1492
all 1493
+ 497 908
+ 1495 96
= 1496 8
+ 51 1495
+ 1498 565
= 1499 251
imp 1497 1500
imp 993 1501
all 1502
all 1503
all 1504
spec 1021 1455 1022
spec 1505 1457 1506
spec 1494 1 1507
spec 1482 847 1508
spec 1471 0 1509
mp 974 1510 1028
+ 846 1137
= 1512 846
+ 858 1146
= 1514 858
+ 51 858
+ 55 1146
+ 1516 1517
= 1518 930
imp 1515 1519
imp 651 1520
+ 873 1158
= 1522 8
+ 51 873
+ 55 1158
+ 1524 1525
= 1526 530
imp 1523 1527
imp 651 1528
all 1529
+ 889 1171
= 1531 8
+ 51 889
+ 55 1171
+ 1533 1534
= 1535 251
imp 1532 1536
imp 670 1537
all 1538
all 1539
+ 51 908
+ 1541 684
= 1542 251
imp 956 1543
imp 670 1544
all 1545
all 1546
all 1547
spec 700 846 712
spec 1548 1137 1549
spec 1540 54 1550
spec 1530 846 1551
spec 1521 8 1552
mp 651 1553 718
+ 845 1136
= 1555 845
+ 857 1145
= 1557 857
+ 977 1249
= 1559 977
imp 1558 1560
imp 974 1561
+ 872 1157
= 1563 8
+ 985 1256
= 1565 988
imp 1564 1566
imp 974 1567
all 1568
+ 888 1170
= 1570 8
+ 996 1264
= 1572 251
imp 1571 1573
imp 993 1574
all 1575
all 1576
spec 1013 1136 1023
spec 1577 1 1578
spec 1569 845 1579
spec 1562 20 1580
mp 974 1581 1028
+ 482 1135
= 1583 482
+ 498 1144
= 1585 498
+ 1034 1291
= 1587 1034
imp 1586 1588
imp 491 1589
+ 521 1156
= 1591 8
+ 1042 1298
= 1593 530
imp 1592 1594
imp 491 1595
all 1596
+ 542 1169
= 1598 8
+ 1051 1306
= 1600 251
imp 1599 1601
imp 535 1602
all 1603
all 1604
spec 1068 1135 1069
spec 1605 54 1606
spec 1597 482 1607
spec 1590 96 1608
mp 491 1609 600
+ 769 1329
= 1611 769
imp 491 1612
imp 974 1613
= 1611 988
imp 1080 1615
imp 974 1616
all 1617
= 1611 251
imp 1080 1619
imp 993 1620
all 1621
all 1622
+ 769 565
= 1624 251
imp 786 1625
imp 993 1626
all 1627
all 1628
all 1629
spec 1021 54 1022
spec 1630 1 1631
spec 1623 1 1632
spec 1618 54 1633
spec 1614 111 1634
mp 974 1635 1028
mp 491 1636 600
mp 1584 1610 1637
mp 1556 1582 1638
mp 1513 1554 1639
mp 1461 1511 1640
= 8 1458
= 310 1456
+ 479 1462
= 304 1644
+ 1644 0
= 394 1646
imp 221 1647
imp 1645 1648
= 412 8
= 96 0
= 413 11
imp 1651 1652
imp 1650 1653
all 1654
= 829 8
+ 829 20
= 1657 11
imp 221 1658
imp 1656 1659
all 1660
all 1661
spec 228 310 301
spec 1662 8 1663
spec 1655 1456 1664
spec 1649 1458 1665
= 304 0
+ 464 1135
+ 233 1668
+ 479 1669
+ 51 1670
+ 233 483
+ 479 1672
+ 51 1673
+ 1671 1674
+ 1670 1673
= 1676 1455
+ 465 1144
+ 480 1678
+ 233 1679
+ 480 499
+ 233 1681
+ 1680 1682
= 1683 1462
+ 51 1680
+ 51 1682
+ 1685 1686
= 1687 1466
imp 1684 1688
imp 974 1689
+ 492 1156
+ 481 1691
+ 480 1692
+ 481 522
+ 480 1694
+ 1693 1695
= 1696 8
+ 51 1693
+ 51 1695
+ 1698 1699
= 1700 988
imp 1697 1701
imp 974 1702
all 1703
+ 515 1169
+ 497 1705
+ 481 1706
+ 497 543
+ 481 1708
+ 1707 1709
= 1710 8
+ 51 1707
+ 51 1709
+ 1712 1713
= 1714 251
imp 1711 1715
imp 993 1716
all 1717
all 1718
+ 536 1183
+ 520 1720
+ 497 1721
+ 1722 96
= 1723 8
+ 51 1722
+ 1725 565
= 1726 251
imp 1724 1727
imp 993 1728
all 1729
all 1730
all 1731
spec 1021 1670 1022
spec 1732 1673 1733
spec 1719 1 1734
spec 1704 1455 1735
spec 1690 0 1736
mp 974 1737 1028
+ 1669 1672
= 1739 846
+ 1679 1681
= 1741 858
+ 51 1679
+ 51 1681
+ 1743 1744
= 1745 1516
imp 1742 1746
imp 974 1747
+ 1692 1694
= 1749 8
+ 51 1692
+ 51 1694
+ 1751 1752
= 1753 988
imp 1750 1754
imp 974 1755
all 1756
+ 1706 1708
= 1758 8
+ 51 1706
+ 51 1708
+ 1760 1761
= 1762 251
imp 1759 1763
imp 993 1764
all 1765
all 1766
+ 1721 96
= 1768 8
+ 51 1721
+ 1770 565
= 1771 251
imp 1769 1772
imp 993 1773
all 1774
all 1775
all 1776
spec 1021 1669 1022
spec 1777 1672 1778
spec 1767 1 1779
spec 1757 846 1780
spec 1748 8 1781
mp 974 1782 1028
+ 1668 483
= 1784 845
+ 1678 499
= 1786 857
+ 51 1678
+ 51 499
+ 1788 1789
= 1790 977
imp 1787 1791
imp 974 1792
+ 1691 522
= 1794 8
+ 51 1691
+ 51 522
+ 1796 1797
= 1798 988
imp 1795 1799
imp 974 1800
all 1801
+ 1705 543
= 1803 8
+ 51 1705
+ 51 543
+ 1805 1806
= 1807 251
imp 1804 1808
imp 993 1809
all 1810
all 1811
+ 1720 96
= 1813 8
+ 51 1720
+ 1815 565
= 1816 251
imp 1814 1817
imp 993 1818
all 1819
all 1820
all 1821
spec 1021 1668 1022
spec 1822 483 1823
spec 1812 1 1824
spec 1802 845 1825
spec 1793 20 1826
mp 974 1827 1028
+ 55 1144
+ 1829 725
= 1830 1034
imp 1290 1831
imp 491 1832
+ 55 1156
+ 1834 734
= 1835 530
imp 1297 1836
imp 491 1837
all 1838
+ 55 1169
+ 1840 743
= 1841 251
imp 1305 1842
imp 535 1843
all 1844
all 1845
+ 55 1183
+ 1847 565
= 1848 251
imp 1314 1849
imp 535 1850
all 1851
all 1852
all 1853
spec 581 1135 594
spec 1854 482 1855
spec 1846 54 1856
spec 1839 482 1857
spec 1833 96 1858
mp 491 1859 600
mp 1288 1860 1358
mp 1785 1828 1861
mp 1740 1783 1862
mp 1677 1738 1863
= 54 1674
= 96 1671
+ 479 1680
= 111 1867
= 54 0
+ 1867 0
= 304 1870
imp 1869 1871
imp 1868 1872
= 241 8
= 412 11
imp 1869 1875
imp 1874 1876
all 1877
= 240 8
+ 240 20
= 1880 11
imp 221 1881
imp 1879 1882
all 1883
all 1884
spec 228 96 301
spec 1885 54 1886
spec 1878 1671 1887
spec 1873 1674 1888
= 0 1867
= 1867 0
spec 6 96 301
+ 1 1670
+ 1 1680
= 1894 5
= 1680 0
+ 1 1669
+ 1 1679
= 1898 5
= 1679 0
+ 1 1668
+ 1 1678
= 1902 5
= 1678 0
+ 96 1
add0 96
law 1906
+ 96 1135
+ 111 1144
= 1909 112
refl 1908
law 1911
subst 1910 1135 1 1408 1912
= 1678 1412
spec 56 96 301
refl 1668
law 1916
subst 1914 464 96 1915 1917
subst 1904 1908 1905 1913 1918
subst 1904 1905 96 1907 1919
refl 1901
law 1921
subst 1903 1668 96 1920 1922
+ 0 1678
= 1679 1924
refl 1669
law 1926
subst 1925 233 1 1425 1927
subst 1900 1901 274 1923 1928
subst 1900 274 96 1892 1929
refl 1897
law 1931
subst 1899 1669 96 1930 1932
+ 0 1679
= 1680 1934
refl 1670
law 1936
subst 1935 479 1 1436 1937
subst 1896 1897 274 1933 1938
subst 1896 274 96 1892 1939
refl 1893
law 1941
subst 1895 1670 96 1940 1942
+ 0 1680
= 1867 1944
spec 52 0 301
refl 1671
law 1947
subst 1945 51 1 1946 1948
subst 1891 1893 274 1943 1949
subst 1891 274 96 1892 1950
subst 1890 1671 96 1951 1948
mp 1866 1889 1952
= 54 1673
+ 479 0
= 54 1955
imp 1869 1956
spec 238 0 301
spec 237 54 1958
spec 1957 1673 1959
= 54 1672
= 54 234
imp 1869 1962
+ 480 0
= 8 1964
imp 88 1965
all 1966
spec 238 8 301
spec 1967 54 1968
spec 1963 1672 1969
= 54 483
= 54 1964
imp 1869 1972
+ 481 0
= 8 1974
imp 88 1975
all 1976
spec 238 20 301
spec 1977 54 1978
spec 1973 483 1979
= 54 482
= 54 1974
imp 1869 1982
+ 497 0
= 8 1984
imp 88 1985
all 1986
spec 238 96 301
spec 1987 54 1988
spec 1983 482 1989
= 54 54
= 54 1984
imp 1869 1992
+ 520 0
= 8 1994
imp 88 1995
all 1996
spec 238 111 301
spec 1997 54 1998
spec 1993 54 1999
refl 54
law 2001
mp 1991 2000 2002
mp 1981 1990 2003
mp 1971 1980 2004
mp 1961 1970 2005
mp 1954 1960 2006
mp 1865 1953 2007
subst 1667 1675 1456 1864 2008
mp 1643 1666 2009
+ 479 1463
= 0 2011
= 2011 0
+ 1 8
spec 6 8 301
+ 1 1457
+ 1 1463
= 2017 5
= 1463 0
+ 8 1
add0 8
law 2021
+ 8 1137
+ 20 1146
= 2024 28
refl 2023
law 2026
subst 2025 1137 1 1430 2027
= 1463 1434
spec 56 8 301
refl 1457
law 2031
subst 2029 462 8 2030 2032
subst 2019 2023 2020 2028 2033
subst 2019 2020 8 2022 2034
refl 2016
law 2036
subst 2018 1457 8 2035 2037
+ 0 1463
= 2011 2039
refl 1458
law 2041
subst 2040 51 1 1946 2042
subst 2013 2016 2014 2038 2043
subst 2013 2014 8 2015 2044
subst 2012 1458 8 2045 2042
mp 1642 2010 2046
subst 1367 1459 1140 1641 2047
mp 1363 1454 2048
subst 1134 1141 848 1362 2049
mp 1109 1133 2050
+ 479 863
= 0 2052
= 2052 0
spec 6 111 301
+ 1 852
+ 1 863
= 2057 5
= 863 0
+ 1 851
+ 1 862
= 2061 5
= 862 0
+ 1 850
+ 1 861
= 2065 5
= 861 0
+ 1 849
+ 1 860
= 2069 5
= 860 0
+ 111 1
add0 111
law 2073
= 860 2
spec 56 111 301
refl 849
law 2077
subst 2075 465 111 2076 2078
subst 2071 2072 111 2074 2079
refl 2068
law 2081
subst 2070 849 111 2080 2082
+ 0 860
= 861 2084
refl 850
law 2086
subst 2085 480 1 1414 2087
subst 2067 2068 335 2083 2088
subst 2067 335 111 2055 2089
refl 2064
law 2091
subst 2066 850 111 2090 2092
+ 0 861
= 862 2094
refl 851
law 2096
subst 2095 233 1 1425 2097
subst 2063 2064 335 2093 2098
subst 2063 335 111 2055 2099
refl 2060
law 2101
subst 2062 851 111 2100 2102
+ 0 862
= 863 2104
refl 852
law 2106
subst 2105 479 1 1436 2107
subst 2059 2060 335 2103 2108
subst 2059 335 111 2055 2109
refl 2056
law 2111
subst 2058 852 111 2110 2112
+ 0 863
= 2052 2114
refl 853
law 2116
subst 2115 51 1 1946 2117
subst 2054 2056 335 2113 2118
subst 2054 335 111 2055 2119
subst 2053 853 111 2120 2117
mp 1108 2051 2121
subst 844 854 478 1107 2122
mp 815 843 2123
+ 54 20
= 785 0
+ 463 1136
+ 479 2127
+ 51 2128
+ 1674 2129
+ 1673 2128
= 2131 485
+ 464 1145
+ 233 2133
+ 1682 2134
= 2135 501
+ 51 2134
+ 1686 2137
= 2138 509
imp 2136 2139
imp 974 2140
+ 465 1157
+ 480 2142
+ 1695 2143
= 2144 8
+ 51 2143
+ 1699 2146
= 2147 988
imp 2145 2148
imp 974 2149
all 2150
+ 492 1170
+ 481 2152
+ 1709 2153
= 2154 8
+ 51 2153
+ 1713 2156
= 2157 251
imp 2155 2158
imp 993 2159
all 2160
all 2161
+ 541 906
+ 520 2163
+ 497 2164
+ 2165 96
= 2166 8
+ 51 2165
+ 2168 565
= 2169 251
imp 2167 2170
imp 993 2171
all 2172
all 2173
all 2174
spec 1021 1673 1022
spec 2175 2128 2176
spec 2162 1 2177
spec 2151 485 2178
spec 2141 0 2179
mp 974 2180 1028
+ 1672 2127
= 2182 484
+ 1681 2133
= 2184 500
+ 51 2133
+ 1744 2186
= 2187 607
imp 2185 2188
imp 974 2189
+ 1694 2142
= 2191 8
+ 51 2142
+ 1752 2193
= 2194 988
imp 2192 2195
imp 974 2196
all 2197
+ 1708 2152
= 2199 8
+ 51 2152
+ 1761 2201
= 2202 251
imp 2200 2203
imp 993 2204
all 2205
all 2206
+ 2164 96
= 2208 8
+ 51 2164
+ 2210 565
= 2211 251
imp 2209 2212
imp 993 2213
all 2214
all 2215
all 2216
spec 1021 1672 1022
spec 2217 2127 2218
spec 2207 1 2219
spec 2198 484 2220
spec 2190 8 2221
mp 974 2222 1028
+ 483 1136
= 2224 483
+ 499 1145
= 2226 499
+ 55 1145
+ 1789 2228
= 2229 655
imp 2227 2230
imp 651 2231
+ 522 1157
= 2233 8
+ 55 1157
+ 1797 2235
= 2236 530
imp 2234 2237
imp 651 2238
all 2239
+ 543 1170
= 2241 8
+ 55 1170
+ 1806 2243
= 2244 251
imp 2242 2245
imp 670 2246
all 2247
all 2248
+ 2163 96
= 2250 8
+ 51 2163
+ 2252 684
= 2253 251
imp 2251 2254
imp 670 2255
all 2256
all 2257
all 2258
spec 700 483 712
spec 2259 1136 2260
spec 2249 54 2261
spec 2240 483 2262
spec 2232 20 2263
mp 651 2264 718
+ 725 1291
= 2266 725
imp 1586 2267
imp 974 2268
+ 734 1298
= 2270 988
imp 1592 2271
imp 974 2272
all 2273
+ 743 1306
= 2275 251
imp 1599 2276
imp 993 2277
all 2278
all 2279
+ 51 906
+ 2281 565
= 2282 251
imp 1060 2283
imp 993 2284
all 2285
all 2286
all 2287
spec 1021 482 1022
spec 2288 1135 2289
spec 2280 1 2290
spec 2274 482 2291
spec 2269 96 2292
mp 974 2293 1028
mp 1584 2294 1637
mp 2225 2265 2295
mp 2183 2223 2296
mp 2132 2181 2297
= 20 2129
+ 479 1682
= 54 2300
+ 2300 0
= 785 2302
imp 1651 2303
imp 2301 2304
= 54 8
= 111 0
+ 54 111
= 2308 11
imp 2307 2309
imp 2306 2310
all 2311
= 2125 11
imp 221 2313
imp 2306 2314
all 2315
all 2316
spec 228 54 301
spec 2317 20 2318
spec 2312 1674 2319
spec 2305 2129 2320
mp 1865 2321 2007
+ 479 2134
= 0 2323
= 2323 0
+ 1 20
spec 6 20 301
+ 1 2128
+ 1 2134
= 2329 5
= 2134 0
+ 1 2127
+ 1 2133
= 2333 5
= 2133 0
+ 20 1
add0 20
law 2337
+ 20 1136
+ 96 1145
= 2340 97
refl 2339
law 2342
subst 2341 1136 1 1419 2343
= 2133 1423
spec 56 20 301
refl 2127
law 2347
subst 2345 463 20 2346 2348
subst 2335 2339 2336 2344 2349
subst 2335 2336 20 2338 2350
refl 2332
law 2352
subst 2334 2127 20 2351 2353
+ 0 2133
= 2134 2355
refl 2128
law 2357
subst 2356 479 1 1436 2358
subst 2331 2332 2326 2354 2359
subst 2331 2326 20 2327 2360
refl 2328
law 2362
subst 2330 2128 20 2361 2363
+ 0 2134
= 2323 2365
refl 2129
law 2367
subst 2366 51 1 1946 2368
subst 2325 2328 2326 2364 2369
subst 2325 2326 20 2327 2370
subst 2324 2129 20 2371 2368
mp 2299 2322 2372
subst 2126 2130 486 2298 2373
spec 231 20 301
subst 818 2125 486 2374 2375
mp 814 2124 2376
subst 473 487 471 813 2377
refl 452
law 2379
subst 472 452 471 2378 2380
+ 51 1138
+ 471 2382
+ 470 1138
= 2384 470
+ 506 1147
= 2386 506
+ 51 1147
+ 511 2388
= 2389 511
imp 2387 2390
imp 491 2391
+ 515 466
+ 492 2393
+ 465 2394
+ 464 2395
+ 2396 1159
= 2397 8
+ 55 2396
+ 51 1159
+ 2399 2400
= 2401 530
imp 2398 2402
imp 491 2403
all 2404
+ 536 466
+ 515 2406
+ 492 2407
+ 465 2408
+ 2409 1172
= 2410 8
+ 55 2409
+ 51 1172
+ 2412 2413
= 2414 251
imp 2411 2415
imp 535 2416
all 2417
all 2418
+ 557 466
+ 536 2420
+ 515 2421
+ 492 2422
+ 2423 96
= 2424 8
+ 55 2423
+ 2426 565
= 2427 251
imp 2425 2428
imp 535 2429
all 2430
all 2431
all 2432
spec 581 470 594
spec 2433 1138 2434
spec 2419 54 2435
spec 2405 470 2436
spec 2392 0 2437
mp 491 2438 600
+ 469 1137
= 2440 469
+ 505 1146
= 2442 505
+ 609 1207
= 2444 609
imp 2443 2445
imp 491 2446
+ 2395 1158
= 2448 8
+ 55 2395
+ 2450 1214
= 2451 530
imp 2449 2452
imp 491 2453
all 2454
+ 2408 1171
= 2456 8
+ 55 2408
+ 2458 1222
= 2459 251
imp 2457 2460
imp 535 2461
all 2462
all 2463
+ 2422 96
= 2465 8
+ 55 2422
+ 2467 565
= 2468 251
imp 2466 2469
imp 535 2470
all 2471
all 2472
all 2473
spec 581 469 594
spec 2474 1137 2475
spec 2464 54 2476
spec 2455 469 2477
spec 2447 8 2478
mp 491 2479 600
+ 468 1136
= 2481 468
+ 504 1145
= 2483 504
+ 657 1249
= 2485 657
imp 2484 2486
imp 491 2487
+ 2394 1157
= 2489 8
+ 55 2394
+ 2491 1256
= 2492 530
imp 2490 2493
imp 491 2494
all 2495
+ 2407 1170
= 2497 8
+ 55 2407
+ 2499 1264
= 2500 251
imp 2498 2501
imp 535 2502
all 2503
all 2504
+ 2421 96
= 2506 8
+ 55 2421
+ 2508 565
= 2509 251
imp 2507 2510
imp 535 2511
all 2512
all 2513
all 2514
spec 581 468 594
spec 2515 1136 2516
spec 2505 54 2517
spec 2496 468 2518
spec 2488 20 2519
mp 491 2520 600
+ 467 1135
= 2522 467
+ 503 1144
= 2524 503
+ 727 1291
= 2526 727
imp 2525 2527
imp 491 2528
+ 2393 1156
= 2530 8
+ 55 2393
+ 2532 1298
= 2533 530
imp 2531 2534
imp 491 2535
all 2536
+ 2406 1169
= 2538 8
+ 55 2406
+ 2540 1306
= 2541 251
imp 2539 2542
imp 535 2543
all 2544
all 2545
+ 2420 96
= 2547 8
+ 55 2420
+ 2549 565
= 2550 251
imp 2548 2551
imp 535 2552
all 2553
all 2554
all 2555
spec 581 467 594
spec 2556 1135 2557
spec 2546 54 2558
spec 2537 467 2559
spec 2529 96 2560
mp 491 2561 600
+ 466 1
= 2563 466
+ 771 1329
= 2565 771
imp 2564 2566
imp 491 2567
= 2563 8
= 2565 530
imp 2569 2570
imp 491 2571
all 2572
= 2565 251
imp 2569 2574
imp 535 2575
all 2576
all 2577
+ 466 96
= 2579 8
+ 771 565
= 2581 251
imp 2580 2582
imp 535 2583
all 2584
all 2585
all 2586
spec 581 466 594
spec 2587 1 2588
spec 2578 54 2589
spec 2573 466 2590
spec 2568 111 2591
mp 491 2592 600
spec 3 466 301
mp 2564 2593 2594
mp 2523 2562 2595
mp 2482 2521 2596
mp 2441 2480 2597
mp 2385 2439 2598
= 1 2382
= 453 471
+ 462 506
= 384 2602
= 1 0
+ 2602 0
= 460 2605
imp 2604 2606
imp 2603 2607
= 410 8
+ 410 1
= 2610 11
imp 2604 2611
imp 2609 2612
all 2613
= 437 8
+ 437 20
= 2616 11
imp 221 2617
imp 2615 2618
all 2619
all 2620
spec 228 453 301
spec 2621 1 2622
spec 2614 471 2623
spec 2608 2382 2624
= 384 0
+ 54 392
+ 54 383
= 2628 0
+ 463 475
+ 462 2630
+ 55 2631
+ 1674 2632
+ 1673 2631
= 2634 470
+ 464 494
+ 463 2636
+ 1682 2637
= 2638 506
+ 55 2637
+ 1686 2640
= 2641 511
imp 2639 2642
imp 651 2643
+ 465 517
+ 464 2645
+ 1695 2646
= 2647 8
+ 55 2646
+ 1699 2649
= 2650 530
imp 2648 2651
imp 651 2652
all 2653
+ 492 538
+ 465 2655
+ 1709 2656
= 2657 8
+ 55 2656
+ 1713 2659
= 2660 251
imp 2658 2661
imp 670 2662
all 2663
all 2664
+ 2168 684
= 2666 251
imp 2167 2667
imp 670 2668
all 2669
all 2670
all 2671
spec 700 1673 712
spec 2672 2631 2673
spec 2665 54 2674
spec 2654 470 2675
spec 2644 0 2676
mp 651 2677 718
+ 1672 2630
= 2679 469
+ 1681 2636
= 2681 505
+ 55 2636
+ 1744 2683
= 2684 609
imp 2682 2685
imp 651 2686
+ 1694 2645
= 2688 8
+ 55 2645
+ 1752 2690
= 2691 530
imp 2689 2692
imp 651 2693
all 2694
+ 1708 2655
= 2696 8
+ 55 2655
+ 1761 2698
= 2699 251
imp 2697 2700
imp 670 2701
all 2702
all 2703
+ 2210 684
= 2705 251
imp 2209 2706
imp 670 2707
all 2708
all 2709
all 2710
spec 700 1672 712
spec 2711 2630 2712
spec 2704 54 2713
spec 2695 469 2714
spec 2687 8 2715
mp 651 2716 718
+ 483 475
= 2718 468
+ 499 494
= 2720 504
+ 55 494
+ 1789 2722
= 2723 657
imp 2721 2724
imp 651 2725
+ 522 517
= 2727 8
+ 55 517
+ 1797 2729
= 2730 530
imp 2728 2731
imp 651 2732
all 2733
+ 543 538
= 2735 8
+ 55 538
+ 1806 2737
= 2738 251
imp 2736 2739
imp 670 2740
all 2741
all 2742
spec 2259 475 2260
spec 2743 54 2744
spec 2734 468 2745
spec 2726 20 2746
mp 651 2747 718
+ 482 474
= 2749 467
+ 498 493
= 2751 503
+ 725 724
= 2753 727
imp 2752 2754
imp 651 2755
+ 521 516
= 2757 8
+ 734 733
= 2759 530
imp 2758 2760
imp 651 2761
all 2762
+ 542 537
= 2764 8
+ 743 742
= 2766 251
imp 2765 2767
imp 670 2768
all 2769
all 2770
+ 2281 684
= 2772 251
imp 1060 2773
imp 670 2774
all 2775
all 2776
all 2777
spec 700 482 712
spec 2778 474 2779
spec 2771 54 2780
spec 2763 467 2781
spec 2756 96 2782
mp 651 2783 718
+ 769 768
= 2785 771
imp 767 2786
imp 651 2787
= 2785 530
imp 775 2789
imp 651 2790
all 2791
= 2785 251
imp 775 2793
imp 670 2794
all 2795
all 2796
spec 1096 54 1097
spec 2797 54 2798
spec 2792 466 2799
spec 2788 111 2800
mp 651 2801 718
mp 767 2802 808
mp 2750 2784 2803
mp 2719 2748 2804
mp 2680 2717 2805
mp 2635 2678 2806
= 392 2632
= 383 0
= 2628 2302
imp 2809 2810
imp 2301 2811
= 409 0
+ 54 409
= 2814 11
imp 2813 2815
imp 2306 2816
all 2817
spec 2317 392 2318
spec 2818 1674 2819
spec 2812 2632 2820
mp 1865 2821 2007
+ 480 474
+ 463 2823
+ 462 2824
+ 55 2825
+ 2826 1671
+ 2825 1670
= 2828 2631
+ 481 493
+ 464 2830
+ 463 2831
+ 2832 1680
= 2833 2637
+ 55 2832
+ 2835 1685
= 2836 2640
imp 2834 2837
imp 491 2838
+ 497 516
+ 465 2840
+ 464 2841
+ 2842 1693
= 2843 8
+ 55 2842
+ 2845 1698
= 2846 530
imp 2844 2847
imp 491 2848
all 2849
+ 520 537
+ 492 2851
+ 465 2852
+ 2853 1707
= 2854 8
+ 55 2853
+ 2856 1712
= 2857 251
imp 2855 2858
imp 535 2859
all 2860
all 2861
+ 541 558
+ 515 2863
+ 492 2864
+ 2865 96
= 2866 8
+ 55 2865
+ 2868 565
= 2869 251
imp 2867 2870
imp 535 2871
all 2872
all 2873
all 2874
spec 581 2825 594
spec 2875 1670 2876
spec 2862 54 2877
spec 2850 2631 2878
spec 2839 0 2879
mp 491 2880 600
+ 2824 1669
= 2882 2630
+ 2831 1679
= 2884 2636
+ 55 2831
+ 2886 1743
= 2887 2683
imp 2885 2888
imp 491 2889
+ 2841 1692
= 2891 8
+ 55 2841
+ 2893 1751
= 2894 530
imp 2892 2895
imp 491 2896
all 2897
+ 2852 1706
= 2899 8
+ 55 2852
+ 2901 1760
= 2902 251
imp 2900 2903
imp 535 2904
all 2905
all 2906
+ 2864 96
= 2908 8
+ 55 2864
+ 2910 565
= 2911 251
imp 2909 2912
imp 535 2913
all 2914
all 2915
all 2916
spec 581 2824 594
spec 2917 1669 2918
spec 2907 54 2919
spec 2898 2630 2920
spec 2890 8 2921
mp 491 2922 600
+ 2823 1668
= 2924 475
+ 2830 1678
= 2926 494
+ 55 2830
+ 2928 1788
= 2929 2722
imp 2927 2930
imp 491 2931
+ 2840 1691
= 2933 8
+ 55 2840
+ 2935 1796
= 2936 530
imp 2934 2937
imp 491 2938
all 2939
+ 2851 1705
= 2941 8
+ 55 2851
+ 2943 1805
= 2944 251
imp 2942 2945
imp 535 2946
all 2947
all 2948
+ 2863 96
= 2950 8
+ 55 2863
+ 2952 565
= 2953 251
imp 2951 2954
imp 535 2955
all 2956
all 2957
all 2958
spec 581 2823 594
spec 2959 1668 2960
spec 2949 54 2961
spec 2940 475 2962
spec 2932 20 2963
mp 491 2964 600
+ 474 1135
= 2966 474
+ 493 1144
= 2968 493
+ 51 493
+ 2970 1829
= 2971 724
imp 2969 2972
imp 651 2973
+ 516 1156
= 2975 8
+ 51 516
+ 2977 1834
= 2978 530
imp 2976 2979
imp 651 2980
all 2981
+ 537 1169
= 2983 8
+ 51 537
+ 2985 1840
= 2986 251
imp 2984 2987
imp 670 2988
all 2989
all 2990
+ 51 558
+ 2992 684
= 2993 251
imp 751 2994
imp 670 2995
all 2996
all 2997
all 2998
spec 700 474 712
spec 2999 1135 3000
spec 2991 54 3001
spec 2982 474 3002
spec 2974 96 3003
mp 651 3004 718
+ 768 1329
= 3006 768
imp 491 3007
imp 491 3008
= 3006 530
imp 1080 3010
imp 491 3011
all 3012
= 3006 251
imp 1080 3014
imp 535 3015
all 3016
all 3017
spec 793 1 794
spec 3018 54 3019
spec 3013 54 3020
spec 3009 111 3021
mp 491 3022 600
mp 491 3023 600
mp 2967 3005 3024
mp 2925 2965 3025
mp 2883 2923 3026
mp 2829 2881 3027
= 274 1671
= 391 2826
+ 462 2832
= 382 3031
+ 3031 0
= 383 3033
imp 355 3034
imp 3032 3035
= 408 8
= 345 0
= 409 11
imp 3038 3039
imp 3037 3040
all 3041
= 434 8
+ 434 20
= 3044 11
imp 221 3045
imp 3043 3046
all 3047
all 3048
spec 228 391 301
spec 3049 274 3050
spec 3042 2826 3051
spec 3036 1671 3052
= 382 0
+ 462 851
+ 51 3055
+ 55 485
+ 3056 3057
+ 3055 485
= 3059 2825
+ 463 862
+ 3061 501
= 3062 2832
+ 51 3061
+ 55 501
+ 3064 3065
= 3066 2835
imp 3063 3067
imp 651 3068
+ 464 877
+ 3070 524
= 3071 8
+ 51 3070
+ 55 524
+ 3073 3074
= 3075 530
imp 3072 3076
imp 651 3077
all 3078
+ 465 893
+ 3080 545
= 3081 8
+ 51 3080
+ 55 545
+ 3083 3084
= 3085 251
imp 3082 3086
imp 670 3087
all 3088
all 3089
+ 557 1
+ 541 3091
+ 520 3092
+ 492 3093
+ 3094 96
= 3095 8
+ 51 3094
+ 3097 684
= 3098 251
imp 3096 3099
imp 670 3100
all 3101
all 3102
all 3103
spec 700 3055 712
spec 3104 485 3105
spec 3090 54 3106
spec 3079 2825 3107
spec 3069 0 3108
mp 651 3109 718
+ 851 484
= 3111 2824
+ 862 500
= 3113 2831
+ 55 862
+ 3115 607
= 3116 2886
imp 3114 3117
imp 491 3118
+ 877 523
= 3120 8
+ 55 877
+ 3122 616
= 3123 530
imp 3121 3124
imp 491 3125
all 3126
+ 893 544
= 3128 8
+ 55 893
+ 3130 625
= 3131 251
imp 3129 3132
imp 535 3133
all 3134
all 3135
+ 3093 96
= 3137 8
+ 55 3093
+ 3139 565
= 3140 251
imp 3138 3141
imp 535 3142
all 3143
all 3144
all 3145
spec 581 851 594
spec 3146 484 3147
spec 3136 54 3148
spec 3127 2824 3149
spec 3119 8 3150
mp 491 3151 600
+ 850 483
= 3153 2823
+ 861 499
= 3155 2830
+ 978 655
= 3157 2928
imp 3156 3158
imp 651 3159
+ 876 522
= 3161 8
+ 986 664
= 3163 530
imp 3162 3164
imp 651 3165
all 3166
+ 892 543
= 3168 8
+ 997 674
= 3170 251
imp 3169 3171
imp 670 3172
all 3173
all 3174
+ 3092 96
= 3176 8
+ 51 3092
+ 3178 684
= 3179 251
imp 3177 3180
imp 670 3181
all 3182
all 3183
all 3184
spec 700 850 712
spec 3185 483 3186
spec 3175 54 3187
spec 3167 2823 3188
spec 3160 20 3189
mp 651 3190 718
+ 849 482
= 3192 474
+ 860 498
= 3194 493
+ 1035 725
= 3196 2970
imp 3195 3197
imp 974 3198
+ 875 521
= 3200 8
+ 1043 734
= 3202 988
imp 3201 3203
imp 974 3204
all 3205
+ 891 542
= 3207 8
+ 1052 743
= 3209 251
imp 3208 3210
imp 993 3211
all 3212
all 3213
+ 3091 96
= 3215 8
+ 51 3091
+ 3217 565
= 3218 251
imp 3216 3219
imp 993 3220
all 3221
all 3222
all 3223
spec 1021 849 1022
spec 3224 482 3225
spec 3214 1 3226
spec 3206 474 3227
spec 3199 96 3228
mp 974 3229 1028
+ 1075 769
= 3231 768
imp 651 3232
imp 491 3233
= 3231 530
imp 1334 3235
imp 491 3236
all 3237
= 3231 251
imp 1334 3239
imp 535 3240
all 3241
all 3242
+ 1075 565
= 3244 251
imp 1344 3245
imp 535 3246
all 3247
all 3248
all 3249
spec 581 1 594
spec 3250 54 3251
spec 3243 54 3252
spec 3238 54 3253
spec 3234 111 3254
mp 491 3255 600
mp 651 3256 718
mp 3193 3230 3257
mp 3154 3191 3258
mp 3112 3152 3259
mp 3060 3110 3260
= 327 3057
= 390 3056
+ 479 3061
= 381 3264
= 311 0
+ 3264 0
= 382 3267
imp 3266 3268
imp 3265 3269
= 407 8
= 408 11
imp 1367 3272
imp 3271 3273
all 3274
= 433 8
+ 433 20
= 3277 11
imp 221 3278
imp 3276 3279
all 3280
all 3281
spec 228 390 301
spec 3282 327 3283
spec 3275 3056 3284
spec 3270 3057 3285
= 381 0
+ 1458 853
+ 1457 852
= 3289 3055
+ 1463 863
= 3291 3061
+ 1467 867
= 3293 3064
imp 3292 3294
imp 974 3295
+ 1473 878
= 3297 8
+ 1477 882
= 3299 988
imp 3298 3300
imp 974 3301
all 3302
+ 1484 894
= 3304 8
+ 1488 898
= 3306 251
imp 3305 3307
imp 993 3308
all 3309
all 3310
+ 492 1185
+ 3312 96
= 3313 8
+ 51 3312
+ 3315 565
= 3316 251
imp 3314 3317
imp 993 3318
all 3319
all 3320
all 3321
spec 1021 1457 1022
spec 3322 852 3323
spec 3311 1 3324
spec 3303 3055 3325
spec 3296 0 3326
mp 974 3327 1028
+ 1137 851
= 3329 851
+ 1146 862
= 3331 862
+ 1517 931
= 3333 3115
imp 3332 3334
imp 491 3335
+ 1158 877
= 3337 8
+ 1525 939
= 3339 530
imp 3338 3340
imp 491 3341
all 3342
+ 1171 893
= 3344 8
+ 1534 948
= 3346 251
imp 3345 3347
imp 535 3348
all 3349
all 3350
+ 55 1185
+ 3352 565
= 3353 251
imp 1230 3354
imp 535 3355
all 3356
all 3357
all 3358
spec 581 1137 594
spec 3359 851 3360
spec 3351 54 3361
spec 3343 851 3362
spec 3336 8 3363
mp 491 3364 600
+ 1136 850
= 3366 850
+ 1145 861
= 3368 861
+ 1249 978
= 3370 978
imp 3369 3371
imp 974 3372
+ 1157 876
= 3374 8
+ 1256 986
= 3376 988
imp 3375 3377
imp 974 3378
all 3379
+ 1170 892
= 3381 8
+ 1264 997
= 3383 251
imp 3382 3384
imp 993 3385
all 3386
all 3387
spec 1280 850 1281
spec 3388 1 3389
spec 3380 850 3390
spec 3373 20 3391
mp 974 3392 1028
+ 1135 849
= 3394 849
+ 1144 860
= 3396 860
+ 1291 1035
= 3398 1035
imp 3397 3399
imp 974 3400
+ 1156 875
= 3402 8
+ 1298 1043
= 3404 988
imp 3403 3405
imp 974 3406
all 3407
+ 1169 891
= 3409 8
+ 1306 1052
= 3411 251
imp 3410 3412
imp 993 3413
all 3414
all 3415
+ 1315 565
= 3417 251
imp 1314 3418
imp 993 3419
all 3420
all 3421
all 3422
spec 1021 1135 1022
spec 3423 849 3424
spec 3416 1 3425
spec 3408 849 3426
spec 3401 96 3427
mp 974 3428 1028
+ 1329 1075
= 3430 1075
imp 974 3431
imp 651 3432
= 973 8
= 3430 530
imp 3434 3435
imp 651 3436
all 3437
= 3430 251
imp 3434 3439
imp 670 3440
all 3441
all 3442
+ 1329 684
= 3444 251
imp 1344 3445
imp 670 3446
all 3447
all 3448
all 3449
spec 700 1 712
spec 3450 1 3451
spec 3443 54 3452
spec 3438 1 3453
spec 3433 111 3454
mp 651 3455 718
mp 974 3456 1028
mp 3395 3429 3457
mp 3367 3393 3458
mp 3330 3365 3459
mp 3290 3328 3460
= 20 2011
+ 2011 0
= 381 3463
imp 1112 3464
imp 3462 3465
= 407 11
imp 1118 3467
imp 220 3468
all 3469
= 111 8
= 117 11
imp 221 3472
imp 3471 3473
all 3474
all 3475
spec 228 8 301
spec 3476 111 3477
spec 3470 1458 3478
spec 3466 853 3479
mp 1642 3480 2046
mp 1108 3481 2121
subst 3287 3288 3056 3461 3482
mp 3263 3286 3483
+ 486 1139
+ 485 1138
= 3486 485
+ 501 1147
= 3488 501
+ 509 1150
= 3490 3065
imp 3489 3491
imp 651 3492
+ 524 1159
= 3494 8
+ 528 1162
= 3496 530
imp 3495 3497
imp 651 3498
all 3499
+ 545 1172
= 3501 8
+ 549 1175
= 3503 251
imp 3502 3504
imp 670 3505
all 3506
all 3507
+ 515 2163
+ 497 3509
+ 3510 96
= 3511 8
+ 51 3510
+ 3513 684
= 3514 251
imp 3512 3515
imp 670 3516
all 3517
all 3518
all 3519
spec 700 485 712
spec 3520 1138 3521
spec 3508 54 3522
spec 3500 485 3523
spec 3493 0 3524
mp 651 3525 718
+ 484 1137
= 3527 484
+ 500 1146
= 3529 500
+ 607 1207
= 3531 607
imp 3530 3532
imp 974 3533
+ 523 1158
= 3535 8
+ 616 1214
= 3537 988
imp 3536 3538
imp 974 3539
all 3540
+ 544 1171
= 3542 8
+ 625 1222
= 3544 251
imp 3543 3545
imp 993 3546
all 3547
all 3548
+ 3509 96
= 3550 8
+ 51 3509
+ 3552 565
= 3553 251
imp 3551 3554
imp 993 3555
all 3556
all 3557
all 3558
spec 1021 484 1022
spec 3559 1137 3560
spec 3549 1 3561
spec 3541 484 3562
spec 3534 8 3563
mp 974 3564 1028
+ 655 1249
= 3566 655
imp 2227 3567
imp 491 3568
+ 664 1256
= 3570 530
imp 2234 3571
imp 491 3572
all 3573
+ 674 1264
= 3575 251
imp 2242 3576
imp 535 3577
all 3578
all 3579
+ 55 2163
+ 3581 565
= 3582 251
imp 2251 3583
imp 535 3584
all 3585
all 3586
all 3587
spec 581 483 594
spec 3588 1136 3589
spec 3580 54 3590
spec 3574 483 3591
spec 3569 20 3592
mp 491 3593 600
mp 2225 3594 2295
mp 3528 3565 3595
mp 3487 3526 3596
= 326 486
+ 479 501
= 310 3599
+ 3599 0
= 311 3601
imp 88 3602
imp 3600 3603
= 304 8
= 394 11
imp 221 3606
imp 3605 3607
all 3608
+ 412 20
= 3610 11
imp 221 3611
imp 1650 3612
all 3613
all 3614
spec 228 326 301
spec 3615 0 3616
spec 3609 486 3617
spec 3604 1139 3618
= 310 0
+ 2129 1674
+ 2128 1673
= 3622 485
+ 2134 1682
= 3624 501
+ 2137 1686
= 3626 509
imp 3625 3627
imp 974 3628
+ 2143 1695
= 3630 8
+ 2146 1699
= 3632 988
imp 3631 3633
imp 974 3634
all 3635
+ 2153 1709
= 3637 8
+ 2156 1713
= 3639 251
imp 3638 3640
imp 993 3641
all 3642
all 3643
+ 515 1184
+ 497 3645
+ 3646 96
= 3647 8
+ 51 3646
+ 3649 565
= 3650 251
imp 3648 3651
imp 993 3652
all 3653
all 3654
all 3655
spec 1021 2128 1022
spec 3656 1673 3657
spec 3644 1 3658
spec 3636 485 3659
spec 3629 0 3660
mp 974 3661 1028
+ 2127 1672
= 3663 484
+ 2133 1681
= 3665 500
+ 2186 1744
= 3667 607
imp 3666 3668
imp 974 3669
+ 2142 1694
= 3671 8
+ 2193 1752
= 3673 988
imp 3672 3674
imp 974 3675
all 3676
+ 2152 1708
= 3678 8
+ 2201 1761
= 3680 251
imp 3679 3681
imp 993 3682
all 3683
all 3684
+ 3645 96
= 3686 8
+ 51 3645
+ 3688 565
= 3689 251
imp 3687 3690
imp 993 3691
all 3692
all 3693
all 3694
spec 1021 2127 1022
spec 3695 1672 3696
spec 3685 1 3697
spec 3677 484 3698
spec 3670 8 3699
mp 974 3700 1028
+ 1136 483
= 3702 483
+ 1145 499
= 3704 499
+ 2228 1789
= 3706 655
imp 3705 3707
imp 491 3708
+ 1157 522
= 3710 8
+ 2235 1797
= 3712 530
imp 3711 3713
imp 491 3714
all 3715
+ 1170 543
= 3717 8
+ 2243 1806
= 3719 251
imp 3718 3720
imp 535 3721
all 3722
all 3723
+ 55 1184
+ 3725 565
= 3726 251
imp 1272 3727
imp 535 3728
all 3729
all 3730
all 3731
spec 581 1136 594
spec 3732 483 3733
spec 3724 54 3734
spec 3716 483 3735
spec 3709 20 3736
mp 491 3737 600
+ 1291 725
= 3739 725
imp 1290 3740
imp 974 3741
+ 1298 734
= 3743 988
imp 1297 3744
imp 974 3745
all 3746
+ 1306 743
= 3748 251
imp 1305 3749
imp 993 3750
all 3751
all 3752
spec 3423 482 3424
spec 3753 1 3754
spec 3747 482 3755
spec 3742 96 3756
mp 974 3757 1028
mp 1288 3758 1358
mp 3703 3738 3759
mp 3664 3701 3760
mp 3623 3662 3761
= 96 2323
+ 2323 0
= 310 3764
imp 1869 3765
imp 3763 3766
= 304 11
imp 1869 3768
imp 3471 3769
all 3770
+ 241 20
= 3772 11
imp 221 3773
imp 1874 3774
all 3775
all 3776
spec 228 20 301
spec 3777 54 3778
spec 3771 2129 3779
spec 3767 1674 3780
mp 2299 3781 2372
mp 1865 3782 2007
subst 3620 3621 486 3762 3783
mp 3598 3619 3784
mp 1364 3785 1453
subst 3266 3485 3057 3597 3786
mp 3262 3484 3787
subst 3054 3058 2826 3261 3788
mp 3030 3053 3789
+ 2382 1671
+ 1138 1670
= 3792 1670
+ 1147 1680
= 3794 1680
+ 2388 1685
= 3796 1685
imp 3795 3797
imp 974 3798
+ 1159 1693
= 3800 8
+ 2400 1698
= 3802 988
imp 3801 3803
imp 974 3804
all 3805
+ 1172 1707
= 3807 8
+ 2413 1712
= 3809 251
imp 3808 3810
imp 993 3811
all 3812
all 3813
+ 51 1186
+ 3815 565
= 3816 251
imp 1188 3817
imp 993 3818
all 3819
all 3820
all 3821
spec 1021 1138 1022
spec 3822 1670 3823
spec 3814 1 3824
spec 3806 1670 3825
spec 3799 0 3826
mp 974 3827 1028
+ 1137 1669
= 3829 1669
+ 1146 1679
= 3831 1679
+ 1207 1743
= 3833 1743
imp 3832 3834
imp 974 3835
+ 1158 1692
= 3837 8
+ 1214 1751
= 3839 988
imp 3838 3840
imp 974 3841
all 3842
+ 1171 1706
= 3844 8
+ 1222 1760
= 3846 251
imp 3845 3847
imp 993 3848
all 3849
all 3850
+ 1231 565
= 3852 251
imp 1230 3853
imp 993 3854
all 3855
all 3856
all 3857
spec 1021 1137 1022
spec 3858 1669 3859
spec 3851 1 3860
spec 3843 1669 3861
spec 3836 8 3862
mp 974 3863 1028
+ 1136 1668
= 3865 1668
+ 1145 1678
= 3867 1678
+ 1249 1788
= 3869 1788
imp 3868 3870
imp 974 3871
+ 1157 1691
= 3873 8
+ 1256 1796
= 3875 988
imp 3874 3876
imp 974 3877
all 3878
+ 1170 1705
= 3880 8
+ 1264 1805
= 3882 251
imp 3881 3883
imp 993 3884
all 3885
all 3886
spec 1280 1668 1281
spec 3887 1 3888
spec 3879 1668 3889
spec 3872 20 3890
mp 974 3891 1028
+ 1135 1135
= 3893 1135
+ 1144 1144
= 3895 1144
+ 1291 1829
= 3897 1829
imp 3896 3898
imp 651 3899
+ 1156 1156
= 3901 8
+ 1298 1834
= 3903 530
imp 3902 3904
imp 651 3905
all 3906
+ 1169 1169
= 3908 8
+ 1306 1840
= 3910 251
imp 3909 3911
imp 670 3912
all 3913
all 3914
spec 1322 1135 1323
spec 3915 54 3916
spec 3907 1135 3917
spec 3900 96 3918
mp 651 3919 718
+ 1329 1329
= 3921 1329
imp 974 3922
imp 974 3923
= 3921 988
imp 3434 3925
imp 974 3926
all 3927
= 3921 251
imp 3434 3929
imp 993 3930
all 3931
all 3932
spec 1351 1 1352
spec 3933 1 3934
spec 3928 1 3935
spec 3924 111 3936
mp 974 3937 1028
mp 974 3938 1028
mp 3894 3920 3939
mp 3866 3892 3940
mp 3830 3864 3941
mp 3793 3828 3942
+ 479 1147
= 1 3944
+ 3944 0
= 335 3946
imp 2307 3947
imp 3945 3948
= 1 8
= 345 11
imp 1112 3951
imp 3950 3952
all 3953
= 2326 11
imp 221 3955
imp 3950 3956
all 3957
all 3958
spec 228 1 301
spec 3959 96 3960
spec 3954 2382 3961
spec 3949 1671 3962
= 1 1138
= 1 1955
imp 2604 3965
spec 237 1 1958
spec 3966 1138 3967
= 1 1137
= 1 234
imp 2604 3970
spec 1967 1 1968
spec 3971 1137 3972
= 1 1136
= 1 1964
imp 2604 3975
spec 1977 1 1978
spec 3976 1136 3977
= 1 1135
= 1 1974
imp 2604 3980
spec 1987 1 1988
spec 3981 1135 3982
= 1 1
= 1 1984
imp 2604 3985
spec 1997 1 1998
spec 3986 1 3987
refl 1
law 3989
mp 3984 3988 3990
mp 3979 3983 3991
mp 3974 3978 3992
mp 3969 3973 3993
mp 3964 3968 3994
mp 2600 3963 3995
mp 1866 3996 1952
subst 355 3791 1671 3943 3997
mp 3029 3790 3998
subst 2809 2827 2632 3028 3999
mp 2808 2822 4000
subst 2629 2633 471 2807 4001
spec 231 392 301
subst 2626 2627 471 4002 4003
mp 2601 2625 4004
mp 2600 4005 3995
subst 461 2383 471 2599 4006
subst 461 471 452 2381 4007
mp 458 459 4008
intro 4009
mp 406 456 4010
+ 396 0
= 4012 382
imp 4013 83
all 4014
imp 4015 83
+ 415 0
= 4017 408
imp 4018 83
all 4019
imp 4020 83
+ 408 8
= 421 4022
imp 4023 83
all 4024
imp 4025 83
imp 372 4026
imp 4021 4027
+ 832 0
= 4029 434
imp 4030 83
all 4031
imp 4032 83
+ 834 0
+ 434 8
= 4034 4035
imp 4036 83
all 4037
imp 4038 83
imp 92 4039
imp 4033 4040
all 4041
+ 432 54
+ 4043 241
+ 111 4044
+ 4045 556
+ 4046 0
= 4047 96
imp 4048 83
all 4049
imp 4050 83
+ 4046 20
+ 4052 0
= 4053 119
imp 4054 83
all 4055
imp 4056 83
imp 92 4057
imp 4051 4058
all 4059
all 4060
spec 128 451 301
spec 4061 391 4062
spec 4042 130 4063
spec 4028 274 4064
= 314 311
imp 4066 83
all 4067
imp 4068 83
+ 395 0
= 4070 381
imp 4071 83
all 4072
imp 4073 83
+ 414 0
= 4075 407
imp 4076 83
all 4077
imp 4078 83
+ 240 0
= 4080 8
imp 4081 83
all 4082
imp 4083 83
+ 407 8
= 4017 4085
imp 4086 83
all 4087
imp 4088 83
imp 4084 4089
imp 4079 4090
+ 831 0
= 4092 433
imp 4093 83
all 4094
imp 4095 83
+ 1124 0
+ 433 8
= 4097 4098
imp 4099 83
all 4100
imp 4101 83
imp 92 4102
imp 4096 4103
all 4104
+ 4045 0
= 4106 96
imp 4107 83
all 4108
imp 4109 83
+ 4045 20
+ 4111 0
= 4112 119
imp 4113 83
all 4114
imp 4115 83
imp 92 4116
imp 4110 4117
all 4118
all 4119
spec 128 450 301
spec 4120 390 4121
spec 4105 111 4122
spec 4091 327 4123
+ 394 0
= 4125 241
imp 4126 83
all 4127
imp 4128 83
+ 413 0
= 4130 8
imp 4131 83
all 4132
imp 4133 83
= 4075 119
imp 4135 83
all 4136
imp 4137 83
imp 4134 4138
imp 178 4139
= 97 111
imp 4141 83
all 4142
imp 4143 83
+ 222 0
+ 111 8
= 4145 4146
imp 4147 83
all 4148
imp 4149 83
imp 92 4150
imp 4144 4151
all 4152
spec 128 0 301
spec 127 8 4154
spec 4153 311 4155
spec 4140 111 4156
spec 94 0 301
spec 93 8 4158
= 0 20
refl 8
law 4161
subst 4160 8 0 301 4162
mp 205 4159 4163
mp 158 4157 4164
imp 1367 4134
spec 94 311 301
spec 4166 111 4167
mp 312 4168 301
mp 4129 4165 4169
mp 4074 4124 4170
= 111 327
imp 1112 4084
spec 94 111 301
spec 4173 327 4174
= 0 311
refl 327
law 4177
subst 4176 327 111 301 4178
mp 4172 4175 4179
mp 4069 4171 4180
mp 4016 4065 4181
mp 365 4182 301
mp 402 4011 4183
mp 389 393 4184
intro 4185
mp 366 380 4186
mp 344 359 4187
s 335
+ 4189 0
= 4190 96
imp 4191 83
all 4192
imp 4193 83
imp 4194 83
s 345
+ 4196 0
= 4197 8
imp 4198 83
all 4199
imp 4200 83
imp 4201 83
imp 4202 354
spec 218 274 301
spec 4203 20 4204
+ 396 96
s 4206
+ 4207 0
= 4208 4206
imp 4209 83
all 4210
imp 4211 83
+ 451 20
spec 143 4213 301
+ 382 4189
+ 4215 0
= 4216 4206
imp 4217 83
all 4218
imp 4219 83
= 4208 4215
imp 4221 83
all 4222
imp 4223 83
+ 415 111
s 4225
+ 4226 0
+ 408 4196
= 4227 4228
imp 4229 83
all 4230
imp 4231 83
+ 4228 0
= 4233 8
imp 4234 83
all 4235
imp 4236 83
= 4227 8
imp 4238 83
all 4239
imp 4240 83
imp 4237 4241
imp 4232 4242
+ 832 241
s 4244
+ 4245 0
= 4246 20
imp 4247 83
all 4248
imp 4249 83
= 4246 8
imp 4251 83
all 4252
imp 4253 83
imp 92 4254
imp 4250 4255
all 4256
s 274
+ 391 4258
s 4213
spec 109 4260 301
spec 4257 4259 4261
spec 4243 4213 4262
+ 4260 1
= 4264 4259
spec 4222 1 301
+ 4207 1
= 4267 0
= 0 4215
= 4215 0
+ 2826 1456
+ 2825 1455
= 4272 470
+ 2832 1462
= 4274 506
+ 2835 1466
= 4276 511
imp 4275 4277
imp 491 4278
+ 2842 1472
= 4280 8
+ 2845 1476
= 4282 530
imp 4281 4283
imp 491 4284
all 4285
+ 2853 1483
= 4287 8
+ 2856 1487
= 4289 251
imp 4288 4290
imp 535 4291
all 4292
all 4293
spec 2875 1455 2876
spec 4294 54 4295
spec 4286 470 4296
spec 4279 0 4297
mp 491 4298 600
+ 2824 846
= 4300 469
+ 2831 858
= 4302 505
+ 2886 1516
= 4304 609
imp 4303 4305
imp 491 4306
+ 2841 873
= 4308 8
+ 2893 1524
= 4310 530
imp 4309 4311
imp 491 4312
all 4313
+ 2852 889
= 4315 8
+ 2901 1533
= 4317 251
imp 4316 4318
imp 535 4319
all 4320
all 4321
spec 2917 846 2918
spec 4322 54 4323
spec 4314 469 4324
spec 4307 8 4325
mp 491 4326 600
+ 2823 845
= 4328 468
+ 2830 857
= 4330 504
+ 2928 977
= 4332 657
imp 4331 4333
imp 491 4334
+ 2840 872
= 4336 8
+ 2935 985
= 4338 530
imp 4337 4339
imp 491 4340
all 4341
+ 2851 888
= 4343 8
+ 2943 996
= 4345 251
imp 4344 4346
imp 535 4347
all 4348
all 4349
spec 2959 845 2960
spec 4350 54 4351
spec 4342 468 4352
spec 4335 20 4353
mp 491 4354 600
+ 2970 1034
= 4356 727
imp 723 4357
imp 651 4358
+ 2977 1042
= 4360 530
imp 732 4361
imp 651 4362
all 4363
+ 2985 1051
= 4365 251
imp 741 4366
imp 670 4367
all 4368
all 4369
spec 2999 482 3000
spec 4370 54 4371
spec 4364 467 4372
spec 4359 96 4373
mp 651 4374 718
mp 721 4375 809
mp 4329 4355 4376
mp 4301 4327 4377
mp 4273 4299 4378
= 4258 1456
= 4189 0
= 4215 3033
imp 4381 4382
imp 3032 4383
= 4196 0
= 4228 11
imp 4385 4386
imp 3037 4387
all 4388
spec 3049 4258 3050
spec 4389 2826 4390
spec 4384 1456 4391
mp 3030 4392 3789
+ 54 274
+ 54 335
= 4395 0
+ 1674 1671
+ 1673 1670
= 4398 1455
+ 1682 1680
= 4400 1462
+ 1686 1685
= 4402 1466
imp 4401 4403
imp 974 4404
+ 1695 1693
= 4406 8
+ 1699 1698
= 4408 988
imp 4407 4409
imp 974 4410
all 4411
+ 1709 1707
= 4413 8
+ 1713 1712
= 4415 251
imp 4414 4416
imp 993 4417
all 4418
all 4419
spec 2175 1670 2176
spec 4420 1 4421
spec 4412 1455 4422
spec 4405 0 4423
mp 974 4424 1028
+ 1672 1669
= 4426 846
+ 1681 1679
= 4428 858
+ 1744 1743
= 4430 1516
imp 4429 4431
imp 974 4432
+ 1694 1692
= 4434 8
+ 1752 1751
= 4436 988
imp 4435 4437
imp 974 4438
all 4439
+ 1708 1706
= 4441 8
+ 1761 1760
= 4443 251
imp 4442 4444
imp 993 4445
all 4446
all 4447
spec 2217 1669 2218
spec 4448 1 4449
spec 4440 846 4450
spec 4433 8 4451
mp 974 4452 1028
+ 483 1668
= 4454 845
+ 499 1678
= 4456 857
+ 1789 1788
= 4458 977
imp 4457 4459
imp 974 4460
+ 522 1691
= 4462 8
+ 1797 1796
= 4464 988
imp 4463 4465
imp 974 4466
all 4467
+ 543 1705
= 4469 8
+ 1806 1805
= 4471 251
imp 4470 4472
imp 993 4473
all 4474
all 4475
+ 2252 565
= 4477 251
imp 2251 4478
imp 993 4479
all 4480
all 4481
all 4482
spec 1021 483 1022
spec 4483 1668 4484
spec 4476 1 4485
spec 4468 845 4486
spec 4461 20 4487
mp 974 4488 1028
+ 725 1829
= 4490 1034
imp 1586 4491
imp 651 4492
+ 734 1834
= 4494 530
imp 1592 4495
imp 651 4496
all 4497
+ 743 1840
= 4499 251
imp 1599 4500
imp 670 4501
all 4502
all 4503
spec 2778 1135 2779
spec 4504 54 4505
spec 4498 482 4506
spec 4493 96 4507
mp 651 4508 718
mp 1584 4509 1637
mp 4455 4489 4510
mp 4427 4453 4511
mp 4399 4425 4512
= 4395 2302
imp 355 4514
imp 2301 4515
+ 54 345
= 4517 11
imp 3038 4518
imp 2306 4519
all 4520
spec 2317 274 2318
spec 4521 1674 4522
spec 4516 1671 4523
mp 1865 4524 2007
mp 3029 4525 3998
subst 4396 4397 1456 4513 4526
spec 231 274 301
subst 4381 4394 1456 4527 4528
mp 4380 4393 4529
subst 4270 4271 471 4379 4530
refl 4259
law 4532
subst 4269 4259 471 4531 4533
= 4260 471
= 4207 2602
= 4267 2605
imp 2604 4537
imp 4536 4538
= 4226 8
+ 4226 1
= 4541 11
imp 2604 4542
imp 4540 4543
all 4544
= 4245 8
+ 4245 20
= 4547 11
imp 221 4548
imp 4546 4549
all 4550
all 4551
spec 228 4260 301
spec 4552 1 4553
spec 4545 471 4554
spec 4539 2382 4555
= 4207 0
+ 54 4213
+ 54 4206
= 4559 0
= 4213 2632
= 4206 0
= 4559 2302
imp 4562 4563
imp 2301 4564
= 4225 0
+ 54 4225
= 4567 11
imp 4566 4568
imp 2306 4569
all 4570
spec 2317 4213 2318
spec 4571 1674 4572
spec 4565 2632 4573
mp 1865 4574 2007
+ 478 2129
+ 477 2128
= 4577 2631
+ 496 2134
= 4579 2637
+ 508 2137
= 4581 2640
imp 4580 4582
imp 491 4583
+ 519 2143
= 4585 8
+ 527 2146
= 4587 530
imp 4586 4588
imp 491 4589
all 4590
+ 540 2153
= 4592 8
+ 548 2156
= 4594 251
imp 4593 4595
imp 535 4596
all 4597
all 4598
spec 572 2128 595
spec 4599 54 4600
spec 4591 2631 4601
spec 4584 0 4602
mp 491 4603 600
+ 476 2127
= 4605 2630
+ 495 2133
= 4607 2636
+ 606 2186
= 4609 2683
imp 4608 4610
imp 491 4611
+ 518 2142
= 4613 8
+ 615 2193
= 4615 530
imp 4614 4616
imp 491 4617
all 4618
+ 539 2152
= 4620 8
+ 624 2201
= 4622 251
imp 4621 4623
imp 535 4624
all 4625
all 4626
spec 641 2127 642
spec 4627 54 4628
spec 4619 2630 4629
spec 4612 8 4630
mp 491 4631 600
+ 475 1136
= 4633 475
+ 494 1145
= 4635 494
+ 654 2228
= 4637 2722
imp 4636 4638
imp 651 4639
+ 517 1157
= 4641 8
+ 663 2235
= 4643 530
imp 4642 4644
imp 651 4645
all 4646
+ 538 1170
= 4648 8
+ 673 2243
= 4650 251
imp 4649 4651
imp 670 4652
all 4653
all 4654
spec 691 1136 713
spec 4655 54 4656
spec 4647 475 4657
spec 4640 20 4658
mp 651 4659 718
+ 724 1291
= 4661 724
imp 2969 4662
imp 491 4663
+ 733 1298
= 4665 530
imp 2976 4666
imp 491 4667
all 4668
+ 742 1306
= 4670 251
imp 2984 4671
imp 535 4672
all 4673
all 4674
spec 759 1135 760
spec 4675 54 4676
spec 4669 474 4677
spec 4664 96 4678
mp 491 4679 600
mp 2967 4680 3024
mp 4634 4660 4681
mp 4606 4632 4682
mp 4578 4604 4683
= 4206 819
imp 1651 4685
imp 817 4686
= 4225 11
imp 2307 4688
imp 823 4689
all 4690
spec 839 20 840
spec 4691 478 4692
spec 4687 2129 4693
mp 815 4694 2123
mp 2299 4695 2372
subst 4562 4576 2632 4684 4696
mp 4561 4575 4697
subst 4560 2633 471 2807 4698
spec 231 4213 301
subst 4557 4558 471 4699 4700
mp 4535 4556 4701
mp 2600 4702 3995
subst 4268 2383 471 2599 4703
subst 4268 471 4259 4534 4704
mp 4265 4266 4705
intro 4706
mp 4224 4263 4707
+ 382 0
= 4709 396
imp 4710 83
all 4711
imp 4712 83
+ 408 0
= 4714 415
imp 4715 83
all 4716
imp 4717 83
+ 415 8
= 4233 4719
imp 4720 83
all 4721
imp 4722 83
imp 4201 4723
imp 4718 4724
+ 434 0
= 4726 832
imp 4727 83
all 4728
imp 4729 83
+ 3044 0
+ 832 8
= 4731 4732
imp 4733 83
all 4734
imp 4735 83
imp 92 4736
imp 4730 4737
all 4738
+ 241 556
+ 4740 830
+ 4741 0
= 4742 96
imp 4743 83
all 4744
imp 4745 83
+ 4741 20
+ 4747 0
= 4748 119
imp 4749 83
all 4750
imp 4751 83
imp 92 4752
imp 4746 4753
all 4754
all 4755
spec 128 391 301
spec 4756 451 4757
spec 4739 4258 4758
spec 4725 20 4759
+ 311 0
= 4761 241
imp 4762 83
all 4763
imp 4764 83
+ 381 0
= 4766 395
imp 4767 83
all 4768
imp 4769 83
+ 407 0
= 4771 414
imp 4772 83
all 4773
imp 4774 83
= 4125 8
imp 4776 83
all 4777
imp 4778 83
+ 414 8
= 4714 4780
imp 4781 83
all 4782
imp 4783 83
imp 4779 4784
imp 4775 4785
+ 433 0
= 4787 831
imp 4788 83
all 4789
imp 4790 83
+ 3277 0
+ 831 8
= 4792 4793
imp 4794 83
all 4795
imp 4796 83
imp 92 4797
imp 4791 4798
all 4799
+ 4740 0
= 4801 96
imp 4802 83
all 4803
imp 4804 83
+ 4740 20
+ 4806 0
= 4807 119
imp 4808 83
all 4809
imp 4810 83
imp 92 4811
imp 4805 4812
all 4813
all 4814
spec 128 390 301
spec 4815 450 4816
spec 4800 327 4817
spec 4786 111 4818
= 314 394
imp 4820 83
all 4821
imp 4822 83
= 4771 21
imp 4824 83
all 4825
imp 4826 83
imp 4084 4827
imp 101 4828
= 314 96
imp 4830 83
all 4831
imp 4832 83
+ 3772 0
= 4834 119
imp 4835 83
all 4836
imp 4837 83
imp 92 4838
imp 4833 4839
all 4840
all 4841
spec 128 8 301
spec 4842 0 4843
spec 126 111 4844
spec 4829 311 4845
imp 221 105
spec 94 8 301
spec 4847 0 4848
mp 88 4849 301
mp 92 4846 4850
= 111 311
spec 4173 311 4174
= 0 394
refl 311
law 4855
subst 4854 311 111 301 4856
mp 4852 4853 4857
mp 4823 4851 4858
mp 4770 4819 4859
imp 3266 4779
spec 94 327 301
spec 4861 111 4862
mp 328 4863 301
mp 4765 4860 4864
mp 4713 4760 4865
mp 4194 4866 301
mp 4220 4708 4867
mp 4212 4214 4868
intro 4869
mp 4195 4205 4870
mp 339 4188 4871
intro 4872
s 241
+ 4874 0
= 4875 310
imp 4876 83
all 4877
imp 4878 83
imp 4879 83
s 240
+ 4881 0
= 4882 8
imp 4883 83
all 4884
imp 4885 83
imp 4886 83
= 11 240
imp 4888 83
all 4889
imp 4890 83
imp 4887 4891
spec 218 111 301
spec 4892 326 4893
+ 241 310
s 4895
+ 4896 0
= 4897 4895
imp 4898 83
all 4899
imp 4900 83
+ 111 326
spec 143 4902 301
+ 360 4874
+ 4904 0
= 4905 4895
imp 4906 83
all 4907
imp 4908 83
= 4897 4904
imp 4910 83
all 4911
imp 4912 83
+ 240 304
s 4914
+ 4915 0
+ 367 4881
= 4916 4917
imp 4918 83
all 4919
imp 4920 83
+ 4917 0
= 4922 8
imp 4923 83
all 4924
imp 4925 83
= 4916 8
imp 4927 83
all 4928
imp 4929 83
imp 4926 4930
imp 4921 4931
+ 432 412
s 4933
+ 4934 0
= 4935 20
imp 4936 83
all 4937
imp 4938 83
= 4935 8
imp 4940 83
all 4941
imp 4942 83
imp 92 4943
imp 4939 4944
all 4945
+ 130 367
s 4902
spec 109 4948 301
spec 4946 4947 4949
spec 4932 4902 4950
+ 4948 1
= 4952 4947
spec 4911 1 301
+ 4896 1
= 4955 0
+ 480 467
+ 463 4957
+ 479 4958
+ 51 4959
= 0 4904
= 4904 0
+ 233 2823
+ 479 4963
+ 51 4964
+ 486 4965
+ 485 4964
= 4967 4959
+ 480 2830
+ 233 4969
+ 501 4970
+ 481 503
+ 464 4972
+ 233 4973
= 4971 4974
+ 51 4970
+ 509 4976
+ 51 4974
= 4977 4978
imp 4975 4979
imp 974 4980
+ 481 2840
+ 480 4982
+ 524 4983
= 4984 8
+ 51 4983
+ 528 4986
= 4987 988
imp 4985 4988
imp 974 4989
all 4990
+ 497 2851
+ 481 4992
+ 545 4993
= 4994 8
+ 51 4993
+ 549 4996
= 4997 251
imp 4995 4998
imp 993 4999
all 5000
all 5001
+ 3513 565
= 5003 251
imp 3512 5004
imp 993 5005
all 5006
all 5007
all 5008
spec 1021 485 1022
spec 5009 4964 5010
spec 5002 1 5011
spec 4991 4959 5012
spec 4981 0 5013
mp 974 5014 1028
+ 484 4963
= 5016 4958
+ 500 4969
= 5018 4973
+ 51 4969
+ 607 5020
+ 51 4973
= 5021 5022
imp 5019 5023
imp 974 5024
+ 523 4982
= 5026 8
+ 51 4982
+ 616 5028
= 5029 988
imp 5027 5030
imp 974 5031
all 5032
+ 544 4992
= 5034 8
+ 51 4992
+ 625 5036
= 5037 251
imp 5035 5038
imp 993 5039
all 5040
all 5041
spec 3559 4963 3560
spec 5042 1 5043
spec 5033 4958 5044
spec 5025 8 5045
mp 974 5046 1028
+ 483 2823
= 5048 4957
+ 499 2830
= 5050 4972
+ 51 2830
+ 655 5052
+ 55 4972
= 5053 5054
imp 5051 5055
imp 491 5056
+ 522 2840
= 5058 8
+ 51 2840
+ 664 5060
= 5061 530
imp 5059 5062
imp 491 5063
all 5064
+ 543 2851
= 5066 8
+ 51 2851
+ 674 5068
= 5069 251
imp 5067 5070
imp 535 5071
all 5072
all 5073
spec 3588 2823 3589
spec 5074 54 5075
spec 5065 4957 5076
spec 5057 20 5077
mp 491 5078 600
+ 725 2970
+ 51 503
= 5080 5081
imp 2752 5082
imp 974 5083
+ 734 2977
= 5085 988
imp 2758 5086
imp 974 5087
all 5088
+ 743 2985
= 5090 251
imp 2765 5091
imp 993 5092
all 5093
all 5094
spec 2288 474 2289
spec 5095 1 5096
spec 5089 467 5097
spec 5084 96 5098
mp 974 5099 1028
mp 2750 5100 2803
mp 5049 5079 5101
mp 5017 5047 5102
mp 4968 5015 5103
= 367 4965
= 360 3599
= 4874 0
= 4904 3601
imp 5107 5108
imp 5106 5109
= 367 8
= 4881 0
= 4917 11
imp 5112 5113
imp 5111 5114
all 5115
= 4874 8
+ 4874 20
= 5118 11
imp 221 5119
imp 5117 5120
all 5121
all 5122
spec 228 130 301
spec 5123 367 5124
spec 5116 486 5125
spec 5110 4965 5126
mp 814 5127 2376
= 582 0
+ 1674 853
+ 1673 852
= 5131 4964
+ 1682 863
= 5133 4970
+ 1686 867
= 5135 4976
imp 5134 5136
imp 974 5137
+ 1695 878
= 5139 8
+ 1699 882
= 5141 988
imp 5140 5142
imp 974 5143
all 5144
+ 1709 894
= 5146 8
+ 1713 898
= 5148 251
imp 5147 5149
imp 993 5150
all 5151
all 5152
spec 2175 852 2176
spec 5153 1 5154
spec 5145 4964 5155
spec 5138 0 5156
mp 974 5157 1028
+ 1672 851
= 5159 4963
+ 1681 862
= 5161 4969
+ 1744 931
= 5163 5020
imp 5162 5164
imp 974 5165
+ 1694 877
= 5167 8
+ 1752 939
= 5169 988
imp 5168 5170
imp 974 5171
all 5172
+ 1708 893
= 5174 8
+ 1761 948
= 5176 251
imp 5175 5177
imp 993 5178
all 5179
all 5180
spec 2217 851 2218
spec 5181 1 5182
spec 5173 4963 5183
spec 5166 8 5184
mp 974 5185 1028
+ 483 850
= 5187 2823
+ 499 861
= 5189 2830
+ 1789 978
= 5191 5052
imp 5190 5192
imp 974 5193
+ 522 876
= 5195 8
+ 1797 986
= 5197 988
imp 5196 5198
imp 974 5199
all 5200
+ 543 892
= 5202 8
+ 1806 997
= 5204 251
imp 5203 5205
imp 993 5206
all 5207
all 5208
spec 4483 850 4484
spec 5209 1 5210
spec 5201 2823 5211
spec 5194 20 5212
mp 974 5213 1028
+ 725 1035
= 5215 2970
imp 1033 5216
imp 974 5217
+ 734 1043
= 5219 988
imp 1041 5220
imp 974 5221
all 5222
+ 743 1052
= 5224 251
imp 1050 5225
imp 993 5226
all 5227
all 5228
spec 2288 849 2289
spec 5229 1 5230
spec 5223 474 5231
spec 5218 96 5232
mp 974 5233 1028
mp 1031 5234 1103
mp 5188 5214 5235
mp 5160 5186 5236
mp 5132 5158 5237
= 582 2302
imp 1112 5239
imp 2301 5240
+ 54 240
= 5242 11
imp 1118 5243
imp 2306 5244
all 5245
spec 2317 111 2318
spec 5246 1674 5247
spec 5241 853 5248
mp 1865 5249 2007
mp 1108 5250 2121
subst 5129 5130 4965 5238 5251
spec 231 111 301
subst 5107 2308 4965 5252 5253
mp 5105 5128 5254
subst 4962 4966 4960 5104 5255
refl 4947
law 5257
subst 4961 4947 4960 5256 5258
+ 4960 2382
+ 4959 1138
= 5261 4959
+ 4974 1147
= 5263 4974
+ 4978 2388
= 5265 4978
imp 5264 5266
imp 974 5267
+ 497 2393
+ 465 5269
+ 480 5270
+ 5271 1159
= 5272 8
+ 51 5271
+ 5274 2400
= 5275 988
imp 5273 5276
imp 974 5277
all 5278
+ 520 2406
+ 492 5280
+ 481 5281
+ 5282 1172
= 5283 8
+ 51 5282
+ 5285 2413
= 5286 251
imp 5284 5287
imp 993 5288
all 5289
all 5290
+ 541 2420
+ 515 5292
+ 497 5293
+ 5294 96
= 5295 8
+ 51 5294
+ 5297 565
= 5298 251
imp 5296 5299
imp 993 5300
all 5301
all 5302
all 5303
spec 1021 4959 1022
spec 5304 1138 5305
spec 5291 1 5306
spec 5279 4959 5307
spec 5268 0 5308
mp 974 5309 1028
+ 4958 1137
= 5311 4958
+ 4973 1146
= 5313 4973
+ 5022 1207
= 5315 5022
imp 5314 5316
imp 974 5317
+ 5270 1158
= 5319 8
+ 51 5270
+ 5321 1214
= 5322 988
imp 5320 5323
imp 974 5324
all 5325
+ 5281 1171
= 5327 8
+ 51 5281
+ 5329 1222
= 5330 251
imp 5328 5331
imp 993 5332
all 5333
all 5334
+ 5293 96
= 5336 8
+ 51 5293
+ 5338 565
= 5339 251
imp 5337 5340
imp 993 5341
all 5342
all 5343
all 5344
spec 1021 4958 1022
spec 5345 1137 5346
spec 5335 1 5347
spec 5326 4958 5348
spec 5318 8 5349
mp 974 5350 1028
+ 4957 1136
= 5352 4957
+ 4972 1145
= 5354 4972
+ 5054 1249
= 5356 5054
imp 5355 5357
imp 491 5358
+ 5269 1157
= 5360 8
+ 55 5269
+ 5362 1256
= 5363 530
imp 5361 5364
imp 491 5365
all 5366
+ 5280 1170
= 5368 8
+ 55 5280
+ 5370 1264
= 5371 251
imp 5369 5372
imp 535 5373
all 5374
all 5375
+ 5292 96
= 5377 8
+ 55 5292
+ 5379 565
= 5380 251
imp 5378 5381
imp 535 5382
all 5383
all 5384
all 5385
spec 581 4957 594
spec 5386 1136 5387
spec 5376 54 5388
spec 5367 4957 5389
spec 5359 20 5390
mp 491 5391 600
+ 5081 1291
= 5393 5081
imp 2525 5394
imp 974 5395
+ 51 2393
+ 5397 1298
= 5398 988
imp 2531 5399
imp 974 5400
all 5401
+ 51 2406
+ 5403 1306
= 5404 251
imp 2539 5405
imp 993 5406
all 5407
all 5408
+ 51 2420
+ 5410 565
= 5411 251
imp 2548 5412
imp 993 5413
all 5414
all 5415
all 5416
spec 1021 467 1022
spec 5417 1135 5418
spec 5409 1 5419
spec 5402 467 5420
spec 5396 96 5421
mp 974 5422 1028
mp 2523 5423 2595
mp 5353 5392 5424
mp 5312 5351 5425
mp 5262 5310 5426
= 4948 4960
+ 479 4974
= 4896 5429
+ 5429 0
= 4955 5431
imp 2604 5432
imp 5430 5433
= 4915 8
+ 4915 1
= 5436 11
imp 2604 5437
imp 5435 5438
all 5439
= 4934 8
+ 4934 20
= 5442 11
imp 221 5443
imp 5441 5444
all 5445
all 5446
spec 228 4948 301
spec 5447 1 5448
spec 5440 4960 5449
spec 5434 2382 5450
= 4896 0
+ 54 4902
+ 54 4895
= 5454 0
+ 479 2824
+ 51 5456
+ 1674 5457
+ 1673 5456
= 5459 4959
+ 233 2831
+ 1682 5461
= 5462 4974
+ 51 5461
+ 1686 5464
= 5465 4978
imp 5463 5466
imp 974 5467
+ 480 2841
+ 1695 5469
= 5470 8
+ 51 5469
+ 1699 5472
= 5473 988
imp 5471 5474
imp 974 5475
all 5476
+ 481 2852
+ 1709 5478
= 5479 8
+ 51 5478
+ 1713 5481
= 5482 251
imp 5480 5483
imp 993 5484
all 5485
all 5486
spec 2175 5456 2176
spec 5487 1 5488
spec 5477 4959 5489
spec 5468 0 5490
mp 974 5491 1028
+ 1672 2824
= 5493 4958
+ 1681 2831
= 5495 4973
+ 51 2831
+ 1744 5497
= 5498 5022
imp 5496 5499
imp 974 5500
+ 1694 2841
= 5502 8
+ 51 2841
+ 1752 5504
= 5505 988
imp 5503 5506
imp 974 5507
all 5508
+ 1708 2852
= 5510 8
+ 51 2852
+ 1761 5512
= 5513 251
imp 5511 5514
imp 993 5515
all 5516
all 5517
spec 2217 2824 2218
spec 5518 1 5519
spec 5509 4958 5520
spec 5501 8 5521
mp 974 5522 1028
+ 1789 2928
= 5524 5054
imp 5051 5525
imp 651 5526
+ 1797 2935
= 5528 530
imp 5059 5529
imp 651 5530
all 5531
+ 1806 2943
= 5533 251
imp 5067 5534
imp 670 5535
all 5536
all 5537
spec 2259 2823 2260
spec 5538 54 5539
spec 5532 4957 5540
spec 5527 20 5541
mp 651 5542 718
mp 5049 5543 5101
mp 5494 5523 5544
mp 5460 5492 5545
= 4902 5457
= 4895 0
= 5454 2302
imp 5548 5549
imp 2301 5550
= 4914 0
+ 54 4914
= 5553 11
imp 5552 5554
imp 2306 5555
all 5556
spec 2317 4902 2318
spec 5557 1674 5558
spec 5551 5457 5559
mp 1865 5560 2007
+ 853 486
+ 852 485
= 5563 5456
+ 863 501
= 5565 5461
+ 867 509
= 5567 5464
imp 5566 5568
imp 974 5569
+ 878 524
= 5571 8
+ 882 528
= 5573 988
imp 5572 5574
imp 974 5575
all 5576
+ 894 545
= 5578 8
+ 898 549
= 5580 251
imp 5579 5581
imp 993 5582
all 5583
all 5584
+ 497 3093
+ 5586 96
= 5587 8
+ 51 5586
+ 5589 565
= 5590 251
imp 5588 5591
imp 993 5592
all 5593
all 5594
all 5595
spec 1021 852 1022
spec 5596 485 5597
spec 5585 1 5598
spec 5577 5456 5599
spec 5570 0 5600
mp 974 5601 1028
+ 931 607
= 5603 5497
imp 3114 5604
imp 974 5605
+ 939 616
= 5607 988
imp 3121 5608
imp 974 5609
all 5610
+ 948 625
= 5612 251
imp 3129 5613
imp 993 5614
all 5615
all 5616
+ 51 3093
+ 5618 565
= 5619 251
imp 3138 5620
imp 993 5621
all 5622
all 5623
all 5624
spec 1021 851 1022
spec 5625 484 5626
spec 5617 1 5627
spec 5611 2824 5628
spec 5606 8 5629
mp 974 5630 1028
mp 3112 5631 3259
mp 5564 5602 5632
= 241 2052
+ 2052 0
= 4895 5635
imp 3620 5636
imp 5634 5637
= 4914 11
imp 1667 5639
imp 1879 5640
all 5641
= 432 8
+ 432 20
= 5644 11
imp 221 5645
imp 5643 5646
all 5647
all 5648
spec 228 111 301
spec 5649 326 5650
spec 5642 853 5651
spec 5638 486 5652
mp 1108 5653 2121
mp 3598 5654 3784
subst 5548 5562 5457 5633 5655
mp 5547 5561 5656
subst 5455 5458 4960 5546 5657
spec 231 4902 301
subst 5452 5453 4960 5658 5659
mp 5428 5451 5660
mp 2600 5661 3995
subst 4956 5260 4960 5427 5662
subst 4956 4960 4947 5259 5663
mp 4953 4954 5664
intro 5665
mp 4913 4951 5666
= 361 241
imp 5668 83
all 5669
imp 5670 83
= 368 240
imp 5672 83
all 5673
imp 5674 83
+ 240 8
= 4922 5676
imp 5677 83
all 5678
imp 5679 83
imp 4886 5680
imp 5675 5681
= 4875 432
imp 5683 83
all 5684
imp 5685 83
+ 5118 0
+ 432 8
= 5687 5688
imp 5689 83
all 5690
imp 5691 83
imp 92 5692
imp 5686 5693
all 5694
= 4882 96
imp 5696 83
all 5697
imp 5698 83
+ 4881 20
+ 5700 0
= 5701 119
imp 5702 83
all 5703
imp 5704 83
imp 92 5705
imp 5699 5706
all 5707
all 5708
spec 128 130 301
spec 5709 111 5710
spec 5695 367 5711
spec 5682 326 5712
mp 5671 5713 301
mp 4879 5714 301
mp 4909 5667 5715
mp 4901 4903 5716
intro 5717
mp 4880 4894 5718
mp 325 301 5719
mp 328 4873 5720
intro 5721
= 4875 304
imp 5723 83
all 5724
imp 5725 83
imp 5726 83
spec 4892 310 4893
+ 241 304
s 5729
+ 5730 0
= 5731 5729
imp 5732 83
all 5733
imp 5734 83
+ 111 310
spec 143 5736 301
+ 367 4874
+ 5738 0
= 5739 5729
imp 5740 83
all 5741
imp 5742 83
= 5731 5738
imp 5744 83
all 5745
imp 5746 83
+ 240 412
s 5748
+ 5749 0
+ 4874 4881
= 5750 5751
imp 5752 83
all 5753
imp 5754 83
+ 5751 0
= 5756 8
imp 5757 83
all 5758
imp 5759 83
= 5750 8
imp 5761 83
all 5762
imp 5763 83
imp 5760 5764
imp 5755 5765
+ 432 829
s 5767
+ 5768 0
= 5769 20
imp 5770 83
all 5771
imp 5772 83
= 5769 8
imp 5774 83
all 5775
imp 5776 83
imp 92 5777
imp 5773 5778
all 5779
+ 360 367
s 5736
spec 109 5782 301
spec 5780 5781 5783
spec 5766 5736 5784
+ 5782 1
= 5786 5781
spec 5745 1 301
+ 5730 1
= 5789 0
+ 233 468
+ 479 5791
+ 51 5792
= 0 5738
= 5738 0
+ 1456 4965
+ 1455 4964
= 5797 5792
+ 1462 4970
+ 480 504
+ 233 5800
= 5799 5801
+ 1466 4976
+ 51 5801
= 5803 5804
imp 5802 5805
imp 974 5806
+ 1472 4983
= 5808 8
+ 1476 4986
= 5810 988
imp 5809 5811
imp 974 5812
all 5813
+ 1483 4993
= 5815 8
+ 1487 4996
= 5817 251
imp 5816 5818
imp 993 5819
all 5820
all 5821
spec 1505 4964 1506
spec 5822 1 5823
spec 5814 5792 5824
spec 5807 0 5825
mp 974 5826 1028
+ 846 4963
= 5828 5791
+ 858 4969
= 5830 5800
+ 1516 5020
+ 51 5800
= 5832 5833
imp 5831 5834
imp 974 5835
+ 873 4982
= 5837 8
+ 1524 5028
= 5839 988
imp 5838 5840
imp 974 5841
all 5842
+ 889 4992
= 5844 8
+ 1533 5036
= 5846 251
imp 5845 5847
imp 993 5848
all 5849
all 5850
+ 1541 565
= 5852 251
imp 956 5853
imp 993 5854
all 5855
all 5856
all 5857
spec 1021 846 1022
spec 5858 4963 5859
spec 5851 1 5860
spec 5843 5791 5861
spec 5836 8 5862
mp 974 5863 1028
+ 845 2823
= 5865 468
+ 857 2830
= 5867 504
+ 977 5052
+ 51 504
= 5869 5870
imp 5868 5871
imp 974 5872
+ 872 2840
= 5874 8
+ 985 5060
= 5876 988
imp 5875 5877
imp 974 5878
all 5879
+ 888 2851
= 5881 8
+ 996 5068
= 5883 251
imp 5882 5884
imp 993 5885
all 5886
all 5887
spec 1013 2823 1023
spec 5888 1 5889
spec 5880 468 5890
spec 5873 20 5891
mp 974 5892 1028
+ 1034 2970
= 5894 727
imp 2752 5895
imp 491 5896
+ 1042 2977
= 5898 530
imp 2758 5899
imp 491 5900
all 5901
+ 1051 2985
= 5903 251
imp 2765 5904
imp 535 5905
all 5906
all 5907
spec 1068 474 1069
spec 5908 54 5909
spec 5902 467 5910
spec 5897 96 5911
mp 491 5912 600
mp 2750 5913 2803
mp 5866 5893 5914
mp 5829 5864 5915
mp 5798 5827 5916
= 360 1456
= 367 1644
= 5738 1646
imp 5107 5920
imp 5919 5921
= 5751 11
imp 5112 5923
imp 5117 5924
all 5925
= 4881 8
= 5700 11
imp 221 5928
imp 5927 5929
all 5930
all 5931
spec 228 360 301
spec 5932 367 5933
spec 5926 1456 5934
spec 5922 4965 5935
= 2308 0
= 2308 2302
imp 2307 5938
imp 2301 5939
= 582 11
imp 1112 5941
imp 2306 5942
all 5943
spec 2317 96 2318
spec 5944 1674 5945
spec 5940 1671 5946
mp 1865 5947 2007
mp 1866 5948 1952
subst 5937 4397 1456 4513 5949
spec 231 96 301
subst 824 785 1456 5950 5951
mp 5918 5936 5952
mp 5105 5953 5254
subst 5795 5796 5793 5917 5954
refl 5781
law 5956
subst 5794 5781 5793 5955 5957
+ 5793 2382
+ 5792 1138
= 5960 5792
+ 5801 1147
= 5962 5801
+ 5804 2388
= 5964 5804
imp 5963 5965
imp 974 5966
+ 481 2394
+ 480 5968
+ 5969 1159
= 5970 8
+ 51 5969
+ 5972 2400
= 5973 988
imp 5971 5974
imp 974 5975
all 5976
+ 497 2407
+ 481 5978
+ 5979 1172
= 5980 8
+ 51 5979
+ 5982 2413
= 5983 251
imp 5981 5984
imp 993 5985
all 5986
all 5987
+ 520 2421
+ 497 5989
+ 5990 96
= 5991 8
+ 51 5990
+ 5993 565
= 5994 251
imp 5992 5995
imp 993 5996
all 5997
all 5998
all 5999
spec 1021 5792 1022
spec 6000 1138 6001
spec 5988 1 6002
spec 5977 5792 6003
spec 5967 0 6004
mp 974 6005 1028
+ 5791 1137
= 6007 5791
+ 5800 1146
= 6009 5800
+ 5833 1207
= 6011 5833
imp 6010 6012
imp 974 6013
+ 5968 1158
= 6015 8
+ 51 5968
+ 6017 1214
= 6018 988
imp 6016 6019
imp 974 6020
all 6021
+ 5978 1171
= 6023 8
+ 51 5978
+ 6025 1222
= 6026 251
imp 6024 6027
imp 993 6028
all 6029
all 6030
+ 5989 96
= 6032 8
+ 51 5989
+ 6034 565
= 6035 251
imp 6033 6036
imp 993 6037
all 6038
all 6039
all 6040
spec 1021 5791 1022
spec 6041 1137 6042
spec 6031 1 6043
spec 6022 5791 6044
spec 6014 8 6045
mp 974 6046 1028
+ 5870 1249
= 6048 5870
imp 2484 6049
imp 974 6050
+ 51 2394
+ 6052 1256
= 6053 988
imp 2490 6054
imp 974 6055
all 6056
+ 51 2407
+ 6058 1264
= 6059 251
imp 2498 6060
imp 993 6061
all 6062
all 6063
+ 51 2421
+ 6065 565
= 6066 251
imp 2507 6067
imp 993 6068
all 6069
all 6070
all 6071
spec 1021 468 1022
spec 6072 1136 6073
spec 6064 1 6074
spec 6057 468 6075
spec 6051 20 6076
mp 974 6077 1028
mp 2482 6078 2596
mp 6008 6047 6079
mp 5961 6006 6080
= 5782 5793
+ 479 5801
= 5730 6083
+ 6083 0
= 5789 6085
imp 2604 6086
imp 6084 6087
= 5749 8
+ 5749 1
= 6090 11
imp 2604 6091
imp 6089 6092
all 6093
= 5768 8
+ 5768 20
= 6096 11
imp 221 6097
imp 6095 6098
all 6099
all 6100
spec 228 5782 301
spec 6101 1 6102
spec 6094 5793 6103
spec 6088 2382 6104
= 5730 0
+ 54 5736
+ 54 5729
= 6108 0
+ 479 476
+ 51 6110
+ 1674 6111
+ 1673 6110
= 6113 5792
+ 233 495
+ 1682 6115
= 6116 5801
+ 51 6115
+ 1686 6118
= 6119 5804
imp 6117 6120
imp 974 6121
+ 480 518
+ 1695 6123
= 6124 8
+ 51 6123
+ 1699 6126
= 6127 988
imp 6125 6128
imp 974 6129
all 6130
+ 481 539
+ 1709 6132
= 6133 8
+ 51 6132
+ 1713 6135
= 6136 251
imp 6134 6137
imp 993 6138
all 6139
all 6140
spec 2175 6110 2176
spec 6141 1 6142
spec 6131 5792 6143
spec 6122 0 6144
mp 974 6145 1028
+ 1672 476
= 6147 5791
+ 1681 495
= 6149 5800
+ 51 495
+ 1744 6151
= 6152 5833
imp 6150 6153
imp 974 6154
+ 1694 518
= 6156 8
+ 51 518
+ 1752 6158
= 6159 988
imp 6157 6160
imp 974 6161
all 6162
+ 1708 539
= 6164 8
+ 51 539
+ 1761 6166
= 6167 251
imp 6165 6168
imp 993 6169
all 6170
all 6171
spec 2217 476 2218
spec 6172 1 6173
spec 6163 5791 6174
spec 6155 8 6175
mp 974 6176 1028
+ 1789 654
= 6178 5870
imp 2721 6179
imp 974 6180
+ 1797 663
= 6182 988
imp 2728 6183
imp 974 6184
all 6185
+ 1806 673
= 6187 251
imp 2736 6188
imp 993 6189
all 6190
all 6191
spec 4483 475 4484
spec 6192 1 6193
spec 6186 468 6194
spec 6181 20 6195
mp 974 6196 1028
mp 2719 6197 2804
mp 6148 6177 6198
mp 6114 6146 6199
= 5736 6111
= 5729 0
= 6108 2302
imp 6202 6203
imp 2301 6204
= 5748 0
+ 54 5748
= 6207 11
imp 6206 6208
imp 2306 6209
all 6210
spec 2317 5736 2318
spec 6211 1674 6212
spec 6205 6111 6213
mp 1865 6214 2007
+ 853 1456
+ 852 1455
= 6217 6110
+ 863 1462
= 6219 6115
+ 867 1466
= 6221 6118
imp 6220 6222
imp 974 6223
+ 878 1472
= 6225 8
+ 882 1476
= 6227 988
imp 6226 6228
imp 974 6229
all 6230
+ 894 1483
= 6232 8
+ 898 1487
= 6234 251
imp 6233 6235
imp 993 6236
all 6237
all 6238
spec 5596 1455 5597
spec 6239 1 6240
spec 6231 6110 6241
spec 6224 0 6242
mp 974 6243 1028
+ 851 846
= 6245 476
+ 862 858
= 6247 495
+ 931 1516
= 6249 6151
imp 6248 6250
imp 974 6251
+ 877 873
= 6253 8
+ 939 1524
= 6255 988
imp 6254 6256
imp 974 6257
all 6258
+ 893 889
= 6260 8
+ 948 1533
= 6262 251
imp 6261 6263
imp 993 6264
all 6265
all 6266
spec 5625 846 5626
spec 6267 1 6268
spec 6259 476 6269
spec 6252 8 6270
mp 974 6271 1028
+ 850 845
= 6273 475
+ 861 857
= 6275 494
+ 978 977
= 6277 654
imp 6276 6278
imp 974 6279
+ 876 872
= 6281 8
+ 986 985
= 6283 988
imp 6282 6284
imp 974 6285
all 6286
+ 892 888
= 6288 8
+ 997 996
= 6290 251
imp 6289 6291
imp 993 6292
all 6293
all 6294
+ 3178 565
= 6296 251
imp 3177 6297
imp 993 6298
all 6299
all 6300
all 6301
spec 1021 850 1022
spec 6302 845 6303
spec 6295 1 6304
spec 6287 475 6305
spec 6280 20 6306
mp 974 6307 1028
+ 1035 1034
= 6309 724
imp 3195 6310
imp 651 6311
+ 1043 1042
= 6313 530
imp 3201 6314
imp 651 6315
all 6316
+ 1052 1051
= 6318 251
imp 3208 6319
imp 670 6320
all 6321
all 6322
+ 3217 684
= 6324 251
imp 3216 6325
imp 670 6326
all 6327
all 6328
all 6329
spec 700 849 712
spec 6330 482 6331
spec 6323 54 6332
spec 6317 474 6333
spec 6312 96 6334
mp 651 6335 718
mp 3193 6336 3257
mp 6274 6308 6337
mp 6246 6272 6338
mp 6218 6244 6339
= 5729 5635
imp 1667 6341
imp 5634 6342
= 412 0
= 5748 11
imp 6344 6345
imp 1879 6346
all 6347
spec 5649 310 5650
spec 6348 853 6349
spec 6343 1456 6350
mp 1108 6351 2121
mp 1643 6352 2009
subst 6202 6216 6111 6340 6353
mp 6201 6215 6354
subst 6109 6112 5793 6200 6355
spec 231 5736 301
subst 6106 6107 5793 6356 6357
mp 6082 6105 6358
mp 2600 6359 3995
subst 5790 5959 5793 6081 6360
subst 5790 5793 5781 5958 6361
mp 5787 5788 6362
intro 6363
mp 5747 5785 6364
= 368 241
imp 6366 83
all 6367
imp 6368 83
= 4875 240
imp 6370 83
all 6371
imp 6372 83
= 5756 5676
imp 6374 83
all 6375
imp 6376 83
imp 4886 6377
imp 6373 6378
= 4882 432
imp 6380 83
all 6381
imp 6382 83
= 5701 5688
imp 6384 83
all 6385
imp 6386 83
imp 92 6387
imp 6383 6388
all 6389
s 432
+ 6391 0
= 6392 96
imp 6393 83
all 6394
imp 6395 83
+ 6391 20
+ 6397 0
= 6398 119
imp 6399 83
all 6400
imp 6401 83
imp 92 6402
imp 6396 6403
all 6404
all 6405
spec 128 360 301
spec 6406 111 6407
spec 6390 367 6408
spec 6379 310 6409
mp 6369 6410 301
mp 5726 6411 301
mp 5743 6365 6412
mp 5735 5737 6413
intro 6414
mp 5727 5728 6415
mp 309 301 6416
mp 312 5722 6417
intro 6418
imp 334 83
imp 329 6420
mp 334 301 301
intro 6422
intro 6423
mp 6421 301 6424
intro 6425
dne 6426
mp 334 6419 6427
intro 6428
mp 329 301 301
intro 6430
intro 6431
mp 6421 301 6432
intro 6433
dne 6434
mp 329 6429 6435
intro 6436
imp 320 83
imp 313 6438
mp 320 301 301
intro 6440
intro 6441
mp 6439 301 6442
intro 6443
dne 6444
mp 320 6437 6445
intro 6446
mp 313 301 301
intro 6448
intro 6449
mp 6439 301 6450
intro 6451
dne 6452
mp 313 6447 6453
intro 6454
mp 276 301 6455
= 314 8
imp 6457 83
all 6458
imp 6459 83
imp 269 2307
imp 6460 6461
spec 173 96 301
spec 6462 1 6463
= 230 111
imp 6465 83
all 6466
imp 6467 83
imp 6468 83
= 230 8
imp 6470 83
all 6471
imp 6472 83
imp 6473 83
= 11 1
imp 6475 83
all 6476
imp 6477 83
imp 6474 6478
spec 218 1 301
spec 6479 96 6480
+ 2336 241
+ 6482 311
+ 6483 111
s 6484
+ 6485 0
= 6486 6484
imp 6487 83
all 6488
imp 6489 83
+ 2020 111
+ 6491 327
+ 6492 96
spec 143 6493 301
+ 8 96
+ 6495 394
+ 6496 241
+ 6497 54
+ 6498 0
= 6499 6484
imp 6500 83
all 6501
imp 6502 83
= 6486 6498
imp 6504 83
all 6505
imp 6506 83
+ 1905 240
+ 6508 394
+ 6509 241
s 6510
+ 6511 0
+ 20 111
+ 6513 413
+ 6514 240
+ 6515 54
= 6512 6516
imp 6517 83
all 6518
imp 6519 83
+ 6516 0
= 6521 8
imp 6522 83
all 6523
imp 6524 83
= 6512 8
imp 6526 83
all 6527
imp 6528 83
imp 6525 6529
imp 6520 6530
+ 2072 432
+ 6532 413
+ 6533 240
s 6534
+ 6535 0
= 6536 20
imp 6537 83
all 6538
imp 6539 83
= 6536 8
imp 6541 83
all 6542
imp 6543 83
imp 92 6544
imp 6540 6545
all 6546
+ 45 311
+ 6548 111
+ 6549 54
s 6493
spec 109 6551 301
spec 6547 6550 6552
spec 6531 6493 6553
+ 6551 1
= 6555 6550
spec 6505 1 301
+ 6485 1
= 6558 0
= 0 6498
= 6498 0
+ 2632 1674
+ 2631 1673
= 6563 470
+ 2637 1682
= 6565 506
+ 2640 1686
= 6567 511
imp 6566 6568
imp 491 6569
+ 2646 1695
= 6571 8
+ 2649 1699
= 6573 530
imp 6572 6574
imp 491 6575
all 6576
+ 2656 1709
= 6578 8
+ 2659 1713
= 6580 251
imp 6579 6581
imp 535 6582
all 6583
all 6584
+ 515 559
+ 492 6586
+ 6587 96
= 6588 8
+ 55 6587
+ 6590 565
= 6591 251
imp 6589 6592
imp 535 6593
all 6594
all 6595
all 6596
spec 581 2631 594
spec 6597 1673 6598
spec 6585 54 6599
spec 6577 470 6600
spec 6570 0 6601
mp 491 6602 600
+ 2630 1672
= 6604 469
+ 2636 1681
= 6606 505
+ 2683 1744
= 6608 609
imp 6607 6609
imp 491 6610
+ 2645 1694
= 6612 8
+ 2690 1752
= 6614 530
imp 6613 6615
imp 491 6616
all 6617
+ 2655 1708
= 6619 8
+ 2698 1761
= 6621 251
imp 6620 6622
imp 535 6623
all 6624
all 6625
+ 6586 96
= 6627 8
+ 55 6586
+ 6629 565
= 6630 251
imp 6628 6631
imp 535 6632
all 6633
all 6634
all 6635
spec 581 2630 594
spec 6636 1672 6637
spec 6626 54 6638
spec 6618 469 6639
spec 6611 8 6640
mp 491 6641 600
+ 2722 1789
= 6643 657
imp 653 6644
imp 491 6645
+ 2729 1797
= 6647 530
imp 662 6648
imp 491 6649
all 6650
+ 2737 1806
= 6652 251
imp 672 6653
imp 535 6654
all 6655
all 6656
+ 55 559
+ 6658 565
= 6659 251
imp 682 6660
imp 535 6661
all 6662
all 6663
all 6664
spec 581 475 594
spec 6665 483 6666
spec 6657 54 6667
spec 6651 468 6668
spec 6646 20 6669
mp 491 6670 600
mp 649 6671 810
mp 6605 6642 6672
mp 6564 6603 6673
= 6549 2632
+ 462 2637
= 6497 6676
+ 6676 0
= 6498 6678
imp 1869 6679
imp 6677 6680
= 6515 8
= 6516 11
imp 1869 6683
imp 6682 6684
all 6685
+ 96 241
+ 6687 830
+ 6688 432
= 6689 8
+ 6689 20
= 6691 11
imp 221 6692
imp 6690 6693
all 6694
all 6695
spec 228 6549 301
spec 6696 54 6697
spec 6686 2632 6698
spec 6681 1674 6699
= 6497 0
+ 463 845
+ 462 6702
+ 55 6703
+ 6704 853
+ 6703 852
= 6706 2631
+ 464 857
+ 463 6708
+ 6709 863
= 6710 2637
+ 55 6709
+ 6712 867
= 6713 2640
imp 6711 6714
imp 491 6715
+ 465 872
+ 464 6717
+ 6718 878
= 6719 8
+ 55 6718
+ 6721 882
= 6722 530
imp 6720 6723
imp 491 6724
all 6725
+ 492 888
+ 465 6727
+ 6728 894
= 6729 8
+ 55 6728
+ 6731 898
= 6732 251
imp 6730 6733
imp 535 6734
all 6735
all 6736
+ 515 907
+ 492 6738
+ 6739 96
= 6740 8
+ 55 6739
+ 6742 565
= 6743 251
imp 6741 6744
imp 535 6745
all 6746
all 6747
all 6748
spec 581 6703 594
spec 6749 852 6750
spec 6737 54 6751
spec 6726 2631 6752
spec 6716 0 6753
mp 491 6754 600
+ 6702 851
= 6756 2630
+ 6708 862
= 6758 2636
+ 55 6708
+ 6760 931
= 6761 2683
imp 6759 6762
imp 491 6763
+ 6717 877
= 6765 8
+ 55 6717
+ 6767 939
= 6768 530
imp 6766 6769
imp 491 6770
all 6771
+ 6727 893
= 6773 8
+ 55 6727
+ 6775 948
= 6776 251
imp 6774 6777
imp 535 6778
all 6779
all 6780
+ 6738 96
= 6782 8
+ 55 6738
+ 6784 565
= 6785 251
imp 6783 6786
imp 535 6787
all 6788
all 6789
all 6790
spec 581 6702 594
spec 6791 851 6792
spec 6781 54 6793
spec 6772 2630 6794
spec 6764 8 6795
mp 491 6796 600
+ 55 857
+ 6798 978
= 6799 2722
imp 976 6800
imp 491 6801
+ 55 872
+ 6803 986
= 6804 530
imp 984 6805
imp 491 6806
all 6807
+ 55 888
+ 6809 997
= 6810 251
imp 995 6811
imp 535 6812
all 6813
all 6814
+ 55 907
+ 6816 565
= 6817 251
imp 1005 6818
imp 535 6819
all 6820
all 6821
all 6822
spec 581 845 594
spec 6823 850 6824
spec 6815 54 6825
spec 6808 475 6826
spec 6802 20 6827
mp 491 6828 600
mp 972 6829 1104
mp 6757 6797 6830
mp 6707 6755 6831
= 6548 6704
+ 462 6709
= 6496 6834
+ 6834 0
= 6497 6836
imp 1112 6837
imp 6835 6838
= 6514 8
= 6515 11
imp 1118 6841
imp 6840 6842
all 6843
= 6688 8
+ 6688 20
= 6846 11
imp 221 6847
imp 6845 6848
all 6849
all 6850
spec 228 6548 301
spec 6851 111 6852
spec 6844 6704 6853
spec 6839 853 6854
= 6496 0
+ 55 2128
+ 6857 1140
+ 2128 847
= 6859 6703
+ 2134 859
= 6861 6709
+ 55 2134
+ 6863 1151
= 6864 6712
imp 6862 6865
imp 491 6866
+ 2143 874
= 6868 8
+ 55 2143
+ 6870 1163
= 6871 530
imp 6869 6872
imp 491 6873
all 6874
+ 2153 890
= 6876 8
+ 55 2153
+ 6878 1176
= 6879 251
imp 6877 6880
imp 535 6881
all 6882
all 6883
+ 55 3646
+ 6885 565
= 6886 251
imp 3648 6887
imp 535 6888
all 6889
all 6890
all 6891
spec 581 2128 594
spec 6892 847 6893
spec 6884 54 6894
spec 6875 6703 6895
spec 6867 0 6896
mp 491 6897 600
+ 2127 846
= 6899 6702
+ 2133 858
= 6901 6708
+ 2186 930
= 6903 6760
imp 6902 6904
imp 651 6905
+ 2142 873
= 6907 8
+ 2193 938
= 6909 530
imp 6908 6910
imp 651 6911
all 6912
+ 2152 889
= 6914 8
+ 2201 947
= 6916 251
imp 6915 6917
imp 670 6918
all 6919
all 6920
+ 3688 684
= 6922 251
imp 3687 6923
imp 670 6924
all 6925
all 6926
all 6927
spec 700 2127 712
spec 6928 846 6929
spec 6921 54 6930
spec 6913 6702 6931
spec 6906 8 6932
mp 651 6933 718
+ 2228 977
= 6935 6798
imp 1248 6936
imp 491 6937
+ 2235 985
= 6939 530
imp 1255 6940
imp 491 6941
all 6942
+ 2243 996
= 6944 251
imp 1263 6945
imp 535 6946
all 6947
all 6948
spec 3732 845 3733
spec 6949 54 6950
spec 6943 845 6951
spec 6938 20 6952
mp 491 6953 600
mp 1246 6954 1359
mp 6900 6934 6955
mp 6860 6898 6956
= 45 6857
+ 462 2134
= 6495 6959
+ 6959 0
= 6496 6961
imp 1367 6962
imp 6960 6963
= 6513 8
= 6514 11
imp 1372 6966
imp 6965 6967
all 6968
= 6687 8
+ 6687 20
= 6971 11
imp 221 6972
imp 6970 6973
all 6974
all 6975
spec 228 45 301
spec 6976 311 6977
spec 6969 6857 6978
spec 6964 1140 6979
= 6495 0
+ 1139 2129
+ 1138 2128
= 6983 2128
+ 1147 2134
= 6985 2134
+ 1150 2137
= 6987 6863
imp 6986 6988
imp 491 6989
+ 1159 2143
= 6991 8
+ 1162 2146
= 6993 530
imp 6992 6994
imp 491 6995
all 6996
+ 1172 2153
= 6998 8
+ 1175 2156
= 7000 251
imp 6999 7001
imp 535 7002
all 7003
all 7004
spec 1196 2128 1197
spec 7005 54 7006
spec 6997 2128 7007
spec 6990 0 7008
mp 491 7009 600
+ 1137 2127
= 7011 2127
+ 1146 2133
= 7013 2133
+ 1207 2186
= 7015 2186
imp 7014 7016
imp 974 7017
+ 1158 2142
= 7019 8
+ 1214 2193
= 7021 988
imp 7020 7022
imp 974 7023
all 7024
+ 1171 2152
= 7026 8
+ 1222 2201
= 7028 251
imp 7027 7029
imp 993 7030
all 7031
all 7032
spec 3858 2127 3859
spec 7033 1 7034
spec 7025 2127 7035
spec 7018 8 7036
mp 974 7037 1028
+ 1136 1136
= 7039 1136
+ 1145 1145
= 7041 1145
+ 1249 2228
= 7043 2228
imp 7042 7044
imp 651 7045
+ 1157 1157
= 7047 8
+ 1256 2235
= 7049 530
imp 7048 7050
imp 651 7051
all 7052
+ 1170 1170
= 7054 8
+ 1264 2243
= 7056 251
imp 7055 7057
imp 670 7058
all 7059
all 7060
+ 1273 684
= 7062 251
imp 1272 7063
imp 670 7064
all 7065
all 7066
all 7067
spec 700 1136 712
spec 7068 1136 7069
spec 7061 54 7070
spec 7053 1136 7071
spec 7046 20 7072
mp 651 7073 718
+ 1291 1291
= 7075 1291
imp 3896 7076
imp 974 7077
+ 1298 1298
= 7079 988
imp 3902 7080
imp 974 7081
all 7082
+ 1306 1306
= 7084 251
imp 3909 7085
imp 993 7086
all 7087
all 7088
spec 3423 1135 3424
spec 7089 1 7090
spec 7083 1135 7091
spec 7078 96 7092
mp 974 7093 1028
mp 3894 7094 3939
mp 7040 7074 7095
mp 7012 7038 7096
mp 6984 7010 7097
= 6495 1368
imp 1651 7099
imp 1366 7100
= 6513 11
imp 2307 7102
imp 40 7103
all 7104
spec 227 20 1377
spec 7105 1139 7106
spec 7101 2129 7107
mp 1364 7108 1453
mp 2299 7109 2372
subst 6981 6982 6857 7098 7110
mp 6958 6980 7111
mp 1363 7112 2048
subst 6856 6858 6704 6957 7113
mp 6833 6855 7114
mp 1108 7115 2121
subst 6701 6705 2632 6832 7116
mp 6675 6700 7117
= 490 0
+ 1674 2382
+ 1673 1138
= 7121 1673
+ 1682 1147
= 7123 1682
+ 1686 2388
= 7125 1686
imp 7124 7126
imp 974 7127
+ 1695 1159
= 7129 8
+ 1699 2400
= 7131 988
imp 7130 7132
imp 974 7133
all 7134
+ 1709 1172
= 7136 8
+ 1713 2413
= 7138 251
imp 7137 7139
imp 993 7140
all 7141
all 7142
spec 2175 1138 2176
spec 7143 1 7144
spec 7135 1673 7145
spec 7128 0 7146
mp 974 7147 1028
+ 1672 1137
= 7149 1672
+ 1681 1146
= 7151 1681
+ 1744 1207
= 7153 1744
imp 7152 7154
imp 974 7155
+ 1694 1158
= 7157 8
+ 1752 1214
= 7159 988
imp 7158 7160
imp 974 7161
all 7162
+ 1708 1171
= 7164 8
+ 1761 1222
= 7166 251
imp 7165 7167
imp 993 7168
all 7169
all 7170
spec 2217 1137 2218
spec 7171 1 7172
spec 7163 1672 7173
spec 7156 8 7174
mp 974 7175 1028
+ 1789 1249
= 7177 1789
imp 2227 7178
imp 974 7179
+ 1797 1256
= 7181 988
imp 2234 7182
imp 974 7183
all 7184
+ 1806 1264
= 7186 251
imp 2242 7187
imp 993 7188
all 7189
all 7190
spec 4483 1136 4484
spec 7191 1 7192
spec 7185 483 7193
spec 7180 20 7194
mp 974 7195 1028
mp 2225 7196 2295
mp 7150 7176 7197
mp 7122 7148 7198
= 490 2302
imp 2604 7200
imp 2301 7201
= 490 11
imp 2604 7203
imp 2306 7204
all 7205
spec 2317 1 2318
spec 7206 1674 7207
spec 7202 2382 7208
mp 1865 7209 2007
mp 2600 7210 3995
subst 7119 7120 1674 7199 7211
spec 231 1 301
subst 1869 490 1674 7212 7213
mp 1865 7118 7214
subst 6561 6562 471 6674 7215
refl 6550
law 7217
subst 6560 6550 471 7216 7218
= 6551 471
= 6485 2602
= 6558 2605
imp 2604 7222
imp 7221 7223
= 6511 8
+ 6511 1
= 7226 11
imp 2604 7227
imp 7225 7228
all 7229
= 6535 8
+ 6535 20
= 7232 11
imp 221 7233
imp 7231 7234
all 7235
all 7236
spec 228 6551 301
spec 7237 1 7238
spec 7230 471 7239
spec 7224 2382 7240
= 6485 0
+ 54 6493
+ 54 6484
= 7244 0
= 6493 2632
= 6484 0
= 7244 2302
imp 7247 7248
imp 2301 7249
= 6510 0
+ 54 6510
= 7252 11
imp 7251 7253
imp 2306 7254
all 7255
spec 2317 6493 2318
spec 7256 1674 7257
spec 7250 2632 7258
mp 1865 7259 2007
= 6492 2826
= 6483 3031
= 6484 3033
imp 2307 7263
imp 7262 7264
= 6509 8
= 6510 11
imp 1112 7267
imp 7266 7268
all 7269
= 6533 8
+ 6533 20
= 7272 11
imp 221 7273
imp 7271 7274
all 7275
all 7276
spec 228 6492 301
spec 7277 96 7278
spec 7270 2826 7279
spec 7265 1671 7280
= 6483 0
= 6491 3056
= 6482 3264
= 6483 3267
imp 3266 7285
imp 7284 7286
= 6508 8
= 6509 11
imp 1367 7289
imp 7288 7290
all 7291
= 6532 8
+ 6532 20
= 7294 11
imp 221 7295
imp 7293 7296
all 7297
all 7298
spec 228 6491 301
spec 7299 327 7300
spec 7292 3056 7301
spec 7287 3057 7302
= 6482 0
= 2020 1458
= 2336 2011
= 6482 3463
imp 1112 7307
imp 7306 7308
= 1905 8
= 6508 11
imp 1118 7311
imp 7310 7312
all 7313
= 2072 8
+ 2072 20
= 7316 11
imp 221 7317
imp 7315 7318
all 7319
all 7320
spec 228 2020 301
spec 7321 111 7322
spec 7314 1458 7323
spec 7309 853 7324
= 2336 0
+ 1458 2382
+ 1457 1138
= 7328 1457
+ 1463 1147
= 7330 1463
+ 1467 2388
= 7332 1467
imp 7331 7333
imp 974 7334
+ 1473 1159
= 7336 8
+ 1477 2400
= 7338 988
imp 7337 7339
imp 974 7340
all 7341
+ 1484 1172
= 7343 8
+ 1488 2413
= 7345 251
imp 7344 7346
imp 993 7347
all 7348
all 7349
spec 3322 1138 3323
spec 7350 1 7351
spec 7342 1457 7352
spec 7335 0 7353
mp 974 7354 1028
+ 1137 1137
= 7356 1137
+ 1146 1146
= 7358 1146
+ 1517 1207
= 7360 1517
imp 7359 7361
imp 491 7362
+ 1158 1158
= 7364 8
+ 1525 1214
= 7366 530
imp 7365 7367
imp 491 7368
all 7369
+ 1171 1171
= 7371 8
+ 1534 1222
= 7373 251
imp 7372 7374
imp 535 7375
all 7376
all 7377
spec 3359 1137 3360
spec 7378 54 7379
spec 7370 1137 7380
spec 7363 8 7381
mp 491 7382 600
+ 1249 1249
= 7384 1249
imp 7042 7385
imp 974 7386
+ 1256 1256
= 7388 988
imp 7048 7389
imp 974 7390
all 7391
+ 1264 1264
= 7393 251
imp 7055 7394
imp 993 7395
all 7396
all 7397
spec 1280 1136 1281
spec 7398 1 7399
spec 7392 1136 7400
spec 7387 20 7401
mp 974 7402 1028
mp 7040 7403 7095
mp 7357 7383 7404
mp 7329 7355 7405
= 2336 3463
imp 2604 7407
imp 3462 7408
= 1905 11
imp 2604 7410
imp 220 7411
all 7412
spec 3476 1 3477
spec 7413 1458 7414
spec 7409 2382 7415
mp 1642 7416 2046
mp 2600 7417 3995
subst 7326 7327 1458 7406 7418
mp 7305 7325 7419
mp 1108 7420 2121
subst 7304 3288 3056 3461 7421
mp 7283 7303 7422
mp 3262 7423 3787
subst 7282 3058 2826 3261 7424
mp 7261 7281 7425
mp 1866 7426 1952
subst 7247 2827 2632 3028 7427
mp 7246 7260 7428
subst 7245 2633 471 2807 7429
spec 231 6493 301
subst 7242 7243 471 7430 7431
mp 7220 7241 7432
mp 2600 7433 3995
subst 6559 2383 471 2599 7434
subst 6559 471 6550 7219 7435
mp 6556 6557 7436
intro 7437
mp 6507 6554 7438
+ 6497 0
= 7440 6483
imp 7441 83
all 7442
imp 7443 83
+ 6515 0
= 7445 6509
imp 7446 83
all 7447
imp 7448 83
+ 6509 8
= 6521 7450
imp 7451 83
all 7452
imp 7453 83
imp 6473 7454
imp 7449 7455
+ 6689 0
= 7457 6533
imp 7458 83
all 7459
imp 7460 83
+ 6691 0
+ 6533 8
= 7462 7463
imp 7464 83
all 7465
imp 7466 83
imp 92 7467
imp 7461 7468
all 7469
+ 111 240
+ 7471 4044
+ 7472 556
+ 7473 0
= 7474 96
imp 7475 83
all 7476
imp 7477 83
+ 7473 20
+ 7479 0
= 7480 119
imp 7481 83
all 7482
imp 7483 83
imp 92 7484
imp 7478 7485
all 7486
all 7487
spec 128 6549 301
spec 7488 6492 7489
spec 7470 54 7490
spec 7456 96 7491
+ 6496 0
= 7493 6482
imp 7494 83
all 7495
imp 7496 83
+ 6514 0
= 7498 6508
imp 7499 83
all 7500
imp 7501 83
+ 6508 8
= 7445 7503
imp 7504 83
all 7505
imp 7506 83
imp 4084 7507
imp 7502 7508
+ 6688 0
= 7510 6532
imp 7511 83
all 7512
imp 7513 83
+ 6846 0
+ 6532 8
= 7515 7516
imp 7517 83
all 7518
imp 7519 83
imp 92 7520
imp 7514 7521
all 7522
+ 7472 0
= 7524 96
imp 7525 83
all 7526
imp 7527 83
+ 7472 20
+ 7529 0
= 7530 119
imp 7531 83
all 7532
imp 7533 83
imp 92 7534
imp 7528 7535
all 7536
all 7537
spec 128 6548 301
spec 7538 6491 7539
spec 7523 111 7540
spec 7509 327 7541
+ 6495 0
= 7543 2336
imp 7544 83
all 7545
imp 7546 83
+ 6513 0
= 7548 1905
imp 7549 83
all 7550
imp 7551 83
+ 1905 8
= 7498 7553
imp 7554 83
all 7555
imp 7556 83
imp 4134 7557
imp 7552 7558
+ 6687 0
= 7560 2072
imp 7561 83
all 7562
imp 7563 83
+ 6971 0
+ 2072 8
= 7565 7566
imp 7567 83
all 7568
imp 7569 83
imp 92 7570
imp 7564 7571
all 7572
+ 7471 0
= 7574 96
imp 7575 83
all 7576
imp 7577 83
+ 7471 20
+ 7579 0
= 7580 119
imp 7581 83
all 7582
imp 7583 83
imp 92 7584
imp 7578 7585
all 7586
all 7587
spec 128 45 301
spec 7588 2020 7589
spec 7573 311 7590
spec 7559 111 7591
= 112 8
imp 7593 83
all 7594
imp 7595 83
= 7548 119
imp 7597 83
all 7598
imp 7599 83
imp 7596 7600
imp 178 7601
spec 4153 20 4155
spec 7602 1 7603
mp 158 7604 4164
mp 280 7605 301
mp 7547 7592 7606
mp 4129 7607 4169
mp 7497 7542 7608
mp 4069 7609 4180
mp 7444 7492 7610
mp 6468 7611 301
mp 6503 7439 7612
mp 6490 6494 7613
intro 7614
mp 6469 6481 7615
mp 294 6464 7616
= 368 1
imp 7618 83
all 7619
imp 7620 83
imp 7621 83
= 4875 8
imp 7623 83
all 7624
imp 7625 83
imp 7626 83
imp 7627 269
spec 218 96 301
spec 7628 1 7629
= 230 1
imp 7631 83
all 7632
imp 7633 83
spec 143 1 301
= 230 367
imp 7636 83
all 7637
imp 7638 83
= 230 4874
imp 7640 83
all 7641
imp 7642 83
imp 7626 6473
imp 7643 7644
= 230 20
imp 7646 83
all 7647
imp 7648 83
imp 92 6473
imp 7649 7650
all 7651
spec 109 54 301
spec 7652 360 7653
spec 7645 1 7654
= 785 360
spec 7637 96 301
= 0 367
refl 360
law 7659
subst 7658 360 1456 5952 7660
mp 1865 5947 7214
mp 1866 7662 1952
subst 5937 4397 1456 4513 7663
subst 5937 1456 360 7661 7664
mp 7656 7657 7665
intro 7666
mp 7639 7655 7667
mp 7621 7668 301
mp 7634 7635 7669
intro 7670
mp 7622 7630 7671
mp 289 7617 7672
intro 7673
mp 328 7674 5720
intro 7675
mp 312 7676 6417
intro 7677
mp 334 7678 6427
intro 7679
mp 329 7680 6435
intro 7681
mp 320 7682 6445
intro 7683
mp 313 7684 6453
intro 7685
mp 282 6456 7686
intro 7687
mp 285 303 7688
intro 7689
imp 6421 83
= 305 240
imp 7692 83
all 7693
imp 7694 83
imp 7695 322
= 4080 304
imp 7697 83
all 7698
imp 7699 83
imp 7700 145
imp 7701 83
imp 7696 7702
imp 7703 83
imp 7704 4891
= 28 432
imp 7706 83
all 7707
imp 7708 83
imp 7709 4888
+ 432 0
= 7711 20
imp 7712 83
all 7713
imp 7714 83
imp 7715 145
imp 7716 83
imp 7710 7717
imp 7718 83
= 11 432
imp 7720 83
all 7721
imp 7722 83
imp 7719 7723
all 7724
spec 190 111 301
spec 7725 326 7726
spec 7705 0 7727
mp 7691 7728 301
mp 269 7690 7729
intro 7730
imp 6439 83
+ 412 0
= 7733 240
imp 7734 83
all 7735
imp 7736 83
imp 7737 306
= 4080 412
imp 7739 83
all 7740
imp 7741 83
imp 7742 145
imp 7743 83
imp 7738 7744
imp 7745 83
imp 7746 4891
spec 7725 310 7726
spec 7747 8 7748
mp 7732 7749 301
mp 265 7731 7750
intro 7751
intro 7752
intro 7753
intro 7754
intro 7755
gen 7756
gen 7757
gen 7758
gen 7759
gen 7760
intro 7761
* 432 8
+ 7763 241
* 240 8
+ 7765 111
+ 7764 7766
= 7767 0
* 242 0
+ 7769 244
+ 432 240
* 7771 8
+ 241 111
+ 7772 7773
= 7774 0
+ 70 244
* 96 8
+ 7777 7773
+ 7777 0
= 7778 7779
refl 7776
law 7781
subst 7780 244 8 301 7782
+ 64 7773
= 7774 7784
refl 7770
law 7786
subst 7785 242 20 301 7787
subst 7775 7776 251 7783 7788
* 0 241
* 0 240
+ 96 111
+ 7791 7792
+ 7790 7793
= 0 7774
+ 7790 7791
+ 7796 7792
* 8 240
* 8 432
+ 7798 7799
+ 7800 0
+ 7799 0
+ 7798 7802
= 7801 7803
* 20 432
+ 7805 8
+ 7806 0
+ 7805 11
= 7807 7808
all 7809
spec 26 7790 301
spec 7810 7791 7811
spec 7804 7792 7812
+ 7796 244
+ 7800 7773
= 7815 7801
+ 0 241
= 314 7817
spec 18 111 301
spec 7818 96 7819
refl 7814
law 7821
subst 7816 244 7792 7820 7822
+ 0 7773
= 7774 7824
= 7772 0
+ 241 240
* 7827 0
+ 240 432
* 7829 8
= 7830 0
+ 248 246
+ 7765 7763
= 7833 0
+ 7790 246
+ 7798 7763
+ 7798 0
= 7836 7837
* 432 0
* 0 432
= 7839 7840
spec 66 240 301
spec 7841 0 7842
refl 7835
law 7844
subst 7838 246 7791 7843 7845
+ 0 7763
= 7833 7847
= 246 7791
spec 66 241 301
spec 7849 0 7850
refl 7832
law 7852
subst 7848 248 7790 7851 7853
subst 7834 7835 7796 7846 7854
* 7829 0
+ 246 7839
= 7856 7857
* 5688 0
+ 7839 59
= 7859 7860
all 7861
spec 80 241 301
spec 7862 240 7863
spec 7858 0 7864
subst 7831 7832 7796 7855 7865
= 7772 64
+ 0 432
= 7711 7868
spec 18 240 301
spec 7869 241 7870
refl 7769
law 7872
subst 7867 242 7827 7871 7873
subst 7826 7828 7796 7866 7874
subst 7825 7769 7796 7875 7787
subst 7775 7814 7797 7823 7876
subst 7775 7797 7794 7813 7877
subst 7795 7770 7794 7878 7787
+ 7791 111
+ 7790 96
+ 7880 7881
+ 7799 241
+ 7798 111
+ 7883 7884
= 7885 0
+ 7790 7792
+ 7791 7887
+ 7799 7837
= 7889 7803
* 20 556
+ 7891 11
+ 7891 0
+ 8 7893
= 7892 7894
all 7895
spec 37 7791 301
spec 7896 7790 7897
spec 7890 7792 7898
+ 111 7881
+ 7791 7900
+ 241 7884
+ 7799 7902
= 7903 7802
= 7902 0
+ 7790 244
+ 7798 7773
= 7907 7837
refl 7906
law 7909
subst 7908 244 7792 7820 7910
+ 241 7837
+ 7798 314
= 7912 7913
+ 240 11
+ 8 4080
= 7915 7916
all 7917
spec 37 111 301
spec 7918 7790 7919
spec 7914 96 7920
subst 7905 7906 7887 7911 7921
refl 7901
law 7923
subst 7904 7900 7887 7922 7924
+ 7883 0
+ 7799 314
= 7926 7927
+ 7891 8
+ 7929 0
= 7930 7892
all 7931
spec 26 7791 301
spec 7932 111 7933
spec 7928 7881 7934
subst 7886 7901 7888 7925 7935
subst 7886 7888 7794 7899 7936
+ 7880 249
+ 7883 7766
= 7939 7926
+ 0 111
= 7766 7941
refl 249
law 7943
subst 7942 248 7790 7851 7944
refl 7938
law 7946
subst 7940 249 7881 7945 7947
+ 0 7766
= 7767 7949
= 7764 7817
refl 247
law 7952
subst 7951 246 7791 7843 7953
refl 250
law 7955
subst 7950 247 7880 7954 7956
subst 7768 7938 7882 7948 7957
subst 7768 7882 7794 7937 7958
subst 7768 7794 7770 7879 7959
subst 7768 7770 251 7789 7960
intro 7961
intro 7962
gen 7963
gen 7964
gen 7965
gen 7966
gen 7967
gen 7968
gen 7969
mp 261 7762 7970
intro 7971
+ 480 8
= 0 7973
= 7973 0
spec 6 0 301
= 7973 16
refl 234
law 7978
subst 7977 233 1 1425 7979
subst 7975 5 0 7976 7980
subst 7974 234 0 7981 7979
subst 221 0 234 7982 301
intro 7983
gen 7984
gen 7985
gen 7986
mp 239 7972 7987
intro 7988
= 9 0
+ 0 54
spec 18 0 301
spec 17 54 7992
+ 8 54
= 0 7994
= 7994 0
s 2
s 2020
= 7998 147
refl 7997
law 8000
subst 7999 2 0 1384 8001
addS 0 1
law 8003
subst 7996 7997 147 8002 8004
refl 7991
law 8006
subst 7995 7991 147 8005 8007
subst 7990 7991 230 7993 8008
gen 8009
mp 232 7989 8010
intro 8011
= 244 0
+ 8 20
+ 20 96
= 8015 28
refl 8014
law 8017
subst 8016 20 0 301 8018
+ 0 96
= 244 8020
refl 222
law 8022
subst 8021 96 8 301 8023
subst 8013 8014 11 8019 8024
intro 8025
intro 8026
gen 8027
gen 8028
gen 8029
gen 8030
mp 229 8012 8031
intro 8032
imp 158 83
spec 214 0 301
spec 213 8 8035
mp 8034 8036 301
mp 166 301 8037
intro 8038
dne 8039
intro 8040
gen 8041
gen 8042
mp 219 8033 8043
intro 8044
imp 205 83
spec 169 0 301
spec 168 8 8047
imp 105 83
imp 8049 187
spec 160 8 301
spec 8050 0 8051
mp 154 8052 301
mp 158 8048 8053
refl 0
law 8055
subst 205 0 8 301 8056
mp 88 4849 8057
mp 92 301 8058
intro 8059
mp 8046 8054 8060
intro 8061
gen 8062
gen 8063
mp 215 8045 8064
intro 8065
mp 196 301 301
intro 8067
intro 8068
mp 203 301 8069
intro 8070
dne 8071
spec 86 8 301
mp 195 8072 8073
= 0 2014
refl 5
law 8076
subst 8075 5 0 7976 8077
subst 88 5 8 8074 8078
intro 8079
gen 8080
gen 8081
mp 208 8066 8082
intro 8083
imp 101 83
= 16 20
spec 185 8 301
= 8014 0
mp 179 301 301
intro 8089
intro 8090
mp 182 301 8091
intro 8092
dne 8093
imp 7596 83
imp 8095 377
spec 160 20 301
spec 8096 8 8097
mp 8085 8098 301
mp 178 8094 8099
spec 17 8 7992
subst 8088 11 20 8100 8101
mp 8086 8087 8102
intro 8103
mp 187 301 8104
intro 8105
mp 180 301 301
intro 8107
intro 8108
mp 182 301 8109
intro 8110
dne 8111
mp 101 8112 301
subst 205 0 1 8113 8056
spec 86 20 301
subst 377 1 0 8114 8115
mp 187 301 8116
intro 8117
mp 8085 8106 8118
intro 8119
dne 8120
intro 8121
gen 8122
gen 8123
gen 8124
mp 191 8084 8125
intro 8126
= 131 20
imp 8128 83
all 8129
imp 8130 83
spec 143 8 301
= 361 20
imp 8133 83
all 8134
imp 8135 83
= 361 8
imp 8137 83
all 8138
imp 8139 83
imp 92 8140
imp 8136 8141
= 368 20
imp 8143 83
all 8144
imp 8145 83
imp 92 372
imp 8146 8147
all 8148
spec 109 9 301
spec 8149 0 8150
spec 8142 8 8151
imp 221 83
imp 8153 8140
imp 105 8154
spec 169 8 301
spec 8155 0 8156
mp 92 8157 301
mp 162 8158 301
mp 166 8152 8159
mp 158 8160 301
mp 8131 8132 8161
intro 8162
dne 8163
intro 8164
intro 8165
gen 8166
gen 8167
mp 174 8127 8168
intro 8169
spec 152 0 301
mp 146 8171 301
= 368 96
imp 8173 83
all 8174
imp 8175 83
spec 8174 0 301
+ 367 8
= 8178 0
= 0 117
refl 119
law 8181
subst 8180 119 20 301 8182
refl 20
law 8184
subst 299 20 119 8183 8185
= 8178 112
subst 4160 8 147 301 4162
+ 54 8020
+ 96 147
+ 111 9
= 0 8191
= 8191 0
+ 96 230
+ 54 8
+ 111 8195
= 8196 0
+ 54 97
+ 54 4146
= 8199 230
= 112 7941
spec 18 96 301
spec 8201 0 8202
refl 8198
law 8204
subst 8200 97 8020 8203 8205
+ 111 230
+ 54 112
= 8207 8208
+ 241 11
+ 8 314
= 8210 8211
all 8212
spec 37 96 301
spec 8213 54 8214
spec 8209 0 8215
subst 8197 8198 8189 8206 8216
= 8191 112
refl 8190
law 8219
subst 8218 147 230 8009 8220
subst 8193 8194 8189 8217 8221
subst 8192 8190 8189 8222 8220
+ 785 0
+ 2308 8
= 8225 0
+ 2308 0
= 8227 8208
+ 8195 0
+ 54 11
= 8229 8230
all 8231
spec 26 54 301
spec 8232 96 8233
spec 8228 0 8234
subst 8226 8198 8189 8206 8235
= 8178 16
spec 8201 54 8202
= 0 304
s 1905
s 2072
= 8241 147
refl 8240
law 8243
subst 8242 1905 96 1907 8244
addS 96 1
law 8246
subst 1667 8240 360 8245 8247
refl 310
law 8249
subst 8239 310 360 8248 8250
subst 824 310 785 8238 8251
refl 361
law 8253
subst 8237 360 785 8252 8254
subst 8179 8224 8189 8236 8255
subst 8179 8189 8190 8223 8256
subst 8187 147 8 8188 8257
subst 8179 119 20 8186 8258
mp 8133 8177 8259
intro 8260
mp 8176 301 8261
intro 8262
gen 8263
mp 150 8172 8264
intro 8265
dne 8266
mp 8136 301 8267
intro 8268
= 96 97
subst 205 0 1 301 8056
= 0 1905
refl 2336
law 8273
subst 8272 2336 20 2338 8274
subst 8270 1 0 8271 8275
subst 1651 28 8 301 8276
mp 40 301 8277
intro 8278
dne 8279
mp 8136 301 8280
intro 8281
mp 146 8269 8282
intro 8283
dne 8284
mp 8136 301 8285
intro 8286
gen 8287
mp 91 301 8288
intro 8289
dne 8290
intro 8291
intro 8292
gen 8293
gen 8294
mp 170 8170 8295
intro 8296
= 11 130
imp 8298 83
all 8299
imp 8300 83
imp 216 8301
all 8302
imp 160 8303
all 8304
imp 86 83
imp 8306 6478
all 8307
ind 160
spec 86 0 301
mp 86 301 8310
intro 8311
dne 8312
intro 8313
gen 8314
mp 8308 8309 8315
= 28 360
imp 8317 83
all 8318
imp 8319 83
= 11 367
imp 8321 83
all 8322
imp 8323 83
spec 137 0 301
spec 136 20 8325
spec 8096 0 301
= 368 9
imp 8328 83
all 8329
imp 8330 83
imp 7596 8331
spec 137 20 301
spec 8332 0 8333
mp 105 8334 301
subst 372 147 8 8188 8335
mp 8136 301 8336
intro 8337
mp 8049 8327 8338
mp 187 8326 8339
subst 8324 147 8 8188 8340
mp 8320 301 8341
intro 8342
gen 8343
mp 150 8172 8344
intro 8345
dne 8346
mp 8301 301 8347
intro 8348
= 11 360
imp 8350 83
all 8351
imp 8352 83
spec 86 9 301
subst 8353 1 0 8271 8354
mp 8301 301 8355
intro 8356
mp 146 8349 8357
intro 8358
dne 8359
intro 8360
gen 8361
intro 8362
gen 8363
mp 8305 8316 8364
mp 161 8297 8365
intro 8366
= 147 1
imp 8368 83
= 9 147
imp 8370 83
all 8371
imp 8372 83
imp 8369 8373
imp 152 8374
all 8375
imp 3984 83
= 1 147
imp 8378 83
all 8379
imp 8380 83
imp 8377 8381
ind 152
mp 3984 301 3990
intro 8384
dne 8385
intro 8386
mp 8382 8383 8387
= 147 147
spec 8371 0 301
refl 147
law 8391
mp 8389 8390 8392
intro 8393
intro 8394
intro 8395
gen 8396
mp 8376 8388 8397
mp 153 8367 8398
intro 8399
nz 0
law 8401
+ 8 147
= 8403 2020
+ 0 9
= 8405 2
= 9 1
imp 8406 8407
+ 0 130
= 8409 16
= 130 8
imp 8410 8411
all 8412
spec 49 147 301
spec 8413 1 8414
spec 8408 8 8415
+ 20 9
= 8417 0
+ 130 8
= 8419 0
= 0 2336
refl 2020
law 8422
subst 8421 2020 8 2022 8423
subst 8420 8 2020 8424 301
+ 54 16
= 0 8419
+ 2125 8
= 8428 0
+ 54 21
= 8430 230
= 28 45
spec 18 8 301
spec 8432 0 8433
refl 8230
law 8435
subst 8431 11 16 8434 8436
+ 2125 0
+ 54 28
= 8438 8439
spec 8232 8 8233
spec 8440 0 8441
subst 8429 8230 8426 8437 8442
= 8419 16
= 130 0
spec 8432 54 8433
= 0 326
= 326 0
s 2336
= 8449 147
refl 7998
law 8451
subst 8450 2020 8 2022 8452
addS 8 1
law 8454
subst 8448 7998 9 8453 8455
refl 7994
law 8457
subst 8447 7994 9 8456 8458
subst 8445 7994 8195 8446 8459
refl 10
law 8461
subst 8444 9 8195 8460 8462
subst 8420 8229 8426 8443 8463
subst 8427 10 8426 8464 8462
+ 8 230
+ 20 8195
= 8467 0
+ 20 230
= 8469 8439
+ 96 11
+ 8 97
= 8471 8472
all 8473
spec 37 8 301
spec 8474 54 8475
spec 8470 0 8476
subst 8468 8230 8426 8437 8477
= 8417 28
refl 8403
law 8480
subst 8479 147 230 8009 8481
subst 8418 8466 8426 8478 8482
subst 8418 8426 10 8465 8483
subst 8418 10 2020 8425 8484
mp 8404 8416 8485
mp 8368 8402 8486
mp 83 301 8487
intro 8488
gen 8489
mp 141 301 8490
intro 8491
dne 8492
intro 8493
gen 8494
mp 144 8400 8495
intro 8496
= 361 130
imp 8498 83
all 8499
imp 8500 83
spec 8499 0 301
+ 360 8
= 8503 147
= 0 119
refl 28
law 8506
subst 8505 28 8 301 8507
subst 4160 8 28 8508 4162
= 8503 0
+ 54 45
s 28
s 119
= 0 8513
= 8513 0
+ 45 54
+ 6495 54
= 8517 0
+ 0 2125
= 8466 8230
spec 37 0 301
spec 36 54 8521
spec 8520 20 8522
+ 0 326
+ 8 310
= 8525 11
= 97 8020
spec 18 20 301
spec 8527 54 8528
refl 8524
law 8530
subst 8526 326 2125 8529 8531
= 7543 8472
spec 26 0 301
spec 25 20 8534
spec 8533 54 8535
subst 8518 8524 8519 8532 8536
subst 8518 8519 8511 8523 8537
s 45
= 0 8517
+ 45 1
s 8541
+ 6495 1
s 8543
= 8544 147
add0 45
law 8546
refl 8542
law 8548
subst 8545 8541 45 8547 8549
addS 45 1
law 8551
subst 8518 8542 8539 8550 8552
refl 8516
law 8554
subst 8540 8516 8539 8553 8555
= 8513 147
spec 8527 0 8528
refl 8512
law 8559
subst 8557 28 45 8558 8560
subst 8515 8539 8516 8556 8561
subst 8515 8516 8511 8538 8562
subst 8514 8512 8511 8563 8560
+ 785 8
= 8565 0
+ 54 119
= 8567 230
refl 8439
law 8569
subst 8568 28 45 8558 8570
= 8224 8198
spec 8232 20 8233
spec 8572 0 8573
subst 8566 8439 8511 8571 8574
= 8503 16
= 0 310
= 8240 147
refl 8449
law 8579
subst 8578 2336 20 2338 8580
addS 20 1
law 8582
subst 3620 8449 130 8581 8583
refl 326
law 8585
subst 8577 326 130 8584 8586
subst 818 326 2125 8529 8587
refl 131
law 8589
subst 8576 130 2125 8588 8590
subst 8510 8438 8511 8575 8591
subst 8510 8511 8512 8564 8592
subst 8504 28 8 8509 8593
mp 132 8502 8594
intro 8595
mp 8501 301 8596
intro 8597
gen 8598
mp 91 301 8599
intro 8600
dne 8601
intro 8602
gen 8603
gen 8604
mp 138 8497 8605
intro 8606
+ 241 96
+ 8608 0
= 8609 117
imp 8610 83
all 8611
imp 8612 83
+ 240 111
+ 8614 0
= 8615 8608
imp 8616 83
all 8617
imp 8618 83
+ 8608 11
= 8620 117
spec 8617 11 301
+ 8614 21
= 8623 8020
+ 241 8
= 0 241
= 0 1880
refl 8625
law 8628
subst 8627 8625 111 301 8629
refl 111
law 8631
subst 8626 111 8625 8630 8632
+ 1880 0
= 8623 8634
= 0 4146
refl 97
law 8637
subst 8636 97 20 301 8638
subst 299 20 97 8639 8185
= 8623 0
+ 8 6687
+ 0 8642
+ 8625 97
+ 1880 4146
= 0 8645
= 8645 0
+ 8 241
+ 8648 8020
+ 20 240
+ 8650 390
= 8651 0
+ 0 6687
+ 8 8653
spec 8474 0 8475
spec 35 6687 8655
+ 241 8020
+ 8 8657
+ 240 390
+ 20 8659
= 8660 28
= 8659 0
+ 0 8608
+ 8 8614
= 8664 11
+ 0 240
= 4080 8666
spec 18 241 301
spec 8667 96 8668
refl 8663
law 8670
subst 8665 8608 6687 8669 8671
+ 432 11
+ 8 7711
= 8673 8674
all 8675
spec 37 241 301
spec 8676 0 8677
spec 7917 96 8678
subst 8662 8663 8653 8672 8679
refl 8658
law 8681
subst 8661 8657 8653 8680 8682
+ 8650 0
+ 20 4080
= 8684 8685
+ 119 0
= 8687 8471
all 8688
spec 26 8 301
spec 8689 241 8690
spec 8686 8020 8691
subst 8652 8658 8654 8683 8692
subst 8652 8654 8643 8656 8693
+ 8648 97
+ 8650 4146
= 8696 8684
refl 8695
law 8698
subst 8697 97 8020 8203 8699
+ 0 4146
= 8645 8701
spec 8667 8 8668
refl 8644
law 8704
subst 8702 8625 8648 8703 8705
subst 8647 8695 8649 8700 8706
subst 8647 8649 8643 8694 8707
subst 8646 8644 8643 8708 8705
+ 6687 16
+ 7471 8014
= 8711 0
+ 0 8648
+ 96 8713
+ 8 8650
+ 111 8715
= 8716 0
+ 96 8648
+ 0 8718
+ 111 8650
+ 8 8720
= 8721 11
+ 111 28
+ 20 112
= 8723 8724
spec 8213 8 8214
spec 8725 241 8726
refl 8719
law 8728
subst 8722 8718 8642 8727 8729
+ 111 11
+ 8 112
= 8731 8732
spec 8213 0 8214
spec 8733 8648 8734
subst 8717 8719 8643 8730 8735
+ 241 16
+ 96 8737
+ 240 8014
+ 111 8739
= 8740 112
= 8739 0
+ 0 8625
+ 8 1880
= 8744 11
refl 8743
law 8746
subst 8745 8625 8648 8703 8747
spec 7917 8 8678
subst 8742 8743 8713 8748 8749
refl 8738
law 8751
subst 8741 8737 8713 8750 8752
+ 111 4080
= 7574 8754
+ 8625 0
= 8756 8210
all 8757
spec 26 96 301
spec 8758 241 8759
spec 8755 16 8760
subst 8712 8738 8714 8753 8761
subst 8712 8714 8643 8736 8762
+ 6687 11
+ 7471 21
= 8765 7574
refl 8764
law 8767
subst 8766 11 16 8434 8768
+ 0 21
= 8623 8770
refl 8620
law 8772
subst 8771 8608 6687 8669 8773
subst 8641 8764 8710 8769 8774
subst 8641 8710 8643 8763 8775
subst 8641 8643 8644 8709 8776
subst 8635 97 20 8640 8777
subst 8624 8625 111 8633 8778
mp 8621 8622 8779
intro 8780
mp 8619 301 8781
intro 8782
gen 8783
mp 100 301 8784
intro 8785
dne 8786
mp 8613 301 8787
intro 8788
gen 8789
mp 115 301 8790
intro 8791
dne 8792
intro 8793
intro 8794
gen 8795
gen 8796
gen 8797
gen 8798
mp 129 8607 8799
intro 8800
= 112 20
imp 8802 83
all 8803
imp 8804 83
= 8731 20
spec 4831 11 301
+ 241 21
= 8808 0
= 8808 16
= 0 111
= 0 3772
refl 4146
law 8813
subst 8812 4146 96 301 8814
refl 96
law 8816
subst 8811 96 4146 8815 8817
+ 0 390
+ 4146 0
+ 3772 8
= 0 8821
= 8821 0
+ 390 0
+ 381 8
= 8825 0
+ 8 7941
spec 35 111 8655
+ 20 8625
= 8829 28
spec 7818 0 7819
refl 8732
law 8832
subst 8830 112 7941 8831 8833
+ 20 314
= 4766 8835
spec 8689 111 8690
spec 8836 0 8837
subst 8826 8732 8827 8834 8838
subst 8826 8827 8819 8828 8839
= 8821 16
spec 7818 8 7819
refl 8820
law 8843
subst 8841 4146 390 8842 8844
subst 8823 8824 8819 8840 8845
subst 8822 8820 8819 8846 8844
+ 111 16
+ 241 8014
= 8849 0
+ 8 3772
= 8851 11
refl 8701
law 8853
subst 8852 4146 390 8842 8854
spec 7918 0 7919
spec 8212 8 8856
subst 8850 8701 8819 8855 8857
= 8808 314
refl 8731
law 8860
subst 8859 11 16 8434 8861
subst 8809 8848 8819 8858 8862
subst 8809 8819 8820 8847 8863
subst 8810 4146 96 8818 8864
subst 8809 97 20 8640 8865
mp 8806 8807 8866
intro 8867
mp 4833 301 8868
intro 8869
gen 8870
mp 100 301 8871
intro 8872
dne 8873
mp 8805 301 8874
intro 8875
gen 8876
mp 100 301 8877
intro 8878
dne 8879
intro 8880
intro 8881
gen 8882
gen 8883
gen 8884
mp 110 8801 8885
intro 8886
= 2020 0
spec 90 1 301
subst 7326 8 0 301 2022
mp 8888 8889 8890
intro 8891
intro 8892
gen 8893
gen 8894
mp 95 8887 8895
intro 8896
spec 84 0 301
mp 6 8898 7976
intro 8899
gen 8900
mp 87 8897 8901
intro 8902
* 222 8
= 8904 0
* 0 21
* 8 222
= 8907 0
* 0 20
+ 8909 64
* 8 96
* 8 20
+ 8911 8912
= 8913 0
+ 70 64
+ 7777 8912
= 8916 7779
spec 66 0 301
spec 65 8 8918
refl 8915
law 8920
subst 8917 64 59 8919 8921
+ 0 8912
= 8913 8923
spec 65 20 8918
refl 8910
law 8926
subst 8924 8909 70 8925 8927
subst 8914 8915 77 8922 8928
* 8 97
+ 8911 59
= 8930 8931
spec 74 0 301
spec 73 20 8933
spec 8932 8 8934
subst 8908 8910 77 8929 8935
* 222 0
* 0 222
= 8937 8938
spec 66 21 301
spec 8939 0 8940
subst 8905 8906 77 8936 8941
gen 8942
gen 8943
gen 8944
mp 81 8903 8945
intro 8946
* 20 8403
* 20 147
+ 69 8949
= 8948 8950
imp 72 8951
all 8952
* 8 2
* 8 1
+ 59 8955
= 8954 8956
ind 72
* 20 2020
= 8959 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8963 8964
* 20 1
= 0 8966
mul0 8
law 8968
refl 8955
law 8970
subst 8967 8955 1 8969 8971
refl 8962
law 8973
subst 8965 1 8955 8972 8974
= 0 8963
add0 59
law 8977
subst 8976 8962 59 8978 8974
subst 8961 8962 8956 8975 8979
= 8959 70
refl 8954
law 8982
subst 8981 2 0 1384 8983
subst 8960 59 8956 8980 8984
mp 8957 8958 8985
* 96 8417
= 8987 0
* 20 12
s 21
* 96 8990
= 8991 0
+ 68 20
* 96 21
+ 8994 96
= 8995 0
+ 71 20
* 96 20
+ 8998 7777
+ 8999 96
= 9000 0
+ 70 20
+ 69 9002
+ 7777 96
+ 8998 9004
+ 8998 0
= 9005 9006
* 96 9
= 0 9008
mulS 20 0
law 9010
refl 8949
law 9012
subst 9009 8949 9002 9011 9013
refl 9003
law 9015
subst 9007 9002 8949 9014 9016
+ 8999 0
+ 8998 7779
= 9018 9019
* 111 96
+ 9021 8
+ 9022 0
+ 9021 11
= 9023 9024
all 9025
spec 26 69 301
spec 9026 70 9027
spec 9020 20 9028
subst 9001 9003 8950 9017 9029
= 8995 8020
refl 8993
law 9032
subst 9031 68 71 301 9033
subst 8996 8997 8950 9030 9034
mulS 20 11
law 9036
subst 8992 8993 8950 9035 9037
* 96 0
= 8987 9039
addS 8 0
law 9041
refl 8948
law 9043
subst 9040 8403 12 9042 9044
subst 8988 8989 8950 9038 9045
intro 9046
gen 9047
mp 8953 8986 9048
gen 9049
gen 9050
mp 75 8947 9051
intro 9052
* 8 147
* 147 8
= 9054 9055
imp 65 9056
all 9057
* 0 1
= 9059 51
ind 65
= 8955 0
= 0 479
refl 51
law 9064
subst 9063 51 1 1946 9065
mul0 0
law 9067
subst 9062 1 51 9066 9068
mp 9060 9061 9069
* 20 9
= 9071 0
+ 59 8
+ 69 20
= 9074 0
+ 64 8
* 9 20
= 0 9077
spec 62 0 301
spec 61 8 9079
refl 9055
law 9081
subst 9078 9055 9076 9080 9082
= 9074 45
refl 9073
law 9085
subst 9084 59 64 301 9086
subst 9075 9076 9055 9083 9087
mulS 8 0
law 9089
subst 9072 9073 9055 9088 9090
intro 9091
gen 9092
mp 9058 9070 9093
gen 9094
mp 67 9053 9095
intro 9096
* 9 147
+ 9054 147
= 9098 9099
imp 61 9100
all 9101
* 147 1
+ 9059 1
= 9103 9104
ind 61
* 9 1
= 9107 0
+ 8955 1
= 0 9109
add0 9059
law 9111
refl 9104
law 9113
subst 9110 9104 9059 9112 9114
= 0 8955
refl 9059
law 9117
subst 9116 9059 1 9068 9118
subst 2604 9059 9104 9115 9119
mul0 147
law 9121
subst 9108 1 9104 9120 9122
mp 9105 9106 9123
* 130 9
= 9125 0
+ 58 9
* 130 8
+ 9128 130
= 9129 0
+ 60 9
+ 69 8
+ 9132 130
= 9133 0
+ 60 8
s 9135
+ 9132 20
s 9137
= 9138 0
+ 9073 0
s 9140
+ 9074 8
s 9142
= 9143 0
+ 9073 147
+ 9074 9
= 9146 8405
= 0 9071
refl 9054
law 9149
subst 9148 9054 9073 9090 9150
refl 9145
law 9152
subst 9147 9073 9054 9151 9153
= 0 9146
addS 9073 0
law 9156
subst 9155 9145 9141 9157 9153
subst 9144 9145 9099 9154 9158
= 9138 147
+ 9132 0
+ 8964 8
= 9161 9162
+ 8998 8
+ 9164 0
+ 9006 8
= 9165 9166
all 9167
spec 32 59 301
spec 9168 0 9169
spec 9163 8 9170
refl 9136
law 9172
subst 9160 9135 9140 9171 9173
subst 9139 9141 9099 9159 9174
addS 60 8
law 9176
subst 9134 9136 9099 9175 9177
= 9129 8409
refl 9127
law 9180
subst 9179 58 60 301 9181
subst 9130 9131 9099 9178 9182
mulS 9 0
law 9184
subst 9126 9127 9099 9183 9185
intro 9186
gen 9187
mp 9102 9124 9188
gen 9189
mp 63 9097 9190
intro 9191
* 54 147
= 9193 147
imp 56 9194
all 9195
* 54 1
= 9197 1
ind 56
mul0 54
law 9200
mp 9198 9199 9201
* 54 9
= 9203 0
+ 462 54
= 9205 0
s 1075
+ 462 1
s 9208
= 9209 0
s 55
s 462
= 9212 147
refl 9211
law 9214
subst 9213 55 0 301 9215
= 9209 147
add0 55
law 9218
refl 9207
law 9220
subst 9217 1075 55 9219 9221
subst 9210 9211 147 9216 9222
addS 55 1
law 9224
subst 9206 9207 147 9223 9225
mulS 54 0
law 9227
subst 9204 768 147 9226 9228
intro 9229
gen 9230
mp 9196 9202 9231
mp 57 9192 9232
intro 9233
* 1 147
= 9235 1
imp 52 9236
all 9237
* 1 1
= 9239 1
ind 52
mul0 1
law 9242
mp 9240 9241 9243
* 1 9
= 9245 0
+ 479 1
= 9247 0
add0 51
law 9249
subst 9248 51 1 301 9250
mulS 1 0
law 9252
subst 9246 1329 1 9251 9253
intro 9254
gen 9255
mp 9238 9244 9256
mp 53 9234 9257
intro 9258
= 97 28
= 96 20
imp 9260 9261
= 112 11
imp 9263 3471
all 9264
spec 43 20 301
spec 9265 8 9266
spec 9262 0 9267
= 119 0
subst 6981 16 11 8101 301
subst 9269 45 11 9270 8558
mp 39 9268 9271
intro 9272
gen 9273
gen 9274
gen 9275
mp 50 9259 9276
intro 9277
+ 20 147
= 9279 8403
imp 9280 40
imp 41 9281
all 9282
= 2020 2
imp 9284 88
ind 41
subst 7326 2 0 1384 301
subst 221 2020 0 9287 8424
intro 9288
mp 9285 9286 9289
= 8512 12
inj 28 11
law 9292
+ 96 9
= 9294 0
subst 9295 8403 12 9042 301
= 0 9294
addS 20 0
law 9298
refl 9279
law 9300
subst 9297 9279 8512 9299 9301
subst 8515 9279 12 9296 9302
mp 9291 9293 9303
mp 39 301 9304
intro 9305
intro 9306
gen 9307
mp 9283 9290 9308
gen 9309
gen 9310
mp 44 9278 9311
intro 9312
+ 96 21
= 9314 0
+ 222 8
= 9316 0
+ 8014 0
+ 8015 0
+ 20 97
= 9319 9320
spec 8689 20 8690
spec 9321 0 9322
= 9316 16
spec 8527 8 8528
refl 22
law 9326
subst 9324 21 8014 9325 9327
subst 9317 9318 34 9323 9328
= 0 9316
+ 96 28
= 4145 9331
= 8820 8731
all 9333
spec 26 20 301
spec 9334 8 9335
spec 9332 0 9336
subst 9330 22 23 9337 9327
subst 9315 22 34 9329 9338
gen 9339
gen 9340
gen 9341
mp 38 9313 9342
intro 9343
+ 20 16
+ 119 20
= 0 9346
spec 9334 0 9335
spec 8688 8 9348
refl 29
law 9350
subst 9347 29 9345 9349 9351
= 9314 97
refl 23
law 9354
subst 9353 11 16 8434 9355
subst 9315 9345 29 9352 9356
subst 9317 23 29 9357 9337
gen 9358
gen 9359
gen 9360
mp 33 9344 9361
intro 9362
+ 21 147
+ 20 8403
= 9364 9365
imp 24 9366
all 9367
+ 11 1
+ 8 2
= 9369 9370
ind 24
+ 21 1
= 9373 0
= 21 28
= 0 2020
refl 2
law 9377
subst 9376 2 0 1384 9378
refl 11
law 9380
subst 9375 0 2 9379 9381
add0 11
law 9383
subst 9374 11 9370 9382 9384
mp 9371 9372 9385
+ 222 9
= 9387 0
s 22
s 9316
= 9390 0
s 23
s 9314
= 9393 0
+ 20 12
+ 96 8990
= 9396 97
= 0 8417
subst 9398 8403 12 9042 8481
refl 9395
law 9400
subst 9397 12 8403 9399 9401
= 0 9396
addS 20 11
law 9404
subst 9403 9395 9392 9405 9401
subst 9394 9395 9365 9402 9406
= 9390 147
refl 9389
law 9409
subst 9408 22 23 301 9410
subst 9391 9392 9365 9407 9411
addS 21 0
law 9413
subst 9388 9389 9365 9412 9414
intro 9415
gen 9416
mp 9368 9386 9417
gen 9418
gen 9419
mp 27 9363 9420
intro 9421
+ 147 8
= 8403 9423
imp 17 9424
all 9425
= 2 5
ind 17
subst 8888 0 5 8078 1384
mp 9427 9428 9429
= 8990 0
s 16
+ 9 20
= 0 9433
spec 14 0 301
spec 13 8 9435
refl 9423
law 9437
subst 9434 9423 9432 9436 9438
= 8990 147
refl 12
law 9441
subst 9440 11 16 301 9442
subst 9431 9432 9423 9439 9443
subst 8418 12 9423 9444 9042
intro 9445
gen 9446
mp 9426 9430 9447
gen 9448
mp 19 9422 9449
intro 9450
+ 9 147
s 8403
= 9452 9453
imp 13 9454
all 9455
+ 147 1
= 9457 7997
ind 13
+ 9 1
= 9460 0
subst 8370 0 2 9379 8392
add0 147
law 9463
subst 9461 147 7997 9462 9464
mp 9458 9459 9465
+ 130 9
= 9467 0
s 10
s 8419
= 9470 0
s 12
s 8990
= 9473 147
refl 9472
law 9475
subst 9474 12 8403 9399 9476
= 9470 147
refl 9469
law 9479
subst 9478 10 12 301 9480
subst 9471 9472 9453 9477 9481
addS 9 0
law 9483
subst 9468 9469 9453 9482 9484
intro 9485
gen 9486
mp 9456 9466 9487
gen 9488
mp 15 9451 9489
intro 9490
+ 1 147
= 9492 147
imp 6 9493
all 9494
ind 6
mp 974 9496 1390
+ 1 9
= 9498 0
s 5
s 2014
= 9501 147
refl 9500
law 9503
subst 9502 5 0 301 9504
addS 1 0
law 9506
subst 9499 9500 147 9505 9507
intro 9508
gen 9509
mp 9495 9497 9510
mp 7 9491 9511
intro 9512
gen 1384
mp 4 9513 9514"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → ((n3 = n4) → (n1 = n2))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((n3 = n4) → (n1 = n2))))))))))) :=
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
