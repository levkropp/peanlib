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
  peanis_table% "z
s 0
+ 0 1
v n0
+ 2 3
v n2
+ 5 1
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n1
+ 12 1
= 4 13
imp 11 14
+ 6 3
= 16 2
imp 17 8
all 18
imp 19 8
= 3 0
imp 20 21
imp 22 8
imp 15 23
imp 24 8
= 3 12
imp 25 26
all 27
all 28"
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
= 10 20
imp 192 83
all 193
imp 194 83
imp 154 195
all 196
all 197
imp 166 83
imp 199 158
all 200
all 201
= 96 8
= 20 0
+ 96 20
= 205 11
imp 204 206
imp 203 207
all 208
all 209
all 210
all 211
+ 54 0
= 147 213
all 214
* 1 20
+ 216 0
= 8 217
imp 88 218
all 219
all 220
all 221
v n6
v n5
+ 223 224
= 225 20
+ 111 96
= 227 8
* 223 0
+ 229 111
* 224 0
+ 231 96
+ 230 232
+ 70 8
= 233 234
imp 228 235
imp 226 236
all 237
all 238
all 239
all 240
all 241
all 242
all 243
+ 20 54
= 11 245
imp 246 83
all 247
imp 248 83
+ 1 54
+ 250 0
= 251 245
imp 252 83
all 253
imp 254 83
+ 8 54
= 251 256
imp 255 257
+ 245 0
= 259 250
imp 260 83
all 261
imp 262 83
imp 263 145
hyp
spec 173 0 265
spec 172 8 266
s 96
+ 268 0
= 269 8
imp 270 83
all 271
imp 272 83
imp 273 83
imp 274 187
spec 201 8 265
spec 275 0 276
+ 245 8
s 278
+ 279 0
= 280 278
imp 281 83
all 282
imp 283 83
+ 256 0
spec 143 285 265
+ 250 8
+ 287 130
+ 288 0
= 289 278
imp 290 83
all 291
imp 292 83
= 280 288
imp 294 83
all 295
imp 296 83
+ 96 54
+ 298 20
s 299
+ 300 0
+ 250 20
+ 302 268
= 301 303
imp 304 83
all 305
imp 306 83
+ 303 0
= 308 8
imp 309 83
all 310
imp 311 83
= 301 8
imp 313 83
all 314
imp 315 83
imp 312 316
imp 307 317
+ 111 54
+ 319 96
s 320
+ 321 0
= 322 20
imp 323 83
all 324
imp 325 83
= 322 8
imp 327 83
all 328
imp 329 83
imp 92 330
imp 326 331
all 332
+ 251 9
s 285
spec 109 335 265
spec 333 334 336
spec 318 285 337
+ 335 1
= 339 334
spec 295 1 265
+ 279 1
= 342 0
* 54 8
s 54
+ 344 345
+ 55 346
= 0 288
= 288 0
* 1 8
+ 350 54
+ 55 351
+ 344 54
+ 51 353
+ 352 354
+ 351 353
= 356 346
+ 54 1
= 358 54
+ 216 54
* 54 20
+ 361 54
+ 360 362
+ 361 345
= 363 364
+ 55 360
+ 51 362
+ 366 367
+ 55 364
= 368 369
imp 365 370
imp 359 371
* 1 96
+ 373 54
* 54 96
+ 375 54
+ 374 376
= 377 8
+ 55 374
+ 51 376
+ 379 380
+ 55 8
= 381 382
imp 378 383
imp 359 384
all 385
= 358 20
* 1 111
+ 388 54
* 54 111
+ 390 54
+ 389 391
= 392 8
+ 55 389
+ 51 391
+ 394 395
= 396 234
imp 393 397
imp 387 398
all 399
all 400
* 1 224
+ 402 54
+ 403 96
= 404 8
+ 55 403
+ 51 96
+ 406 407
= 408 234
imp 405 409
imp 387 410
all 411
all 412
all 413
+ 55 111
+ 415 407
= 416 234
imp 228 417
imp 387 418
all 419
all 420
all 421
all 422
+ 54 224
= 424 20
+ 415 232
= 426 234
imp 228 427
imp 425 428
all 429
all 430
all 431
all 432
all 433
spec 243 54 265
spec 434 1 435
spec 423 351 436
spec 414 353 437
spec 401 54 438
spec 386 346 439
spec 372 0 440
spec 3 54 265
mp 359 441 442
+ 54 54
= 444 345
= 250 54
+ 51 54
+ 55 54
+ 447 448
+ 55 345
= 449 450
imp 445 451
imp 446 452
= 444 8
= 449 382
imp 454 455
imp 446 456
all 457
= 250 20
= 449 234
imp 454 460
imp 459 461
all 462
all 463
+ 54 96
= 465 8
+ 55 96
+ 447 467
= 468 234
imp 466 469
imp 459 470
all 471
all 472
all 473
+ 51 111
+ 475 467
= 476 234
imp 228 477
imp 459 478
all 479
all 480
all 481
all 482
+ 1 224
= 484 20
+ 475 232
= 486 234
imp 228 487
imp 485 488
all 489
all 490
all 491
all 492
all 493
spec 243 1 265
spec 494 54 495
spec 483 54 496
spec 474 54 497
spec 464 54 498
spec 458 345 499
spec 453 8 500
spec 6 54 265
mp 446 501 502
= 444 0
s 358
= 505 147
refl 505
law 507
subst 506 358 54 442 508
addS 54 1
law 510
subst 504 505 345 509 511
mp 445 503 512
mp 357 443 513
= 9 354
= 251 352
+ 344 360
= 287 517
= 130 0
+ 517 0
= 288 520
imp 519 521
imp 518 522
= 302 8
= 268 0
= 303 11
imp 525 526
imp 524 527
all 528
+ 250 96
= 530 8
+ 530 20
= 532 11
imp 204 533
imp 531 534
all 535
all 536
spec 211 251 265
spec 537 9 538
spec 529 352 539
spec 523 354 540
= 287 0
+ 51 351
+ 350 1
+ 55 544
+ 543 545
+ 351 544
= 547 351
+ 216 1
+ 360 549
= 550 360
+ 51 360
+ 55 549
+ 552 553
= 554 366
imp 551 555
imp 446 556
+ 373 1
+ 374 558
= 559 8
+ 51 374
+ 55 558
+ 561 562
= 563 382
imp 560 564
imp 446 565
all 566
+ 388 1
+ 389 568
= 569 8
+ 51 389
+ 55 568
+ 571 572
= 573 234
imp 570 574
imp 459 575
all 576
all 577
+ 51 403
+ 579 467
= 580 234
imp 405 581
imp 459 582
all 583
all 584
all 585
spec 483 351 496
spec 586 544 587
spec 578 54 588
spec 567 351 589
spec 557 0 590
mp 446 591 502
+ 1 1
= 593 1
+ 51 1
+ 447 595
= 596 447
imp 359 597
imp 594 598
= 358 8
+ 51 8
= 596 601
imp 600 602
imp 594 603
all 604
= 593 20
= 596 234
imp 600 607
imp 606 608
all 609
all 610
+ 447 407
= 612 234
imp 466 613
imp 606 614
all 615
all 616
all 617
+ 475 407
= 619 234
imp 228 620
imp 606 621
all 622
all 623
all 624
all 625
spec 494 1 495
spec 626 54 627
spec 618 1 628
spec 611 1 629
spec 605 54 630
spec 599 8 631
spec 3 1 265
mp 594 632 633
mp 359 634 442
mp 548 592 635
= 0 545
= 250 543
+ 350 360
= 250 639
+ 639 0
= 287 641
imp 88 642
imp 640 643
= 250 8
= 302 11
imp 204 646
imp 645 647
all 648
all 649
spec 211 250 265
spec 650 0 651
spec 649 543 652
spec 644 545 653
= 250 0
+ 51 544
+ 656 543
+ 544 351
= 658 351
+ 549 360
= 660 360
+ 51 549
+ 662 552
= 663 552
imp 661 664
imp 594 665
+ 558 374
= 667 8
+ 51 558
+ 669 561
= 670 601
imp 668 671
imp 594 672
all 673
+ 568 389
= 675 8
+ 51 568
+ 677 571
= 678 234
imp 676 679
imp 606 680
all 681
all 682
+ 402 1
+ 684 96
= 685 8
+ 51 684
+ 687 407
= 688 234
imp 686 689
imp 606 690
all 691
all 692
all 693
spec 626 544 627
spec 694 351 695
spec 683 1 696
spec 674 351 697
spec 666 0 698
mp 594 699 633
+ 595 447
= 701 447
imp 446 702
imp 594 703
= 701 601
imp 645 705
imp 594 706
all 707
= 701 234
imp 645 709
imp 606 710
all 711
all 712
+ 1 96
= 714 8
+ 595 407
= 716 234
imp 715 717
imp 606 718
all 719
all 720
all 721
spec 626 1 627
spec 722 54 723
spec 713 1 724
spec 708 54 725
spec 704 8 726
mp 594 727 633
mp 446 728 502
mp 659 700 729
= 54 543
= 1 656
+ 350 549
= 1 733
= 54 0
+ 733 0
= 250 736
imp 735 737
imp 734 738
= 1 8
= 250 11
imp 735 741
imp 740 742
all 743
+ 1 20
= 745 11
imp 204 746
imp 740 747
all 748
all 749
spec 211 1 265
spec 750 54 751
spec 744 656 752
spec 739 543 753
= 1 544
= 1 0
+ 350 0
= 1 757
imp 756 758
spec 221 0 265
spec 220 1 760
spec 759 544 761
= 1 1
= 1 217
imp 756 764
+ 373 0
= 8 766
imp 88 767
all 768
spec 221 8 265
spec 769 1 770
spec 765 1 771
refl 1
law 773
mp 763 772 774
mp 755 762 775
mp 732 754 776
= 54 351
= 54 757
imp 735 779
spec 220 54 760
spec 780 351 781
= 54 54
= 54 217
imp 735 784
spec 769 54 770
spec 785 54 786
refl 54
law 788
mp 783 787 789
mp 778 782 790
mp 731 777 791
subst 655 657 543 730 792
mp 638 654 793
+ 344 549
= 0 795
= 795 0
add0 0
law 798
+ 0 544
+ 8 549
= 801 11
= 549 0
add0 1
law 804
= 549 2
spec 52 8 265
refl 544
law 808
subst 806 350 1 807 809
subst 803 593 1 805 810
refl 800
law 812
subst 802 544 1 811 813
+ 0 549
= 795 815
spec 56 0 265
refl 545
law 818
subst 816 55 0 817 819
subst 797 800 2 814 820
subst 797 2 0 799 821
subst 796 545 0 822 819
mp 637 794 823
subst 542 546 352 636 824
mp 516 541 825
+ 54 8
+ 54 20
= 828 0
+ 344 1
+ 51 830
+ 543 831
+ 351 830
= 833 353
+ 361 1
+ 360 835
= 836 362
+ 51 835
+ 552 838
= 839 367
imp 837 840
imp 594 841
+ 375 1
+ 374 843
= 844 8
+ 51 843
+ 561 846
= 847 601
imp 845 848
imp 594 849
all 850
+ 390 1
+ 389 852
= 853 8
+ 51 852
+ 571 855
= 856 234
imp 854 857
imp 606 858
all 859
all 860
+ 579 407
= 862 234
imp 405 863
imp 606 864
all 865
all 866
all 867
spec 626 351 627
spec 868 830 869
spec 861 1 870
spec 851 353 871
spec 842 0 872
mp 594 873 633
+ 55 1
+ 447 875
= 876 448
imp 359 877
imp 446 878
= 876 382
imp 600 880
imp 446 881
all 882
= 876 234
imp 600 884
imp 459 885
all 886
all 887
spec 474 1 497
spec 888 54 889
spec 883 54 890
spec 879 8 891
mp 446 892 502
mp 359 893 442
mp 834 874 894
= 8 831
= 54 639
= 828 641
imp 204 898
imp 897 899
= 54 8
= 96 0
= 465 11
imp 902 903
imp 901 904
all 905
= 828 11
imp 204 907
imp 901 908
all 909
all 910
spec 211 54 265
spec 911 8 912
spec 906 543 913
spec 900 831 914
mp 731 915 791
+ 350 835
= 0 917
= 917 0
+ 1 8
spec 6 8 265
+ 1 830
+ 1 835
= 923 5
= 835 0
+ 8 1
add0 8
law 927
= 835 2
spec 56 8 265
refl 830
law 931
subst 929 344 8 930 932
subst 925 926 8 928 933
refl 922
law 935
subst 924 830 8 934 936
+ 0 835
= 917 938
spec 52 0 265
refl 831
law 941
subst 939 51 1 940 942
subst 919 922 920 937 943
subst 919 920 8 921 944
subst 918 831 8 945 942
mp 896 916 946
subst 829 832 354 895 947
spec 214 8 265
subst 519 827 354 948 949
mp 515 826 950
subst 349 355 347 514 951
refl 334
law 953
subst 348 334 347 952 954
+ 347 656
+ 346 544
= 957 346
+ 364 549
= 959 364
+ 369 662
= 961 369
imp 960 962
imp 359 963
+ 375 345
+ 965 558
= 966 8
+ 55 965
+ 968 669
= 969 382
imp 967 970
imp 359 971
all 972
+ 390 345
+ 974 568
= 975 8
+ 55 974
+ 977 677
= 978 234
imp 976 979
imp 387 980
all 981
all 982
* 54 224
+ 984 345
+ 985 96
= 986 8
+ 55 985
+ 988 407
= 989 234
imp 987 990
imp 387 991
all 992
all 993
all 994
spec 423 346 436
spec 995 544 996
spec 983 54 997
spec 973 346 998
spec 964 0 999
mp 359 1000 442
+ 345 1
= 1002 345
+ 450 595
= 1004 450
imp 1003 1005
imp 359 1006
= 1002 8
= 1004 382
imp 1008 1009
imp 359 1010
all 1011
= 1004 234
imp 1008 1013
imp 387 1014
all 1015
all 1016
+ 345 96
= 1018 8
+ 450 407
= 1020 234
imp 1019 1021
imp 387 1022
all 1023
all 1024
all 1025
spec 423 345 436
spec 1026 1 1027
spec 1017 54 1028
spec 1012 345 1029
spec 1007 8 1030
mp 359 1031 442
spec 3 345 265
mp 1003 1032 1033
mp 958 1001 1034
= 335 347
+ 344 364
= 279 1037
+ 1037 0
= 342 1039
imp 756 1040
imp 1038 1041
= 300 8
+ 300 1
= 1044 11
imp 756 1045
imp 1043 1046
all 1047
= 321 8
+ 321 20
= 1050 11
imp 204 1051
imp 1049 1052
all 1053
all 1054
spec 211 335 265
spec 1055 1 1056
spec 1048 347 1057
spec 1042 656 1058
= 279 0
+ 54 285
+ 54 278
= 1062 0
+ 55 353
+ 543 1064
+ 55 362
+ 552 1066
= 1067 369
imp 365 1068
imp 446 1069
+ 55 376
+ 561 1071
= 1072 382
imp 378 1073
imp 446 1074
all 1075
+ 55 391
+ 571 1077
= 1078 234
imp 393 1079
imp 459 1080
all 1081
all 1082
spec 586 353 587
spec 1083 54 1084
spec 1076 346 1085
spec 1070 0 1086
mp 446 1087 502
mp 357 1088 513
= 285 1064
= 278 0
= 1062 641
imp 1091 1092
imp 897 1093
= 299 0
+ 54 299
= 1096 11
imp 1095 1097
imp 901 1098
all 1099
spec 911 285 912
spec 1100 543 1101
spec 1094 1064 1102
mp 731 1103 791
+ 354 545
+ 353 544
= 1106 353
+ 362 549
= 1108 362
+ 367 553
= 1110 1066
imp 1109 1111
imp 446 1112
+ 376 558
= 1114 8
+ 380 562
= 1116 382
imp 1115 1117
imp 446 1118
all 1119
+ 391 568
= 1121 8
+ 395 572
= 1123 234
imp 1122 1124
imp 459 1125
all 1126
all 1127
+ 984 54
+ 1129 96
= 1130 8
+ 51 1129
+ 1132 467
= 1133 234
imp 1131 1134
imp 459 1135
all 1136
all 1137
all 1138
spec 483 353 496
spec 1139 544 1140
spec 1128 54 1141
spec 1120 353 1142
spec 1113 0 1143
mp 446 1144 502
+ 448 595
= 1146 448
imp 359 1147
imp 359 1148
= 1146 382
imp 600 1150
imp 359 1151
all 1152
= 1146 234
imp 600 1154
imp 387 1155
all 1156
all 1157
+ 448 407
= 1159 234
imp 466 1160
imp 387 1161
all 1162
all 1163
all 1164
spec 423 54 436
spec 1165 1 1166
spec 1158 54 1167
spec 1153 54 1168
spec 1149 8 1169
mp 359 1170 442
mp 359 1171 442
mp 1107 1145 1172
= 256 354
+ 350 362
= 245 1175
+ 1175 0
= 278 1177
imp 88 1178
imp 1176 1179
= 298 8
= 299 11
imp 204 1182
imp 1181 1183
all 1184
= 319 8
+ 319 20
= 1187 11
imp 204 1188
imp 1186 1189
all 1190
all 1191
spec 211 256 265
spec 1192 0 1193
spec 1185 354 1194
spec 1180 545 1195
= 245 0
+ 831 543
+ 830 351
= 1199 353
+ 835 360
= 1201 362
+ 838 552
= 1203 367
imp 1202 1204
imp 594 1205
+ 843 374
= 1207 8
+ 846 561
= 1209 601
imp 1208 1210
imp 594 1211
all 1212
+ 852 389
= 1214 8
+ 855 571
= 1216 234
imp 1215 1217
imp 606 1218
all 1219
all 1220
+ 984 1
+ 1222 96
= 1223 8
+ 51 1222
+ 1225 407
= 1226 234
imp 1224 1227
imp 606 1228
all 1229
all 1230
all 1231
spec 626 830 627
spec 1232 351 1233
spec 1221 1 1234
spec 1213 353 1235
spec 1206 0 1236
mp 594 1237 633
+ 875 447
= 1239 448
imp 446 1240
imp 359 1241
= 1239 382
imp 645 1243
imp 359 1244
all 1245
= 1239 234
imp 645 1247
imp 387 1248
all 1249
all 1250
+ 875 407
= 1252 234
imp 715 1253
imp 387 1254
all 1255
all 1256
all 1257
spec 423 1 436
spec 1258 54 1259
spec 1251 54 1260
spec 1246 54 1261
spec 1242 8 1262
mp 359 1263 442
mp 446 1264 502
mp 1200 1238 1265
= 20 917
+ 917 0
= 245 1268
imp 735 1269
imp 1267 1270
= 298 11
imp 735 1272
imp 203 1273
all 1274
= 111 8
= 117 11
imp 204 1277
imp 1276 1278
all 1279
all 1280
spec 211 8 265
spec 1281 54 1282
spec 1275 831 1283
spec 1271 543 1284
mp 896 1285 946
mp 731 1286 791
subst 1197 1198 354 1266 1287
mp 1174 1196 1288
mp 637 1289 823
subst 1091 1105 1064 1173 1290
mp 1090 1104 1291
subst 1063 1065 347 1089 1292
spec 214 285 265
subst 1060 1061 347 1293 1294
mp 1036 1059 1295
mp 732 1296 776
subst 343 956 347 1035 1297
subst 343 347 334 955 1298
mp 340 341 1299
intro 1300
mp 297 338 1301
+ 287 0
= 1303 245
imp 1304 83
all 1305
imp 1306 83
+ 302 0
= 1308 298
imp 1309 83
all 1310
imp 1311 83
+ 298 8
= 308 1313
imp 1314 83
all 1315
imp 1316 83
imp 273 1317
imp 1312 1318
+ 530 0
= 1320 319
imp 1321 83
all 1322
imp 1323 83
+ 532 0
+ 319 8
= 1325 1326
imp 1327 83
all 1328
imp 1329 83
imp 92 1330
imp 1324 1331
all 1332
+ 250 111
+ 1334 0
= 1335 96
imp 1336 83
all 1337
imp 1338 83
+ 1334 20
+ 1340 0
= 1341 119
imp 1342 83
all 1343
imp 1344 83
imp 92 1345
imp 1339 1346
all 1347
all 1348
spec 128 251 265
spec 1349 256 1350
spec 1333 9 1351
spec 1319 0 1352
= 1308 8
imp 1354 83
all 1355
imp 1356 83
imp 542 1357
spec 94 251 265
spec 1358 256 1359
mp 257 1360 265
mp 1307 1353 1361
mp 166 1362 265
mp 293 1302 1363
mp 284 286 1364
intro 1365
mp 199 277 1366
mp 158 267 1367
imp 195 83
spec 201 0 265
spec 200 8 1370
+ 287 20
s 1372
+ 1373 0
= 1374 1372
imp 1375 83
all 1376
imp 1377 83
+ 251 8
spec 143 1379 265
+ 245 9
+ 1381 0
= 1382 1372
imp 1383 83
all 1384
imp 1385 83
= 1374 1381
imp 1387 83
all 1388
imp 1389 83
+ 302 96
s 1391
+ 1392 0
+ 298 130
= 1393 1394
imp 1395 83
all 1396
imp 1397 83
+ 1394 0
= 1399 8
imp 1400 83
all 1401
imp 1402 83
= 1393 8
imp 1404 83
all 1405
imp 1406 83
imp 1403 1407
imp 1398 1408
+ 530 111
s 1410
+ 1411 0
= 1412 20
imp 1413 83
all 1414
imp 1415 83
= 1412 8
imp 1417 83
all 1418
imp 1419 83
imp 92 1420
imp 1416 1421
all 1422
+ 256 147
s 1379
spec 109 1425 265
spec 1423 1424 1426
spec 1409 1379 1427
+ 1425 1
= 1429 1424
spec 1388 1 265
+ 1373 1
= 1432 0
= 0 1381
= 1381 0
+ 354 352
+ 353 351
= 1437 346
+ 362 360
= 1439 364
+ 367 366
= 1441 369
imp 1440 1442
imp 446 1443
+ 376 374
= 1445 8
+ 380 379
= 1447 382
imp 1446 1448
imp 446 1449
all 1450
+ 391 389
= 1452 8
+ 395 394
= 1454 234
imp 1453 1455
imp 459 1456
all 1457
all 1458
spec 1139 351 1140
spec 1459 54 1460
spec 1451 346 1461
spec 1444 0 1462
mp 446 1463 502
+ 448 447
= 1465 450
imp 445 1466
imp 359 1467
= 1465 382
imp 454 1469
imp 359 1470
all 1471
= 1465 234
imp 454 1473
imp 387 1474
all 1475
all 1476
spec 1165 54 1166
spec 1477 54 1478
spec 1472 345 1479
spec 1468 8 1480
mp 359 1481 442
mp 445 1482 512
mp 1438 1464 1483
= 147 352
= 9 0
= 1381 1177
imp 1486 1487
imp 1176 1488
= 1394 11
imp 519 1490
imp 1181 1491
all 1492
spec 1192 147 1193
spec 1493 354 1494
spec 1489 352 1495
mp 1174 1496 1288
= 827 0
= 827 641
imp 88 1499
imp 897 1500
spec 911 0 912
spec 910 543 1502
spec 1501 545 1503
mp 731 1504 791
mp 637 1505 823
subst 1498 546 352 636 1506
spec 214 0 265
subst 1486 213 352 1507 1508
mp 1485 1497 1509
subst 1435 1436 347 1484 1510
refl 1424
law 1512
subst 1434 1424 347 1511 1513
= 1425 347
= 1373 1037
= 1432 1039
imp 756 1517
imp 1516 1518
= 1392 8
+ 1392 1
= 1521 11
imp 756 1522
imp 1520 1523
all 1524
= 1411 8
+ 1411 20
= 1527 11
imp 204 1528
imp 1526 1529
all 1530
all 1531
spec 211 1425 265
spec 1532 1 1533
spec 1525 347 1534
spec 1519 656 1535
= 1373 0
+ 54 1379
+ 54 1372
= 1539 0
= 1379 1064
= 1372 0
= 1539 641
imp 1542 1543
imp 897 1544
= 1391 0
+ 54 1391
= 1547 11
imp 1546 1548
imp 901 1549
all 1550
spec 911 1379 912
spec 1551 543 1552
spec 1545 1064 1553
mp 731 1554 791
+ 352 831
+ 366 838
= 1557 1066
imp 837 1558
imp 359 1559
+ 379 846
= 1561 382
imp 845 1562
imp 359 1563
all 1564
+ 394 855
= 1566 234
imp 854 1567
imp 387 1568
all 1569
all 1570
spec 414 830 437
spec 1571 54 1572
spec 1565 353 1573
spec 1560 0 1574
mp 359 1575 442
mp 834 1576 894
= 1372 520
imp 204 1578
imp 518 1579
= 1391 11
imp 902 1581
imp 524 1582
all 1583
spec 537 8 538
spec 1584 352 1585
spec 1580 831 1586
mp 516 1587 825
mp 896 1588 946
subst 1542 1556 1064 1577 1589
mp 1541 1555 1590
subst 1540 1065 347 1089 1591
spec 214 1379 265
subst 1537 1538 347 1592 1593
mp 1515 1536 1594
mp 732 1595 776
subst 1433 956 347 1035 1596
subst 1433 347 1424 1514 1597
mp 1430 1431 1598
intro 1599
mp 1390 1428 1600
= 259 287
imp 1602 83
all 1603
imp 1604 83
+ 298 0
= 1606 302
imp 1607 83
all 1608
imp 1609 83
+ 302 8
= 1399 1611
imp 1612 83
all 1613
imp 1614 83
imp 166 1615
imp 1610 1616
+ 319 0
= 1618 530
imp 1619 83
all 1620
imp 1621 83
+ 1187 0
+ 530 8
= 1623 1624
imp 1625 83
all 1626
imp 1627 83
imp 92 1628
imp 1622 1629
all 1630
+ 224 54
+ 1632 0
= 1633 96
imp 1634 83
all 1635
imp 1636 83
+ 1632 20
+ 1638 0
= 1639 119
imp 1640 83
all 1641
imp 1642 83
imp 92 1643
imp 1637 1644
all 1645
all 1646
spec 128 256 265
spec 1647 251 1648
spec 1631 147 1649
spec 1617 8 1650
= 256 251
= 1606 8
imp 1653 83
all 1654
imp 1655 83
imp 1197 1656
spec 94 256 265
spec 1657 251 1658
= 0 287
refl 251
law 1661
subst 1660 251 256 265 1662
mp 1652 1659 1663
mp 1605 1651 1664
mp 195 1665 265
mp 1386 1601 1666
mp 1378 1380 1667
intro 1668
mp 1369 1371 1669
mp 92 1368 1670
intro 1671
s 245
+ 1673 0
= 1674 250
imp 1675 83
all 1676
imp 1677 83
imp 1678 83
s 298
+ 1680 0
= 1681 8
imp 1682 83
all 1683
imp 1684 83
imp 1685 83
= 11 298
imp 1687 83
all 1688
imp 1689 83
imp 1686 1690
spec 201 256 265
spec 1691 250 1692
s 250
+ 1694 0
= 1695 250
imp 1696 83
all 1697
imp 1698 83
spec 143 250 265
= 1695 1673
imp 1701 83
all 1702
imp 1703 83
= 1695 1680
imp 1705 83
all 1706
imp 1707 83
= 1695 8
imp 1709 83
all 1710
imp 1711 83
imp 1685 1712
imp 1708 1713
= 1695 20
imp 1715 83
all 1716
imp 1717 83
imp 92 1712
imp 1718 1719
all 1720
s 256
spec 109 1694 265
spec 1721 1722 1723
spec 1714 250 1724
+ 1694 8
= 1726 1722
spec 1702 8 265
+ 1694 20
= 1729 0
+ 51 346
= 0 1673
= 1673 0
+ 54 256
+ 54 245
= 1735 0
+ 543 354
+ 552 367
+ 51 364
= 1738 1739
imp 365 1740
imp 594 1741
+ 561 380
= 1743 601
imp 378 1744
imp 594 1745
all 1746
+ 571 395
= 1748 234
imp 393 1749
imp 606 1750
all 1751
all 1752
spec 868 353 869
spec 1753 1 1754
spec 1747 346 1755
spec 1742 0 1756
mp 594 1757 633
mp 357 1758 513
= 1735 641
imp 1197 1760
imp 897 1761
= 298 0
+ 54 298
= 1764 11
imp 1763 1765
imp 901 1766
all 1767
spec 911 256 912
spec 1768 543 1769
spec 1762 354 1770
mp 731 1771 791
mp 1174 1772 1288
subst 1736 1737 1731 1759 1773
spec 214 256 265
subst 1733 1734 1731 1774 1775
refl 1722
law 1777
subst 1732 1722 1731 1776 1778
+ 350 345
+ 51 1780
+ 1781 831
+ 1780 830
= 1783 346
+ 216 345
+ 1785 835
= 1786 364
+ 51 1785
+ 1788 838
= 1789 1739
imp 1787 1790
imp 594 1791
+ 373 345
+ 1793 843
= 1794 8
+ 51 1793
+ 1796 846
= 1797 601
imp 1795 1798
imp 594 1799
all 1800
+ 388 345
+ 1802 852
= 1803 8
+ 51 1802
+ 1805 855
= 1806 234
imp 1804 1807
imp 606 1808
all 1809
all 1810
+ 402 345
+ 1812 96
= 1813 8
+ 51 1812
+ 1815 407
= 1816 234
imp 1814 1817
imp 606 1818
all 1819
all 1820
all 1821
spec 626 1780 627
spec 1822 830 1823
spec 1811 1 1824
spec 1801 346 1825
spec 1792 0 1826
mp 594 1827 633
+ 51 345
+ 1829 875
= 1830 450
imp 1003 1831
imp 446 1832
= 1830 382
imp 1008 1834
imp 446 1835
all 1836
= 1830 234
imp 1008 1838
imp 459 1839
all 1840
all 1841
+ 1829 467
= 1843 234
imp 1019 1844
imp 459 1845
all 1846
all 1847
all 1848
spec 483 345 496
spec 1849 1 1850
spec 1842 54 1851
spec 1837 345 1852
spec 1833 8 1853
mp 446 1854 502
mp 1003 1855 1033
mp 1784 1828 1856
= 1694 1781
+ 350 1785
= 1694 1859
+ 1859 0
= 1729 1861
imp 204 1862
imp 1860 1863
= 1694 8
+ 1694 96
= 1866 11
imp 902 1867
imp 1865 1868
all 1869
= 1729 11
imp 204 1871
imp 1865 1872
all 1873
all 1874
spec 211 1694 265
spec 1875 8 1876
spec 1870 1781 1877
spec 1864 831 1878
= 1694 0
+ 54 250
= 1881 0
+ 543 543
+ 351 351
= 1884 1780
+ 360 360
= 1886 1785
+ 552 552
= 1888 1788
imp 1887 1889
imp 594 1890
+ 374 374
= 1892 8
+ 561 561
= 1894 601
imp 1893 1895
imp 594 1896
all 1897
+ 389 389
= 1899 8
+ 571 571
= 1901 234
imp 1900 1902
imp 606 1903
all 1904
all 1905
spec 868 351 869
spec 1906 1 1907
spec 1898 1780 1908
spec 1891 0 1909
mp 594 1910 633
+ 447 447
= 1912 1829
imp 445 1913
imp 594 1914
= 1912 601
imp 454 1916
imp 594 1917
all 1918
= 1912 234
imp 454 1920
imp 606 1921
all 1922
all 1923
spec 618 54 628
spec 1924 1 1925
spec 1919 345 1926
spec 1915 8 1927
mp 594 1928 633
mp 445 1929 512
mp 1885 1911 1930
= 1881 641
imp 655 1932
imp 897 1933
= 1881 11
imp 655 1935
imp 901 1936
all 1937
spec 911 250 912
spec 1938 543 1939
spec 1934 543 1940
mp 731 1941 791
mp 638 1942 793
subst 1882 1883 1781 1931 1943
spec 214 250 265
subst 1880 1881 1781 1944 1945
mp 1858 1879 1946
mp 896 1947 946
subst 1730 1782 1731 1857 1948
subst 1730 1731 1722 1779 1949
mp 1727 1728 1950
intro 1951
mp 1704 1725 1952
mp 1678 1953 265
mp 1699 1700 1954
intro 1955
mp 1679 1693 1956
mp 255 265 1957
mp 257 1672 1958
intro 1959
imp 264 83
imp 258 1961
mp 264 265 265
intro 1963
intro 1964
mp 1962 265 1965
intro 1966
dne 1967
mp 264 1960 1968
intro 1969
mp 258 265 265
intro 1971
intro 1972
mp 1962 265 1973
intro 1974
dne 1975
mp 258 1970 1976
intro 1977
imp 1962 83
= 251 298
imp 1980 83
all 1981
imp 1982 83
imp 1983 252
= 1606 250
imp 1985 83
all 1986
imp 1987 83
imp 1988 145
imp 1989 83
imp 1984 1990
imp 1991 83
imp 1992 1690
= 28 319
imp 1994 83
all 1995
imp 1996 83
imp 1997 1687
= 1618 20
imp 1999 83
all 2000
imp 2001 83
imp 2002 145
imp 2003 83
imp 1998 2004
imp 2005 83
= 11 319
imp 2007 83
all 2008
imp 2009 83
imp 2006 2010
all 2011
spec 190 256 265
spec 2012 250 2013
spec 1993 0 2014
mp 1979 2015 265
mp 249 1978 2016
intro 2017
gen 2018
gen 2019
intro 2020
v n7
* 2022 8
+ 2023 224
* 223 8
+ 2025 111
+ 2024 2026
= 2027 0
* 225 0
+ 2029 227
+ 2022 223
* 2031 8
+ 224 111
+ 2032 2033
= 2034 0
+ 70 227
* 96 8
+ 2037 2033
+ 2037 0
= 2038 2039
refl 2036
law 2041
subst 2040 227 8 265 2042
+ 64 2033
= 2034 2044
refl 2030
law 2046
subst 2045 225 20 265 2047
subst 2035 2036 234 2043 2048
* 0 224
* 0 223
+ 96 111
+ 2051 2052
+ 2050 2053
= 0 2034
+ 2050 2051
+ 2056 2052
* 8 223
* 8 2022
+ 2058 2059
+ 2060 0
+ 2059 0
+ 2058 2062
= 2061 2063
* 20 2022
+ 2065 8
+ 2066 0
+ 2065 11
= 2067 2068
all 2069
spec 26 2050 265
spec 2070 2051 2071
spec 2064 2052 2072
+ 2056 227
+ 2060 2033
= 2075 2061
+ 224 0
+ 0 224
= 2077 2078
spec 18 111 265
spec 2079 96 2080
refl 2074
law 2082
subst 2076 227 2052 2081 2083
+ 0 2033
= 2034 2085
= 2032 0
+ 224 223
* 2088 0
+ 223 2022
* 2090 8
= 2091 0
+ 231 229
+ 2025 2023
= 2094 0
+ 2050 229
+ 2058 2023
+ 2058 0
= 2097 2098
* 2022 0
* 0 2022
= 2100 2101
spec 66 223 265
spec 2102 0 2103
refl 2096
law 2105
subst 2099 229 2051 2104 2106
+ 0 2023
= 2094 2108
= 229 2051
spec 66 224 265
spec 2110 0 2111
refl 2093
law 2113
subst 2109 231 2050 2112 2114
subst 2095 2096 2056 2107 2115
* 2090 0
+ 229 2100
= 2117 2118
+ 2022 8
* 2120 0
+ 2100 59
= 2121 2122
all 2123
spec 80 224 265
spec 2124 223 2125
spec 2119 0 2126
subst 2092 2093 2056 2116 2127
= 2032 64
+ 2022 0
+ 0 2022
= 2130 2131
spec 18 223 265
spec 2132 224 2133
refl 2029
law 2135
subst 2129 225 2088 2134 2136
subst 2087 2089 2056 2128 2137
subst 2086 2029 2056 2138 2047
subst 2035 2074 2057 2084 2139
subst 2035 2057 2054 2073 2140
subst 2055 2030 2054 2141 2047
+ 2051 111
+ 2050 96
+ 2143 2144
+ 2059 224
+ 2058 111
+ 2146 2147
= 2148 0
+ 2050 2052
+ 2051 2150
+ 2059 2098
= 2152 2063
v n8
* 20 2154
+ 2155 11
+ 2155 0
+ 8 2157
= 2156 2158
all 2159
spec 37 2051 265
spec 2160 2050 2161
spec 2153 2052 2162
+ 111 2144
+ 2051 2164
+ 224 2147
+ 2059 2166
= 2167 2062
= 2166 0
+ 2050 227
+ 2058 2033
= 2171 2098
refl 2170
law 2173
subst 2172 227 2052 2081 2174
+ 224 2098
+ 2058 2077
= 2176 2177
+ 223 11
+ 223 0
+ 8 2180
= 2179 2181
all 2182
spec 37 111 265
spec 2183 2050 2184
spec 2178 96 2185
subst 2169 2170 2150 2175 2186
refl 2165
law 2188
subst 2168 2164 2150 2187 2189
+ 2146 0
+ 2059 2077
= 2191 2192
+ 2155 8
+ 2194 0
= 2195 2156
all 2196
spec 26 2051 265
spec 2197 111 2198
spec 2193 2144 2199
subst 2149 2165 2151 2190 2200
subst 2149 2151 2054 2163 2201
+ 2143 232
+ 2146 2026
= 2204 2191
+ 0 111
= 2026 2206
refl 232
law 2208
subst 2207 231 2050 2112 2209
refl 2203
law 2211
subst 2205 232 2144 2210 2212
+ 0 2026
= 2027 2214
= 2024 2078
refl 230
law 2217
subst 2216 229 2051 2104 2218
refl 233
law 2220
subst 2215 230 2143 2219 2221
subst 2028 2203 2145 2213 2222
subst 2028 2145 2054 2202 2223
subst 2028 2054 2030 2142 2224
subst 2028 2030 234 2049 2225
intro 2226
intro 2227
gen 2228
gen 2229
gen 2230
gen 2231
gen 2232
gen 2233
gen 2234
mp 244 2021 2235
intro 2236
+ 373 8
= 0 2238
= 2238 0
spec 6 0 265
= 2238 16
spec 52 20 265
refl 217
law 2244
subst 2242 216 1 2243 2245
subst 2240 5 0 2241 2246
subst 2239 217 0 2247 2245
subst 204 0 217 2248 265
intro 2249
gen 2250
gen 2251
gen 2252
mp 222 2237 2253
intro 2254
+ 0 54
spec 18 0 265
spec 17 54 2257
= 0 256
= 256 0
s 2
s 926
= 2262 147
refl 2261
law 2264
subst 2263 2 0 799 2265
addS 0 1
law 2267
subst 2260 2261 147 2266 2268
refl 2256
law 2270
subst 2259 2256 147 2269 2271
subst 1486 2256 213 2258 2272
gen 2273
mp 215 2255 2274
intro 2275
= 227 0
+ 8 20
+ 20 96
= 2279 28
refl 2278
law 2281
subst 2280 20 0 265 2282
+ 0 96
= 227 2284
refl 205
law 2286
subst 2285 96 8 265 2287
subst 2277 2278 11 2283 2288
intro 2289
intro 2290
gen 2291
gen 2292
gen 2293
gen 2294
mp 212 2276 2295
intro 2296
imp 158 83
spec 197 0 265
spec 196 8 2299
mp 2298 2300 265
mp 166 265 2301
intro 2302
dne 2303
intro 2304
gen 2305
gen 2306
mp 202 2297 2307
intro 2308
= 0 8
imp 2310 83
spec 169 0 265
spec 168 8 2312
imp 105 83
imp 2314 187
spec 160 8 265
spec 2315 0 2316
mp 154 2317 265
mp 158 2313 2318
imp 204 105
spec 94 8 265
spec 2320 0 2321
refl 0
law 2323
subst 2310 0 8 265 2324
mp 88 2322 2325
mp 92 265 2326
intro 2327
mp 2311 2319 2328
intro 2329
gen 2330
gen 2331
mp 198 2309 2332
intro 2333
imp 101 83
= 16 20
spec 185 8 265
= 2278 0
mp 179 265 265
intro 2339
intro 2340
mp 182 265 2341
intro 2342
dne 2343
= 112 8
imp 2345 83
all 2346
imp 2347 83
imp 2348 83
= 11 111
imp 2350 83
all 2351
imp 2352 83
imp 2349 2353
spec 160 20 265
spec 2354 8 2355
mp 2335 2356 265
mp 178 2344 2357
spec 17 8 2257
subst 2338 11 20 2358 2359
mp 2336 2337 2360
intro 2361
mp 187 265 2362
intro 2363
mp 180 265 265
intro 2365
intro 2366
mp 182 265 2367
intro 2368
dne 2369
mp 101 2370 265
subst 2310 0 1 2371 2324
spec 86 20 265
subst 2353 1 0 2372 2373
mp 187 265 2374
intro 2375
mp 2335 2364 2376
intro 2377
dne 2378
intro 2379
gen 2380
gen 2381
gen 2382
mp 191 2334 2383
intro 2384
= 131 20
imp 2386 83
all 2387
imp 2388 83
spec 143 8 265
= 269 20
imp 2391 83
all 2392
imp 2393 83
imp 92 273
imp 2394 2395
s 111
+ 2397 0
= 2398 20
imp 2399 83
all 2400
imp 2401 83
= 2398 8
imp 2403 83
all 2404
imp 2405 83
imp 92 2406
imp 2402 2407
all 2408
spec 109 9 265
spec 2409 0 2410
spec 2396 8 2411
imp 204 83
imp 2413 273
imp 105 2414
spec 169 8 265
spec 2415 0 2416
mp 92 2417 265
mp 162 2418 265
mp 166 2412 2419
mp 158 2420 265
mp 2389 2390 2421
intro 2422
dne 2423
intro 2424
intro 2425
gen 2426
gen 2427
mp 174 2385 2428
intro 2429
spec 152 0 265
mp 146 2431 265
= 2398 96
imp 2433 83
all 2434
imp 2435 83
spec 2434 0 265
+ 2397 8
= 2438 0
= 0 96
= 0 117
refl 119
law 2442
subst 2441 119 20 265 2443
refl 20
law 2445
subst 2440 20 119 2444 2446
= 2438 112
= 0 20
refl 8
law 2450
subst 2449 8 147 265 2451
+ 54 2284
+ 96 147
+ 111 9
= 0 2455
= 2455 0
+ 96 213
+ 111 827
= 2459 0
+ 54 97
+ 111 8
+ 54 2462
= 2463 213
= 112 2206
spec 18 96 265
spec 2465 0 2466
refl 2461
law 2468
subst 2464 97 2284 2467 2469
+ 111 213
+ 54 112
= 2471 2472
+ 224 11
+ 8 2077
= 2474 2475
all 2476
spec 37 96 265
spec 2477 54 2478
spec 2473 0 2479
subst 2460 2461 2453 2470 2480
= 2455 112
refl 2454
law 2483
subst 2482 147 213 2273 2484
subst 2457 2458 2453 2481 2485
subst 2456 2454 2453 2486 2484
+ 465 0
+ 54 111
+ 2489 8
= 2490 0
+ 2489 0
= 2492 2472
+ 827 0
+ 54 11
= 2494 2495
all 2496
spec 26 54 265
spec 2497 96 2498
spec 2493 0 2499
subst 2491 2461 2453 2470 2500
= 2438 16
= 2397 0
spec 2465 54 2466
= 0 319
= 319 0
+ 96 1
s 2507
+ 111 1
s 2509
= 2510 147
add0 96
law 2512
refl 2508
law 2514
subst 2511 2507 96 2513 2515
addS 96 1
law 2517
subst 2506 2508 268 2516 2518
refl 298
law 2520
subst 2505 298 268 2519 2521
subst 2503 298 465 2504 2522
refl 269
law 2524
subst 2502 268 465 2523 2525
subst 2439 2488 2453 2501 2526
subst 2439 2453 2454 2487 2527
subst 2448 147 8 2452 2528
subst 2439 119 20 2447 2529
mp 2391 2437 2530
intro 2531
mp 2436 265 2532
intro 2533
gen 2534
mp 150 2432 2535
intro 2536
dne 2537
mp 2394 265 2538
intro 2539
= 96 97
subst 2310 0 1 265 2324
= 0 2507
+ 20 1
add0 20
law 2545
refl 2544
law 2547
subst 2543 2544 20 2546 2548
subst 2541 1 0 2542 2549
subst 902 28 8 265 2550
mp 40 265 2551
intro 2552
dne 2553
mp 2394 265 2554
intro 2555
mp 146 2540 2556
intro 2557
dne 2558
mp 2394 265 2559
intro 2560
gen 2561
mp 91 265 2562
intro 2563
dne 2564
intro 2565
intro 2566
gen 2567
gen 2568
mp 170 2430 2569
intro 2570
= 11 130
imp 2572 83
all 2573
imp 2574 83
imp 199 2575
all 2576
imp 160 2577
all 2578
imp 86 83
= 11 1
imp 2581 83
all 2582
imp 2583 83
imp 2580 2584
all 2585
ind 160
spec 86 0 265
mp 86 265 2588
intro 2589
dne 2590
intro 2591
gen 2592
mp 2586 2587 2593
= 28 268
imp 2595 83
all 2596
imp 2597 83
= 11 2397
imp 2599 83
all 2600
imp 2601 83
spec 137 0 265
spec 136 20 2603
spec 2354 0 265
= 2398 9
imp 2606 83
all 2607
imp 2608 83
imp 2348 2609
spec 137 20 265
spec 2610 0 2611
mp 105 2612 265
subst 2406 147 8 2452 2613
mp 2394 265 2614
intro 2615
mp 2314 2605 2616
mp 187 2604 2617
subst 2602 147 8 2452 2618
mp 2598 265 2619
intro 2620
gen 2621
mp 150 2432 2622
intro 2623
dne 2624
mp 2575 265 2625
intro 2626
= 11 268
imp 2628 83
all 2629
imp 2630 83
spec 86 9 265
subst 2631 1 0 2542 2632
mp 2575 265 2633
intro 2634
mp 146 2627 2635
intro 2636
dne 2637
intro 2638
gen 2639
intro 2640
gen 2641
mp 2579 2594 2642
mp 161 2571 2643
intro 2644
= 147 1
imp 2646 83
= 9 147
imp 2648 83
all 2649
imp 2650 83
imp 2647 2651
imp 152 2652
all 2653
imp 763 83
= 1 147
imp 2656 83
all 2657
imp 2658 83
imp 2655 2659
ind 152
mp 763 265 774
intro 2662
dne 2663
intro 2664
mp 2660 2661 2665
= 147 147
spec 2649 0 265
refl 147
law 2669
mp 2667 2668 2670
intro 2671
intro 2672
intro 2673
gen 2674
mp 2654 2666 2675
mp 153 2645 2676
intro 2677
nz 0
law 2679
+ 8 147
= 2681 926
+ 0 9
= 2683 2
= 9 1
imp 2684 2685
+ 0 130
= 2687 16
= 130 8
imp 2688 2689
all 2690
spec 49 147 265
spec 2691 1 2692
spec 2686 8 2693
+ 20 9
= 2695 0
+ 130 8
= 2697 0
= 0 2544
refl 926
law 2700
subst 2699 926 8 928 2701
subst 2698 8 926 2702 265
+ 54 16
= 0 2697
+ 828 8
= 2706 0
+ 54 21
= 2708 213
= 28 45
spec 18 8 265
spec 2710 0 2711
refl 2495
law 2713
subst 2709 11 16 2712 2714
+ 828 0
+ 54 28
= 2716 2717
spec 2497 8 2498
spec 2718 0 2719
subst 2707 2495 2704 2715 2720
= 2697 16
spec 2710 54 2711
= 0 245
s 2544
= 2725 147
refl 2262
law 2727
subst 2726 926 8 928 2728
addS 8 1
law 2730
subst 1197 2262 9 2729 2731
refl 256
law 2733
subst 2724 256 9 2732 2734
subst 519 256 827 2723 2735
refl 10
law 2737
subst 2722 9 827 2736 2738
subst 2698 2494 2704 2721 2739
subst 2705 10 2704 2740 2738
+ 8 213
+ 20 827
= 2743 0
+ 20 213
= 2745 2717
+ 96 11
+ 8 97
= 2747 2748
all 2749
spec 37 8 265
spec 2750 54 2751
spec 2746 0 2752
subst 2744 2495 2704 2715 2753
= 2695 28
refl 2681
law 2756
subst 2755 147 213 2273 2757
subst 2696 2742 2704 2754 2758
subst 2696 2704 10 2741 2759
subst 2696 10 926 2703 2760
mp 2682 2694 2761
mp 2646 2680 2762
mp 83 265 2763
intro 2764
gen 2765
mp 141 265 2766
intro 2767
dne 2768
intro 2769
gen 2770
mp 144 2678 2771
intro 2772
= 269 130
imp 2774 83
all 2775
imp 2776 83
spec 2775 0 265
+ 268 8
= 2779 147
= 0 119
refl 28
law 2782
subst 2781 28 8 265 2783
subst 2449 8 28 2784 2451
= 2779 0
+ 54 45
s 28
s 119
= 0 2789
= 2789 0
+ 45 54
+ 8 96
+ 2793 54
= 2794 0
+ 0 828
= 2742 2495
spec 37 0 265
spec 36 54 2798
spec 2797 20 2799
+ 0 245
+ 8 298
= 2802 11
= 97 2284
spec 18 20 265
spec 2804 54 2805
refl 2801
law 2807
subst 2803 245 828 2806 2808
+ 2793 0
= 2810 2748
spec 26 0 265
spec 25 20 2812
spec 2811 54 2813
subst 2795 2801 2796 2809 2814
subst 2795 2796 2787 2800 2815
s 45
= 0 2794
+ 45 1
s 2819
+ 2793 1
s 2821
= 2822 147
add0 45
law 2824
refl 2820
law 2826
subst 2823 2819 45 2825 2827
addS 45 1
law 2829
subst 2795 2820 2817 2828 2830
refl 2792
law 2832
subst 2818 2792 2817 2831 2833
= 2789 147
spec 2804 0 2805
refl 2788
law 2837
subst 2835 28 45 2836 2838
subst 2791 2817 2792 2834 2839
subst 2791 2792 2787 2816 2840
subst 2790 2788 2787 2841 2838
+ 465 8
= 2843 0
+ 54 119
= 2845 213
refl 2717
law 2847
subst 2846 28 45 2836 2848
= 2488 2461
spec 2497 20 2498
spec 2850 0 2851
subst 2844 2717 2787 2849 2852
= 2779 16
= 0 298
= 2508 147
refl 2725
law 2857
subst 2856 2544 20 2546 2858
addS 20 1
law 2860
subst 1763 2725 130 2859 2861
refl 245
law 2863
subst 2855 245 130 2862 2864
subst 525 245 828 2806 2865
refl 131
law 2867
subst 2854 130 828 2866 2868
subst 2786 2716 2787 2853 2869
subst 2786 2787 2788 2842 2870
subst 2780 28 8 2785 2871
mp 132 2778 2872
intro 2873
mp 2777 265 2874
intro 2875
gen 2876
mp 91 265 2877
intro 2878
dne 2879
intro 2880
gen 2881
gen 2882
mp 138 2773 2883
intro 2884
+ 224 96
+ 2886 0
= 2887 117
imp 2888 83
all 2889
imp 2890 83
+ 223 111
+ 2892 0
= 2893 2886
imp 2894 83
all 2895
imp 2896 83
+ 2886 11
= 2898 117
spec 2895 11 265
+ 2892 21
= 2901 2284
+ 224 8
= 0 224
+ 223 20
= 0 2905
refl 2903
law 2907
subst 2906 2903 111 265 2908
refl 111
law 2910
subst 2904 111 2903 2909 2911
+ 2905 0
= 2901 2913
= 0 2462
refl 97
law 2916
subst 2915 97 20 265 2917
subst 2440 20 97 2918 2446
= 2901 0
+ 96 224
+ 8 2921
+ 0 2922
+ 2903 97
+ 2905 2462
= 0 2925
= 2925 0
+ 8 224
+ 2928 2284
+ 20 223
+ 8 111
+ 2930 2931
= 2932 0
+ 0 2921
+ 8 2934
spec 2750 0 2751
spec 35 2921 2936
+ 224 2284
+ 8 2938
+ 223 2931
+ 20 2940
= 2941 28
= 2940 0
+ 0 2886
+ 8 2892
= 2945 11
+ 0 223
= 2180 2947
spec 18 224 265
spec 2948 96 2949
refl 2944
law 2951
subst 2946 2886 2921 2950 2952
+ 2022 11
+ 8 2130
= 2954 2955
all 2956
spec 37 224 265
spec 2957 0 2958
spec 2182 96 2959
subst 2943 2944 2934 2953 2960
refl 2939
law 2962
subst 2942 2938 2934 2961 2963
+ 2930 0
+ 20 2180
= 2965 2966
+ 119 0
= 2968 2747
all 2969
spec 26 8 265
spec 2970 224 2971
spec 2967 2284 2972
subst 2933 2939 2935 2964 2973
subst 2933 2935 2923 2937 2974
+ 2928 97
+ 2930 2462
= 2977 2965
refl 2976
law 2979
subst 2978 97 2284 2467 2980
+ 0 2462
= 2925 2982
spec 2948 8 2949
refl 2924
law 2985
subst 2983 2903 2928 2984 2986
subst 2927 2976 2929 2981 2987
subst 2927 2929 2923 2975 2988
subst 2926 2924 2923 2989 2986
+ 2921 16
+ 111 223
+ 2992 2278
= 2993 0
+ 0 2928
+ 96 2995
+ 8 2930
+ 111 2997
= 2998 0
+ 96 2928
+ 0 3000
+ 111 2930
+ 8 3002
= 3003 11
+ 111 28
+ 20 112
= 3005 3006
spec 2477 8 2478
spec 3007 224 3008
refl 3001
law 3010
subst 3004 3000 2922 3009 3011
+ 111 11
+ 8 112
= 3013 3014
spec 2477 0 2478
spec 3015 2928 3016
subst 2999 3001 2923 3012 3017
+ 224 16
+ 96 3019
+ 223 2278
+ 111 3021
= 3022 112
= 3021 0
+ 0 2903
+ 8 2905
= 3026 11
refl 3025
law 3028
subst 3027 2903 2928 2984 3029
spec 2182 8 2959
subst 3024 3025 2995 3030 3031
refl 3020
law 3033
subst 3023 3019 2995 3032 3034
+ 2992 0
+ 111 2180
= 3036 3037
+ 2903 0
= 3039 2474
all 3040
spec 26 96 265
spec 3041 224 3042
spec 3038 16 3043
subst 2994 3020 2996 3035 3044
subst 2994 2996 2923 3018 3045
+ 2921 11
+ 2992 21
= 3048 3036
refl 3047
law 3050
subst 3049 11 16 2712 3051
+ 0 21
= 2901 3053
refl 2898
law 3055
subst 3054 2886 2921 2950 3056
subst 2920 3047 2991 3052 3057
subst 2920 2991 2923 3046 3058
subst 2920 2923 2924 2990 3059
subst 2914 97 20 2919 3060
subst 2902 2903 111 2912 3061
mp 2899 2900 3062
intro 3063
mp 2897 265 3064
intro 3065
gen 3066
mp 100 265 3067
intro 3068
dne 3069
mp 2891 265 3070
intro 3071
gen 3072
mp 115 265 3073
intro 3074
dne 3075
intro 3076
intro 3077
gen 3078
gen 3079
gen 3080
gen 3081
mp 129 2885 3082
intro 3083
= 112 20
imp 3085 83
all 3086
imp 3087 83
= 2077 96
imp 3089 83
all 3090
imp 3091 83
= 3013 20
spec 3090 11 265
+ 224 21
= 3095 0
= 3095 16
= 0 111
+ 224 20
= 0 3099
refl 2462
law 3101
subst 3100 2462 96 265 3102
refl 96
law 3104
subst 3098 96 2462 3103 3105
+ 0 2931
+ 2462 0
+ 3099 8
= 0 3109
= 3109 0
+ 2931 0
+ 20 224
+ 3113 8
= 3114 0
+ 8 2206
spec 35 111 2936
+ 20 2903
= 3118 28
spec 2079 0 2080
refl 3014
law 3121
subst 3119 112 2206 3120 3122
+ 3113 0
+ 20 2077
= 3124 3125
spec 2970 111 2971
spec 3126 0 3127
subst 3115 3014 3116 3123 3128
subst 3115 3116 3107 3117 3129
= 3109 16
spec 2079 8 2080
refl 3108
law 3133
subst 3131 2462 2931 3132 3134
subst 3111 3112 3107 3130 3135
subst 3110 3108 3107 3136 3134
+ 111 16
+ 224 2278
= 3139 0
+ 8 3099
= 3141 11
refl 2982
law 3143
subst 3142 2462 2931 3132 3144
spec 2183 0 2184
spec 2476 8 3146
subst 3140 2982 3107 3145 3147
= 3095 2077
refl 3013
law 3150
subst 3149 11 16 2712 3151
subst 3096 3138 3107 3148 3152
subst 3096 3107 3108 3137 3153
subst 3097 2462 96 3106 3154
subst 3096 97 20 2919 3155
mp 3093 3094 3156
intro 3157
mp 3092 265 3158
intro 3159
gen 3160
mp 100 265 3161
intro 3162
dne 3163
mp 3088 265 3164
intro 3165
gen 3166
mp 100 265 3167
intro 3168
dne 3169
intro 3170
intro 3171
gen 3172
gen 3173
gen 3174
mp 110 3084 3175
intro 3176
= 926 0
spec 90 1 265
= 2544 0
subst 3180 8 0 265 928
mp 3178 3179 3181
intro 3182
intro 3183
gen 3184
gen 3185
mp 95 3177 3186
intro 3187
spec 84 0 265
mp 6 3189 2241
intro 3190
gen 3191
mp 87 3188 3192
intro 3193
* 205 8
= 3195 0
* 0 21
* 8 205
= 3198 0
* 0 20
+ 3200 64
* 8 96
* 8 20
+ 3202 3203
= 3204 0
+ 70 64
+ 2037 3203
= 3207 2039
spec 66 0 265
spec 65 8 3209
refl 3206
law 3211
subst 3208 64 59 3210 3212
+ 0 3203
= 3204 3214
spec 65 20 3209
refl 3201
law 3217
subst 3215 3200 70 3216 3218
subst 3205 3206 77 3213 3219
* 8 97
+ 3202 59
= 3221 3222
spec 74 0 265
spec 73 20 3224
spec 3223 8 3225
subst 3199 3201 77 3220 3226
* 205 0
* 0 205
= 3228 3229
spec 66 21 265
spec 3230 0 3231
subst 3196 3197 77 3227 3232
gen 3233
gen 3234
gen 3235
mp 81 3194 3236
intro 3237
* 20 2681
* 20 147
+ 69 3240
= 3239 3241
imp 72 3242
all 3243
* 8 2
* 8 1
+ 59 3246
= 3245 3247
ind 72
* 20 926
= 3250 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 3254 3255
* 20 1
= 0 3257
mul0 8
law 3259
refl 3246
law 3261
subst 3258 3246 1 3260 3262
refl 3253
law 3264
subst 3256 1 3246 3263 3265
= 0 3254
add0 59
law 3268
subst 3267 3253 59 3269 3265
subst 3252 3253 3247 3266 3270
= 3250 70
refl 3245
law 3273
subst 3272 2 0 799 3274
subst 3251 59 3247 3271 3275
mp 3248 3249 3276
* 96 2695
= 3278 0
* 20 12
s 21
* 96 3281
= 3282 0
+ 68 20
* 96 21
+ 3285 96
= 3286 0
+ 71 20
* 96 20
+ 3289 2037
+ 3290 96
= 3291 0
+ 70 20
+ 69 3293
+ 2037 96
+ 3289 3295
+ 3289 0
= 3296 3297
* 96 9
= 0 3299
mulS 20 0
law 3301
refl 3240
law 3303
subst 3300 3240 3293 3302 3304
refl 3294
law 3306
subst 3298 3293 3240 3305 3307
+ 3290 0
+ 3289 2039
= 3309 3310
* 111 96
+ 3312 8
+ 3313 0
+ 3312 11
= 3314 3315
all 3316
spec 26 69 265
spec 3317 70 3318
spec 3311 20 3319
subst 3292 3294 3241 3308 3320
= 3286 2284
refl 3284
law 3323
subst 3322 68 71 265 3324
subst 3287 3288 3241 3321 3325
mulS 20 11
law 3327
subst 3283 3284 3241 3326 3328
* 96 0
= 3278 3330
addS 8 0
law 3332
refl 3239
law 3334
subst 3331 2681 12 3333 3335
subst 3279 3280 3241 3329 3336
intro 3337
gen 3338
mp 3244 3277 3339
gen 3340
gen 3341
mp 75 3238 3342
intro 3343
* 8 147
* 147 8
= 3345 3346
imp 65 3347
all 3348
* 0 1
= 3350 51
ind 65
= 3246 0
= 0 350
refl 51
law 3355
subst 3354 51 1 940 3356
mul0 0
law 3358
subst 3353 1 51 3357 3359
mp 3351 3352 3360
* 20 9
= 3362 0
+ 59 8
+ 69 20
= 3365 0
+ 64 8
* 9 20
= 0 3368
spec 62 0 265
spec 61 8 3370
refl 3346
law 3372
subst 3369 3346 3367 3371 3373
= 3365 45
refl 3364
law 3376
subst 3375 59 64 265 3377
subst 3366 3367 3346 3374 3378
mulS 8 0
law 3380
subst 3363 3364 3346 3379 3381
intro 3382
gen 3383
mp 3349 3361 3384
gen 3385
mp 67 3344 3386
intro 3387
* 9 147
+ 3345 147
= 3389 3390
imp 61 3391
all 3392
* 147 1
+ 3350 1
= 3394 3395
ind 61
* 9 1
= 3398 0
+ 3246 1
= 0 3400
add0 3350
law 3402
refl 3395
law 3404
subst 3401 3395 3350 3403 3405
= 0 3246
refl 3350
law 3408
subst 3407 3350 1 3359 3409
subst 756 3350 3395 3406 3410
mul0 147
law 3412
subst 3399 1 3395 3411 3413
mp 3396 3397 3414
* 130 9
= 3416 0
+ 58 9
* 130 8
+ 3419 130
= 3420 0
+ 60 9
+ 69 8
+ 3423 130
= 3424 0
+ 60 8
s 3426
+ 3423 20
s 3428
= 3429 0
+ 3364 0
s 3431
+ 3365 8
s 3433
= 3434 0
+ 3364 147
+ 3365 9
= 3437 2683
= 0 3362
refl 3345
law 3440
subst 3439 3345 3364 3381 3441
refl 3436
law 3443
subst 3438 3364 3345 3442 3444
= 0 3437
addS 3364 0
law 3447
subst 3446 3436 3432 3448 3444
subst 3435 3436 3390 3445 3449
= 3429 147
+ 3423 0
+ 3255 8
= 3452 3453
+ 3289 8
+ 3455 0
+ 3297 8
= 3456 3457
all 3458
spec 32 59 265
spec 3459 0 3460
spec 3454 8 3461
refl 3427
law 3463
subst 3451 3426 3431 3462 3464
subst 3430 3432 3390 3450 3465
addS 60 8
law 3467
subst 3425 3427 3390 3466 3468
= 3420 2687
refl 3418
law 3471
subst 3470 58 60 265 3472
subst 3421 3422 3390 3469 3473
mulS 9 0
law 3475
subst 3417 3418 3390 3474 3476
intro 3477
gen 3478
mp 3393 3415 3479
gen 3480
mp 63 3388 3481
intro 3482
* 54 147
= 3484 147
imp 56 3485
all 3486
* 54 1
= 3488 1
ind 56
mul0 54
law 3491
mp 3489 3490 3492
* 54 9
= 3494 0
= 353 0
s 875
s 830
= 3498 0
s 55
s 344
= 3501 147
refl 3500
law 3503
subst 3502 55 0 265 3504
= 3498 147
add0 55
law 3507
refl 3497
law 3509
subst 3506 875 55 3508 3510
subst 3499 3500 147 3505 3511
addS 55 1
law 3513
subst 3496 3497 147 3512 3514
mulS 54 0
law 3516
subst 3495 448 147 3515 3517
intro 3518
gen 3519
mp 3487 3493 3520
mp 57 3483 3521
intro 3522
* 1 147
= 3524 1
imp 52 3525
all 3526
* 1 1
= 3528 1
ind 52
mul0 1
law 3531
mp 3529 3530 3532
* 1 9
= 3534 0
= 544 0
add0 51
law 3537
subst 3536 51 1 265 3538
mulS 1 0
law 3540
subst 3535 595 1 3539 3541
intro 3542
gen 3543
mp 3527 3533 3544
mp 53 3523 3545
intro 3546
= 97 28
= 96 20
imp 3548 3549
= 112 11
imp 3551 1276
all 3552
spec 43 20 265
spec 3553 8 3554
spec 3550 0 3555
= 119 0
= 2793 0
subst 3558 16 11 2359 265
subst 3557 45 11 3559 2836
mp 39 3556 3560
intro 3561
gen 3562
gen 3563
gen 3564
mp 50 3547 3565
intro 3566
+ 20 147
= 3568 2681
imp 3569 40
imp 41 3570
all 3571
= 926 2
imp 3573 88
ind 41
subst 3180 2 0 799 265
subst 204 926 0 3576 2702
intro 3577
mp 3574 3575 3578
= 2788 12
inj 28 11
law 3581
+ 96 9
= 3583 0
subst 3584 2681 12 3333 265
= 0 3583
addS 20 0
law 3587
refl 3568
law 3589
subst 3586 3568 2788 3588 3590
subst 2791 3568 12 3585 3591
mp 3580 3582 3592
mp 39 265 3593
intro 3594
intro 3595
gen 3596
mp 3572 3579 3597
gen 3598
gen 3599
mp 44 3567 3600
intro 3601
+ 96 21
= 3603 0
+ 205 8
= 3605 0
+ 2278 0
+ 2279 0
+ 20 97
= 3608 3609
spec 2970 20 2971
spec 3610 0 3611
= 3605 16
spec 2804 8 2805
refl 22
law 3615
subst 3613 21 2278 3614 3616
subst 3606 3607 34 3612 3617
= 0 3605
+ 205 0
+ 96 28
= 3620 3621
= 3108 3013
all 3623
spec 26 20 265
spec 3624 8 3625
spec 3622 0 3626
subst 3619 22 23 3627 3616
subst 3604 22 34 3618 3628
gen 3629
gen 3630
gen 3631
mp 38 3602 3632
intro 3633
+ 20 16
+ 119 20
= 0 3636
spec 3624 0 3625
spec 2969 8 3638
refl 29
law 3640
subst 3637 29 3635 3639 3641
= 3603 97
refl 23
law 3644
subst 3643 11 16 2712 3645
subst 3604 3635 29 3642 3646
subst 3606 23 29 3647 3627
gen 3648
gen 3649
gen 3650
mp 33 3634 3651
intro 3652
+ 21 147
+ 20 2681
= 3654 3655
imp 24 3656
all 3657
+ 11 1
+ 8 2
= 3659 3660
ind 24
+ 21 1
= 3663 0
= 21 28
= 0 926
refl 2
law 3667
subst 3666 2 0 799 3668
refl 11
law 3670
subst 3665 0 2 3669 3671
add0 11
law 3673
subst 3664 11 3660 3672 3674
mp 3661 3662 3675
+ 205 9
= 3677 0
s 22
s 3605
= 3680 0
s 23
s 3603
= 3683 0
+ 20 12
+ 96 3281
= 3686 97
= 0 2695
subst 3688 2681 12 3333 2757
refl 3685
law 3690
subst 3687 12 2681 3689 3691
= 0 3686
addS 20 11
law 3694
subst 3693 3685 3682 3695 3691
subst 3684 3685 3655 3692 3696
= 3680 147
refl 3679
law 3699
subst 3698 22 23 265 3700
subst 3681 3682 3655 3697 3701
addS 21 0
law 3703
subst 3678 3679 3655 3702 3704
intro 3705
gen 3706
mp 3658 3676 3707
gen 3708
gen 3709
mp 27 3653 3710
intro 3711
+ 147 8
= 2681 3713
imp 17 3714
all 3715
= 2 5
ind 17
= 0 920
refl 5
law 3720
subst 3719 5 0 2241 3721
subst 3178 0 5 3722 799
mp 3717 3718 3723
= 3281 0
s 16
+ 9 20
= 0 3727
spec 14 0 265
spec 13 8 3729
refl 3713
law 3731
subst 3728 3713 3726 3730 3732
= 3281 147
refl 12
law 3735
subst 3734 11 16 265 3736
subst 3725 3726 3713 3733 3737
subst 2696 12 3713 3738 3333
intro 3739
gen 3740
mp 3716 3724 3741
gen 3742
mp 19 3712 3743
intro 3744
+ 9 147
s 2681
= 3746 3747
imp 13 3748
all 3749
+ 147 1
= 3751 2261
ind 13
+ 9 1
= 3754 0
subst 2648 0 2 3669 2670
add0 147
law 3757
subst 3755 147 2261 3756 3758
mp 3752 3753 3759
+ 130 9
= 3761 0
s 10
s 2697
= 3764 0
s 12
s 3281
= 3767 147
refl 3766
law 3769
subst 3768 12 2681 3689 3770
= 3764 147
refl 3763
law 3773
subst 3772 10 12 265 3774
subst 3765 3766 3747 3771 3775
addS 9 0
law 3777
subst 3762 3763 3747 3776 3778
intro 3779
gen 3780
mp 3750 3760 3781
gen 3782
mp 15 3745 3783
intro 3784
+ 1 147
= 3786 147
imp 6 3787
all 3788
ind 6
mp 594 3790 805
+ 1 9
= 3792 0
s 5
s 920
= 3795 147
refl 3794
law 3797
subst 3796 5 0 265 3798
addS 1 0
law 3800
subst 3793 3794 147 3799 3801
intro 3802
gen 3803
mp 3789 3791 3804
mp 7 3785 3805
intro 3806
gen 799
mp 4 3807 3808"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 9
theorem result1 : part1.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part1.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 9 result1 bodyOk))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((0 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → (((0 + (Nat.succ 0)) + n1) = (n0 + (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((n0 + (Nat.succ 0)) + n2) = (0 + (Nat.succ 0))) → False)) → False) → (n1 = 0)) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((0 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0)))) → (((0 + (Nat.succ 0)) + n1) = (n0 + (Nat.succ 0)))) ∧ ((∃ n2 : Nat, (((n0 + (Nat.succ 0)) + n2) = (0 + (Nat.succ 0)))) → (n1 = 0))) → (n1 = n0)))) :=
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
