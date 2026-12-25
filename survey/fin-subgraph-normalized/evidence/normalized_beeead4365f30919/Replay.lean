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
z
s 1
+ 0 2
v n0
+ 3 4
= 5 3
bot
imp 6 7
all 8
imp 9 7
v n1
+ 11 2
+ 12 4
= 13 12
imp 10 14
= 4 1
imp 10 16
imp 17 7
imp 15 18
imp 19 7
imp 20 16
all 21
all 22"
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
+ 245 0
= 250 245
imp 251 83
all 252
imp 253 83
+ 8 54
+ 255 0
= 256 255
imp 254 257
imp 254 145
= 11 1
imp 260 83
all 261
imp 262 83
hyp
spec 173 0 264
spec 172 1 265
= 213 8
imp 267 83
all 268
imp 269 83
imp 270 83
imp 271 263
spec 201 1 264
spec 272 0 273
+ 245 8
s 275
+ 276 0
= 277 275
imp 278 83
all 279
imp 280 83
spec 143 256 264
+ 275 54
+ 283 0
= 284 275
imp 285 83
all 286
imp 287 83
= 277 283
imp 289 83
all 290
imp 291 83
+ 96 54
+ 293 20
s 294
+ 295 0
+ 294 54
= 296 297
imp 298 83
all 299
imp 300 83
+ 297 0
= 302 8
imp 303 83
all 304
imp 305 83
= 296 8
imp 307 83
all 308
imp 309 83
imp 306 310
imp 301 311
+ 111 54
+ 313 96
s 314
+ 315 0
= 316 20
imp 317 83
all 318
imp 319 83
= 316 8
imp 321 83
all 322
imp 323 83
imp 92 324
imp 320 325
all 326
+ 256 54
s 256
spec 109 329 264
spec 327 328 330
spec 312 256 331
+ 329 1
= 333 328
spec 290 1 264
+ 276 1
= 336 0
* 54 8
s 54
+ 338 339
+ 55 340
= 0 283
= 283 0
+ 338 54
+ 55 344
* 1 8
+ 346 54
+ 51 347
+ 345 348
+ 344 347
= 350 340
+ 54 1
= 352 54
* 54 20
+ 354 54
+ 216 54
+ 355 356
+ 354 339
= 357 358
+ 55 355
+ 51 356
+ 360 361
+ 55 358
= 362 363
imp 359 364
imp 353 365
* 54 96
+ 367 54
* 1 96
+ 369 54
+ 368 370
= 371 8
+ 55 368
+ 51 370
+ 373 374
+ 55 8
= 375 376
imp 372 377
imp 353 378
all 379
= 352 20
* 54 111
+ 382 54
* 1 111
+ 384 54
+ 383 385
= 386 8
+ 55 383
+ 51 385
+ 388 389
= 390 234
imp 387 391
imp 381 392
all 393
all 394
* 54 224
+ 396 54
+ 397 96
= 398 8
+ 55 397
+ 51 96
+ 400 401
= 402 234
imp 399 403
imp 381 404
all 405
all 406
all 407
+ 55 111
+ 409 401
= 410 234
imp 228 411
imp 381 412
all 413
all 414
all 415
all 416
+ 54 224
= 418 20
+ 409 232
= 420 234
imp 228 421
imp 419 422
all 423
all 424
all 425
all 426
all 427
spec 243 54 264
spec 428 1 429
spec 417 344 430
spec 408 347 431
spec 395 54 432
spec 380 340 433
spec 366 0 434
spec 3 54 264
mp 353 435 436
+ 54 54
= 438 339
+ 55 54
+ 51 54
+ 440 441
+ 55 339
= 442 443
imp 439 444
imp 353 445
= 438 8
= 442 376
imp 447 448
imp 353 449
all 450
= 442 234
imp 447 452
imp 381 453
all 454
all 455
+ 54 96
= 457 8
+ 440 401
= 459 234
imp 458 460
imp 381 461
all 462
all 463
all 464
spec 417 54 430
spec 465 54 466
spec 456 54 467
spec 451 339 468
spec 446 8 469
mp 353 470 436
= 438 0
s 352
= 473 147
refl 473
law 475
subst 474 352 54 436 476
addS 54 1
law 478
subst 472 473 339 477 479
mp 439 471 480
mp 351 437 481
= 54 348
= 256 345
+ 338 355
= 275 485
= 54 0
+ 485 0
= 283 488
imp 487 489
imp 486 490
= 294 8
= 297 11
imp 487 493
imp 492 494
all 495
= 314 8
+ 314 20
= 498 11
imp 204 499
imp 497 500
all 501
all 502
spec 211 256 264
spec 503 54 504
spec 496 345 505
spec 491 348 506
= 275 0
+ 51 344
+ 346 1
+ 55 510
+ 509 511
+ 344 510
= 513 344
+ 1 54
= 515 54
+ 216 1
+ 355 517
= 518 355
+ 51 355
+ 55 517
+ 520 521
= 522 360
imp 519 523
imp 516 524
+ 369 1
+ 368 526
= 527 8
+ 51 368
+ 55 526
+ 529 530
= 531 376
imp 528 532
imp 516 533
all 534
= 515 20
+ 384 1
+ 383 537
= 538 8
+ 51 383
+ 55 537
+ 540 541
= 542 234
imp 539 543
imp 536 544
all 545
all 546
+ 51 397
+ 55 96
+ 548 549
= 550 234
imp 399 551
imp 536 552
all 553
all 554
all 555
+ 51 111
+ 557 549
= 558 234
imp 228 559
imp 536 560
all 561
all 562
all 563
all 564
+ 1 224
= 566 20
+ 557 232
= 568 234
imp 228 569
imp 567 570
all 571
all 572
all 573
all 574
all 575
spec 243 1 264
spec 576 54 577
spec 565 344 578
spec 556 510 579
spec 547 54 580
spec 535 344 581
spec 525 0 582
spec 6 54 264
mp 516 583 584
+ 51 1
+ 440 586
= 587 440
imp 353 588
imp 353 589
= 352 8
= 587 376
imp 591 592
imp 353 593
all 594
= 587 234
imp 591 596
imp 381 597
all 598
all 599
spec 465 1 466
spec 600 54 601
spec 595 54 602
spec 590 8 603
mp 353 604 436
mp 353 605 436
mp 514 585 606
= 0 511
= 255 509
+ 346 355
= 245 610
+ 610 0
= 275 612
imp 88 613
imp 611 614
= 293 8
= 294 11
imp 204 617
imp 616 618
all 619
= 313 8
+ 313 20
= 622 11
imp 204 623
imp 621 624
all 625
all 626
spec 211 255 264
spec 627 0 628
spec 620 509 629
spec 615 511 630
= 245 0
+ 338 1
+ 51 633
+ 634 348
+ 633 347
= 636 344
+ 1 1
= 638 1
+ 354 1
+ 640 356
= 641 355
+ 51 640
+ 643 361
= 644 520
imp 642 645
imp 639 646
+ 367 1
+ 648 370
= 649 8
+ 51 648
+ 651 374
+ 51 8
= 652 653
imp 650 654
imp 639 655
all 656
= 638 20
+ 382 1
+ 659 385
= 660 8
+ 51 659
+ 662 389
= 663 234
imp 661 664
imp 658 665
all 666
all 667
+ 396 1
+ 669 96
= 670 8
+ 51 669
+ 672 401
= 673 234
imp 671 674
imp 658 675
all 676
all 677
all 678
+ 557 401
= 680 234
imp 228 681
imp 658 682
all 683
all 684
all 685
all 686
spec 576 1 577
spec 687 633 688
spec 679 347 689
spec 668 1 690
spec 657 344 691
spec 647 0 692
spec 3 1 264
mp 639 693 694
+ 55 1
+ 696 441
= 697 440
imp 516 698
imp 353 699
= 515 8
= 697 376
imp 701 702
imp 353 703
all 704
= 697 234
imp 701 706
imp 381 707
all 708
all 709
+ 1 96
= 711 8
+ 696 401
= 713 234
imp 712 714
imp 381 715
all 716
all 717
all 718
spec 417 1 430
spec 719 54 720
spec 710 54 721
spec 705 54 722
spec 700 8 723
mp 353 724 436
mp 516 725 584
mp 637 695 726
= 8 634
+ 346 640
= 20 729
+ 729 0
= 245 731
imp 487 732
imp 730 733
= 293 11
imp 487 735
imp 203 736
all 737
= 111 8
= 117 11
imp 204 740
imp 739 741
all 742
all 743
spec 211 8 264
spec 744 54 745
spec 738 634 746
spec 734 348 747
= 0 729
= 729 0
+ 1 8
spec 6 8 264
+ 1 633
+ 1 640
= 754 5
= 640 0
+ 8 1
add0 8
law 758
= 640 2
spec 56 8 264
refl 633
law 762
subst 760 338 8 761 763
subst 756 757 8 759 764
refl 753
law 766
subst 755 633 8 765 767
+ 0 640
= 729 769
spec 52 0 264
refl 634
law 772
subst 770 51 1 771 773
subst 750 753 751 768 774
subst 750 751 8 752 775
subst 749 634 8 776 773
mp 728 748 777
= 54 347
+ 346 0
= 54 780
imp 487 781
spec 221 0 264
spec 220 54 783
spec 782 347 784
= 54 54
= 54 217
imp 487 787
+ 369 0
= 8 789
imp 88 790
all 791
spec 221 8 264
spec 792 54 793
spec 788 54 794
refl 54
law 796
mp 786 795 797
mp 779 785 798
mp 483 778 799
subst 632 635 509 727 800
mp 609 631 801
+ 338 517
= 0 803
= 803 0
add0 0
law 806
+ 0 510
+ 8 517
= 809 11
= 517 0
add0 1
law 812
= 517 2
spec 52 8 264
refl 510
law 816
subst 814 346 1 815 817
subst 811 638 1 813 818
refl 808
law 820
subst 810 510 1 819 821
+ 0 517
= 803 823
spec 56 0 264
refl 511
law 826
subst 824 55 0 825 827
subst 805 808 2 822 828
subst 805 2 0 807 829
subst 804 511 0 830 827
mp 608 802 831
subst 508 512 345 607 832
mp 484 507 833
= 352 0
+ 51 510
+ 348 836
+ 347 510
= 838 347
+ 356 517
= 840 356
+ 51 517
+ 361 842
= 843 361
imp 841 844
imp 639 845
+ 370 526
= 847 8
+ 51 526
+ 374 849
= 850 653
imp 848 851
imp 639 852
all 853
+ 385 537
= 855 8
+ 51 537
+ 389 857
= 858 234
imp 856 859
imp 658 860
all 861
all 862
* 1 224
+ 864 54
+ 865 96
= 866 8
+ 51 865
+ 868 401
= 869 234
imp 867 870
imp 658 871
all 872
all 873
all 874
spec 687 347 688
spec 875 510 876
spec 863 1 877
spec 854 347 878
spec 846 0 879
mp 639 880 694
+ 441 586
= 882 441
imp 353 883
imp 639 884
= 882 653
imp 591 886
imp 639 887
all 888
= 882 234
imp 591 890
imp 658 891
all 892
all 893
+ 441 401
= 895 234
imp 458 896
imp 658 897
all 898
all 899
all 900
spec 687 54 688
spec 901 1 902
spec 894 1 903
spec 889 54 904
spec 885 8 905
mp 639 906 694
mp 353 907 436
mp 839 881 908
= 1 836
+ 346 356
= 54 911
= 1 0
+ 911 0
= 352 914
imp 913 915
imp 912 916
= 54 8
= 352 11
imp 913 919
imp 918 920
all 921
+ 54 20
= 923 11
imp 204 924
imp 918 925
all 926
all 927
spec 211 54 264
spec 928 1 929
spec 922 348 930
spec 917 836 931
mp 483 932 799
= 1 510
= 1 780
imp 913 935
spec 220 1 783
spec 936 510 937
= 1 1
= 1 217
imp 913 940
spec 792 1 793
spec 941 1 942
refl 1
law 944
mp 939 943 945
mp 934 938 946
mp 910 933 947
subst 835 837 348 909 948
spec 214 1 264
subst 487 352 348 949 950
mp 483 834 951
subst 343 349 341 482 952
refl 328
law 954
subst 342 328 341 953 955
+ 341 836
+ 340 510
= 958 340
+ 358 517
= 960 358
+ 363 842
= 962 363
imp 961 963
imp 353 964
+ 367 339
+ 966 526
= 967 8
+ 55 966
+ 969 849
= 970 376
imp 968 971
imp 353 972
all 973
+ 382 339
+ 975 537
= 976 8
+ 55 975
+ 978 857
= 979 234
imp 977 980
imp 381 981
all 982
all 983
+ 396 339
+ 985 96
= 986 8
+ 55 985
+ 988 401
= 989 234
imp 987 990
imp 381 991
all 992
all 993
all 994
spec 417 340 430
spec 995 510 996
spec 984 54 997
spec 974 340 998
spec 965 0 999
mp 353 1000 436
+ 339 1
= 1002 339
+ 443 586
= 1004 443
imp 1003 1005
imp 353 1006
= 1002 8
= 1004 376
imp 1008 1009
imp 353 1010
all 1011
= 1004 234
imp 1008 1013
imp 381 1014
all 1015
all 1016
+ 339 96
= 1018 8
+ 443 401
= 1020 234
imp 1019 1021
imp 381 1022
all 1023
all 1024
all 1025
spec 417 339 430
spec 1026 1 1027
spec 1017 54 1028
spec 1012 339 1029
spec 1007 8 1030
mp 353 1031 436
spec 3 339 264
mp 1003 1032 1033
mp 959 1001 1034
= 329 341
+ 338 358
= 276 1037
+ 1037 0
= 336 1039
imp 913 1040
imp 1038 1041
= 295 8
+ 295 1
= 1044 11
imp 913 1045
imp 1043 1046
all 1047
= 315 8
+ 315 20
= 1050 11
imp 204 1051
imp 1049 1052
all 1053
all 1054
spec 211 329 264
spec 1055 1 1056
spec 1048 341 1057
spec 1042 836 1058
= 276 0
+ 54 256
+ 54 275
= 1062 0
+ 348 345
+ 347 344
= 1065 340
+ 356 355
= 1067 358
+ 361 360
= 1069 363
imp 1068 1070
imp 516 1071
+ 370 368
= 1073 8
+ 374 373
= 1075 376
imp 1074 1076
imp 516 1077
all 1078
+ 385 383
= 1080 8
+ 389 388
= 1082 234
imp 1081 1083
imp 536 1084
all 1085
all 1086
+ 868 549
= 1088 234
imp 867 1089
imp 536 1090
all 1091
all 1092
all 1093
spec 565 347 578
spec 1094 344 1095
spec 1087 54 1096
spec 1079 340 1097
spec 1072 0 1098
mp 516 1099 584
+ 441 440
= 1101 443
imp 439 1102
imp 516 1103
= 1101 376
imp 447 1105
imp 516 1106
all 1107
= 1101 234
imp 447 1109
imp 536 1110
all 1111
all 1112
+ 441 549
= 1114 234
imp 458 1115
imp 536 1116
all 1117
all 1118
all 1119
spec 565 54 578
spec 1120 54 1121
spec 1113 54 1122
spec 1108 339 1123
spec 1104 8 1124
mp 516 1125 584
mp 439 1126 480
mp 1066 1100 1127
= 1062 914
imp 508 1129
imp 912 1130
= 294 0
+ 54 294
= 1133 11
imp 1132 1134
imp 918 1135
all 1136
spec 928 256 929
spec 1137 348 1138
spec 1131 345 1139
mp 483 1140 799
mp 484 1141 833
subst 1063 1064 341 1128 1142
spec 214 256 264
subst 1060 1061 341 1143 1144
mp 1036 1059 1145
mp 910 1146 947
subst 337 957 341 1035 1147
subst 337 341 328 956 1148
mp 334 335 1149
intro 1150
mp 292 332 1151
+ 275 0
= 1153 245
imp 1154 83
all 1155
imp 1156 83
+ 294 0
= 1158 293
imp 1159 83
all 1160
imp 1161 83
+ 293 8
= 302 1163
imp 1164 83
all 1165
imp 1166 83
imp 270 1167
imp 1162 1168
+ 314 0
= 1170 313
imp 1171 83
all 1172
imp 1173 83
+ 498 0
+ 313 8
= 1175 1176
imp 1177 83
all 1178
imp 1179 83
imp 92 1180
imp 1174 1181
all 1182
+ 224 54
+ 1184 111
+ 1185 0
= 1186 96
imp 1187 83
all 1188
imp 1189 83
+ 1185 20
+ 1191 0
= 1192 119
imp 1193 83
all 1194
imp 1195 83
imp 92 1196
imp 1190 1197
all 1198
all 1199
spec 128 256 264
spec 1200 255 1201
spec 1183 54 1202
spec 1169 0 1203
= 1158 8
imp 1205 83
all 1206
imp 1207 83
imp 508 1208
spec 94 256 264
spec 1209 255 1210
mp 257 1211 264
mp 1157 1204 1212
mp 270 1213 264
mp 288 1152 1214
mp 281 282 1215
intro 1216
mp 271 274 1217
mp 263 266 1218
= 10 1
imp 1220 83
all 1221
imp 1222 83
imp 1223 83
spec 201 0 264
spec 200 1 1225
= 213 1
imp 1227 83
all 1228
imp 1229 83
spec 143 1 264
= 213 9
imp 1232 83
all 1233
imp 1234 83
= 213 130
imp 1236 83
all 1237
imp 1238 83
imp 166 270
imp 1239 1240
= 213 20
imp 1242 83
all 1243
imp 1244 83
imp 92 270
imp 1245 1246
all 1247
spec 109 54 264
spec 1248 147 1249
spec 1241 1 1250
= 213 147
spec 1233 0 264
+ 54 8
= 1254 0
+ 55 347
= 0 9
= 9 0
+ 348 511
+ 361 521
+ 55 356
= 1260 1261
imp 841 1262
imp 516 1263
+ 374 530
= 1265 376
imp 848 1266
imp 516 1267
all 1268
+ 389 541
= 1270 234
imp 856 1271
imp 536 1272
all 1273
all 1274
spec 1094 510 1095
spec 1275 54 1276
spec 1269 347 1277
spec 1264 0 1278
mp 516 1279 584
mp 839 1280 908
= 1254 914
imp 88 1282
imp 912 1283
spec 928 0 929
spec 927 348 1285
spec 1284 511 1286
mp 483 1287 799
mp 608 1288 831
subst 1255 1259 1256 1281 1289
spec 214 0 264
subst 1258 213 1256 1290 1291
refl 147
law 1293
subst 1257 147 1256 1292 1294
mp 483 1287 951
mp 608 1296 831
subst 1255 1259 1256 1281 1297
subst 1255 1256 147 1295 1298
mp 1252 1253 1299
intro 1300
mp 1235 1251 1301
mp 1223 1302 264
mp 1230 1231 1303
intro 1304
mp 1224 1226 1305
mp 86 1219 1306
intro 1307
s 245
+ 1309 0
= 1310 245
imp 1311 83
all 1312
imp 1313 83
imp 1314 83
s 293
+ 1316 0
= 1317 8
imp 1318 83
all 1319
imp 1320 83
imp 1321 83
= 11 293
imp 1323 83
all 1324
imp 1325 83
imp 1322 1326
spec 201 255 264
spec 1327 255 1328
spec 143 255 264
= 1310 1309
imp 1331 83
all 1332
imp 1333 83
= 1317 1316
imp 1335 83
all 1336
imp 1337 83
imp 1321 1321
imp 1338 1339
s 313
+ 1341 0
= 1342 20
imp 1343 83
all 1344
imp 1345 83
= 1342 8
imp 1347 83
all 1348
imp 1349 83
imp 92 1350
imp 1346 1351
all 1352
s 255
spec 109 1354 264
spec 1353 1354 1355
spec 1340 255 1356
+ 1354 1
= 1358 1354
spec 1332 1 264
+ 1309 1
= 1361 0
+ 51 340
= 0 1309
= 1309 0
+ 54 255
+ 54 245
= 1367 0
+ 348 509
+ 361 520
+ 51 358
= 1370 1371
imp 1068 1372
imp 639 1373
+ 374 529
= 1375 653
imp 1074 1376
imp 639 1377
all 1378
+ 389 540
= 1380 234
imp 1081 1381
imp 658 1382
all 1383
all 1384
spec 875 344 876
spec 1385 1 1386
spec 1379 340 1387
spec 1374 0 1388
mp 639 1389 694
mp 1066 1390 1127
= 1367 914
imp 632 1392
imp 912 1393
= 293 0
+ 54 293
= 1396 11
imp 1395 1397
imp 918 1398
all 1399
spec 928 255 929
spec 1400 348 1401
spec 1394 509 1402
mp 483 1403 799
mp 609 1404 801
subst 1368 1369 1363 1391 1405
spec 214 255 264
subst 1365 1366 1363 1406 1407
refl 1354
law 1409
subst 1364 1354 1363 1408 1410
+ 1363 836
+ 1371 842
= 1413 1371
imp 961 1414
imp 639 1415
+ 51 966
+ 1417 849
= 1418 653
imp 968 1419
imp 639 1420
all 1421
+ 51 975
+ 1423 857
= 1424 234
imp 977 1425
imp 658 1426
all 1427
all 1428
+ 51 985
+ 1430 401
= 1431 234
imp 987 1432
imp 658 1433
all 1434
all 1435
all 1436
spec 687 340 688
spec 1437 510 1438
spec 1429 1 1439
spec 1422 340 1440
spec 1416 0 1441
mp 639 1442 694
mp 959 1443 1034
= 1354 1363
+ 346 358
= 1309 1446
+ 1446 0
= 1361 1448
imp 913 1449
imp 1447 1450
= 1316 8
+ 1316 1
= 1453 11
imp 913 1454
imp 1452 1455
all 1456
= 1341 8
+ 1341 20
= 1459 11
imp 204 1460
imp 1458 1461
all 1462
all 1463
spec 211 1354 264
spec 1464 1 1465
spec 1457 1363 1466
spec 1451 836 1467
mp 1445 1468 1408
mp 910 1469 947
subst 1362 1412 1363 1444 1470
subst 1362 1363 1354 1411 1471
mp 1359 1360 1472
intro 1473
mp 1334 1357 1474
mp 1314 1475 264
mp 1314 1330 1476
intro 1477
mp 1315 1329 1478
mp 254 264 1479
mp 257 1308 1480
intro 1481
imp 259 83
imp 258 1483
mp 259 264 264
intro 1485
intro 1486
mp 1484 264 1487
intro 1488
dne 1489
mp 259 1482 1490
intro 1491
mp 258 264 264
intro 1493
intro 1494
mp 1484 264 1495
intro 1496
dne 1497
mp 258 1492 1498
intro 1499
imp 1484 83
+ 293 0
= 1502 293
imp 1503 83
all 1504
imp 1505 83
imp 1506 251
imp 1506 145
imp 1508 83
imp 1507 1509
imp 1510 83
imp 1511 1326
= 28 313
imp 1513 83
all 1514
imp 1515 83
imp 1516 1323
+ 313 0
= 1518 20
imp 1519 83
all 1520
imp 1521 83
imp 1522 145
imp 1523 83
imp 1517 1524
imp 1525 83
= 11 313
imp 1527 83
all 1528
imp 1529 83
imp 1526 1530
all 1531
spec 190 255 264
spec 1532 255 1533
spec 1512 0 1534
mp 1501 1535 264
mp 249 1500 1536
intro 1537
gen 1538
gen 1539
intro 1540
v n7
* 1542 8
+ 1543 224
* 223 8
+ 1545 111
+ 1544 1546
= 1547 0
* 225 0
+ 1549 227
+ 1542 223
* 1551 8
+ 224 111
+ 1552 1553
= 1554 0
+ 70 227
* 96 8
+ 1557 1553
+ 1557 0
= 1558 1559
refl 1556
law 1561
subst 1560 227 8 264 1562
+ 64 1553
= 1554 1564
refl 1550
law 1566
subst 1565 225 20 264 1567
subst 1555 1556 234 1563 1568
* 0 224
* 0 223
+ 96 111
+ 1571 1572
+ 1570 1573
= 0 1554
+ 1570 1571
+ 1576 1572
* 8 223
* 8 1542
+ 1578 1579
+ 1580 0
+ 1579 0
+ 1578 1582
= 1581 1583
* 20 1542
+ 1585 8
+ 1586 0
+ 1585 11
= 1587 1588
all 1589
spec 26 1570 264
spec 1590 1571 1591
spec 1584 1572 1592
+ 1576 227
+ 1580 1553
= 1595 1581
+ 224 0
+ 0 224
= 1597 1598
spec 18 111 264
spec 1599 96 1600
refl 1594
law 1602
subst 1596 227 1572 1601 1603
+ 0 1553
= 1554 1605
= 1552 0
+ 224 223
* 1608 0
+ 223 1542
* 1610 8
= 1611 0
+ 231 229
+ 1545 1543
= 1614 0
+ 1570 229
+ 1578 1543
+ 1578 0
= 1617 1618
* 1542 0
* 0 1542
= 1620 1621
spec 66 223 264
spec 1622 0 1623
refl 1616
law 1625
subst 1619 229 1571 1624 1626
+ 0 1543
= 1614 1628
= 229 1571
spec 66 224 264
spec 1630 0 1631
refl 1613
law 1633
subst 1629 231 1570 1632 1634
subst 1615 1616 1576 1627 1635
* 1610 0
+ 229 1620
= 1637 1638
+ 1542 8
* 1640 0
+ 1620 59
= 1641 1642
all 1643
spec 80 224 264
spec 1644 223 1645
spec 1639 0 1646
subst 1612 1613 1576 1636 1647
= 1552 64
+ 1542 0
+ 0 1542
= 1650 1651
spec 18 223 264
spec 1652 224 1653
refl 1549
law 1655
subst 1649 225 1608 1654 1656
subst 1607 1609 1576 1648 1657
subst 1606 1549 1576 1658 1567
subst 1555 1594 1577 1604 1659
subst 1555 1577 1574 1593 1660
subst 1575 1550 1574 1661 1567
+ 1571 111
+ 1570 96
+ 1663 1664
+ 1579 224
+ 1578 111
+ 1666 1667
= 1668 0
+ 1570 1572
+ 1571 1670
+ 1579 1618
= 1672 1583
v n8
* 20 1674
+ 1675 11
+ 1675 0
+ 8 1677
= 1676 1678
all 1679
spec 37 1571 264
spec 1680 1570 1681
spec 1673 1572 1682
+ 111 1664
+ 1571 1684
+ 224 1667
+ 1579 1686
= 1687 1582
= 1686 0
+ 1570 227
+ 1578 1553
= 1691 1618
refl 1690
law 1693
subst 1692 227 1572 1601 1694
+ 224 1618
+ 1578 1597
= 1696 1697
+ 223 11
+ 223 0
+ 8 1700
= 1699 1701
all 1702
spec 37 111 264
spec 1703 1570 1704
spec 1698 96 1705
subst 1689 1690 1670 1695 1706
refl 1685
law 1708
subst 1688 1684 1670 1707 1709
+ 1666 0
+ 1579 1597
= 1711 1712
+ 1675 8
+ 1714 0
= 1715 1676
all 1716
spec 26 1571 264
spec 1717 111 1718
spec 1713 1664 1719
subst 1669 1685 1671 1710 1720
subst 1669 1671 1574 1683 1721
+ 1663 232
+ 1666 1546
= 1724 1711
+ 0 111
= 1546 1726
refl 232
law 1728
subst 1727 231 1570 1632 1729
refl 1723
law 1731
subst 1725 232 1664 1730 1732
+ 0 1546
= 1547 1734
= 1544 1598
refl 230
law 1737
subst 1736 229 1571 1624 1738
refl 233
law 1740
subst 1735 230 1663 1739 1741
subst 1548 1723 1665 1733 1742
subst 1548 1665 1574 1722 1743
subst 1548 1574 1550 1662 1744
subst 1548 1550 234 1569 1745
intro 1746
intro 1747
gen 1748
gen 1749
gen 1750
gen 1751
gen 1752
gen 1753
gen 1754
mp 244 1541 1755
intro 1756
+ 369 8
= 0 1758
= 1758 0
spec 6 0 264
= 1758 16
spec 52 20 264
refl 217
law 1764
subst 1762 216 1 1763 1765
subst 1760 5 0 1761 1766
subst 1759 217 0 1767 1765
subst 204 0 217 1768 264
intro 1769
gen 1770
gen 1771
gen 1772
mp 222 1757 1773
intro 1774
+ 0 54
spec 18 0 264
spec 17 54 1777
= 0 255
= 255 0
s 2
s 757
= 1782 147
refl 1781
law 1784
subst 1783 2 0 807 1785
addS 0 1
law 1787
subst 1780 1781 147 1786 1788
refl 1776
law 1790
subst 1779 1776 147 1789 1791
subst 1258 1776 213 1778 1792
gen 1793
mp 215 1775 1794
intro 1795
= 227 0
+ 8 20
+ 20 96
= 1799 28
refl 1798
law 1801
subst 1800 20 0 264 1802
+ 0 96
= 227 1804
refl 205
law 1806
subst 1805 96 8 264 1807
subst 1797 1798 11 1803 1808
intro 1809
intro 1810
gen 1811
gen 1812
gen 1813
gen 1814
mp 212 1796 1815
intro 1816
imp 158 83
spec 197 0 264
spec 196 8 1819
mp 1818 1820 264
mp 166 264 1821
intro 1822
dne 1823
intro 1824
gen 1825
gen 1826
mp 202 1817 1827
intro 1828
= 0 8
imp 1830 83
spec 169 0 264
spec 168 8 1832
imp 105 83
imp 1834 187
spec 160 8 264
spec 1835 0 1836
mp 154 1837 264
mp 158 1833 1838
imp 204 105
spec 94 8 264
spec 1840 0 1841
refl 0
law 1843
subst 1830 0 8 264 1844
mp 88 1842 1845
mp 92 264 1846
intro 1847
mp 1831 1839 1848
intro 1849
gen 1850
gen 1851
mp 198 1829 1852
intro 1853
imp 101 83
= 16 20
spec 185 8 264
= 1798 0
mp 179 264 264
intro 1859
intro 1860
mp 182 264 1861
intro 1862
dne 1863
= 112 8
imp 1865 83
all 1866
imp 1867 83
imp 1868 83
= 11 111
imp 1870 83
all 1871
imp 1872 83
imp 1869 1873
spec 160 20 264
spec 1874 8 1875
mp 1855 1876 264
mp 178 1864 1877
spec 17 8 1777
subst 1858 11 20 1878 1879
mp 1856 1857 1880
intro 1881
mp 187 264 1882
intro 1883
mp 180 264 264
intro 1885
intro 1886
mp 182 264 1887
intro 1888
dne 1889
mp 101 1890 264
subst 1830 0 1 1891 1844
spec 86 20 264
subst 1873 1 0 1892 1893
mp 187 264 1894
intro 1895
mp 1855 1884 1896
intro 1897
dne 1898
intro 1899
gen 1900
gen 1901
gen 1902
mp 191 1854 1903
intro 1904
= 131 20
imp 1906 83
all 1907
imp 1908 83
spec 143 8 264
s 96
+ 1911 0
= 1912 20
imp 1913 83
all 1914
imp 1915 83
= 1912 8
imp 1917 83
all 1918
imp 1919 83
imp 92 1920
imp 1916 1921
s 111
+ 1923 0
= 1924 20
imp 1925 83
all 1926
imp 1927 83
= 1924 8
imp 1929 83
all 1930
imp 1931 83
imp 92 1932
imp 1928 1933
all 1934
spec 109 9 264
spec 1935 0 1936
spec 1922 8 1937
imp 204 83
imp 1939 1920
imp 105 1940
spec 169 8 264
spec 1941 0 1942
mp 92 1943 264
mp 162 1944 264
mp 166 1938 1945
mp 158 1946 264
mp 1909 1910 1947
intro 1948
dne 1949
intro 1950
intro 1951
gen 1952
gen 1953
mp 174 1905 1954
intro 1955
spec 152 0 264
mp 146 1957 264
= 1924 96
imp 1959 83
all 1960
imp 1961 83
spec 1960 0 264
+ 1923 8
= 1964 0
= 0 96
= 0 117
refl 119
law 1968
subst 1967 119 20 264 1969
refl 20
law 1971
subst 1966 20 119 1970 1972
= 1964 112
= 0 20
refl 8
law 1976
subst 1975 8 147 264 1977
+ 54 1804
+ 96 147
+ 111 9
= 0 1981
= 1981 0
+ 96 213
+ 111 1254
= 1985 0
+ 54 97
+ 111 8
+ 54 1988
= 1989 213
= 112 1726
spec 18 96 264
spec 1991 0 1992
refl 1987
law 1994
subst 1990 97 1804 1993 1995
+ 111 213
+ 54 112
= 1997 1998
+ 224 11
+ 8 1597
= 2000 2001
all 2002
spec 37 96 264
spec 2003 54 2004
spec 1999 0 2005
subst 1986 1987 1979 1996 2006
= 1981 112
refl 1980
law 2009
subst 2008 147 213 1793 2010
subst 1983 1984 1979 2007 2011
subst 1982 1980 1979 2012 2010
+ 457 0
+ 54 111
+ 2015 8
= 2016 0
+ 2015 0
= 2018 1998
+ 1254 0
+ 54 11
= 2020 2021
all 2022
spec 26 54 264
spec 2023 96 2024
spec 2019 0 2025
subst 2017 1987 1979 1996 2026
= 1964 16
= 1923 0
spec 1991 54 1992
= 0 313
= 313 0
+ 96 1
s 2033
+ 111 1
s 2035
= 2036 147
add0 96
law 2038
refl 2034
law 2040
subst 2037 2033 96 2039 2041
addS 96 1
law 2043
subst 2032 2034 1911 2042 2044
refl 293
law 2046
subst 2031 293 1911 2045 2047
subst 2029 293 457 2030 2048
refl 1912
law 2050
subst 2028 1911 457 2049 2051
subst 1965 2014 1979 2027 2052
subst 1965 1979 1980 2013 2053
subst 1974 147 8 1978 2054
subst 1965 119 20 1973 2055
mp 1913 1963 2056
intro 2057
mp 1962 264 2058
intro 2059
gen 2060
mp 150 1958 2061
intro 2062
dne 2063
mp 1916 264 2064
intro 2065
= 96 0
= 96 97
subst 1830 0 1 264 1844
= 0 2033
+ 20 1
add0 20
law 2072
refl 2071
law 2074
subst 2070 2071 20 2073 2075
subst 2068 1 0 2069 2076
subst 2067 28 8 264 2077
mp 40 264 2078
intro 2079
dne 2080
mp 1916 264 2081
intro 2082
mp 146 2066 2083
intro 2084
dne 2085
mp 1916 264 2086
intro 2087
gen 2088
mp 91 264 2089
intro 2090
dne 2091
intro 2092
intro 2093
gen 2094
gen 2095
mp 170 1956 2096
intro 2097
= 11 130
imp 2099 83
all 2100
imp 2101 83
imp 199 2102
all 2103
imp 160 2104
all 2105
imp 86 83
imp 2107 263
all 2108
ind 160
spec 86 0 264
mp 86 264 2111
intro 2112
dne 2113
intro 2114
gen 2115
mp 2109 2110 2116
= 28 1911
imp 2118 83
all 2119
imp 2120 83
= 11 1923
imp 2122 83
all 2123
imp 2124 83
spec 137 0 264
spec 136 20 2126
spec 1874 0 264
= 1924 9
imp 2129 83
all 2130
imp 2131 83
imp 1868 2132
spec 137 20 264
spec 2133 0 2134
mp 105 2135 264
subst 1932 147 8 1978 2136
mp 1916 264 2137
intro 2138
mp 1834 2128 2139
mp 187 2127 2140
subst 2125 147 8 1978 2141
mp 2121 264 2142
intro 2143
gen 2144
mp 150 1958 2145
intro 2146
dne 2147
mp 2102 264 2148
intro 2149
= 11 1911
imp 2151 83
all 2152
imp 2153 83
spec 86 9 264
subst 2154 1 0 2069 2155
mp 2102 264 2156
intro 2157
mp 146 2150 2158
intro 2159
dne 2160
intro 2161
gen 2162
intro 2163
gen 2164
mp 2106 2117 2165
mp 161 2098 2166
intro 2167
= 147 1
imp 2169 83
= 9 147
imp 2171 83
all 2172
imp 2173 83
imp 2170 2174
imp 152 2175
all 2176
imp 939 83
= 1 147
imp 2179 83
all 2180
imp 2181 83
imp 2178 2182
ind 152
mp 939 264 945
intro 2185
dne 2186
intro 2187
mp 2183 2184 2188
= 147 147
spec 2172 0 264
mp 2190 2191 1294
intro 2192
intro 2193
intro 2194
gen 2195
mp 2177 2189 2196
mp 153 2168 2197
intro 2198
nz 0
law 2200
+ 8 147
= 2202 757
+ 0 9
= 2204 2
= 9 1
imp 2205 2206
+ 0 130
= 2208 16
= 130 8
imp 2209 2210
all 2211
spec 49 147 264
spec 2212 1 2213
spec 2207 8 2214
+ 20 9
= 2216 0
+ 130 8
= 2218 0
= 0 2071
refl 757
law 2221
subst 2220 757 8 759 2222
subst 2219 8 757 2223 264
+ 54 16
= 0 2218
+ 923 8
= 2227 0
+ 54 21
= 2229 213
= 28 45
spec 18 8 264
spec 2231 0 2232
refl 2021
law 2234
subst 2230 11 16 2233 2235
+ 923 0
+ 54 28
= 2237 2238
spec 2023 8 2024
spec 2239 0 2240
subst 2228 2021 2225 2236 2241
= 2218 16
= 130 0
spec 2231 54 2232
= 0 245
s 2071
= 2247 147
refl 1782
law 2249
subst 2248 757 8 759 2250
addS 8 1
law 2252
subst 632 1782 9 2251 2253
refl 255
law 2255
subst 2246 255 9 2254 2256
subst 2244 255 1254 2245 2257
refl 10
law 2259
subst 2243 9 1254 2258 2260
subst 2219 2020 2225 2242 2261
subst 2226 10 2225 2262 2260
+ 8 213
+ 20 1254
= 2265 0
+ 20 213
= 2267 2238
+ 96 11
+ 8 97
= 2269 2270
all 2271
spec 37 8 264
spec 2272 54 2273
spec 2268 0 2274
subst 2266 2021 2225 2236 2275
= 2216 28
refl 2202
law 2278
subst 2277 147 213 1793 2279
subst 2217 2264 2225 2276 2280
subst 2217 2225 10 2263 2281
subst 2217 10 757 2224 2282
mp 2203 2215 2283
mp 2169 2201 2284
mp 83 264 2285
intro 2286
gen 2287
mp 141 264 2288
intro 2289
dne 2290
intro 2291
gen 2292
mp 144 2199 2293
intro 2294
= 1912 130
imp 2296 83
all 2297
imp 2298 83
spec 2297 0 264
+ 1911 8
= 2301 147
= 0 119
refl 28
law 2304
subst 2303 28 8 264 2305
subst 1975 8 28 2306 1977
= 2301 0
+ 54 45
s 28
s 119
= 0 2311
= 2311 0
+ 45 54
+ 8 96
+ 2315 54
= 2316 0
+ 0 923
= 2264 2021
spec 37 0 264
spec 36 54 2320
spec 2319 20 2321
+ 0 245
+ 8 293
= 2324 11
= 97 1804
spec 18 20 264
spec 2326 54 2327
refl 2323
law 2329
subst 2325 245 923 2328 2330
+ 2315 0
= 2332 2270
spec 26 0 264
spec 25 20 2334
spec 2333 54 2335
subst 2317 2323 2318 2331 2336
subst 2317 2318 2309 2322 2337
s 45
= 0 2316
+ 45 1
s 2341
+ 2315 1
s 2343
= 2344 147
add0 45
law 2346
refl 2342
law 2348
subst 2345 2341 45 2347 2349
addS 45 1
law 2351
subst 2317 2342 2339 2350 2352
refl 2314
law 2354
subst 2340 2314 2339 2353 2355
= 2311 147
spec 2326 0 2327
refl 2310
law 2359
subst 2357 28 45 2358 2360
subst 2313 2339 2314 2356 2361
subst 2313 2314 2309 2338 2362
subst 2312 2310 2309 2363 2360
+ 457 8
= 2365 0
+ 54 119
= 2367 213
refl 2238
law 2369
subst 2368 28 45 2358 2370
= 2014 1987
spec 2023 20 2024
spec 2372 0 2373
subst 2366 2238 2309 2371 2374
= 2301 16
= 1911 0
= 0 293
= 2034 147
refl 2247
law 2380
subst 2379 2071 20 2073 2381
addS 20 1
law 2383
subst 1395 2247 130 2382 2384
refl 245
law 2386
subst 2378 245 130 2385 2387
subst 2377 245 923 2328 2388
refl 131
law 2390
subst 2376 130 923 2389 2391
subst 2308 2237 2309 2375 2392
subst 2308 2309 2310 2364 2393
subst 2302 28 8 2307 2394
mp 132 2300 2395
intro 2396
mp 2299 264 2397
intro 2398
gen 2399
mp 91 264 2400
intro 2401
dne 2402
intro 2403
gen 2404
gen 2405
mp 138 2295 2406
intro 2407
+ 224 96
+ 2409 0
= 2410 117
imp 2411 83
all 2412
imp 2413 83
+ 223 111
+ 2415 0
= 2416 2409
imp 2417 83
all 2418
imp 2419 83
+ 2409 11
= 2421 117
spec 2418 11 264
+ 2415 21
= 2424 1804
+ 224 8
= 0 224
+ 223 20
= 0 2428
refl 2426
law 2430
subst 2429 2426 111 264 2431
refl 111
law 2433
subst 2427 111 2426 2432 2434
+ 2428 0
= 2424 2436
= 0 1988
refl 97
law 2439
subst 2438 97 20 264 2440
subst 1966 20 97 2441 1972
= 2424 0
+ 96 224
+ 8 2444
+ 0 2445
+ 2426 97
+ 2428 1988
= 0 2448
= 2448 0
+ 8 224
+ 2451 1804
+ 20 223
+ 8 111
+ 2453 2454
= 2455 0
+ 0 2444
+ 8 2457
spec 2272 0 2273
spec 35 2444 2459
+ 224 1804
+ 8 2461
+ 223 2454
+ 20 2463
= 2464 28
= 2463 0
+ 0 2409
+ 8 2415
= 2468 11
+ 0 223
= 1700 2470
spec 18 224 264
spec 2471 96 2472
refl 2467
law 2474
subst 2469 2409 2444 2473 2475
+ 1542 11
+ 8 1650
= 2477 2478
all 2479
spec 37 224 264
spec 2480 0 2481
spec 1702 96 2482
subst 2466 2467 2457 2476 2483
refl 2462
law 2485
subst 2465 2461 2457 2484 2486
+ 2453 0
+ 20 1700
= 2488 2489
+ 119 0
= 2491 2269
all 2492
spec 26 8 264
spec 2493 224 2494
spec 2490 1804 2495
subst 2456 2462 2458 2487 2496
subst 2456 2458 2446 2460 2497
+ 2451 97
+ 2453 1988
= 2500 2488
refl 2499
law 2502
subst 2501 97 1804 1993 2503
+ 0 1988
= 2448 2505
spec 2471 8 2472
refl 2447
law 2508
subst 2506 2426 2451 2507 2509
subst 2450 2499 2452 2504 2510
subst 2450 2452 2446 2498 2511
subst 2449 2447 2446 2512 2509
+ 2444 16
+ 111 223
+ 2515 1798
= 2516 0
+ 0 2451
+ 96 2518
+ 8 2453
+ 111 2520
= 2521 0
+ 96 2451
+ 0 2523
+ 111 2453
+ 8 2525
= 2526 11
+ 111 28
+ 20 112
= 2528 2529
spec 2003 8 2004
spec 2530 224 2531
refl 2524
law 2533
subst 2527 2523 2445 2532 2534
+ 111 11
+ 8 112
= 2536 2537
spec 2003 0 2004
spec 2538 2451 2539
subst 2522 2524 2446 2535 2540
+ 224 16
+ 96 2542
+ 223 1798
+ 111 2544
= 2545 112
= 2544 0
+ 0 2426
+ 8 2428
= 2549 11
refl 2548
law 2551
subst 2550 2426 2451 2507 2552
spec 1702 8 2482
subst 2547 2548 2518 2553 2554
refl 2543
law 2556
subst 2546 2542 2518 2555 2557
+ 2515 0
+ 111 1700
= 2559 2560
+ 2426 0
= 2562 2000
all 2563
spec 26 96 264
spec 2564 224 2565
spec 2561 16 2566
subst 2517 2543 2519 2558 2567
subst 2517 2519 2446 2541 2568
+ 2444 11
+ 2515 21
= 2571 2559
refl 2570
law 2573
subst 2572 11 16 2233 2574
+ 0 21
= 2424 2576
refl 2421
law 2578
subst 2577 2409 2444 2473 2579
subst 2443 2570 2514 2575 2580
subst 2443 2514 2446 2569 2581
subst 2443 2446 2447 2513 2582
subst 2437 97 20 2442 2583
subst 2425 2426 111 2435 2584
mp 2422 2423 2585
intro 2586
mp 2420 264 2587
intro 2588
gen 2589
mp 100 264 2590
intro 2591
dne 2592
mp 2414 264 2593
intro 2594
gen 2595
mp 115 264 2596
intro 2597
dne 2598
intro 2599
intro 2600
gen 2601
gen 2602
gen 2603
gen 2604
mp 129 2408 2605
intro 2606
= 112 20
imp 2608 83
all 2609
imp 2610 83
= 1597 96
imp 2612 83
all 2613
imp 2614 83
= 2536 20
spec 2613 11 264
+ 224 21
= 2618 0
= 2618 16
= 0 111
+ 224 20
= 0 2622
refl 1988
law 2624
subst 2623 1988 96 264 2625
refl 96
law 2627
subst 2621 96 1988 2626 2628
+ 0 2454
+ 1988 0
+ 2622 8
= 0 2632
= 2632 0
+ 2454 0
+ 20 224
+ 2636 8
= 2637 0
+ 8 1726
spec 35 111 2459
+ 20 2426
= 2641 28
spec 1599 0 1600
refl 2537
law 2644
subst 2642 112 1726 2643 2645
+ 2636 0
+ 20 1597
= 2647 2648
spec 2493 111 2494
spec 2649 0 2650
subst 2638 2537 2639 2646 2651
subst 2638 2639 2630 2640 2652
= 2632 16
spec 1599 8 1600
refl 2631
law 2656
subst 2654 1988 2454 2655 2657
subst 2634 2635 2630 2653 2658
subst 2633 2631 2630 2659 2657
+ 111 16
+ 224 1798
= 2662 0
+ 8 2622
= 2664 11
refl 2505
law 2666
subst 2665 1988 2454 2655 2667
spec 1703 0 1704
spec 2002 8 2669
subst 2663 2505 2630 2668 2670
= 2618 1597
refl 2536
law 2673
subst 2672 11 16 2233 2674
subst 2619 2661 2630 2671 2675
subst 2619 2630 2631 2660 2676
subst 2620 1988 96 2629 2677
subst 2619 97 20 2442 2678
mp 2616 2617 2679
intro 2680
mp 2615 264 2681
intro 2682
gen 2683
mp 100 264 2684
intro 2685
dne 2686
mp 2611 264 2687
intro 2688
gen 2689
mp 100 264 2690
intro 2691
dne 2692
intro 2693
intro 2694
gen 2695
gen 2696
gen 2697
mp 110 2607 2698
intro 2699
= 757 0
spec 90 1 264
= 2071 0
subst 2703 8 0 264 759
mp 2701 2702 2704
intro 2705
intro 2706
gen 2707
gen 2708
mp 95 2700 2709
intro 2710
spec 84 0 264
mp 6 2712 1761
intro 2713
gen 2714
mp 87 2711 2715
intro 2716
* 205 8
= 2718 0
* 0 21
* 8 205
= 2721 0
* 0 20
+ 2723 64
* 8 96
* 8 20
+ 2725 2726
= 2727 0
+ 70 64
+ 1557 2726
= 2730 1559
spec 66 0 264
spec 65 8 2732
refl 2729
law 2734
subst 2731 64 59 2733 2735
+ 0 2726
= 2727 2737
spec 65 20 2732
refl 2724
law 2740
subst 2738 2723 70 2739 2741
subst 2728 2729 77 2736 2742
* 8 97
+ 2725 59
= 2744 2745
spec 74 0 264
spec 73 20 2747
spec 2746 8 2748
subst 2722 2724 77 2743 2749
* 205 0
* 0 205
= 2751 2752
spec 66 21 264
spec 2753 0 2754
subst 2719 2720 77 2750 2755
gen 2756
gen 2757
gen 2758
mp 81 2717 2759
intro 2760
* 20 2202
* 20 147
+ 69 2763
= 2762 2764
imp 72 2765
all 2766
* 8 2
* 8 1
+ 59 2769
= 2768 2770
ind 72
* 20 757
= 2773 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 2777 2778
* 20 1
= 0 2780
mul0 8
law 2782
refl 2769
law 2784
subst 2781 2769 1 2783 2785
refl 2776
law 2787
subst 2779 1 2769 2786 2788
= 0 2777
add0 59
law 2791
subst 2790 2776 59 2792 2788
subst 2775 2776 2770 2789 2793
= 2773 70
refl 2768
law 2796
subst 2795 2 0 807 2797
subst 2774 59 2770 2794 2798
mp 2771 2772 2799
* 96 2216
= 2801 0
* 20 12
s 21
* 96 2804
= 2805 0
+ 68 20
* 96 21
+ 2808 96
= 2809 0
+ 71 20
* 96 20
+ 2812 1557
+ 2813 96
= 2814 0
+ 70 20
+ 69 2816
+ 1557 96
+ 2812 2818
+ 2812 0
= 2819 2820
* 96 9
= 0 2822
mulS 20 0
law 2824
refl 2763
law 2826
subst 2823 2763 2816 2825 2827
refl 2817
law 2829
subst 2821 2816 2763 2828 2830
+ 2813 0
+ 2812 1559
= 2832 2833
* 111 96
+ 2835 8
+ 2836 0
+ 2835 11
= 2837 2838
all 2839
spec 26 69 264
spec 2840 70 2841
spec 2834 20 2842
subst 2815 2817 2764 2831 2843
= 2809 1804
refl 2807
law 2846
subst 2845 68 71 264 2847
subst 2810 2811 2764 2844 2848
mulS 20 11
law 2850
subst 2806 2807 2764 2849 2851
* 96 0
= 2801 2853
addS 8 0
law 2855
refl 2762
law 2857
subst 2854 2202 12 2856 2858
subst 2802 2803 2764 2852 2859
intro 2860
gen 2861
mp 2767 2800 2862
gen 2863
gen 2864
mp 75 2761 2865
intro 2866
* 8 147
* 147 8
= 2868 2869
imp 65 2870
all 2871
* 0 1
= 2873 51
ind 65
= 2769 0
= 0 346
refl 51
law 2878
subst 2877 51 1 771 2879
mul0 0
law 2881
subst 2876 1 51 2880 2882
mp 2874 2875 2883
* 20 9
= 2885 0
+ 59 8
+ 69 20
= 2888 0
+ 64 8
* 9 20
= 0 2891
spec 62 0 264
spec 61 8 2893
refl 2869
law 2895
subst 2892 2869 2890 2894 2896
= 2888 45
refl 2887
law 2899
subst 2898 59 64 264 2900
subst 2889 2890 2869 2897 2901
mulS 8 0
law 2903
subst 2886 2887 2869 2902 2904
intro 2905
gen 2906
mp 2872 2884 2907
gen 2908
mp 67 2867 2909
intro 2910
* 9 147
+ 2868 147
= 2912 2913
imp 61 2914
all 2915
* 147 1
+ 2873 1
= 2917 2918
ind 61
* 9 1
= 2921 0
+ 2769 1
= 0 2923
add0 2873
law 2925
refl 2918
law 2927
subst 2924 2918 2873 2926 2928
= 0 2769
refl 2873
law 2931
subst 2930 2873 1 2882 2932
subst 913 2873 2918 2929 2933
mul0 147
law 2935
subst 2922 1 2918 2934 2936
mp 2919 2920 2937
* 130 9
= 2939 0
+ 58 9
* 130 8
+ 2942 130
= 2943 0
+ 60 9
+ 69 8
+ 2946 130
= 2947 0
+ 60 8
s 2949
+ 2946 20
s 2951
= 2952 0
+ 2887 0
s 2954
+ 2888 8
s 2956
= 2957 0
+ 2887 147
+ 2888 9
= 2960 2204
= 0 2885
refl 2868
law 2963
subst 2962 2868 2887 2904 2964
refl 2959
law 2966
subst 2961 2887 2868 2965 2967
= 0 2960
addS 2887 0
law 2970
subst 2969 2959 2955 2971 2967
subst 2958 2959 2913 2968 2972
= 2952 147
+ 2946 0
+ 2778 8
= 2975 2976
+ 2812 8
+ 2978 0
+ 2820 8
= 2979 2980
all 2981
spec 32 59 264
spec 2982 0 2983
spec 2977 8 2984
refl 2950
law 2986
subst 2974 2949 2954 2985 2987
subst 2953 2955 2913 2973 2988
addS 60 8
law 2990
subst 2948 2950 2913 2989 2991
= 2943 2208
refl 2941
law 2994
subst 2993 58 60 264 2995
subst 2944 2945 2913 2992 2996
mulS 9 0
law 2998
subst 2940 2941 2913 2997 2999
intro 3000
gen 3001
mp 2916 2938 3002
gen 3003
mp 63 2911 3004
intro 3005
* 54 147
= 3007 147
imp 56 3008
all 3009
* 54 1
= 3011 1
ind 56
mul0 54
law 3014
mp 3012 3013 3015
* 54 9
= 3017 0
= 344 0
s 696
s 633
= 3021 0
s 55
s 338
= 3024 147
refl 3023
law 3026
subst 3025 55 0 264 3027
= 3021 147
add0 55
law 3030
refl 3020
law 3032
subst 3029 696 55 3031 3033
subst 3022 3023 147 3028 3034
addS 55 1
law 3036
subst 3019 3020 147 3035 3037
mulS 54 0
law 3039
subst 3018 440 147 3038 3040
intro 3041
gen 3042
mp 3010 3016 3043
mp 57 3006 3044
intro 3045
* 1 147
= 3047 1
imp 52 3048
all 3049
* 1 1
= 3051 1
ind 52
mul0 1
law 3054
mp 3052 3053 3055
* 1 9
= 3057 0
= 510 0
add0 51
law 3060
subst 3059 51 1 264 3061
mulS 1 0
law 3063
subst 3058 586 1 3062 3064
intro 3065
gen 3066
mp 3050 3056 3067
mp 53 3046 3068
intro 3069
= 97 28
= 96 20
imp 3071 3072
= 112 11
imp 3074 739
all 3075
spec 43 20 264
spec 3076 8 3077
spec 3073 0 3078
= 119 0
= 2315 0
subst 3081 16 11 1879 264
subst 3080 45 11 3082 2358
mp 39 3079 3083
intro 3084
gen 3085
gen 3086
gen 3087
mp 50 3070 3088
intro 3089
+ 20 147
= 3091 2202
imp 3092 40
imp 41 3093
all 3094
= 757 2
imp 3096 88
ind 41
subst 2703 2 0 807 264
subst 204 757 0 3099 2223
intro 3100
mp 3097 3098 3101
= 2310 12
inj 28 11
law 3104
+ 96 9
= 3106 0
subst 3107 2202 12 2856 264
= 0 3106
addS 20 0
law 3110
refl 3091
law 3112
subst 3109 3091 2310 3111 3113
subst 2313 3091 12 3108 3114
mp 3103 3105 3115
mp 39 264 3116
intro 3117
intro 3118
gen 3119
mp 3095 3102 3120
gen 3121
gen 3122
mp 44 3090 3123
intro 3124
+ 96 21
= 3126 0
+ 205 8
= 3128 0
+ 1798 0
+ 1799 0
+ 20 97
= 3131 3132
spec 2493 20 2494
spec 3133 0 3134
= 3128 16
spec 2326 8 2327
refl 22
law 3138
subst 3136 21 1798 3137 3139
subst 3129 3130 34 3135 3140
= 0 3128
+ 205 0
+ 96 28
= 3143 3144
= 2631 2536
all 3146
spec 26 20 264
spec 3147 8 3148
spec 3145 0 3149
subst 3142 22 23 3150 3139
subst 3127 22 34 3141 3151
gen 3152
gen 3153
gen 3154
mp 38 3125 3155
intro 3156
+ 20 16
+ 119 20
= 0 3159
spec 3147 0 3148
spec 2492 8 3161
refl 29
law 3163
subst 3160 29 3158 3162 3164
= 3126 97
refl 23
law 3167
subst 3166 11 16 2233 3168
subst 3127 3158 29 3165 3169
subst 3129 23 29 3170 3150
gen 3171
gen 3172
gen 3173
mp 33 3157 3174
intro 3175
+ 21 147
+ 20 2202
= 3177 3178
imp 24 3179
all 3180
+ 11 1
+ 8 2
= 3182 3183
ind 24
+ 21 1
= 3186 0
= 21 28
= 0 757
refl 2
law 3190
subst 3189 2 0 807 3191
refl 11
law 3193
subst 3188 0 2 3192 3194
add0 11
law 3196
subst 3187 11 3183 3195 3197
mp 3184 3185 3198
+ 205 9
= 3200 0
s 22
s 3128
= 3203 0
s 23
s 3126
= 3206 0
+ 20 12
+ 96 2804
= 3209 97
= 0 2216
subst 3211 2202 12 2856 2279
refl 3208
law 3213
subst 3210 12 2202 3212 3214
= 0 3209
addS 20 11
law 3217
subst 3216 3208 3205 3218 3214
subst 3207 3208 3178 3215 3219
= 3203 147
refl 3202
law 3222
subst 3221 22 23 264 3223
subst 3204 3205 3178 3220 3224
addS 21 0
law 3226
subst 3201 3202 3178 3225 3227
intro 3228
gen 3229
mp 3181 3199 3230
gen 3231
gen 3232
mp 27 3176 3233
intro 3234
+ 147 8
= 2202 3236
imp 17 3237
all 3238
= 2 5
ind 17
= 0 751
refl 5
law 3243
subst 3242 5 0 1761 3244
subst 2701 0 5 3245 807
mp 3240 3241 3246
= 2804 0
s 16
+ 9 20
= 0 3250
spec 14 0 264
spec 13 8 3252
refl 3236
law 3254
subst 3251 3236 3249 3253 3255
= 2804 147
refl 12
law 3258
subst 3257 11 16 264 3259
subst 3248 3249 3236 3256 3260
subst 2217 12 3236 3261 2856
intro 3262
gen 3263
mp 3239 3247 3264
gen 3265
mp 19 3235 3266
intro 3267
+ 9 147
s 2202
= 3269 3270
imp 13 3271
all 3272
+ 147 1
= 3274 1781
ind 13
+ 9 1
= 3277 0
subst 2171 0 2 3192 1294
add0 147
law 3280
subst 3278 147 1781 3279 3281
mp 3275 3276 3282
+ 130 9
= 3284 0
s 10
s 2218
= 3287 0
s 12
s 2804
= 3290 147
refl 3289
law 3292
subst 3291 12 2202 3212 3293
= 3287 147
refl 3286
law 3296
subst 3295 10 12 264 3297
subst 3288 3289 3270 3294 3298
addS 9 0
law 3300
subst 3285 3286 3270 3299 3301
intro 3302
gen 3303
mp 3273 3283 3304
gen 3305
mp 15 3268 3306
intro 3307
+ 1 147
= 3309 147
imp 6 3310
all 3311
ind 6
mp 639 3313 813
+ 1 9
= 3315 0
s 5
s 751
= 3318 147
refl 3317
law 3320
subst 3319 5 0 264 3321
addS 1 0
law 3323
subst 3316 3317 147 3322 3324
intro 3325
gen 3326
mp 3312 3314 3327
mp 7 3308 3328
intro 3329
gen 807
mp 4 3330 3331"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((n0 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → (((n0 + (Nat.succ 0)) + n1) = (n0 + (Nat.succ 0)))) → ((((∀ n2 : Nat, ((((n0 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0))) → False)) → False) → (n1 = 0)) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((n0 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0)))) → (((n0 + (Nat.succ 0)) + n1) = (n0 + (Nat.succ 0)))) ∧ ((∃ n2 : Nat, (((n0 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0)))) → (n1 = 0))) → (n1 = 0)))) :=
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
