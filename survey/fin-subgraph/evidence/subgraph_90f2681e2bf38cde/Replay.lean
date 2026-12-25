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
= 14 33
= 12 4
imp 59 60
imp 60 59
imp 62 8
imp 61 63
imp 64 8
imp 58 65
imp 52 66
imp 46 67
imp 27 68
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
= 28 224
imp 245 83
all 246
imp 247 83
= 11 224
imp 249 83
all 250
imp 251 83
= 96 0
= 8 20
imp 253 254
imp 254 253
hyp
+ 111 54
+ 258 0
= 259 224
imp 260 83
all 261
imp 262 83
+ 96 54
+ 264 8
= 265 111
imp 263 266
+ 224 0
= 268 258
imp 269 83
all 270
imp 271 83
= 8 1
imp 272 273
+ 264 0
= 275 224
imp 276 83
all 277
imp 278 83
+ 20 54
+ 280 0
= 281 111
imp 279 282
= 268 264
imp 284 83
all 285
imp 286 83
imp 287 145
= 11 111
imp 289 83
all 290
imp 291 83
= 112 8
imp 293 83
all 294
imp 295 83
= 268 8
imp 297 83
all 298
imp 299 83
= 111 0
imp 252 301
imp 300 302
spec 173 96 257
spec 303 0 304
= 10 111
imp 306 83
all 307
imp 308 83
imp 309 83
spec 201 0 257
spec 200 96 311
+ 20 224
+ 313 265
+ 314 111
s 315
+ 316 0
= 317 315
imp 318 83
all 319
imp 320 83
+ 8 111
+ 322 281
+ 323 96
spec 143 324 257
+ 258 20
+ 96 326
+ 327 224
+ 328 9
+ 329 0
= 330 315
imp 331 83
all 332
imp 333 83
= 317 329
imp 335 83
all 336
imp 337 83
+ 96 223
+ 339 326
+ 340 224
s 341
+ 342 0
+ 224 54
+ 344 96
+ 111 345
+ 346 223
+ 347 130
= 343 348
imp 349 83
all 350
imp 351 83
+ 348 0
= 353 8
imp 354 83
all 355
imp 356 83
= 343 8
imp 358 83
all 359
imp 360 83
imp 357 361
imp 352 362
v n7
+ 111 364
+ 365 345
+ 366 223
s 367
+ 368 0
= 369 20
imp 370 83
all 371
imp 372 83
= 369 8
imp 374 83
all 375
imp 376 83
imp 92 377
imp 373 378
all 379
+ 20 265
+ 381 111
+ 382 147
s 324
spec 109 384 257
spec 380 383 385
spec 363 324 386
+ 384 1
= 388 383
spec 336 1 257
+ 316 1
= 391 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 396 397
+ 395 398
+ 394 399
+ 393 400
+ 55 401
= 0 329
= 329 0
+ 396 54
+ 395 405
+ 394 406
+ 393 407
+ 51 408
* 1 8
* 1 96
* 1 111
+ 412 54
+ 411 413
+ 216 414
+ 410 415
+ 55 416
+ 409 417
+ 408 416
= 419 401
+ 1 54
= 421 54
* 54 224
+ 423 54
+ 396 424
+ 395 425
+ 394 426
* 1 224
+ 428 54
+ 412 429
+ 411 430
+ 216 431
+ 427 432
+ 423 397
+ 396 434
+ 395 435
+ 394 436
= 433 437
+ 51 427
+ 55 432
+ 439 440
+ 55 437
= 441 442
imp 438 443
imp 422 444
* 54 223
+ 446 54
+ 423 447
+ 396 448
+ 395 449
* 1 223
+ 451 54
+ 428 452
+ 412 453
+ 411 454
+ 450 455
= 456 8
+ 51 450
+ 55 455
+ 458 459
+ 55 8
= 460 461
imp 457 462
imp 422 463
all 464
= 421 20
* 54 364
+ 467 54
+ 446 468
+ 423 469
+ 396 470
* 1 364
+ 472 54
+ 451 473
+ 428 474
+ 412 475
+ 471 476
= 477 8
+ 51 471
+ 55 476
+ 479 480
= 481 234
imp 478 482
imp 466 483
all 484
all 485
v n8
* 54 487
+ 488 54
+ 467 489
+ 446 490
+ 423 491
+ 492 96
= 493 8
+ 51 492
+ 55 96
+ 495 496
= 497 234
imp 494 498
imp 466 499
all 500
all 501
all 502
+ 51 111
+ 504 496
= 505 234
imp 228 506
imp 466 507
all 508
all 509
all 510
all 511
+ 1 224
= 513 20
+ 504 232
= 515 234
imp 228 516
imp 514 517
all 518
all 519
all 520
all 521
all 522
spec 243 1 257
spec 523 54 524
spec 512 408 525
spec 503 416 526
spec 486 54 527
spec 465 401 528
spec 445 0 529
spec 6 54 257
mp 422 530 531
+ 407 415
= 533 400
+ 54 1
= 535 54
+ 426 431
= 537 436
+ 55 426
+ 51 431
+ 539 540
+ 55 436
= 541 542
imp 538 543
imp 536 544
+ 449 454
= 546 8
+ 55 449
+ 51 454
+ 548 549
= 550 461
imp 547 551
imp 536 552
all 553
= 535 20
+ 470 475
= 556 8
+ 55 470
+ 51 475
+ 558 559
= 560 234
imp 557 561
imp 555 562
all 563
all 564
+ 491 96
= 566 8
+ 55 491
+ 51 96
+ 568 569
= 570 234
imp 567 571
imp 555 572
all 573
all 574
all 575
+ 55 111
+ 577 569
= 578 234
imp 228 579
imp 555 580
all 581
all 582
all 583
all 584
+ 54 224
= 586 20
+ 577 232
= 588 234
imp 228 589
imp 587 590
all 591
all 592
all 593
all 594
all 595
spec 243 54 257
spec 596 1 597
spec 585 407 598
spec 576 415 599
spec 565 54 600
spec 554 400 601
spec 545 8 602
spec 3 54 257
mp 536 603 604
+ 406 414
= 606 399
+ 425 430
= 608 435
+ 55 425
+ 51 430
+ 610 611
+ 55 435
= 612 613
imp 609 614
imp 536 615
+ 448 453
= 617 8
+ 55 448
+ 51 453
+ 619 620
= 621 461
imp 618 622
imp 536 623
all 624
+ 469 474
= 626 8
+ 55 469
+ 51 474
+ 628 629
= 630 234
imp 627 631
imp 555 632
all 633
all 634
+ 490 96
= 636 8
+ 55 490
+ 638 569
= 639 234
imp 637 640
imp 555 641
all 642
all 643
all 644
spec 585 406 598
spec 645 414 646
spec 635 54 647
spec 625 399 648
spec 616 20 649
mp 536 650 604
+ 405 413
= 652 398
+ 424 429
= 654 434
+ 55 424
+ 51 429
+ 656 657
+ 55 434
= 658 659
imp 655 660
imp 536 661
+ 447 452
= 663 8
+ 55 447
+ 51 452
+ 665 666
= 667 461
imp 664 668
imp 536 669
all 670
+ 468 473
= 672 8
+ 55 468
+ 51 473
+ 674 675
= 676 234
imp 673 677
imp 555 678
all 679
all 680
+ 489 96
= 682 8
+ 55 489
+ 684 569
= 685 234
imp 683 686
imp 555 687
all 688
all 689
all 690
spec 585 405 598
spec 691 413 692
spec 681 54 693
spec 671 398 694
spec 662 96 695
mp 536 696 604
+ 54 54
= 698 397
+ 55 54
+ 51 54
+ 700 701
+ 55 397
= 702 703
imp 699 704
imp 536 705
= 698 8
= 702 461
imp 707 708
imp 536 709
all 710
= 702 234
imp 707 712
imp 555 713
all 714
all 715
+ 54 96
= 717 8
+ 700 569
= 719 234
imp 718 720
imp 555 721
all 722
all 723
all 724
spec 585 54 598
spec 725 54 726
spec 716 54 727
spec 711 397 728
spec 706 111 729
mp 536 730 604
= 698 0
s 535
= 733 147
refl 733
law 735
subst 734 535 54 604 736
addS 54 1
law 738
subst 732 733 397 737 739
mp 699 731 740
mp 653 697 741
mp 607 651 742
mp 534 605 743
mp 420 532 744
= 147 417
= 382 409
+ 410 427
= 328 748
= 9 0
+ 748 0
= 329 751
imp 750 752
imp 749 753
= 347 8
= 130 0
= 348 11
imp 756 757
imp 755 758
all 759
+ 223 54
+ 761 111
+ 224 762
+ 763 364
= 764 8
+ 764 20
= 766 11
imp 204 767
imp 765 768
all 769
all 770
spec 211 382 257
spec 771 147 772
spec 760 409 773
spec 754 417 774
= 328 0
+ 395 413
+ 394 777
+ 393 778
+ 51 779
+ 396 1
+ 411 781
+ 216 782
+ 410 783
+ 51 784
+ 780 785
+ 779 784
= 787 408
+ 1 1
= 789 1
+ 396 429
+ 395 791
+ 394 792
+ 423 1
+ 412 794
+ 411 795
+ 216 796
+ 793 797
= 798 427
+ 51 793
+ 51 797
+ 800 801
= 802 439
imp 799 803
imp 790 804
+ 423 452
+ 396 806
+ 395 807
+ 446 1
+ 428 809
+ 412 810
+ 411 811
+ 808 812
= 813 8
+ 51 808
+ 51 812
+ 815 816
+ 51 8
= 817 818
imp 814 819
imp 790 820
all 821
= 789 20
+ 446 473
+ 423 824
+ 396 825
+ 467 1
+ 451 827
+ 428 828
+ 412 829
+ 826 830
= 831 8
+ 51 826
+ 51 830
+ 833 834
= 835 234
imp 832 836
imp 823 837
all 838
all 839
* 1 487
+ 841 54
+ 467 842
+ 446 843
+ 423 844
+ 845 96
= 846 8
+ 51 845
+ 848 569
= 849 234
imp 847 850
imp 823 851
all 852
all 853
all 854
+ 504 569
= 856 234
imp 228 857
imp 823 858
all 859
all 860
all 861
all 862
spec 523 1 524
spec 863 779 864
spec 855 784 865
spec 840 1 866
spec 822 408 867
spec 805 0 868
spec 3 1 257
mp 790 869 870
+ 778 783
= 872 407
+ 792 796
= 874 426
+ 55 792
+ 51 796
+ 876 877
= 878 539
imp 875 879
imp 536 880
+ 807 811
= 882 8
+ 55 807
+ 51 811
+ 884 885
= 886 461
imp 883 887
imp 536 888
all 889
+ 825 829
= 891 8
+ 55 825
+ 51 829
+ 893 894
= 895 234
imp 892 896
imp 555 897
all 898
all 899
+ 844 96
= 901 8
+ 55 844
+ 903 569
= 904 234
imp 902 905
imp 555 906
all 907
all 908
all 909
spec 585 778 598
spec 910 783 911
spec 900 54 912
spec 890 407 913
spec 881 8 914
mp 536 915 604
+ 777 782
= 917 406
+ 791 795
= 919 425
+ 55 791
+ 51 795
+ 921 922
= 923 610
imp 920 924
imp 536 925
+ 806 810
= 927 8
+ 55 806
+ 51 810
+ 929 930
= 931 461
imp 928 932
imp 536 933
all 934
+ 824 828
= 936 8
+ 55 824
+ 51 828
+ 938 939
= 940 234
imp 937 941
imp 555 942
all 943
all 944
+ 843 96
= 946 8
+ 55 843
+ 948 569
= 949 234
imp 947 950
imp 555 951
all 952
all 953
all 954
spec 585 777 598
spec 955 782 956
spec 945 54 957
spec 935 406 958
spec 926 20 959
mp 536 960 604
+ 413 781
= 962 405
+ 429 794
= 964 424
+ 55 429
+ 51 794
+ 966 967
= 968 656
imp 965 969
imp 536 970
+ 452 809
= 972 8
+ 55 452
+ 51 809
+ 974 975
= 976 461
imp 973 977
imp 536 978
all 979
+ 473 827
= 981 8
+ 55 473
+ 51 827
+ 983 984
= 985 234
imp 982 986
imp 555 987
all 988
all 989
+ 842 96
= 991 8
+ 55 842
+ 993 569
= 994 234
imp 992 995
imp 555 996
all 997
all 998
all 999
spec 585 413 598
spec 1000 781 1001
spec 990 54 1002
spec 980 405 1003
spec 971 96 1004
mp 536 1005 604
+ 55 1
+ 701 1007
= 1008 700
imp 536 1009
imp 422 1010
= 535 8
= 1008 461
imp 1012 1013
imp 422 1014
all 1015
= 1008 234
imp 1012 1017
imp 466 1018
all 1019
all 1020
+ 701 496
= 1022 234
imp 718 1023
imp 466 1024
all 1025
all 1026
all 1027
spec 512 54 525
spec 1028 1 1029
spec 1021 54 1030
spec 1016 54 1031
spec 1011 111 1032
mp 422 1033 531
mp 536 1034 604
mp 963 1006 1035
mp 918 961 1036
mp 873 916 1037
mp 788 871 1038
= 111 785
= 381 780
+ 410 793
= 327 1042
= 224 0
+ 1042 0
= 328 1045
imp 1044 1046
imp 1043 1047
= 346 8
= 223 0
= 347 11
imp 1050 1051
imp 1049 1052
all 1053
= 763 8
+ 763 20
= 1056 11
imp 204 1057
imp 1055 1058
all 1059
all 1060
spec 211 381 257
spec 1061 111 1062
spec 1054 780 1063
spec 1048 785 1064
= 327 0
+ 412 1
+ 411 1067
+ 394 1068
+ 410 1069
+ 51 1070
+ 216 777
+ 393 1072
+ 51 1073
+ 1071 1074
+ 1070 1073
= 1076 779
+ 428 1
+ 412 1078
+ 395 1079
+ 216 1080
+ 411 791
+ 394 1082
+ 1081 1083
= 1084 793
+ 51 1081
+ 51 1083
+ 1086 1087
= 1088 800
imp 1085 1089
imp 790 1090
+ 451 1
+ 428 1092
+ 396 1093
+ 411 1094
+ 412 806
+ 395 1096
+ 1095 1097
= 1098 8
+ 51 1095
+ 51 1097
+ 1100 1101
= 1102 818
imp 1099 1103
imp 790 1104
all 1105
+ 472 1
+ 451 1107
+ 423 1108
+ 412 1109
+ 428 824
+ 396 1111
+ 1110 1112
= 1113 8
+ 51 1110
+ 51 1112
+ 1115 1116
= 1117 234
imp 1114 1118
imp 823 1119
all 1120
all 1121
+ 841 1
+ 472 1123
+ 446 1124
+ 428 1125
+ 1126 96
= 1127 8
+ 51 1126
+ 1129 569
= 1130 234
imp 1128 1131
imp 823 1132
all 1133
all 1134
all 1135
spec 863 1070 864
spec 1136 1073 1137
spec 1122 1 1138
spec 1106 779 1139
spec 1091 0 1140
mp 790 1141 870
+ 1069 1072
= 1143 778
+ 1080 1082
= 1145 792
+ 51 1080
+ 55 1082
+ 1147 1148
= 1149 876
imp 1146 1150
imp 422 1151
+ 1094 1096
= 1153 8
+ 51 1094
+ 55 1096
+ 1155 1156
= 1157 461
imp 1154 1158
imp 422 1159
all 1160
+ 1109 1111
= 1162 8
+ 51 1109
+ 55 1111
+ 1164 1165
= 1166 234
imp 1163 1167
imp 466 1168
all 1169
all 1170
+ 1125 96
= 1172 8
+ 51 1125
+ 1174 496
= 1175 234
imp 1173 1176
imp 466 1177
all 1178
all 1179
all 1180
spec 512 1069 525
spec 1181 1072 1182
spec 1171 54 1183
spec 1161 778 1184
spec 1152 8 1185
mp 422 1186 531
+ 1068 777
= 1188 777
+ 1079 791
= 1190 791
+ 55 1079
+ 51 791
+ 1192 1193
= 1194 921
imp 1191 1195
imp 536 1196
+ 1093 806
= 1198 8
+ 55 1093
+ 51 806
+ 1200 1201
= 1202 461
imp 1199 1203
imp 536 1204
all 1205
+ 1108 824
= 1207 8
+ 55 1108
+ 51 824
+ 1209 1210
= 1211 234
imp 1208 1212
imp 555 1213
all 1214
all 1215
+ 1124 96
= 1217 8
+ 55 1124
+ 1219 569
= 1220 234
imp 1218 1221
imp 555 1222
all 1223
all 1224
all 1225
spec 585 1068 598
spec 1226 777 1227
spec 1216 54 1228
spec 1206 777 1229
spec 1197 20 1230
mp 536 1231 604
+ 1067 413
= 1233 413
+ 1078 429
= 1235 429
+ 51 1078
+ 1237 966
= 1238 966
imp 1236 1239
imp 422 1240
+ 1092 452
= 1242 8
+ 51 1092
+ 1244 974
= 1245 461
imp 1243 1246
imp 422 1247
all 1248
+ 1107 473
= 1250 8
+ 51 1107
+ 1252 983
= 1253 234
imp 1251 1254
imp 466 1255
all 1256
all 1257
+ 1123 96
= 1259 8
+ 51 1123
+ 1261 496
= 1262 234
imp 1260 1263
imp 466 1264
all 1265
all 1266
all 1267
spec 512 1067 525
spec 1268 413 1269
spec 1258 54 1270
spec 1249 413 1271
spec 1241 96 1272
mp 422 1273 531
+ 51 1
+ 1275 701
= 1276 701
imp 422 1277
imp 790 1278
= 421 8
= 1276 818
imp 1280 1281
imp 790 1282
all 1283
= 1276 234
imp 1280 1285
imp 823 1286
all 1287
all 1288
+ 1 96
= 1290 8
+ 1275 569
= 1292 234
imp 1291 1293
imp 823 1294
all 1295
all 1296
all 1297
spec 863 1 864
spec 1298 54 1299
spec 1289 1 1300
spec 1284 54 1301
spec 1279 111 1302
mp 790 1303 870
mp 422 1304 531
mp 1234 1274 1305
mp 1189 1232 1306
mp 1144 1187 1307
mp 1077 1142 1308
= 265 1074
= 20 1071
+ 410 1081
= 96 1312
= 326 0
+ 1312 0
= 327 1315
imp 1314 1316
imp 1313 1317
= 111 8
= 345 0
= 346 11
imp 1320 1321
imp 1319 1322
all 1323
= 224 8
+ 224 20
= 1326 11
imp 204 1327
imp 1325 1328
all 1329
all 1330
spec 211 20 257
spec 1331 265 1332
spec 1324 1071 1333
spec 1318 1074 1334
= 0 1312
= 1312 0
+ 1 20
spec 6 20 257
+ 1 1070
+ 1 1081
= 1341 5
= 1081 0
+ 1 1069
+ 1 1080
= 1345 5
= 1080 0
+ 20 1
add0 20
law 1349
+ 20 1068
+ 96 1079
= 1352 97
= 1079 0
add0 1
law 1355
+ 1 1067
+ 1 1078
= 1358 5
= 1078 0
= 1078 2
spec 52 111 257
refl 1067
law 1363
subst 1361 412 1 1362 1364
subst 1360 789 1 1356 1365
refl 1357
law 1367
subst 1359 1067 1 1366 1368
+ 0 1078
= 1079 1370
spec 52 96 257
refl 1068
law 1373
subst 1371 411 1 1372 1374
subst 1354 1357 789 1369 1375
subst 1354 789 1 1356 1376
refl 1351
law 1378
subst 1353 1068 1 1377 1379
+ 0 1079
= 1080 1381
spec 56 20 257
refl 1069
law 1384
subst 1382 394 20 1383 1385
subst 1347 1351 1348 1380 1386
subst 1347 1348 20 1350 1387
refl 1344
law 1389
subst 1346 1069 20 1388 1390
+ 0 1080
= 1081 1392
spec 52 8 257
refl 1070
law 1395
subst 1393 410 1 1394 1396
subst 1343 1344 1338 1391 1397
subst 1343 1338 20 1339 1398
refl 1340
law 1400
subst 1342 1070 20 1399 1401
+ 0 1081
= 1312 1403
spec 52 0 257
refl 1071
law 1406
subst 1404 51 1 1405 1407
subst 1337 1340 1338 1402 1408
subst 1337 1338 20 1339 1409
subst 1336 1071 20 1410 1407
mp 1311 1335 1411
+ 410 1072
+ 51 1413
+ 216 1068
+ 393 1415
+ 51 1416
+ 1414 1417
+ 1413 1416
= 1419 1073
+ 216 1082
+ 411 1079
+ 394 1422
+ 1421 1423
= 1424 1083
+ 51 1421
+ 51 1423
+ 1426 1427
= 1428 1087
imp 1425 1429
imp 790 1430
+ 411 1096
+ 412 1093
+ 395 1433
+ 1432 1434
= 1435 8
+ 51 1432
+ 51 1434
+ 1437 1438
= 1439 818
imp 1436 1440
imp 790 1441
all 1442
+ 412 1111
+ 428 1108
+ 396 1445
+ 1444 1446
= 1447 8
+ 51 1444
+ 51 1446
+ 1449 1450
= 1451 234
imp 1448 1452
imp 823 1453
all 1454
all 1455
+ 451 843
+ 428 1457
+ 1458 96
= 1459 8
+ 51 1458
+ 1461 569
= 1462 234
imp 1460 1463
imp 823 1464
all 1465
all 1466
all 1467
spec 863 1413 864
spec 1468 1416 1469
spec 1456 1 1470
spec 1443 1073 1471
spec 1431 0 1472
mp 790 1473 870
+ 1072 1415
= 1475 1072
+ 1082 1422
= 1477 1082
+ 51 1082
+ 55 1422
+ 1479 1480
= 1481 1148
imp 1478 1482
imp 422 1483
+ 1096 1433
= 1485 8
+ 51 1096
+ 55 1433
+ 1487 1488
= 1489 461
imp 1486 1490
imp 422 1491
all 1492
+ 1111 1445
= 1494 8
+ 51 1111
+ 55 1445
+ 1496 1497
= 1498 234
imp 1495 1499
imp 466 1500
all 1501
all 1502
+ 1457 96
= 1504 8
+ 51 1457
+ 1506 496
= 1507 234
imp 1505 1508
imp 466 1509
all 1510
all 1511
all 1512
spec 512 1072 525
spec 1513 1415 1514
spec 1503 54 1515
spec 1493 1072 1516
spec 1484 8 1517
mp 422 1518 531
+ 777 1068
= 1520 777
+ 791 1079
= 1522 791
+ 51 1079
+ 1193 1524
= 1525 1193
imp 1523 1526
imp 790 1527
+ 806 1093
= 1529 8
+ 51 1093
+ 1201 1531
= 1532 818
imp 1530 1533
imp 790 1534
all 1535
+ 824 1108
= 1537 8
+ 51 1108
+ 1210 1539
= 1540 234
imp 1538 1541
imp 823 1542
all 1543
all 1544
+ 51 843
+ 1546 569
= 1547 234
imp 947 1548
imp 823 1549
all 1550
all 1551
all 1552
spec 863 777 864
spec 1553 1068 1554
spec 1545 1 1555
spec 1536 777 1556
spec 1528 20 1557
mp 790 1558 870
+ 413 1067
= 1560 413
+ 429 1078
= 1562 429
+ 966 1237
= 1564 966
imp 1563 1565
imp 536 1566
+ 452 1092
= 1568 8
+ 974 1244
= 1570 461
imp 1569 1571
imp 536 1572
all 1573
+ 473 1107
= 1575 8
+ 983 1252
= 1577 234
imp 1576 1578
imp 555 1579
all 1580
all 1581
spec 1000 1067 1001
spec 1582 54 1583
spec 1574 413 1584
spec 1567 96 1585
mp 536 1586 604
+ 701 1275
= 1588 701
imp 536 1589
imp 790 1590
= 1588 818
imp 1012 1592
imp 790 1593
all 1594
= 1588 234
imp 1012 1596
imp 823 1597
all 1598
all 1599
+ 701 569
= 1601 234
imp 718 1602
imp 823 1603
all 1604
all 1605
all 1606
spec 863 54 864
spec 1607 1 1608
spec 1600 1 1609
spec 1595 54 1610
spec 1591 111 1611
mp 790 1612 870
mp 536 1613 604
mp 1561 1587 1614
mp 1521 1559 1615
mp 1476 1519 1616
mp 1420 1474 1617
= 8 1417
= 264 1414
+ 410 1421
= 258 1621
+ 1621 0
= 326 1623
imp 204 1624
imp 1622 1625
= 344 8
= 345 11
imp 253 1628
imp 1627 1629
all 1630
= 761 8
+ 761 20
= 1633 11
imp 204 1634
imp 1632 1635
all 1636
all 1637
spec 211 264 257
spec 1638 8 1639
spec 1631 1414 1640
spec 1626 1417 1641
= 258 0
+ 395 1067
+ 216 1644
+ 410 1645
+ 51 1646
+ 51 416
+ 1647 1648
+ 1646 416
= 1650 1413
+ 396 1078
+ 411 1652
+ 216 1653
+ 1654 432
= 1655 1421
+ 51 1654
+ 51 432
+ 1657 1658
= 1659 1426
imp 1656 1660
imp 790 1661
+ 423 1092
+ 412 1663
+ 411 1664
+ 1665 455
= 1666 8
+ 51 1665
+ 51 455
+ 1668 1669
= 1670 818
imp 1667 1671
imp 790 1672
all 1673
+ 446 1107
+ 428 1675
+ 412 1676
+ 1677 476
= 1678 8
+ 51 1677
+ 51 476
+ 1680 1681
= 1682 234
imp 1679 1683
imp 823 1684
all 1685
all 1686
+ 467 1123
+ 451 1688
+ 428 1689
+ 1690 96
= 1691 8
+ 51 1690
+ 1693 569
= 1694 234
imp 1692 1695
imp 823 1696
all 1697
all 1698
all 1699
spec 863 1646 864
spec 1700 416 1701
spec 1687 1 1702
spec 1674 1413 1703
spec 1662 0 1704
mp 790 1705 870
+ 1645 415
= 1707 1072
+ 1653 431
= 1709 1082
+ 51 1653
+ 1711 540
= 1712 1479
imp 1710 1713
imp 790 1714
+ 1664 454
= 1716 8
+ 51 1664
+ 1718 549
= 1719 818
imp 1717 1720
imp 790 1721
all 1722
+ 1676 475
= 1724 8
+ 51 1676
+ 1726 559
= 1727 234
imp 1725 1728
imp 823 1729
all 1730
all 1731
+ 1689 96
= 1733 8
+ 51 1689
+ 1735 569
= 1736 234
imp 1734 1737
imp 823 1738
all 1739
all 1740
all 1741
spec 863 1645 864
spec 1742 415 1743
spec 1732 1 1744
spec 1723 1072 1745
spec 1715 8 1746
mp 790 1747 870
+ 1644 414
= 1749 777
+ 1652 430
= 1751 791
+ 51 1652
+ 1753 611
= 1754 1193
imp 1752 1755
imp 790 1756
+ 1663 453
= 1758 8
+ 51 1663
+ 1760 620
= 1761 818
imp 1759 1762
imp 790 1763
all 1764
+ 1675 474
= 1766 8
+ 51 1675
+ 1768 629
= 1769 234
imp 1767 1770
imp 823 1771
all 1772
all 1773
+ 1688 96
= 1775 8
+ 51 1688
+ 1777 569
= 1778 234
imp 1776 1779
imp 823 1780
all 1781
all 1782
all 1783
spec 863 1644 864
spec 1784 414 1785
spec 1774 1 1786
spec 1765 777 1787
spec 1757 20 1788
mp 790 1789 870
+ 55 1078
+ 1791 657
= 1792 966
imp 1236 1793
imp 536 1794
+ 55 1092
+ 1796 666
= 1797 461
imp 1243 1798
imp 536 1799
all 1800
+ 55 1107
+ 1802 675
= 1803 234
imp 1251 1804
imp 555 1805
all 1806
all 1807
+ 55 1123
+ 1809 569
= 1810 234
imp 1260 1811
imp 555 1812
all 1813
all 1814
all 1815
spec 585 1067 598
spec 1816 413 1817
spec 1808 54 1818
spec 1801 413 1819
spec 1795 96 1820
mp 536 1821 604
mp 1234 1822 1305
mp 1750 1790 1823
mp 1708 1748 1824
mp 1651 1706 1825
= 54 1648
= 96 1647
+ 410 1654
= 111 1829
= 54 0
+ 1829 0
= 258 1832
imp 1831 1833
imp 1830 1834
= 344 11
imp 1831 1836
imp 1325 1837
all 1838
= 223 8
+ 223 20
= 1841 11
imp 204 1842
imp 1840 1843
all 1844
all 1845
spec 211 96 257
spec 1846 54 1847
spec 1839 1647 1848
spec 1835 1648 1849
= 0 1829
= 1829 0
spec 6 96 257
+ 1 1646
+ 1 1654
= 1855 5
= 1654 0
+ 1 1645
+ 1 1653
= 1859 5
= 1653 0
+ 1 1644
+ 1 1652
= 1863 5
= 1652 0
+ 96 1
add0 96
law 1867
+ 96 1067
+ 111 1078
= 1870 112
refl 1869
law 1872
subst 1871 1067 1 1366 1873
= 1652 1370
spec 56 96 257
refl 1644
law 1877
subst 1875 395 96 1876 1878
subst 1865 1869 1866 1874 1879
subst 1865 1866 96 1868 1880
refl 1862
law 1882
subst 1864 1644 96 1881 1883
+ 0 1652
= 1653 1885
spec 52 20 257
refl 1645
law 1888
subst 1886 216 1 1887 1889
subst 1861 1862 1290 1884 1890
subst 1861 1290 96 1853 1891
refl 1858
law 1893
subst 1860 1645 96 1892 1894
+ 0 1653
= 1654 1896
refl 1646
law 1898
subst 1897 410 1 1394 1899
subst 1857 1858 1290 1895 1900
subst 1857 1290 96 1853 1901
refl 1854
law 1903
subst 1856 1646 96 1902 1904
+ 0 1654
= 1829 1906
refl 1647
law 1908
subst 1907 51 1 1405 1909
subst 1852 1854 1290 1905 1910
subst 1852 1290 96 1853 1911
subst 1851 1647 96 1912 1909
mp 1828 1850 1913
= 54 416
+ 410 0
= 54 1916
imp 1831 1917
spec 221 0 257
spec 220 54 1919
spec 1918 416 1920
= 54 415
= 54 217
imp 1831 1923
+ 411 0
= 8 1925
imp 88 1926
all 1927
spec 221 8 257
spec 1928 54 1929
spec 1924 415 1930
= 54 414
= 54 1925
imp 1831 1933
+ 412 0
= 8 1935
imp 88 1936
all 1937
spec 221 20 257
spec 1938 54 1939
spec 1934 414 1940
= 54 413
= 54 1935
imp 1831 1943
+ 428 0
= 8 1945
imp 88 1946
all 1947
spec 221 96 257
spec 1948 54 1949
spec 1944 413 1950
= 54 54
= 54 1945
imp 1831 1953
+ 451 0
= 8 1955
imp 88 1956
all 1957
spec 221 111 257
spec 1958 54 1959
spec 1954 54 1960
refl 54
law 1962
mp 1952 1961 1963
mp 1942 1951 1964
mp 1932 1941 1965
mp 1922 1931 1966
mp 1915 1921 1967
mp 1827 1914 1968
subst 1643 1649 1414 1826 1969
mp 1620 1642 1970
+ 410 1423
= 0 1972
= 1972 0
+ 1 8
spec 6 8 257
+ 1 1416
+ 1 1423
= 1978 5
= 1423 0
+ 8 1
add0 8
law 1982
+ 8 1415
+ 20 1422
= 1985 28
= 1422 0
+ 1 1068
+ 1 1079
= 1989 5
refl 1988
law 1991
subst 1990 1068 1 1377 1992
= 1422 1381
refl 1415
law 1995
subst 1994 216 1 1887 1996
subst 1987 1988 789 1993 1997
subst 1987 789 1 1356 1998
refl 1984
law 2000
subst 1986 1415 1 1999 2001
+ 0 1422
= 1423 2003
spec 56 8 257
refl 1416
law 2006
subst 2004 393 8 2005 2007
subst 1980 1984 1981 2002 2008
subst 1980 1981 8 1983 2009
refl 1977
law 2011
subst 1979 1416 8 2010 2012
+ 0 1423
= 1972 2014
refl 1417
law 2016
subst 2015 51 1 1405 2017
subst 1974 1977 1975 2013 2018
subst 1974 1975 8 1976 2019
subst 1973 1417 8 2020 2017
mp 1619 1971 2021
subst 1314 1418 1074 1618 2022
mp 1310 1412 2023
subst 1066 1075 780 1309 2024
mp 1041 1065 2025
+ 410 797
= 0 2027
= 2027 0
+ 1 111
spec 6 111 257
+ 1 784
+ 1 797
= 2033 5
= 797 0
+ 1 783
+ 1 796
= 2037 5
= 796 0
+ 1 782
+ 1 795
= 2041 5
= 795 0
+ 1 781
+ 1 794
= 2045 5
= 794 0
+ 111 1
add0 111
law 2049
= 794 2
spec 56 111 257
refl 781
law 2053
subst 2051 396 111 2052 2054
subst 2047 2048 111 2050 2055
refl 2044
law 2057
subst 2046 781 111 2056 2058
+ 0 794
= 795 2060
refl 782
law 2062
subst 2061 411 1 1372 2063
subst 2043 2044 2030 2059 2064
subst 2043 2030 111 2031 2065
refl 2040
law 2067
subst 2042 782 111 2066 2068
+ 0 795
= 796 2070
refl 783
law 2072
subst 2071 216 1 1887 2073
subst 2039 2040 2030 2069 2074
subst 2039 2030 111 2031 2075
refl 2036
law 2077
subst 2038 783 111 2076 2078
+ 0 796
= 797 2080
refl 784
law 2082
subst 2081 410 1 1394 2083
subst 2035 2036 2030 2079 2084
subst 2035 2030 111 2031 2085
refl 2032
law 2087
subst 2034 784 111 2086 2088
+ 0 797
= 2027 2090
refl 785
law 2092
subst 2091 51 1 1405 2093
subst 2029 2032 2030 2089 2094
subst 2029 2030 111 2031 2095
subst 2028 785 111 2096 2093
mp 1040 2026 2097
subst 776 786 409 1039 2098
mp 747 775 2099
+ 54 8
= 2101 0
+ 410 1415
+ 55 2103
+ 1648 2104
+ 416 2103
= 2106 416
+ 216 1422
+ 432 2108
= 2109 432
+ 55 2108
+ 1658 2111
= 2112 440
imp 2110 2113
imp 422 2114
+ 411 1433
+ 455 2116
= 2117 8
+ 55 2116
+ 1669 2119
= 2120 461
imp 2118 2121
imp 422 2122
all 2123
+ 412 1445
+ 476 2125
= 2126 8
+ 55 2125
+ 1681 2128
= 2129 234
imp 2127 2130
imp 466 2131
all 2132
all 2133
+ 472 842
+ 451 2135
+ 428 2136
+ 2137 96
= 2138 8
+ 51 2137
+ 2140 496
= 2141 234
imp 2139 2142
imp 466 2143
all 2144
all 2145
all 2146
spec 512 416 525
spec 2147 2103 2148
spec 2134 54 2149
spec 2124 416 2150
spec 2115 0 2151
mp 422 2152 531
+ 415 1415
= 2154 415
+ 431 1422
= 2156 431
+ 51 1422
+ 540 2158
= 2159 540
imp 2157 2160
imp 790 2161
+ 454 1433
= 2163 8
+ 51 1433
+ 549 2165
= 2166 818
imp 2164 2167
imp 790 2168
all 2169
+ 475 1445
= 2171 8
+ 51 1445
+ 559 2173
= 2174 234
imp 2172 2175
imp 823 2176
all 2177
all 2178
+ 2136 96
= 2180 8
+ 51 2136
+ 2182 569
= 2183 234
imp 2181 2184
imp 823 2185
all 2186
all 2187
all 2188
spec 863 415 864
spec 2189 1415 2190
spec 2179 1 2191
spec 2170 415 2192
spec 2162 8 2193
mp 790 2194 870
+ 414 1068
= 2196 414
+ 430 1079
= 2198 430
+ 611 1524
= 2200 611
imp 2199 2201
imp 790 2202
+ 453 1093
= 2204 8
+ 620 1531
= 2206 818
imp 2205 2207
imp 790 2208
all 2209
+ 474 1108
= 2211 8
+ 629 1539
= 2213 234
imp 2212 2214
imp 823 2215
all 2216
all 2217
+ 2135 96
= 2219 8
+ 51 2135
+ 2221 569
= 2222 234
imp 2220 2223
imp 823 2224
all 2225
all 2226
all 2227
spec 863 414 864
spec 2228 1068 2229
spec 2218 1 2230
spec 2210 414 2231
spec 2203 20 2232
mp 790 2233 870
+ 657 1237
= 2235 657
imp 1563 2236
imp 790 2237
+ 666 1244
= 2239 818
imp 1569 2240
imp 790 2241
all 2242
+ 675 1252
= 2244 234
imp 1576 2245
imp 823 2246
all 2247
all 2248
+ 51 842
+ 2250 569
= 2251 234
imp 992 2252
imp 823 2253
all 2254
all 2255
all 2256
spec 863 413 864
spec 2257 1067 2258
spec 2249 1 2259
spec 2243 413 2260
spec 2238 96 2261
mp 790 2262 870
mp 1561 2263 1614
mp 2197 2234 2264
mp 2155 2195 2265
mp 2107 2153 2266
= 0 2104
+ 410 432
= 54 2269
+ 2269 0
= 2101 2271
imp 88 2272
imp 2270 2273
= 54 8
+ 54 20
= 2276 11
imp 204 2277
imp 2275 2278
all 2279
all 2280
spec 211 54 257
spec 2281 0 2282
spec 2280 1648 2283
spec 2274 2104 2284
mp 1827 2285 1968
+ 393 2108
= 0 2287
= 2287 0
add0 0
law 2290
+ 0 2103
+ 8 2108
= 2293 11
= 2108 0
+ 1 1415
+ 1 1422
= 2297 5
refl 2296
law 2299
subst 2298 1415 1 1999 2300
= 2108 2003
refl 2103
law 2303
subst 2302 410 1 1394 2304
subst 2295 2296 789 2301 2305
subst 2295 789 1 1356 2306
refl 2292
law 2308
subst 2294 2103 1 2307 2309
+ 0 2108
= 2287 2311
spec 56 0 257
refl 2104
law 2314
subst 2312 55 0 2313 2315
subst 2289 2292 2 2310 2316
subst 2289 2 0 2291 2317
subst 2288 2104 0 2318 2315
mp 2268 2286 2319
subst 2102 2105 417 2267 2320
spec 214 0 257
subst 750 213 417 2321 2322
mp 746 2100 2323
subst 404 418 402 745 2324
refl 383
law 2326
subst 403 383 402 2325 2327
+ 51 2103
+ 402 2329
+ 401 2103
= 2331 401
+ 437 2108
= 2333 437
+ 51 2108
+ 442 2335
= 2336 442
imp 2334 2337
imp 536 2338
+ 446 397
+ 423 2340
+ 396 2341
+ 395 2342
+ 2343 2116
= 2344 8
+ 55 2343
+ 51 2116
+ 2346 2347
= 2348 461
imp 2345 2349
imp 536 2350
all 2351
+ 467 397
+ 446 2353
+ 423 2354
+ 396 2355
+ 2356 2125
= 2357 8
+ 55 2356
+ 51 2125
+ 2359 2360
= 2361 234
imp 2358 2362
imp 555 2363
all 2364
all 2365
+ 488 397
+ 467 2367
+ 446 2368
+ 423 2369
+ 2370 96
= 2371 8
+ 55 2370
+ 2373 569
= 2374 234
imp 2372 2375
imp 555 2376
all 2377
all 2378
all 2379
spec 585 401 598
spec 2380 2103 2381
spec 2366 54 2382
spec 2352 401 2383
spec 2339 0 2384
mp 536 2385 604
+ 400 1415
= 2387 400
+ 436 1422
= 2389 436
+ 542 2158
= 2391 542
imp 2390 2392
imp 536 2393
+ 2342 1433
= 2395 8
+ 55 2342
+ 2397 2165
= 2398 461
imp 2396 2399
imp 536 2400
all 2401
+ 2355 1445
= 2403 8
+ 55 2355
+ 2405 2173
= 2406 234
imp 2404 2407
imp 555 2408
all 2409
all 2410
+ 2369 96
= 2412 8
+ 55 2369
+ 2414 569
= 2415 234
imp 2413 2416
imp 555 2417
all 2418
all 2419
all 2420
spec 585 400 598
spec 2421 1415 2422
spec 2411 54 2423
spec 2402 400 2424
spec 2394 8 2425
mp 536 2426 604
+ 399 1068
= 2428 399
+ 435 1079
= 2430 435
+ 613 1524
= 2432 613
imp 2431 2433
imp 536 2434
+ 2341 1093
= 2436 8
+ 55 2341
+ 2438 1531
= 2439 461
imp 2437 2440
imp 536 2441
all 2442
+ 2354 1108
= 2444 8
+ 55 2354
+ 2446 1539
= 2447 234
imp 2445 2448
imp 555 2449
all 2450
all 2451
+ 2368 96
= 2453 8
+ 55 2368
+ 2455 569
= 2456 234
imp 2454 2457
imp 555 2458
all 2459
all 2460
all 2461
spec 585 399 598
spec 2462 1068 2463
spec 2452 54 2464
spec 2443 399 2465
spec 2435 20 2466
mp 536 2467 604
+ 398 1067
= 2469 398
+ 434 1078
= 2471 434
+ 659 1237
= 2473 659
imp 2472 2474
imp 536 2475
+ 2340 1092
= 2477 8
+ 55 2340
+ 2479 1244
= 2480 461
imp 2478 2481
imp 536 2482
all 2483
+ 2353 1107
= 2485 8
+ 55 2353
+ 2487 1252
= 2488 234
imp 2486 2489
imp 555 2490
all 2491
all 2492
+ 2367 96
= 2494 8
+ 55 2367
+ 2496 569
= 2497 234
imp 2495 2498
imp 555 2499
all 2500
all 2501
all 2502
spec 585 398 598
spec 2503 1067 2504
spec 2493 54 2505
spec 2484 398 2506
spec 2476 96 2507
mp 536 2508 604
+ 397 1
= 2510 397
+ 703 1275
= 2512 703
imp 2511 2513
imp 536 2514
= 2510 8
= 2512 461
imp 2516 2517
imp 536 2518
all 2519
= 2512 234
imp 2516 2521
imp 555 2522
all 2523
all 2524
+ 397 96
= 2526 8
+ 703 569
= 2528 234
imp 2527 2529
imp 555 2530
all 2531
all 2532
all 2533
spec 585 397 598
spec 2534 1 2535
spec 2525 54 2536
spec 2520 397 2537
spec 2515 111 2538
mp 536 2539 604
spec 3 397 257
mp 2511 2540 2541
mp 2470 2509 2542
mp 2429 2468 2543
mp 2388 2427 2544
mp 2332 2386 2545
= 1 2329
= 384 402
+ 393 437
= 316 2549
= 1 0
+ 2549 0
= 391 2552
imp 2551 2553
imp 2550 2554
= 342 8
+ 342 1
= 2557 11
imp 2551 2558
imp 2556 2559
all 2560
= 368 8
+ 368 20
= 2563 11
imp 204 2564
imp 2562 2565
all 2566
all 2567
spec 211 384 257
spec 2568 1 2569
spec 2561 402 2570
spec 2555 2329 2571
= 316 0
+ 54 324
+ 54 315
= 2575 0
+ 55 408
+ 1648 2577
+ 416 408
= 2579 401
+ 432 427
= 2581 437
+ 55 427
+ 1658 2583
= 2584 442
imp 2582 2585
imp 422 2586
+ 455 450
= 2588 8
+ 55 450
+ 1669 2590
= 2591 461
imp 2589 2592
imp 422 2593
all 2594
+ 476 471
= 2596 8
+ 55 471
+ 1681 2598
= 2599 234
imp 2597 2600
imp 466 2601
all 2602
all 2603
spec 2147 408 2148
spec 2604 54 2605
spec 2595 401 2606
spec 2587 0 2607
mp 422 2608 531
+ 415 407
= 2610 400
+ 431 426
= 2612 436
+ 540 539
= 2614 542
imp 2613 2615
imp 422 2616
+ 454 449
= 2618 8
+ 549 548
= 2620 461
imp 2619 2621
imp 422 2622
all 2623
+ 475 470
= 2625 8
+ 559 558
= 2627 234
imp 2626 2628
imp 466 2629
all 2630
all 2631
+ 2182 496
= 2633 234
imp 2181 2634
imp 466 2635
all 2636
all 2637
all 2638
spec 512 415 525
spec 2639 407 2640
spec 2632 54 2641
spec 2624 400 2642
spec 2617 8 2643
mp 422 2644 531
+ 414 406
= 2646 399
+ 430 425
= 2648 435
+ 611 610
= 2650 613
imp 2649 2651
imp 422 2652
+ 453 448
= 2654 8
+ 620 619
= 2656 461
imp 2655 2657
imp 422 2658
all 2659
+ 474 469
= 2661 8
+ 629 628
= 2663 234
imp 2662 2664
imp 466 2665
all 2666
all 2667
+ 2221 496
= 2669 234
imp 2220 2670
imp 466 2671
all 2672
all 2673
all 2674
spec 512 414 525
spec 2675 406 2676
spec 2668 54 2677
spec 2660 399 2678
spec 2653 20 2679
mp 422 2680 531
+ 413 405
= 2682 398
+ 429 424
= 2684 434
+ 657 656
= 2686 659
imp 2685 2687
imp 422 2688
+ 452 447
= 2690 8
+ 666 665
= 2692 461
imp 2691 2693
imp 422 2694
all 2695
+ 473 468
= 2697 8
+ 675 674
= 2699 234
imp 2698 2700
imp 466 2701
all 2702
all 2703
+ 2250 496
= 2705 234
imp 992 2706
imp 466 2707
all 2708
all 2709
all 2710
spec 512 413 525
spec 2711 405 2712
spec 2704 54 2713
spec 2696 398 2714
spec 2689 96 2715
mp 422 2716 531
+ 701 700
= 2718 703
imp 699 2719
imp 422 2720
= 2718 461
imp 707 2722
imp 422 2723
all 2724
= 2718 234
imp 707 2726
imp 466 2727
all 2728
all 2729
spec 1028 54 1029
spec 2730 54 2731
spec 2725 397 2732
spec 2721 111 2733
mp 422 2734 531
mp 699 2735 740
mp 2683 2717 2736
mp 2647 2681 2737
mp 2611 2645 2738
mp 2580 2609 2739
= 324 2577
= 315 0
= 2575 2271
imp 2742 2743
imp 2270 2744
= 341 0
+ 54 341
= 2747 11
imp 2746 2748
imp 2275 2749
all 2750
spec 2281 324 2282
spec 2751 1648 2752
spec 2745 2577 2753
mp 1827 2754 1968
+ 411 405
+ 394 2756
+ 393 2757
+ 55 2758
+ 2759 1647
+ 2758 1646
= 2761 408
+ 412 424
+ 395 2763
+ 394 2764
+ 2765 1654
= 2766 427
+ 55 2765
+ 2768 1657
= 2769 2583
imp 2767 2770
imp 536 2771
+ 428 447
+ 396 2773
+ 395 2774
+ 2775 1665
= 2776 8
+ 55 2775
+ 2778 1668
= 2779 461
imp 2777 2780
imp 536 2781
all 2782
+ 451 468
+ 423 2784
+ 396 2785
+ 2786 1677
= 2787 8
+ 55 2786
+ 2789 1680
= 2790 234
imp 2788 2791
imp 555 2792
all 2793
all 2794
+ 472 489
+ 446 2796
+ 423 2797
+ 2798 96
= 2799 8
+ 55 2798
+ 2801 569
= 2802 234
imp 2800 2803
imp 555 2804
all 2805
all 2806
all 2807
spec 585 2758 598
spec 2808 1646 2809
spec 2795 54 2810
spec 2783 408 2811
spec 2772 0 2812
mp 536 2813 604
+ 2757 1645
= 2815 407
+ 2764 1653
= 2817 426
+ 55 2764
+ 2819 1711
= 2820 539
imp 2818 2821
imp 536 2822
+ 2774 1664
= 2824 8
+ 55 2774
+ 2826 1718
= 2827 461
imp 2825 2828
imp 536 2829
all 2830
+ 2785 1676
= 2832 8
+ 55 2785
+ 2834 1726
= 2835 234
imp 2833 2836
imp 555 2837
all 2838
all 2839
+ 2797 96
= 2841 8
+ 55 2797
+ 2843 569
= 2844 234
imp 2842 2845
imp 555 2846
all 2847
all 2848
all 2849
spec 585 2757 598
spec 2850 1645 2851
spec 2840 54 2852
spec 2831 407 2853
spec 2823 8 2854
mp 536 2855 604
+ 2756 1644
= 2857 406
+ 2763 1652
= 2859 425
+ 55 2763
+ 2861 1753
= 2862 610
imp 2860 2863
imp 536 2864
+ 2773 1663
= 2866 8
+ 55 2773
+ 2868 1760
= 2869 461
imp 2867 2870
imp 536 2871
all 2872
+ 2784 1675
= 2874 8
+ 55 2784
+ 2876 1768
= 2877 234
imp 2875 2878
imp 555 2879
all 2880
all 2881
+ 2796 96
= 2883 8
+ 55 2796
+ 2885 569
= 2886 234
imp 2884 2887
imp 555 2888
all 2889
all 2890
all 2891
spec 585 2756 598
spec 2892 1644 2893
spec 2882 54 2894
spec 2873 406 2895
spec 2865 20 2896
mp 536 2897 604
+ 405 1067
= 2899 405
+ 424 1078
= 2901 424
+ 51 424
+ 2903 1791
= 2904 656
imp 2902 2905
imp 422 2906
+ 447 1092
= 2908 8
+ 51 447
+ 2910 1796
= 2911 461
imp 2909 2912
imp 422 2913
all 2914
+ 468 1107
= 2916 8
+ 51 468
+ 2918 1802
= 2919 234
imp 2917 2920
imp 466 2921
all 2922
all 2923
+ 51 489
+ 2925 496
= 2926 234
imp 683 2927
imp 466 2928
all 2929
all 2930
all 2931
spec 512 405 525
spec 2932 1067 2933
spec 2924 54 2934
spec 2915 405 2935
spec 2907 96 2936
mp 422 2937 531
+ 700 1275
= 2939 700
imp 536 2940
imp 536 2941
= 2939 461
imp 1012 2943
imp 536 2944
all 2945
= 2939 234
imp 1012 2947
imp 555 2948
all 2949
all 2950
spec 725 1 726
spec 2951 54 2952
spec 2946 54 2953
spec 2942 111 2954
mp 536 2955 604
mp 536 2956 604
mp 2900 2938 2957
mp 2858 2898 2958
mp 2816 2856 2959
mp 2762 2814 2960
= 323 2759
+ 393 2765
= 314 2963
+ 2963 0
= 315 2965
imp 301 2966
imp 2964 2967
= 340 8
= 341 11
imp 1044 2970
imp 2969 2971
all 2972
= 366 8
+ 366 20
= 2975 11
imp 204 2976
imp 2974 2977
all 2978
all 2979
spec 211 323 257
spec 2980 96 2981
spec 2973 2759 2982
spec 2968 1647 2983
= 314 0
+ 393 783
+ 51 2986
+ 394 414
+ 410 2988
+ 55 2989
+ 2987 2990
+ 2986 2989
= 2992 2758
+ 394 796
+ 395 430
+ 216 2995
+ 2994 2996
= 2997 2765
+ 51 2994
+ 55 2996
+ 2999 3000
= 3001 2768
imp 2998 3002
imp 422 3003
+ 395 811
+ 396 453
+ 411 3006
+ 3005 3007
= 3008 8
+ 51 3005
+ 55 3007
+ 3010 3011
= 3012 461
imp 3009 3013
imp 422 3014
all 3015
+ 396 829
+ 423 474
+ 412 3018
+ 3017 3019
= 3020 8
+ 51 3017
+ 55 3019
+ 3022 3023
= 3024 234
imp 3021 3025
imp 466 3026
all 3027
all 3028
+ 488 1
+ 472 3030
+ 451 3031
+ 423 3032
+ 3033 96
= 3034 8
+ 51 3033
+ 3036 496
= 3037 234
imp 3035 3038
imp 466 3039
all 3040
all 3041
all 3042
spec 512 2986 525
spec 3043 2989 3044
spec 3029 54 3045
spec 3016 2758 3046
spec 3004 0 3047
mp 422 3048 531
+ 783 2988
= 3050 2757
+ 796 2995
= 3052 2764
+ 55 796
+ 51 2995
+ 3054 3055
= 3056 2819
imp 3053 3057
imp 536 3058
+ 811 3006
= 3060 8
+ 55 811
+ 51 3006
+ 3062 3063
= 3064 461
imp 3061 3065
imp 536 3066
all 3067
+ 829 3018
= 3069 8
+ 55 829
+ 51 3018
+ 3071 3072
= 3073 234
imp 3070 3074
imp 555 3075
all 3076
all 3077
+ 3032 96
= 3079 8
+ 55 3032
+ 3081 569
= 3082 234
imp 3080 3083
imp 555 3084
all 3085
all 3086
all 3087
spec 585 783 598
spec 3088 2988 3089
spec 3078 54 3090
spec 3068 2757 3091
spec 3059 8 3092
mp 536 3093 604
+ 782 414
= 3095 2756
+ 795 430
= 3097 2763
+ 55 430
+ 922 3099
= 3100 2861
imp 3098 3101
imp 422 3102
+ 810 453
= 3104 8
+ 55 453
+ 930 3106
= 3107 461
imp 3105 3108
imp 422 3109
all 3110
+ 828 474
= 3112 8
+ 55 474
+ 939 3114
= 3115 234
imp 3113 3116
imp 466 3117
all 3118
all 3119
+ 3031 96
= 3121 8
+ 51 3031
+ 3123 496
= 3124 234
imp 3122 3125
imp 466 3126
all 3127
all 3128
all 3129
spec 512 782 525
spec 3130 414 3131
spec 3120 54 3132
spec 3111 2756 3133
spec 3103 20 3134
mp 422 3135 531
+ 781 413
= 3137 405
+ 794 429
= 3139 424
+ 967 657
= 3141 2903
imp 3140 3142
imp 790 3143
+ 809 452
= 3145 8
+ 975 666
= 3147 818
imp 3146 3148
imp 790 3149
all 3150
+ 827 473
= 3152 8
+ 984 675
= 3154 234
imp 3153 3155
imp 823 3156
all 3157
all 3158
+ 3030 96
= 3160 8
+ 51 3030
+ 3162 569
= 3163 234
imp 3161 3164
imp 823 3165
all 3166
all 3167
all 3168
spec 863 781 864
spec 3169 413 3170
spec 3159 1 3171
spec 3151 405 3172
spec 3144 96 3173
mp 790 3174 870
+ 1007 701
= 3176 700
imp 422 3177
imp 536 3178
= 3176 461
imp 1280 3180
imp 536 3181
all 3182
= 3176 234
imp 1280 3184
imp 555 3185
all 3186
all 3187
+ 1007 569
= 3189 234
imp 1291 3190
imp 555 3191
all 3192
all 3193
all 3194
spec 585 1 598
spec 3195 54 3196
spec 3188 54 3197
spec 3183 54 3198
spec 3179 111 3199
mp 536 3200 604
mp 422 3201 531
mp 3138 3175 3202
mp 3096 3136 3203
mp 3051 3094 3204
mp 2993 3049 3205
= 281 2990
= 322 2987
+ 410 2994
= 313 3209
= 265 0
+ 3209 0
= 314 3212
imp 3211 3213
imp 3210 3214
= 339 8
= 340 11
imp 1314 3217
imp 3216 3218
all 3219
= 365 8
+ 365 20
= 3222 11
imp 204 3223
imp 3221 3224
all 3225
all 3226
spec 211 322 257
spec 3227 281 3228
spec 3220 2987 3229
spec 3215 2990 3230
= 313 0
+ 1417 785
+ 1416 784
= 3234 2986
+ 1423 797
= 3236 2994
+ 1427 801
= 3238 2999
imp 3237 3239
imp 790 3240
+ 1434 812
= 3242 8
+ 1438 816
= 3244 818
imp 3243 3245
imp 790 3246
all 3247
+ 1446 830
= 3249 8
+ 1450 834
= 3251 234
imp 3250 3252
imp 823 3253
all 3254
all 3255
+ 451 1124
+ 423 3257
+ 3258 96
= 3259 8
+ 51 3258
+ 3261 569
= 3262 234
imp 3260 3263
imp 823 3264
all 3265
all 3266
all 3267
spec 863 1416 864
spec 3268 784 3269
spec 3256 1 3270
spec 3248 2986 3271
spec 3241 0 3272
mp 790 3273 870
+ 1415 783
= 3275 783
+ 1422 796
= 3277 796
+ 1480 877
= 3279 3054
imp 3278 3280
imp 536 3281
+ 1433 811
= 3283 8
+ 1488 885
= 3285 461
imp 3284 3286
imp 536 3287
all 3288
+ 1445 829
= 3290 8
+ 1497 894
= 3292 234
imp 3291 3293
imp 555 3294
all 3295
all 3296
+ 3257 96
= 3298 8
+ 55 3257
+ 3300 569
= 3301 234
imp 3299 3302
imp 555 3303
all 3304
all 3305
all 3306
spec 585 1415 598
spec 3307 783 3308
spec 3297 54 3309
spec 3289 783 3310
spec 3282 8 3311
mp 536 3312 604
+ 1068 782
= 3314 782
+ 1079 795
= 3316 795
+ 1524 922
= 3318 922
imp 3317 3319
imp 790 3320
+ 1093 810
= 3322 8
+ 1531 930
= 3324 818
imp 3323 3325
imp 790 3326
all 3327
+ 1108 828
= 3329 8
+ 1539 939
= 3331 234
imp 3330 3332
imp 823 3333
all 3334
all 3335
+ 51 1124
+ 3337 569
= 3338 234
imp 1218 3339
imp 823 3340
all 3341
all 3342
all 3343
spec 863 1068 864
spec 3344 782 3345
spec 3336 1 3346
spec 3328 782 3347
spec 3321 20 3348
mp 790 3349 870
+ 1067 781
= 3351 781
+ 1078 794
= 3353 794
+ 1237 967
= 3355 967
imp 3354 3356
imp 790 3357
+ 1092 809
= 3359 8
+ 1244 975
= 3361 818
imp 3360 3362
imp 790 3363
all 3364
+ 1107 827
= 3366 8
+ 1252 984
= 3368 234
imp 3367 3369
imp 823 3370
all 3371
all 3372
+ 1261 569
= 3374 234
imp 1260 3375
imp 823 3376
all 3377
all 3378
all 3379
spec 863 1067 864
spec 3380 781 3381
spec 3373 1 3382
spec 3365 781 3383
spec 3358 96 3384
mp 790 3385 870
+ 1275 1007
= 3387 1007
imp 790 3388
imp 422 3389
= 789 8
= 3387 461
imp 3391 3392
imp 422 3393
all 3394
= 3387 234
imp 3391 3396
imp 466 3397
all 3398
all 3399
+ 1275 496
= 3401 234
imp 1291 3402
imp 466 3403
all 3404
all 3405
all 3406
spec 512 1 525
spec 3407 1 3408
spec 3400 54 3409
spec 3395 1 3410
spec 3390 111 3411
mp 422 3412 531
mp 790 3413 870
mp 3352 3386 3414
mp 3315 3350 3415
mp 3276 3313 3416
mp 3235 3274 3417
= 20 1972
+ 1972 0
= 313 3420
imp 1044 3421
imp 3419 3422
= 339 11
imp 1050 3424
imp 203 3425
all 3426
= 117 11
imp 204 3428
imp 1319 3429
all 3430
all 3431
spec 211 8 257
spec 3432 111 3433
spec 3427 1417 3434
spec 3423 785 3435
mp 1619 3436 2021
mp 1040 3437 2097
subst 3232 3233 2987 3418 3438
mp 3208 3231 3439
+ 51 2989
+ 3441 2104
+ 2989 2103
= 3443 2989
+ 2996 2108
= 3445 2996
+ 51 2996
+ 3447 2111
= 3448 3000
imp 3446 3449
imp 422 3450
+ 3007 2116
= 3452 8
+ 51 3007
+ 3454 2119
= 3455 461
imp 3453 3456
imp 422 3457
all 3458
+ 3019 2125
= 3460 8
+ 51 3019
+ 3462 2128
= 3463 234
imp 3461 3464
imp 466 3465
all 3466
all 3467
+ 446 2135
+ 428 3469
+ 3470 96
= 3471 8
+ 51 3470
+ 3473 496
= 3474 234
imp 3472 3475
imp 466 3476
all 3477
all 3478
all 3479
spec 512 2989 525
spec 3480 2103 3481
spec 3468 54 3482
spec 3459 2989 3483
spec 3451 0 3484
mp 422 3485 531
+ 2988 1415
= 3487 2988
+ 2995 1422
= 3489 2995
+ 3055 2158
= 3491 3055
imp 3490 3492
imp 790 3493
+ 3006 1433
= 3495 8
+ 3063 2165
= 3497 818
imp 3496 3498
imp 790 3499
all 3500
+ 3018 1445
= 3502 8
+ 3072 2173
= 3504 234
imp 3503 3505
imp 823 3506
all 3507
all 3508
+ 3469 96
= 3510 8
+ 51 3469
+ 3512 569
= 3513 234
imp 3511 3514
imp 823 3515
all 3516
all 3517
all 3518
spec 863 2988 864
spec 3519 1415 3520
spec 3509 1 3521
spec 3501 2988 3522
spec 3494 8 3523
mp 790 3524 870
+ 3099 1524
= 3526 3099
imp 2199 3527
imp 536 3528
+ 3106 1531
= 3530 461
imp 2205 3531
imp 536 3532
all 3533
+ 3114 1539
= 3535 234
imp 2212 3536
imp 555 3537
all 3538
all 3539
+ 55 2135
+ 3541 569
= 3542 234
imp 2220 3543
imp 555 3544
all 3545
all 3546
all 3547
spec 585 414 598
spec 3548 1068 3549
spec 3540 54 3550
spec 3534 414 3551
spec 3529 20 3552
mp 536 3553 604
mp 2197 3554 2264
mp 3488 3525 3555
mp 3444 3486 3556
= 280 3441
+ 410 2996
= 264 3559
+ 3559 0
= 265 3561
imp 88 3562
imp 3560 3563
= 258 8
= 326 11
imp 204 3566
imp 3565 3567
all 3568
+ 344 20
= 3570 11
imp 204 3571
imp 1627 3572
all 3573
all 3574
spec 211 280 257
spec 3575 0 3576
spec 3569 3441 3577
spec 3564 2104 3578
= 264 0
+ 1071 1648
+ 1070 416
= 3582 2989
+ 1081 432
= 3584 2996
+ 1086 1658
= 3586 3447
imp 3585 3587
imp 790 3588
+ 1095 455
= 3590 8
+ 1100 1669
= 3592 818
imp 3591 3593
imp 790 3594
all 3595
+ 1110 476
= 3597 8
+ 1115 1681
= 3599 234
imp 3598 3600
imp 823 3601
all 3602
all 3603
spec 1136 416 1137
spec 3604 1 3605
spec 3596 2989 3606
spec 3589 0 3607
mp 790 3608 870
+ 1069 415
= 3610 2988
+ 1080 431
= 3612 2995
+ 1147 540
= 3614 3055
imp 3613 3615
imp 790 3616
+ 1094 454
= 3618 8
+ 1155 549
= 3620 818
imp 3619 3621
imp 790 3622
all 3623
+ 1109 475
= 3625 8
+ 1164 559
= 3627 234
imp 3626 3628
imp 823 3629
all 3630
all 3631
+ 1174 569
= 3633 234
imp 1173 3634
imp 823 3635
all 3636
all 3637
all 3638
spec 863 1069 864
spec 3639 415 3640
spec 3632 1 3641
spec 3624 2988 3642
spec 3617 8 3643
mp 790 3644 870
+ 1068 414
= 3646 414
+ 1079 430
= 3648 430
+ 1192 611
= 3650 3099
imp 3649 3651
imp 536 3652
+ 1093 453
= 3654 8
+ 1200 620
= 3656 461
imp 3655 3657
imp 536 3658
all 3659
+ 1108 474
= 3661 8
+ 1209 629
= 3663 234
imp 3662 3664
imp 555 3665
all 3666
all 3667
spec 1226 414 1227
spec 3668 54 3669
spec 3660 414 3670
spec 3653 20 3671
mp 536 3672 604
+ 1237 657
= 3674 657
imp 1236 3675
imp 790 3676
+ 1244 666
= 3678 818
imp 1243 3679
imp 790 3680
all 3681
+ 1252 675
= 3683 234
imp 1251 3684
imp 823 3685
all 3686
all 3687
spec 3380 413 3381
spec 3688 1 3689
spec 3682 413 3690
spec 3677 96 3691
mp 790 3692 870
mp 1234 3693 1305
mp 3647 3673 3694
mp 3611 3645 3695
mp 3583 3609 3696
= 264 1315
imp 1831 3698
imp 1313 3699
= 258 11
imp 1831 3701
imp 1319 3702
all 3703
spec 1331 54 1332
spec 3704 1071 3705
spec 3700 1648 3706
mp 1311 3707 1411
mp 1827 3708 1968
subst 3580 3581 3441 3697 3709
mp 3558 3579 3710
mp 2268 3711 2319
subst 3211 3442 2990 3557 3712
mp 3207 3440 3713
subst 2985 2991 2759 3206 3714
mp 2962 2984 3715
mp 1828 3716 1913
subst 2742 2760 2577 2961 3717
mp 2741 2755 3718
subst 2576 2578 402 2740 3719
spec 214 324 257
subst 2573 2574 402 3720 3721
mp 2548 2572 3722
= 1 2103
= 1 1916
imp 2551 3725
spec 220 1 1919
spec 3726 2103 3727
= 1 1415
= 1 217
imp 2551 3730
spec 1928 1 1929
spec 3731 1415 3732
= 1 1068
= 1 1925
imp 2551 3735
spec 1938 1 1939
spec 3736 1068 3737
= 1 1067
= 1 1935
imp 2551 3740
spec 1948 1 1949
spec 3741 1067 3742
= 1 1
= 1 1945
imp 2551 3745
spec 1958 1 1959
spec 3746 1 3747
refl 1
law 3749
mp 3744 3748 3750
mp 3739 3743 3751
mp 3734 3738 3752
mp 3729 3733 3753
mp 3724 3728 3754
mp 2547 3723 3755
subst 392 2330 402 2546 3756
subst 392 402 383 2328 3757
mp 389 390 3758
intro 3759
mp 338 387 3760
+ 328 0
= 3762 314
imp 3763 83
all 3764
imp 3765 83
+ 347 0
= 3767 340
imp 3768 83
all 3769
imp 3770 83
+ 340 8
= 353 3772
imp 3773 83
all 3774
imp 3775 83
imp 166 3776
imp 3771 3777
+ 764 0
= 3779 366
imp 3780 83
all 3781
imp 3782 83
+ 766 0
+ 366 8
= 3784 3785
imp 3786 83
all 3787
imp 3788 83
imp 92 3789
imp 3783 3790
all 3791
+ 364 54
+ 3793 224
+ 223 3794
+ 3795 487
+ 3796 0
= 3797 96
imp 3798 83
all 3799
imp 3800 83
+ 3796 20
+ 3802 0
= 3803 119
imp 3804 83
all 3805
imp 3806 83
imp 92 3807
imp 3801 3808
all 3809
all 3810
spec 128 382 257
spec 3811 323 3812
spec 3792 147 3813
spec 3778 96 3814
= 268 265
imp 3816 83
all 3817
imp 3818 83
+ 327 0
= 3820 313
imp 3821 83
all 3822
imp 3823 83
+ 346 0
= 3825 339
imp 3826 83
all 3827
imp 3828 83
+ 223 0
= 3830 8
imp 3831 83
all 3832
imp 3833 83
+ 339 8
= 3767 3835
imp 3836 83
all 3837
imp 3838 83
imp 3834 3839
imp 3829 3840
+ 763 0
= 3842 365
imp 3843 83
all 3844
imp 3845 83
+ 1056 0
+ 365 8
= 3847 3848
imp 3849 83
all 3850
imp 3851 83
imp 92 3852
imp 3846 3853
all 3854
+ 3795 0
= 3856 96
imp 3857 83
all 3858
imp 3859 83
+ 3795 20
+ 3861 0
= 3862 119
imp 3863 83
all 3864
imp 3865 83
imp 92 3866
imp 3860 3867
all 3868
all 3869
spec 128 381 257
spec 3870 322 3871
spec 3855 111 3872
spec 3841 281 3873
+ 326 0
= 3875 224
imp 3876 83
all 3877
imp 3878 83
+ 345 0
= 3880 8
imp 3881 83
all 3882
imp 3883 83
= 3825 119
imp 3885 83
all 3886
imp 3887 83
imp 3884 3888
imp 116 3889
= 268 111
imp 3891 83
all 3892
imp 3893 83
+ 1326 0
+ 111 8
= 3895 3896
imp 3897 83
all 3898
imp 3899 83
imp 92 3900
imp 3894 3901
all 3902
= 3830 96
imp 3904 83
all 3905
imp 3906 83
+ 1841 0
= 3908 119
imp 3909 83
all 3910
imp 3911 83
imp 92 3912
imp 3907 3913
all 3914
all 3915
spec 128 20 257
spec 3916 8 3917
spec 3903 265 3918
spec 3890 111 3919
imp 253 296
spec 94 20 257
spec 3921 8 3922
= 0 20
refl 8
law 3925
subst 3924 8 20 257 3926
mp 40 3923 3927
mp 101 3920 3928
imp 1314 3884
spec 94 265 257
spec 3930 111 3931
mp 266 3932 257
mp 3879 3929 3933
mp 3824 3874 3934
= 111 281
imp 1044 3834
spec 94 111 257
spec 3937 281 3938
= 0 265
refl 281
law 3941
subst 3940 281 111 257 3942
mp 3936 3939 3943
mp 3819 3935 3944
mp 3766 3815 3945
mp 309 3946 257
mp 334 3761 3947
mp 321 325 3948
intro 3949
mp 310 312 3950
mp 296 305 3951
s 111
+ 3953 0
= 3954 8
imp 3955 83
all 3956
imp 3957 83
imp 3958 83
s 224
+ 3960 0
= 3961 8
imp 3962 83
all 3963
imp 3964 83
imp 3965 83
imp 3966 252
spec 201 96 257
spec 3967 0 3968
+ 328 8
s 3970
+ 3971 0
= 3972 3970
imp 3973 83
all 3974
imp 3975 83
+ 382 0
spec 143 3977 257
+ 314 3953
+ 3979 0
= 3980 3970
imp 3981 83
all 3982
imp 3983 83
= 3972 3979
imp 3985 83
all 3986
imp 3987 83
+ 347 20
s 3989
+ 3990 0
+ 340 3960
= 3991 3992
imp 3993 83
all 3994
imp 3995 83
+ 3992 0
= 3997 8
imp 3998 83
all 3999
imp 4000 83
= 3991 8
imp 4002 83
all 4003
imp 4004 83
imp 4001 4005
imp 3996 4006
+ 764 96
s 4008
+ 4009 0
= 4010 20
imp 4011 83
all 4012
imp 4013 83
= 4010 8
imp 4015 83
all 4016
imp 4017 83
imp 92 4018
imp 4014 4019
all 4020
s 96
+ 323 4022
s 3977
spec 109 4024 257
spec 4021 4023 4025
spec 4007 3977 4026
+ 4024 1
= 4028 4023
spec 3986 1 257
+ 3971 1
= 4031 0
= 0 3979
= 3979 0
+ 2759 1414
+ 2758 1413
= 4036 401
+ 2765 1421
= 4038 437
+ 2768 1426
= 4040 442
imp 4039 4041
imp 536 4042
+ 2775 1432
= 4044 8
+ 2778 1437
= 4046 461
imp 4045 4047
imp 536 4048
all 4049
+ 2786 1444
= 4051 8
+ 2789 1449
= 4053 234
imp 4052 4054
imp 555 4055
all 4056
all 4057
spec 2808 1413 2809
spec 4058 54 4059
spec 4050 401 4060
spec 4043 0 4061
mp 536 4062 604
+ 2757 1072
= 4064 400
+ 2764 1082
= 4066 436
+ 2819 1479
= 4068 542
imp 4067 4069
imp 536 4070
+ 2774 1096
= 4072 8
+ 2826 1487
= 4074 461
imp 4073 4075
imp 536 4076
all 4077
+ 2785 1111
= 4079 8
+ 2834 1496
= 4081 234
imp 4080 4082
imp 555 4083
all 4084
all 4085
spec 2850 1072 2851
spec 4086 54 4087
spec 4078 400 4088
spec 4071 8 4089
mp 536 4090 604
+ 2756 777
= 4092 399
+ 2763 791
= 4094 435
+ 2861 1193
= 4096 613
imp 4095 4097
imp 536 4098
+ 2773 806
= 4100 8
+ 2868 1201
= 4102 461
imp 4101 4103
imp 536 4104
all 4105
+ 2784 824
= 4107 8
+ 2876 1210
= 4109 234
imp 4108 4110
imp 555 4111
all 4112
all 4113
spec 2892 777 2893
spec 4114 54 4115
spec 4106 399 4116
spec 4099 20 4117
mp 536 4118 604
+ 2903 966
= 4120 659
imp 655 4121
imp 422 4122
+ 2910 974
= 4124 461
imp 664 4125
imp 422 4126
all 4127
+ 2918 983
= 4129 234
imp 673 4130
imp 466 4131
all 4132
all 4133
spec 2932 413 2933
spec 4134 54 4135
spec 4128 398 4136
spec 4123 96 4137
mp 422 4138 531
mp 653 4139 741
mp 4093 4119 4140
mp 4065 4091 4141
mp 4037 4063 4142
= 4022 1414
= 3953 0
= 3979 2965
imp 4145 4146
imp 2964 4147
= 3960 0
= 3992 11
imp 4149 4150
imp 2969 4151
all 4152
spec 2980 4022 2981
spec 4153 2759 4154
spec 4148 1414 4155
mp 2962 4156 3715
+ 54 111
= 4158 0
+ 1648 1647
+ 416 1646
= 4161 1413
+ 432 1654
= 4163 1421
+ 1658 1657
= 4165 1426
imp 4164 4166
imp 790 4167
+ 455 1665
= 4169 8
+ 1669 1668
= 4171 818
imp 4170 4172
imp 790 4173
all 4174
+ 476 1677
= 4176 8
+ 1681 1680
= 4178 234
imp 4177 4179
imp 823 4180
all 4181
all 4182
+ 2140 569
= 4184 234
imp 2139 4185
imp 823 4186
all 4187
all 4188
all 4189
spec 863 416 864
spec 4190 1646 4191
spec 4183 1 4192
spec 4175 1413 4193
spec 4168 0 4194
mp 790 4195 870
+ 415 1645
= 4197 1072
+ 431 1653
= 4199 1082
+ 540 1711
= 4201 1479
imp 4200 4202
imp 790 4203
+ 454 1664
= 4205 8
+ 549 1718
= 4207 818
imp 4206 4208
imp 790 4209
all 4210
+ 475 1676
= 4212 8
+ 559 1726
= 4214 234
imp 4213 4215
imp 823 4216
all 4217
all 4218
spec 2189 1645 2190
spec 4219 1 4220
spec 4211 1072 4221
spec 4204 8 4222
mp 790 4223 870
+ 414 1644
= 4225 777
+ 430 1652
= 4227 791
+ 611 1753
= 4229 1193
imp 4228 4230
imp 790 4231
+ 453 1663
= 4233 8
+ 620 1760
= 4235 818
imp 4234 4236
imp 790 4237
all 4238
+ 474 1675
= 4240 8
+ 629 1768
= 4242 234
imp 4241 4243
imp 823 4244
all 4245
all 4246
spec 2228 1644 2229
spec 4247 1 4248
spec 4239 777 4249
spec 4232 20 4250
mp 790 4251 870
+ 657 1791
= 4253 966
imp 1563 4254
imp 422 4255
+ 666 1796
= 4257 461
imp 1569 4258
imp 422 4259
all 4260
+ 675 1802
= 4262 234
imp 1576 4263
imp 466 4264
all 4265
all 4266
spec 2711 1067 2712
spec 4267 54 4268
spec 4261 413 4269
spec 4256 96 4270
mp 422 4271 531
mp 1561 4272 1614
mp 4226 4252 4273
mp 4198 4224 4274
mp 4162 4196 4275
= 4158 2271
imp 301 4277
imp 2270 4278
= 586 11
imp 1044 4280
imp 2275 4281
all 4282
spec 2281 96 2282
spec 4283 1648 4284
spec 4279 1647 4285
mp 1827 4286 1968
mp 1828 4287 1913
subst 4159 4160 1414 4276 4288
spec 214 96 257
subst 4145 717 1414 4289 4290
mp 4144 4157 4291
subst 4034 4035 402 4143 4292
refl 4023
law 4294
subst 4033 4023 402 4293 4295
= 4024 402
= 3971 2549
= 4031 2552
imp 2551 4299
imp 4298 4300
= 3990 8
+ 3990 1
= 4303 11
imp 2551 4304
imp 4302 4305
all 4306
= 4009 8
+ 4009 20
= 4309 11
imp 204 4310
imp 4308 4311
all 4312
all 4313
spec 211 4024 257
spec 4314 1 4315
spec 4307 402 4316
spec 4301 2329 4317
= 3971 0
+ 54 3977
+ 54 3970
= 4321 0
= 3977 2577
= 3970 0
= 4321 2271
imp 4324 4325
imp 2270 4326
= 3989 0
+ 54 3989
= 4329 11
imp 4328 4330
imp 2275 4331
all 4332
spec 2281 3977 2282
spec 4333 1648 4334
spec 4327 2577 4335
mp 1827 4336 1968
+ 409 2104
+ 408 2103
= 4339 408
+ 427 2108
= 4341 427
+ 439 2111
= 4343 2583
imp 4342 4344
imp 422 4345
+ 450 2116
= 4347 8
+ 458 2119
= 4349 461
imp 4348 4350
imp 422 4351
all 4352
+ 471 2125
= 4354 8
+ 479 2128
= 4356 234
imp 4355 4357
imp 466 4358
all 4359
all 4360
spec 503 2103 526
spec 4361 54 4362
spec 4353 408 4363
spec 4346 0 4364
mp 422 4365 531
+ 407 1415
= 4367 407
+ 426 1422
= 4369 426
+ 539 2158
= 4371 539
imp 4370 4372
imp 536 4373
+ 449 1433
= 4375 8
+ 548 2165
= 4377 461
imp 4376 4378
imp 536 4379
all 4380
+ 470 1445
= 4382 8
+ 558 2173
= 4384 234
imp 4383 4385
imp 555 4386
all 4387
all 4388
spec 576 1415 599
spec 4389 54 4390
spec 4381 407 4391
spec 4374 8 4392
mp 536 4393 604
+ 406 1068
= 4395 406
+ 425 1079
= 4397 425
+ 610 1524
= 4399 610
imp 4398 4400
imp 536 4401
+ 448 1093
= 4403 8
+ 619 1531
= 4405 461
imp 4404 4406
imp 536 4407
all 4408
+ 469 1108
= 4410 8
+ 628 1539
= 4412 234
imp 4411 4413
imp 555 4414
all 4415
all 4416
spec 645 1068 646
spec 4417 54 4418
spec 4409 406 4419
spec 4402 20 4420
mp 536 4421 604
+ 656 1237
= 4423 656
imp 2902 4424
imp 536 4425
+ 665 1244
= 4427 461
imp 2909 4428
imp 536 4429
all 4430
+ 674 1252
= 4432 234
imp 2917 4433
imp 555 4434
all 4435
all 4436
spec 691 1067 692
spec 4437 54 4438
spec 4431 405 4439
spec 4426 96 4440
mp 536 4441 604
mp 2900 4442 2957
mp 4396 4422 4443
mp 4368 4394 4444
mp 4340 4366 4445
= 3970 751
imp 88 4447
imp 749 4448
= 3989 11
imp 204 4450
imp 755 4451
all 4452
spec 771 0 772
spec 4453 409 4454
spec 4449 2104 4455
mp 747 4456 2099
mp 2268 4457 2319
subst 4324 4338 2577 4446 4458
mp 4323 4337 4459
subst 4322 2578 402 2740 4460
spec 214 3977 257
subst 4319 4320 402 4461 4462
mp 4297 4318 4463
mp 2547 4464 3755
subst 4032 2330 402 2546 4465
subst 4032 402 4023 4296 4466
mp 4029 4030 4467
intro 4468
mp 3988 4027 4469
+ 314 0
= 4471 328
imp 4472 83
all 4473
imp 4474 83
+ 340 0
= 4476 347
imp 4477 83
all 4478
imp 4479 83
+ 347 8
= 3997 4481
imp 4482 83
all 4483
imp 4484 83
imp 3965 4485
imp 4480 4486
+ 366 0
= 4488 764
imp 4489 83
all 4490
imp 4491 83
+ 2975 0
+ 764 8
= 4493 4494
imp 4495 83
all 4496
imp 4497 83
imp 92 4498
imp 4492 4499
all 4500
+ 224 487
+ 4502 762
+ 4503 0
= 4504 96
imp 4505 83
all 4506
imp 4507 83
+ 4503 20
+ 4509 0
= 4510 119
imp 4511 83
all 4512
imp 4513 83
imp 92 4514
imp 4508 4515
all 4516
all 4517
spec 128 323 257
spec 4518 382 4519
spec 4501 4022 4520
spec 4487 0 4521
+ 265 0
= 4523 224
imp 4524 83
all 4525
imp 4526 83
+ 313 0
= 4528 327
imp 4529 83
all 4530
imp 4531 83
+ 339 0
= 4533 346
imp 4534 83
all 4535
imp 4536 83
= 3875 8
imp 4538 83
all 4539
imp 4540 83
+ 346 8
= 4476 4542
imp 4543 83
all 4544
imp 4545 83
imp 4541 4546
imp 4537 4547
+ 365 0
= 4549 763
imp 4550 83
all 4551
imp 4552 83
+ 3222 0
+ 763 8
= 4554 4555
imp 4556 83
all 4557
imp 4558 83
imp 92 4559
imp 4553 4560
all 4561
+ 4502 0
= 4563 96
imp 4564 83
all 4565
imp 4566 83
+ 4502 20
+ 4568 0
= 4569 119
imp 4570 83
all 4571
imp 4572 83
imp 92 4573
imp 4567 4574
all 4575
all 4576
spec 128 322 257
spec 4577 381 4578
spec 4562 281 4579
spec 4548 111 4580
= 268 326
imp 4582 83
all 4583
imp 4584 83
= 97 111
imp 4586 83
all 4587
imp 4588 83
= 4533 3896
imp 4590 83
all 4591
imp 4592 83
imp 3834 4593
imp 4589 4594
= 112 224
imp 4596 83
all 4597
imp 4598 83
+ 224 8
= 118 4600
imp 4601 83
all 4602
imp 4603 83
imp 92 4604
imp 4599 4605
all 4606
= 268 96
imp 4608 83
all 4609
imp 4610 83
= 3895 119
imp 4612 83
all 4613
imp 4614 83
imp 92 4615
imp 4611 4616
all 4617
all 4618
spec 128 8 257
spec 4619 20 4620
spec 4607 111 4621
spec 4595 265 4622
imp 204 105
spec 94 8 257
spec 4624 20 4625
mp 254 4626 257
mp 178 4623 4627
= 111 265
spec 3937 265 3938
= 0 326
refl 265
law 4632
subst 4631 265 111 257 4633
mp 4629 4630 4634
mp 4585 4628 4635
mp 4532 4581 4636
imp 3211 4541
spec 94 281 257
spec 4638 111 4639
mp 282 4640 257
mp 4527 4637 4641
mp 4475 4522 4642
mp 3958 4643 257
mp 3984 4470 4644
mp 3976 3978 4645
intro 4646
mp 3959 3969 4647
mp 292 3952 4648
intro 4649
= 3961 264
imp 4651 83
all 4652
imp 4653 83
imp 4654 83
s 223
+ 4656 0
= 4657 8
imp 4658 83
all 4659
imp 4660 83
imp 4661 83
= 11 223
imp 4663 83
all 4664
imp 4665 83
imp 4662 4666
spec 201 111 257
spec 4667 280 4668
+ 224 264
s 4670
+ 4671 0
= 4672 4670
imp 4673 83
all 4674
imp 4675 83
+ 111 280
spec 143 4677 257
+ 4022 3960
+ 4679 0
= 4680 4670
imp 4681 83
all 4682
imp 4683 83
= 4672 4679
imp 4685 83
all 4686
imp 4687 83
+ 223 258
s 4689
+ 4690 0
+ 3953 4656
= 4691 4692
imp 4693 83
all 4694
imp 4695 83
+ 4692 0
= 4697 8
imp 4698 83
all 4699
imp 4700 83
= 4691 8
imp 4702 83
all 4703
imp 4704 83
imp 4701 4705
imp 4696 4706
+ 364 344
s 4708
+ 4709 0
= 4710 20
imp 4711 83
all 4712
imp 4713 83
= 4710 8
imp 4715 83
all 4716
imp 4717 83
imp 92 4718
imp 4714 4719
all 4720
+ 130 3953
s 4677
spec 109 4723 257
spec 4721 4722 4724
spec 4707 4677 4725
+ 4723 1
= 4727 4722
spec 4686 1 257
+ 4671 1
= 4730 0
+ 411 398
+ 394 4732
+ 410 4733
+ 51 4734
= 0 4679
= 4679 0
+ 216 2756
+ 410 4738
+ 51 4739
+ 3441 4740
+ 2989 4739
= 4742 4734
+ 411 2763
+ 216 4744
+ 2996 4745
+ 412 434
+ 395 4747
+ 216 4748
= 4746 4749
+ 51 4745
+ 3447 4751
+ 51 4749
= 4752 4753
imp 4750 4754
imp 790 4755
+ 412 2773
+ 411 4757
+ 3007 4758
= 4759 8
+ 51 4758
+ 3454 4761
= 4762 818
imp 4760 4763
imp 790 4764
all 4765
+ 428 2784
+ 412 4767
+ 3019 4768
= 4769 8
+ 51 4768
+ 3462 4771
= 4772 234
imp 4770 4773
imp 823 4774
all 4775
all 4776
+ 3473 569
= 4778 234
imp 3472 4779
imp 823 4780
all 4781
all 4782
all 4783
spec 863 2989 864
spec 4784 4739 4785
spec 4777 1 4786
spec 4766 4734 4787
spec 4756 0 4788
mp 790 4789 870
+ 2988 4738
= 4791 4733
+ 2995 4744
= 4793 4748
+ 51 4744
+ 3055 4795
+ 51 4748
= 4796 4797
imp 4794 4798
imp 790 4799
+ 3006 4757
= 4801 8
+ 51 4757
+ 3063 4803
= 4804 818
imp 4802 4805
imp 790 4806
all 4807
+ 3018 4767
= 4809 8
+ 51 4767
+ 3072 4811
= 4812 234
imp 4810 4813
imp 823 4814
all 4815
all 4816
spec 3519 4738 3520
spec 4817 1 4818
spec 4808 4733 4819
spec 4800 8 4820
mp 790 4821 870
+ 414 2756
= 4823 4732
+ 430 2763
= 4825 4747
+ 51 2763
+ 3099 4827
+ 55 4747
= 4828 4829
imp 4826 4830
imp 536 4831
+ 453 2773
= 4833 8
+ 51 2773
+ 3106 4835
= 4836 461
imp 4834 4837
imp 536 4838
all 4839
+ 474 2784
= 4841 8
+ 51 2784
+ 3114 4843
= 4844 234
imp 4842 4845
imp 555 4846
all 4847
all 4848
spec 3548 2756 3549
spec 4849 54 4850
spec 4840 4732 4851
spec 4832 20 4852
mp 536 4853 604
+ 657 2903
+ 51 434
= 4855 4856
imp 2685 4857
imp 790 4858
+ 666 2910
= 4860 818
imp 2691 4861
imp 790 4862
all 4863
+ 675 2918
= 4865 234
imp 2698 4866
imp 823 4867
all 4868
all 4869
spec 2257 405 2258
spec 4870 1 4871
spec 4864 398 4872
spec 4859 96 4873
mp 790 4874 870
mp 2683 4875 2736
mp 4824 4854 4876
mp 4792 4822 4877
mp 4743 4790 4878
= 3953 4740
= 130 3441
= 4022 3559
= 4679 3561
imp 4149 4883
imp 4882 4884
= 3953 8
= 4656 0
= 4692 11
imp 4887 4888
imp 4886 4889
all 4890
= 3960 8
+ 3960 20
= 4893 11
imp 204 4894
imp 4892 4895
all 4896
all 4897
spec 211 130 257
spec 4898 3953 4899
spec 4891 3441 4900
spec 4885 4740 4901
= 4022 0
= 717 0
+ 1648 1071
+ 416 1070
= 4906 2989
+ 432 1081
= 4908 2996
+ 1658 1086
= 4910 3447
imp 4909 4911
imp 790 4912
+ 455 1095
= 4914 8
+ 1669 1100
= 4916 818
imp 4915 4917
imp 790 4918
all 4919
+ 476 1110
= 4921 8
+ 1681 1115
= 4923 234
imp 4922 4924
imp 823 4925
all 4926
all 4927
spec 4190 1070 4191
spec 4928 1 4929
spec 4920 2989 4930
spec 4913 0 4931
mp 790 4932 870
+ 415 1069
= 4934 2988
+ 431 1080
= 4936 2995
+ 540 1147
= 4938 3055
imp 4937 4939
imp 790 4940
+ 454 1094
= 4942 8
+ 549 1155
= 4944 818
imp 4943 4945
imp 790 4946
all 4947
+ 475 1109
= 4949 8
+ 559 1164
= 4951 234
imp 4950 4952
imp 823 4953
all 4954
all 4955
spec 2189 1069 2190
spec 4956 1 4957
spec 4948 2988 4958
spec 4941 8 4959
mp 790 4960 870
+ 611 1192
= 4962 3099
imp 2199 4963
imp 422 4964
+ 620 1200
= 4966 461
imp 2205 4967
imp 422 4968
all 4969
+ 629 1209
= 4971 234
imp 2212 4972
imp 466 4973
all 4974
all 4975
spec 2675 1068 2676
spec 4976 54 4977
spec 4970 414 4978
spec 4965 20 4979
mp 422 4980 531
mp 2197 4981 2264
mp 4935 4961 4982
mp 4907 4933 4983
= 717 2271
imp 253 4985
imp 2270 4986
= 4158 11
imp 301 4988
imp 2275 4989
all 4990
spec 2281 20 2282
spec 4991 1648 4992
spec 4987 1071 4993
mp 1827 4994 1968
mp 1311 4995 1411
subst 4904 4905 3441 4984 4996
spec 214 20 257
subst 4903 2276 3441 4997 4998
mp 4881 4902 4999
= 586 0
+ 1648 785
+ 416 784
= 5003 4739
+ 432 797
= 5005 4745
+ 1658 801
= 5007 4751
imp 5006 5008
imp 790 5009
+ 455 812
= 5011 8
+ 1669 816
= 5013 818
imp 5012 5014
imp 790 5015
all 5016
+ 476 830
= 5018 8
+ 1681 834
= 5020 234
imp 5019 5021
imp 823 5022
all 5023
all 5024
spec 4190 784 4191
spec 5025 1 5026
spec 5017 4739 5027
spec 5010 0 5028
mp 790 5029 870
+ 415 783
= 5031 4738
+ 431 796
= 5033 4744
+ 540 877
= 5035 4795
imp 5034 5036
imp 790 5037
+ 454 811
= 5039 8
+ 549 885
= 5041 818
imp 5040 5042
imp 790 5043
all 5044
+ 475 829
= 5046 8
+ 559 894
= 5048 234
imp 5047 5049
imp 823 5050
all 5051
all 5052
spec 2189 783 2190
spec 5053 1 5054
spec 5045 4738 5055
spec 5038 8 5056
mp 790 5057 870
+ 414 782
= 5059 2756
+ 430 795
= 5061 2763
+ 611 922
= 5063 4827
imp 5062 5064
imp 790 5065
+ 453 810
= 5067 8
+ 620 930
= 5069 818
imp 5068 5070
imp 790 5071
all 5072
+ 474 828
= 5074 8
+ 629 939
= 5076 234
imp 5075 5077
imp 823 5078
all 5079
all 5080
spec 2228 782 2229
spec 5081 1 5082
spec 5073 2756 5083
spec 5066 20 5084
mp 790 5085 870
+ 657 967
= 5087 2903
imp 965 5088
imp 790 5089
+ 666 975
= 5091 818
imp 973 5092
imp 790 5093
all 5094
+ 675 984
= 5096 234
imp 982 5097
imp 823 5098
all 5099
all 5100
spec 2257 781 2258
spec 5101 1 5102
spec 5095 405 5103
spec 5090 96 5104
mp 790 5105 870
mp 963 5106 1035
mp 5060 5086 5107
mp 5032 5058 5108
mp 5004 5030 5109
= 586 2271
imp 1044 5111
imp 2270 5112
+ 54 223
= 5114 11
imp 1050 5115
imp 2275 5116
all 5117
spec 2281 111 2282
spec 5118 1648 5119
spec 5113 785 5120
mp 1827 5121 1968
mp 1040 5122 2097
subst 5001 5002 4740 5110 5123
spec 214 111 257
subst 4149 4158 4740 5124 5125
mp 4880 5000 5126
subst 4737 4741 4735 4879 5127
refl 4722
law 5129
subst 4736 4722 4735 5128 5130
+ 4735 2329
+ 4734 2103
= 5133 4734
+ 4749 2108
= 5135 4749
+ 4753 2335
= 5137 4753
imp 5136 5138
imp 790 5139
+ 428 2340
+ 396 5141
+ 411 5142
+ 5143 2116
= 5144 8
+ 51 5143
+ 5146 2347
= 5147 818
imp 5145 5148
imp 790 5149
all 5150
+ 451 2353
+ 423 5152
+ 412 5153
+ 5154 2125
= 5155 8
+ 51 5154
+ 5157 2360
= 5158 234
imp 5156 5159
imp 823 5160
all 5161
all 5162
+ 472 2367
+ 446 5164
+ 428 5165
+ 5166 96
= 5167 8
+ 51 5166
+ 5169 569
= 5170 234
imp 5168 5171
imp 823 5172
all 5173
all 5174
all 5175
spec 863 4734 864
spec 5176 2103 5177
spec 5163 1 5178
spec 5151 4734 5179
spec 5140 0 5180
mp 790 5181 870
+ 4733 1415
= 5183 4733
+ 4748 1422
= 5185 4748
+ 4797 2158
= 5187 4797
imp 5186 5188
imp 790 5189
+ 5142 1433
= 5191 8
+ 51 5142
+ 5193 2165
= 5194 818
imp 5192 5195
imp 790 5196
all 5197
+ 5153 1445
= 5199 8
+ 51 5153
+ 5201 2173
= 5202 234
imp 5200 5203
imp 823 5204
all 5205
all 5206
+ 5165 96
= 5208 8
+ 51 5165
+ 5210 569
= 5211 234
imp 5209 5212
imp 823 5213
all 5214
all 5215
all 5216
spec 863 4733 864
spec 5217 1415 5218
spec 5207 1 5219
spec 5198 4733 5220
spec 5190 8 5221
mp 790 5222 870
+ 4732 1068
= 5224 4732
+ 4747 1079
= 5226 4747
+ 4829 1524
= 5228 4829
imp 5227 5229
imp 536 5230
+ 5141 1093
= 5232 8
+ 55 5141
+ 5234 1531
= 5235 461
imp 5233 5236
imp 536 5237
all 5238
+ 5152 1108
= 5240 8
+ 55 5152
+ 5242 1539
= 5243 234
imp 5241 5244
imp 555 5245
all 5246
all 5247
+ 5164 96
= 5249 8
+ 55 5164
+ 5251 569
= 5252 234
imp 5250 5253
imp 555 5254
all 5255
all 5256
all 5257
spec 585 4732 598
spec 5258 1068 5259
spec 5248 54 5260
spec 5239 4732 5261
spec 5231 20 5262
mp 536 5263 604
+ 4856 1237
= 5265 4856
imp 2472 5266
imp 790 5267
+ 51 2340
+ 5269 1244
= 5270 818
imp 2478 5271
imp 790 5272
all 5273
+ 51 2353
+ 5275 1252
= 5276 234
imp 2486 5277
imp 823 5278
all 5279
all 5280
+ 51 2367
+ 5282 569
= 5283 234
imp 2495 5284
imp 823 5285
all 5286
all 5287
all 5288
spec 863 398 864
spec 5289 1067 5290
spec 5281 1 5291
spec 5274 398 5292
spec 5268 96 5293
mp 790 5294 870
mp 2470 5295 2542
mp 5225 5264 5296
mp 5184 5223 5297
mp 5134 5182 5298
= 4723 4735
+ 410 4749
= 4671 5301
+ 5301 0
= 4730 5303
imp 2551 5304
imp 5302 5305
= 4690 8
+ 4690 1
= 5308 11
imp 2551 5309
imp 5307 5310
all 5311
= 4709 8
+ 4709 20
= 5314 11
imp 204 5315
imp 5313 5316
all 5317
all 5318
spec 211 4723 257
spec 5319 1 5320
spec 5312 4735 5321
spec 5306 2329 5322
= 4671 0
+ 54 4677
+ 54 4670
= 5326 0
+ 410 2757
+ 51 5328
+ 1648 5329
+ 416 5328
= 5331 4734
+ 216 2764
+ 432 5333
= 5334 4749
+ 51 5333
+ 1658 5336
= 5337 4753
imp 5335 5338
imp 790 5339
+ 411 2774
+ 455 5341
= 5342 8
+ 51 5341
+ 1669 5344
= 5345 818
imp 5343 5346
imp 790 5347
all 5348
+ 412 2785
+ 476 5350
= 5351 8
+ 51 5350
+ 1681 5353
= 5354 234
imp 5352 5355
imp 823 5356
all 5357
all 5358
spec 4190 5328 4191
spec 5359 1 5360
spec 5349 4734 5361
spec 5340 0 5362
mp 790 5363 870
+ 415 2757
= 5365 4733
+ 431 2764
= 5367 4748
+ 51 2764
+ 540 5369
= 5370 4797
imp 5368 5371
imp 790 5372
+ 454 2774
= 5374 8
+ 51 2774
+ 549 5376
= 5377 818
imp 5375 5378
imp 790 5379
all 5380
+ 475 2785
= 5382 8
+ 51 2785
+ 559 5384
= 5385 234
imp 5383 5386
imp 823 5387
all 5388
all 5389
spec 2189 2757 2190
spec 5390 1 5391
spec 5381 4733 5392
spec 5373 8 5393
mp 790 5394 870
+ 611 2861
= 5396 4829
imp 4826 5397
imp 422 5398
+ 620 2868
= 5400 461
imp 4834 5401
imp 422 5402
all 5403
+ 629 2876
= 5405 234
imp 4842 5406
imp 466 5407
all 5408
all 5409
spec 2675 2756 2676
spec 5410 54 5411
spec 5404 4732 5412
spec 5399 20 5413
mp 422 5414 531
mp 4824 5415 4876
mp 5366 5395 5416
mp 5332 5364 5417
= 4677 5329
= 4670 0
= 5326 2271
imp 5420 5421
imp 2270 5422
= 4689 0
+ 54 4689
= 5425 11
imp 5424 5426
imp 2275 5427
all 5428
spec 2281 4677 2282
spec 5429 1648 5430
spec 5423 5329 5431
mp 1827 5432 1968
+ 785 3441
+ 784 2989
= 5435 5328
+ 797 2996
= 5437 5333
+ 801 3447
= 5439 5336
imp 5438 5440
imp 790 5441
+ 812 3007
= 5443 8
+ 816 3454
= 5445 818
imp 5444 5446
imp 790 5447
all 5448
+ 830 3019
= 5450 8
+ 834 3462
= 5452 234
imp 5451 5453
imp 823 5454
all 5455
all 5456
+ 428 3032
+ 5458 96
= 5459 8
+ 51 5458
+ 5461 569
= 5462 234
imp 5460 5463
imp 823 5464
all 5465
all 5466
all 5467
spec 863 784 864
spec 5468 2989 5469
spec 5457 1 5470
spec 5449 5328 5471
spec 5442 0 5472
mp 790 5473 870
+ 877 3055
= 5475 5369
imp 3053 5476
imp 790 5477
+ 885 3063
= 5479 818
imp 3061 5480
imp 790 5481
all 5482
+ 894 3072
= 5484 234
imp 3070 5485
imp 823 5486
all 5487
all 5488
+ 51 3032
+ 5490 569
= 5491 234
imp 3080 5492
imp 823 5493
all 5494
all 5495
all 5496
spec 863 783 864
spec 5497 2988 5498
spec 5489 1 5499
spec 5483 2757 5500
spec 5478 8 5501
mp 790 5502 870
mp 3051 5503 3204
mp 5436 5474 5504
= 224 2027
+ 2027 0
= 4670 5507
imp 3580 5508
imp 5506 5509
= 4689 11
imp 1643 5511
imp 1840 5512
all 5513
= 364 8
+ 364 20
= 5516 11
imp 204 5517
imp 5515 5518
all 5519
all 5520
spec 211 111 257
spec 5521 280 5522
spec 5514 785 5523
spec 5510 3441 5524
mp 1040 5525 2097
mp 3558 5526 3710
subst 5420 5434 5329 5505 5527
mp 5419 5433 5528
subst 5327 5330 4735 5418 5529
spec 214 4677 257
subst 5324 5325 4735 5530 5531
mp 5300 5323 5532
mp 2547 5533 3755
subst 4731 5132 4735 5299 5534
subst 4731 4735 4722 5131 5535
mp 4728 4729 5536
intro 5537
mp 4688 4726 5538
+ 4022 0
= 5540 224
imp 5541 83
all 5542
imp 5543 83
= 3954 223
imp 5545 83
all 5546
imp 5547 83
+ 223 8
= 4697 5549
imp 5550 83
all 5551
imp 5552 83
imp 4661 5553
imp 5548 5554
= 3961 364
imp 5556 83
all 5557
imp 5558 83
+ 4893 0
+ 364 8
= 5560 5561
imp 5562 83
all 5563
imp 5564 83
imp 92 5565
imp 5559 5566
all 5567
= 4657 96
imp 5569 83
all 5570
imp 5571 83
+ 4656 20
+ 5573 0
= 5574 119
imp 5575 83
all 5576
imp 5577 83
imp 92 5578
imp 5572 5579
all 5580
all 5581
spec 128 130 257
spec 5582 111 5583
spec 5568 3953 5584
spec 5555 280 5585
mp 5544 5586 257
mp 4654 5587 257
mp 4684 5539 5588
mp 4676 4678 5589
intro 5590
mp 4655 4669 5591
mp 279 257 5592
mp 282 4650 5593
intro 5594
= 3961 258
imp 5596 83
all 5597
imp 5598 83
imp 5599 83
spec 4667 264 4668
+ 224 258
s 5602
+ 5603 0
= 5604 5602
imp 5605 83
all 5606
imp 5607 83
+ 111 264
spec 143 5609 257
+ 3953 3960
+ 5611 0
= 5612 5602
imp 5613 83
all 5614
imp 5615 83
= 5604 5611
imp 5617 83
all 5618
imp 5619 83
+ 223 344
s 5621
+ 5622 0
+ 3960 4656
= 5623 5624
imp 5625 83
all 5626
imp 5627 83
+ 5624 0
= 5629 8
imp 5630 83
all 5631
imp 5632 83
= 5623 8
imp 5634 83
all 5635
imp 5636 83
imp 5633 5637
imp 5628 5638
+ 364 761
s 5640
+ 5641 0
= 5642 20
imp 5643 83
all 5644
imp 5645 83
= 5642 8
imp 5647 83
all 5648
imp 5649 83
imp 92 5650
imp 5646 5651
all 5652
+ 4022 3953
s 5609
spec 109 5655 257
spec 5653 5654 5656
spec 5639 5609 5657
+ 5655 1
= 5659 5654
spec 5618 1 257
+ 5603 1
= 5662 0
+ 216 399
+ 410 5664
+ 51 5665
= 0 5611
= 5611 0
+ 1414 4740
+ 1413 4739
= 5670 5665
+ 1421 4745
+ 411 435
+ 216 5673
= 5672 5674
+ 1426 4751
+ 51 5674
= 5676 5677
imp 5675 5678
imp 790 5679
+ 1432 4758
= 5681 8
+ 1437 4761
= 5683 818
imp 5682 5684
imp 790 5685
all 5686
+ 1444 4768
= 5688 8
+ 1449 4771
= 5690 234
imp 5689 5691
imp 823 5692
all 5693
all 5694
spec 1468 4739 1469
spec 5695 1 5696
spec 5687 5665 5697
spec 5680 0 5698
mp 790 5699 870
+ 1072 4738
= 5701 5664
+ 1082 4744
= 5703 5673
+ 1479 4795
+ 51 5673
= 5705 5706
imp 5704 5707
imp 790 5708
+ 1096 4757
= 5710 8
+ 1487 4803
= 5712 818
imp 5711 5713
imp 790 5714
all 5715
+ 1111 4767
= 5717 8
+ 1496 4811
= 5719 234
imp 5718 5720
imp 823 5721
all 5722
all 5723
+ 1506 569
= 5725 234
imp 1505 5726
imp 823 5727
all 5728
all 5729
all 5730
spec 863 1072 864
spec 5731 4738 5732
spec 5724 1 5733
spec 5716 5664 5734
spec 5709 8 5735
mp 790 5736 870
+ 777 2756
= 5738 399
+ 791 2763
= 5740 435
+ 1193 4827
+ 51 435
= 5742 5743
imp 5741 5744
imp 790 5745
+ 806 2773
= 5747 8
+ 1201 4835
= 5749 818
imp 5748 5750
imp 790 5751
all 5752
+ 824 2784
= 5754 8
+ 1210 4843
= 5756 234
imp 5755 5757
imp 823 5758
all 5759
all 5760
spec 1553 2756 1554
spec 5761 1 5762
spec 5753 399 5763
spec 5746 20 5764
mp 790 5765 870
+ 966 2903
= 5767 659
imp 2685 5768
imp 536 5769
+ 974 2910
= 5771 461
imp 2691 5772
imp 536 5773
all 5774
+ 983 2918
= 5776 234
imp 2698 5777
imp 555 5778
all 5779
all 5780
spec 1000 405 1001
spec 5781 54 5782
spec 5775 398 5783
spec 5770 96 5784
mp 536 5785 604
mp 2683 5786 2736
mp 5739 5766 5787
mp 5702 5737 5788
mp 5671 5700 5789
= 3953 1621
= 5611 1623
imp 4149 5792
imp 5791 5793
= 5624 11
imp 4887 5795
imp 4892 5796
all 5797
= 4656 8
= 5573 11
imp 204 5800
imp 5799 5801
all 5802
all 5803
spec 211 4022 257
spec 5804 3953 5805
spec 5798 1414 5806
spec 5794 4740 5807
mp 4144 5808 4291
mp 4880 5809 5126
subst 5668 5669 5666 5790 5810
refl 5654
law 5812
subst 5667 5654 5666 5811 5813
+ 5666 2329
+ 5665 2103
= 5816 5665
+ 5674 2108
= 5818 5674
+ 5677 2335
= 5820 5677
imp 5819 5821
imp 790 5822
+ 412 2341
+ 411 5824
+ 5825 2116
= 5826 8
+ 51 5825
+ 5828 2347
= 5829 818
imp 5827 5830
imp 790 5831
all 5832
+ 428 2354
+ 412 5834
+ 5835 2125
= 5836 8
+ 51 5835
+ 5838 2360
= 5839 234
imp 5837 5840
imp 823 5841
all 5842
all 5843
+ 451 2368
+ 428 5845
+ 5846 96
= 5847 8
+ 51 5846
+ 5849 569
= 5850 234
imp 5848 5851
imp 823 5852
all 5853
all 5854
all 5855
spec 863 5665 864
spec 5856 2103 5857
spec 5844 1 5858
spec 5833 5665 5859
spec 5823 0 5860
mp 790 5861 870
+ 5664 1415
= 5863 5664
+ 5673 1422
= 5865 5673
+ 5706 2158
= 5867 5706
imp 5866 5868
imp 790 5869
+ 5824 1433
= 5871 8
+ 51 5824
+ 5873 2165
= 5874 818
imp 5872 5875
imp 790 5876
all 5877
+ 5834 1445
= 5879 8
+ 51 5834
+ 5881 2173
= 5882 234
imp 5880 5883
imp 823 5884
all 5885
all 5886
+ 5845 96
= 5888 8
+ 51 5845
+ 5890 569
= 5891 234
imp 5889 5892
imp 823 5893
all 5894
all 5895
all 5896
spec 863 5664 864
spec 5897 1415 5898
spec 5887 1 5899
spec 5878 5664 5900
spec 5870 8 5901
mp 790 5902 870
+ 5743 1524
= 5904 5743
imp 2431 5905
imp 790 5906
+ 51 2341
+ 5908 1531
= 5909 818
imp 2437 5910
imp 790 5911
all 5912
+ 51 2354
+ 5914 1539
= 5915 234
imp 2445 5916
imp 823 5917
all 5918
all 5919
+ 51 2368
+ 5921 569
= 5922 234
imp 2454 5923
imp 823 5924
all 5925
all 5926
all 5927
spec 863 399 864
spec 5928 1068 5929
spec 5920 1 5930
spec 5913 399 5931
spec 5907 20 5932
mp 790 5933 870
mp 2429 5934 2543
mp 5864 5903 5935
mp 5817 5862 5936
= 5655 5666
+ 410 5674
= 5603 5939
+ 5939 0
= 5662 5941
imp 2551 5942
imp 5940 5943
= 5622 8
+ 5622 1
= 5946 11
imp 2551 5947
imp 5945 5948
all 5949
= 5641 8
+ 5641 20
= 5952 11
imp 204 5953
imp 5951 5954
all 5955
all 5956
spec 211 5655 257
spec 5957 1 5958
spec 5950 5666 5959
spec 5944 2329 5960
= 5603 0
+ 54 5609
+ 54 5602
= 5964 0
+ 216 406
+ 410 5966
+ 51 5967
+ 1648 5968
+ 416 5967
= 5970 5665
+ 411 425
+ 216 5972
+ 432 5973
= 5974 5674
+ 51 5973
+ 1658 5976
= 5977 5677
imp 5975 5978
imp 790 5979
+ 412 448
+ 411 5981
+ 455 5982
= 5983 8
+ 51 5982
+ 1669 5985
= 5986 818
imp 5984 5987
imp 790 5988
all 5989
+ 428 469
+ 412 5991
+ 476 5992
= 5993 8
+ 51 5992
+ 1681 5995
= 5996 234
imp 5994 5997
imp 823 5998
all 5999
all 6000
spec 4190 5967 4191
spec 6001 1 6002
spec 5990 5665 6003
spec 5980 0 6004
mp 790 6005 870
+ 415 5966
= 6007 5664
+ 431 5972
= 6009 5673
+ 51 5972
+ 540 6011
= 6012 5706
imp 6010 6013
imp 790 6014
+ 454 5981
= 6016 8
+ 51 5981
+ 549 6018
= 6019 818
imp 6017 6020
imp 790 6021
all 6022
+ 475 5991
= 6024 8
+ 51 5991
+ 559 6026
= 6027 234
imp 6025 6028
imp 823 6029
all 6030
all 6031
spec 2189 5966 2190
spec 6032 1 6033
spec 6023 5664 6034
spec 6015 8 6035
mp 790 6036 870
+ 51 425
+ 611 6038
= 6039 5743
imp 2649 6040
imp 790 6041
+ 51 448
+ 620 6043
= 6044 818
imp 2655 6045
imp 790 6046
all 6047
+ 51 469
+ 629 6049
= 6050 234
imp 2662 6051
imp 823 6052
all 6053
all 6054
spec 2228 406 2229
spec 6055 1 6056
spec 6048 399 6057
spec 6042 20 6058
mp 790 6059 870
mp 2647 6060 2737
mp 6008 6037 6061
mp 5971 6006 6062
= 5609 5968
= 5602 0
= 5964 2271
imp 6065 6066
imp 2270 6067
= 5621 0
+ 54 5621
= 6070 11
imp 6069 6071
imp 2275 6072
all 6073
spec 2281 5609 2282
spec 6074 1648 6075
spec 6068 5968 6076
mp 1827 6077 1968
+ 785 1414
+ 784 1413
= 6080 5967
+ 797 1421
= 6082 5973
+ 801 1426
= 6084 5976
imp 6083 6085
imp 790 6086
+ 812 1432
= 6088 8
+ 816 1437
= 6090 818
imp 6089 6091
imp 790 6092
all 6093
+ 830 1444
= 6095 8
+ 834 1449
= 6097 234
imp 6096 6098
imp 823 6099
all 6100
all 6101
spec 5468 1413 5469
spec 6102 1 6103
spec 6094 5967 6104
spec 6087 0 6105
mp 790 6106 870
+ 783 1072
= 6108 5966
+ 796 1082
= 6110 5972
+ 877 1479
= 6112 6011
imp 6111 6113
imp 790 6114
+ 811 1096
= 6116 8
+ 885 1487
= 6118 818
imp 6117 6119
imp 790 6120
all 6121
+ 829 1111
= 6123 8
+ 894 1496
= 6125 234
imp 6124 6126
imp 823 6127
all 6128
all 6129
spec 5497 1072 5498
spec 6130 1 6131
spec 6122 5966 6132
spec 6115 8 6133
mp 790 6134 870
+ 782 777
= 6136 406
+ 795 791
= 6138 425
+ 922 1193
= 6140 6038
imp 6139 6141
imp 790 6142
+ 810 806
= 6144 8
+ 930 1201
= 6146 818
imp 6145 6147
imp 790 6148
all 6149
+ 828 824
= 6151 8
+ 939 1210
= 6153 234
imp 6152 6154
imp 823 6155
all 6156
all 6157
+ 3123 569
= 6159 234
imp 3122 6160
imp 823 6161
all 6162
all 6163
all 6164
spec 863 782 864
spec 6165 777 6166
spec 6158 1 6167
spec 6150 406 6168
spec 6143 20 6169
mp 790 6170 870
+ 967 966
= 6172 656
imp 3140 6173
imp 422 6174
+ 975 974
= 6176 461
imp 3146 6177
imp 422 6178
all 6179
+ 984 983
= 6181 234
imp 3153 6182
imp 466 6183
all 6184
all 6185
+ 3162 496
= 6187 234
imp 3161 6188
imp 466 6189
all 6190
all 6191
all 6192
spec 512 781 525
spec 6193 413 6194
spec 6186 54 6195
spec 6180 405 6196
spec 6175 96 6197
mp 422 6198 531
mp 3138 6199 3202
mp 6137 6171 6200
mp 6109 6135 6201
mp 6081 6107 6202
= 5602 5507
imp 1643 6204
imp 5506 6205
= 344 0
= 5621 11
imp 6207 6208
imp 1840 6209
all 6210
spec 5521 264 5522
spec 6211 785 6212
spec 6206 1414 6213
mp 1040 6214 2097
mp 1620 6215 1970
subst 6065 6079 5968 6203 6216
mp 6064 6078 6217
subst 5965 5969 5666 6063 6218
spec 214 5609 257
subst 5962 5963 5666 6219 6220
mp 5938 5961 6221
mp 2547 6222 3755
subst 5663 5815 5666 5937 6223
subst 5663 5666 5654 5814 6224
mp 5660 5661 6225
intro 6226
mp 5620 5658 6227
= 3954 224
imp 6229 83
all 6230
imp 6231 83
= 3961 223
imp 6233 83
all 6234
imp 6235 83
= 5629 5549
imp 6237 83
all 6238
imp 6239 83
imp 4661 6240
imp 6236 6241
= 4657 364
imp 6243 83
all 6244
imp 6245 83
= 5574 5561
imp 6247 83
all 6248
imp 6249 83
imp 92 6250
imp 6246 6251
all 6252
s 364
+ 6254 0
= 6255 96
imp 6256 83
all 6257
imp 6258 83
+ 6254 20
+ 6260 0
= 6261 119
imp 6262 83
all 6263
imp 6264 83
imp 92 6265
imp 6259 6266
all 6267
all 6268
spec 128 4022 257
spec 6269 111 6270
spec 6253 3953 6271
spec 6242 264 6272
mp 6232 6273 257
mp 5599 6274 257
mp 5616 6228 6275
mp 5608 5610 6276
intro 6277
mp 5600 5601 6278
mp 263 257 6279
mp 266 5595 6280
intro 6281
imp 288 83
imp 283 6283
mp 288 257 257
intro 6285
intro 6286
mp 6284 257 6287
intro 6288
dne 6289
mp 288 6282 6290
intro 6291
mp 283 257 257
intro 6293
intro 6294
mp 6284 257 6295
intro 6296
dne 6297
mp 283 6292 6298
intro 6299
imp 274 83
imp 267 6301
mp 274 257 257
intro 6303
intro 6304
mp 6302 257 6305
intro 6306
dne 6307
mp 274 6300 6308
intro 6309
mp 267 257 257
intro 6311
intro 6312
mp 6302 257 6313
intro 6314
dne 6315
mp 267 6310 6316
intro 6317
mp 256 257 6318
imp 187 204
imp 105 6320
spec 173 8 257
spec 6321 20 6322
= 5540 20
imp 6324 83
all 6325
imp 6326 83
imp 6327 83
imp 3959 292
spec 201 20 257
spec 6329 8 6330
+ 111 224
+ 6332 265
+ 6333 20
s 6334
+ 6335 0
= 6336 6334
imp 6337 83
all 6338
imp 6339 83
+ 96 111
+ 6341 281
+ 6342 8
spec 143 6343 257
+ 8 326
+ 6345 224
+ 6346 4022
+ 6347 0
= 6348 6334
imp 6349 83
all 6350
imp 6351 83
= 6336 6347
imp 6353 83
all 6354
imp 6355 83
+ 224 223
+ 6357 326
+ 6358 96
s 6359
+ 6360 0
+ 20 345
+ 6362 223
+ 6363 3953
= 6361 6364
imp 6365 83
all 6366
imp 6367 83
+ 6364 0
= 6369 8
imp 6370 83
all 6371
imp 6372 83
= 6361 8
imp 6374 83
all 6375
imp 6376 83
imp 6373 6377
imp 6368 6378
+ 223 364
+ 6380 345
+ 6381 111
s 6382
+ 6383 0
= 6384 20
imp 6385 83
all 6386
imp 6387 83
= 6384 8
imp 6389 83
all 6390
imp 6391 83
imp 92 6392
imp 6388 6393
all 6394
+ 0 265
+ 6396 111
+ 6397 130
s 6343
spec 109 6399 257
spec 6395 6398 6400
spec 6379 6343 6401
+ 6399 1
= 6403 6398
spec 6354 1 257
+ 6335 1
= 6406 0
= 0 6347
= 6347 0
+ 393 5966
+ 55 6410
+ 6411 3441
+ 6410 2989
= 6413 401
+ 394 5972
+ 6415 2996
= 6416 437
+ 55 6415
+ 6418 3447
= 6419 442
imp 6417 6420
imp 536 6421
+ 395 5981
+ 6423 3007
= 6424 8
+ 55 6423
+ 6426 3454
= 6427 461
imp 6425 6428
imp 536 6429
all 6430
+ 396 5991
+ 6432 3019
= 6433 8
+ 55 6432
+ 6435 3462
= 6436 234
imp 6434 6437
imp 555 6438
all 6439
all 6440
+ 451 490
+ 423 6442
+ 6443 96
= 6444 8
+ 55 6443
+ 6446 569
= 6447 234
imp 6445 6448
imp 555 6449
all 6450
all 6451
all 6452
spec 585 6410 598
spec 6453 2989 6454
spec 6441 54 6455
spec 6431 401 6456
spec 6422 0 6457
mp 536 6458 604
+ 5966 2988
= 6460 400
+ 5972 2995
= 6462 436
+ 55 5972
+ 6464 3055
= 6465 542
imp 6463 6466
imp 536 6467
+ 5981 3006
= 6469 8
+ 55 5981
+ 6471 3063
= 6472 461
imp 6470 6473
imp 536 6474
all 6475
+ 5991 3018
= 6477 8
+ 55 5991
+ 6479 3072
= 6480 234
imp 6478 6481
imp 555 6482
all 6483
all 6484
+ 6442 96
= 6486 8
+ 55 6442
+ 6488 569
= 6489 234
imp 6487 6490
imp 555 6491
all 6492
all 6493
all 6494
spec 585 5966 598
spec 6495 2988 6496
spec 6485 54 6497
spec 6476 400 6498
spec 6468 8 6499
mp 536 6500 604
+ 6038 3099
= 6502 613
imp 609 6503
imp 422 6504
+ 6043 3106
= 6506 461
imp 618 6507
imp 422 6508
all 6509
+ 6049 3114
= 6511 234
imp 627 6512
imp 466 6513
all 6514
all 6515
+ 51 490
+ 6517 496
= 6518 234
imp 637 6519
imp 466 6520
all 6521
all 6522
all 6523
spec 512 406 525
spec 6524 414 6525
spec 6516 54 6526
spec 6510 399 6527
spec 6505 20 6528
mp 422 6529 531
mp 607 6530 742
mp 6461 6501 6531
mp 6414 6459 6532
= 6397 6411
+ 393 6415
= 6346 6535
+ 6535 0
= 6347 6537
imp 4903 6538
imp 6536 6539
= 6363 8
= 6364 11
imp 4145 6542
imp 6541 6543
all 6544
+ 96 762
+ 6546 364
= 6547 8
+ 6547 20
= 6549 11
imp 204 6550
imp 6548 6551
all 6552
all 6553
spec 211 6397 257
spec 6554 130 6555
spec 6545 6411 6556
spec 6540 3441 6557
= 6346 0
+ 55 1073
+ 6560 785
+ 1073 784
= 6562 6410
+ 1083 797
= 6564 6415
+ 55 1083
+ 6566 801
= 6567 6418
imp 6565 6568
imp 536 6569
+ 1097 812
= 6571 8
+ 55 1097
+ 6573 816
= 6574 461
imp 6572 6575
imp 536 6576
all 6577
+ 1112 830
= 6579 8
+ 55 1112
+ 6581 834
= 6582 234
imp 6580 6583
imp 555 6584
all 6585
all 6586
+ 423 1457
+ 6588 96
= 6589 8
+ 55 6588
+ 6591 569
= 6592 234
imp 6590 6593
imp 555 6594
all 6595
all 6596
all 6597
spec 585 1073 598
spec 6598 784 6599
spec 6587 54 6600
spec 6578 6410 6601
spec 6570 0 6602
mp 536 6603 604
+ 1072 783
= 6605 5966
+ 1082 796
= 6607 5972
+ 1148 877
= 6609 6464
imp 6608 6610
imp 536 6611
+ 1096 811
= 6613 8
+ 1156 885
= 6615 461
imp 6614 6616
imp 536 6617
all 6618
+ 1111 829
= 6620 8
+ 1165 894
= 6622 234
imp 6621 6623
imp 555 6624
all 6625
all 6626
+ 55 1457
+ 6628 569
= 6629 234
imp 1505 6630
imp 555 6631
all 6632
all 6633
all 6634
spec 585 1072 598
spec 6635 783 6636
spec 6627 54 6637
spec 6619 5966 6638
spec 6612 8 6639
mp 536 6640 604
+ 1193 922
= 6642 6038
imp 920 6643
imp 790 6644
+ 1201 930
= 6646 818
imp 928 6647
imp 790 6648
all 6649
+ 1210 939
= 6651 234
imp 937 6652
imp 823 6653
all 6654
all 6655
spec 1553 782 1554
spec 6656 1 6657
spec 6650 406 6658
spec 6645 20 6659
mp 790 6660 870
mp 918 6661 1036
mp 6606 6641 6662
mp 6563 6604 6663
= 6396 6560
+ 393 1083
= 6345 6666
+ 6666 0
= 6346 6668
imp 1044 6669
imp 6667 6670
= 6362 8
= 6363 11
imp 1050 6673
imp 6672 6674
all 6675
= 6546 8
+ 6546 20
= 6678 11
imp 204 6679
imp 6677 6680
all 6681
all 6682
spec 211 6396 257
spec 6683 111 6684
spec 6676 6560 6685
spec 6671 785 6686
= 6345 0
+ 2104 1074
+ 2103 1073
= 6690 1073
+ 2108 1083
= 6692 1083
+ 2111 1087
= 6694 6566
imp 6693 6695
imp 536 6696
+ 2116 1097
= 6698 8
+ 2119 1101
= 6700 461
imp 6699 6701
imp 536 6702
all 6703
+ 2125 1112
= 6705 8
+ 2128 1116
= 6707 234
imp 6706 6708
imp 555 6709
all 6710
all 6711
+ 428 3257
+ 6713 96
= 6714 8
+ 55 6713
+ 6716 569
= 6717 234
imp 6715 6718
imp 555 6719
all 6720
all 6721
all 6722
spec 585 2103 598
spec 6723 1073 6724
spec 6712 54 6725
spec 6704 1073 6726
spec 6697 0 6727
mp 536 6728 604
+ 1415 1072
= 6730 1072
+ 1422 1082
= 6732 1082
+ 2158 1148
= 6734 1148
imp 6733 6735
imp 422 6736
+ 1433 1096
= 6738 8
+ 2165 1156
= 6740 461
imp 6739 6741
imp 422 6742
all 6743
+ 1445 1111
= 6745 8
+ 2173 1165
= 6747 234
imp 6746 6748
imp 466 6749
all 6750
all 6751
+ 51 3257
+ 6753 496
= 6754 234
imp 3299 6755
imp 466 6756
all 6757
all 6758
all 6759
spec 512 1415 525
spec 6760 1072 6761
spec 6752 54 6762
spec 6744 1072 6763
spec 6737 8 6764
mp 422 6765 531
+ 1524 1193
= 6767 1193
imp 1191 6768
imp 790 6769
+ 1531 1201
= 6771 818
imp 1199 6772
imp 790 6773
all 6774
+ 1539 1210
= 6776 234
imp 1208 6777
imp 823 6778
all 6779
all 6780
spec 3344 777 3345
spec 6781 1 6782
spec 6775 777 6783
spec 6770 20 6784
mp 790 6785 870
mp 1189 6786 1306
mp 6731 6766 6787
mp 6691 6729 6788
= 8 2287
+ 2287 0
= 6345 6791
imp 1314 6792
imp 6790 6793
= 6362 11
imp 1320 6795
imp 40 6796
all 6797
spec 211 0 257
spec 210 265 6799
spec 6798 2104 6800
spec 6794 1074 6801
mp 2268 6802 2319
mp 1310 6803 2023
subst 6688 6689 6560 6789 6804
mp 6665 6687 6805
mp 1040 6806 2097
subst 6559 6561 6411 6664 6807
mp 6534 6558 6808
mp 4881 6809 4999
subst 6409 6412 402 6533 6810
refl 6398
law 6812
subst 6408 6398 402 6811 6813
= 6399 402
= 6335 2549
= 6406 2552
imp 2551 6817
imp 6816 6818
= 6360 8
+ 6360 1
= 6821 11
imp 2551 6822
imp 6820 6823
all 6824
= 6383 8
+ 6383 20
= 6827 11
imp 204 6828
imp 6826 6829
all 6830
all 6831
spec 211 6399 257
spec 6832 1 6833
spec 6825 402 6834
spec 6819 2329 6835
= 6335 0
+ 54 6343
+ 54 6334
= 6839 0
= 6343 2577
= 6334 0
= 6839 2271
imp 6842 6843
imp 2270 6844
= 6359 0
+ 54 6359
= 6847 11
imp 6846 6848
imp 2275 6849
all 6850
spec 2281 6343 2282
spec 6851 1648 6852
spec 6845 2577 6853
mp 1827 6854 1968
+ 410 407
+ 55 6856
+ 6857 1417
+ 6856 1416
= 6859 408
+ 216 426
+ 6861 1423
= 6862 427
+ 55 6861
+ 6864 1427
= 6865 2583
imp 6863 6866
imp 536 6867
+ 411 449
+ 6869 1434
= 6870 8
+ 55 6869
+ 6872 1438
= 6873 461
imp 6871 6874
imp 536 6875
all 6876
+ 412 470
+ 6878 1446
= 6879 8
+ 55 6878
+ 6881 1450
= 6882 234
imp 6880 6883
imp 555 6884
all 6885
all 6886
+ 428 491
+ 6888 96
= 6889 8
+ 55 6888
+ 6891 569
= 6892 234
imp 6890 6893
imp 555 6894
all 6895
all 6896
all 6897
spec 585 6856 598
spec 6898 1416 6899
spec 6887 54 6900
spec 6877 408 6901
spec 6868 0 6902
mp 536 6903 604
+ 51 426
+ 6905 1480
= 6906 539
imp 4370 6907
imp 422 6908
+ 51 449
+ 6910 1488
= 6911 461
imp 4376 6912
imp 422 6913
all 6914
+ 51 470
+ 6916 1497
= 6917 234
imp 4383 6918
imp 466 6919
all 6920
all 6921
+ 51 491
+ 6923 496
= 6924 234
imp 567 6925
imp 466 6926
all 6927
all 6928
all 6929
spec 512 407 525
spec 6930 1415 6931
spec 6922 54 6932
spec 6915 407 6933
spec 6909 8 6934
mp 422 6935 531
mp 4368 6936 4444
mp 6860 6904 6937
= 6342 6857
+ 393 6861
= 6333 6940
+ 6940 0
= 6334 6942
imp 204 6943
imp 6941 6944
= 6358 8
= 6359 11
imp 253 6947
imp 6946 6948
all 6949
= 6381 8
+ 6381 20
= 6952 11
imp 204 6953
imp 6951 6954
all 6955
all 6956
spec 211 6342 257
spec 6957 8 6958
spec 6950 6857 6959
spec 6945 1417 6960
= 6333 0
+ 395 781
+ 216 6963
+ 410 6964
+ 51 6965
+ 6966 2990
+ 6965 2989
= 6968 6856
+ 396 794
+ 411 6970
+ 216 6971
+ 6972 2996
= 6973 6861
+ 51 6972
+ 6975 3000
= 6976 6864
imp 6974 6977
imp 422 6978
+ 423 809
+ 412 6980
+ 411 6981
+ 6982 3007
= 6983 8
+ 51 6982
+ 6985 3011
= 6986 461
imp 6984 6987
imp 422 6988
all 6989
+ 446 827
+ 428 6991
+ 412 6992
+ 6993 3019
= 6994 8
+ 51 6993
+ 6996 3023
= 6997 234
imp 6995 6998
imp 466 6999
all 7000
all 7001
+ 467 3030
+ 451 7003
+ 428 7004
+ 7005 96
= 7006 8
+ 51 7005
+ 7008 496
= 7009 234
imp 7007 7010
imp 466 7011
all 7012
all 7013
all 7014
spec 512 6965 525
spec 7015 2989 7016
spec 7002 54 7017
spec 6990 6856 7018
spec 6979 0 7019
mp 422 7020 531
+ 6964 2988
= 7022 407
+ 6971 2995
= 7024 426
+ 51 6971
+ 7026 3055
= 7027 6905
imp 7025 7028
imp 790 7029
+ 6981 3006
= 7031 8
+ 51 6981
+ 7033 3063
= 7034 818
imp 7032 7035
imp 790 7036
all 7037
+ 6992 3018
= 7039 8
+ 51 6992
+ 7041 3072
= 7042 234
imp 7040 7043
imp 823 7044
all 7045
all 7046
+ 7004 96
= 7048 8
+ 51 7004
+ 7050 569
= 7051 234
imp 7049 7052
imp 823 7053
all 7054
all 7055
all 7056
spec 863 6964 864
spec 7057 2988 7058
spec 7047 1 7059
spec 7038 407 7060
spec 7030 8 7061
mp 790 7062 870
+ 6963 414
= 7064 406
+ 6970 430
= 7066 425
+ 51 6970
+ 7068 3099
= 7069 610
imp 7067 7070
imp 422 7071
+ 6980 453
= 7073 8
+ 51 6980
+ 7075 3106
= 7076 461
imp 7074 7077
imp 422 7078
all 7079
+ 6991 474
= 7081 8
+ 51 6991
+ 7083 3114
= 7084 234
imp 7082 7085
imp 466 7086
all 7087
all 7088
+ 7003 96
= 7090 8
+ 51 7003
+ 7092 496
= 7093 234
imp 7091 7094
imp 466 7095
all 7096
all 7097
all 7098
spec 512 6963 525
spec 7099 414 7100
spec 7089 54 7101
spec 7080 406 7102
spec 7072 20 7103
mp 422 7104 531
+ 55 794
+ 7106 657
= 7107 656
imp 3140 7108
imp 536 7109
+ 55 809
+ 7111 666
= 7112 461
imp 3146 7113
imp 536 7114
all 7115
+ 55 827
+ 7117 675
= 7118 234
imp 3153 7119
imp 555 7120
all 7121
all 7122
+ 55 3030
+ 7124 569
= 7125 234
imp 3161 7126
imp 555 7127
all 7128
all 7129
all 7130
spec 585 781 598
spec 7131 413 7132
spec 7123 54 7133
spec 7116 405 7134
spec 7110 96 7135
mp 536 7136 604
mp 3138 7137 3202
mp 7065 7105 7138
mp 7023 7063 7139
mp 6969 7021 7140
= 6341 6966
+ 410 6972
= 6332 7143
+ 7143 0
= 6333 7145
imp 3211 7146
imp 7144 7147
= 6357 8
= 6358 11
imp 1314 7150
imp 7149 7151
all 7152
= 6380 8
+ 6380 20
= 7155 11
imp 204 7156
imp 7154 7157
all 7158
all 7159
spec 211 6341 257
spec 7160 281 7161
spec 7153 6966 7162
spec 7148 2990 7163
= 6332 0
+ 1647 785
+ 1646 784
= 7167 6965
+ 1654 797
= 7169 6972
+ 1657 801
= 7171 6975
imp 7170 7172
imp 790 7173
+ 1665 812
= 7175 8
+ 1668 816
= 7177 818
imp 7176 7178
imp 790 7179
all 7180
+ 1677 830
= 7182 8
+ 1680 834
= 7184 234
imp 7183 7185
imp 823 7186
all 7187
all 7188
spec 1700 784 1701
spec 7189 1 7190
spec 7181 6965 7191
spec 7174 0 7192
mp 790 7193 870
+ 1645 783
= 7195 6964
+ 1653 796
= 7197 6971
+ 1711 877
= 7199 7026
imp 7198 7200
imp 790 7201
+ 1664 811
= 7203 8
+ 1718 885
= 7205 818
imp 7204 7206
imp 790 7207
all 7208
+ 1676 829
= 7210 8
+ 1726 894
= 7212 234
imp 7211 7213
imp 823 7214
all 7215
all 7216
spec 1742 783 1743
spec 7217 1 7218
spec 7209 6964 7219
spec 7202 8 7220
mp 790 7221 870
+ 1644 782
= 7223 6963
+ 1652 795
= 7225 6970
+ 1753 922
= 7227 7068
imp 7226 7228
imp 790 7229
+ 1663 810
= 7231 8
+ 1760 930
= 7233 818
imp 7232 7234
imp 790 7235
all 7236
+ 1675 828
= 7238 8
+ 1768 939
= 7240 234
imp 7239 7241
imp 823 7242
all 7243
all 7244
spec 1784 782 1785
spec 7245 1 7246
spec 7237 6963 7247
spec 7230 20 7248
mp 790 7249 870
+ 1791 967
= 7251 7106
imp 3354 7252
imp 536 7253
+ 1796 975
= 7255 461
imp 3360 7256
imp 536 7257
all 7258
+ 1802 984
= 7260 234
imp 3367 7261
imp 555 7262
all 7263
all 7264
spec 1816 781 1817
spec 7265 54 7266
spec 7259 781 7267
spec 7254 96 7268
mp 536 7269 604
mp 3352 7270 3414
mp 7224 7250 7271
mp 7196 7222 7272
mp 7168 7194 7273
= 6332 1832
imp 1044 7275
imp 1830 7276
= 6357 11
imp 1050 7278
imp 1325 7279
all 7280
spec 1846 111 1847
spec 7281 1647 7282
spec 7277 785 7283
mp 1828 7284 1913
mp 1040 7285 2097
subst 7165 7166 6966 7274 7286
mp 7142 7164 7287
mp 3207 7288 3713
subst 6962 6967 6857 7141 7289
mp 6939 6961 7290
mp 1619 7291 2021
subst 6842 6858 2577 6938 7292
mp 6841 6855 7293
subst 6840 2578 402 2740 7294
spec 214 6343 257
subst 6837 6838 402 7295 7296
mp 6815 6836 7297
mp 2547 7298 3755
subst 6407 2330 402 2546 7299
subst 6407 402 6398 6814 7300
mp 6404 6405 7301
intro 7302
mp 6356 6402 7303
+ 6346 0
= 7305 6333
imp 7306 83
all 7307
imp 7308 83
+ 6363 0
= 7310 6358
imp 7311 83
all 7312
imp 7313 83
+ 6358 8
= 6369 7315
imp 7316 83
all 7317
imp 7318 83
imp 3958 7319
imp 7314 7320
+ 6547 0
= 7322 6381
imp 7323 83
all 7324
imp 7325 83
+ 6549 0
+ 6381 8
= 7327 7328
imp 7329 83
all 7330
imp 7331 83
imp 92 7332
imp 7326 7333
all 7334
+ 111 3794
+ 7336 487
+ 7337 0
= 7338 96
imp 7339 83
all 7340
imp 7341 83
+ 7337 20
+ 7343 0
= 7344 119
imp 7345 83
all 7346
imp 7347 83
imp 92 7348
imp 7342 7349
all 7350
all 7351
spec 128 6397 257
spec 7352 6342 7353
spec 7335 130 7354
spec 7321 8 7355
+ 6345 0
= 7357 6332
imp 7358 83
all 7359
imp 7360 83
+ 6362 0
= 7362 6357
imp 7363 83
all 7364
imp 7365 83
+ 6357 8
= 7310 7367
imp 7368 83
all 7369
imp 7370 83
imp 3834 7371
imp 7366 7372
+ 6546 0
= 7374 6380
imp 7375 83
all 7376
imp 7377 83
+ 6678 0
+ 6380 8
= 7379 7380
imp 7381 83
all 7382
imp 7383 83
imp 92 7384
imp 7378 7385
all 7386
+ 7336 0
= 7388 96
imp 7389 83
all 7390
imp 7391 83
+ 7336 20
+ 7393 0
= 7394 119
imp 7395 83
all 7396
imp 7397 83
imp 92 7398
imp 7392 7399
all 7400
all 7401
spec 128 6396 257
spec 7402 6341 7403
spec 7387 111 7404
spec 7373 281 7405
= 7362 4600
imp 7407 83
all 7408
imp 7409 83
imp 3884 7410
imp 248 7411
= 97 223
imp 7413 83
all 7414
imp 7415 83
+ 205 0
= 7417 5549
imp 7418 83
all 7419
imp 7420 83
imp 92 7421
imp 7416 7422
all 7423
spec 128 0 257
spec 127 96 7425
spec 7424 265 7426
spec 7412 111 7427
= 0 96
spec 94 0 257
spec 93 96 7430
= 0 111
refl 96
law 7433
subst 7432 96 0 257 7434
mp 7429 7431 7435
mp 292 7428 7436
mp 3879 7437 3933
mp 7361 7406 7438
mp 3819 7439 3944
mp 7309 7356 7440
mp 6327 7441 257
mp 6352 7304 7442
mp 6340 6344 7443
intro 7444
mp 6328 6331 7445
mp 178 6323 7446
= 131 96
imp 7448 83
all 7449
imp 7450 83
imp 7451 83
= 5540 8
imp 7453 83
all 7454
imp 7455 83
imp 7456 83
imp 7457 187
spec 201 8 257
spec 7458 20 7459
+ 6346 96
s 7461
+ 7462 0
= 7463 7461
imp 7464 83
all 7465
imp 7466 83
+ 6397 20
spec 143 7468 257
+ 6333 130
+ 7470 0
= 7471 7461
imp 7472 83
all 7473
imp 7474 83
= 7463 7470
imp 7476 83
all 7477
imp 7478 83
+ 6363 111
s 7480
+ 7481 0
+ 6358 4022
= 7482 7483
imp 7484 83
all 7485
imp 7486 83
+ 7483 0
= 7488 8
imp 7489 83
all 7490
imp 7491 83
= 7482 8
imp 7493 83
all 7494
imp 7495 83
imp 7492 7496
imp 7487 7497
+ 6547 224
s 7499
+ 7500 0
= 7501 20
imp 7502 83
all 7503
imp 7504 83
= 7501 8
imp 7506 83
all 7507
imp 7508 83
imp 92 7509
imp 7505 7510
all 7511
+ 6342 9
s 7468
spec 109 7514 257
spec 7512 7513 7515
spec 7498 7468 7516
+ 7514 1
= 7518 7513
spec 7477 1 257
+ 7462 1
= 7521 0
= 0 7470
= 7470 0
+ 393 415
+ 51 7525
+ 6857 7526
+ 6856 7525
= 7528 401
+ 394 431
+ 6861 7530
= 7531 437
+ 51 7530
+ 6864 7533
= 7534 442
imp 7532 7535
imp 536 7536
+ 395 454
+ 6869 7538
= 7539 8
+ 51 7538
+ 6872 7541
= 7542 461
imp 7540 7543
imp 536 7544
all 7545
+ 396 475
+ 6878 7547
= 7548 8
+ 51 7547
+ 6881 7550
= 7551 234
imp 7549 7552
imp 555 7553
all 7554
all 7555
spec 6898 7525 6899
spec 7556 54 7557
spec 7546 401 7558
spec 7537 0 7559
mp 536 7560 604
+ 55 431
+ 6905 7562
= 7563 542
imp 538 7564
imp 422 7565
+ 55 454
+ 6910 7567
= 7568 461
imp 547 7569
imp 422 7570
all 7571
+ 55 475
+ 6916 7573
= 7574 234
imp 557 7575
imp 466 7576
all 7577
all 7578
spec 6930 415 6931
spec 7579 54 7580
spec 7572 400 7581
spec 7566 8 7582
mp 422 7583 531
mp 534 7584 743
mp 7529 7561 7585
= 9 7526
= 7470 6942
imp 756 7588
imp 6941 7589
= 7483 11
imp 4903 7591
imp 6946 7592
all 7593
spec 6957 9 6958
spec 7594 6857 7595
spec 7590 7526 7596
mp 6939 7597 7290
= 2276 0
+ 1648 1417
+ 416 1416
= 7601 7525
+ 432 1423
= 7603 7530
+ 1658 1427
= 7605 7533
imp 7604 7606
imp 790 7607
+ 455 1434
= 7609 8
+ 1669 1438
= 7611 818
imp 7610 7612
imp 790 7613
all 7614
+ 476 1446
= 7616 8
+ 1681 1450
= 7618 234
imp 7617 7619
imp 823 7620
all 7621
all 7622
spec 4190 1416 4191
spec 7623 1 7624
spec 7615 7525 7625
spec 7608 0 7626
mp 790 7627 870
+ 540 1480
= 7629 7562
imp 2157 7630
imp 422 7631
+ 549 1488
= 7633 461
imp 2164 7634
imp 422 7635
all 7636
+ 559 1497
= 7638 234
imp 2172 7639
imp 466 7640
all 7641
all 7642
spec 2639 1415 2640
spec 7643 54 7644
spec 7637 415 7645
spec 7632 8 7646
mp 422 7647 531
mp 2155 7648 2265
mp 7602 7628 7649
= 2276 2271
imp 204 7651
imp 2270 7652
= 717 11
imp 253 7654
imp 2275 7655
all 7656
spec 2281 8 2282
spec 7657 1648 7658
spec 7653 1417 7659
mp 1827 7660 1968
mp 1619 7661 2021
subst 7599 7600 7526 7650 7662
spec 214 8 257
subst 756 2101 7526 7663 7664
mp 7587 7598 7665
subst 7524 7527 402 7586 7666
refl 7513
law 7668
subst 7523 7513 402 7667 7669
= 7514 402
= 7462 2549
= 7521 2552
imp 2551 7673
imp 7672 7674
= 7481 8
+ 7481 1
= 7677 11
imp 2551 7678
imp 7676 7679
all 7680
= 7500 8
+ 7500 20
= 7683 11
imp 204 7684
imp 7682 7685
all 7686
all 7687
spec 211 7514 257
spec 7688 1 7689
spec 7681 402 7690
spec 7675 2329 7691
= 7462 0
+ 54 7468
+ 54 7461
= 7695 0
= 7468 2577
= 7461 0
= 7695 2271
imp 7698 7699
imp 2270 7700
= 7480 0
+ 54 7480
= 7703 11
imp 7702 7704
imp 2275 7705
all 7706
spec 2281 7468 2282
spec 7707 1648 7708
spec 7701 2577 7709
mp 1827 7710 1968
+ 6411 1071
+ 6410 1070
= 7713 408
+ 6415 1081
= 7715 427
+ 6418 1086
= 7717 2583
imp 7716 7718
imp 536 7719
+ 6423 1095
= 7721 8
+ 6426 1100
= 7723 461
imp 7722 7724
imp 536 7725
all 7726
+ 6432 1110
= 7728 8
+ 6435 1115
= 7730 234
imp 7729 7731
imp 555 7732
all 7733
all 7734
spec 6453 1070 6454
spec 7735 54 7736
spec 7727 408 7737
spec 7720 0 7738
mp 536 7739 604
+ 5966 1069
= 7741 407
+ 5972 1080
= 7743 426
+ 6464 1147
= 7745 539
imp 7744 7746
imp 536 7747
+ 5981 1094
= 7749 8
+ 6471 1155
= 7751 461
imp 7750 7752
imp 536 7753
all 7754
+ 5991 1109
= 7756 8
+ 6479 1164
= 7758 234
imp 7757 7759
imp 555 7760
all 7761
all 7762
spec 6495 1069 6496
spec 7763 54 7764
spec 7755 407 7765
spec 7748 8 7766
mp 536 7767 604
+ 6038 1192
= 7769 610
imp 4398 7770
imp 422 7771
+ 6043 1200
= 7773 461
imp 4404 7774
imp 422 7775
all 7776
+ 6049 1209
= 7778 234
imp 4411 7779
imp 466 7780
all 7781
all 7782
spec 6524 1068 6525
spec 7783 54 7784
spec 7777 406 7785
spec 7772 20 7786
mp 422 7787 531
mp 4396 7788 4443
mp 7742 7768 7789
mp 7714 7740 7790
= 7461 6537
imp 253 7792
imp 6536 7793
= 7480 11
imp 301 7795
imp 6541 7796
all 7797
spec 6554 20 6555
spec 7798 6411 7799
spec 7794 1071 7800
mp 6534 7801 6808
mp 1311 7802 1411
subst 7698 7712 2577 7791 7803
mp 7697 7711 7804
subst 7696 2578 402 2740 7805
spec 214 7468 257
subst 7693 7694 402 7806 7807
mp 7671 7692 7808
mp 2547 7809 3755
subst 7522 2330 402 2546 7810
subst 7522 402 7513 7670 7811
mp 7519 7520 7812
intro 7813
mp 7479 7517 7814
+ 6333 0
= 7816 6346
imp 7817 83
all 7818
imp 7819 83
+ 6358 0
= 7821 6363
imp 7822 83
all 7823
imp 7824 83
+ 6363 8
= 7488 7826
imp 7827 83
all 7828
imp 7829 83
imp 7456 7830
imp 7825 7831
+ 6381 0
= 7833 6547
imp 7834 83
all 7835
imp 7836 83
+ 6952 0
+ 6547 8
= 7838 7839
imp 7840 83
all 7841
imp 7842 83
imp 92 7843
imp 7837 7844
all 7845
+ 364 487
+ 7847 762
+ 7848 0
= 7849 96
imp 7850 83
all 7851
imp 7852 83
+ 7848 20
+ 7854 0
= 7855 119
imp 7856 83
all 7857
imp 7858 83
imp 92 7859
imp 7853 7860
all 7861
all 7862
spec 128 6342 257
spec 7863 6397 7864
spec 7846 9 7865
spec 7832 20 7866
+ 6332 0
= 7868 6345
imp 7869 83
all 7870
imp 7871 83
+ 6357 0
= 7873 6362
imp 7874 83
all 7875
imp 7876 83
+ 6362 8
= 7821 7878
imp 7879 83
all 7880
imp 7881 83
imp 4541 7882
imp 7877 7883
+ 6380 0
= 7885 6546
imp 7886 83
all 7887
imp 7888 83
+ 7155 0
+ 6546 8
= 7890 7891
imp 7892 83
all 7893
imp 7894 83
imp 92 7895
imp 7889 7896
all 7897
+ 7847 0
= 7899 96
imp 7900 83
all 7901
imp 7902 83
+ 7847 20
+ 7904 0
= 7905 119
imp 7906 83
all 7907
imp 7908 83
imp 92 7909
imp 7903 7910
all 7911
all 7912
spec 128 6341 257
spec 7913 6396 7914
spec 7898 281 7915
spec 7884 111 7916
= 268 20
imp 7918 83
all 7919
imp 7920 83
= 7873 21
imp 7922 83
all 7923
imp 7924 83
imp 3834 7925
imp 7921 7926
+ 364 0
= 7928 96
imp 7929 83
all 7930
imp 7931 83
+ 5516 0
= 7933 119
imp 7934 83
all 7935
imp 7936 83
imp 92 7937
imp 7932 7938
all 7939
all 7940
spec 128 96 257
spec 7941 0 7942
spec 3915 111 7943
spec 7927 265 7944
imp 301 300
spec 94 96 257
spec 7946 0 7947
mp 253 7948 257
mp 296 7945 7949
mp 4585 7950 4635
mp 7872 7917 7951
mp 4527 7952 4641
mp 7820 7867 7953
mp 7451 7954 257
mp 7475 7815 7955
mp 7467 7469 7956
intro 7957
mp 7452 7460 7958
mp 101 7447 7959
intro 7960
mp 282 7961 5593
intro 7962
mp 266 7963 6280
intro 7964
mp 288 7965 6290
intro 7966
mp 283 7967 6298
intro 7968
mp 274 7969 6308
intro 7970
mp 267 7971 6316
intro 7972
mp 255 6319 7973
intro 7974
intro 7975
imp 6284 83
= 259 223
imp 7978 83
all 7979
imp 7980 83
imp 7981 276
= 3830 258
imp 7983 83
all 7984
imp 7985 83
imp 7986 145
imp 7987 83
imp 7982 7988
imp 7989 83
imp 7990 4666
= 28 364
imp 7992 83
all 7993
imp 7994 83
imp 7995 4663
= 7928 20
imp 7997 83
all 7998
imp 7999 83
imp 8000 145
imp 8001 83
imp 7996 8002
imp 8003 83
= 11 364
imp 8005 83
all 8006
imp 8007 83
imp 8004 8008
all 8009
spec 190 111 257
spec 8010 280 8011
spec 7991 0 8012
mp 7977 8013 257
mp 252 7976 8014
intro 8015
imp 6302 83
+ 344 0
= 8018 223
imp 8019 83
all 8020
imp 8021 83
imp 8022 260
= 3830 344
imp 8024 83
all 8025
imp 8026 83
imp 8027 145
imp 8028 83
imp 8023 8029
imp 8030 83
imp 8031 4666
spec 8010 264 8011
spec 8032 8 8033
mp 8017 8034 257
mp 248 8016 8035
intro 8036
intro 8037
intro 8038
intro 8039
gen 8040
gen 8041
gen 8042
gen 8043
gen 8044
intro 8045
* 364 8
+ 8047 224
* 223 8
+ 8049 111
+ 8048 8050
= 8051 0
* 225 0
+ 8053 227
+ 364 223
* 8055 8
+ 224 111
+ 8056 8057
= 8058 0
+ 70 227
* 96 8
+ 8061 8057
+ 8061 0
= 8062 8063
refl 8060
law 8065
subst 8064 227 8 257 8066
+ 64 8057
= 8058 8068
refl 8054
law 8070
subst 8069 225 20 257 8071
subst 8059 8060 234 8067 8072
* 0 224
* 0 223
+ 8075 6341
+ 8074 8076
= 0 8058
+ 8074 8075
+ 8079 6341
* 8 223
* 8 364
+ 8081 8082
+ 8083 0
+ 8082 0
+ 8081 8085
= 8084 8086
* 20 364
+ 8088 8
+ 8089 0
+ 8088 11
= 8090 8091
all 8092
spec 26 8074 257
spec 8093 8075 8094
spec 8087 6341 8095
+ 8079 227
+ 8083 8057
= 8098 8084
+ 0 224
= 268 8100
spec 18 111 257
spec 8101 96 8102
refl 8097
law 8104
subst 8099 227 6341 8103 8105
+ 0 8057
= 8058 8107
= 8056 0
* 6357 0
* 6380 8
= 8111 0
+ 231 229
+ 8049 8047
= 8114 0
+ 8074 229
+ 8081 8047
+ 8081 0
= 8117 8118
* 364 0
* 0 364
= 8120 8121
spec 66 223 257
spec 8122 0 8123
refl 8116
law 8125
subst 8119 229 8075 8124 8126
+ 0 8047
= 8114 8128
= 229 8075
spec 66 224 257
spec 8130 0 8131
refl 8113
law 8133
subst 8129 231 8074 8132 8134
subst 8115 8116 8079 8127 8135
* 6380 0
+ 229 8120
= 8137 8138
* 5561 0
+ 8120 59
= 8140 8141
all 8142
spec 80 224 257
spec 8143 223 8144
spec 8139 0 8145
subst 8112 8113 8079 8136 8146
= 8056 64
+ 0 364
= 7928 8149
spec 18 223 257
spec 8150 224 8151
refl 8053
law 8153
subst 8148 225 6357 8152 8154
subst 8109 8110 8079 8147 8155
subst 8108 8053 8079 8156 8071
subst 8059 8097 8080 8106 8157
subst 8059 8080 8077 8096 8158
subst 8078 8054 8077 8159 8071
+ 8075 111
+ 8074 96
+ 8161 8162
+ 8082 224
+ 8081 111
+ 8164 8165
= 8166 0
+ 8074 6341
+ 8075 8168
+ 8082 8118
= 8170 8086
* 20 487
+ 8172 11
+ 8172 0
+ 8 8174
= 8173 8175
all 8176
spec 37 8075 257
spec 8177 8074 8178
spec 8171 6341 8179
+ 111 8162
+ 8075 8181
+ 224 8165
+ 8082 8183
= 8184 8085
= 8183 0
+ 8074 227
+ 8081 8057
= 8188 8118
refl 8187
law 8190
subst 8189 227 6341 8103 8191
+ 224 8118
+ 8081 268
= 8193 8194
+ 223 11
+ 8 3830
= 8196 8197
all 8198
spec 37 111 257
spec 8199 8074 8200
spec 8195 96 8201
subst 8186 8187 8168 8192 8202
refl 8182
law 8204
subst 8185 8181 8168 8203 8205
+ 8164 0
+ 8082 268
= 8207 8208
+ 8172 8
+ 8210 0
= 8211 8173
all 8212
spec 26 8075 257
spec 8213 111 8214
spec 8209 8162 8215
subst 8167 8182 8169 8206 8216
subst 8167 8169 8077 8180 8217
+ 8161 232
+ 8164 8050
= 8220 8207
+ 0 111
= 8050 8222
refl 232
law 8224
subst 8223 231 8074 8132 8225
refl 8219
law 8227
subst 8221 232 8162 8226 8228
+ 0 8050
= 8051 8230
= 8048 8100
refl 230
law 8233
subst 8232 229 8075 8124 8234
refl 233
law 8236
subst 8231 230 8161 8235 8237
subst 8052 8219 8163 8229 8238
subst 8052 8163 8077 8218 8239
subst 8052 8077 8054 8160 8240
subst 8052 8054 234 8073 8241
intro 8242
intro 8243
gen 8244
gen 8245
gen 8246
gen 8247
gen 8248
gen 8249
gen 8250
mp 244 8046 8251
intro 8252
+ 411 8
= 0 8254
= 8254 0
spec 6 0 257
= 8254 16
refl 217
law 8259
subst 8258 216 1 1887 8260
subst 8256 5 0 8257 8261
subst 8255 217 0 8262 8260
subst 204 0 217 8263 257
intro 8264
gen 8265
gen 8266
gen 8267
mp 222 8253 8268
intro 8269
+ 0 54
spec 18 0 257
spec 17 54 8272
+ 8 54
= 0 8274
= 8274 0
s 2
s 1981
= 8278 147
refl 8277
law 8280
subst 8279 2 0 2291 8281
addS 0 1
law 8283
subst 8276 8277 147 8282 8284
refl 8271
law 8286
subst 8275 8271 147 8285 8287
subst 750 8271 213 8273 8288
gen 8289
mp 215 8270 8290
intro 8291
= 227 0
+ 8 20
+ 20 96
= 8295 28
refl 8294
law 8297
subst 8296 20 0 257 8298
+ 0 96
= 227 8300
refl 205
law 8302
subst 8301 96 8 257 8303
subst 8293 8294 11 8299 8304
intro 8305
intro 8306
gen 8307
gen 8308
gen 8309
gen 8310
mp 212 8292 8311
intro 8312
imp 158 83
spec 197 0 257
spec 196 8 8315
mp 8314 8316 257
mp 166 257 8317
intro 8318
dne 8319
intro 8320
gen 8321
gen 8322
mp 202 8313 8323
intro 8324
= 0 8
imp 8326 83
spec 169 0 257
spec 168 8 8328
imp 105 83
imp 8330 187
spec 160 8 257
spec 8331 0 8332
mp 154 8333 257
mp 158 8329 8334
spec 4624 0 4625
refl 0
law 8337
subst 8326 0 8 257 8338
mp 88 8336 8339
mp 92 257 8340
intro 8341
mp 8327 8335 8342
intro 8343
gen 8344
gen 8345
mp 198 8325 8346
intro 8347
imp 101 83
= 16 20
spec 185 8 257
= 8294 0
mp 179 257 257
intro 8353
intro 8354
mp 182 257 8355
intro 8356
dne 8357
imp 296 83
imp 8359 292
spec 160 20 257
spec 8360 8 8361
mp 8349 8362 257
mp 178 8358 8363
spec 17 8 8272
subst 8352 11 20 8364 8365
mp 8350 8351 8366
intro 8367
mp 187 257 8368
intro 8369
mp 180 257 257
intro 8371
intro 8372
mp 182 257 8373
intro 8374
dne 8375
mp 101 8376 257
subst 8326 0 1 8377 8338
spec 86 20 257
subst 292 1 0 8378 8379
mp 187 257 8380
intro 8381
mp 8349 8370 8382
intro 8383
dne 8384
intro 8385
gen 8386
gen 8387
gen 8388
mp 191 8348 8389
intro 8390
= 131 20
imp 8392 83
all 8393
imp 8394 83
spec 143 8 257
imp 92 7456
imp 6327 8397
= 3954 20
imp 8399 83
all 8400
imp 8401 83
imp 92 3958
imp 8402 8403
all 8404
spec 109 9 257
spec 8405 0 8406
spec 8398 8 8407
imp 204 83
imp 8409 7456
imp 105 8410
spec 169 8 257
spec 8411 0 8412
mp 92 8413 257
mp 162 8414 257
mp 166 8408 8415
mp 158 8416 257
mp 8395 8396 8417
intro 8418
dne 8419
intro 8420
intro 8421
gen 8422
gen 8423
mp 174 8391 8424
intro 8425
spec 152 0 257
mp 146 8427 257
= 3954 96
imp 8429 83
all 8430
imp 8431 83
spec 8430 0 257
+ 3953 8
= 8434 0
= 0 117
refl 119
law 8437
subst 8436 119 20 257 8438
refl 20
law 8440
subst 7429 20 119 8439 8441
= 8434 112
subst 3924 8 147 257 3926
+ 54 8300
+ 96 147
+ 111 9
= 0 8447
= 8447 0
+ 96 213
+ 111 2101
= 8451 0
+ 54 97
+ 54 3896
= 8454 213
= 112 8222
spec 18 96 257
spec 8456 0 8457
refl 8453
law 8459
subst 8455 97 8300 8458 8460
+ 111 213
+ 54 112
= 8462 8463
+ 224 11
+ 8 268
= 8465 8466
all 8467
spec 37 96 257
spec 8468 54 8469
spec 8464 0 8470
subst 8452 8453 8445 8461 8471
= 8447 112
refl 8446
law 8474
subst 8473 147 213 8289 8475
subst 8449 8450 8445 8472 8476
subst 8448 8446 8445 8477 8475
+ 717 0
+ 4158 8
= 8480 0
+ 4158 0
= 8482 8463
+ 2101 0
+ 54 11
= 8484 8485
all 8486
spec 26 54 257
spec 8487 96 8488
spec 8483 0 8489
subst 8481 8453 8445 8461 8490
= 8434 16
spec 8456 54 8457
= 0 258
s 1866
s 2048
= 8496 147
refl 8495
law 8498
subst 8497 1866 96 1868 8499
addS 96 1
law 8501
subst 1643 8495 4022 8500 8502
refl 264
law 8504
subst 8494 264 4022 8503 8505
subst 4145 264 717 8493 8506
refl 5540
law 8508
subst 8492 4022 717 8507 8509
subst 8435 8479 8445 8491 8510
subst 8435 8445 8446 8478 8511
subst 8443 147 8 8444 8512
subst 8435 119 20 8442 8513
mp 6324 8433 8514
intro 8515
mp 8432 257 8516
intro 8517
gen 8518
mp 150 8428 8519
intro 8520
dne 8521
mp 6327 257 8522
intro 8523
= 96 97
subst 8326 0 1 257 8338
= 0 1866
refl 1348
law 8528
subst 8527 1348 20 1350 8529
subst 8525 1 0 8526 8530
subst 253 28 8 257 8531
mp 40 257 8532
intro 8533
dne 8534
mp 6327 257 8535
intro 8536
mp 146 8524 8537
intro 8538
dne 8539
mp 6327 257 8540
intro 8541
gen 8542
mp 91 257 8543
intro 8544
dne 8545
intro 8546
intro 8547
gen 8548
gen 8549
mp 170 8426 8550
intro 8551
= 11 130
imp 8553 83
all 8554
imp 8555 83
imp 199 8556
all 8557
imp 160 8558
all 8559
imp 86 83
= 11 1
imp 8562 83
all 8563
imp 8564 83
imp 8561 8565
all 8566
ind 160
spec 86 0 257
mp 86 257 8569
intro 8570
dne 8571
intro 8572
gen 8573
mp 8567 8568 8574
= 28 4022
imp 8576 83
all 8577
imp 8578 83
= 11 3953
imp 8580 83
all 8581
imp 8582 83
spec 137 0 257
spec 136 20 8584
spec 8360 0 257
= 3954 9
imp 8587 83
all 8588
imp 8589 83
imp 296 8590
spec 137 20 257
spec 8591 0 8592
mp 105 8593 257
subst 3958 147 8 8444 8594
mp 6327 257 8595
intro 8596
mp 8330 8586 8597
mp 187 8585 8598
subst 8583 147 8 8444 8599
mp 8579 257 8600
intro 8601
gen 8602
mp 150 8428 8603
intro 8604
dne 8605
mp 8556 257 8606
intro 8607
= 11 4022
imp 8609 83
all 8610
imp 8611 83
spec 86 9 257
subst 8612 1 0 8526 8613
mp 8556 257 8614
intro 8615
mp 146 8608 8616
intro 8617
dne 8618
intro 8619
gen 8620
intro 8621
gen 8622
mp 8560 8575 8623
mp 161 8552 8624
intro 8625
= 147 1
imp 8627 83
= 9 147
imp 8629 83
all 8630
imp 8631 83
imp 8628 8632
imp 152 8633
all 8634
imp 3744 83
= 1 147
imp 8637 83
all 8638
imp 8639 83
imp 8636 8640
ind 152
mp 3744 257 3750
intro 8643
dne 8644
intro 8645
mp 8641 8642 8646
= 147 147
spec 8630 0 257
refl 147
law 8650
mp 8648 8649 8651
intro 8652
intro 8653
intro 8654
gen 8655
mp 8635 8647 8656
mp 153 8626 8657
intro 8658
nz 0
law 8660
+ 8 147
= 8662 1981
+ 0 9
= 8664 2
= 9 1
imp 8665 8666
+ 0 130
= 8668 16
= 130 8
imp 8669 8670
all 8671
spec 49 147 257
spec 8672 1 8673
spec 8667 8 8674
+ 20 9
= 8676 0
+ 130 8
= 8678 0
= 0 1348
refl 1981
law 8681
subst 8680 1981 8 1983 8682
subst 8679 8 1981 8683 257
+ 54 16
= 0 8678
+ 2276 8
= 8687 0
+ 54 21
= 8689 213
= 28 45
spec 18 8 257
spec 8691 0 8692
refl 8485
law 8694
subst 8690 11 16 8693 8695
+ 2276 0
+ 54 28
= 8697 8698
spec 8487 8 8488
spec 8699 0 8700
subst 8688 8485 8685 8696 8701
= 8678 16
spec 8691 54 8692
= 0 280
= 280 0
s 1348
= 8707 147
refl 8278
law 8709
subst 8708 1981 8 1983 8710
addS 8 1
law 8712
subst 8706 8278 9 8711 8713
refl 8274
law 8715
subst 8705 8274 9 8714 8716
subst 756 8274 2101 8704 8717
refl 10
law 8719
subst 8703 9 2101 8718 8720
subst 8679 8484 8685 8702 8721
subst 8686 10 8685 8722 8720
+ 8 213
+ 20 2101
= 8725 0
+ 20 213
= 8727 8698
+ 96 11
+ 8 97
= 8729 8730
all 8731
spec 37 8 257
spec 8732 54 8733
spec 8728 0 8734
subst 8726 8485 8685 8696 8735
= 8676 28
refl 8662
law 8738
subst 8737 147 213 8289 8739
subst 8677 8724 8685 8736 8740
subst 8677 8685 10 8723 8741
subst 8677 10 1981 8684 8742
mp 8663 8675 8743
mp 8627 8661 8744
mp 83 257 8745
intro 8746
gen 8747
mp 141 257 8748
intro 8749
dne 8750
intro 8751
gen 8752
mp 144 8659 8753
intro 8754
= 5540 130
imp 8756 83
all 8757
imp 8758 83
spec 8757 0 257
+ 4022 8
= 8761 147
= 0 119
refl 28
law 8764
subst 8763 28 8 257 8765
subst 3924 8 28 8766 3926
= 8761 0
+ 54 45
s 28
s 119
= 0 8771
= 8771 0
+ 45 54
+ 8 96
+ 8775 54
= 8776 0
+ 0 2276
= 8724 8485
spec 37 0 257
spec 36 54 8780
spec 8779 20 8781
+ 0 280
+ 8 264
= 8784 11
= 97 8300
spec 18 20 257
spec 8786 54 8787
refl 8783
law 8789
subst 8785 280 2276 8788 8790
+ 8775 0
= 8792 8730
spec 26 0 257
spec 25 20 8794
spec 8793 54 8795
subst 8777 8783 8778 8791 8796
subst 8777 8778 8769 8782 8797
s 45
= 0 8776
+ 45 1
s 8801
+ 8775 1
s 8803
= 8804 147
add0 45
law 8806
refl 8802
law 8808
subst 8805 8801 45 8807 8809
addS 45 1
law 8811
subst 8777 8802 8799 8810 8812
refl 8774
law 8814
subst 8800 8774 8799 8813 8815
= 8771 147
spec 8786 0 8787
refl 8770
law 8819
subst 8817 28 45 8818 8820
subst 8773 8799 8774 8816 8821
subst 8773 8774 8769 8798 8822
subst 8772 8770 8769 8823 8820
+ 717 8
= 8825 0
+ 54 119
= 8827 213
refl 8698
law 8829
subst 8828 28 45 8818 8830
= 8479 8453
spec 8487 20 8488
spec 8832 0 8833
subst 8826 8698 8769 8831 8834
= 8761 16
= 0 264
= 8495 147
refl 8707
law 8839
subst 8838 1348 20 1350 8840
addS 20 1
law 8842
subst 3580 8707 130 8841 8843
refl 280
law 8845
subst 8837 280 130 8844 8846
subst 4903 280 2276 8788 8847
refl 131
law 8849
subst 8836 130 2276 8848 8850
subst 8768 8697 8769 8835 8851
subst 8768 8769 8770 8824 8852
subst 8762 28 8 8767 8853
mp 132 8760 8854
intro 8855
mp 8759 257 8856
intro 8857
gen 8858
mp 91 257 8859
intro 8860
dne 8861
intro 8862
gen 8863
gen 8864
mp 138 8755 8865
intro 8866
+ 224 96
+ 8868 0
= 8869 117
imp 8870 83
all 8871
imp 8872 83
+ 223 111
+ 8874 0
= 8875 8868
imp 8876 83
all 8877
imp 8878 83
+ 8868 11
= 8880 117
spec 8877 11 257
+ 8874 21
= 8883 8300
= 0 224
= 0 1841
refl 4600
law 8887
subst 8886 4600 111 257 8888
refl 111
law 8890
subst 8885 111 4600 8889 8891
= 8883 3908
= 0 3896
refl 97
law 8895
subst 8894 97 20 257 8896
subst 7429 20 97 8897 8441
= 8883 0
+ 96 224
+ 8 8900
+ 0 8901
+ 4600 97
+ 1841 3896
= 0 8904
= 8904 0
+ 8 224
+ 8907 8300
+ 20 223
+ 8909 322
= 8910 0
+ 0 8900
+ 8 8912
spec 8732 0 8733
spec 35 8900 8914
+ 224 8300
+ 8 8916
+ 223 322
+ 20 8918
= 8919 28
= 8918 0
+ 0 8868
+ 8 8874
= 8923 11
+ 0 223
= 3830 8925
spec 18 224 257
spec 8926 96 8927
refl 8922
law 8929
subst 8924 8868 8900 8928 8930
+ 364 11
+ 8 7928
= 8932 8933
all 8934
spec 37 224 257
spec 8935 0 8936
spec 8198 96 8937
subst 8921 8922 8912 8931 8938
refl 8917
law 8940
subst 8920 8916 8912 8939 8941
+ 8909 0
+ 20 3830
= 8943 8944
+ 119 0
= 8946 8729
all 8947
spec 26 8 257
spec 8948 224 8949
spec 8945 8300 8950
subst 8911 8917 8913 8942 8951
subst 8911 8913 8902 8915 8952
+ 8907 97
+ 8909 3896
= 8955 8943
refl 8954
law 8957
subst 8956 97 8300 8458 8958
+ 0 3896
= 8904 8960
spec 8926 8 8927
refl 8903
law 8963
subst 8961 4600 8907 8962 8964
subst 8906 8954 8908 8959 8965
subst 8906 8908 8902 8953 8966
subst 8905 8903 8902 8967 8964
+ 8900 16
+ 111 223
+ 8970 8294
= 8971 0
+ 0 8907
+ 96 8973
+ 8 8909
+ 111 8975
= 8976 0
+ 96 8907
+ 0 8978
+ 111 8909
+ 8 8980
= 8981 11
+ 111 28
+ 20 112
= 8983 8984
spec 8468 8 8469
spec 8985 224 8986
refl 8979
law 8988
subst 8982 8978 8901 8987 8989
+ 111 11
+ 8 112
= 8991 8992
spec 8468 0 8469
spec 8993 8907 8994
subst 8977 8979 8902 8990 8995
+ 224 16
+ 96 8997
+ 223 8294
+ 111 8999
= 9000 112
= 8999 0
+ 0 4600
+ 8 1841
= 9004 11
refl 9003
law 9006
subst 9005 4600 8907 8962 9007
spec 8198 8 8937
subst 9002 9003 8973 9008 9009
refl 8998
law 9011
subst 9001 8997 8973 9010 9012
+ 8970 0
+ 111 3830
= 9014 9015
+ 4600 0
= 9017 8465
all 9018
spec 26 96 257
spec 9019 224 9020
spec 9016 16 9021
subst 8972 8998 8974 9013 9022
subst 8972 8974 8902 8996 9023
+ 8900 11
+ 8970 21
= 9026 9014
refl 9025
law 9028
subst 9027 11 16 8693 9029
+ 0 21
= 8883 9031
refl 8880
law 9033
subst 9032 8868 8900 8928 9034
subst 8899 9025 8969 9030 9035
subst 8899 8969 8902 9024 9036
subst 8899 8902 8903 8968 9037
subst 8893 97 20 8898 9038
subst 8884 4600 111 8892 9039
mp 8881 8882 9040
intro 9041
mp 8879 257 9042
intro 9043
gen 9044
mp 100 257 9045
intro 9046
dne 9047
mp 8873 257 9048
intro 9049
gen 9050
mp 115 257 9051
intro 9052
dne 9053
intro 9054
intro 9055
gen 9056
gen 9057
gen 9058
gen 9059
mp 129 8867 9060
intro 9061
= 112 20
imp 9063 83
all 9064
imp 9065 83
= 8991 20
spec 4609 11 257
+ 224 21
= 9069 0
= 9069 16
= 0 1326
refl 3896
law 9073
subst 9072 3896 96 257 9074
subst 7432 96 3896 9075 7434
+ 0 322
+ 3896 0
+ 1326 8
= 0 9079
= 9079 0
+ 322 0
+ 313 8
= 9083 0
+ 8 8222
spec 35 111 8914
+ 20 4600
= 9087 28
spec 8101 0 8102
refl 8992
law 9090
subst 9088 112 8222 9089 9091
+ 20 268
= 4528 9093
spec 8948 111 8949
spec 9094 0 9095
subst 9084 8992 9085 9092 9096
subst 9084 9085 9077 9086 9097
= 9079 16
spec 8101 8 8102
refl 9078
law 9101
subst 9099 3896 322 9100 9102
subst 9081 9082 9077 9098 9103
subst 9080 9078 9077 9104 9102
+ 111 16
+ 224 8294
= 9107 0
+ 8 1326
= 9109 11
refl 8960
law 9111
subst 9110 3896 322 9100 9112
spec 8199 0 8200
spec 8467 8 9114
subst 9108 8960 9077 9113 9115
= 9069 268
refl 8991
law 9118
subst 9117 11 16 8693 9119
subst 9070 9106 9077 9116 9120
subst 9070 9077 9078 9105 9121
subst 9071 3896 96 9076 9122
subst 9070 97 20 8898 9123
mp 9067 9068 9124
intro 9125
mp 4611 257 9126
intro 9127
gen 9128
mp 100 257 9129
intro 9130
dne 9131
mp 9066 257 9132
intro 9133
gen 9134
mp 100 257 9135
intro 9136
dne 9137
intro 9138
intro 9139
gen 9140
gen 9141
gen 9142
mp 110 9062 9143
intro 9144
= 1981 0
spec 90 1 257
= 1348 0
subst 9148 8 0 257 1983
mp 9146 9147 9149
intro 9150
intro 9151
gen 9152
gen 9153
mp 95 9145 9154
intro 9155
spec 84 0 257
mp 6 9157 8257
intro 9158
gen 9159
mp 87 9156 9160
intro 9161
* 205 8
= 9163 0
* 0 21
* 8 205
= 9166 0
* 0 20
+ 9168 64
* 8 96
* 8 20
+ 9170 9171
= 9172 0
+ 70 64
+ 8061 9171
= 9175 8063
spec 66 0 257
spec 65 8 9177
refl 9174
law 9179
subst 9176 64 59 9178 9180
+ 0 9171
= 9172 9182
spec 65 20 9177
refl 9169
law 9185
subst 9183 9168 70 9184 9186
subst 9173 9174 77 9181 9187
* 8 97
+ 9170 59
= 9189 9190
spec 74 0 257
spec 73 20 9192
spec 9191 8 9193
subst 9167 9169 77 9188 9194
* 205 0
* 0 205
= 9196 9197
spec 66 21 257
spec 9198 0 9199
subst 9164 9165 77 9195 9200
gen 9201
gen 9202
gen 9203
mp 81 9162 9204
intro 9205
* 20 8662
* 20 147
+ 69 9208
= 9207 9209
imp 72 9210
all 9211
* 8 2
* 8 1
+ 59 9214
= 9213 9215
ind 72
* 20 1981
= 9218 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 9222 9223
* 20 1
= 0 9225
mul0 8
law 9227
refl 9214
law 9229
subst 9226 9214 1 9228 9230
refl 9221
law 9232
subst 9224 1 9214 9231 9233
= 0 9222
add0 59
law 9236
subst 9235 9221 59 9237 9233
subst 9220 9221 9215 9234 9238
= 9218 70
refl 9213
law 9241
subst 9240 2 0 2291 9242
subst 9219 59 9215 9239 9243
mp 9216 9217 9244
* 96 8676
= 9246 0
* 20 12
s 21
* 96 9249
= 9250 0
+ 68 20
* 96 21
+ 9253 96
= 9254 0
+ 71 20
* 96 20
+ 9257 8061
+ 9258 96
= 9259 0
+ 70 20
+ 69 9261
+ 8061 96
+ 9257 9263
+ 9257 0
= 9264 9265
* 96 9
= 0 9267
mulS 20 0
law 9269
refl 9208
law 9271
subst 9268 9208 9261 9270 9272
refl 9262
law 9274
subst 9266 9261 9208 9273 9275
+ 9258 0
+ 9257 8063
= 9277 9278
* 111 96
+ 9280 8
+ 9281 0
+ 9280 11
= 9282 9283
all 9284
spec 26 69 257
spec 9285 70 9286
spec 9279 20 9287
subst 9260 9262 9209 9276 9288
= 9254 8300
refl 9252
law 9291
subst 9290 68 71 257 9292
subst 9255 9256 9209 9289 9293
mulS 20 11
law 9295
subst 9251 9252 9209 9294 9296
* 96 0
= 9246 9298
addS 8 0
law 9300
refl 9207
law 9302
subst 9299 8662 12 9301 9303
subst 9247 9248 9209 9297 9304
intro 9305
gen 9306
mp 9212 9245 9307
gen 9308
gen 9309
mp 75 9206 9310
intro 9311
* 8 147
* 147 8
= 9313 9314
imp 65 9315
all 9316
* 0 1
= 9318 51
ind 65
= 9214 0
= 0 410
refl 51
law 9323
subst 9322 51 1 1405 9324
mul0 0
law 9326
subst 9321 1 51 9325 9327
mp 9319 9320 9328
* 20 9
= 9330 0
+ 59 8
+ 69 20
= 9333 0
+ 64 8
* 9 20
= 0 9336
spec 62 0 257
spec 61 8 9338
refl 9314
law 9340
subst 9337 9314 9335 9339 9341
= 9333 45
refl 9332
law 9344
subst 9343 59 64 257 9345
subst 9334 9335 9314 9342 9346
mulS 8 0
law 9348
subst 9331 9332 9314 9347 9349
intro 9350
gen 9351
mp 9317 9329 9352
gen 9353
mp 67 9312 9354
intro 9355
* 9 147
+ 9313 147
= 9357 9358
imp 61 9359
all 9360
* 147 1
+ 9318 1
= 9362 9363
ind 61
* 9 1
= 9366 0
+ 9214 1
= 0 9368
add0 9318
law 9370
refl 9363
law 9372
subst 9369 9363 9318 9371 9373
= 0 9214
refl 9318
law 9376
subst 9375 9318 1 9327 9377
subst 2551 9318 9363 9374 9378
mul0 147
law 9380
subst 9367 1 9363 9379 9381
mp 9364 9365 9382
* 130 9
= 9384 0
+ 58 9
* 130 8
+ 9387 130
= 9388 0
+ 60 9
+ 69 8
+ 9391 130
= 9392 0
+ 60 8
s 9394
+ 9391 20
s 9396
= 9397 0
+ 9332 0
s 9399
+ 9333 8
s 9401
= 9402 0
+ 9332 147
+ 9333 9
= 9405 8664
= 0 9330
refl 9313
law 9408
subst 9407 9313 9332 9349 9409
refl 9404
law 9411
subst 9406 9332 9313 9410 9412
= 0 9405
addS 9332 0
law 9415
subst 9414 9404 9400 9416 9412
subst 9403 9404 9358 9413 9417
= 9397 147
+ 9391 0
+ 9223 8
= 9420 9421
+ 9257 8
+ 9423 0
+ 9265 8
= 9424 9425
all 9426
spec 32 59 257
spec 9427 0 9428
spec 9422 8 9429
refl 9395
law 9431
subst 9419 9394 9399 9430 9432
subst 9398 9400 9358 9418 9433
addS 60 8
law 9435
subst 9393 9395 9358 9434 9436
= 9388 8668
refl 9386
law 9439
subst 9438 58 60 257 9440
subst 9389 9390 9358 9437 9441
mulS 9 0
law 9443
subst 9385 9386 9358 9442 9444
intro 9445
gen 9446
mp 9361 9383 9447
gen 9448
mp 63 9356 9449
intro 9450
* 54 147
= 9452 147
imp 56 9453
all 9454
* 54 1
= 9456 1
ind 56
mul0 54
law 9459
mp 9457 9458 9460
* 54 9
= 9462 0
+ 393 54
= 9464 0
s 1007
+ 393 1
s 9467
= 9468 0
s 55
s 393
= 9471 147
refl 9470
law 9473
subst 9472 55 0 257 9474
= 9468 147
add0 55
law 9477
refl 9466
law 9479
subst 9476 1007 55 9478 9480
subst 9469 9470 147 9475 9481
addS 55 1
law 9483
subst 9465 9466 147 9482 9484
mulS 54 0
law 9486
subst 9463 700 147 9485 9487
intro 9488
gen 9489
mp 9455 9461 9490
mp 57 9451 9491
intro 9492
* 1 147
= 9494 1
imp 52 9495
all 9496
* 1 1
= 9498 1
ind 52
mul0 1
law 9501
mp 9499 9500 9502
* 1 9
= 9504 0
+ 410 1
= 9506 0
add0 51
law 9508
subst 9507 51 1 257 9509
mulS 1 0
law 9511
subst 9505 1275 1 9510 9512
intro 9513
gen 9514
mp 9497 9503 9515
mp 53 9493 9516
intro 9517
= 97 28
= 96 20
imp 9519 9520
= 112 11
imp 9522 1319
all 9523
spec 43 20 257
spec 9524 8 9525
spec 9521 0 9526
= 119 0
= 8775 0
subst 9529 16 11 8365 257
subst 9528 45 11 9530 8818
mp 39 9527 9531
intro 9532
gen 9533
gen 9534
gen 9535
mp 50 9518 9536
intro 9537
+ 20 147
= 9539 8662
imp 9540 40
imp 41 9541
all 9542
= 1981 2
imp 9544 88
ind 41
subst 9148 2 0 2291 257
subst 204 1981 0 9547 8683
intro 9548
mp 9545 9546 9549
= 8770 12
inj 28 11
law 9552
+ 96 9
= 9554 0
subst 9555 8662 12 9301 257
= 0 9554
addS 20 0
law 9558
refl 9539
law 9560
subst 9557 9539 8770 9559 9561
subst 8773 9539 12 9556 9562
mp 9551 9553 9563
mp 39 257 9564
intro 9565
intro 9566
gen 9567
mp 9543 9550 9568
gen 9569
gen 9570
mp 44 9538 9571
intro 9572
+ 96 21
= 9574 0
+ 205 8
= 9576 0
+ 8294 0
+ 8295 0
+ 20 97
= 9579 9580
spec 8948 20 8949
spec 9581 0 9582
= 9576 16
spec 8786 8 8787
refl 22
law 9586
subst 9584 21 8294 9585 9587
subst 9577 9578 34 9583 9588
= 0 9576
+ 96 28
= 7417 9591
= 9078 8991
all 9593
spec 26 20 257
spec 9594 8 9595
spec 9592 0 9596
subst 9590 22 23 9597 9587
subst 9575 22 34 9589 9598
gen 9599
gen 9600
gen 9601
mp 38 9573 9602
intro 9603
+ 20 16
+ 119 20
= 0 9606
spec 9594 0 9595
spec 8947 8 9608
refl 29
law 9610
subst 9607 29 9605 9609 9611
= 9574 97
refl 23
law 9614
subst 9613 11 16 8693 9615
subst 9575 9605 29 9612 9616
subst 9577 23 29 9617 9597
gen 9618
gen 9619
gen 9620
mp 33 9604 9621
intro 9622
+ 21 147
+ 20 8662
= 9624 9625
imp 24 9626
all 9627
+ 11 1
+ 8 2
= 9629 9630
ind 24
+ 21 1
= 9633 0
= 21 28
= 0 1981
refl 2
law 9637
subst 9636 2 0 2291 9638
refl 11
law 9640
subst 9635 0 2 9639 9641
add0 11
law 9643
subst 9634 11 9630 9642 9644
mp 9631 9632 9645
+ 205 9
= 9647 0
s 22
s 9576
= 9650 0
s 23
s 9574
= 9653 0
+ 20 12
+ 96 9249
= 9656 97
= 0 8676
subst 9658 8662 12 9301 8739
refl 9655
law 9660
subst 9657 12 8662 9659 9661
= 0 9656
addS 20 11
law 9664
subst 9663 9655 9652 9665 9661
subst 9654 9655 9625 9662 9666
= 9650 147
refl 9649
law 9669
subst 9668 22 23 257 9670
subst 9651 9652 9625 9667 9671
addS 21 0
law 9673
subst 9648 9649 9625 9672 9674
intro 9675
gen 9676
mp 9628 9646 9677
gen 9678
gen 9679
mp 27 9623 9680
intro 9681
+ 147 8
= 8662 9683
imp 17 9684
all 9685
= 2 5
ind 17
= 0 1975
refl 5
law 9690
subst 9689 5 0 8257 9691
subst 9146 0 5 9692 2291
mp 9687 9688 9693
= 9249 0
s 16
+ 9 20
= 0 9697
spec 14 0 257
spec 13 8 9699
refl 9683
law 9701
subst 9698 9683 9696 9700 9702
= 9249 147
refl 12
law 9705
subst 9704 11 16 257 9706
subst 9695 9696 9683 9703 9707
subst 8677 12 9683 9708 9301
intro 9709
gen 9710
mp 9686 9694 9711
gen 9712
mp 19 9682 9713
intro 9714
+ 9 147
s 8662
= 9716 9717
imp 13 9718
all 9719
+ 147 1
= 9721 8277
ind 13
+ 9 1
= 9724 0
subst 8629 0 2 9639 8651
add0 147
law 9727
subst 9725 147 8277 9726 9728
mp 9722 9723 9729
+ 130 9
= 9731 0
s 10
s 8678
= 9734 0
s 12
s 9249
= 9737 147
refl 9736
law 9739
subst 9738 12 8662 9659 9740
= 9734 147
refl 9733
law 9743
subst 9742 10 12 257 9744
subst 9735 9736 9717 9741 9745
addS 9 0
law 9747
subst 9732 9733 9717 9746 9748
intro 9749
gen 9750
mp 9720 9730 9751
gen 9752
mp 15 9715 9753
intro 9754
+ 1 147
= 9756 147
imp 6 9757
all 9758
ind 6
mp 790 9760 1356
+ 1 9
= 9762 0
s 5
s 1975
= 9765 147
refl 9764
law 9767
subst 9766 5 0 257 9768
addS 1 0
law 9770
subst 9763 9764 147 9769 9771
intro 9772
gen 9773
mp 9759 9761 9774
mp 7 9755 9775
intro 9776
gen 2291
mp 4 9777 9778"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → ((((n3 = n2) → (n1 = n4)) → (((n1 = n4) → (n3 = n2)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (((n3 = n2) → (n1 = n4)) ∧ ((n1 = n4) → (n3 = n2)))))))))))) :=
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
