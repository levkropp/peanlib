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
+ 33 4
= 59 12
imp 60 8
all 61
imp 62 8
+ 14 4
= 64 0
imp 65 8
all 66
imp 67 8
imp 63 68
imp 68 63
imp 70 8
imp 69 71
imp 72 8
imp 58 73
imp 52 74
imp 46 75
imp 27 76
all 77
all 78
all 79
all 80
all 81"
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
= 11 111
imp 249 83
all 250
imp 251 83
imp 252 174
imp 174 252
hyp
+ 111 54
+ 256 0
= 257 220
imp 258 83
all 259
imp 260 83
+ 96 54
+ 262 8
= 263 111
imp 261 264
+ 220 0
= 266 256
imp 267 83
all 268
imp 269 83
= 8 1
imp 270 271
+ 262 0
= 273 220
imp 274 83
all 275
imp 276 83
+ 20 54
+ 278 0
= 279 111
imp 277 280
= 266 262
imp 282 83
all 283
imp 284 83
imp 285 145
s 111
+ 287 0
= 288 8
imp 289 83
all 290
imp 291 83
imp 292 83
s 220
+ 294 0
= 295 8
imp 296 83
all 297
imp 298 83
imp 299 83
imp 300 248
spec 197 96 255
spec 301 0 302
+ 256 20
+ 96 304
+ 305 220
+ 306 8
s 307
+ 308 0
= 309 307
imp 310 83
all 311
imp 312 83
+ 20 263
+ 314 111
+ 315 0
spec 143 316 255
+ 20 220
+ 318 263
+ 319 287
+ 320 0
= 321 307
imp 322 83
all 323
imp 324 83
= 309 320
imp 326 83
all 327
imp 328 83
+ 220 54
+ 330 96
+ 111 331
+ 332 219
+ 333 20
s 334
+ 335 0
+ 96 219
+ 337 304
+ 338 294
= 336 339
imp 340 83
all 341
imp 342 83
+ 339 0
= 344 8
imp 345 83
all 346
imp 347 83
= 336 8
imp 349 83
all 350
imp 351 83
imp 348 352
imp 343 353
+ 219 54
+ 355 111
+ 220 356
v n7
+ 357 358
+ 359 96
s 360
+ 361 0
= 362 20
imp 363 83
all 364
imp 365 83
= 362 8
imp 367 83
all 368
imp 369 83
imp 92 370
imp 366 371
all 372
+ 8 111
+ 374 279
s 96
+ 375 376
s 316
spec 109 378 255
spec 373 377 379
spec 354 316 380
+ 378 1
= 382 377
spec 327 1 255
+ 308 1
= 385 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 390 391
+ 389 392
+ 388 393
+ 387 394
+ 55 395
= 0 320
= 320 0
* 1 96
+ 390 54
+ 399 400
+ 388 401
+ 387 402
+ 55 403
* 1 8
* 1 111
+ 406 54
+ 389 407
+ 212 408
+ 405 409
+ 51 410
+ 404 411
+ 403 410
= 413 395
+ 54 1
= 415 54
* 54 220
+ 417 54
+ 406 418
+ 389 419
+ 388 420
* 1 220
+ 422 54
+ 390 423
+ 399 424
+ 212 425
+ 421 426
+ 417 391
+ 390 428
+ 389 429
+ 388 430
= 427 431
+ 55 421
+ 51 426
+ 433 434
+ 55 431
= 435 436
imp 432 437
imp 416 438
* 54 219
+ 440 54
+ 422 441
+ 390 442
+ 389 443
* 1 219
+ 445 54
+ 417 446
+ 406 447
+ 399 448
+ 444 449
= 450 8
+ 55 444
+ 51 449
+ 452 453
+ 55 8
= 454 455
imp 451 456
imp 416 457
all 458
= 415 20
* 54 358
+ 461 54
+ 445 462
+ 417 463
+ 390 464
* 1 358
+ 466 54
+ 440 467
+ 422 468
+ 406 469
+ 465 470
= 471 8
+ 55 465
+ 51 470
+ 473 474
= 475 230
imp 472 476
imp 460 477
all 478
all 479
v n8
* 54 481
+ 482 54
+ 466 483
+ 440 484
+ 417 485
+ 486 96
= 487 8
+ 55 486
+ 51 96
+ 489 490
= 491 230
imp 488 492
imp 460 493
all 494
all 495
all 496
+ 55 111
+ 498 490
= 499 230
imp 224 500
imp 460 501
all 502
all 503
all 504
all 505
+ 54 220
= 507 20
+ 498 228
= 509 230
imp 224 510
imp 508 511
all 512
all 513
all 514
all 515
all 516
spec 239 54 255
spec 517 1 518
spec 506 403 519
spec 497 410 520
spec 480 54 521
spec 459 395 522
spec 439 0 523
spec 3 54 255
mp 416 524 525
+ 402 409
= 527 394
+ 420 425
= 529 430
+ 55 420
+ 51 425
+ 531 532
+ 55 430
= 533 534
imp 530 535
imp 416 536
+ 443 448
= 538 8
+ 55 443
+ 51 448
+ 540 541
= 542 455
imp 539 543
imp 416 544
all 545
+ 464 469
= 547 8
+ 55 464
+ 51 469
+ 549 550
= 551 230
imp 548 552
imp 460 553
all 554
all 555
+ 485 96
= 557 8
+ 55 485
+ 559 490
= 560 230
imp 558 561
imp 460 562
all 563
all 564
all 565
spec 506 402 519
spec 566 409 567
spec 556 54 568
spec 546 394 569
spec 537 8 570
mp 416 571 525
+ 401 408
= 573 393
+ 419 424
= 575 429
+ 55 419
+ 51 424
+ 577 578
+ 55 429
= 579 580
imp 576 581
imp 416 582
+ 442 447
= 584 8
+ 55 442
+ 51 447
+ 586 587
= 588 455
imp 585 589
imp 416 590
all 591
+ 463 468
= 593 8
+ 55 463
+ 51 468
+ 595 596
= 597 230
imp 594 598
imp 460 599
all 600
all 601
+ 484 96
= 603 8
+ 55 484
+ 605 490
= 606 230
imp 604 607
imp 460 608
all 609
all 610
all 611
spec 506 401 519
spec 612 408 613
spec 602 54 614
spec 592 393 615
spec 583 20 616
mp 416 617 525
+ 400 407
= 619 392
+ 1 54
= 621 54
+ 418 423
= 623 428
+ 51 418
+ 55 423
+ 625 626
+ 55 428
= 627 628
imp 624 629
imp 622 630
+ 441 446
= 632 8
+ 51 441
+ 55 446
+ 634 635
= 636 455
imp 633 637
imp 622 638
all 639
= 621 20
+ 462 467
= 642 8
+ 51 462
+ 55 467
+ 644 645
= 646 230
imp 643 647
imp 641 648
all 649
all 650
+ 483 96
= 652 8
+ 51 483
+ 55 96
+ 654 655
= 656 230
imp 653 657
imp 641 658
all 659
all 660
all 661
+ 51 111
+ 663 655
= 664 230
imp 224 665
imp 641 666
all 667
all 668
all 669
all 670
+ 1 220
= 672 20
+ 663 228
= 674 230
imp 224 675
imp 673 676
all 677
all 678
all 679
all 680
all 681
spec 239 1 255
spec 682 54 683
spec 671 400 684
spec 662 407 685
spec 651 54 686
spec 640 392 687
spec 631 96 688
spec 6 54 255
mp 622 689 690
+ 54 54
= 692 391
+ 55 54
+ 51 54
+ 694 695
+ 55 391
= 696 697
imp 693 698
imp 416 699
= 692 8
= 696 455
imp 701 702
imp 416 703
all 704
= 696 230
imp 701 706
imp 460 707
all 708
all 709
+ 54 96
= 711 8
+ 694 490
= 713 230
imp 712 714
imp 460 715
all 716
all 717
all 718
spec 506 54 519
spec 719 54 720
spec 710 54 721
spec 705 391 722
spec 700 111 723
mp 416 724 525
= 692 0
s 415
= 727 147
refl 727
law 729
subst 728 415 54 525 730
addS 54 1
law 732
subst 726 727 391 731 733
mp 693 725 734
mp 620 691 735
mp 574 618 736
mp 528 572 737
mp 414 526 738
= 376 411
= 375 404
+ 387 421
= 319 742
= 287 0
+ 742 0
= 320 745
imp 744 746
imp 743 747
= 338 8
= 294 0
= 339 11
imp 750 751
imp 749 752
all 753
+ 111 358
+ 755 331
= 756 8
+ 756 20
= 758 11
imp 200 759
imp 757 760
all 761
all 762
spec 207 375 255
spec 763 376 764
spec 754 404 765
spec 748 411 766
= 319 0
+ 390 1
+ 399 769
+ 212 770
+ 387 771
+ 51 772
+ 399 407
+ 388 774
+ 405 775
+ 55 776
+ 773 777
+ 772 776
= 779 403
+ 417 1
+ 406 781
+ 399 782
+ 388 783
+ 406 423
+ 389 785
+ 212 786
+ 784 787
= 788 421
+ 51 784
+ 55 787
+ 790 791
= 792 433
imp 789 793
imp 622 794
+ 440 1
+ 422 796
+ 406 797
+ 389 798
+ 422 446
+ 390 800
+ 399 801
+ 799 802
= 803 8
+ 51 799
+ 55 802
+ 805 806
= 807 455
imp 804 808
imp 622 809
all 810
+ 461 1
+ 445 812
+ 422 813
+ 390 814
+ 445 467
+ 417 816
+ 406 817
+ 815 818
= 819 8
+ 51 815
+ 55 818
+ 821 822
= 823 230
imp 820 824
imp 641 825
all 826
all 827
+ 482 1
+ 466 829
+ 445 830
+ 417 831
+ 832 96
= 833 8
+ 51 832
+ 835 655
= 836 230
imp 834 837
imp 641 838
all 839
all 840
all 841
spec 671 772 684
spec 842 776 843
spec 828 54 844
spec 811 403 845
spec 795 0 846
mp 622 847 690
+ 771 775
= 849 402
+ 783 786
= 851 420
+ 55 783
+ 51 786
+ 853 854
= 855 531
imp 852 856
imp 416 857
+ 798 801
= 859 8
+ 55 798
+ 51 801
+ 861 862
= 863 455
imp 860 864
imp 416 865
all 866
+ 814 817
= 868 8
+ 55 814
+ 51 817
+ 870 871
= 872 230
imp 869 873
imp 460 874
all 875
all 876
+ 831 96
= 878 8
+ 55 831
+ 880 490
= 881 230
imp 879 882
imp 460 883
all 884
all 885
all 886
spec 506 771 519
spec 887 775 888
spec 877 54 889
spec 867 402 890
spec 858 8 891
mp 416 892 525
+ 770 774
= 894 401
+ 782 785
= 896 419
+ 51 782
+ 55 785
+ 898 899
= 900 577
imp 897 901
imp 622 902
+ 797 800
= 904 8
+ 51 797
+ 55 800
+ 906 907
= 908 455
imp 905 909
imp 622 910
all 911
+ 813 816
= 913 8
+ 51 813
+ 55 816
+ 915 916
= 917 230
imp 914 918
imp 641 919
all 920
all 921
+ 830 96
= 923 8
+ 51 830
+ 925 655
= 926 230
imp 924 927
imp 641 928
all 929
all 930
all 931
spec 671 770 684
spec 932 774 933
spec 922 54 934
spec 912 401 935
spec 903 20 936
mp 622 937 690
+ 769 407
= 939 400
+ 1 1
= 941 1
+ 781 423
= 943 418
+ 51 781
+ 51 423
+ 945 946
= 947 625
imp 944 948
imp 942 949
+ 796 446
= 951 8
+ 51 796
+ 51 446
+ 953 954
+ 51 8
= 955 956
imp 952 957
imp 942 958
all 959
= 941 20
+ 812 467
= 962 8
+ 51 812
+ 51 467
+ 964 965
= 966 230
imp 963 967
imp 961 968
all 969
all 970
+ 829 96
= 972 8
+ 51 829
+ 974 490
= 975 230
imp 973 976
imp 961 977
all 978
all 979
all 980
+ 663 490
= 982 230
imp 224 983
imp 961 984
all 985
all 986
all 987
all 988
spec 682 1 683
spec 989 769 990
spec 981 407 991
spec 971 1 992
spec 960 400 993
spec 950 96 994
spec 3 1 255
mp 942 995 996
+ 55 1
+ 998 695
= 999 694
imp 622 1000
imp 416 1001
= 621 8
= 999 455
imp 1003 1004
imp 416 1005
all 1006
= 999 230
imp 1003 1008
imp 460 1009
all 1010
all 1011
+ 1 96
= 1013 8
+ 998 490
= 1015 230
imp 1014 1016
imp 460 1017
all 1018
all 1019
all 1020
spec 506 1 519
spec 1021 54 1022
spec 1012 54 1023
spec 1007 54 1024
spec 1002 111 1025
mp 416 1026 525
mp 622 1027 690
mp 940 997 1028
mp 895 938 1029
mp 850 893 1030
mp 780 848 1031
= 279 777
= 374 773
+ 405 784
= 318 1035
= 263 0
+ 1035 0
= 319 1038
imp 1037 1039
imp 1036 1040
= 337 8
= 304 0
= 338 11
imp 1043 1044
imp 1042 1045
all 1046
= 755 8
+ 755 20
= 1049 11
imp 200 1050
imp 1048 1051
all 1052
all 1053
spec 207 374 255
spec 1054 279 1055
spec 1047 773 1056
spec 1041 777 1057
= 318 0
+ 406 1
+ 399 1060
+ 212 1061
+ 387 1062
+ 51 1063
+ 405 771
+ 51 1065
+ 1064 1066
+ 1063 1065
= 1068 772
+ 422 1
+ 406 1070
+ 399 1071
+ 388 1072
+ 212 783
+ 1073 1074
= 1075 784
+ 51 1073
+ 51 1074
+ 1077 1078
= 1079 790
imp 1076 1080
imp 942 1081
+ 445 1
+ 422 1083
+ 406 1084
+ 389 1085
+ 399 798
+ 1086 1087
= 1088 8
+ 51 1086
+ 51 1087
+ 1090 1091
= 1092 956
imp 1089 1093
imp 942 1094
all 1095
+ 466 1
+ 445 1097
+ 422 1098
+ 390 1099
+ 406 814
+ 1100 1101
= 1102 8
+ 51 1100
+ 51 1101
+ 1104 1105
= 1106 230
imp 1103 1107
imp 961 1108
all 1109
all 1110
* 1 481
+ 1112 1
+ 466 1113
+ 445 1114
+ 417 1115
+ 1116 96
= 1117 8
+ 51 1116
+ 1119 490
= 1120 230
imp 1118 1121
imp 961 1122
all 1123
all 1124
all 1125
spec 989 1063 990
spec 1126 1065 1127
spec 1111 1 1128
spec 1096 772 1129
spec 1082 0 1130
mp 942 1131 996
+ 1062 771
= 1133 771
+ 1072 783
= 1135 783
+ 55 1072
+ 51 783
+ 1137 1138
= 1139 853
imp 1136 1140
imp 416 1141
+ 1085 798
= 1143 8
+ 55 1085
+ 51 798
+ 1145 1146
= 1147 455
imp 1144 1148
imp 416 1149
all 1150
+ 1099 814
= 1152 8
+ 55 1099
+ 51 814
+ 1154 1155
= 1156 230
imp 1153 1157
imp 460 1158
all 1159
all 1160
+ 1115 96
= 1162 8
+ 55 1115
+ 1164 490
= 1165 230
imp 1163 1166
imp 460 1167
all 1168
all 1169
all 1170
spec 506 1062 519
spec 1171 771 1172
spec 1161 54 1173
spec 1151 771 1174
spec 1142 8 1175
mp 416 1176 525
+ 1061 770
= 1178 770
+ 1071 782
= 1180 782
+ 51 1071
+ 1182 898
= 1183 898
imp 1181 1184
imp 942 1185
+ 1084 797
= 1187 8
+ 51 1084
+ 1189 906
= 1190 956
imp 1188 1191
imp 942 1192
all 1193
+ 1098 813
= 1195 8
+ 51 1098
+ 1197 915
= 1198 230
imp 1196 1199
imp 961 1200
all 1201
all 1202
+ 1114 96
= 1204 8
+ 51 1114
+ 1206 490
= 1207 230
imp 1205 1208
imp 961 1209
all 1210
all 1211
all 1212
spec 989 1061 990
spec 1213 770 1214
spec 1203 1 1215
spec 1194 770 1216
spec 1186 20 1217
mp 942 1218 996
+ 1060 769
= 1220 769
+ 1070 781
= 1222 781
+ 51 1070
+ 1224 945
= 1225 945
imp 1223 1226
imp 942 1227
+ 1083 796
= 1229 8
+ 51 1083
+ 1231 953
= 1232 956
imp 1230 1233
imp 942 1234
all 1235
+ 1097 812
= 1237 8
+ 51 1097
+ 1239 964
= 1240 230
imp 1238 1241
imp 961 1242
all 1243
all 1244
+ 1113 96
= 1246 8
+ 51 1113
+ 1248 490
= 1249 230
imp 1247 1250
imp 961 1251
all 1252
all 1253
all 1254
spec 989 1060 990
spec 1255 769 1256
spec 1245 1 1257
spec 1236 769 1258
spec 1228 96 1259
mp 942 1260 996
+ 51 1
+ 1262 998
= 1263 998
imp 942 1264
imp 622 1265
= 941 8
= 1263 455
imp 1267 1268
imp 622 1269
all 1270
= 1263 230
imp 1267 1272
imp 641 1273
all 1274
all 1275
+ 1262 655
= 1277 230
imp 1014 1278
imp 641 1279
all 1280
all 1281
all 1282
spec 671 1 684
spec 1283 1 1284
spec 1276 54 1285
spec 1271 1 1286
spec 1266 111 1287
mp 622 1288 690
mp 942 1289 996
mp 1221 1261 1290
mp 1179 1219 1291
mp 1134 1177 1292
mp 1069 1132 1293
= 111 1066
= 8 1064
+ 405 1073
= 20 1297
= 220 0
+ 1297 0
= 318 1300
imp 1299 1301
imp 1298 1302
= 219 0
= 337 11
imp 1304 1305
imp 199 1306
all 1307
= 111 8
= 117 11
imp 200 1310
imp 1309 1311
all 1312
all 1313
spec 207 8 255
spec 1314 111 1315
spec 1308 1064 1316
spec 1303 1066 1317
= 0 1297
= 1297 0
+ 1 8
spec 6 8 255
+ 1 1063
+ 1 1073
= 1324 5
= 1073 0
+ 8 1
add0 8
law 1328
+ 8 1062
+ 20 1072
= 1331 28
= 1072 0
add0 1
law 1334
+ 1 1061
+ 1 1071
= 1337 5
= 1071 0
+ 1 1060
+ 1 1070
= 1341 5
= 1070 0
= 1070 2
spec 52 111 255
refl 1060
law 1346
subst 1344 406 1 1345 1347
subst 1343 941 1 1335 1348
refl 1340
law 1350
subst 1342 1060 1 1349 1351
+ 0 1070
= 1071 1353
spec 52 96 255
refl 1061
law 1356
subst 1354 399 1 1355 1357
subst 1339 1340 941 1352 1358
subst 1339 941 1 1335 1359
refl 1336
law 1361
subst 1338 1061 1 1360 1362
+ 0 1071
= 1072 1364
spec 52 20 255
refl 1062
law 1367
subst 1365 212 1 1366 1368
subst 1333 1336 941 1363 1369
subst 1333 941 1 1335 1370
refl 1330
law 1372
subst 1332 1062 1 1371 1373
+ 0 1072
= 1073 1375
spec 56 8 255
refl 1063
law 1378
subst 1376 387 8 1377 1379
subst 1326 1330 1327 1374 1380
subst 1326 1327 8 1329 1381
refl 1323
law 1383
subst 1325 1063 8 1382 1384
+ 0 1073
= 1297 1386
spec 52 0 255
refl 1064
law 1389
subst 1387 51 1 1388 1390
subst 1320 1323 1321 1385 1391
subst 1320 1321 8 1322 1392
subst 1319 1064 8 1393 1390
mp 1296 1318 1394
+ 405 1074
= 0 1396
= 1396 0
+ 1 111
spec 6 111 255
+ 1 1065
+ 1 1074
= 1402 5
= 1074 0
+ 1 771
+ 1 783
= 1406 5
= 783 0
+ 1 770
+ 1 782
= 1410 5
= 782 0
+ 1 769
+ 1 781
= 1414 5
= 781 0
+ 111 1
add0 111
law 1418
= 781 2
spec 56 111 255
refl 769
law 1422
subst 1420 390 111 1421 1423
subst 1416 1417 111 1419 1424
refl 1413
law 1426
subst 1415 769 111 1425 1427
+ 0 781
= 782 1429
refl 770
law 1431
subst 1430 399 1 1355 1432
subst 1412 1413 1399 1428 1433
subst 1412 1399 111 1400 1434
refl 1409
law 1436
subst 1411 770 111 1435 1437
+ 0 782
= 783 1439
refl 771
law 1441
subst 1440 212 1 1366 1442
subst 1408 1409 1399 1438 1443
subst 1408 1399 111 1400 1444
refl 1405
law 1446
subst 1407 771 111 1445 1447
+ 0 783
= 1074 1449
spec 52 8 255
refl 1065
law 1452
subst 1450 405 1 1451 1453
subst 1404 1405 1399 1448 1454
subst 1404 1399 111 1400 1455
refl 1401
law 1457
subst 1403 1065 111 1456 1458
+ 0 1074
= 1396 1460
refl 1066
law 1462
subst 1461 51 1 1388 1463
subst 1398 1401 1399 1459 1464
subst 1398 1399 111 1400 1465
subst 1397 1066 111 1466 1463
mp 1295 1395 1467
subst 1059 1067 773 1294 1468
mp 1034 1058 1469
+ 51 776
+ 405 1062
+ 55 1472
+ 1471 1473
+ 776 1472
= 1475 776
+ 212 1072
+ 787 1477
= 1478 787
+ 51 787
+ 55 1477
+ 1480 1481
= 1482 791
imp 1479 1483
imp 622 1484
+ 399 1085
+ 802 1486
= 1487 8
+ 51 802
+ 55 1486
+ 1489 1490
= 1491 455
imp 1488 1492
imp 622 1493
all 1494
+ 406 1099
+ 818 1496
= 1497 8
+ 51 818
+ 55 1496
+ 1499 1500
= 1501 230
imp 1498 1502
imp 641 1503
all 1504
all 1505
+ 1112 54
+ 466 1507
+ 440 1508
+ 422 1509
+ 1510 96
= 1511 8
+ 51 1510
+ 1513 655
= 1514 230
imp 1512 1515
imp 641 1516
all 1517
all 1518
all 1519
spec 671 776 684
spec 1520 1472 1521
spec 1506 54 1522
spec 1495 776 1523
spec 1485 0 1524
mp 622 1525 690
+ 775 1062
= 1527 775
+ 786 1072
= 1529 786
+ 51 1072
+ 854 1531
= 1532 854
imp 1530 1533
imp 942 1534
+ 801 1085
= 1536 8
+ 51 1085
+ 862 1538
= 1539 956
imp 1537 1540
imp 942 1541
all 1542
+ 817 1099
= 1544 8
+ 51 1099
+ 871 1546
= 1547 230
imp 1545 1548
imp 961 1549
all 1550
all 1551
+ 1509 96
= 1553 8
+ 51 1509
+ 1555 490
= 1556 230
imp 1554 1557
imp 961 1558
all 1559
all 1560
all 1561
spec 989 775 990
spec 1562 1062 1563
spec 1552 1 1564
spec 1543 775 1565
spec 1535 8 1566
mp 942 1567 996
+ 774 1061
= 1569 774
+ 785 1071
= 1571 785
+ 899 1182
= 1573 899
imp 1572 1574
imp 416 1575
+ 800 1084
= 1577 8
+ 907 1189
= 1579 455
imp 1578 1580
imp 416 1581
all 1582
+ 816 1098
= 1584 8
+ 916 1197
= 1586 230
imp 1585 1587
imp 460 1588
all 1589
all 1590
+ 1508 96
= 1592 8
+ 55 1508
+ 1594 490
= 1595 230
imp 1593 1596
imp 460 1597
all 1598
all 1599
all 1600
spec 506 774 519
spec 1601 1061 1602
spec 1591 54 1603
spec 1583 774 1604
spec 1576 20 1605
mp 416 1606 525
+ 407 1060
= 1608 407
+ 423 1070
= 1610 423
+ 946 1224
= 1612 946
imp 1611 1613
imp 942 1614
+ 446 1083
= 1616 8
+ 954 1231
= 1618 956
imp 1617 1619
imp 942 1620
all 1621
+ 467 1097
= 1623 8
+ 965 1239
= 1625 230
imp 1624 1626
imp 961 1627
all 1628
all 1629
+ 1507 96
= 1631 8
+ 51 1507
+ 1633 490
= 1634 230
imp 1632 1635
imp 961 1636
all 1637
all 1638
all 1639
spec 989 407 990
spec 1640 1060 1641
spec 1630 1 1642
spec 1622 407 1643
spec 1615 96 1644
mp 942 1645 996
+ 695 1262
= 1647 695
imp 416 1648
imp 942 1649
= 415 8
= 1647 956
imp 1651 1652
imp 942 1653
all 1654
= 1647 230
imp 1651 1656
imp 961 1657
all 1658
all 1659
+ 695 490
= 1661 230
imp 712 1662
imp 961 1663
all 1664
all 1665
all 1666
spec 989 54 990
spec 1667 1 1668
spec 1660 1 1669
spec 1655 54 1670
spec 1650 111 1671
mp 942 1672 996
mp 416 1673 525
mp 1609 1646 1674
mp 1570 1607 1675
mp 1528 1568 1676
mp 1476 1526 1677
= 0 1473
= 278 1471
+ 405 787
= 262 1681
+ 1681 0
= 263 1683
imp 88 1684
imp 1682 1685
= 256 8
= 304 11
imp 200 1688
imp 1687 1689
all 1690
= 330 8
+ 330 20
= 1693 11
imp 200 1694
imp 1692 1695
all 1696
all 1697
spec 207 278 255
spec 1698 0 1699
spec 1691 1471 1700
spec 1686 1473 1701
= 262 0
+ 388 1061
+ 405 1704
+ 51 1705
+ 212 774
+ 405 1707
+ 51 1708
+ 1706 1709
+ 1705 1708
= 1711 776
+ 389 1071
+ 212 1713
+ 399 785
+ 212 1715
+ 1714 1716
= 1717 787
+ 51 1714
+ 51 1716
+ 1719 1720
= 1721 1480
imp 1718 1722
imp 942 1723
+ 390 1084
+ 399 1725
+ 406 800
+ 399 1727
+ 1726 1728
= 1729 8
+ 51 1726
+ 51 1728
+ 1731 1732
= 1733 956
imp 1730 1734
imp 942 1735
all 1736
+ 417 1098
+ 406 1738
+ 422 816
+ 406 1740
+ 1739 1741
= 1742 8
+ 51 1739
+ 51 1741
+ 1744 1745
= 1746 230
imp 1743 1747
imp 961 1748
all 1749
all 1750
+ 440 1114
+ 422 1752
+ 1753 96
= 1754 8
+ 51 1753
+ 1756 490
= 1757 230
imp 1755 1758
imp 961 1759
all 1760
all 1761
all 1762
spec 989 1705 990
spec 1763 1708 1764
spec 1751 1 1765
spec 1737 776 1766
spec 1724 0 1767
mp 942 1768 996
+ 1704 1707
= 1770 775
+ 1713 1715
= 1772 786
+ 51 1713
+ 51 1715
+ 1774 1775
= 1776 854
imp 1773 1777
imp 942 1778
+ 1725 1727
= 1780 8
+ 51 1725
+ 51 1727
+ 1782 1783
= 1784 956
imp 1781 1785
imp 942 1786
all 1787
+ 1738 1740
= 1789 8
+ 51 1738
+ 51 1740
+ 1791 1792
= 1793 230
imp 1790 1794
imp 961 1795
all 1796
all 1797
+ 1752 96
= 1799 8
+ 51 1752
+ 1801 490
= 1802 230
imp 1800 1803
imp 961 1804
all 1805
all 1806
all 1807
spec 989 1704 990
spec 1808 1707 1809
spec 1798 1 1810
spec 1788 775 1811
spec 1779 8 1812
mp 942 1813 996
+ 1061 774
= 1815 774
+ 1071 785
= 1817 785
+ 55 1071
+ 51 785
+ 1819 1820
= 1821 899
imp 1818 1822
imp 416 1823
+ 1084 800
= 1825 8
+ 55 1084
+ 51 800
+ 1827 1828
= 1829 455
imp 1826 1830
imp 416 1831
all 1832
+ 1098 816
= 1834 8
+ 55 1098
+ 51 816
+ 1836 1837
= 1838 230
imp 1835 1839
imp 460 1840
all 1841
all 1842
+ 55 1114
+ 1844 490
= 1845 230
imp 1205 1846
imp 460 1847
all 1848
all 1849
all 1850
spec 506 1061 519
spec 1851 774 1852
spec 1843 54 1853
spec 1833 774 1854
spec 1824 20 1855
mp 416 1856 525
+ 1060 407
= 1858 407
+ 1070 423
= 1860 423
+ 1224 946
= 1862 946
imp 1861 1863
imp 942 1864
+ 1083 446
= 1866 8
+ 1231 954
= 1868 956
imp 1867 1869
imp 942 1870
all 1871
+ 1097 467
= 1873 8
+ 1239 965
= 1875 230
imp 1874 1876
imp 961 1877
all 1878
all 1879
spec 1255 407 1256
spec 1880 1 1881
spec 1872 407 1882
spec 1865 96 1883
mp 942 1884 996
+ 1262 695
= 1886 695
imp 622 1887
imp 942 1888
= 1886 956
imp 1003 1890
imp 942 1891
all 1892
= 1886 230
imp 1003 1894
imp 961 1895
all 1896
all 1897
+ 1262 490
= 1899 230
imp 1014 1900
imp 961 1901
all 1902
all 1903
all 1904
spec 989 1 990
spec 1905 54 1906
spec 1898 1 1907
spec 1893 54 1908
spec 1889 111 1909
mp 942 1910 996
mp 622 1911 690
mp 1859 1885 1912
mp 1816 1857 1913
mp 1771 1814 1914
mp 1712 1769 1915
= 54 1709
= 20 1706
+ 405 1714
= 96 1919
= 54 0
+ 1919 0
= 262 1922
imp 1921 1923
imp 1920 1924
= 256 11
imp 1921 1926
imp 1309 1927
all 1928
= 220 8
+ 220 20
= 1931 11
imp 200 1932
imp 1930 1933
all 1934
all 1935
spec 207 20 255
spec 1936 54 1937
spec 1929 1706 1938
spec 1925 1709 1939
= 0 1919
= 1919 0
+ 1 20
spec 6 20 255
+ 1 1705
+ 1 1714
= 1946 5
= 1714 0
+ 1 1704
+ 1 1713
= 1950 5
= 1713 0
+ 20 1
add0 20
law 1954
+ 20 1061
+ 96 1071
= 1957 97
refl 1956
law 1959
subst 1958 1061 1 1360 1960
= 1713 1364
spec 56 20 255
refl 1704
law 1964
subst 1962 388 20 1963 1965
subst 1952 1956 1953 1961 1966
subst 1952 1953 20 1955 1967
refl 1949
law 1969
subst 1951 1704 20 1968 1970
+ 0 1713
= 1714 1972
refl 1705
law 1974
subst 1973 405 1 1451 1975
subst 1948 1949 1943 1971 1976
subst 1948 1943 20 1944 1977
refl 1945
law 1979
subst 1947 1705 20 1978 1980
+ 0 1714
= 1919 1982
refl 1706
law 1984
subst 1983 51 1 1388 1985
subst 1942 1945 1943 1981 1986
subst 1942 1943 20 1944 1987
subst 1941 1706 20 1988 1985
mp 1918 1940 1989
= 54 1708
+ 405 0
= 54 1992
imp 1921 1993
spec 217 0 255
spec 216 54 1995
spec 1994 1708 1996
= 54 1707
= 54 213
imp 1921 1999
+ 399 0
= 8 2001
imp 88 2002
all 2003
spec 217 8 255
spec 2004 54 2005
spec 2000 1707 2006
= 54 774
= 54 2001
imp 1921 2009
+ 406 0
= 8 2011
imp 88 2012
all 2013
spec 217 20 255
spec 2014 54 2015
spec 2010 774 2016
= 54 407
= 54 2011
imp 1921 2019
+ 422 0
= 8 2021
imp 88 2022
all 2023
spec 217 96 255
spec 2024 54 2025
spec 2020 407 2026
= 54 54
= 54 2021
imp 1921 2029
+ 445 0
= 8 2031
imp 88 2032
all 2033
spec 217 111 255
spec 2034 54 2035
spec 2030 54 2036
refl 54
law 2038
mp 2028 2037 2039
mp 2018 2027 2040
mp 2008 2017 2041
mp 1998 2007 2042
mp 1991 1997 2043
mp 1917 1990 2044
subst 1703 1710 1471 1916 2045
mp 1680 1702 2046
+ 387 1477
= 0 2048
= 2048 0
add0 0
law 2051
+ 0 1472
+ 8 1477
= 2054 11
= 1477 0
+ 1 1062
+ 1 1072
= 2058 5
refl 2057
law 2060
subst 2059 1062 1 1371 2061
= 1477 1375
refl 1472
law 2064
subst 2063 405 1 1451 2065
subst 2056 2057 941 2062 2066
subst 2056 941 1 1335 2067
refl 2053
law 2069
subst 2055 1472 1 2068 2070
+ 0 1477
= 2048 2072
spec 56 0 255
refl 1473
law 2075
subst 2073 55 0 2074 2076
subst 2050 2053 2 2071 2077
subst 2050 2 0 2052 2078
subst 2049 1473 0 2079 2076
mp 1679 2047 2080
subst 1037 1474 777 1678 2081
mp 1033 1470 2082
subst 768 778 404 1032 2083
mp 741 767 2084
+ 54 111
= 2086 0
+ 389 1060
+ 212 2088
+ 405 2089
+ 51 2090
+ 1709 2091
+ 1708 2090
= 2093 410
+ 390 1070
+ 399 2095
+ 212 2096
+ 1716 2097
= 2098 426
+ 51 2097
+ 1720 2100
= 2101 434
imp 2099 2102
imp 942 2103
+ 417 1083
+ 406 2105
+ 399 2106
+ 1728 2107
= 2108 8
+ 51 2107
+ 1732 2110
= 2111 956
imp 2109 2112
imp 942 2113
all 2114
+ 440 1097
+ 422 2116
+ 406 2117
+ 1741 2118
= 2119 8
+ 51 2118
+ 1745 2121
= 2122 230
imp 2120 2123
imp 961 2124
all 2125
all 2126
+ 445 1508
+ 422 2128
+ 2129 96
= 2130 8
+ 51 2129
+ 2132 490
= 2133 230
imp 2131 2134
imp 961 2135
all 2136
all 2137
all 2138
spec 989 1708 990
spec 2139 2090 2140
spec 2127 1 2141
spec 2115 410 2142
spec 2104 0 2143
mp 942 2144 996
+ 1707 2089
= 2146 409
+ 1715 2096
= 2148 425
+ 51 2096
+ 1775 2150
= 2151 532
imp 2149 2152
imp 942 2153
+ 1727 2106
= 2155 8
+ 51 2106
+ 1783 2157
= 2158 956
imp 2156 2159
imp 942 2160
all 2161
+ 1740 2117
= 2163 8
+ 51 2117
+ 1792 2165
= 2166 230
imp 2164 2167
imp 961 2168
all 2169
all 2170
+ 2128 96
= 2172 8
+ 51 2128
+ 2174 490
= 2175 230
imp 2173 2176
imp 961 2177
all 2178
all 2179
all 2180
spec 989 1707 990
spec 2181 2089 2182
spec 2171 1 2183
spec 2162 409 2184
spec 2154 8 2185
mp 942 2186 996
+ 774 2088
= 2188 408
+ 785 2095
= 2190 424
+ 51 2095
+ 1820 2192
= 2193 578
imp 2191 2194
imp 942 2195
+ 800 2105
= 2197 8
+ 51 2105
+ 1828 2199
= 2200 956
imp 2198 2201
imp 942 2202
all 2203
+ 816 2116
= 2205 8
+ 51 2116
+ 1837 2207
= 2208 230
imp 2206 2209
imp 961 2210
all 2211
all 2212
+ 51 1508
+ 2214 490
= 2215 230
imp 1593 2216
imp 961 2217
all 2218
all 2219
all 2220
spec 989 774 990
spec 2221 2088 2222
spec 2213 1 2223
spec 2204 408 2224
spec 2196 20 2225
mp 942 2226 996
+ 55 1070
+ 946 2228
= 2229 626
imp 1611 2230
imp 622 2231
+ 55 1083
+ 954 2233
= 2234 455
imp 1617 2235
imp 622 2236
all 2237
+ 55 1097
+ 965 2239
= 2240 230
imp 1624 2241
imp 641 2242
all 2243
all 2244
+ 1633 655
= 2246 230
imp 1632 2247
imp 641 2248
all 2249
all 2250
all 2251
spec 671 407 684
spec 2252 1060 2253
spec 2245 54 2254
spec 2238 407 2255
spec 2232 96 2256
mp 622 2257 690
mp 1609 2258 1674
mp 2189 2227 2259
mp 2147 2187 2260
mp 2094 2145 2261
= 96 2091
+ 405 1716
= 54 2264
= 111 0
+ 2264 0
= 2086 2267
imp 2266 2268
imp 2265 2269
= 54 8
= 507 11
imp 1299 2272
imp 2271 2273
all 2274
+ 54 20
= 2276 11
imp 200 2277
imp 2271 2278
all 2279
all 2280
spec 207 54 255
spec 2281 96 2282
spec 2275 1709 2283
spec 2270 2091 2284
mp 1917 2285 2044
+ 405 2097
= 0 2287
= 2287 0
spec 6 96 255
+ 1 2090
+ 1 2097
= 2292 5
= 2097 0
+ 1 2089
+ 1 2096
= 2296 5
= 2096 0
+ 1 2088
+ 1 2095
= 2300 5
= 2095 0
+ 96 1
add0 96
law 2304
+ 96 1060
+ 111 1070
= 2307 112
refl 2306
law 2309
subst 2308 1060 1 1349 2310
= 2095 1353
spec 56 96 255
refl 2088
law 2314
subst 2312 389 96 2313 2315
subst 2302 2306 2303 2311 2316
subst 2302 2303 96 2305 2317
refl 2299
law 2319
subst 2301 2088 96 2318 2320
+ 0 2095
= 2096 2322
refl 2089
law 2324
subst 2323 212 1 1366 2325
subst 2298 2299 1013 2321 2326
subst 2298 1013 96 2290 2327
refl 2295
law 2329
subst 2297 2089 96 2328 2330
+ 0 2096
= 2097 2332
refl 2090
law 2334
subst 2333 405 1 1451 2335
subst 2294 2295 1013 2331 2336
subst 2294 1013 96 2290 2337
refl 2291
law 2339
subst 2293 2090 96 2338 2340
+ 0 2097
= 2287 2342
refl 2091
law 2344
subst 2343 51 1 1388 2345
subst 2289 2291 1013 2341 2346
subst 2289 1013 96 2290 2347
subst 2288 2091 96 2348 2345
mp 2263 2286 2349
subst 2087 2092 411 2262 2350
spec 210 96 255
subst 744 711 411 2351 2352
mp 740 2085 2353
subst 398 412 396 739 2354
refl 377
law 2356
subst 397 377 396 2355 2357
+ 51 1472
+ 396 2359
+ 395 1472
= 2361 395
+ 431 1477
= 2363 431
+ 51 1477
+ 436 2365
= 2366 436
imp 2364 2367
imp 416 2368
+ 440 391
+ 417 2370
+ 390 2371
+ 389 2372
+ 2373 1486
= 2374 8
+ 55 2373
+ 51 1486
+ 2376 2377
= 2378 455
imp 2375 2379
imp 416 2380
all 2381
+ 461 391
+ 440 2383
+ 417 2384
+ 390 2385
+ 2386 1496
= 2387 8
+ 55 2386
+ 51 1496
+ 2389 2390
= 2391 230
imp 2388 2392
imp 460 2393
all 2394
all 2395
+ 482 391
+ 461 2397
+ 440 2398
+ 417 2399
+ 2400 96
= 2401 8
+ 55 2400
+ 2403 490
= 2404 230
imp 2402 2405
imp 460 2406
all 2407
all 2408
all 2409
spec 506 395 519
spec 2410 1472 2411
spec 2396 54 2412
spec 2382 395 2413
spec 2369 0 2414
mp 416 2415 525
+ 394 1062
= 2417 394
+ 430 1072
= 2419 430
+ 534 1531
= 2421 534
imp 2420 2422
imp 416 2423
+ 2372 1085
= 2425 8
+ 55 2372
+ 2427 1538
= 2428 455
imp 2426 2429
imp 416 2430
all 2431
+ 2385 1099
= 2433 8
+ 55 2385
+ 2435 1546
= 2436 230
imp 2434 2437
imp 460 2438
all 2439
all 2440
+ 2399 96
= 2442 8
+ 55 2399
+ 2444 490
= 2445 230
imp 2443 2446
imp 460 2447
all 2448
all 2449
all 2450
spec 506 394 519
spec 2451 1062 2452
spec 2441 54 2453
spec 2432 394 2454
spec 2424 8 2455
mp 416 2456 525
+ 393 1061
= 2458 393
+ 429 1071
= 2460 429
+ 580 1182
= 2462 580
imp 2461 2463
imp 416 2464
+ 2371 1084
= 2466 8
+ 55 2371
+ 2468 1189
= 2469 455
imp 2467 2470
imp 416 2471
all 2472
+ 2384 1098
= 2474 8
+ 55 2384
+ 2476 1197
= 2477 230
imp 2475 2478
imp 460 2479
all 2480
all 2481
+ 2398 96
= 2483 8
+ 55 2398
+ 2485 490
= 2486 230
imp 2484 2487
imp 460 2488
all 2489
all 2490
all 2491
spec 506 393 519
spec 2492 1061 2493
spec 2482 54 2494
spec 2473 393 2495
spec 2465 20 2496
mp 416 2497 525
+ 392 1060
= 2499 392
+ 428 1070
= 2501 428
+ 628 1224
= 2503 628
imp 2502 2504
imp 416 2505
+ 2370 1083
= 2507 8
+ 55 2370
+ 2509 1231
= 2510 455
imp 2508 2511
imp 416 2512
all 2513
+ 2383 1097
= 2515 8
+ 55 2383
+ 2517 1239
= 2518 230
imp 2516 2519
imp 460 2520
all 2521
all 2522
+ 2397 96
= 2524 8
+ 55 2397
+ 2526 490
= 2527 230
imp 2525 2528
imp 460 2529
all 2530
all 2531
all 2532
spec 506 392 519
spec 2533 1060 2534
spec 2523 54 2535
spec 2514 392 2536
spec 2506 96 2537
mp 416 2538 525
+ 391 1
= 2540 391
+ 697 1262
= 2542 697
imp 2541 2543
imp 416 2544
= 2540 8
= 2542 455
imp 2546 2547
imp 416 2548
all 2549
= 2542 230
imp 2546 2551
imp 460 2552
all 2553
all 2554
+ 391 96
= 2556 8
+ 697 490
= 2558 230
imp 2557 2559
imp 460 2560
all 2561
all 2562
all 2563
spec 506 391 519
spec 2564 1 2565
spec 2555 54 2566
spec 2550 391 2567
spec 2545 111 2568
mp 416 2569 525
spec 3 391 255
mp 2541 2570 2571
mp 2500 2539 2572
mp 2459 2498 2573
mp 2418 2457 2574
mp 2362 2416 2575
= 1 2359
= 378 396
+ 387 431
= 308 2579
= 1 0
+ 2579 0
= 385 2582
imp 2581 2583
imp 2580 2584
= 335 8
+ 335 1
= 2587 11
imp 2581 2588
imp 2586 2589
all 2590
= 361 8
+ 361 20
= 2593 11
imp 200 2594
imp 2592 2595
all 2596
all 2597
spec 207 378 255
spec 2598 1 2599
spec 2591 396 2600
spec 2585 2359 2601
= 308 0
+ 54 316
+ 54 307
= 2605 0
+ 389 400
+ 388 2607
+ 387 2608
+ 55 2609
+ 1709 2610
+ 1708 2609
= 2612 395
+ 390 418
+ 389 2614
+ 388 2615
+ 1716 2616
= 2617 431
+ 55 2616
+ 1720 2619
= 2620 436
imp 2618 2621
imp 622 2622
+ 417 441
+ 390 2624
+ 389 2625
+ 1728 2626
= 2627 8
+ 55 2626
+ 1732 2629
= 2630 455
imp 2628 2631
imp 622 2632
all 2633
+ 440 462
+ 417 2635
+ 390 2636
+ 1741 2637
= 2638 8
+ 55 2637
+ 1745 2640
= 2641 230
imp 2639 2642
imp 641 2643
all 2644
all 2645
+ 2132 655
= 2647 230
imp 2131 2648
imp 641 2649
all 2650
all 2651
all 2652
spec 671 1708 684
spec 2653 2609 2654
spec 2646 54 2655
spec 2634 395 2656
spec 2623 0 2657
mp 622 2658 690
+ 1707 2608
= 2660 394
+ 1715 2615
= 2662 430
+ 55 2615
+ 1775 2664
= 2665 534
imp 2663 2666
imp 622 2667
+ 1727 2625
= 2669 8
+ 55 2625
+ 1783 2671
= 2672 455
imp 2670 2673
imp 622 2674
all 2675
+ 1740 2636
= 2677 8
+ 55 2636
+ 1792 2679
= 2680 230
imp 2678 2681
imp 641 2682
all 2683
all 2684
+ 2174 655
= 2686 230
imp 2173 2687
imp 641 2688
all 2689
all 2690
all 2691
spec 671 1707 684
spec 2692 2608 2693
spec 2685 54 2694
spec 2676 394 2695
spec 2668 8 2696
mp 622 2697 690
+ 774 2607
= 2699 393
+ 785 2614
= 2701 429
+ 55 2614
+ 1820 2703
= 2704 580
imp 2702 2705
imp 622 2706
+ 800 2624
= 2708 8
+ 55 2624
+ 1828 2710
= 2711 455
imp 2709 2712
imp 622 2713
all 2714
+ 816 2635
= 2716 8
+ 55 2635
+ 1837 2718
= 2719 230
imp 2717 2720
imp 641 2721
all 2722
all 2723
+ 2214 655
= 2725 230
imp 1593 2726
imp 641 2727
all 2728
all 2729
all 2730
spec 671 774 684
spec 2731 2607 2732
spec 2724 54 2733
spec 2715 393 2734
spec 2707 20 2735
mp 622 2736 690
+ 407 400
= 2738 392
+ 423 418
= 2740 428
+ 55 418
+ 946 2742
= 2743 628
imp 2741 2744
imp 622 2745
+ 446 441
= 2747 8
+ 55 441
+ 954 2749
= 2750 455
imp 2748 2751
imp 622 2752
all 2753
+ 467 462
= 2755 8
+ 55 462
+ 965 2757
= 2758 230
imp 2756 2759
imp 641 2760
all 2761
all 2762
spec 2252 400 2253
spec 2763 54 2764
spec 2754 392 2765
spec 2746 96 2766
mp 622 2767 690
+ 695 694
= 2769 697
imp 693 2770
imp 622 2771
= 2769 455
imp 701 2773
imp 622 2774
all 2775
= 2769 230
imp 701 2777
imp 641 2778
all 2779
all 2780
+ 695 655
= 2782 230
imp 712 2783
imp 641 2784
all 2785
all 2786
all 2787
spec 671 54 684
spec 2788 54 2789
spec 2781 54 2790
spec 2776 391 2791
spec 2772 111 2792
mp 622 2793 690
mp 693 2794 734
mp 2739 2768 2795
mp 2700 2737 2796
mp 2661 2698 2797
mp 2613 2659 2798
= 316 2610
= 307 0
= 2605 2267
imp 2801 2802
imp 2265 2803
= 334 0
+ 54 334
= 2806 11
imp 2805 2807
imp 2271 2808
all 2809
spec 2281 316 2282
spec 2810 1709 2811
spec 2804 2610 2812
mp 1917 2813 2044
+ 51 2609
+ 2815 1473
+ 2609 1472
= 2817 2609
+ 2616 1477
= 2819 2616
+ 51 2616
+ 2821 1481
= 2822 2619
imp 2820 2823
imp 622 2824
+ 2626 1486
= 2826 8
+ 51 2626
+ 2828 1490
= 2829 455
imp 2827 2830
imp 622 2831
all 2832
+ 2637 1496
= 2834 8
+ 51 2637
+ 2836 1500
= 2837 230
imp 2835 2838
imp 641 2839
all 2840
all 2841
+ 461 483
+ 440 2843
+ 417 2844
+ 2845 96
= 2846 8
+ 51 2845
+ 2848 655
= 2849 230
imp 2847 2850
imp 641 2851
all 2852
all 2853
all 2854
spec 671 2609 684
spec 2855 1472 2856
spec 2842 54 2857
spec 2833 2609 2858
spec 2825 0 2859
mp 622 2860 690
+ 2608 1062
= 2862 2608
+ 2615 1072
= 2864 2615
+ 2664 1531
= 2866 2664
imp 2865 2867
imp 416 2868
+ 2625 1085
= 2870 8
+ 2671 1538
= 2872 455
imp 2871 2873
imp 416 2874
all 2875
+ 2636 1099
= 2877 8
+ 2679 1546
= 2879 230
imp 2878 2880
imp 460 2881
all 2882
all 2883
+ 2844 96
= 2885 8
+ 55 2844
+ 2887 490
= 2888 230
imp 2886 2889
imp 460 2890
all 2891
all 2892
all 2893
spec 506 2608 519
spec 2894 1062 2895
spec 2884 54 2896
spec 2876 2608 2897
spec 2869 8 2898
mp 416 2899 525
+ 2607 1061
= 2901 2607
+ 2614 1071
= 2903 2614
+ 2703 1182
= 2905 2703
imp 2904 2906
imp 416 2907
+ 2624 1084
= 2909 8
+ 2710 1189
= 2911 455
imp 2910 2912
imp 416 2913
all 2914
+ 2635 1098
= 2916 8
+ 2718 1197
= 2918 230
imp 2917 2919
imp 460 2920
all 2921
all 2922
+ 2843 96
= 2924 8
+ 55 2843
+ 2926 490
= 2927 230
imp 2925 2928
imp 460 2929
all 2930
all 2931
all 2932
spec 506 2607 519
spec 2933 1061 2934
spec 2923 54 2935
spec 2915 2607 2936
spec 2908 20 2937
mp 416 2938 525
+ 400 1060
= 2940 400
+ 418 1070
= 2942 418
+ 2742 1224
= 2944 2742
imp 2943 2945
imp 416 2946
+ 441 1083
= 2948 8
+ 2749 1231
= 2950 455
imp 2949 2951
imp 416 2952
all 2953
+ 462 1097
= 2955 8
+ 2757 1239
= 2957 230
imp 2956 2958
imp 460 2959
all 2960
all 2961
+ 55 483
+ 2963 490
= 2964 230
imp 653 2965
imp 460 2966
all 2967
all 2968
all 2969
spec 506 400 519
spec 2970 1060 2971
spec 2962 54 2972
spec 2954 400 2973
spec 2947 96 2974
mp 416 2975 525
+ 694 1262
= 2977 694
imp 416 2978
imp 416 2979
= 2977 455
imp 1651 2981
imp 416 2982
all 2983
= 2977 230
imp 1651 2985
imp 460 2986
all 2987
all 2988
spec 719 1 720
spec 2989 54 2990
spec 2984 54 2991
spec 2980 111 2992
mp 416 2993 525
mp 416 2994 525
mp 2941 2976 2995
mp 2902 2939 2996
mp 2863 2900 2997
mp 2818 2861 2998
= 315 2815
+ 405 2616
= 306 3001
+ 3001 0
= 307 3003
imp 88 3004
imp 3002 3005
= 333 8
= 334 11
imp 200 3008
imp 3007 3009
all 3010
= 359 8
+ 359 20
= 3013 11
imp 200 3014
imp 3012 3015
all 3016
all 3017
spec 207 315 255
spec 3018 0 3019
spec 3011 2815 3020
spec 3006 1473 3021
= 306 0
+ 388 408
+ 387 3024
+ 51 3025
+ 3026 1066
+ 3025 1065
= 3028 2609
+ 389 424
+ 388 3030
+ 3031 1074
= 3032 2616
+ 51 3031
+ 3034 1078
= 3035 2821
imp 3033 3036
imp 942 3037
+ 390 447
+ 389 3039
+ 3040 1087
= 3041 8
+ 51 3040
+ 3043 1091
= 3044 956
imp 3042 3045
imp 942 3046
all 3047
+ 417 468
+ 390 3049
+ 3050 1101
= 3051 8
+ 51 3050
+ 3053 1105
= 3054 230
imp 3052 3055
imp 961 3056
all 3057
all 3058
+ 461 1507
+ 440 3060
+ 417 3061
+ 3062 96
= 3063 8
+ 51 3062
+ 3065 490
= 3066 230
imp 3064 3067
imp 961 3068
all 3069
all 3070
all 3071
spec 989 3025 990
spec 3072 1065 3073
spec 3059 1 3074
spec 3048 2609 3075
spec 3038 0 3076
mp 942 3077 996
+ 3024 771
= 3079 2608
+ 3030 783
= 3081 2615
+ 55 3030
+ 3083 1138
= 3084 2664
imp 3082 3085
imp 416 3086
+ 3039 798
= 3088 8
+ 55 3039
+ 3090 1146
= 3091 455
imp 3089 3092
imp 416 3093
all 3094
+ 3049 814
= 3096 8
+ 55 3049
+ 3098 1155
= 3099 230
imp 3097 3100
imp 460 3101
all 3102
all 3103
+ 3061 96
= 3105 8
+ 55 3061
+ 3107 490
= 3108 230
imp 3106 3109
imp 460 3110
all 3111
all 3112
all 3113
spec 506 3024 519
spec 3114 771 3115
spec 3104 54 3116
spec 3095 2608 3117
spec 3087 8 3118
mp 416 3119 525
+ 408 770
= 3121 2607
+ 424 782
= 3123 2614
+ 55 424
+ 3125 898
= 3126 2703
imp 3124 3127
imp 416 3128
+ 447 797
= 3130 8
+ 55 447
+ 3132 906
= 3133 455
imp 3131 3134
imp 416 3135
all 3136
+ 468 813
= 3138 8
+ 55 468
+ 3140 915
= 3141 230
imp 3139 3142
imp 460 3143
all 3144
all 3145
+ 3060 96
= 3147 8
+ 55 3060
+ 3149 490
= 3150 230
imp 3148 3151
imp 460 3152
all 3153
all 3154
all 3155
spec 506 408 519
spec 3156 770 3157
spec 3146 54 3158
spec 3137 2607 3159
spec 3129 20 3160
mp 416 3161 525
+ 407 769
= 3163 400
+ 423 781
= 3165 418
+ 626 945
= 3167 2742
imp 3166 3168
imp 416 3169
+ 446 796
= 3171 8
+ 635 953
= 3173 455
imp 3172 3174
imp 416 3175
all 3176
+ 467 812
= 3178 8
+ 645 964
= 3180 230
imp 3179 3181
imp 460 3182
all 3183
all 3184
+ 55 1507
+ 3186 490
= 3187 230
imp 1632 3188
imp 460 3189
all 3190
all 3191
all 3192
spec 506 407 519
spec 3193 769 3194
spec 3185 54 3195
spec 3177 400 3196
spec 3170 96 3197
mp 416 3198 525
+ 695 998
= 3200 694
imp 416 3201
imp 622 3202
= 3200 455
imp 1651 3204
imp 622 3205
all 3206
= 3200 230
imp 1651 3208
imp 641 3209
all 3210
all 3211
spec 2788 1 2789
spec 3212 54 3213
spec 3207 54 3214
spec 3203 111 3215
mp 622 3216 690
mp 416 3217 525
mp 3164 3199 3218
mp 3122 3162 3219
mp 3080 3120 3220
mp 3029 3078 3221
= 314 3026
+ 405 3031
= 305 3224
+ 3224 0
= 306 3226
imp 1299 3227
imp 3225 3228
= 332 8
= 333 11
imp 1304 3231
imp 3230 3232
all 3233
= 357 8
+ 357 20
= 3236 11
imp 200 3237
imp 3235 3238
all 3239
all 3240
spec 207 314 255
spec 3241 111 3242
spec 3234 3026 3243
spec 3229 1066 3244
= 305 0
+ 387 409
+ 51 3247
+ 1706 3248
+ 1705 3247
= 3250 3025
+ 388 425
+ 1714 3252
= 3253 3031
+ 51 3252
+ 1719 3255
= 3256 3034
imp 3254 3257
imp 942 3258
+ 389 448
+ 1726 3260
= 3261 8
+ 51 3260
+ 1731 3263
= 3264 956
imp 3262 3265
imp 942 3266
all 3267
+ 390 469
+ 1739 3269
= 3270 8
+ 51 3269
+ 1744 3272
= 3273 230
imp 3271 3274
imp 961 3275
all 3276
all 3277
spec 1763 3247 1764
spec 3278 1 3279
spec 3268 3025 3280
spec 3259 0 3281
mp 942 3282 996
+ 1704 409
= 3284 3024
+ 1713 425
= 3286 3030
+ 55 425
+ 1774 3288
= 3289 3083
imp 3287 3290
imp 622 3291
+ 1725 448
= 3293 8
+ 55 448
+ 1782 3295
= 3296 455
imp 3294 3297
imp 622 3298
all 3299
+ 1738 469
= 3301 8
+ 55 469
+ 1791 3303
= 3304 230
imp 3302 3305
imp 641 3306
all 3307
all 3308
+ 1801 655
= 3310 230
imp 1800 3311
imp 641 3312
all 3313
all 3314
all 3315
spec 671 1704 684
spec 3316 409 3317
spec 3309 54 3318
spec 3300 3024 3319
spec 3292 8 3320
mp 622 3321 690
+ 1061 408
= 3323 408
+ 1071 424
= 3325 424
+ 1819 578
= 3327 3125
imp 3326 3328
imp 416 3329
+ 1084 447
= 3331 8
+ 1827 587
= 3333 455
imp 3332 3334
imp 416 3335
all 3336
+ 1098 468
= 3338 8
+ 1836 596
= 3340 230
imp 3339 3341
imp 460 3342
all 3343
all 3344
spec 1851 408 1852
spec 3345 54 3346
spec 3337 408 3347
spec 3330 20 3348
mp 416 3349 525
+ 1224 626
= 3351 626
imp 1861 3352
imp 622 3353
+ 1231 635
= 3355 455
imp 1867 3356
imp 622 3357
all 3358
+ 1239 645
= 3360 230
imp 1874 3361
imp 641 3362
all 3363
all 3364
+ 1248 655
= 3366 230
imp 1247 3367
imp 641 3368
all 3369
all 3370
all 3371
spec 671 1060 684
spec 3372 407 3373
spec 3365 54 3374
spec 3359 407 3375
spec 3354 96 3376
mp 622 3377 690
mp 1859 3378 1912
mp 3324 3350 3379
mp 3285 3322 3380
mp 3251 3283 3381
= 263 3248
= 305 1922
imp 1043 3384
imp 1920 3385
= 331 0
= 332 11
imp 3387 3388
imp 1309 3389
all 3390
spec 1936 263 1937
spec 3391 1706 3392
spec 3386 3248 3393
mp 1918 3394 1989
+ 411 1064
+ 410 1063
= 3397 3247
+ 426 1073
= 3399 3252
+ 434 1077
= 3401 3255
imp 3400 3402
imp 942 3403
+ 449 1086
= 3405 8
+ 453 1090
= 3407 956
imp 3406 3408
imp 942 3409
all 3410
+ 470 1100
= 3412 8
+ 474 1104
= 3414 230
imp 3413 3415
imp 961 3416
all 3417
all 3418
+ 445 3060
+ 422 3420
+ 3421 96
= 3422 8
+ 51 3421
+ 3424 490
= 3425 230
imp 3423 3426
imp 961 3427
all 3428
all 3429
all 3430
spec 989 410 990
spec 3431 1063 3432
spec 3419 1 3433
spec 3411 3247 3434
spec 3404 0 3435
mp 942 3436 996
+ 409 1062
= 3438 409
+ 425 1072
= 3440 425
+ 532 1137
= 3442 3288
imp 3441 3443
imp 622 3444
+ 448 1085
= 3446 8
+ 541 1145
= 3448 455
imp 3447 3449
imp 622 3450
all 3451
+ 469 1099
= 3453 8
+ 550 1154
= 3455 230
imp 3454 3456
imp 641 3457
all 3458
all 3459
+ 3420 96
= 3461 8
+ 51 3420
+ 3463 655
= 3464 230
imp 3462 3465
imp 641 3466
all 3467
all 3468
all 3469
spec 671 409 684
spec 3470 1062 3471
spec 3460 54 3472
spec 3452 409 3473
spec 3445 8 3474
mp 622 3475 690
+ 408 1061
= 3477 408
+ 424 1071
= 3479 424
+ 578 1182
= 3481 578
imp 3480 3482
imp 942 3483
+ 447 1084
= 3485 8
+ 587 1189
= 3487 956
imp 3486 3488
imp 942 3489
all 3490
+ 468 1098
= 3492 8
+ 596 1197
= 3494 230
imp 3493 3495
imp 961 3496
all 3497
all 3498
+ 51 3060
+ 3500 490
= 3501 230
imp 3148 3502
imp 961 3503
all 3504
all 3505
all 3506
spec 989 408 990
spec 3507 1061 3508
spec 3499 1 3509
spec 3491 408 3510
spec 3484 20 3511
mp 942 3512 996
+ 626 1224
= 3514 626
imp 1611 3515
imp 416 3516
+ 635 1231
= 3518 455
imp 1617 3519
imp 416 3520
all 3521
+ 645 1239
= 3523 230
imp 1624 3524
imp 460 3525
all 3526
all 3527
spec 3193 1060 3194
spec 3528 54 3529
spec 3522 407 3530
spec 3517 96 3531
mp 416 3532 525
mp 1609 3533 1674
mp 3478 3513 3534
mp 3439 3476 3535
mp 3398 3437 3536
= 262 411
+ 405 426
= 256 3539
+ 3539 0
= 304 3541
imp 200 3542
imp 3540 3543
= 96 0
= 331 11
imp 3545 3546
imp 1692 3547
all 3548
= 355 8
+ 355 20
= 3551 11
imp 200 3552
imp 3550 3553
all 3554
all 3555
spec 207 262 255
spec 3556 8 3557
spec 3549 411 3558
spec 3544 1064 3559
= 256 0
+ 2091 1709
+ 2090 1708
= 3563 410
+ 2097 1716
= 3565 426
+ 2100 1720
= 3567 434
imp 3566 3568
imp 942 3569
+ 2107 1728
= 3571 8
+ 2110 1732
= 3573 956
imp 3572 3574
imp 942 3575
all 3576
+ 2118 1741
= 3578 8
+ 2121 1745
= 3580 230
imp 3579 3581
imp 961 3582
all 3583
all 3584
+ 461 1113
+ 445 3586
+ 422 3587
+ 3588 96
= 3589 8
+ 51 3588
+ 3591 490
= 3592 230
imp 3590 3593
imp 961 3594
all 3595
all 3596
all 3597
spec 989 2090 990
spec 3598 1708 3599
spec 3585 1 3600
spec 3577 410 3601
spec 3570 0 3602
mp 942 3603 996
+ 2089 1707
= 3605 409
+ 2096 1715
= 3607 425
+ 2150 1775
= 3609 532
imp 3608 3610
imp 942 3611
+ 2106 1727
= 3613 8
+ 2157 1783
= 3615 956
imp 3614 3616
imp 942 3617
all 3618
+ 2117 1740
= 3620 8
+ 2165 1792
= 3622 230
imp 3621 3623
imp 961 3624
all 3625
all 3626
+ 3587 96
= 3628 8
+ 51 3587
+ 3630 490
= 3631 230
imp 3629 3632
imp 961 3633
all 3634
all 3635
all 3636
spec 989 2089 990
spec 3637 1707 3638
spec 3627 1 3639
spec 3619 409 3640
spec 3612 8 3641
mp 942 3642 996
+ 2088 774
= 3644 408
+ 2095 785
= 3646 424
+ 2192 1820
= 3648 578
imp 3647 3649
imp 942 3650
+ 2105 800
= 3652 8
+ 2199 1828
= 3654 956
imp 3653 3655
imp 942 3656
all 3657
+ 2116 816
= 3659 8
+ 2207 1837
= 3661 230
imp 3660 3662
imp 961 3663
all 3664
all 3665
+ 3586 96
= 3667 8
+ 51 3586
+ 3669 490
= 3670 230
imp 3668 3671
imp 961 3672
all 3673
all 3674
all 3675
spec 989 2088 990
spec 3676 774 3677
spec 3666 1 3678
spec 3658 408 3679
spec 3651 20 3680
mp 942 3681 996
+ 2228 946
= 3683 626
imp 1861 3684
imp 416 3685
+ 2233 954
= 3687 455
imp 1867 3688
imp 416 3689
all 3690
+ 2239 965
= 3692 230
imp 1874 3693
imp 460 3694
all 3695
all 3696
+ 55 1113
+ 3698 490
= 3699 230
imp 1247 3700
imp 460 3701
all 3702
all 3703
all 3704
spec 506 1060 519
spec 3705 407 3706
spec 3697 54 3707
spec 3691 407 3708
spec 3686 96 3709
mp 416 3710 525
mp 1859 3711 1912
mp 3645 3682 3712
mp 3606 3643 3713
mp 3564 3604 3714
= 111 2287
+ 2287 0
= 256 3717
imp 1921 3718
imp 3716 3719
= 330 11
imp 1921 3721
imp 1930 3722
all 3723
= 219 8
+ 219 20
= 3726 11
imp 200 3727
imp 3725 3728
all 3729
all 3730
spec 207 96 255
spec 3731 54 3732
spec 3724 2091 3733
spec 3720 1709 3734
mp 2263 3735 2349
mp 1917 3736 2044
subst 3561 3562 411 3715 3737
mp 3538 3560 3738
mp 1296 3739 1394
subst 1043 3396 3248 3537 3740
mp 3383 3395 3741
subst 3246 3249 3026 3382 3742
mp 3223 3245 3743
mp 1295 3744 1467
subst 3023 3027 2815 3222 3745
mp 3000 3022 3746
mp 1679 3747 2080
subst 2801 2816 2610 2999 3748
mp 2800 2814 3749
subst 2606 2611 396 2799 3750
spec 210 316 255
subst 2603 2604 396 3751 3752
mp 2578 2602 3753
= 1 1472
= 1 1992
imp 2581 3756
spec 216 1 1995
spec 3757 1472 3758
= 1 1062
= 1 213
imp 2581 3761
spec 2004 1 2005
spec 3762 1062 3763
= 1 1061
= 1 2001
imp 2581 3766
spec 2014 1 2015
spec 3767 1061 3768
= 1 1060
= 1 2011
imp 2581 3771
spec 2024 1 2025
spec 3772 1060 3773
= 1 1
= 1 2021
imp 2581 3776
spec 2034 1 2035
spec 3777 1 3778
refl 1
law 3780
mp 3775 3779 3781
mp 3770 3774 3782
mp 3765 3769 3783
mp 3760 3764 3784
mp 3755 3759 3785
mp 2577 3754 3786
subst 386 2360 396 2576 3787
subst 386 396 377 2358 3788
mp 383 384 3789
intro 3790
mp 329 381 3791
+ 319 0
= 3793 306
imp 3794 83
all 3795
imp 3796 83
+ 338 0
= 3798 333
imp 3799 83
all 3800
imp 3801 83
+ 333 8
= 344 3803
imp 3804 83
all 3805
imp 3806 83
imp 299 3807
imp 3802 3808
+ 756 0
= 3810 359
imp 3811 83
all 3812
imp 3813 83
+ 758 0
+ 359 8
= 3815 3816
imp 3817 83
all 3818
imp 3819 83
imp 92 3820
imp 3814 3821
all 3822
+ 220 481
+ 3824 356
+ 3825 0
= 3826 96
imp 3827 83
all 3828
imp 3829 83
+ 3825 20
+ 3831 0
= 3832 119
imp 3833 83
all 3834
imp 3835 83
imp 92 3836
imp 3830 3837
all 3838
all 3839
spec 128 375 255
spec 3840 315 3841
spec 3823 376 3842
spec 3809 0 3843
+ 263 0
= 3845 220
imp 3846 83
all 3847
imp 3848 83
+ 318 0
= 3850 305
imp 3851 83
all 3852
imp 3853 83
+ 337 0
= 3855 332
imp 3856 83
all 3857
imp 3858 83
+ 304 0
= 3860 8
imp 3861 83
all 3862
imp 3863 83
+ 332 8
= 3798 3865
imp 3866 83
all 3867
imp 3868 83
imp 3864 3869
imp 3859 3870
+ 755 0
= 3872 357
imp 3873 83
all 3874
imp 3875 83
+ 1049 0
+ 357 8
= 3877 3878
imp 3879 83
all 3880
imp 3881 83
imp 92 3882
imp 3876 3883
all 3884
+ 3824 0
= 3886 96
imp 3887 83
all 3888
imp 3889 83
+ 3824 20
+ 3891 0
= 3892 119
imp 3893 83
all 3894
imp 3895 83
imp 92 3896
imp 3890 3897
all 3898
all 3899
spec 128 374 255
spec 3900 314 3901
spec 3885 279 3902
spec 3871 111 3903
= 266 304
imp 3905 83
all 3906
imp 3907 83
= 97 111
imp 3909 83
all 3910
imp 3911 83
+ 219 0
= 3913 8
imp 3914 83
all 3915
imp 3916 83
+ 111 8
= 3855 3918
imp 3919 83
all 3920
imp 3921 83
imp 3917 3922
imp 3912 3923
= 112 220
imp 3925 83
all 3926
imp 3927 83
+ 220 8
= 118 3929
imp 3930 83
all 3931
imp 3932 83
imp 92 3933
imp 3928 3934
all 3935
= 266 96
imp 3937 83
all 3938
imp 3939 83
+ 1931 0
= 3941 119
imp 3942 83
all 3943
imp 3944 83
imp 92 3945
imp 3940 3946
all 3947
all 3948
spec 128 8 255
spec 3949 20 3950
spec 3936 111 3951
spec 3924 263 3952
mp 174 3953 255
= 111 263
imp 1299 3917
spec 94 111 255
spec 3956 263 3957
= 0 304
refl 263
law 3960
subst 3959 263 111 255 3961
mp 3955 3958 3962
mp 3908 3954 3963
mp 3854 3904 3964
imp 1037 3864
spec 94 279 255
spec 3966 111 3967
mp 280 3968 255
mp 3849 3965 3969
mp 3797 3844 3970
mp 292 3971 255
mp 325 3792 3972
mp 313 317 3973
intro 3974
mp 293 303 3975
intro 3976
= 295 262
imp 3978 83
all 3979
imp 3980 83
imp 3981 83
s 219
+ 3983 0
= 3984 8
imp 3985 83
all 3986
imp 3987 83
imp 3988 83
= 11 219
imp 3990 83
all 3991
imp 3992 83
imp 3989 3993
spec 197 111 255
spec 3994 278 3995
+ 220 262
s 3997
+ 3998 0
= 3999 3997
imp 4000 83
all 4001
imp 4002 83
+ 111 278
spec 143 4004 255
+ 376 294
+ 4006 0
= 4007 3997
imp 4008 83
all 4009
imp 4010 83
= 3999 4006
imp 4012 83
all 4013
imp 4014 83
+ 219 256
s 4016
+ 4017 0
+ 287 3983
= 4018 4019
imp 4020 83
all 4021
imp 4022 83
+ 4019 0
= 4024 8
imp 4025 83
all 4026
imp 4027 83
= 4018 8
imp 4029 83
all 4030
imp 4031 83
imp 4028 4032
imp 4023 4033
+ 358 330
s 4035
+ 4036 0
= 4037 20
imp 4038 83
all 4039
imp 4040 83
= 4037 8
imp 4042 83
all 4043
imp 4044 83
imp 92 4045
imp 4041 4046
all 4047
+ 130 287
s 4004
spec 109 4050 255
spec 4048 4049 4051
spec 4034 4004 4052
+ 4050 1
= 4054 4049
spec 4013 1 255
+ 3998 1
= 4057 0
+ 399 392
+ 388 4059
+ 405 4060
+ 51 4061
= 0 4006
= 4006 0
+ 212 401
+ 405 4065
+ 51 4066
+ 1471 4067
+ 776 4066
= 4069 4061
+ 399 419
+ 212 4071
+ 787 4072
+ 406 428
+ 389 4074
+ 212 4075
= 4073 4076
+ 51 4072
+ 1480 4078
+ 51 4076
= 4079 4080
imp 4077 4081
imp 942 4082
+ 406 442
+ 399 4084
+ 802 4085
= 4086 8
+ 51 4085
+ 1489 4088
= 4089 956
imp 4087 4090
imp 942 4091
all 4092
+ 422 463
+ 406 4094
+ 818 4095
= 4096 8
+ 51 4095
+ 1499 4098
= 4099 230
imp 4097 4100
imp 961 4101
all 4102
all 4103
+ 1513 490
= 4105 230
imp 1512 4106
imp 961 4107
all 4108
all 4109
all 4110
spec 989 776 990
spec 4111 4066 4112
spec 4104 1 4113
spec 4093 4061 4114
spec 4083 0 4115
mp 942 4116 996
+ 775 4065
= 4118 4060
+ 786 4071
= 4120 4075
+ 51 4071
+ 854 4122
+ 51 4075
= 4123 4124
imp 4121 4125
imp 942 4126
+ 801 4084
= 4128 8
+ 51 4084
+ 862 4130
= 4131 956
imp 4129 4132
imp 942 4133
all 4134
+ 817 4094
= 4136 8
+ 51 4094
+ 871 4138
= 4139 230
imp 4137 4140
imp 961 4141
all 4142
all 4143
spec 1562 4065 1563
spec 4144 1 4145
spec 4135 4060 4146
spec 4127 8 4147
mp 942 4148 996
+ 774 401
= 4150 4059
+ 785 419
= 4152 4074
+ 51 419
+ 899 4154
+ 55 4074
= 4155 4156
imp 4153 4157
imp 416 4158
+ 800 442
= 4160 8
+ 51 442
+ 907 4162
= 4163 455
imp 4161 4164
imp 416 4165
all 4166
+ 816 463
= 4168 8
+ 51 463
+ 916 4170
= 4171 230
imp 4169 4172
imp 460 4173
all 4174
all 4175
spec 1601 401 1602
spec 4176 54 4177
spec 4167 4059 4178
spec 4159 20 4179
mp 416 4180 525
+ 946 625
+ 51 428
= 4182 4183
imp 2741 4184
imp 942 4185
+ 954 634
= 4187 956
imp 2748 4188
imp 942 4189
all 4190
+ 965 644
= 4192 230
imp 2756 4193
imp 961 4194
all 4195
all 4196
spec 1640 400 1641
spec 4197 1 4198
spec 4191 392 4199
spec 4186 96 4200
mp 942 4201 996
mp 2739 4202 2795
mp 4151 4181 4203
mp 4119 4149 4204
mp 4070 4117 4205
= 287 4067
= 130 1471
= 376 1681
= 4006 1683
imp 750 4210
imp 4209 4211
= 287 8
= 3983 0
= 4019 11
imp 4214 4215
imp 4213 4216
all 4217
= 294 8
+ 294 20
= 4220 11
imp 200 4221
imp 4219 4222
all 4223
all 4224
spec 207 130 255
spec 4225 287 4226
spec 4218 1471 4227
spec 4212 4067 4228
= 376 0
= 711 0
+ 1709 1706
+ 1708 1705
= 4233 776
+ 1716 1714
= 4235 787
+ 1720 1719
= 4237 1480
imp 4236 4238
imp 942 4239
+ 1728 1726
= 4241 8
+ 1732 1731
= 4243 956
imp 4242 4244
imp 942 4245
all 4246
+ 1741 1739
= 4248 8
+ 1745 1744
= 4250 230
imp 4249 4251
imp 961 4252
all 4253
all 4254
spec 2139 1705 2140
spec 4255 1 4256
spec 4247 776 4257
spec 4240 0 4258
mp 942 4259 996
+ 1707 1704
= 4261 775
+ 1715 1713
= 4263 786
+ 1775 1774
= 4265 854
imp 4264 4266
imp 942 4267
+ 1727 1725
= 4269 8
+ 1783 1782
= 4271 956
imp 4270 4272
imp 942 4273
all 4274
+ 1740 1738
= 4276 8
+ 1792 1791
= 4278 230
imp 4277 4279
imp 961 4280
all 4281
all 4282
spec 2181 1704 2182
spec 4283 1 4284
spec 4275 775 4285
spec 4268 8 4286
mp 942 4287 996
+ 1820 1819
= 4289 899
imp 1572 4290
imp 622 4291
+ 1828 1827
= 4293 455
imp 1578 4294
imp 622 4295
all 4296
+ 1837 1836
= 4298 230
imp 1585 4299
imp 641 4300
all 4301
all 4302
spec 2731 1061 2732
spec 4303 54 4304
spec 4297 774 4305
spec 4292 20 4306
mp 622 4307 690
mp 1570 4308 1675
mp 4262 4288 4309
mp 4234 4260 4310
= 711 2267
imp 3545 4312
imp 2265 4313
= 2086 11
imp 2266 4315
imp 2271 4316
all 4317
spec 2281 20 2282
spec 4318 1709 4319
spec 4314 1706 4320
mp 1917 4321 2044
mp 1918 4322 1989
subst 4231 4232 1471 4311 4323
spec 210 20 255
subst 4230 2276 1471 4324 4325
mp 4208 4229 4326
= 507 0
+ 1709 1066
+ 1708 1065
= 4330 4066
+ 1716 1074
= 4332 4072
+ 1720 1078
= 4334 4078
imp 4333 4335
imp 942 4336
+ 1728 1087
= 4338 8
+ 1732 1091
= 4340 956
imp 4339 4341
imp 942 4342
all 4343
+ 1741 1101
= 4345 8
+ 1745 1105
= 4347 230
imp 4346 4348
imp 961 4349
all 4350
all 4351
spec 2139 1065 2140
spec 4352 1 4353
spec 4344 4066 4354
spec 4337 0 4355
mp 942 4356 996
+ 1707 771
= 4358 4065
+ 1715 783
= 4360 4071
+ 1775 1138
= 4362 4122
imp 4361 4363
imp 942 4364
+ 1727 798
= 4366 8
+ 1783 1146
= 4368 956
imp 4367 4369
imp 942 4370
all 4371
+ 1740 814
= 4373 8
+ 1792 1155
= 4375 230
imp 4374 4376
imp 961 4377
all 4378
all 4379
spec 2181 771 2182
spec 4380 1 4381
spec 4372 4065 4382
spec 4365 8 4383
mp 942 4384 996
+ 774 770
= 4386 401
+ 785 782
= 4388 419
+ 1820 898
= 4390 4154
imp 4389 4391
imp 942 4392
+ 800 797
= 4394 8
+ 1828 906
= 4396 956
imp 4395 4397
imp 942 4398
all 4399
+ 816 813
= 4401 8
+ 1837 915
= 4403 230
imp 4402 4404
imp 961 4405
all 4406
all 4407
spec 2221 770 2222
spec 4408 1 4409
spec 4400 401 4410
spec 4393 20 4411
mp 942 4412 996
+ 946 945
= 4414 625
imp 3166 4415
imp 942 4416
+ 954 953
= 4418 956
imp 3172 4419
imp 942 4420
all 4421
+ 965 964
= 4423 230
imp 3179 4424
imp 961 4425
all 4426
all 4427
spec 1640 769 1641
spec 4428 1 4429
spec 4422 400 4430
spec 4417 96 4431
mp 942 4432 996
mp 3164 4433 3218
mp 4387 4413 4434
mp 4359 4385 4435
mp 4331 4357 4436
= 507 2267
imp 1299 4438
imp 2265 4439
+ 54 219
= 4441 11
imp 1304 4442
imp 2271 4443
all 4444
spec 2281 111 2282
spec 4445 1709 4446
spec 4440 1066 4447
mp 1917 4448 2044
mp 1295 4449 1467
subst 4328 4329 4067 4437 4450
spec 210 111 255
subst 750 2086 4067 4451 4452
mp 4207 4327 4453
subst 4064 4068 4062 4206 4454
refl 4049
law 4456
subst 4063 4049 4062 4455 4457
+ 4062 2359
+ 4061 1472
= 4460 4061
+ 4076 1477
= 4462 4076
+ 4080 2365
= 4464 4080
imp 4463 4465
imp 942 4466
+ 422 2370
+ 390 4468
+ 399 4469
+ 4470 1486
= 4471 8
+ 51 4470
+ 4473 2377
= 4474 956
imp 4472 4475
imp 942 4476
all 4477
+ 445 2383
+ 417 4479
+ 406 4480
+ 4481 1496
= 4482 8
+ 51 4481
+ 4484 2390
= 4485 230
imp 4483 4486
imp 961 4487
all 4488
all 4489
+ 466 2397
+ 440 4491
+ 422 4492
+ 4493 96
= 4494 8
+ 51 4493
+ 4496 490
= 4497 230
imp 4495 4498
imp 961 4499
all 4500
all 4501
all 4502
spec 989 4061 990
spec 4503 1472 4504
spec 4490 1 4505
spec 4478 4061 4506
spec 4467 0 4507
mp 942 4508 996
+ 4060 1062
= 4510 4060
+ 4075 1072
= 4512 4075
+ 4124 1531
= 4514 4124
imp 4513 4515
imp 942 4516
+ 4469 1085
= 4518 8
+ 51 4469
+ 4520 1538
= 4521 956
imp 4519 4522
imp 942 4523
all 4524
+ 4480 1099
= 4526 8
+ 51 4480
+ 4528 1546
= 4529 230
imp 4527 4530
imp 961 4531
all 4532
all 4533
+ 4492 96
= 4535 8
+ 51 4492
+ 4537 490
= 4538 230
imp 4536 4539
imp 961 4540
all 4541
all 4542
all 4543
spec 989 4060 990
spec 4544 1062 4545
spec 4534 1 4546
spec 4525 4060 4547
spec 4517 8 4548
mp 942 4549 996
+ 4059 1061
= 4551 4059
+ 4074 1071
= 4553 4074
+ 4156 1182
= 4555 4156
imp 4554 4556
imp 416 4557
+ 4468 1084
= 4559 8
+ 55 4468
+ 4561 1189
= 4562 455
imp 4560 4563
imp 416 4564
all 4565
+ 4479 1098
= 4567 8
+ 55 4479
+ 4569 1197
= 4570 230
imp 4568 4571
imp 460 4572
all 4573
all 4574
+ 4491 96
= 4576 8
+ 55 4491
+ 4578 490
= 4579 230
imp 4577 4580
imp 460 4581
all 4582
all 4583
all 4584
spec 506 4059 519
spec 4585 1061 4586
spec 4575 54 4587
spec 4566 4059 4588
spec 4558 20 4589
mp 416 4590 525
+ 4183 1224
= 4592 4183
imp 2502 4593
imp 942 4594
+ 51 2370
+ 4596 1231
= 4597 956
imp 2508 4598
imp 942 4599
all 4600
+ 51 2383
+ 4602 1239
= 4603 230
imp 2516 4604
imp 961 4605
all 4606
all 4607
+ 51 2397
+ 4609 490
= 4610 230
imp 2525 4611
imp 961 4612
all 4613
all 4614
all 4615
spec 989 392 990
spec 4616 1060 4617
spec 4608 1 4618
spec 4601 392 4619
spec 4595 96 4620
mp 942 4621 996
mp 2500 4622 2572
mp 4552 4591 4623
mp 4511 4550 4624
mp 4461 4509 4625
= 4050 4062
+ 405 4076
= 3998 4628
+ 4628 0
= 4057 4630
imp 2581 4631
imp 4629 4632
= 4017 8
+ 4017 1
= 4635 11
imp 2581 4636
imp 4634 4637
all 4638
= 4036 8
+ 4036 20
= 4641 11
imp 200 4642
imp 4640 4643
all 4644
all 4645
spec 207 4050 255
spec 4646 1 4647
spec 4639 4062 4648
spec 4633 2359 4649
= 3998 0
+ 54 4004
+ 54 3997
= 4653 0
+ 405 402
+ 51 4655
+ 1709 4656
+ 1708 4655
= 4658 4061
+ 212 420
+ 1716 4660
= 4661 4076
+ 51 4660
+ 1720 4663
= 4664 4080
imp 4662 4665
imp 942 4666
+ 399 443
+ 1728 4668
= 4669 8
+ 51 4668
+ 1732 4671
= 4672 956
imp 4670 4673
imp 942 4674
all 4675
+ 406 464
+ 1741 4677
= 4678 8
+ 51 4677
+ 1745 4680
= 4681 230
imp 4679 4682
imp 961 4683
all 4684
all 4685
spec 2139 4655 2140
spec 4686 1 4687
spec 4676 4061 4688
spec 4667 0 4689
mp 942 4690 996
+ 1707 402
= 4692 4060
+ 1715 420
= 4694 4075
+ 51 420
+ 1775 4696
= 4697 4124
imp 4695 4698
imp 942 4699
+ 1727 443
= 4701 8
+ 51 443
+ 1783 4703
= 4704 956
imp 4702 4705
imp 942 4706
all 4707
+ 1740 464
= 4709 8
+ 51 464
+ 1792 4711
= 4712 230
imp 4710 4713
imp 961 4714
all 4715
all 4716
spec 2181 402 2182
spec 4717 1 4718
spec 4708 4060 4719
spec 4700 8 4720
mp 942 4721 996
+ 1820 577
= 4723 4156
imp 4153 4724
imp 622 4725
+ 1828 586
= 4727 455
imp 4161 4728
imp 622 4729
all 4730
+ 1837 595
= 4732 230
imp 4169 4733
imp 641 4734
all 4735
all 4736
spec 2731 401 2732
spec 4737 54 4738
spec 4731 4059 4739
spec 4726 20 4740
mp 622 4741 690
mp 4151 4742 4203
mp 4693 4722 4743
mp 4659 4691 4744
= 4004 4656
= 3997 0
= 4653 2267
imp 4747 4748
imp 2265 4749
= 4016 0
+ 54 4016
= 4752 11
imp 4751 4753
imp 2271 4754
all 4755
spec 2281 4004 2282
spec 4756 1709 4757
spec 4750 4656 4758
mp 1917 4759 2044
+ 1066 1471
+ 1065 776
= 4762 4655
+ 1074 787
= 4764 4660
+ 1078 1480
= 4766 4663
imp 4765 4767
imp 942 4768
+ 1087 802
= 4770 8
+ 1091 1489
= 4772 956
imp 4771 4773
imp 942 4774
all 4775
+ 1101 818
= 4777 8
+ 1105 1499
= 4779 230
imp 4778 4780
imp 961 4781
all 4782
all 4783
+ 422 831
+ 4785 96
= 4786 8
+ 51 4785
+ 4788 490
= 4789 230
imp 4787 4790
imp 961 4791
all 4792
all 4793
all 4794
spec 989 1065 990
spec 4795 776 4796
spec 4784 1 4797
spec 4776 4655 4798
spec 4769 0 4799
mp 942 4800 996
+ 1138 854
= 4802 4696
imp 852 4803
imp 942 4804
+ 1146 862
= 4806 956
imp 860 4807
imp 942 4808
all 4809
+ 1155 871
= 4811 230
imp 869 4812
imp 961 4813
all 4814
all 4815
+ 51 831
+ 4817 490
= 4818 230
imp 879 4819
imp 961 4820
all 4821
all 4822
all 4823
spec 989 771 990
spec 4824 775 4825
spec 4816 1 4826
spec 4810 402 4827
spec 4805 8 4828
mp 942 4829 996
mp 850 4830 1030
mp 4763 4801 4831
= 220 1396
+ 1396 0
= 3997 4834
imp 1703 4835
imp 4833 4836
= 4016 11
imp 3561 4838
imp 3725 4839
all 4840
= 358 8
+ 358 20
= 4843 11
imp 200 4844
imp 4842 4845
all 4846
all 4847
spec 207 111 255
spec 4848 278 4849
spec 4841 1066 4850
spec 4837 1471 4851
mp 1295 4852 1467
mp 1680 4853 2046
subst 4747 4761 4656 4832 4854
mp 4746 4760 4855
subst 4654 4657 4062 4745 4856
spec 210 4004 255
subst 4651 4652 4062 4857 4858
mp 4627 4650 4859
mp 2577 4860 3786
subst 4058 4459 4062 4626 4861
subst 4058 4062 4049 4458 4862
mp 4055 4056 4863
intro 4864
mp 4015 4053 4865
+ 376 0
= 4867 220
imp 4868 83
all 4869
imp 4870 83
= 288 219
imp 4872 83
all 4873
imp 4874 83
+ 219 8
= 4024 4876
imp 4877 83
all 4878
imp 4879 83
imp 3988 4880
imp 4875 4881
= 295 358
imp 4883 83
all 4884
imp 4885 83
+ 4220 0
+ 358 8
= 4887 4888
imp 4889 83
all 4890
imp 4891 83
imp 92 4892
imp 4886 4893
all 4894
= 3984 96
imp 4896 83
all 4897
imp 4898 83
+ 3983 20
+ 4900 0
= 4901 119
imp 4902 83
all 4903
imp 4904 83
imp 92 4905
imp 4899 4906
all 4907
all 4908
spec 128 130 255
spec 4909 111 4910
spec 4895 287 4911
spec 4882 278 4912
mp 4871 4913 255
mp 3981 4914 255
mp 4011 4866 4915
mp 4003 4005 4916
intro 4917
mp 3982 3996 4918
mp 277 255 4919
mp 280 3977 4920
intro 4921
= 295 256
imp 4923 83
all 4924
imp 4925 83
imp 4926 83
spec 3994 262 3995
+ 220 256
s 4929
+ 4930 0
= 4931 4929
imp 4932 83
all 4933
imp 4934 83
+ 111 262
spec 143 4936 255
+ 287 294
+ 4938 0
= 4939 4929
imp 4940 83
all 4941
imp 4942 83
= 4931 4938
imp 4944 83
all 4945
imp 4946 83
+ 219 330
s 4948
+ 4949 0
+ 294 3983
= 4950 4951
imp 4952 83
all 4953
imp 4954 83
+ 4951 0
= 4956 8
imp 4957 83
all 4958
imp 4959 83
= 4950 8
imp 4961 83
all 4962
imp 4963 83
imp 4960 4964
imp 4955 4965
+ 358 355
s 4967
+ 4968 0
= 4969 20
imp 4970 83
all 4971
imp 4972 83
= 4969 8
imp 4974 83
all 4975
imp 4976 83
imp 92 4977
imp 4973 4978
all 4979
+ 376 287
s 4936
spec 109 4982 255
spec 4980 4981 4983
spec 4966 4936 4984
+ 4982 1
= 4986 4981
spec 4945 1 255
+ 4930 1
= 4989 0
+ 212 393
+ 405 4991
+ 51 4992
= 0 4938
= 4938 0
+ 411 4067
+ 410 4066
= 4997 4992
+ 426 4072
+ 399 429
+ 212 5000
= 4999 5001
+ 434 4078
+ 51 5001
= 5003 5004
imp 5002 5005
imp 942 5006
+ 449 4085
= 5008 8
+ 453 4088
= 5010 956
imp 5009 5011
imp 942 5012
all 5013
+ 470 4095
= 5015 8
+ 474 4098
= 5017 230
imp 5016 5018
imp 961 5019
all 5020
all 5021
spec 3431 4066 3432
spec 5022 1 5023
spec 5014 4992 5024
spec 5007 0 5025
mp 942 5026 996
+ 409 4065
= 5028 4991
+ 425 4071
= 5030 5000
+ 532 4122
+ 51 5000
= 5032 5033
imp 5031 5034
imp 942 5035
+ 448 4084
= 5037 8
+ 541 4130
= 5039 956
imp 5038 5040
imp 942 5041
all 5042
+ 469 4094
= 5044 8
+ 550 4138
= 5046 230
imp 5045 5047
imp 961 5048
all 5049
all 5050
+ 3463 490
= 5052 230
imp 3462 5053
imp 961 5054
all 5055
all 5056
all 5057
spec 989 409 990
spec 5058 4065 5059
spec 5051 1 5060
spec 5043 4991 5061
spec 5036 8 5062
mp 942 5063 996
+ 408 401
= 5065 393
+ 424 419
= 5067 429
+ 578 4154
+ 51 429
= 5069 5070
imp 5068 5071
imp 942 5072
+ 447 442
= 5074 8
+ 587 4162
= 5076 956
imp 5075 5077
imp 942 5078
all 5079
+ 468 463
= 5081 8
+ 596 4170
= 5083 230
imp 5082 5084
imp 961 5085
all 5086
all 5087
spec 3507 401 3508
spec 5088 1 5089
spec 5080 393 5090
spec 5073 20 5091
mp 942 5092 996
+ 626 625
= 5094 628
imp 2741 5095
imp 416 5096
+ 635 634
= 5098 455
imp 2748 5099
imp 416 5100
all 5101
+ 645 644
= 5103 230
imp 2756 5104
imp 460 5105
all 5106
all 5107
spec 3193 400 3194
spec 5108 54 5109
spec 5102 392 5110
spec 5097 96 5111
mp 416 5112 525
mp 2739 5113 2795
mp 5066 5093 5114
mp 5029 5064 5115
mp 4998 5027 5116
= 287 3539
= 4938 3541
imp 750 5119
imp 5118 5120
= 4951 11
imp 4214 5122
imp 4219 5123
all 5124
= 3983 8
= 4900 11
imp 200 5127
imp 5126 5128
all 5129
all 5130
spec 207 376 255
spec 5131 287 5132
spec 5125 411 5133
spec 5121 4067 5134
mp 740 5135 2353
mp 4207 5136 4453
subst 4995 4996 4993 5117 5137
refl 4981
law 5139
subst 4994 4981 4993 5138 5140
+ 4993 2359
+ 4992 1472
= 5143 4992
+ 5001 1477
= 5145 5001
+ 5004 2365
= 5147 5004
imp 5146 5148
imp 942 5149
+ 406 2371
+ 399 5151
+ 5152 1486
= 5153 8
+ 51 5152
+ 5155 2377
= 5156 956
imp 5154 5157
imp 942 5158
all 5159
+ 422 2384
+ 406 5161
+ 5162 1496
= 5163 8
+ 51 5162
+ 5165 2390
= 5166 230
imp 5164 5167
imp 961 5168
all 5169
all 5170
+ 445 2398
+ 422 5172
+ 5173 96
= 5174 8
+ 51 5173
+ 5176 490
= 5177 230
imp 5175 5178
imp 961 5179
all 5180
all 5181
all 5182
spec 989 4992 990
spec 5183 1472 5184
spec 5171 1 5185
spec 5160 4992 5186
spec 5150 0 5187
mp 942 5188 996
+ 4991 1062
= 5190 4991
+ 5000 1072
= 5192 5000
+ 5033 1531
= 5194 5033
imp 5193 5195
imp 942 5196
+ 5151 1085
= 5198 8
+ 51 5151
+ 5200 1538
= 5201 956
imp 5199 5202
imp 942 5203
all 5204
+ 5161 1099
= 5206 8
+ 51 5161
+ 5208 1546
= 5209 230
imp 5207 5210
imp 961 5211
all 5212
all 5213
+ 5172 96
= 5215 8
+ 51 5172
+ 5217 490
= 5218 230
imp 5216 5219
imp 961 5220
all 5221
all 5222
all 5223
spec 989 4991 990
spec 5224 1062 5225
spec 5214 1 5226
spec 5205 4991 5227
spec 5197 8 5228
mp 942 5229 996
+ 5070 1182
= 5231 5070
imp 2461 5232
imp 942 5233
+ 51 2371
+ 5235 1189
= 5236 956
imp 2467 5237
imp 942 5238
all 5239
+ 51 2384
+ 5241 1197
= 5242 230
imp 2475 5243
imp 961 5244
all 5245
all 5246
+ 51 2398
+ 5248 490
= 5249 230
imp 2484 5250
imp 961 5251
all 5252
all 5253
all 5254
spec 989 393 990
spec 5255 1061 5256
spec 5247 1 5257
spec 5240 393 5258
spec 5234 20 5259
mp 942 5260 996
mp 2459 5261 2573
mp 5191 5230 5262
mp 5144 5189 5263
= 4982 4993
+ 405 5001
= 4930 5266
+ 5266 0
= 4989 5268
imp 2581 5269
imp 5267 5270
= 4949 8
+ 4949 1
= 5273 11
imp 2581 5274
imp 5272 5275
all 5276
= 4968 8
+ 4968 20
= 5279 11
imp 200 5280
imp 5278 5281
all 5282
all 5283
spec 207 4982 255
spec 5284 1 5285
spec 5277 4993 5286
spec 5271 2359 5287
= 4930 0
+ 54 4936
+ 54 4929
= 5291 0
+ 212 2607
+ 405 5293
+ 51 5294
+ 1709 5295
+ 1708 5294
= 5297 4992
+ 399 2614
+ 212 5299
+ 1716 5300
= 5301 5001
+ 51 5300
+ 1720 5303
= 5304 5004
imp 5302 5305
imp 942 5306
+ 406 2624
+ 399 5308
+ 1728 5309
= 5310 8
+ 51 5309
+ 1732 5312
= 5313 956
imp 5311 5314
imp 942 5315
all 5316
+ 422 2635
+ 406 5318
+ 1741 5319
= 5320 8
+ 51 5319
+ 1745 5322
= 5323 230
imp 5321 5324
imp 961 5325
all 5326
all 5327
spec 2139 5294 2140
spec 5328 1 5329
spec 5317 4992 5330
spec 5307 0 5331
mp 942 5332 996
+ 1707 5293
= 5334 4991
+ 1715 5299
= 5336 5000
+ 51 5299
+ 1775 5338
= 5339 5033
imp 5337 5340
imp 942 5341
+ 1727 5308
= 5343 8
+ 51 5308
+ 1783 5345
= 5346 956
imp 5344 5347
imp 942 5348
all 5349
+ 1740 5318
= 5351 8
+ 51 5318
+ 1792 5353
= 5354 230
imp 5352 5355
imp 961 5356
all 5357
all 5358
spec 2181 5293 2182
spec 5359 1 5360
spec 5350 4991 5361
spec 5342 8 5362
mp 942 5363 996
+ 51 2614
+ 1820 5365
= 5366 5070
imp 2702 5367
imp 942 5368
+ 51 2624
+ 1828 5370
= 5371 956
imp 2709 5372
imp 942 5373
all 5374
+ 51 2635
+ 1837 5376
= 5377 230
imp 2717 5378
imp 961 5379
all 5380
all 5381
spec 2221 2607 2222
spec 5382 1 5383
spec 5375 393 5384
spec 5369 20 5385
mp 942 5386 996
mp 2700 5387 2796
mp 5335 5364 5388
mp 5298 5333 5389
= 4936 5295
= 4929 0
= 5291 2267
imp 5392 5393
imp 2265 5394
= 4948 0
+ 54 4948
= 5397 11
imp 5396 5398
imp 2271 5399
all 5400
spec 2281 4936 2282
spec 5401 1709 5402
spec 5395 5295 5403
mp 1917 5404 2044
+ 1066 411
+ 1065 410
= 5407 5294
+ 1074 426
= 5409 5300
+ 1078 434
= 5411 5303
imp 5410 5412
imp 942 5413
+ 1087 449
= 5415 8
+ 1091 453
= 5417 956
imp 5416 5418
imp 942 5419
all 5420
+ 1101 470
= 5422 8
+ 1105 474
= 5424 230
imp 5423 5425
imp 961 5426
all 5427
all 5428
spec 4795 410 4796
spec 5429 1 5430
spec 5421 5294 5431
spec 5414 0 5432
mp 942 5433 996
+ 771 409
= 5435 5293
+ 783 425
= 5437 5299
+ 1138 532
= 5439 5338
imp 5438 5440
imp 942 5441
+ 798 448
= 5443 8
+ 1146 541
= 5445 956
imp 5444 5446
imp 942 5447
all 5448
+ 814 469
= 5450 8
+ 1155 550
= 5452 230
imp 5451 5453
imp 961 5454
all 5455
all 5456
spec 4824 409 4825
spec 5457 1 5458
spec 5449 5293 5459
spec 5442 8 5460
mp 942 5461 996
+ 770 408
= 5463 2607
+ 782 424
= 5465 2614
+ 898 578
= 5467 5365
imp 5466 5468
imp 942 5469
+ 797 447
= 5471 8
+ 906 587
= 5473 956
imp 5472 5474
imp 942 5475
all 5476
+ 813 468
= 5478 8
+ 915 596
= 5480 230
imp 5479 5481
imp 961 5482
all 5483
all 5484
+ 925 490
= 5486 230
imp 924 5487
imp 961 5488
all 5489
all 5490
all 5491
spec 989 770 990
spec 5492 408 5493
spec 5485 1 5494
spec 5477 2607 5495
spec 5470 20 5496
mp 942 5497 996
+ 945 626
= 5499 2742
imp 944 5500
imp 622 5501
+ 953 635
= 5503 455
imp 952 5504
imp 622 5505
all 5506
+ 964 645
= 5508 230
imp 963 5509
imp 641 5510
all 5511
all 5512
+ 974 655
= 5514 230
imp 973 5515
imp 641 5516
all 5517
all 5518
all 5519
spec 671 769 684
spec 5520 407 5521
spec 5513 54 5522
spec 5507 400 5523
spec 5502 96 5524
mp 622 5525 690
mp 940 5526 1028
mp 5464 5498 5527
mp 5436 5462 5528
mp 5408 5434 5529
= 4929 4834
imp 3561 5531
imp 4833 5532
= 330 0
= 4948 11
imp 5534 5535
imp 3725 5536
all 5537
spec 4848 262 4849
spec 5538 1066 5539
spec 5533 411 5540
mp 1295 5541 1467
mp 3538 5542 3738
subst 5392 5406 5295 5530 5543
mp 5391 5405 5544
subst 5292 5296 4993 5390 5545
spec 210 4936 255
subst 5289 5290 4993 5546 5547
mp 5265 5288 5548
mp 2577 5549 3786
subst 4990 5142 4993 5264 5550
subst 4990 4993 4981 5141 5551
mp 4987 4988 5552
intro 5553
mp 4947 4985 5554
= 288 220
imp 5556 83
all 5557
imp 5558 83
= 295 219
imp 5560 83
all 5561
imp 5562 83
= 4956 4876
imp 5564 83
all 5565
imp 5566 83
imp 3988 5567
imp 5563 5568
= 3984 358
imp 5570 83
all 5571
imp 5572 83
= 4901 4888
imp 5574 83
all 5575
imp 5576 83
imp 92 5577
imp 5573 5578
all 5579
s 358
+ 5581 0
= 5582 96
imp 5583 83
all 5584
imp 5585 83
+ 5581 20
+ 5587 0
= 5588 119
imp 5589 83
all 5590
imp 5591 83
imp 92 5592
imp 5586 5593
all 5594
all 5595
spec 128 376 255
spec 5596 111 5597
spec 5580 287 5598
spec 5569 262 5599
mp 5559 5600 255
mp 4926 5601 255
mp 4943 5555 5602
mp 4935 4937 5603
intro 5604
mp 4927 4928 5605
mp 261 255 5606
mp 264 4922 5607
intro 5608
imp 286 83
imp 281 5610
mp 286 255 255
intro 5612
intro 5613
mp 5611 255 5614
intro 5615
dne 5616
mp 286 5609 5617
intro 5618
mp 281 255 255
intro 5620
intro 5621
mp 5611 255 5622
intro 5623
dne 5624
mp 281 5619 5625
intro 5626
imp 272 83
imp 265 5628
mp 272 255 255
intro 5630
intro 5631
mp 5629 255 5632
intro 5633
dne 5634
mp 272 5627 5635
intro 5636
mp 265 255 255
intro 5638
intro 5639
mp 5629 255 5640
intro 5641
dne 5642
mp 265 5637 5643
intro 5644
mp 254 255 5645
= 4867 20
imp 5647 83
all 5648
imp 5649 83
imp 5650 83
imp 293 252
spec 197 20 255
spec 5652 8 5653
+ 111 220
+ 5655 263
+ 5656 20
s 5657
+ 5658 0
= 5659 5657
imp 5660 83
all 5661
imp 5662 83
+ 96 111
+ 5664 279
+ 5665 8
spec 143 5666 255
+ 8 304
+ 5668 220
+ 5669 376
+ 5670 0
= 5671 5657
imp 5672 83
all 5673
imp 5674 83
= 5659 5670
imp 5676 83
all 5677
imp 5678 83
+ 220 219
+ 5680 304
+ 5681 96
s 5682
+ 5683 0
+ 20 331
+ 5685 219
+ 5686 287
= 5684 5687
imp 5688 83
all 5689
imp 5690 83
+ 5687 0
= 5692 8
imp 5693 83
all 5694
imp 5695 83
= 5684 8
imp 5697 83
all 5698
imp 5699 83
imp 5696 5700
imp 5691 5701
+ 219 358
+ 5703 331
+ 5704 111
s 5705
+ 5706 0
= 5707 20
imp 5708 83
all 5709
imp 5710 83
= 5707 8
imp 5712 83
all 5713
imp 5714 83
imp 92 5715
imp 5711 5716
all 5717
+ 0 263
+ 5719 111
+ 5720 130
s 5666
spec 109 5722 255
spec 5718 5721 5723
spec 5702 5666 5724
+ 5722 1
= 5726 5721
spec 5677 1 255
+ 5658 1
= 5729 0
= 0 5670
= 5670 0
+ 387 5293
+ 55 5733
+ 5734 1471
+ 5733 776
= 5736 395
+ 388 5299
+ 5738 787
= 5739 431
+ 55 5738
+ 5741 1480
= 5742 436
imp 5740 5743
imp 416 5744
+ 389 5308
+ 5746 802
= 5747 8
+ 55 5746
+ 5749 1489
= 5750 455
imp 5748 5751
imp 416 5752
all 5753
+ 390 5318
+ 5755 818
= 5756 8
+ 55 5755
+ 5758 1499
= 5759 230
imp 5757 5760
imp 460 5761
all 5762
all 5763
+ 445 2843
+ 417 5765
+ 5766 96
= 5767 8
+ 55 5766
+ 5769 490
= 5770 230
imp 5768 5771
imp 460 5772
all 5773
all 5774
all 5775
spec 506 5733 519
spec 5776 776 5777
spec 5764 54 5778
spec 5754 395 5779
spec 5745 0 5780
mp 416 5781 525
+ 5293 775
= 5783 394
+ 5299 786
= 5785 430
+ 55 5299
+ 5787 854
= 5788 534
imp 5786 5789
imp 416 5790
+ 5308 801
= 5792 8
+ 55 5308
+ 5794 862
= 5795 455
imp 5793 5796
imp 416 5797
all 5798
+ 5318 817
= 5800 8
+ 55 5318
+ 5802 871
= 5803 230
imp 5801 5804
imp 460 5805
all 5806
all 5807
+ 5765 96
= 5809 8
+ 55 5765
+ 5811 490
= 5812 230
imp 5810 5813
imp 460 5814
all 5815
all 5816
all 5817
spec 506 5293 519
spec 5818 775 5819
spec 5808 54 5820
spec 5799 394 5821
spec 5791 8 5822
mp 416 5823 525
+ 2607 774
= 5825 393
+ 2614 785
= 5827 429
+ 5365 899
= 5829 580
imp 5828 5830
imp 622 5831
+ 2624 800
= 5833 8
+ 5370 907
= 5835 455
imp 5834 5836
imp 622 5837
all 5838
+ 2635 816
= 5840 8
+ 5376 916
= 5842 230
imp 5841 5843
imp 641 5844
all 5845
all 5846
+ 51 2843
+ 5848 655
= 5849 230
imp 2925 5850
imp 641 5851
all 5852
all 5853
all 5854
spec 671 2607 684
spec 5855 774 5856
spec 5847 54 5857
spec 5839 393 5858
spec 5832 20 5859
mp 622 5860 690
+ 2742 946
= 5862 628
imp 624 5863
imp 416 5864
+ 2749 954
= 5866 455
imp 633 5867
imp 416 5868
all 5869
+ 2757 965
= 5871 230
imp 643 5872
imp 460 5873
all 5874
all 5875
spec 2970 407 2971
spec 5876 54 5877
spec 5870 392 5878
spec 5865 96 5879
mp 416 5880 525
mp 620 5881 735
mp 5826 5861 5882
mp 5784 5824 5883
mp 5737 5782 5884
= 5720 5734
+ 387 5738
= 5669 5887
+ 5887 0
= 5670 5889
imp 4230 5890
imp 5888 5891
= 5686 8
= 5687 11
imp 744 5894
imp 5893 5895
all 5896
+ 96 356
+ 5898 358
= 5899 8
+ 5899 20
= 5901 11
imp 200 5902
imp 5900 5903
all 5904
all 5905
spec 207 5720 255
spec 5906 130 5907
spec 5897 5734 5908
spec 5892 1471 5909
= 5669 0
+ 55 3247
+ 5912 1066
+ 3247 1065
= 5914 5733
+ 3252 1074
= 5916 5738
+ 55 3252
+ 5918 1078
= 5919 5741
imp 5917 5920
imp 416 5921
+ 3260 1087
= 5923 8
+ 55 3260
+ 5925 1091
= 5926 455
imp 5924 5927
imp 416 5928
all 5929
+ 3269 1101
= 5931 8
+ 55 3269
+ 5933 1105
= 5934 230
imp 5932 5935
imp 460 5936
all 5937
all 5938
+ 417 3420
+ 5940 96
= 5941 8
+ 55 5940
+ 5943 490
= 5944 230
imp 5942 5945
imp 460 5946
all 5947
all 5948
all 5949
spec 506 3247 519
spec 5950 1065 5951
spec 5939 54 5952
spec 5930 5733 5953
spec 5922 0 5954
mp 416 5955 525
+ 409 771
= 5957 5293
+ 425 783
= 5959 5299
+ 3288 1138
= 5961 5787
imp 5960 5962
imp 416 5963
+ 448 798
= 5965 8
+ 3295 1146
= 5967 455
imp 5966 5968
imp 416 5969
all 5970
+ 469 814
= 5972 8
+ 3303 1155
= 5974 230
imp 5973 5975
imp 460 5976
all 5977
all 5978
+ 55 3420
+ 5980 490
= 5981 230
imp 3462 5982
imp 460 5983
all 5984
all 5985
all 5986
spec 506 409 519
spec 5987 771 5988
spec 5979 54 5989
spec 5971 5293 5990
spec 5964 8 5991
mp 416 5992 525
+ 578 898
= 5994 5365
imp 3124 5995
imp 942 5996
+ 587 906
= 5998 956
imp 3131 5999
imp 942 6000
all 6001
+ 596 915
= 6003 230
imp 3139 6004
imp 961 6005
all 6006
all 6007
spec 3507 770 3508
spec 6008 1 6009
spec 6002 2607 6010
spec 5997 20 6011
mp 942 6012 996
mp 3122 6013 3219
mp 5958 5993 6014
mp 5915 5956 6015
= 5719 5912
+ 387 3252
= 5668 6018
+ 6018 0
= 5669 6020
imp 1299 6021
imp 6019 6022
= 5685 8
= 5686 11
imp 1304 6025
imp 6024 6026
all 6027
= 5898 8
+ 5898 20
= 6030 11
imp 200 6031
imp 6029 6032
all 6033
all 6034
spec 207 5719 255
spec 6035 111 6036
spec 6028 5912 6037
spec 6023 1066 6038
= 5668 0
+ 1473 3248
+ 1472 3247
= 6042 3247
+ 1477 3252
= 6044 3252
+ 1481 3255
= 6046 5918
imp 6045 6047
imp 416 6048
+ 1486 3260
= 6050 8
+ 1490 3263
= 6052 455
imp 6051 6053
imp 416 6054
all 6055
+ 1496 3269
= 6057 8
+ 1500 3272
= 6059 230
imp 6058 6060
imp 460 6061
all 6062
all 6063
+ 422 1115
+ 6065 96
= 6066 8
+ 55 6065
+ 6068 490
= 6069 230
imp 6067 6070
imp 460 6071
all 6072
all 6073
all 6074
spec 506 1472 519
spec 6075 3247 6076
spec 6064 54 6077
spec 6056 3247 6078
spec 6049 0 6079
mp 416 6080 525
+ 1062 409
= 6082 409
+ 1072 425
= 6084 425
+ 1531 3288
= 6086 3288
imp 6085 6087
imp 622 6088
+ 1085 448
= 6090 8
+ 1538 3295
= 6092 455
imp 6091 6093
imp 622 6094
all 6095
+ 1099 469
= 6097 8
+ 1546 3303
= 6099 230
imp 6098 6100
imp 641 6101
all 6102
all 6103
+ 51 1115
+ 6105 655
= 6106 230
imp 1163 6107
imp 641 6108
all 6109
all 6110
all 6111
spec 671 1062 684
spec 6112 409 6113
spec 6104 54 6114
spec 6096 409 6115
spec 6089 8 6116
mp 622 6117 690
+ 1182 578
= 6119 578
imp 3326 6120
imp 942 6121
+ 1189 587
= 6123 956
imp 3332 6124
imp 942 6125
all 6126
+ 1197 596
= 6128 230
imp 3339 6129
imp 961 6130
all 6131
all 6132
spec 1213 408 1214
spec 6133 1 6134
spec 6127 408 6135
spec 6122 20 6136
mp 942 6137 996
mp 3324 6138 3379
mp 6083 6118 6139
mp 6043 6081 6140
= 8 2048
+ 2048 0
= 5668 6143
imp 1043 6144
imp 6142 6145
= 5685 11
imp 3387 6147
imp 40 6148
all 6149
spec 207 0 255
spec 206 263 6151
spec 6150 1473 6152
spec 6146 3248 6153
mp 1679 6154 2080
mp 3383 6155 3741
subst 6040 6041 5912 6141 6156
mp 6017 6039 6157
mp 1295 6158 1467
subst 5911 5913 5734 6016 6159
mp 5886 5910 6160
mp 4208 6161 4326
subst 5732 5735 396 5885 6162
refl 5721
law 6164
subst 5731 5721 396 6163 6165
= 5722 396
= 5658 2579
= 5729 2582
imp 2581 6169
imp 6168 6170
= 5683 8
+ 5683 1
= 6173 11
imp 2581 6174
imp 6172 6175
all 6176
= 5706 8
+ 5706 20
= 6179 11
imp 200 6180
imp 6178 6181
all 6182
all 6183
spec 207 5722 255
spec 6184 1 6185
spec 6177 396 6186
spec 6171 2359 6187
= 5658 0
+ 54 5666
+ 54 5657
= 6191 0
= 5666 2610
= 5657 0
= 6191 2267
imp 6194 6195
imp 2265 6196
= 5682 0
+ 54 5682
= 6199 11
imp 6198 6200
imp 2271 6201
all 6202
spec 2281 5666 2282
spec 6203 1709 6204
spec 6197 2610 6205
mp 1917 6206 2044
+ 405 2608
+ 55 6208
+ 6209 1064
+ 6208 1063
= 6211 2609
+ 212 2615
+ 6213 1073
= 6214 2616
+ 55 6213
+ 6216 1077
= 6217 2619
imp 6215 6218
imp 416 6219
+ 399 2625
+ 6221 1086
= 6222 8
+ 55 6221
+ 6224 1090
= 6225 455
imp 6223 6226
imp 416 6227
all 6228
+ 406 2636
+ 6230 1100
= 6231 8
+ 55 6230
+ 6233 1104
= 6234 230
imp 6232 6235
imp 460 6236
all 6237
all 6238
+ 422 2844
+ 6240 96
= 6241 8
+ 55 6240
+ 6243 490
= 6244 230
imp 6242 6245
imp 460 6246
all 6247
all 6248
all 6249
spec 506 6208 519
spec 6250 1063 6251
spec 6239 54 6252
spec 6229 2609 6253
spec 6220 0 6254
mp 416 6255 525
+ 51 2615
+ 6257 1137
= 6258 2664
imp 2865 6259
imp 622 6260
+ 51 2625
+ 6262 1145
= 6263 455
imp 2871 6264
imp 622 6265
all 6266
+ 51 2636
+ 6268 1154
= 6269 230
imp 2878 6270
imp 641 6271
all 6272
all 6273
+ 51 2844
+ 6275 655
= 6276 230
imp 2886 6277
imp 641 6278
all 6279
all 6280
all 6281
spec 671 2608 684
spec 6282 1062 6283
spec 6274 54 6284
spec 6267 2608 6285
spec 6261 8 6286
mp 622 6287 690
mp 2863 6288 2997
mp 6212 6256 6289
= 5665 6209
+ 387 6213
= 5656 6292
+ 6292 0
= 5657 6294
imp 200 6295
imp 6293 6296
= 5681 8
= 5682 11
imp 3545 6299
imp 6298 6300
all 6301
= 5704 8
+ 5704 20
= 6304 11
imp 200 6305
imp 6303 6306
all 6307
all 6308
spec 207 5665 255
spec 6309 8 6310
spec 6302 6209 6311
spec 6297 1064 6312
= 5656 0
+ 389 769
+ 212 6315
+ 405 6316
+ 51 6317
+ 6318 777
+ 6317 776
= 6320 6208
+ 390 781
+ 399 6322
+ 212 6323
+ 6324 787
= 6325 6213
+ 51 6324
+ 6327 791
= 6328 6216
imp 6326 6329
imp 622 6330
+ 417 796
+ 406 6332
+ 399 6333
+ 6334 802
= 6335 8
+ 51 6334
+ 6337 806
= 6338 455
imp 6336 6339
imp 622 6340
all 6341
+ 440 812
+ 422 6343
+ 406 6344
+ 6345 818
= 6346 8
+ 51 6345
+ 6348 822
= 6349 230
imp 6347 6350
imp 641 6351
all 6352
all 6353
+ 461 829
+ 445 6355
+ 422 6356
+ 6357 96
= 6358 8
+ 51 6357
+ 6360 655
= 6361 230
imp 6359 6362
imp 641 6363
all 6364
all 6365
all 6366
spec 671 6317 684
spec 6367 776 6368
spec 6354 54 6369
spec 6342 6208 6370
spec 6331 0 6371
mp 622 6372 690
+ 6316 775
= 6374 2608
+ 6323 786
= 6376 2615
+ 51 6323
+ 6378 854
= 6379 6257
imp 6377 6380
imp 942 6381
+ 6333 801
= 6383 8
+ 51 6333
+ 6385 862
= 6386 956
imp 6384 6387
imp 942 6388
all 6389
+ 6344 817
= 6391 8
+ 51 6344
+ 6393 871
= 6394 230
imp 6392 6395
imp 961 6396
all 6397
all 6398
+ 6356 96
= 6400 8
+ 51 6356
+ 6402 490
= 6403 230
imp 6401 6404
imp 961 6405
all 6406
all 6407
all 6408
spec 989 6316 990
spec 6409 775 6410
spec 6399 1 6411
spec 6390 2608 6412
spec 6382 8 6413
mp 942 6414 996
+ 6315 774
= 6416 2607
+ 6322 785
= 6418 2614
+ 51 6322
+ 6420 899
= 6421 2703
imp 6419 6422
imp 622 6423
+ 6332 800
= 6425 8
+ 51 6332
+ 6427 907
= 6428 455
imp 6426 6429
imp 622 6430
all 6431
+ 6343 816
= 6433 8
+ 51 6343
+ 6435 916
= 6436 230
imp 6434 6437
imp 641 6438
all 6439
all 6440
+ 6355 96
= 6442 8
+ 51 6355
+ 6444 655
= 6445 230
imp 6443 6446
imp 641 6447
all 6448
all 6449
all 6450
spec 671 6315 684
spec 6451 774 6452
spec 6441 54 6453
spec 6432 2607 6454
spec 6424 20 6455
mp 622 6456 690
+ 55 781
+ 6458 946
= 6459 2742
imp 944 6460
imp 416 6461
+ 55 796
+ 6463 954
= 6464 455
imp 952 6465
imp 416 6466
all 6467
+ 55 812
+ 6469 965
= 6470 230
imp 963 6471
imp 460 6472
all 6473
all 6474
+ 55 829
+ 6476 490
= 6477 230
imp 973 6478
imp 460 6479
all 6480
all 6481
all 6482
spec 506 769 519
spec 6483 407 6484
spec 6475 54 6485
spec 6468 400 6486
spec 6462 96 6487
mp 416 6488 525
mp 940 6489 1028
mp 6417 6457 6490
mp 6375 6415 6491
mp 6321 6373 6492
= 5664 6318
+ 405 6324
= 5655 6495
+ 6495 0
= 5656 6497
imp 1037 6498
imp 6496 6499
= 5680 8
= 5681 11
imp 1043 6502
imp 6501 6503
all 6504
= 5703 8
+ 5703 20
= 6507 11
imp 200 6508
imp 6506 6509
all 6510
all 6511
spec 207 5664 255
spec 6512 279 6513
spec 6505 6318 6514
spec 6500 777 6515
= 5655 0
+ 2091 1066
+ 2090 1065
= 6519 6317
+ 2097 1074
= 6521 6324
+ 2100 1078
= 6523 6327
imp 6522 6524
imp 942 6525
+ 2107 1087
= 6527 8
+ 2110 1091
= 6529 956
imp 6528 6530
imp 942 6531
all 6532
+ 2118 1101
= 6534 8
+ 2121 1105
= 6536 230
imp 6535 6537
imp 961 6538
all 6539
all 6540
spec 3598 1065 3599
spec 6541 1 6542
spec 6533 6317 6543
spec 6526 0 6544
mp 942 6545 996
+ 2089 771
= 6547 6316
+ 2096 783
= 6549 6323
+ 2150 1138
= 6551 6378
imp 6550 6552
imp 942 6553
+ 2106 798
= 6555 8
+ 2157 1146
= 6557 956
imp 6556 6558
imp 942 6559
all 6560
+ 2117 814
= 6562 8
+ 2165 1155
= 6564 230
imp 6563 6565
imp 961 6566
all 6567
all 6568
spec 3637 771 3638
spec 6569 1 6570
spec 6561 6316 6571
spec 6554 8 6572
mp 942 6573 996
+ 2088 770
= 6575 6315
+ 2095 782
= 6577 6322
+ 2192 898
= 6579 6420
imp 6578 6580
imp 942 6581
+ 2105 797
= 6583 8
+ 2199 906
= 6585 956
imp 6584 6586
imp 942 6587
all 6588
+ 2116 813
= 6590 8
+ 2207 915
= 6592 230
imp 6591 6593
imp 961 6594
all 6595
all 6596
spec 3676 770 3677
spec 6597 1 6598
spec 6589 6315 6599
spec 6582 20 6600
mp 942 6601 996
+ 2228 945
= 6603 6458
imp 1223 6604
imp 416 6605
+ 2233 953
= 6607 455
imp 1230 6608
imp 416 6609
all 6610
+ 2239 964
= 6612 230
imp 1238 6613
imp 460 6614
all 6615
all 6616
spec 3705 769 3706
spec 6617 54 6618
spec 6611 769 6619
spec 6606 96 6620
mp 416 6621 525
mp 1221 6622 1290
mp 6576 6602 6623
mp 6548 6574 6624
mp 6520 6546 6625
= 5655 3717
imp 1299 6627
imp 3716 6628
= 5680 11
imp 1304 6630
imp 1930 6631
all 6632
spec 3731 111 3732
spec 6633 2091 6634
spec 6629 1066 6635
mp 2263 6636 2349
mp 1295 6637 1467
subst 6517 6518 6318 6626 6638
mp 6494 6516 6639
mp 1033 6640 2082
subst 6314 6319 6209 6493 6641
mp 6291 6313 6642
mp 1296 6643 1394
subst 6194 6210 2610 6290 6644
mp 6193 6207 6645
subst 6192 2611 396 2799 6646
spec 210 5666 255
subst 6189 6190 396 6647 6648
mp 6167 6188 6649
mp 2577 6650 3786
subst 5730 2360 396 2576 6651
subst 5730 396 5721 6166 6652
mp 5727 5728 6653
intro 6654
mp 5679 5725 6655
+ 5669 0
= 6657 5656
imp 6658 83
all 6659
imp 6660 83
+ 5686 0
= 6662 5681
imp 6663 83
all 6664
imp 6665 83
+ 5681 8
= 5692 6667
imp 6668 83
all 6669
imp 6670 83
imp 292 6671
imp 6666 6672
+ 5899 0
= 6674 5704
imp 6675 83
all 6676
imp 6677 83
+ 5901 0
+ 5704 8
= 6679 6680
imp 6681 83
all 6682
imp 6683 83
imp 92 6684
imp 6678 6685
all 6686
+ 358 54
+ 6688 220
+ 111 6689
+ 6690 481
+ 6691 0
= 6692 96
imp 6693 83
all 6694
imp 6695 83
+ 6691 20
+ 6697 0
= 6698 119
imp 6699 83
all 6700
imp 6701 83
imp 92 6702
imp 6696 6703
all 6704
all 6705
spec 128 5720 255
spec 6706 5665 6707
spec 6687 130 6708
spec 6673 8 6709
= 266 263
imp 6711 83
all 6712
imp 6713 83
+ 5668 0
= 6715 5655
imp 6716 83
all 6717
imp 6718 83
+ 5685 0
= 6720 5680
imp 6721 83
all 6722
imp 6723 83
+ 5680 8
= 6662 6725
imp 6726 83
all 6727
imp 6728 83
imp 3917 6729
imp 6724 6730
+ 5898 0
= 6732 5703
imp 6733 83
all 6734
imp 6735 83
+ 6030 0
+ 5703 8
= 6737 6738
imp 6739 83
all 6740
imp 6741 83
imp 92 6742
imp 6736 6743
all 6744
+ 6690 0
= 6746 96
imp 6747 83
all 6748
imp 6749 83
+ 6690 20
+ 6751 0
= 6752 119
imp 6753 83
all 6754
imp 6755 83
imp 92 6756
imp 6750 6757
all 6758
all 6759
spec 128 5719 255
spec 6760 5664 6761
spec 6745 111 6762
spec 6731 279 6763
= 3860 220
imp 6765 83
all 6766
imp 6767 83
+ 331 0
= 6769 8
imp 6770 83
all 6771
imp 6772 83
= 6720 3929
imp 6774 83
all 6775
imp 6776 83
imp 6773 6777
imp 244 6778
= 97 219
imp 6780 83
all 6781
imp 6782 83
+ 201 0
= 6784 4876
imp 6785 83
all 6786
imp 6787 83
imp 92 6788
imp 6783 6789
all 6790
spec 128 0 255
spec 127 96 6792
spec 6791 263 6793
spec 6779 111 6794
mp 252 6795 255
imp 1043 6773
spec 94 263 255
spec 6797 111 6798
mp 264 6799 255
mp 6768 6796 6800
mp 6719 6764 6801
= 111 279
spec 3956 279 3957
= 0 263
refl 279
law 6806
subst 6805 279 111 255 6807
mp 6803 6804 6808
mp 6714 6802 6809
mp 6661 6710 6810
mp 5650 6811 255
mp 5675 6656 6812
mp 5663 5667 6813
intro 6814
mp 5651 5654 6815
intro 6816
mp 280 6817 4920
intro 6818
mp 264 6819 5607
intro 6820
mp 286 6821 5617
intro 6822
mp 281 6823 5625
intro 6824
mp 272 6825 5635
intro 6826
mp 265 6827 5643
intro 6828
mp 253 5646 6829
intro 6830
intro 6831
imp 5611 83
= 257 219
imp 6834 83
all 6835
imp 6836 83
imp 6837 274
= 3913 256
imp 6839 83
all 6840
imp 6841 83
imp 6842 145
imp 6843 83
imp 6838 6844
imp 6845 83
imp 6846 3993
= 28 358
imp 6848 83
all 6849
imp 6850 83
imp 6851 3990
+ 358 0
= 6853 20
imp 6854 83
all 6855
imp 6856 83
imp 6857 145
imp 6858 83
imp 6852 6859
imp 6860 83
= 11 358
imp 6862 83
all 6863
imp 6864 83
imp 6861 6865
all 6866
spec 186 111 255
spec 6867 278 6868
spec 6847 0 6869
mp 6833 6870 255
mp 248 6832 6871
intro 6872
imp 5629 83
+ 330 0
= 6875 219
imp 6876 83
all 6877
imp 6878 83
imp 6879 258
= 3913 330
imp 6881 83
all 6882
imp 6883 83
imp 6884 145
imp 6885 83
imp 6880 6886
imp 6887 83
imp 6888 3993
spec 6867 262 6868
spec 6889 8 6890
mp 6874 6891 255
mp 244 6873 6892
intro 6893
intro 6894
intro 6895
intro 6896
gen 6897
gen 6898
gen 6899
gen 6900
gen 6901
intro 6902
* 358 8
+ 6904 220
* 219 8
+ 6906 111
+ 6905 6907
= 6908 0
* 221 0
+ 6910 223
+ 358 219
* 6912 8
+ 220 111
+ 6913 6914
= 6915 0
+ 70 223
* 96 8
+ 6918 6914
+ 6918 0
= 6919 6920
refl 6917
law 6922
subst 6921 223 8 255 6923
+ 64 6914
= 6915 6925
refl 6911
law 6927
subst 6926 221 20 255 6928
subst 6916 6917 230 6924 6929
* 0 220
* 0 219
+ 6932 5664
+ 6931 6933
= 0 6915
+ 6931 6932
+ 6936 5664
* 8 219
* 8 358
+ 6938 6939
+ 6940 0
+ 6939 0
+ 6938 6942
= 6941 6943
* 20 358
+ 6945 8
+ 6946 0
+ 6945 11
= 6947 6948
all 6949
spec 26 6931 255
spec 6950 6932 6951
spec 6944 5664 6952
+ 6936 223
+ 6940 6914
= 6955 6941
+ 0 220
= 266 6957
spec 18 111 255
spec 6958 96 6959
refl 6954
law 6961
subst 6956 223 5664 6960 6962
+ 0 6914
= 6915 6964
= 6913 0
* 5680 0
* 5703 8
= 6968 0
+ 227 225
+ 6906 6904
= 6971 0
+ 6931 225
+ 6938 6904
+ 6938 0
= 6974 6975
* 358 0
* 0 358
= 6977 6978
spec 66 219 255
spec 6979 0 6980
refl 6973
law 6982
subst 6976 225 6932 6981 6983
+ 0 6904
= 6971 6985
= 225 6932
spec 66 220 255
spec 6987 0 6988
refl 6970
law 6990
subst 6986 227 6931 6989 6991
subst 6972 6973 6936 6984 6992
* 5703 0
+ 225 6977
= 6994 6995
* 4888 0
+ 6977 59
= 6997 6998
all 6999
spec 80 220 255
spec 7000 219 7001
spec 6996 0 7002
subst 6969 6970 6936 6993 7003
= 6913 64
+ 0 358
= 6853 7006
spec 18 219 255
spec 7007 220 7008
refl 6910
law 7010
subst 7005 221 5680 7009 7011
subst 6966 6967 6936 7004 7012
subst 6965 6910 6936 7013 6928
subst 6916 6954 6937 6963 7014
subst 6916 6937 6934 6953 7015
subst 6935 6911 6934 7016 6928
+ 6932 111
+ 6931 96
+ 7018 7019
+ 6939 220
+ 6938 111
+ 7021 7022
= 7023 0
+ 6931 5664
+ 6932 7025
+ 6939 6975
= 7027 6943
* 20 481
+ 7029 11
+ 7029 0
+ 8 7031
= 7030 7032
all 7033
spec 37 6932 255
spec 7034 6931 7035
spec 7028 5664 7036
+ 111 7019
+ 6932 7038
+ 220 7022
+ 6939 7040
= 7041 6942
= 7040 0
+ 6931 223
+ 6938 6914
= 7045 6975
refl 7044
law 7047
subst 7046 223 5664 6960 7048
+ 220 6975
+ 6938 266
= 7050 7051
+ 219 11
+ 8 3913
= 7053 7054
all 7055
spec 37 111 255
spec 7056 6931 7057
spec 7052 96 7058
subst 7043 7044 7025 7049 7059
refl 7039
law 7061
subst 7042 7038 7025 7060 7062
+ 7021 0
+ 6939 266
= 7064 7065
+ 7029 8
+ 7067 0
= 7068 7030
all 7069
spec 26 6932 255
spec 7070 111 7071
spec 7066 7019 7072
subst 7024 7039 7026 7063 7073
subst 7024 7026 6934 7037 7074
+ 7018 228
+ 7021 6907
= 7077 7064
+ 0 111
= 6907 7079
refl 228
law 7081
subst 7080 227 6931 6989 7082
refl 7076
law 7084
subst 7078 228 7019 7083 7085
+ 0 6907
= 6908 7087
= 6905 6957
refl 226
law 7090
subst 7089 225 6932 6981 7091
refl 229
law 7093
subst 7088 226 7018 7092 7094
subst 6909 7076 7020 7086 7095
subst 6909 7020 6934 7075 7096
subst 6909 6934 6911 7017 7097
subst 6909 6911 230 6930 7098
intro 7099
intro 7100
gen 7101
gen 7102
gen 7103
gen 7104
gen 7105
gen 7106
gen 7107
mp 240 6903 7108
intro 7109
+ 399 8
= 0 7111
= 7111 0
spec 6 0 255
= 7111 16
refl 213
law 7116
subst 7115 212 1 1366 7117
subst 7113 5 0 7114 7118
subst 7112 213 0 7119 7117
subst 200 0 213 7120 255
intro 7121
gen 7122
gen 7123
gen 7124
mp 218 7110 7125
intro 7126
= 9 0
+ 0 54
spec 18 0 255
spec 17 54 7130
+ 8 54
= 0 7132
= 7132 0
s 2
s 1327
= 7136 147
refl 7135
law 7138
subst 7137 2 0 2052 7139
addS 0 1
law 7141
subst 7134 7135 147 7140 7142
refl 7129
law 7144
subst 7133 7129 147 7143 7145
subst 7128 7129 209 7131 7146
gen 7147
mp 211 7127 7148
intro 7149
= 223 0
+ 8 20
+ 20 96
= 7153 28
refl 7152
law 7155
subst 7154 20 0 255 7156
+ 0 96
= 223 7158
refl 201
law 7160
subst 7159 96 8 255 7161
subst 7151 7152 11 7157 7162
intro 7163
intro 7164
gen 7165
gen 7166
gen 7167
gen 7168
mp 208 7150 7169
intro 7170
imp 158 83
spec 193 0 255
spec 192 8 7173
mp 7172 7174 255
mp 166 255 7175
intro 7176
dne 7177
intro 7178
gen 7179
gen 7180
mp 198 7171 7181
intro 7182
= 0 8
imp 7184 83
spec 169 0 255
spec 168 8 7186
imp 105 83
imp 7188 183
spec 160 8 255
spec 7189 0 7190
mp 154 7191 255
mp 158 7187 7192
imp 200 105
spec 94 8 255
spec 7194 0 7195
refl 0
law 7197
subst 7184 0 8 255 7198
mp 88 7196 7199
mp 92 255 7200
intro 7201
mp 7185 7193 7202
intro 7203
gen 7204
gen 7205
mp 194 7183 7206
intro 7207
imp 101 83
= 16 20
spec 181 8 255
= 7152 0
mp 175 255 255
intro 7213
intro 7214
mp 178 255 7215
intro 7216
dne 7217
= 112 8
imp 7219 83
all 7220
imp 7221 83
imp 7222 83
imp 7223 252
spec 160 20 255
spec 7224 8 7225
mp 7209 7226 255
mp 174 7218 7227
spec 17 8 7130
subst 7212 11 20 7228 7229
mp 7210 7211 7230
intro 7231
mp 183 255 7232
intro 7233
mp 176 255 255
intro 7235
intro 7236
mp 178 255 7237
intro 7238
dne 7239
mp 101 7240 255
subst 7184 0 1 7241 7198
spec 86 20 255
subst 252 1 0 7242 7243
mp 183 255 7244
intro 7245
mp 7209 7234 7246
intro 7247
dne 7248
intro 7249
gen 7250
gen 7251
gen 7252
mp 187 7208 7253
intro 7254
spec 152 0 255
mp 146 7256 255
= 288 96
imp 7258 83
all 7259
imp 7260 83
spec 7259 0 255
+ 287 8
= 7263 0
= 0 96
= 0 117
refl 119
law 7267
subst 7266 119 20 255 7268
refl 20
law 7270
subst 7265 20 119 7269 7271
= 7263 112
= 0 20
refl 8
law 7275
subst 7274 8 147 255 7276
+ 54 7158
+ 96 147
+ 111 9
= 0 7280
= 7280 0
+ 96 209
+ 54 8
+ 111 7284
= 7285 0
+ 54 97
+ 54 3918
= 7288 209
= 112 7079
spec 18 96 255
spec 7290 0 7291
refl 7287
law 7293
subst 7289 97 7158 7292 7294
+ 111 209
+ 54 112
= 7296 7297
+ 220 11
+ 8 266
= 7299 7300
all 7301
spec 37 96 255
spec 7302 54 7303
spec 7298 0 7304
subst 7286 7287 7278 7295 7305
= 7280 112
refl 7279
law 7308
subst 7307 147 209 7147 7309
subst 7282 7283 7278 7306 7310
subst 7281 7279 7278 7311 7309
+ 711 0
+ 2086 8
= 7314 0
+ 2086 0
= 7316 7297
+ 7284 0
+ 54 11
= 7318 7319
all 7320
spec 26 54 255
spec 7321 96 7322
spec 7317 0 7323
subst 7315 7287 7278 7295 7324
= 7263 16
spec 7290 54 7291
= 0 256
s 2303
s 1417
= 7330 147
refl 7329
law 7332
subst 7331 2303 96 2305 7333
addS 96 1
law 7335
subst 3561 7329 376 7334 7336
refl 262
law 7338
subst 7328 262 376 7337 7339
subst 744 262 711 7327 7340
refl 4867
law 7342
subst 7326 376 711 7341 7343
subst 7264 7313 7278 7325 7344
subst 7264 7278 7279 7312 7345
subst 7273 147 8 7277 7346
subst 7264 119 20 7272 7347
mp 5647 7262 7348
intro 7349
mp 7261 255 7350
intro 7351
gen 7352
mp 150 7257 7353
intro 7354
dne 7355
mp 5650 255 7356
intro 7357
= 96 97
subst 7184 0 1 255 7198
= 0 2303
refl 1953
law 7362
subst 7361 1953 20 1955 7363
subst 7359 1 0 7360 7364
subst 3545 28 8 255 7365
mp 40 255 7366
intro 7367
dne 7368
mp 5650 255 7369
intro 7370
mp 146 7358 7371
intro 7372
dne 7373
mp 5650 255 7374
intro 7375
gen 7376
mp 91 255 7377
intro 7378
dne 7379
intro 7380
intro 7381
gen 7382
gen 7383
mp 170 7255 7384
intro 7385
= 11 130
imp 7387 83
all 7388
imp 7389 83
imp 195 7390
all 7391
imp 160 7392
all 7393
imp 86 83
= 11 1
imp 7396 83
all 7397
imp 7398 83
imp 7395 7399
all 7400
ind 160
spec 86 0 255
mp 86 255 7403
intro 7404
dne 7405
intro 7406
gen 7407
mp 7401 7402 7408
= 28 376
imp 7410 83
all 7411
imp 7412 83
= 11 287
imp 7414 83
all 7415
imp 7416 83
spec 137 0 255
spec 136 20 7418
spec 7224 0 255
= 288 9
imp 7421 83
all 7422
imp 7423 83
imp 7222 7424
spec 137 20 255
spec 7425 0 7426
mp 105 7427 255
subst 292 147 8 7277 7428
mp 5650 255 7429
intro 7430
mp 7188 7420 7431
mp 183 7419 7432
subst 7417 147 8 7277 7433
mp 7413 255 7434
intro 7435
gen 7436
mp 150 7257 7437
intro 7438
dne 7439
mp 7390 255 7440
intro 7441
= 11 376
imp 7443 83
all 7444
imp 7445 83
spec 86 9 255
subst 7446 1 0 7360 7447
mp 7390 255 7448
intro 7449
mp 146 7442 7450
intro 7451
dne 7452
intro 7453
gen 7454
intro 7455
gen 7456
mp 7394 7409 7457
mp 161 7386 7458
intro 7459
= 147 1
imp 7461 83
= 9 147
imp 7463 83
all 7464
imp 7465 83
imp 7462 7466
imp 152 7467
all 7468
imp 3775 83
= 1 147
imp 7471 83
all 7472
imp 7473 83
imp 7470 7474
ind 152
mp 3775 255 3781
intro 7477
dne 7478
intro 7479
mp 7475 7476 7480
= 147 147
spec 7464 0 255
refl 147
law 7484
mp 7482 7483 7485
intro 7486
intro 7487
intro 7488
gen 7489
mp 7469 7481 7490
mp 153 7460 7491
intro 7492
nz 0
law 7494
+ 8 147
= 7496 1327
+ 0 9
= 7498 2
= 9 1
imp 7499 7500
+ 0 130
= 7502 16
= 130 8
imp 7503 7504
all 7505
spec 49 147 255
spec 7506 1 7507
spec 7501 8 7508
+ 20 9
= 7510 0
+ 130 8
= 7512 0
= 0 1953
refl 1327
law 7515
subst 7514 1327 8 1329 7516
subst 7513 8 1327 7517 255
+ 54 16
= 0 7512
+ 2276 8
= 7521 0
+ 54 21
= 7523 209
= 28 45
spec 18 8 255
spec 7525 0 7526
refl 7319
law 7528
subst 7524 11 16 7527 7529
+ 2276 0
+ 54 28
= 7531 7532
spec 7321 8 7322
spec 7533 0 7534
subst 7522 7319 7519 7530 7535
= 7512 16
= 130 0
spec 7525 54 7526
= 0 278
= 278 0
s 1953
= 7542 147
refl 7136
law 7544
subst 7543 1327 8 1329 7545
addS 8 1
law 7547
subst 7541 7136 9 7546 7548
refl 7132
law 7550
subst 7540 7132 9 7549 7551
subst 7538 7132 7284 7539 7552
refl 10
law 7554
subst 7537 9 7284 7553 7555
subst 7513 7318 7519 7536 7556
subst 7520 10 7519 7557 7555
+ 8 209
+ 20 7284
= 7560 0
+ 20 209
= 7562 7532
+ 96 11
+ 8 97
= 7564 7565
all 7566
spec 37 8 255
spec 7567 54 7568
spec 7563 0 7569
subst 7561 7319 7519 7530 7570
= 7510 28
refl 7496
law 7573
subst 7572 147 209 7147 7574
subst 7511 7559 7519 7571 7575
subst 7511 7519 10 7558 7576
subst 7511 10 1327 7518 7577
mp 7497 7509 7578
mp 7461 7495 7579
mp 83 255 7580
intro 7581
gen 7582
mp 141 255 7583
intro 7584
dne 7585
intro 7586
gen 7587
mp 144 7493 7588
intro 7589
= 4867 130
imp 7591 83
all 7592
imp 7593 83
spec 7592 0 255
+ 376 8
= 7596 147
= 0 119
refl 28
law 7599
subst 7598 28 8 255 7600
subst 7274 8 28 7601 7276
= 7596 0
+ 54 45
s 28
s 119
= 0 7606
= 7606 0
+ 45 54
+ 8 96
+ 7610 54
= 7611 0
+ 0 2276
= 7559 7319
spec 37 0 255
spec 36 54 7615
spec 7614 20 7616
+ 0 278
+ 8 262
= 7619 11
= 97 7158
spec 18 20 255
spec 7621 54 7622
refl 7618
law 7624
subst 7620 278 2276 7623 7625
+ 7610 0
= 7627 7565
spec 26 0 255
spec 25 20 7629
spec 7628 54 7630
subst 7612 7618 7613 7626 7631
subst 7612 7613 7604 7617 7632
s 45
= 0 7611
+ 45 1
s 7636
+ 7610 1
s 7638
= 7639 147
add0 45
law 7641
refl 7637
law 7643
subst 7640 7636 45 7642 7644
addS 45 1
law 7646
subst 7612 7637 7634 7645 7647
refl 7609
law 7649
subst 7635 7609 7634 7648 7650
= 7606 147
spec 7621 0 7622
refl 7605
law 7654
subst 7652 28 45 7653 7655
subst 7608 7634 7609 7651 7656
subst 7608 7609 7604 7633 7657
subst 7607 7605 7604 7658 7655
+ 711 8
= 7660 0
+ 54 119
= 7662 209
refl 7532
law 7664
subst 7663 28 45 7653 7665
= 7313 7287
spec 7321 20 7322
spec 7667 0 7668
subst 7661 7532 7604 7666 7669
= 7596 16
= 0 262
= 7329 147
refl 7542
law 7674
subst 7673 1953 20 1955 7675
addS 20 1
law 7677
subst 1703 7542 130 7676 7678
refl 278
law 7680
subst 7672 278 130 7679 7681
subst 4230 278 2276 7623 7682
refl 131
law 7684
subst 7671 130 2276 7683 7685
subst 7603 7531 7604 7670 7686
subst 7603 7604 7605 7659 7687
subst 7597 28 8 7602 7688
mp 132 7595 7689
intro 7690
mp 7594 255 7691
intro 7692
gen 7693
mp 91 255 7694
intro 7695
dne 7696
intro 7697
gen 7698
gen 7699
mp 138 7590 7700
intro 7701
+ 220 96
+ 7703 0
= 7704 117
imp 7705 83
all 7706
imp 7707 83
+ 219 111
+ 7709 0
= 7710 7703
imp 7711 83
all 7712
imp 7713 83
+ 7703 11
= 7715 117
spec 7712 11 255
+ 7709 21
= 7718 7158
= 0 220
= 0 3726
refl 3929
law 7722
subst 7721 3929 111 255 7723
refl 111
law 7725
subst 7720 111 3929 7724 7726
+ 3726 0
= 7718 7728
= 0 3918
refl 97
law 7731
subst 7730 97 20 255 7732
subst 7265 20 97 7733 7271
= 7718 0
+ 96 220
+ 8 7736
+ 0 7737
+ 3929 97
+ 3726 3918
= 0 7740
= 7740 0
+ 8 220
+ 7743 7158
+ 20 219
+ 7745 374
= 7746 0
+ 0 7736
+ 8 7748
spec 7567 0 7568
spec 35 7736 7750
+ 220 7158
+ 8 7752
+ 219 374
+ 20 7754
= 7755 28
= 7754 0
+ 0 7703
+ 8 7709
= 7759 11
+ 0 219
= 3913 7761
spec 18 220 255
spec 7762 96 7763
refl 7758
law 7765
subst 7760 7703 7736 7764 7766
+ 358 11
+ 8 6853
= 7768 7769
all 7770
spec 37 220 255
spec 7771 0 7772
spec 7055 96 7773
subst 7757 7758 7748 7767 7774
refl 7753
law 7776
subst 7756 7752 7748 7775 7777
+ 7745 0
+ 20 3913
= 7779 7780
+ 119 0
= 7782 7564
all 7783
spec 26 8 255
spec 7784 220 7785
spec 7781 7158 7786
subst 7747 7753 7749 7778 7787
subst 7747 7749 7738 7751 7788
+ 7743 97
+ 7745 3918
= 7791 7779
refl 7790
law 7793
subst 7792 97 7158 7292 7794
+ 0 3918
= 7740 7796
spec 7762 8 7763
refl 7739
law 7799
subst 7797 3929 7743 7798 7800
subst 7742 7790 7744 7795 7801
subst 7742 7744 7738 7789 7802
subst 7741 7739 7738 7803 7800
+ 7736 16
+ 111 219
+ 7806 7152
= 7807 0
+ 0 7743
+ 96 7809
+ 8 7745
+ 111 7811
= 7812 0
+ 96 7743
+ 0 7814
+ 111 7745
+ 8 7816
= 7817 11
+ 111 28
+ 20 112
= 7819 7820
spec 7302 8 7303
spec 7821 220 7822
refl 7815
law 7824
subst 7818 7814 7737 7823 7825
+ 111 11
+ 8 112
= 7827 7828
spec 7302 0 7303
spec 7829 7743 7830
subst 7813 7815 7738 7826 7831
+ 220 16
+ 96 7833
+ 219 7152
+ 111 7835
= 7836 112
= 7835 0
+ 0 3929
+ 8 3726
= 7840 11
refl 7839
law 7842
subst 7841 3929 7743 7798 7843
spec 7055 8 7773
subst 7838 7839 7809 7844 7845
refl 7834
law 7847
subst 7837 7833 7809 7846 7848
+ 7806 0
+ 111 3913
= 7850 7851
+ 3929 0
= 7853 7299
all 7854
spec 26 96 255
spec 7855 220 7856
spec 7852 16 7857
subst 7808 7834 7810 7849 7858
subst 7808 7810 7738 7832 7859
+ 7736 11
+ 7806 21
= 7862 7850
refl 7861
law 7864
subst 7863 11 16 7527 7865
+ 0 21
= 7718 7867
refl 7715
law 7869
subst 7868 7703 7736 7764 7870
subst 7735 7861 7805 7866 7871
subst 7735 7805 7738 7860 7872
subst 7735 7738 7739 7804 7873
subst 7729 97 20 7734 7874
subst 7719 3929 111 7727 7875
mp 7716 7717 7876
intro 7877
mp 7714 255 7878
intro 7879
gen 7880
mp 100 255 7881
intro 7882
dne 7883
mp 7708 255 7884
intro 7885
gen 7886
mp 115 255 7887
intro 7888
dne 7889
intro 7890
intro 7891
gen 7892
gen 7893
gen 7894
gen 7895
mp 129 7702 7896
intro 7897
= 112 20
imp 7899 83
all 7900
imp 7901 83
= 7827 20
spec 3938 11 255
+ 220 21
= 7905 0
= 7905 16
= 0 111
= 0 1931
refl 3918
law 7910
subst 7909 3918 96 255 7911
refl 96
law 7913
subst 7908 96 3918 7912 7914
+ 0 374
+ 3918 0
+ 1931 8
= 0 7918
= 7918 0
+ 374 0
+ 318 8
= 7922 0
+ 8 7079
spec 35 111 7750
+ 20 3929
= 7926 28
spec 6958 0 6959
refl 7828
law 7929
subst 7927 112 7079 7928 7930
+ 20 266
= 3850 7932
spec 7784 111 7785
spec 7933 0 7934
subst 7923 7828 7924 7931 7935
subst 7923 7924 7916 7925 7936
= 7918 16
spec 6958 8 6959
refl 7917
law 7940
subst 7938 3918 374 7939 7941
subst 7920 7921 7916 7937 7942
subst 7919 7917 7916 7943 7941
+ 111 16
+ 220 7152
= 7946 0
+ 8 1931
= 7948 11
refl 7796
law 7950
subst 7949 3918 374 7939 7951
spec 7056 0 7057
spec 7301 8 7953
subst 7947 7796 7916 7952 7954
= 7905 266
refl 7827
law 7957
subst 7956 11 16 7527 7958
subst 7906 7945 7916 7955 7959
subst 7906 7916 7917 7944 7960
subst 7907 3918 96 7915 7961
subst 7906 97 20 7734 7962
mp 7903 7904 7963
intro 7964
mp 3940 255 7965
intro 7966
gen 7967
mp 100 255 7968
intro 7969
dne 7970
mp 7902 255 7971
intro 7972
gen 7973
mp 100 255 7974
intro 7975
dne 7976
intro 7977
intro 7978
gen 7979
gen 7980
gen 7981
mp 110 7898 7982
intro 7983
= 1327 0
spec 90 1 255
= 1953 0
subst 7987 8 0 255 1329
mp 7985 7986 7988
intro 7989
intro 7990
gen 7991
gen 7992
mp 95 7984 7993
intro 7994
spec 84 0 255
mp 6 7996 7114
intro 7997
gen 7998
mp 87 7995 7999
intro 8000
* 201 8
= 8002 0
* 0 21
* 8 201
= 8005 0
* 0 20
+ 8007 64
* 8 96
* 8 20
+ 8009 8010
= 8011 0
+ 70 64
+ 6918 8010
= 8014 6920
spec 66 0 255
spec 65 8 8016
refl 8013
law 8018
subst 8015 64 59 8017 8019
+ 0 8010
= 8011 8021
spec 65 20 8016
refl 8008
law 8024
subst 8022 8007 70 8023 8025
subst 8012 8013 77 8020 8026
* 8 97
+ 8009 59
= 8028 8029
spec 74 0 255
spec 73 20 8031
spec 8030 8 8032
subst 8006 8008 77 8027 8033
* 201 0
* 0 201
= 8035 8036
spec 66 21 255
spec 8037 0 8038
subst 8003 8004 77 8034 8039
gen 8040
gen 8041
gen 8042
mp 81 8001 8043
intro 8044
* 20 7496
* 20 147
+ 69 8047
= 8046 8048
imp 72 8049
all 8050
* 8 2
* 8 1
+ 59 8053
= 8052 8054
ind 72
* 20 1327
= 8057 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 8061 8062
* 20 1
= 0 8064
mul0 8
law 8066
refl 8053
law 8068
subst 8065 8053 1 8067 8069
refl 8060
law 8071
subst 8063 1 8053 8070 8072
= 0 8061
add0 59
law 8075
subst 8074 8060 59 8076 8072
subst 8059 8060 8054 8073 8077
= 8057 70
refl 8052
law 8080
subst 8079 2 0 2052 8081
subst 8058 59 8054 8078 8082
mp 8055 8056 8083
* 96 7510
= 8085 0
* 20 12
s 21
* 96 8088
= 8089 0
+ 68 20
* 96 21
+ 8092 96
= 8093 0
+ 71 20
* 96 20
+ 8096 6918
+ 8097 96
= 8098 0
+ 70 20
+ 69 8100
+ 6918 96
+ 8096 8102
+ 8096 0
= 8103 8104
* 96 9
= 0 8106
mulS 20 0
law 8108
refl 8047
law 8110
subst 8107 8047 8100 8109 8111
refl 8101
law 8113
subst 8105 8100 8047 8112 8114
+ 8097 0
+ 8096 6920
= 8116 8117
* 111 96
+ 8119 8
+ 8120 0
+ 8119 11
= 8121 8122
all 8123
spec 26 69 255
spec 8124 70 8125
spec 8118 20 8126
subst 8099 8101 8048 8115 8127
= 8093 7158
refl 8091
law 8130
subst 8129 68 71 255 8131
subst 8094 8095 8048 8128 8132
mulS 20 11
law 8134
subst 8090 8091 8048 8133 8135
* 96 0
= 8085 8137
addS 8 0
law 8139
refl 8046
law 8141
subst 8138 7496 12 8140 8142
subst 8086 8087 8048 8136 8143
intro 8144
gen 8145
mp 8051 8084 8146
gen 8147
gen 8148
mp 75 8045 8149
intro 8150
* 8 147
* 147 8
= 8152 8153
imp 65 8154
all 8155
* 0 1
= 8157 51
ind 65
= 8053 0
= 0 405
refl 51
law 8162
subst 8161 51 1 1388 8163
mul0 0
law 8165
subst 8160 1 51 8164 8166
mp 8158 8159 8167
* 20 9
= 8169 0
+ 59 8
+ 69 20
= 8172 0
+ 64 8
* 9 20
= 0 8175
spec 62 0 255
spec 61 8 8177
refl 8153
law 8179
subst 8176 8153 8174 8178 8180
= 8172 45
refl 8171
law 8183
subst 8182 59 64 255 8184
subst 8173 8174 8153 8181 8185
mulS 8 0
law 8187
subst 8170 8171 8153 8186 8188
intro 8189
gen 8190
mp 8156 8168 8191
gen 8192
mp 67 8151 8193
intro 8194
* 9 147
+ 8152 147
= 8196 8197
imp 61 8198
all 8199
* 147 1
+ 8157 1
= 8201 8202
ind 61
* 9 1
= 8205 0
+ 8053 1
= 0 8207
add0 8157
law 8209
refl 8202
law 8211
subst 8208 8202 8157 8210 8212
= 0 8053
refl 8157
law 8215
subst 8214 8157 1 8166 8216
subst 2581 8157 8202 8213 8217
mul0 147
law 8219
subst 8206 1 8202 8218 8220
mp 8203 8204 8221
* 130 9
= 8223 0
+ 58 9
* 130 8
+ 8226 130
= 8227 0
+ 60 9
+ 69 8
+ 8230 130
= 8231 0
+ 60 8
s 8233
+ 8230 20
s 8235
= 8236 0
+ 8171 0
s 8238
+ 8172 8
s 8240
= 8241 0
+ 8171 147
+ 8172 9
= 8244 7498
= 0 8169
refl 8152
law 8247
subst 8246 8152 8171 8188 8248
refl 8243
law 8250
subst 8245 8171 8152 8249 8251
= 0 8244
addS 8171 0
law 8254
subst 8253 8243 8239 8255 8251
subst 8242 8243 8197 8252 8256
= 8236 147
+ 8230 0
+ 8062 8
= 8259 8260
+ 8096 8
+ 8262 0
+ 8104 8
= 8263 8264
all 8265
spec 32 59 255
spec 8266 0 8267
spec 8261 8 8268
refl 8234
law 8270
subst 8258 8233 8238 8269 8271
subst 8237 8239 8197 8257 8272
addS 60 8
law 8274
subst 8232 8234 8197 8273 8275
= 8227 7502
refl 8225
law 8278
subst 8277 58 60 255 8279
subst 8228 8229 8197 8276 8280
mulS 9 0
law 8282
subst 8224 8225 8197 8281 8283
intro 8284
gen 8285
mp 8200 8222 8286
gen 8287
mp 63 8195 8288
intro 8289
* 54 147
= 8291 147
imp 56 8292
all 8293
* 54 1
= 8295 1
ind 56
mul0 54
law 8298
mp 8296 8297 8299
* 54 9
= 8301 0
+ 387 54
= 8303 0
s 998
+ 387 1
s 8306
= 8307 0
s 55
s 387
= 8310 147
refl 8309
law 8312
subst 8311 55 0 255 8313
= 8307 147
add0 55
law 8316
refl 8305
law 8318
subst 8315 998 55 8317 8319
subst 8308 8309 147 8314 8320
addS 55 1
law 8322
subst 8304 8305 147 8321 8323
mulS 54 0
law 8325
subst 8302 694 147 8324 8326
intro 8327
gen 8328
mp 8294 8300 8329
mp 57 8290 8330
intro 8331
* 1 147
= 8333 1
imp 52 8334
all 8335
* 1 1
= 8337 1
ind 52
mul0 1
law 8340
mp 8338 8339 8341
* 1 9
= 8343 0
+ 405 1
= 8345 0
add0 51
law 8347
subst 8346 51 1 255 8348
mulS 1 0
law 8350
subst 8344 1262 1 8349 8351
intro 8352
gen 8353
mp 8336 8342 8354
mp 53 8332 8355
intro 8356
= 97 28
= 96 20
imp 8358 8359
= 112 11
imp 8361 1309
all 8362
spec 43 20 255
spec 8363 8 8364
spec 8360 0 8365
= 119 0
= 7610 0
subst 8368 16 11 7229 255
subst 8367 45 11 8369 7653
mp 39 8366 8370
intro 8371
gen 8372
gen 8373
gen 8374
mp 50 8357 8375
intro 8376
+ 20 147
= 8378 7496
imp 8379 40
imp 41 8380
all 8381
= 1327 2
imp 8383 88
ind 41
subst 7987 2 0 2052 255
subst 200 1327 0 8386 7517
intro 8387
mp 8384 8385 8388
= 7605 12
inj 28 11
law 8391
+ 96 9
= 8393 0
subst 8394 7496 12 8140 255
= 0 8393
addS 20 0
law 8397
refl 8378
law 8399
subst 8396 8378 7605 8398 8400
subst 7608 8378 12 8395 8401
mp 8390 8392 8402
mp 39 255 8403
intro 8404
intro 8405
gen 8406
mp 8382 8389 8407
gen 8408
gen 8409
mp 44 8377 8410
intro 8411
+ 96 21
= 8413 0
+ 201 8
= 8415 0
+ 7152 0
+ 7153 0
+ 20 97
= 8418 8419
spec 7784 20 7785
spec 8420 0 8421
= 8415 16
spec 7621 8 7622
refl 22
law 8425
subst 8423 21 7152 8424 8426
subst 8416 8417 34 8422 8427
= 0 8415
+ 96 28
= 6784 8430
= 7917 7827
all 8432
spec 26 20 255
spec 8433 8 8434
spec 8431 0 8435
subst 8429 22 23 8436 8426
subst 8414 22 34 8428 8437
gen 8438
gen 8439
gen 8440
mp 38 8412 8441
intro 8442
+ 20 16
+ 119 20
= 0 8445
spec 8433 0 8434
spec 7783 8 8447
refl 29
law 8449
subst 8446 29 8444 8448 8450
= 8413 97
refl 23
law 8453
subst 8452 11 16 7527 8454
subst 8414 8444 29 8451 8455
subst 8416 23 29 8456 8436
gen 8457
gen 8458
gen 8459
mp 33 8443 8460
intro 8461
+ 21 147
+ 20 7496
= 8463 8464
imp 24 8465
all 8466
+ 11 1
+ 8 2
= 8468 8469
ind 24
+ 21 1
= 8472 0
= 21 28
= 0 1327
refl 2
law 8476
subst 8475 2 0 2052 8477
refl 11
law 8479
subst 8474 0 2 8478 8480
add0 11
law 8482
subst 8473 11 8469 8481 8483
mp 8470 8471 8484
+ 201 9
= 8486 0
s 22
s 8415
= 8489 0
s 23
s 8413
= 8492 0
+ 20 12
+ 96 8088
= 8495 97
= 0 7510
subst 8497 7496 12 8140 7574
refl 8494
law 8499
subst 8496 12 7496 8498 8500
= 0 8495
addS 20 11
law 8503
subst 8502 8494 8491 8504 8500
subst 8493 8494 8464 8501 8505
= 8489 147
refl 8488
law 8508
subst 8507 22 23 255 8509
subst 8490 8491 8464 8506 8510
addS 21 0
law 8512
subst 8487 8488 8464 8511 8513
intro 8514
gen 8515
mp 8467 8485 8516
gen 8517
gen 8518
mp 27 8462 8519
intro 8520
+ 147 8
= 7496 8522
imp 17 8523
all 8524
= 2 5
ind 17
= 0 1321
refl 5
law 8529
subst 8528 5 0 7114 8530
subst 7985 0 5 8531 2052
mp 8526 8527 8532
= 8088 0
s 16
+ 9 20
= 0 8536
spec 14 0 255
spec 13 8 8538
refl 8522
law 8540
subst 8537 8522 8535 8539 8541
= 8088 147
refl 12
law 8544
subst 8543 11 16 255 8545
subst 8534 8535 8522 8542 8546
subst 7511 12 8522 8547 8140
intro 8548
gen 8549
mp 8525 8533 8550
gen 8551
mp 19 8521 8552
intro 8553
+ 9 147
s 7496
= 8555 8556
imp 13 8557
all 8558
+ 147 1
= 8560 7135
ind 13
+ 9 1
= 8563 0
subst 7463 0 2 8478 7485
add0 147
law 8566
subst 8564 147 7135 8565 8567
mp 8561 8562 8568
+ 130 9
= 8570 0
s 10
s 7512
= 8573 0
s 12
s 8088
= 8576 147
refl 8575
law 8578
subst 8577 12 7496 8498 8579
= 8573 147
refl 8572
law 8582
subst 8581 10 12 255 8583
subst 8574 8575 8556 8580 8584
addS 9 0
law 8586
subst 8571 8572 8556 8585 8587
intro 8588
gen 8589
mp 8559 8569 8590
gen 8591
mp 15 8554 8592
intro 8593
+ 1 147
= 8595 147
imp 6 8596
all 8597
ind 6
mp 942 8599 1335
+ 1 9
= 8601 0
s 5
s 1321
= 8604 147
refl 8603
law 8606
subst 8605 5 0 255 8607
addS 1 0
law 8609
subst 8602 8603 147 8608 8610
intro 8611
gen 8612
mp 8598 8600 8613
mp 7 8594 8614
intro 8615
gen 2052
mp 4 8616 8617"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False)) → ((((∀ n5 : Nat, (((n4 + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n2) → False)) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (((∃ n5 : Nat, ((n3 + n5) = n2)) → (∃ n5 : Nat, ((n4 + n5) = n1))) ∧ ((∃ n5 : Nat, ((n4 + n5) = n1)) → (∃ n5 : Nat, ((n3 + n5) = n2))))))))))))) :=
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
