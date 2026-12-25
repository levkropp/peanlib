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
= 5 16
imp 29 8
all 30
imp 31 8
+ 13 4
= 33 0
imp 32 34
+ 16 4
= 36 3
imp 37 8
all 38
imp 39 8
= 4 1
imp 40 41
imp 42 8
imp 35 43
imp 44 8
s 0
+ 46 4
= 47 6
imp 48 8
all 49
imp 50 8
= 16 0
= 14 4
imp 52 53
imp 51 54
imp 45 55
imp 28 56
all 57
all 58
all 59
all 60
all 61"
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
= 11 111
imp 249 83
all 250
imp 251 83
+ 96 54
+ 253 0
= 254 224
imp 255 83
all 256
imp 257 83
+ 20 54
+ 259 8
= 260 111
imp 258 261
+ 224 0
= 263 253
imp 264 83
all 265
imp 266 83
= 8 1
imp 267 268
= 254 111
imp 270 83
all 271
imp 272 83
+ 259 0
= 274 96
imp 273 275
= 112 253
imp 277 83
all 278
imp 279 83
imp 280 145
imp 187 204
imp 105 282
hyp
spec 173 8 284
spec 283 0 285
imp 195 83
spec 201 0 284
spec 200 8 288
+ 111 224
+ 253 8
+ 290 291
+ 292 20
s 293
+ 294 0
= 295 293
imp 296 83
all 297
imp 298 83
+ 96 111
+ 300 274
+ 301 8
spec 143 302 284
+ 253 20
+ 224 304
+ 305 111
+ 306 9
+ 307 0
= 308 293
imp 309 83
all 310
imp 311 83
= 295 307
imp 313 83
all 314
imp 315 83
+ 224 223
+ 111 54
+ 318 20
+ 317 319
+ 320 96
s 321
+ 322 0
+ 318 96
+ 223 324
+ 325 224
+ 326 130
= 323 327
imp 328 83
all 329
imp 330 83
+ 327 0
= 332 8
imp 333 83
all 334
imp 335 83
= 323 8
imp 337 83
all 338
imp 339 83
imp 336 340
imp 331 341
v n7
+ 223 343
+ 224 54
+ 345 96
+ 344 346
+ 347 111
s 348
+ 349 0
= 350 20
imp 351 83
all 352
imp 353 83
= 350 8
imp 355 83
all 356
imp 357 83
imp 92 358
imp 354 359
all 360
+ 111 260
+ 362 96
+ 363 147
s 302
spec 109 365 284
spec 361 364 366
spec 342 302 367
+ 365 1
= 369 364
spec 314 1 284
+ 294 1
= 372 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 377 378
+ 376 379
+ 375 380
+ 374 381
+ 55 382
= 0 307
= 307 0
+ 377 54
+ 376 386
+ 375 387
+ 374 388
+ 51 389
* 1 8
* 1 96
* 1 111
+ 393 54
+ 392 394
+ 216 395
+ 391 396
+ 55 397
+ 390 398
+ 389 397
= 400 382
+ 1 54
= 402 54
* 54 224
+ 404 54
+ 377 405
+ 376 406
+ 375 407
* 1 224
+ 409 54
+ 393 410
+ 392 411
+ 216 412
+ 408 413
+ 404 378
+ 377 415
+ 376 416
+ 375 417
= 414 418
+ 51 408
+ 55 413
+ 420 421
+ 55 418
= 422 423
imp 419 424
imp 403 425
* 54 223
+ 427 54
+ 404 428
+ 377 429
+ 376 430
* 1 223
+ 432 54
+ 409 433
+ 393 434
+ 392 435
+ 431 436
= 437 8
+ 51 431
+ 55 436
+ 439 440
+ 55 8
= 441 442
imp 438 443
imp 403 444
all 445
= 402 20
* 54 343
+ 448 54
+ 427 449
+ 404 450
+ 377 451
* 1 343
+ 453 54
+ 432 454
+ 409 455
+ 393 456
+ 452 457
= 458 8
+ 51 452
+ 55 457
+ 460 461
= 462 234
imp 459 463
imp 447 464
all 465
all 466
v n8
* 54 468
+ 469 54
+ 448 470
+ 427 471
+ 404 472
+ 473 96
= 474 8
+ 51 473
+ 55 96
+ 476 477
= 478 234
imp 475 479
imp 447 480
all 481
all 482
all 483
+ 51 111
+ 485 477
= 486 234
imp 228 487
imp 447 488
all 489
all 490
all 491
all 492
+ 1 224
= 494 20
+ 485 232
= 496 234
imp 228 497
imp 495 498
all 499
all 500
all 501
all 502
all 503
spec 243 1 284
spec 504 54 505
spec 493 389 506
spec 484 397 507
spec 467 54 508
spec 446 382 509
spec 426 0 510
spec 6 54 284
mp 403 511 512
+ 388 396
= 514 381
+ 54 1
= 516 54
+ 407 412
= 518 417
+ 55 407
+ 51 412
+ 520 521
+ 55 417
= 522 523
imp 519 524
imp 517 525
+ 430 435
= 527 8
+ 55 430
+ 51 435
+ 529 530
= 531 442
imp 528 532
imp 517 533
all 534
= 516 20
+ 451 456
= 537 8
+ 55 451
+ 51 456
+ 539 540
= 541 234
imp 538 542
imp 536 543
all 544
all 545
+ 472 96
= 547 8
+ 55 472
+ 51 96
+ 549 550
= 551 234
imp 548 552
imp 536 553
all 554
all 555
all 556
+ 55 111
+ 558 550
= 559 234
imp 228 560
imp 536 561
all 562
all 563
all 564
all 565
+ 54 224
= 567 20
+ 558 232
= 569 234
imp 228 570
imp 568 571
all 572
all 573
all 574
all 575
all 576
spec 243 54 284
spec 577 1 578
spec 566 388 579
spec 557 396 580
spec 546 54 581
spec 535 381 582
spec 526 8 583
spec 3 54 284
mp 517 584 585
+ 387 395
= 587 380
+ 406 411
= 589 416
+ 55 406
+ 51 411
+ 591 592
+ 55 416
= 593 594
imp 590 595
imp 517 596
+ 429 434
= 598 8
+ 55 429
+ 51 434
+ 600 601
= 602 442
imp 599 603
imp 517 604
all 605
+ 450 455
= 607 8
+ 55 450
+ 51 455
+ 609 610
= 611 234
imp 608 612
imp 536 613
all 614
all 615
+ 471 96
= 617 8
+ 55 471
+ 619 550
= 620 234
imp 618 621
imp 536 622
all 623
all 624
all 625
spec 566 387 579
spec 626 395 627
spec 616 54 628
spec 606 380 629
spec 597 20 630
mp 517 631 585
+ 386 394
= 633 379
+ 405 410
= 635 415
+ 55 405
+ 51 410
+ 637 638
+ 55 415
= 639 640
imp 636 641
imp 517 642
+ 428 433
= 644 8
+ 55 428
+ 51 433
+ 646 647
= 648 442
imp 645 649
imp 517 650
all 651
+ 449 454
= 653 8
+ 55 449
+ 51 454
+ 655 656
= 657 234
imp 654 658
imp 536 659
all 660
all 661
+ 470 96
= 663 8
+ 55 470
+ 665 550
= 666 234
imp 664 667
imp 536 668
all 669
all 670
all 671
spec 566 386 579
spec 672 394 673
spec 662 54 674
spec 652 379 675
spec 643 96 676
mp 517 677 585
+ 54 54
= 679 378
+ 55 54
+ 51 54
+ 681 682
+ 55 378
= 683 684
imp 680 685
imp 517 686
= 679 8
= 683 442
imp 688 689
imp 517 690
all 691
= 683 234
imp 688 693
imp 536 694
all 695
all 696
+ 54 96
= 698 8
+ 681 550
= 700 234
imp 699 701
imp 536 702
all 703
all 704
all 705
spec 566 54 579
spec 706 54 707
spec 697 54 708
spec 692 378 709
spec 687 111 710
mp 517 711 585
= 679 0
s 516
= 714 147
refl 714
law 716
subst 715 516 54 585 717
addS 54 1
law 719
subst 713 714 378 718 720
mp 680 712 721
mp 634 678 722
mp 588 632 723
mp 515 586 724
mp 401 513 725
= 147 398
= 363 390
+ 391 408
= 306 729
= 9 0
+ 729 0
= 307 732
imp 731 733
imp 730 734
= 326 8
= 130 0
= 327 11
imp 737 738
imp 736 739
all 740
+ 345 111
+ 343 742
+ 743 223
= 744 8
+ 744 20
= 746 11
imp 204 747
imp 745 748
all 749
all 750
spec 211 363 284
spec 751 147 752
spec 741 390 753
spec 735 398 754
= 306 0
+ 392 386
+ 375 757
+ 374 758
+ 51 759
+ 393 1
+ 376 761
+ 216 762
+ 391 763
+ 51 764
+ 760 765
+ 759 764
= 767 389
+ 1 1
= 769 1
+ 393 405
+ 376 771
+ 375 772
+ 409 1
+ 377 774
+ 392 775
+ 216 776
+ 773 777
= 778 408
+ 51 773
+ 51 777
+ 780 781
= 782 420
imp 779 783
imp 770 784
+ 409 428
+ 377 786
+ 376 787
+ 432 1
+ 404 789
+ 393 790
+ 392 791
+ 788 792
= 793 8
+ 51 788
+ 51 792
+ 795 796
+ 51 8
= 797 798
imp 794 799
imp 770 800
all 801
= 769 20
+ 432 449
+ 404 804
+ 377 805
+ 453 1
+ 427 807
+ 409 808
+ 393 809
+ 806 810
= 811 8
+ 51 806
+ 51 810
+ 813 814
= 815 234
imp 812 816
imp 803 817
all 818
all 819
+ 453 470
+ 427 821
+ 404 822
+ 823 96
= 824 8
+ 51 823
+ 826 550
= 827 234
imp 825 828
imp 803 829
all 830
all 831
all 832
+ 485 550
= 834 234
imp 228 835
imp 803 836
all 837
all 838
all 839
all 840
spec 504 1 505
spec 841 759 842
spec 833 764 843
spec 820 1 844
spec 802 389 845
spec 785 0 846
spec 3 1 284
mp 770 847 848
+ 758 763
= 850 388
+ 772 776
= 852 407
+ 55 772
+ 51 776
+ 854 855
= 856 520
imp 853 857
imp 517 858
+ 787 791
= 860 8
+ 55 787
+ 51 791
+ 862 863
= 864 442
imp 861 865
imp 517 866
all 867
+ 805 809
= 869 8
+ 55 805
+ 51 809
+ 871 872
= 873 234
imp 870 874
imp 536 875
all 876
all 877
+ 822 96
= 879 8
+ 55 822
+ 881 550
= 882 234
imp 880 883
imp 536 884
all 885
all 886
all 887
spec 566 758 579
spec 888 763 889
spec 878 54 890
spec 868 388 891
spec 859 8 892
mp 517 893 585
+ 757 762
= 895 387
+ 771 775
= 897 406
+ 55 771
+ 51 775
+ 899 900
= 901 591
imp 898 902
imp 517 903
+ 786 790
= 905 8
+ 55 786
+ 51 790
+ 907 908
= 909 442
imp 906 910
imp 517 911
all 912
+ 804 808
= 914 8
+ 55 804
+ 51 808
+ 916 917
= 918 234
imp 915 919
imp 536 920
all 921
all 922
+ 821 96
= 924 8
+ 55 821
+ 926 550
= 927 234
imp 925 928
imp 536 929
all 930
all 931
all 932
spec 566 757 579
spec 933 762 934
spec 923 54 935
spec 913 387 936
spec 904 20 937
mp 517 938 585
+ 386 761
= 940 386
+ 405 774
= 942 405
+ 51 405
+ 55 774
+ 944 945
= 946 637
imp 943 947
imp 403 948
+ 428 789
= 950 8
+ 51 428
+ 55 789
+ 952 953
= 954 442
imp 951 955
imp 403 956
all 957
+ 449 807
= 959 8
+ 51 449
+ 55 807
+ 961 962
= 963 234
imp 960 964
imp 447 965
all 966
all 967
+ 51 470
+ 969 477
= 970 234
imp 664 971
imp 447 972
all 973
all 974
all 975
spec 493 386 506
spec 976 761 977
spec 968 54 978
spec 958 386 979
spec 949 96 980
mp 403 981 512
+ 51 1
+ 681 983
= 984 681
imp 517 985
imp 517 986
= 516 8
= 984 442
imp 988 989
imp 517 990
all 991
= 984 234
imp 988 993
imp 536 994
all 995
all 996
spec 706 1 707
spec 997 54 998
spec 992 54 999
spec 987 111 1000
mp 517 1001 585
mp 517 1002 585
mp 941 982 1003
mp 896 939 1004
mp 851 894 1005
mp 768 849 1006
= 96 765
= 362 760
+ 391 773
= 305 1010
= 111 0
+ 1010 0
= 306 1013
imp 1012 1014
imp 1011 1015
= 325 8
= 224 0
= 326 11
imp 1018 1019
imp 1017 1020
all 1021
= 743 8
+ 743 20
= 1024 11
imp 204 1025
imp 1023 1026
all 1027
all 1028
spec 211 362 284
spec 1029 96 1030
spec 1022 760 1031
spec 1016 765 1032
= 305 0
+ 377 1
+ 392 1035
+ 216 1036
+ 391 1037
+ 51 1038
+ 375 395
+ 374 1040
+ 51 1041
+ 1039 1042
+ 1038 1041
= 1044 759
+ 404 1
+ 393 1046
+ 392 1047
+ 216 1048
+ 376 411
+ 375 1050
+ 1049 1051
= 1052 773
+ 51 1049
+ 51 1051
+ 1054 1055
= 1056 780
imp 1053 1057
imp 770 1058
+ 427 1
+ 409 1060
+ 393 1061
+ 392 1062
+ 377 434
+ 376 1064
+ 1063 1065
= 1066 8
+ 51 1063
+ 51 1065
+ 1068 1069
= 1070 798
imp 1067 1071
imp 770 1072
all 1073
+ 448 1
+ 432 1075
+ 409 1076
+ 393 1077
+ 404 455
+ 377 1079
+ 1078 1080
= 1081 8
+ 51 1078
+ 51 1080
+ 1083 1084
= 1085 234
imp 1082 1086
imp 803 1087
all 1088
all 1089
+ 469 1
+ 453 1091
+ 432 1092
+ 409 1093
+ 1094 96
= 1095 8
+ 51 1094
+ 1097 550
= 1098 234
imp 1096 1099
imp 803 1100
all 1101
all 1102
all 1103
spec 841 1038 842
spec 1104 1041 1105
spec 1090 1 1106
spec 1074 759 1107
spec 1059 0 1108
mp 770 1109 848
+ 1037 1040
= 1111 758
+ 1048 1050
= 1113 772
+ 51 1048
+ 55 1050
+ 1115 1116
= 1117 854
imp 1114 1118
imp 403 1119
+ 1062 1064
= 1121 8
+ 51 1062
+ 55 1064
+ 1123 1124
= 1125 442
imp 1122 1126
imp 403 1127
all 1128
+ 1077 1079
= 1130 8
+ 51 1077
+ 55 1079
+ 1132 1133
= 1134 234
imp 1131 1135
imp 447 1136
all 1137
all 1138
+ 1093 96
= 1140 8
+ 51 1093
+ 1142 477
= 1143 234
imp 1141 1144
imp 447 1145
all 1146
all 1147
all 1148
spec 493 1037 506
spec 1149 1040 1150
spec 1139 54 1151
spec 1129 758 1152
spec 1120 8 1153
mp 403 1154 512
+ 1036 395
= 1156 757
+ 1047 411
= 1158 771
+ 51 1047
+ 55 411
+ 1160 1161
= 1162 899
imp 1159 1163
imp 403 1164
+ 1061 434
= 1166 8
+ 51 1061
+ 55 434
+ 1168 1169
= 1170 442
imp 1167 1171
imp 403 1172
all 1173
+ 1076 455
= 1175 8
+ 51 1076
+ 55 455
+ 1177 1178
= 1179 234
imp 1176 1180
imp 447 1181
all 1182
all 1183
+ 1092 96
= 1185 8
+ 51 1092
+ 1187 477
= 1188 234
imp 1186 1189
imp 447 1190
all 1191
all 1192
all 1193
spec 493 1036 506
spec 1194 395 1195
spec 1184 54 1196
spec 1174 757 1197
spec 1165 20 1198
mp 403 1199 512
+ 1035 394
= 1201 386
+ 1046 410
= 1203 405
+ 51 1046
+ 1205 638
= 1206 944
imp 1204 1207
imp 770 1208
+ 1060 433
= 1210 8
+ 51 1060
+ 1212 647
= 1213 798
imp 1211 1214
imp 770 1215
all 1216
+ 1075 454
= 1218 8
+ 51 1075
+ 1220 656
= 1221 234
imp 1219 1222
imp 803 1223
all 1224
all 1225
+ 1091 96
= 1227 8
+ 51 1091
+ 1229 550
= 1230 234
imp 1228 1231
imp 803 1232
all 1233
all 1234
all 1235
spec 841 1035 842
spec 1236 394 1237
spec 1226 1 1238
spec 1217 386 1239
spec 1209 96 1240
mp 770 1241 848
+ 55 1
+ 1243 682
= 1244 681
imp 403 1245
imp 517 1246
= 402 8
= 1244 442
imp 1248 1249
imp 517 1250
all 1251
= 1244 234
imp 1248 1253
imp 536 1254
all 1255
all 1256
+ 1 96
= 1258 8
+ 1243 550
= 1260 234
imp 1259 1261
imp 536 1262
all 1263
all 1264
all 1265
spec 566 1 579
spec 1266 54 1267
spec 1257 54 1268
spec 1252 54 1269
spec 1247 111 1270
mp 517 1271 585
mp 403 1272 512
mp 1202 1242 1273
mp 1157 1200 1274
mp 1112 1155 1275
mp 1045 1110 1276
= 260 1042
= 111 1039
+ 391 1049
= 224 1280
= 304 0
+ 1280 0
= 305 1283
imp 1282 1284
imp 1281 1285
= 223 8
= 324 0
= 325 11
imp 1288 1289
imp 1287 1290
all 1291
= 343 8
+ 343 20
= 1294 11
imp 204 1295
imp 1293 1296
all 1297
all 1298
spec 211 111 284
spec 1299 260 1300
spec 1292 1039 1301
spec 1286 1042 1302
= 0 1280
= 1280 0
+ 1 111
spec 6 111 284
+ 1 1038
+ 1 1049
= 1309 5
= 1049 0
+ 1 1037
+ 1 1048
= 1313 5
= 1048 0
+ 1 1036
+ 1 1047
= 1317 5
= 1047 0
+ 1 1035
+ 1 1046
= 1321 5
= 1046 0
+ 111 1
add0 111
law 1325
= 1046 2
spec 56 111 284
refl 1035
law 1329
subst 1327 377 111 1328 1330
subst 1323 1324 111 1326 1331
refl 1320
law 1333
subst 1322 1035 111 1332 1334
+ 0 1046
= 1047 1336
spec 52 96 284
refl 1036
law 1339
subst 1337 392 1 1338 1340
subst 1319 1320 1306 1335 1341
subst 1319 1306 111 1307 1342
refl 1316
law 1344
subst 1318 1036 111 1343 1345
+ 0 1047
= 1048 1347
spec 52 20 284
refl 1037
law 1350
subst 1348 216 1 1349 1351
subst 1315 1316 1306 1346 1352
subst 1315 1306 111 1307 1353
refl 1312
law 1355
subst 1314 1037 111 1354 1356
+ 0 1048
= 1049 1358
spec 52 8 284
refl 1038
law 1361
subst 1359 391 1 1360 1362
subst 1311 1312 1306 1357 1363
subst 1311 1306 111 1307 1364
refl 1308
law 1366
subst 1310 1038 111 1365 1367
+ 0 1049
= 1280 1369
spec 52 0 284
refl 1039
law 1372
subst 1370 51 1 1371 1373
subst 1305 1308 1306 1368 1374
subst 1305 1306 111 1307 1375
subst 1304 1039 111 1376 1373
mp 1279 1303 1377
+ 391 1040
+ 51 1379
+ 392 761
+ 216 1381
+ 374 1382
+ 51 1383
+ 1380 1384
+ 1379 1383
= 1386 1041
+ 216 1050
+ 393 774
+ 392 1389
+ 375 1390
+ 1388 1391
= 1392 1051
+ 51 1388
+ 51 1391
+ 1394 1395
= 1396 1055
imp 1393 1397
imp 770 1398
+ 392 1064
+ 409 789
+ 393 1401
+ 376 1402
+ 1400 1403
= 1404 8
+ 51 1400
+ 51 1403
+ 1406 1407
= 1408 798
imp 1405 1409
imp 770 1410
all 1411
+ 393 1079
+ 432 807
+ 409 1414
+ 377 1415
+ 1413 1416
= 1417 8
+ 51 1413
+ 51 1416
+ 1419 1420
= 1421 234
imp 1418 1422
imp 803 1423
all 1424
all 1425
* 1 468
+ 1427 54
+ 453 1428
+ 427 1429
+ 409 1430
+ 1431 96
= 1432 8
+ 51 1431
+ 1434 550
= 1435 234
imp 1433 1436
imp 803 1437
all 1438
all 1439
all 1440
spec 841 1379 842
spec 1441 1383 1442
spec 1426 1 1443
spec 1412 1041 1444
spec 1399 0 1445
mp 770 1446 848
+ 1040 1382
= 1448 1040
+ 1050 1390
= 1450 1050
+ 51 1050
+ 55 1390
+ 1452 1453
= 1454 1116
imp 1451 1455
imp 403 1456
+ 1064 1402
= 1458 8
+ 51 1064
+ 55 1402
+ 1460 1461
= 1462 442
imp 1459 1463
imp 403 1464
all 1465
+ 1079 1415
= 1467 8
+ 51 1079
+ 55 1415
+ 1469 1470
= 1471 234
imp 1468 1472
imp 447 1473
all 1474
all 1475
+ 1430 96
= 1477 8
+ 51 1430
+ 1479 477
= 1480 234
imp 1478 1481
imp 447 1482
all 1483
all 1484
all 1485
spec 493 1040 506
spec 1486 1382 1487
spec 1476 54 1488
spec 1466 1040 1489
spec 1457 8 1490
mp 403 1491 512
+ 395 1381
= 1493 395
+ 411 1389
= 1495 411
+ 51 1389
+ 1161 1497
= 1498 1161
imp 1496 1499
imp 517 1500
+ 434 1401
= 1502 8
+ 51 1401
+ 1169 1504
= 1505 442
imp 1503 1506
imp 517 1507
all 1508
+ 455 1414
= 1510 8
+ 51 1414
+ 1178 1512
= 1513 234
imp 1511 1514
imp 536 1515
all 1516
all 1517
+ 1429 96
= 1519 8
+ 55 1429
+ 1521 550
= 1522 234
imp 1520 1523
imp 536 1524
all 1525
all 1526
all 1527
spec 566 395 579
spec 1528 1381 1529
spec 1518 54 1530
spec 1509 395 1531
spec 1501 20 1532
mp 517 1533 585
+ 394 761
= 1535 394
+ 410 774
= 1537 410
+ 51 774
+ 638 1539
= 1540 638
imp 1538 1541
imp 770 1542
+ 433 789
= 1544 8
+ 51 789
+ 647 1546
= 1547 798
imp 1545 1548
imp 770 1549
all 1550
+ 454 807
= 1552 8
+ 51 807
+ 656 1554
= 1555 234
imp 1553 1556
imp 803 1557
all 1558
all 1559
+ 1428 96
= 1561 8
+ 51 1428
+ 1563 550
= 1564 234
imp 1562 1565
imp 803 1566
all 1567
all 1568
all 1569
spec 841 394 842
spec 1570 761 1571
spec 1560 1 1572
spec 1551 394 1573
spec 1543 96 1574
mp 770 1575 848
+ 682 983
= 1577 682
imp 517 1578
imp 770 1579
= 1577 798
imp 988 1581
imp 770 1582
all 1583
= 1577 234
imp 988 1585
imp 803 1586
all 1587
all 1588
+ 682 550
= 1590 234
imp 699 1591
imp 803 1592
all 1593
all 1594
all 1595
spec 841 54 842
spec 1596 1 1597
spec 1589 1 1598
spec 1584 54 1599
spec 1580 111 1600
mp 770 1601 848
mp 517 1602 585
mp 1536 1576 1603
mp 1494 1534 1604
mp 1449 1492 1605
mp 1387 1447 1606
= 8 1384
= 259 1380
+ 391 1388
= 253 1610
+ 1610 0
= 304 1612
imp 204 1613
imp 1611 1614
= 318 8
= 96 0
= 324 11
imp 1617 1618
imp 1616 1619
all 1620
= 345 8
+ 345 20
= 1623 11
imp 204 1624
imp 1622 1625
all 1626
all 1627
spec 211 259 284
spec 1628 8 1629
spec 1621 1380 1630
spec 1615 1384 1631
= 253 0
+ 375 1381
+ 391 1634
+ 51 1635
+ 51 397
+ 1636 1637
+ 1635 397
= 1639 1379
+ 376 1389
+ 216 1641
+ 1642 413
= 1643 1388
+ 51 1642
+ 51 413
+ 1645 1646
= 1647 1394
imp 1644 1648
imp 770 1649
+ 377 1401
+ 392 1651
+ 1652 436
= 1653 8
+ 51 1652
+ 51 436
+ 1655 1656
= 1657 798
imp 1654 1658
imp 770 1659
all 1660
+ 404 1414
+ 393 1662
+ 1663 457
= 1664 8
+ 51 1663
+ 51 457
+ 1666 1667
= 1668 234
imp 1665 1669
imp 803 1670
all 1671
all 1672
+ 1427 1
+ 453 1674
+ 427 1675
+ 409 1676
+ 1677 96
= 1678 8
+ 51 1677
+ 1680 550
= 1681 234
imp 1679 1682
imp 803 1683
all 1684
all 1685
all 1686
spec 841 1635 842
spec 1687 397 1688
spec 1673 1 1689
spec 1661 1379 1690
spec 1650 0 1691
mp 770 1692 848
+ 1634 396
= 1694 1040
+ 1641 412
= 1696 1050
+ 51 1641
+ 1698 521
= 1699 1452
imp 1697 1700
imp 770 1701
+ 1651 435
= 1703 8
+ 51 1651
+ 1705 530
= 1706 798
imp 1704 1707
imp 770 1708
all 1709
+ 1662 456
= 1711 8
+ 51 1662
+ 1713 540
= 1714 234
imp 1712 1715
imp 803 1716
all 1717
all 1718
+ 1676 96
= 1720 8
+ 51 1676
+ 1722 550
= 1723 234
imp 1721 1724
imp 803 1725
all 1726
all 1727
all 1728
spec 841 1634 842
spec 1729 396 1730
spec 1719 1 1731
spec 1710 1040 1732
spec 1702 8 1733
mp 770 1734 848
+ 1381 395
= 1736 395
+ 1389 411
= 1738 411
+ 55 1389
+ 1740 592
= 1741 1161
imp 1739 1742
imp 517 1743
+ 1401 434
= 1745 8
+ 55 1401
+ 1747 601
= 1748 442
imp 1746 1749
imp 517 1750
all 1751
+ 1414 455
= 1753 8
+ 55 1414
+ 1755 610
= 1756 234
imp 1754 1757
imp 536 1758
all 1759
all 1760
+ 1675 96
= 1762 8
+ 55 1675
+ 1764 550
= 1765 234
imp 1763 1766
imp 536 1767
all 1768
all 1769
all 1770
spec 566 1381 579
spec 1771 395 1772
spec 1761 54 1773
spec 1752 395 1774
spec 1744 20 1775
mp 517 1776 585
+ 761 394
= 1778 394
+ 774 410
= 1780 410
+ 1539 638
= 1782 638
imp 1781 1783
imp 770 1784
+ 789 433
= 1786 8
+ 1546 647
= 1788 798
imp 1787 1789
imp 770 1790
all 1791
+ 807 454
= 1793 8
+ 1554 656
= 1795 234
imp 1794 1796
imp 803 1797
all 1798
all 1799
+ 1674 96
= 1801 8
+ 51 1674
+ 1803 550
= 1804 234
imp 1802 1805
imp 803 1806
all 1807
all 1808
all 1809
spec 841 761 842
spec 1810 394 1811
spec 1800 1 1812
spec 1792 394 1813
spec 1785 96 1814
mp 770 1815 848
+ 983 682
= 1817 682
imp 403 1818
imp 770 1819
= 1817 798
imp 1248 1821
imp 770 1822
all 1823
= 1817 234
imp 1248 1825
imp 803 1826
all 1827
all 1828
+ 983 550
= 1830 234
imp 1259 1831
imp 803 1832
all 1833
all 1834
all 1835
spec 841 1 842
spec 1836 54 1837
spec 1829 1 1838
spec 1824 54 1839
spec 1820 111 1840
mp 770 1841 848
mp 403 1842 512
mp 1779 1816 1843
mp 1737 1777 1844
mp 1695 1735 1845
mp 1640 1693 1846
= 54 1637
= 20 1636
+ 391 1642
= 96 1850
= 54 0
+ 1850 0
= 253 1853
imp 1852 1854
imp 1851 1855
= 111 8
= 318 11
imp 1852 1858
imp 1857 1859
all 1860
= 224 8
+ 224 20
= 1863 11
imp 204 1864
imp 1862 1865
all 1866
all 1867
spec 211 20 284
spec 1868 54 1869
spec 1861 1636 1870
spec 1856 1637 1871
= 0 1850
= 1850 0
+ 1 20
spec 6 20 284
+ 1 1635
+ 1 1642
= 1878 5
= 1642 0
+ 1 1634
+ 1 1641
= 1882 5
= 1641 0
+ 20 1
add0 20
law 1886
+ 20 1381
+ 96 1389
= 1889 97
= 1389 0
add0 1
law 1892
+ 1 761
+ 1 774
= 1895 5
= 774 0
= 774 2
spec 52 111 284
refl 761
law 1900
subst 1898 393 1 1899 1901
subst 1897 769 1 1893 1902
refl 1894
law 1904
subst 1896 761 1 1903 1905
+ 0 774
= 1389 1907
refl 1381
law 1909
subst 1908 392 1 1338 1910
subst 1891 1894 769 1906 1911
subst 1891 769 1 1893 1912
refl 1888
law 1914
subst 1890 1381 1 1913 1915
+ 0 1389
= 1641 1917
spec 56 20 284
refl 1634
law 1920
subst 1918 375 20 1919 1921
subst 1884 1888 1885 1916 1922
subst 1884 1885 20 1887 1923
refl 1881
law 1925
subst 1883 1634 20 1924 1926
+ 0 1641
= 1642 1928
refl 1635
law 1930
subst 1929 391 1 1360 1931
subst 1880 1881 1875 1927 1932
subst 1880 1875 20 1876 1933
refl 1877
law 1935
subst 1879 1635 20 1934 1936
+ 0 1642
= 1850 1938
refl 1636
law 1940
subst 1939 51 1 1371 1941
subst 1874 1877 1875 1937 1942
subst 1874 1875 20 1876 1943
subst 1873 1636 20 1944 1941
mp 1849 1872 1945
= 54 397
+ 391 0
= 54 1948
imp 1852 1949
spec 221 0 284
spec 220 54 1951
spec 1950 397 1952
= 54 396
= 54 217
imp 1852 1955
+ 392 0
= 8 1957
imp 88 1958
all 1959
spec 221 8 284
spec 1960 54 1961
spec 1956 396 1962
= 54 395
= 54 1957
imp 1852 1965
+ 393 0
= 8 1967
imp 88 1968
all 1969
spec 221 20 284
spec 1970 54 1971
spec 1966 395 1972
= 54 394
= 54 1967
imp 1852 1975
+ 409 0
= 8 1977
imp 88 1978
all 1979
spec 221 96 284
spec 1980 54 1981
spec 1976 394 1982
= 54 54
= 54 1977
imp 1852 1985
+ 432 0
= 8 1987
imp 88 1988
all 1989
spec 221 111 284
spec 1990 54 1991
spec 1986 54 1992
refl 54
law 1994
mp 1984 1993 1995
mp 1974 1983 1996
mp 1964 1973 1997
mp 1954 1963 1998
mp 1947 1953 1999
mp 1848 1946 2000
subst 1633 1638 1380 1847 2001
mp 1609 1632 2002
+ 391 1391
= 0 2004
= 2004 0
+ 1 8
spec 6 8 284
+ 1 1383
+ 1 1391
= 2010 5
= 1391 0
+ 8 1
add0 8
law 2014
+ 8 1382
+ 20 1390
= 2017 28
= 1390 0
+ 1 1381
+ 1 1389
= 2021 5
refl 2020
law 2023
subst 2022 1381 1 1913 2024
= 1390 1917
refl 1382
law 2027
subst 2026 216 1 1349 2028
subst 2019 2020 769 2025 2029
subst 2019 769 1 1893 2030
refl 2016
law 2032
subst 2018 1382 1 2031 2033
+ 0 1390
= 1391 2035
spec 56 8 284
refl 1383
law 2038
subst 2036 374 8 2037 2039
subst 2012 2016 2013 2034 2040
subst 2012 2013 8 2015 2041
refl 2009
law 2043
subst 2011 1383 8 2042 2044
+ 0 1391
= 2004 2046
refl 1384
law 2048
subst 2047 51 1 1371 2049
subst 2006 2009 2007 2045 2050
subst 2006 2007 8 2008 2051
subst 2005 1384 8 2052 2049
mp 1608 2003 2053
subst 1282 1385 1042 1607 2054
mp 1278 1378 2055
subst 1034 1043 760 1277 2056
mp 1009 1033 2057
+ 391 777
= 0 2059
= 2059 0
spec 6 96 284
+ 1 764
+ 1 777
= 2064 5
= 777 0
+ 1 763
+ 1 776
= 2068 5
= 776 0
+ 1 762
+ 1 775
= 2072 5
= 775 0
+ 96 1
add0 96
law 2076
+ 96 761
+ 111 774
= 2079 112
refl 2078
law 2081
subst 2080 761 1 1903 2082
= 775 1907
spec 56 96 284
refl 762
law 2086
subst 2084 376 96 2085 2087
subst 2074 2078 2075 2083 2088
subst 2074 2075 96 2077 2089
refl 2071
law 2091
subst 2073 762 96 2090 2092
+ 0 775
= 776 2094
refl 763
law 2096
subst 2095 216 1 1349 2097
subst 2070 2071 1258 2093 2098
subst 2070 1258 96 2062 2099
refl 2067
law 2101
subst 2069 763 96 2100 2102
+ 0 776
= 777 2104
refl 764
law 2106
subst 2105 391 1 1360 2107
subst 2066 2067 1258 2103 2108
subst 2066 1258 96 2062 2109
refl 2063
law 2111
subst 2065 764 96 2110 2112
+ 0 777
= 2059 2114
refl 765
law 2116
subst 2115 51 1 1371 2117
subst 2061 2063 1258 2113 2118
subst 2061 1258 96 2062 2119
subst 2060 765 96 2120 2117
mp 1008 2058 2121
subst 756 766 390 1007 2122
mp 728 755 2123
+ 54 8
= 2125 0
+ 391 1382
+ 55 2127
+ 1637 2128
+ 397 2127
= 2130 397
+ 216 1390
+ 413 2132
= 2133 413
+ 55 2132
+ 1646 2135
= 2136 421
imp 2134 2137
imp 403 2138
+ 392 1402
+ 436 2140
= 2141 8
+ 55 2140
+ 1656 2143
= 2144 442
imp 2142 2145
imp 403 2146
all 2147
+ 393 1415
+ 457 2149
= 2150 8
+ 55 2149
+ 1667 2152
= 2153 234
imp 2151 2154
imp 447 2155
all 2156
all 2157
+ 432 1429
+ 409 2159
+ 2160 96
= 2161 8
+ 51 2160
+ 2163 477
= 2164 234
imp 2162 2165
imp 447 2166
all 2167
all 2168
all 2169
spec 493 397 506
spec 2170 2127 2171
spec 2158 54 2172
spec 2148 397 2173
spec 2139 0 2174
mp 403 2175 512
+ 396 1382
= 2177 396
+ 412 1390
= 2179 412
+ 51 1390
+ 521 2181
= 2182 521
imp 2180 2183
imp 770 2184
+ 435 1402
= 2186 8
+ 51 1402
+ 530 2188
= 2189 798
imp 2187 2190
imp 770 2191
all 2192
+ 456 1415
= 2194 8
+ 51 1415
+ 540 2196
= 2197 234
imp 2195 2198
imp 803 2199
all 2200
all 2201
+ 2159 96
= 2203 8
+ 51 2159
+ 2205 550
= 2206 234
imp 2204 2207
imp 803 2208
all 2209
all 2210
all 2211
spec 841 396 842
spec 2212 1382 2213
spec 2202 1 2214
spec 2193 396 2215
spec 2185 8 2216
mp 770 2217 848
+ 592 1497
= 2219 592
imp 1496 2220
imp 770 2221
+ 601 1504
= 2223 798
imp 1503 2224
imp 770 2225
all 2226
+ 610 1512
= 2228 234
imp 1511 2229
imp 803 2230
all 2231
all 2232
+ 51 1429
+ 2234 550
= 2235 234
imp 1520 2236
imp 803 2237
all 2238
all 2239
all 2240
spec 841 395 842
spec 2241 1381 2242
spec 2233 1 2243
spec 2227 395 2244
spec 2222 20 2245
mp 770 2246 848
mp 1494 2247 1604
mp 2178 2218 2248
mp 2131 2176 2249
= 0 2128
+ 391 413
= 54 2252
+ 2252 0
= 2125 2254
imp 88 2255
imp 2253 2256
= 54 8
+ 54 20
= 2259 11
imp 204 2260
imp 2258 2261
all 2262
all 2263
spec 211 54 284
spec 2264 0 2265
spec 2263 1637 2266
spec 2257 2128 2267
mp 1848 2268 2000
+ 374 2132
= 0 2270
= 2270 0
add0 0
law 2273
+ 0 2127
+ 8 2132
= 2276 11
= 2132 0
+ 1 1382
+ 1 1390
= 2280 5
refl 2279
law 2282
subst 2281 1382 1 2031 2283
= 2132 2035
refl 2127
law 2286
subst 2285 391 1 1360 2287
subst 2278 2279 769 2284 2288
subst 2278 769 1 1893 2289
refl 2275
law 2291
subst 2277 2127 1 2290 2292
+ 0 2132
= 2270 2294
spec 56 0 284
refl 2128
law 2297
subst 2295 55 0 2296 2298
subst 2272 2275 2 2293 2299
subst 2272 2 0 2274 2300
subst 2271 2128 0 2301 2298
mp 2251 2269 2302
subst 2126 2129 398 2250 2303
spec 214 0 284
subst 731 213 398 2304 2305
mp 727 2124 2306
subst 385 399 383 726 2307
refl 364
law 2309
subst 384 364 383 2308 2310
+ 51 2127
+ 383 2312
+ 382 2127
= 2314 382
+ 418 2132
= 2316 418
+ 51 2132
+ 423 2318
= 2319 423
imp 2317 2320
imp 517 2321
+ 427 378
+ 404 2323
+ 377 2324
+ 376 2325
+ 2326 2140
= 2327 8
+ 55 2326
+ 51 2140
+ 2329 2330
= 2331 442
imp 2328 2332
imp 517 2333
all 2334
+ 448 378
+ 427 2336
+ 404 2337
+ 377 2338
+ 2339 2149
= 2340 8
+ 55 2339
+ 51 2149
+ 2342 2343
= 2344 234
imp 2341 2345
imp 536 2346
all 2347
all 2348
+ 469 378
+ 448 2350
+ 427 2351
+ 404 2352
+ 2353 96
= 2354 8
+ 55 2353
+ 2356 550
= 2357 234
imp 2355 2358
imp 536 2359
all 2360
all 2361
all 2362
spec 566 382 579
spec 2363 2127 2364
spec 2349 54 2365
spec 2335 382 2366
spec 2322 0 2367
mp 517 2368 585
+ 381 1382
= 2370 381
+ 417 1390
= 2372 417
+ 523 2181
= 2374 523
imp 2373 2375
imp 517 2376
+ 2325 1402
= 2378 8
+ 55 2325
+ 2380 2188
= 2381 442
imp 2379 2382
imp 517 2383
all 2384
+ 2338 1415
= 2386 8
+ 55 2338
+ 2388 2196
= 2389 234
imp 2387 2390
imp 536 2391
all 2392
all 2393
+ 2352 96
= 2395 8
+ 55 2352
+ 2397 550
= 2398 234
imp 2396 2399
imp 536 2400
all 2401
all 2402
all 2403
spec 566 381 579
spec 2404 1382 2405
spec 2394 54 2406
spec 2385 381 2407
spec 2377 8 2408
mp 517 2409 585
+ 380 1381
= 2411 380
+ 416 1389
= 2413 416
+ 594 1497
= 2415 594
imp 2414 2416
imp 517 2417
+ 2324 1401
= 2419 8
+ 55 2324
+ 2421 1504
= 2422 442
imp 2420 2423
imp 517 2424
all 2425
+ 2337 1414
= 2427 8
+ 55 2337
+ 2429 1512
= 2430 234
imp 2428 2431
imp 536 2432
all 2433
all 2434
+ 2351 96
= 2436 8
+ 55 2351
+ 2438 550
= 2439 234
imp 2437 2440
imp 536 2441
all 2442
all 2443
all 2444
spec 566 380 579
spec 2445 1381 2446
spec 2435 54 2447
spec 2426 380 2448
spec 2418 20 2449
mp 517 2450 585
+ 379 761
= 2452 379
+ 415 774
= 2454 415
+ 640 1539
= 2456 640
imp 2455 2457
imp 517 2458
+ 2323 789
= 2460 8
+ 55 2323
+ 2462 1546
= 2463 442
imp 2461 2464
imp 517 2465
all 2466
+ 2336 807
= 2468 8
+ 55 2336
+ 2470 1554
= 2471 234
imp 2469 2472
imp 536 2473
all 2474
all 2475
+ 2350 96
= 2477 8
+ 55 2350
+ 2479 550
= 2480 234
imp 2478 2481
imp 536 2482
all 2483
all 2484
all 2485
spec 566 379 579
spec 2486 761 2487
spec 2476 54 2488
spec 2467 379 2489
spec 2459 96 2490
mp 517 2491 585
+ 378 1
= 2493 378
+ 684 983
= 2495 684
imp 2494 2496
imp 517 2497
= 2493 8
= 2495 442
imp 2499 2500
imp 517 2501
all 2502
= 2495 234
imp 2499 2504
imp 536 2505
all 2506
all 2507
+ 378 96
= 2509 8
+ 684 550
= 2511 234
imp 2510 2512
imp 536 2513
all 2514
all 2515
all 2516
spec 566 378 579
spec 2517 1 2518
spec 2508 54 2519
spec 2503 378 2520
spec 2498 111 2521
mp 517 2522 585
spec 3 378 284
mp 2494 2523 2524
mp 2453 2492 2525
mp 2412 2451 2526
mp 2371 2410 2527
mp 2315 2369 2528
= 1 2312
= 365 383
+ 374 418
= 294 2532
= 1 0
+ 2532 0
= 372 2535
imp 2534 2536
imp 2533 2537
= 322 8
+ 322 1
= 2540 11
imp 2534 2541
imp 2539 2542
all 2543
= 349 8
+ 349 20
= 2546 11
imp 204 2547
imp 2545 2548
all 2549
all 2550
spec 211 365 284
spec 2551 1 2552
spec 2544 383 2553
spec 2538 2312 2554
= 294 0
+ 54 302
+ 54 293
= 2558 0
+ 55 389
+ 1637 2560
+ 397 389
= 2562 382
+ 413 408
= 2564 418
+ 55 408
+ 1646 2566
= 2567 423
imp 2565 2568
imp 403 2569
+ 436 431
= 2571 8
+ 55 431
+ 1656 2573
= 2574 442
imp 2572 2575
imp 403 2576
all 2577
+ 457 452
= 2579 8
+ 55 452
+ 1667 2581
= 2582 234
imp 2580 2583
imp 447 2584
all 2585
all 2586
spec 2170 389 2171
spec 2587 54 2588
spec 2578 382 2589
spec 2570 0 2590
mp 403 2591 512
+ 396 388
= 2593 381
+ 412 407
= 2595 417
+ 521 520
= 2597 523
imp 2596 2598
imp 403 2599
+ 435 430
= 2601 8
+ 530 529
= 2603 442
imp 2602 2604
imp 403 2605
all 2606
+ 456 451
= 2608 8
+ 540 539
= 2610 234
imp 2609 2611
imp 447 2612
all 2613
all 2614
+ 2205 477
= 2616 234
imp 2204 2617
imp 447 2618
all 2619
all 2620
all 2621
spec 493 396 506
spec 2622 388 2623
spec 2615 54 2624
spec 2607 381 2625
spec 2600 8 2626
mp 403 2627 512
+ 395 387
= 2629 380
+ 411 406
= 2631 416
+ 592 591
= 2633 594
imp 2632 2634
imp 403 2635
+ 434 429
= 2637 8
+ 601 600
= 2639 442
imp 2638 2640
imp 403 2641
all 2642
+ 455 450
= 2644 8
+ 610 609
= 2646 234
imp 2645 2647
imp 447 2648
all 2649
all 2650
+ 2234 477
= 2652 234
imp 1520 2653
imp 447 2654
all 2655
all 2656
all 2657
spec 493 395 506
spec 2658 387 2659
spec 2651 54 2660
spec 2643 380 2661
spec 2636 20 2662
mp 403 2663 512
+ 394 386
= 2665 379
+ 410 405
= 2667 415
+ 638 637
= 2669 640
imp 2668 2670
imp 403 2671
+ 433 428
= 2673 8
+ 647 646
= 2675 442
imp 2674 2676
imp 403 2677
all 2678
+ 454 449
= 2680 8
+ 656 655
= 2682 234
imp 2681 2683
imp 447 2684
all 2685
all 2686
+ 1563 477
= 2688 234
imp 1562 2689
imp 447 2690
all 2691
all 2692
all 2693
spec 493 394 506
spec 2694 386 2695
spec 2687 54 2696
spec 2679 379 2697
spec 2672 96 2698
mp 403 2699 512
+ 682 681
= 2701 684
imp 680 2702
imp 403 2703
= 2701 442
imp 688 2705
imp 403 2706
all 2707
= 2701 234
imp 688 2709
imp 447 2710
all 2711
all 2712
+ 682 477
= 2714 234
imp 699 2715
imp 447 2716
all 2717
all 2718
all 2719
spec 493 54 506
spec 2720 54 2721
spec 2713 54 2722
spec 2708 378 2723
spec 2704 111 2724
mp 403 2725 512
mp 680 2726 721
mp 2666 2700 2727
mp 2630 2664 2728
mp 2594 2628 2729
mp 2563 2592 2730
= 302 2560
= 293 0
= 2558 2254
imp 2733 2734
imp 2253 2735
= 321 0
+ 54 321
= 2738 11
imp 2737 2739
imp 2258 2740
all 2741
spec 2264 302 2265
spec 2742 1637 2743
spec 2736 2560 2744
mp 1848 2745 2000
+ 391 388
+ 55 2747
+ 2748 1384
+ 2747 1383
= 2750 389
+ 216 407
+ 2752 1391
= 2753 408
+ 55 2752
+ 2755 1395
= 2756 2566
imp 2754 2757
imp 517 2758
+ 392 430
+ 2760 1403
= 2761 8
+ 55 2760
+ 2763 1407
= 2764 442
imp 2762 2765
imp 517 2766
all 2767
+ 393 451
+ 2769 1416
= 2770 8
+ 55 2769
+ 2772 1420
= 2773 234
imp 2771 2774
imp 536 2775
all 2776
all 2777
+ 409 472
+ 2779 96
= 2780 8
+ 55 2779
+ 2782 550
= 2783 234
imp 2781 2784
imp 536 2785
all 2786
all 2787
all 2788
spec 566 2747 579
spec 2789 1383 2790
spec 2778 54 2791
spec 2768 389 2792
spec 2759 0 2793
mp 517 2794 585
+ 388 1382
= 2796 388
+ 407 1390
= 2798 407
+ 51 407
+ 2800 1453
= 2801 520
imp 2799 2802
imp 403 2803
+ 430 1402
= 2805 8
+ 51 430
+ 2807 1461
= 2808 442
imp 2806 2809
imp 403 2810
all 2811
+ 451 1415
= 2813 8
+ 51 451
+ 2815 1470
= 2816 234
imp 2814 2817
imp 447 2818
all 2819
all 2820
+ 51 472
+ 2822 477
= 2823 234
imp 548 2824
imp 447 2825
all 2826
all 2827
all 2828
spec 493 388 506
spec 2829 1382 2830
spec 2821 54 2831
spec 2812 388 2832
spec 2804 8 2833
mp 403 2834 512
+ 387 1381
= 2836 387
+ 406 1389
= 2838 406
+ 591 1497
= 2840 591
imp 2839 2841
imp 517 2842
+ 429 1401
= 2844 8
+ 600 1504
= 2846 442
imp 2845 2847
imp 517 2848
all 2849
+ 450 1414
= 2851 8
+ 609 1512
= 2853 234
imp 2852 2854
imp 536 2855
all 2856
all 2857
spec 626 1381 627
spec 2858 54 2859
spec 2850 387 2860
spec 2843 20 2861
mp 517 2862 585
+ 637 1539
= 2864 637
imp 943 2865
imp 517 2866
+ 646 1546
= 2868 442
imp 951 2869
imp 517 2870
all 2871
+ 655 1554
= 2873 234
imp 960 2874
imp 536 2875
all 2876
all 2877
spec 672 761 673
spec 2878 54 2879
spec 2872 386 2880
spec 2867 96 2881
mp 517 2882 585
mp 941 2883 1003
mp 2837 2863 2884
mp 2797 2835 2885
mp 2751 2795 2886
= 301 2748
+ 374 2752
= 292 2889
+ 2889 0
= 293 2891
imp 204 2892
imp 2890 2893
= 320 8
= 321 11
imp 1617 2896
imp 2895 2897
all 2898
= 347 8
+ 347 20
= 2901 11
imp 204 2902
imp 2900 2903
all 2904
all 2905
spec 211 301 284
spec 2906 8 2907
spec 2899 2748 2908
spec 2894 1384 2909
= 292 0
+ 376 1035
+ 216 2912
+ 391 2913
+ 51 2914
+ 55 1379
+ 2915 2916
+ 2914 1379
= 2918 2747
+ 377 1046
+ 392 2920
+ 216 2921
+ 2922 1388
= 2923 2752
+ 51 2922
+ 55 1388
+ 2925 2926
= 2927 2755
imp 2924 2928
imp 403 2929
+ 404 1060
+ 393 2931
+ 392 2932
+ 2933 1400
= 2934 8
+ 51 2933
+ 55 1400
+ 2936 2937
= 2938 442
imp 2935 2939
imp 403 2940
all 2941
+ 427 1075
+ 409 2943
+ 393 2944
+ 2945 1413
= 2946 8
+ 51 2945
+ 55 1413
+ 2948 2949
= 2950 234
imp 2947 2951
imp 447 2952
all 2953
all 2954
+ 448 1091
+ 432 2956
+ 409 2957
+ 2958 96
= 2959 8
+ 51 2958
+ 2961 477
= 2962 234
imp 2960 2963
imp 447 2964
all 2965
all 2966
all 2967
spec 493 2914 506
spec 2968 1379 2969
spec 2955 54 2970
spec 2942 2747 2971
spec 2930 0 2972
mp 403 2973 512
+ 2913 1040
= 2975 388
+ 2921 1050
= 2977 407
+ 51 2921
+ 2979 1452
= 2980 2800
imp 2978 2981
imp 770 2982
+ 2932 1064
= 2984 8
+ 51 2932
+ 2986 1460
= 2987 798
imp 2985 2988
imp 770 2989
all 2990
+ 2944 1079
= 2992 8
+ 51 2944
+ 2994 1469
= 2995 234
imp 2993 2996
imp 803 2997
all 2998
all 2999
+ 2957 96
= 3001 8
+ 51 2957
+ 3003 550
= 3004 234
imp 3002 3005
imp 803 3006
all 3007
all 3008
all 3009
spec 841 2913 842
spec 3010 1040 3011
spec 3000 1 3012
spec 2991 388 3013
spec 2983 8 3014
mp 770 3015 848
+ 2912 395
= 3017 387
+ 2920 411
= 3019 406
+ 51 2920
+ 3021 1161
= 3022 591
imp 3020 3023
imp 403 3024
+ 2931 434
= 3026 8
+ 51 2931
+ 3028 1169
= 3029 442
imp 3027 3030
imp 403 3031
all 3032
+ 2943 455
= 3034 8
+ 51 2943
+ 3036 1178
= 3037 234
imp 3035 3038
imp 447 3039
all 3040
all 3041
+ 2956 96
= 3043 8
+ 51 2956
+ 3045 477
= 3046 234
imp 3044 3047
imp 447 3048
all 3049
all 3050
all 3051
spec 493 2912 506
spec 3052 395 3053
spec 3042 54 3054
spec 3033 387 3055
spec 3025 20 3056
mp 403 3057 512
+ 55 1046
+ 3059 638
= 3060 637
imp 1204 3061
imp 517 3062
+ 55 1060
+ 3064 647
= 3065 442
imp 1211 3066
imp 517 3067
all 3068
+ 55 1075
+ 3070 656
= 3071 234
imp 1219 3072
imp 536 3073
all 3074
all 3075
+ 55 1091
+ 3077 550
= 3078 234
imp 1228 3079
imp 536 3080
all 3081
all 3082
all 3083
spec 566 1035 579
spec 3084 394 3085
spec 3076 54 3086
spec 3069 386 3087
spec 3063 96 3088
mp 517 3089 585
mp 1202 3090 1273
mp 3018 3058 3091
mp 2976 3016 3092
mp 2919 2974 3093
= 274 2916
= 300 2915
+ 391 2922
= 290 3097
= 291 0
+ 3097 0
= 292 3100
imp 3099 3101
imp 3098 3102
= 317 8
= 319 0
= 320 11
imp 3105 3106
imp 3104 3107
all 3108
= 344 8
+ 344 20
= 3111 11
imp 204 3112
imp 3110 3113
all 3114
all 3115
spec 211 300 284
spec 3116 274 3117
spec 3109 2915 3118
spec 3103 2916 3119
= 290 0
+ 765 1039
+ 764 1038
= 3123 2914
+ 777 1049
= 3125 2922
+ 781 1054
= 3127 2925
imp 3126 3128
imp 770 3129
+ 792 1063
= 3131 8
+ 796 1068
= 3133 798
imp 3132 3134
imp 770 3135
all 3136
+ 810 1078
= 3138 8
+ 814 1083
= 3140 234
imp 3139 3141
imp 803 3142
all 3143
all 3144
+ 448 1674
+ 432 3146
+ 409 3147
+ 3148 96
= 3149 8
+ 51 3148
+ 3151 550
= 3152 234
imp 3150 3153
imp 803 3154
all 3155
all 3156
all 3157
spec 841 764 842
spec 3158 1038 3159
spec 3145 1 3160
spec 3137 2914 3161
spec 3130 0 3162
mp 770 3163 848
+ 763 1037
= 3165 2913
+ 776 1048
= 3167 2921
+ 855 1115
= 3169 2979
imp 3168 3170
imp 770 3171
+ 791 1062
= 3173 8
+ 863 1123
= 3175 798
imp 3174 3176
imp 770 3177
all 3178
+ 809 1077
= 3180 8
+ 872 1132
= 3182 234
imp 3181 3183
imp 803 3184
all 3185
all 3186
+ 3147 96
= 3188 8
+ 51 3147
+ 3190 550
= 3191 234
imp 3189 3192
imp 803 3193
all 3194
all 3195
all 3196
spec 841 763 842
spec 3197 1037 3198
spec 3187 1 3199
spec 3179 2913 3200
spec 3172 8 3201
mp 770 3202 848
+ 762 1036
= 3204 2912
+ 775 1047
= 3206 2920
+ 900 1160
= 3208 3021
imp 3207 3209
imp 770 3210
+ 790 1061
= 3212 8
+ 908 1168
= 3214 798
imp 3213 3215
imp 770 3216
all 3217
+ 808 1076
= 3219 8
+ 917 1177
= 3221 234
imp 3220 3222
imp 803 3223
all 3224
all 3225
+ 3146 96
= 3227 8
+ 51 3146
+ 3229 550
= 3230 234
imp 3228 3231
imp 803 3232
all 3233
all 3234
all 3235
spec 841 762 842
spec 3236 1036 3237
spec 3226 1 3238
spec 3218 2912 3239
spec 3211 20 3240
mp 770 3241 848
+ 761 1035
= 3243 1035
+ 774 1046
= 3245 1046
+ 945 1205
= 3247 3059
imp 3246 3248
imp 517 3249
+ 789 1060
= 3251 8
+ 953 1212
= 3253 442
imp 3252 3254
imp 517 3255
all 3256
+ 807 1075
= 3258 8
+ 962 1220
= 3260 234
imp 3259 3261
imp 536 3262
all 3263
all 3264
+ 55 1674
+ 3266 550
= 3267 234
imp 1802 3268
imp 536 3269
all 3270
all 3271
all 3272
spec 566 761 579
spec 3273 1035 3274
spec 3265 54 3275
spec 3257 1035 3276
spec 3250 96 3277
mp 517 3278 585
+ 983 1243
= 3280 1243
imp 770 3281
imp 403 3282
= 769 8
= 3280 442
imp 3284 3285
imp 403 3286
all 3287
= 3280 234
imp 3284 3289
imp 447 3290
all 3291
all 3292
+ 983 477
= 3294 234
imp 1259 3295
imp 447 3296
all 3297
all 3298
all 3299
spec 493 1 506
spec 3300 1 3301
spec 3293 54 3302
spec 3288 1 3303
spec 3283 111 3304
mp 403 3305 512
mp 770 3306 848
mp 3244 3279 3307
mp 3205 3242 3308
mp 3166 3203 3309
mp 3124 3164 3310
= 111 2059
+ 2059 0
= 290 3313
imp 1018 3314
imp 3312 3315
= 223 0
= 317 11
imp 3317 3318
imp 1862 3319
all 3320
+ 223 20
= 3322 11
imp 204 3323
imp 1287 3324
all 3325
all 3326
spec 211 96 284
spec 3327 111 3328
spec 3321 765 3329
spec 3316 1039 3330
mp 1008 3331 2121
mp 1279 3332 1377
subst 3121 3122 2915 3311 3333
mp 3096 3120 3334
+ 1380 2128
+ 1379 2127
= 3337 1379
+ 1388 2132
= 3339 1388
+ 1394 2135
= 3341 2926
imp 3340 3342
imp 403 3343
+ 1400 2140
= 3345 8
+ 1406 2143
= 3347 442
imp 3346 3348
imp 403 3349
all 3350
+ 1413 2149
= 3352 8
+ 1419 2152
= 3354 234
imp 3353 3355
imp 447 3356
all 3357
all 3358
+ 1434 477
= 3360 234
imp 1433 3361
imp 447 3362
all 3363
all 3364
all 3365
spec 493 1379 506
spec 3366 2127 3367
spec 3359 54 3368
spec 3351 1379 3369
spec 3344 0 3370
mp 403 3371 512
+ 1452 2181
= 3373 1452
imp 1451 3374
imp 770 3375
+ 1460 2188
= 3377 798
imp 1459 3378
imp 770 3379
all 3380
+ 1469 2196
= 3382 234
imp 1468 3383
imp 803 3384
all 3385
all 3386
+ 1479 550
= 3388 234
imp 1478 3389
imp 803 3390
all 3391
all 3392
all 3393
spec 841 1040 842
spec 3394 1382 3395
spec 3387 1 3396
spec 3381 1040 3397
spec 3376 8 3398
mp 770 3399 848
mp 1449 3400 1605
mp 3338 3372 3401
= 291 1612
imp 88 3403
imp 1611 3404
= 319 11
imp 204 3406
imp 1616 3407
all 3408
spec 1628 0 1629
spec 3409 1380 3410
spec 3405 2128 3411
mp 1609 3412 2002
mp 2251 3413 2302
subst 3099 3336 2916 3402 3414
mp 3095 3335 3415
subst 2911 2917 2748 3094 3416
mp 2888 2910 3417
mp 1608 3418 2053
subst 2733 2749 2560 2887 3419
mp 2732 2746 3420
subst 2559 2561 383 2731 3421
spec 214 302 284
subst 2556 2557 383 3422 3423
mp 2531 2555 3424
= 1 2127
= 1 1948
imp 2534 3427
spec 220 1 1951
spec 3428 2127 3429
= 1 1382
= 1 217
imp 2534 3432
spec 1960 1 1961
spec 3433 1382 3434
= 1 1381
= 1 1957
imp 2534 3437
spec 1970 1 1971
spec 3438 1381 3439
= 1 761
= 1 1967
imp 2534 3442
spec 1980 1 1981
spec 3443 761 3444
= 1 1
= 1 1977
imp 2534 3447
spec 1990 1 1991
spec 3448 1 3449
refl 1
law 3451
mp 3446 3450 3452
mp 3441 3445 3453
mp 3436 3440 3454
mp 3431 3435 3455
mp 3426 3430 3456
mp 2530 3425 3457
subst 373 2313 383 2529 3458
subst 373 383 364 2311 3459
mp 370 371 3460
intro 3461
mp 316 368 3462
+ 306 0
= 3464 292
imp 3465 83
all 3466
imp 3467 83
+ 326 0
= 3469 320
imp 3470 83
all 3471
imp 3472 83
+ 320 8
= 332 3474
imp 3475 83
all 3476
imp 3477 83
imp 166 3478
imp 3473 3479
+ 744 0
= 3481 347
imp 3482 83
all 3483
imp 3484 83
+ 746 0
+ 347 8
= 3486 3487
imp 3488 83
all 3489
imp 3490 83
imp 92 3491
imp 3485 3492
all 3493
+ 223 54
+ 3495 224
+ 468 3496
+ 3497 343
+ 3498 0
= 3499 96
imp 3500 83
all 3501
imp 3502 83
+ 3498 20
+ 3504 0
= 3505 119
imp 3506 83
all 3507
imp 3508 83
imp 92 3509
imp 3503 3510
all 3511
all 3512
spec 128 363 284
spec 3513 301 3514
spec 3494 147 3515
spec 3480 8 3516
= 112 291
imp 3518 83
all 3519
imp 3520 83
+ 305 0
= 3522 290
imp 3523 83
all 3524
imp 3525 83
+ 325 0
= 3527 317
imp 3528 83
all 3529
imp 3530 83
= 263 8
imp 3532 83
all 3533
imp 3534 83
+ 317 8
= 3469 3536
imp 3537 83
all 3538
imp 3539 83
imp 3535 3540
imp 3531 3541
+ 743 0
= 3543 344
imp 3544 83
all 3545
imp 3546 83
+ 1024 0
+ 344 8
= 3548 3549
imp 3550 83
all 3551
imp 3552 83
imp 92 3553
imp 3547 3554
all 3555
+ 3497 0
= 3557 96
imp 3558 83
all 3559
imp 3560 83
+ 3497 20
+ 3562 0
= 3563 119
imp 3564 83
all 3565
imp 3566 83
imp 92 3567
imp 3561 3568
all 3569
all 3570
spec 128 362 284
spec 3571 300 3572
spec 3556 96 3573
spec 3542 274 3574
+ 304 0
= 3576 224
imp 3577 83
all 3578
imp 3579 83
= 263 111
imp 3581 83
all 3582
imp 3583 83
+ 223 0
= 3585 224
imp 3586 83
all 3587
imp 3588 83
+ 324 0
= 3590 8
imp 3591 83
all 3592
imp 3593 83
+ 224 8
= 3527 3595
imp 3596 83
all 3597
imp 3598 83
imp 3594 3599
imp 3589 3600
+ 343 0
= 3602 223
imp 3603 83
all 3604
imp 3605 83
+ 1294 0
+ 223 8
= 3607 3608
imp 3609 83
all 3610
imp 3611 83
imp 92 3612
imp 3606 3613
all 3614
+ 468 0
= 3616 96
imp 3617 83
all 3618
imp 3619 83
+ 468 20
+ 3621 0
= 3622 119
imp 3623 83
all 3624
imp 3625 83
imp 92 3626
imp 3620 3627
all 3628
all 3629
spec 128 111 284
spec 3630 96 3631
spec 3615 260 3632
spec 3601 111 3633
= 111 96
= 3585 8
imp 3636 83
all 3637
imp 3638 83
imp 1018 3639
spec 94 111 284
spec 3640 96 3641
mp 3635 3642 284
mp 3584 3634 3643
imp 1282 3594
spec 94 260 284
spec 3645 111 3646
mp 261 3647 284
mp 3580 3644 3648
mp 3526 3575 3649
= 96 274
imp 1012 3535
spec 94 96 284
spec 3652 274 3653
= 0 291
refl 274
law 3656
subst 3655 274 96 284 3657
mp 3651 3654 3658
mp 3521 3650 3659
mp 3468 3517 3660
mp 195 3661 284
mp 312 3463 3662
mp 299 303 3663
intro 3664
mp 287 289 3665
mp 92 286 3666
s 96
+ 3668 0
= 3669 8
imp 3670 83
all 3671
imp 3672 83
imp 3673 83
imp 3674 187
spec 201 8 284
spec 3675 0 3676
+ 306 8
s 3678
+ 3679 0
= 3680 3678
imp 3681 83
all 3682
imp 3683 83
+ 363 0
spec 143 3685 284
+ 292 130
+ 3687 0
= 3688 3678
imp 3689 83
all 3690
imp 3691 83
= 3680 3687
imp 3693 83
all 3694
imp 3695 83
+ 326 20
s 3697
+ 3698 0
+ 320 3668
= 3699 3700
imp 3701 83
all 3702
imp 3703 83
+ 3700 0
= 3705 8
imp 3706 83
all 3707
imp 3708 83
= 3699 8
imp 3710 83
all 3711
imp 3712 83
imp 3709 3713
imp 3704 3714
+ 744 96
s 3716
+ 3717 0
= 3718 20
imp 3719 83
all 3720
imp 3721 83
= 3718 8
imp 3723 83
all 3724
imp 3725 83
imp 92 3726
imp 3722 3727
all 3728
+ 301 9
s 3685
spec 109 3731 284
spec 3729 3730 3732
spec 3715 3685 3733
+ 3731 1
= 3735 3730
spec 3694 1 284
+ 3679 1
= 3738 0
= 0 3687
= 3687 0
+ 374 396
+ 51 3742
+ 2748 3743
+ 2747 3742
= 3745 382
+ 375 412
+ 2752 3747
= 3748 418
+ 51 3747
+ 2755 3750
= 3751 423
imp 3749 3752
imp 517 3753
+ 376 435
+ 2760 3755
= 3756 8
+ 51 3755
+ 2763 3758
= 3759 442
imp 3757 3760
imp 517 3761
all 3762
+ 377 456
+ 2769 3764
= 3765 8
+ 51 3764
+ 2772 3767
= 3768 234
imp 3766 3769
imp 536 3770
all 3771
all 3772
spec 2789 3742 2790
spec 3773 54 3774
spec 3763 382 3775
spec 3754 0 3776
mp 517 3777 585
+ 55 412
+ 2800 3779
= 3780 523
imp 519 3781
imp 403 3782
+ 55 435
+ 2807 3784
= 3785 442
imp 528 3786
imp 403 3787
all 3788
+ 55 456
+ 2815 3790
= 3791 234
imp 538 3792
imp 447 3793
all 3794
all 3795
spec 2829 396 2830
spec 3796 54 3797
spec 3789 381 3798
spec 3783 8 3799
mp 403 3800 512
mp 515 3801 724
mp 3746 3778 3802
= 9 3743
= 3687 2891
imp 737 3805
imp 2890 3806
= 3668 0
= 3700 11
imp 3808 3809
imp 2895 3810
all 3811
spec 2906 9 2907
spec 3812 2748 3813
spec 3807 3743 3814
mp 2888 3815 3417
= 2259 0
+ 1637 1384
+ 397 1383
= 3819 3742
+ 413 1391
= 3821 3747
+ 1646 1395
= 3823 3750
imp 3822 3824
imp 770 3825
+ 436 1403
= 3827 8
+ 1656 1407
= 3829 798
imp 3828 3830
imp 770 3831
all 3832
+ 457 1416
= 3834 8
+ 1667 1420
= 3836 234
imp 3835 3837
imp 803 3838
all 3839
all 3840
+ 2163 550
= 3842 234
imp 2162 3843
imp 803 3844
all 3845
all 3846
all 3847
spec 841 397 842
spec 3848 1383 3849
spec 3841 1 3850
spec 3833 3742 3851
spec 3826 0 3852
mp 770 3853 848
+ 521 1453
= 3855 3779
imp 2180 3856
imp 403 3857
+ 530 1461
= 3859 442
imp 2187 3860
imp 403 3861
all 3862
+ 540 1470
= 3864 234
imp 2195 3865
imp 447 3866
all 3867
all 3868
spec 2622 1382 2623
spec 3869 54 3870
spec 3863 396 3871
spec 3858 8 3872
mp 403 3873 512
mp 2178 3874 2248
mp 3820 3854 3875
= 2259 2254
imp 204 3877
imp 2253 3878
= 698 11
imp 1617 3880
imp 2258 3881
all 3882
spec 2264 8 2265
spec 3883 1637 3884
spec 3879 1384 3885
mp 1848 3886 2000
mp 1608 3887 2053
subst 3817 3818 3743 3876 3888
spec 214 8 284
subst 737 2125 3743 3889 3890
mp 3804 3816 3891
subst 3741 3744 383 3803 3892
refl 3730
law 3894
subst 3740 3730 383 3893 3895
= 3731 383
= 3679 2532
= 3738 2535
imp 2534 3899
imp 3898 3900
= 3698 8
+ 3698 1
= 3903 11
imp 2534 3904
imp 3902 3905
all 3906
= 3717 8
+ 3717 20
= 3909 11
imp 204 3910
imp 3908 3911
all 3912
all 3913
spec 211 3731 284
spec 3914 1 3915
spec 3907 383 3916
spec 3901 2312 3917
= 3679 0
+ 54 3685
+ 54 3678
= 3921 0
= 3685 2560
= 3678 0
= 3921 2254
imp 3924 3925
imp 2253 3926
= 3697 0
+ 54 3697
= 3929 11
imp 3928 3930
imp 2258 3931
all 3932
spec 2264 3685 2265
spec 3933 1637 3934
spec 3927 2560 3935
mp 1848 3936 2000
+ 390 2128
+ 389 2127
= 3939 389
+ 408 2132
= 3941 408
+ 420 2135
= 3943 2566
imp 3942 3944
imp 403 3945
+ 431 2140
= 3947 8
+ 439 2143
= 3949 442
imp 3948 3950
imp 403 3951
all 3952
+ 452 2149
= 3954 8
+ 460 2152
= 3956 234
imp 3955 3957
imp 447 3958
all 3959
all 3960
spec 484 2127 507
spec 3961 54 3962
spec 3953 389 3963
spec 3946 0 3964
mp 403 3965 512
+ 520 2181
= 3967 520
imp 2799 3968
imp 517 3969
+ 529 2188
= 3971 442
imp 2806 3972
imp 517 3973
all 3974
+ 539 2196
= 3976 234
imp 2814 3977
imp 536 3978
all 3979
all 3980
spec 557 1382 580
spec 3981 54 3982
spec 3975 388 3983
spec 3970 8 3984
mp 517 3985 585
mp 2797 3986 2885
mp 3940 3966 3987
= 3678 732
imp 88 3989
imp 730 3990
= 3697 11
imp 204 3992
imp 736 3993
all 3994
spec 751 0 752
spec 3995 390 3996
spec 3991 2128 3997
mp 728 3998 2123
mp 2251 3999 2302
subst 3924 3938 2560 3988 4000
mp 3923 3937 4001
subst 3922 2561 383 2731 4002
spec 214 3685 284
subst 3919 3920 383 4003 4004
mp 3897 3918 4005
mp 2530 4006 3457
subst 3739 2313 383 2529 4007
subst 3739 383 3730 3896 4008
mp 3736 3737 4009
intro 4010
mp 3696 3734 4011
+ 292 0
= 4013 306
imp 4014 83
all 4015
imp 4016 83
+ 320 0
= 4018 326
imp 4019 83
all 4020
imp 4021 83
+ 326 8
= 3705 4023
imp 4024 83
all 4025
imp 4026 83
imp 3673 4027
imp 4022 4028
+ 347 0
= 4030 744
imp 4031 83
all 4032
imp 4033 83
+ 2901 0
+ 744 8
= 4035 4036
imp 4037 83
all 4038
imp 4039 83
imp 92 4040
imp 4034 4041
all 4042
+ 343 468
+ 3495 111
+ 4044 4045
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
spec 128 301 284
spec 4061 363 4062
spec 4043 9 4063
spec 4029 0 4064
+ 291 0
= 4066 111
imp 4067 83
all 4068
imp 4069 83
+ 290 0
= 4071 305
imp 4072 83
all 4073
imp 4074 83
+ 317 0
= 4076 325
imp 4077 83
all 4078
imp 4079 83
+ 319 0
= 4081 8
imp 4082 83
all 4083
imp 4084 83
+ 325 8
= 4018 4086
imp 4087 83
all 4088
imp 4089 83
imp 4085 4090
imp 4080 4091
+ 344 0
= 4093 743
imp 4094 83
all 4095
imp 4096 83
+ 3111 0
+ 743 8
= 4098 4099
imp 4100 83
all 4101
imp 4102 83
imp 92 4103
imp 4097 4104
all 4105
+ 4044 0
= 4107 96
imp 4108 83
all 4109
imp 4110 83
+ 4044 20
+ 4112 0
= 4113 119
imp 4114 83
all 4115
imp 4116 83
imp 92 4117
imp 4111 4118
all 4119
all 4120
spec 128 300 284
spec 4121 362 4122
spec 4106 274 4123
spec 4092 96 4124
= 263 304
imp 4126 83
all 4127
imp 4128 83
= 112 224
imp 4130 83
all 4131
imp 4132 83
= 263 223
imp 4134 83
all 4135
imp 4136 83
= 4076 3608
imp 4138 83
all 4139
imp 4140 83
imp 3639 4141
imp 4137 4142
= 3585 343
imp 4144 83
all 4145
imp 4146 83
+ 3322 0
+ 343 8
= 4148 4149
imp 4150 83
all 4151
imp 4152 83
imp 92 4153
imp 4147 4154
all 4155
= 3602 96
imp 4157 83
all 4158
imp 4159 83
= 3607 119
imp 4161 83
all 4162
imp 4163 83
imp 92 4164
imp 4160 4165
all 4166
all 4167
spec 128 96 284
spec 4168 111 4169
spec 4156 111 4170
spec 4143 260 4171
= 96 111
spec 3652 111 3653
= 0 224
refl 111
law 4176
subst 4175 111 96 284 4177
mp 4173 4174 4178
mp 4133 4172 4179
= 111 260
spec 3640 260 3641
= 0 304
refl 260
law 4184
subst 4183 260 111 284 4185
mp 4181 4182 4186
mp 4129 4180 4187
mp 4075 4125 4188
imp 3099 4085
spec 94 274 284
spec 4190 96 4191
mp 275 4192 284
mp 4070 4189 4193
mp 4017 4065 4194
mp 166 4195 284
mp 3692 4012 4196
mp 3684 3686 4197
intro 4198
mp 199 3677 4199
mp 158 3667 4200
intro 4201
s 111
+ 4203 0
= 4204 253
imp 4205 83
all 4206
imp 4207 83
imp 4208 83
s 224
+ 4210 0
= 4211 8
imp 4212 83
all 4213
imp 4214 83
imp 4215 83
= 11 224
imp 4217 83
all 4218
imp 4219 83
imp 4216 4220
spec 201 96 284
spec 4221 259 4222
+ 224 111
+ 4224 253
s 4225
+ 4226 0
= 4227 4225
imp 4228 83
all 4229
imp 4230 83
+ 227 259
spec 143 4232 284
+ 3668 224
+ 4234 4203
+ 4235 0
= 4236 4225
imp 4237 83
all 4238
imp 4239 83
= 4227 4235
imp 4241 83
all 4242
imp 4243 83
+ 225 318
s 4245
+ 4246 0
+ 4203 223
+ 4248 4210
= 4247 4249
imp 4250 83
all 4251
imp 4252 83
+ 4249 0
= 4254 8
imp 4255 83
all 4256
imp 4257 83
= 4247 8
imp 4259 83
all 4260
imp 4261 83
imp 4258 4262
imp 4253 4263
+ 343 223
+ 4265 345
s 4266
+ 4267 0
= 4268 20
imp 4269 83
all 4270
imp 4271 83
= 4268 8
imp 4273 83
all 4274
imp 4275 83
imp 92 4276
imp 4272 4277
all 4278
+ 130 111
+ 4280 3668
s 4232
spec 109 4282 284
spec 4279 4281 4283
spec 4264 4232 4284
+ 4282 1
= 4286 4281
spec 4242 1 284
+ 4226 1
= 4289 0
+ 391 381
+ 51 4291
= 0 4235
= 4235 0
+ 391 758
+ 51 4295
+ 376 394
+ 216 4297
+ 391 4298
+ 51 4299
+ 4296 4300
+ 4295 4299
= 4302 4291
+ 216 772
+ 377 410
+ 392 4305
+ 216 4306
+ 4304 4307
+ 216 417
= 4308 4309
+ 51 4304
+ 51 4307
+ 4311 4312
+ 51 4309
= 4313 4314
imp 4310 4315
imp 770 4316
+ 392 787
+ 404 433
+ 393 4319
+ 392 4320
+ 4318 4321
= 4322 8
+ 51 4318
+ 51 4321
+ 4324 4325
= 4326 798
imp 4323 4327
imp 770 4328
all 4329
+ 393 805
+ 427 454
+ 409 4332
+ 393 4333
+ 4331 4334
= 4335 8
+ 51 4331
+ 51 4334
+ 4337 4338
= 4339 234
imp 4336 4340
imp 803 4341
all 4342
all 4343
+ 409 822
+ 4345 96
= 4346 8
+ 51 4345
+ 4348 550
= 4349 234
imp 4347 4350
imp 803 4351
all 4352
all 4353
all 4354
spec 841 4295 842
spec 4355 4299 4356
spec 4344 1 4357
spec 4330 4291 4358
spec 4317 0 4359
mp 770 4360 848
+ 758 4298
= 4362 381
+ 772 4306
= 4364 417
+ 51 772
+ 51 4306
+ 4366 4367
+ 51 417
= 4368 4369
imp 4365 4370
imp 770 4371
+ 787 4320
= 4373 8
+ 51 787
+ 51 4320
+ 4375 4376
= 4377 798
imp 4374 4378
imp 770 4379
all 4380
+ 805 4333
= 4382 8
+ 51 805
+ 51 4333
+ 4384 4385
= 4386 234
imp 4383 4387
imp 803 4388
all 4389
all 4390
+ 51 822
+ 4392 550
= 4393 234
imp 880 4394
imp 803 4395
all 4396
all 4397
all 4398
spec 841 758 842
spec 4399 4298 4400
spec 4391 1 4401
spec 4381 381 4402
spec 4372 8 4403
mp 770 4404 848
+ 757 4297
= 4406 380
+ 771 4305
= 4408 416
+ 51 4305
+ 899 4410
= 4411 594
imp 4409 4412
imp 517 4413
+ 786 4319
= 4415 8
+ 51 4319
+ 907 4417
= 4418 442
imp 4416 4419
imp 517 4420
all 4421
+ 804 4332
= 4423 8
+ 51 4332
+ 916 4425
= 4426 234
imp 4424 4427
imp 536 4428
all 4429
all 4430
spec 933 4297 934
spec 4431 54 4432
spec 4422 380 4433
spec 4414 20 4434
mp 517 4435 585
+ 55 410
+ 944 4437
= 4438 640
imp 636 4439
imp 403 4440
+ 55 433
+ 952 4442
= 4443 442
imp 645 4444
imp 403 4445
all 4446
+ 55 454
+ 961 4448
= 4449 234
imp 654 4450
imp 447 4451
all 4452
all 4453
spec 976 394 977
spec 4454 54 4455
spec 4447 379 4456
spec 4441 96 4457
mp 403 4458 512
mp 634 4459 722
mp 4407 4436 4460
mp 4363 4405 4461
mp 4303 4361 4462
= 3668 4300
= 4280 4296
+ 391 4304
= 4234 4466
= 4203 0
+ 4466 0
= 4235 4469
imp 4468 4470
imp 4467 4471
= 4248 8
= 4210 0
= 4249 11
imp 4474 4475
imp 4473 4476
all 4477
+ 4210 343
= 4479 8
+ 4479 20
= 4481 11
imp 204 4482
imp 4480 4483
all 4484
all 4485
spec 211 4280 284
spec 4486 3668 4487
spec 4478 4296 4488
spec 4472 4300 4489
= 4234 0
+ 1380 1039
+ 1379 1038
= 4493 4295
+ 1388 1049
= 4495 4304
+ 1394 1054
= 4497 4311
imp 4496 4498
imp 770 4499
+ 1400 1063
= 4501 8
+ 1406 1068
= 4503 798
imp 4502 4504
imp 770 4505
all 4506
+ 1413 1078
= 4508 8
+ 1419 1083
= 4510 234
imp 4509 4511
imp 803 4512
all 4513
all 4514
spec 1441 1038 1442
spec 4515 1 4516
spec 4507 4295 4517
spec 4500 0 4518
mp 770 4519 848
+ 1040 1037
= 4521 758
+ 1050 1048
= 4523 772
+ 1452 1115
= 4525 4366
imp 4524 4526
imp 770 4527
+ 1064 1062
= 4529 8
+ 1460 1123
= 4531 798
imp 4530 4532
imp 770 4533
all 4534
+ 1079 1077
= 4536 8
+ 1469 1132
= 4538 234
imp 4537 4539
imp 803 4540
all 4541
all 4542
spec 3394 1037 3395
spec 4543 1 4544
spec 4535 758 4545
spec 4528 8 4546
mp 770 4547 848
+ 395 1036
= 4549 757
+ 411 1047
= 4551 771
+ 1161 1160
= 4553 899
imp 4552 4554
imp 517 4555
+ 434 1061
= 4557 8
+ 1169 1168
= 4559 442
imp 4558 4560
imp 517 4561
all 4562
+ 455 1076
= 4564 8
+ 1178 1177
= 4566 234
imp 4565 4567
imp 536 4568
all 4569
all 4570
spec 1528 1036 1529
spec 4571 54 4572
spec 4563 757 4573
spec 4556 20 4574
mp 517 4575 585
+ 394 1035
= 4577 386
+ 410 1046
= 4579 405
+ 638 1205
= 4581 944
imp 4580 4582
imp 770 4583
+ 433 1060
= 4585 8
+ 647 1212
= 4587 798
imp 4586 4588
imp 770 4589
all 4590
+ 454 1075
= 4592 8
+ 656 1220
= 4594 234
imp 4593 4595
imp 803 4596
all 4597
all 4598
spec 1570 1035 1571
spec 4599 1 4600
spec 4591 386 4601
spec 4584 96 4602
mp 770 4603 848
+ 682 1243
= 4605 681
imp 517 4606
imp 403 4607
= 4605 442
imp 988 4609
imp 403 4610
all 4611
= 4605 234
imp 988 4613
imp 447 4614
all 4615
all 4616
spec 2720 1 2721
spec 4617 54 4618
spec 4612 54 4619
spec 4608 111 4620
mp 403 4621 512
mp 517 4622 585
mp 4578 4604 4623
mp 4550 4576 4624
mp 4522 4548 4625
mp 4494 4520 4626
= 130 1380
= 3668 1610
= 4234 1612
imp 1018 4630
imp 4629 4631
= 4203 8
= 4248 11
imp 3317 4634
imp 4633 4635
all 4636
= 4210 8
+ 4210 20
= 4639 11
imp 204 4640
imp 4638 4641
all 4642
all 4643
spec 211 130 284
spec 4644 111 4645
spec 4637 1380 4646
spec 4632 1039 4647
= 698 0
+ 1637 1636
+ 397 1635
= 4651 1379
+ 413 1642
= 4653 1388
+ 1646 1645
= 4655 1394
imp 4654 4656
imp 770 4657
+ 436 1652
= 4659 8
+ 1656 1655
= 4661 798
imp 4660 4662
imp 770 4663
all 4664
+ 457 1663
= 4666 8
+ 1667 1666
= 4668 234
imp 4667 4669
imp 803 4670
all 4671
all 4672
spec 3848 1635 3849
spec 4673 1 4674
spec 4665 1379 4675
spec 4658 0 4676
mp 770 4677 848
+ 396 1634
= 4679 1040
+ 412 1641
= 4681 1050
+ 521 1698
= 4683 1452
imp 4682 4684
imp 770 4685
+ 435 1651
= 4687 8
+ 530 1705
= 4689 798
imp 4688 4690
imp 770 4691
all 4692
+ 456 1662
= 4694 8
+ 540 1713
= 4696 234
imp 4695 4697
imp 803 4698
all 4699
all 4700
spec 2212 1634 2213
spec 4701 1 4702
spec 4693 1040 4703
spec 4686 8 4704
mp 770 4705 848
+ 592 1740
= 4707 1161
imp 1496 4708
imp 403 4709
+ 601 1747
= 4711 442
imp 1503 4712
imp 403 4713
all 4714
+ 610 1755
= 4716 234
imp 1511 4717
imp 447 4718
all 4719
all 4720
spec 2658 1381 2659
spec 4721 54 4722
spec 4715 395 4723
spec 4710 20 4724
mp 403 4725 512
mp 1494 4726 1604
mp 4680 4706 4727
mp 4652 4678 4728
= 698 2254
imp 1617 4730
imp 2253 4731
+ 54 111
= 4733 11
imp 1012 4734
imp 2258 4735
all 4736
spec 2264 20 2265
spec 4737 1637 4738
spec 4732 1636 4739
mp 1848 4740 2000
mp 1849 4741 1945
subst 4649 4650 1380 4729 4742
spec 214 20 284
subst 3808 2259 1380 4743 4744
mp 4628 4648 4745
mp 1279 4746 1377
subst 4491 4492 4296 4627 4747
mp 4465 4490 4748
= 4733 0
+ 1637 765
+ 397 764
= 4752 4299
+ 413 777
= 4754 4307
+ 1646 781
= 4756 4312
imp 4755 4757
imp 770 4758
+ 436 792
= 4760 8
+ 1656 796
= 4762 798
imp 4761 4763
imp 770 4764
all 4765
+ 457 810
= 4767 8
+ 1667 814
= 4769 234
imp 4768 4770
imp 803 4771
all 4772
all 4773
spec 3848 764 3849
spec 4774 1 4775
spec 4766 4299 4776
spec 4759 0 4777
mp 770 4778 848
+ 396 763
= 4780 4298
+ 412 776
= 4782 4306
+ 521 855
= 4784 4367
imp 4783 4785
imp 770 4786
+ 435 791
= 4788 8
+ 530 863
= 4790 798
imp 4789 4791
imp 770 4792
all 4793
+ 456 809
= 4795 8
+ 540 872
= 4797 234
imp 4796 4798
imp 803 4799
all 4800
all 4801
spec 2212 763 2213
spec 4802 1 4803
spec 4794 4298 4804
spec 4787 8 4805
mp 770 4806 848
+ 395 762
= 4808 4297
+ 411 775
= 4810 4305
+ 592 900
= 4812 4410
imp 4811 4813
imp 770 4814
+ 434 790
= 4816 8
+ 601 908
= 4818 798
imp 4817 4819
imp 770 4820
all 4821
+ 455 808
= 4823 8
+ 610 917
= 4825 234
imp 4824 4826
imp 803 4827
all 4828
all 4829
spec 2241 762 2242
spec 4830 1 4831
spec 4822 4297 4832
spec 4815 20 4833
mp 770 4834 848
+ 638 945
= 4836 4437
imp 1538 4837
imp 403 4838
+ 647 953
= 4840 442
imp 1545 4841
imp 403 4842
all 4843
+ 656 962
= 4845 234
imp 1553 4846
imp 447 4847
all 4848
all 4849
spec 2694 761 2695
spec 4850 54 4851
spec 4844 394 4852
spec 4839 96 4853
mp 403 4854 512
mp 1536 4855 1603
mp 4809 4835 4856
mp 4781 4807 4857
mp 4753 4779 4858
= 4733 2254
imp 1012 4860
imp 2253 4861
= 567 11
imp 1018 4863
imp 2258 4864
all 4865
spec 2264 96 2265
spec 4866 1637 4867
spec 4862 765 4868
mp 1848 4869 2000
mp 1008 4870 2121
subst 4750 4751 4300 4859 4871
spec 214 96 284
subst 4468 698 4300 4872 4873
mp 4464 4749 4874
subst 4294 4301 4292 4463 4875
refl 4281
law 4877
subst 4293 4281 4292 4876 4878
+ 4292 2312
+ 4291 2127
= 4881 4291
+ 4309 2132
= 4883 4309
+ 4314 2318
= 4885 4314
imp 4884 4886
imp 770 4887
+ 392 2325
+ 4889 2140
= 4890 8
+ 51 4889
+ 4892 2330
= 4893 798
imp 4891 4894
imp 770 4895
all 4896
+ 393 2338
+ 4898 2149
= 4899 8
+ 51 4898
+ 4901 2343
= 4902 234
imp 4900 4903
imp 803 4904
all 4905
all 4906
+ 409 2352
+ 4908 96
= 4909 8
+ 51 4908
+ 4911 550
= 4912 234
imp 4910 4913
imp 803 4914
all 4915
all 4916
all 4917
spec 841 4291 842
spec 4918 2127 4919
spec 4907 1 4920
spec 4897 4291 4921
spec 4888 0 4922
mp 770 4923 848
+ 4369 2181
= 4925 4369
imp 2373 4926
imp 770 4927
+ 51 2325
+ 4929 2188
= 4930 798
imp 2379 4931
imp 770 4932
all 4933
+ 51 2338
+ 4935 2196
= 4936 234
imp 2387 4937
imp 803 4938
all 4939
all 4940
+ 51 2352
+ 4942 550
= 4943 234
imp 2396 4944
imp 803 4945
all 4946
all 4947
all 4948
spec 841 381 842
spec 4949 1382 4950
spec 4941 1 4951
spec 4934 381 4952
spec 4928 8 4953
mp 770 4954 848
mp 2371 4955 2527
mp 4882 4924 4956
= 4282 4292
+ 391 4309
= 4226 4959
+ 4959 0
= 4289 4961
imp 2534 4962
imp 4960 4963
= 4246 8
+ 4246 1
= 4966 11
imp 2534 4967
imp 4965 4968
all 4969
= 4267 8
+ 4267 20
= 4972 11
imp 204 4973
imp 4971 4974
all 4975
all 4976
spec 211 4282 284
spec 4977 1 4978
spec 4970 4292 4979
spec 4964 2312 4980
= 4226 0
+ 54 4232
+ 54 4225
= 4984 0
+ 51 2747
+ 1637 4986
+ 397 2747
= 4988 4291
+ 413 2752
= 4990 4309
+ 51 2752
+ 1646 4992
= 4993 4314
imp 4991 4994
imp 770 4995
+ 436 2760
= 4997 8
+ 51 2760
+ 1656 4999
= 5000 798
imp 4998 5001
imp 770 5002
all 5003
+ 457 2769
= 5005 8
+ 51 2769
+ 1667 5007
= 5008 234
imp 5006 5009
imp 803 5010
all 5011
all 5012
spec 3848 2747 3849
spec 5013 1 5014
spec 5004 4291 5015
spec 4996 0 5016
mp 770 5017 848
+ 521 2800
= 5019 4369
imp 2596 5020
imp 770 5021
+ 530 2807
= 5023 798
imp 2602 5024
imp 770 5025
all 5026
+ 540 2815
= 5028 234
imp 2609 5029
imp 803 5030
all 5031
all 5032
spec 2212 388 2213
spec 5033 1 5034
spec 5027 381 5035
spec 5022 8 5036
mp 770 5037 848
mp 2594 5038 2729
mp 4989 5018 5039
= 4232 4986
= 4225 0
= 4984 2254
imp 5042 5043
imp 2253 5044
= 4245 0
+ 54 4245
= 5047 11
imp 5046 5048
imp 2258 5049
all 5050
spec 2264 4232 2265
spec 5051 1637 5052
spec 5045 4986 5053
mp 1848 5054 2000
+ 2915 1380
+ 2925 1394
= 5057 4992
imp 2924 5058
imp 770 5059
+ 2936 1406
= 5061 798
imp 2935 5062
imp 770 5063
all 5064
+ 2948 1419
= 5066 234
imp 2947 5067
imp 803 5068
all 5069
all 5070
+ 2961 550
= 5072 234
imp 2960 5073
imp 803 5074
all 5075
all 5076
all 5077
spec 841 2914 842
spec 5078 1379 5079
spec 5071 1 5080
spec 5065 2747 5081
spec 5060 0 5082
mp 770 5083 848
mp 2919 5084 3093
= 227 2915
= 4224 3097
= 4225 3100
imp 1633 5088
imp 5087 5089
= 225 8
= 318 0
= 4245 11
imp 5092 5093
imp 5091 5094
all 5095
= 4265 8
+ 4265 20
= 5098 11
imp 204 5099
imp 5097 5100
all 5101
all 5102
spec 211 227 284
spec 5103 259 5104
spec 5096 2915 5105
spec 5090 1380 5106
= 4224 0
+ 1039 765
+ 1038 764
= 5110 2914
+ 1049 777
= 5112 2922
+ 1054 781
= 5114 2925
imp 5113 5115
imp 770 5116
+ 1063 792
= 5118 8
+ 1068 796
= 5120 798
imp 5119 5121
imp 770 5122
all 5123
+ 1078 810
= 5125 8
+ 1083 814
= 5127 234
imp 5126 5128
imp 803 5129
all 5130
all 5131
spec 1104 764 1105
spec 5132 1 5133
spec 5124 2914 5134
spec 5117 0 5135
mp 770 5136 848
+ 1037 763
= 5138 2913
+ 1048 776
= 5140 2921
+ 1115 855
= 5142 2979
imp 5141 5143
imp 770 5144
+ 1062 791
= 5146 8
+ 1123 863
= 5148 798
imp 5147 5149
imp 770 5150
all 5151
+ 1077 809
= 5153 8
+ 1132 872
= 5155 234
imp 5154 5156
imp 803 5157
all 5158
all 5159
+ 1142 550
= 5161 234
imp 1141 5162
imp 803 5163
all 5164
all 5165
all 5166
spec 841 1037 842
spec 5167 763 5168
spec 5160 1 5169
spec 5152 2913 5170
spec 5145 8 5171
mp 770 5172 848
+ 1036 762
= 5174 2912
+ 1047 775
= 5176 2920
+ 1160 900
= 5178 3021
imp 5177 5179
imp 770 5180
+ 1061 790
= 5182 8
+ 1168 908
= 5184 798
imp 5183 5185
imp 770 5186
all 5187
+ 1076 808
= 5189 8
+ 1177 917
= 5191 234
imp 5190 5192
imp 803 5193
all 5194
all 5195
+ 1187 550
= 5197 234
imp 1186 5198
imp 803 5199
all 5200
all 5201
all 5202
spec 841 1036 842
spec 5203 762 5204
spec 5196 1 5205
spec 5188 2912 5206
spec 5181 20 5207
mp 770 5208 848
+ 1035 761
= 5210 1035
+ 1046 774
= 5212 1046
+ 1205 945
= 5214 3059
imp 5213 5215
imp 403 5216
+ 1060 789
= 5218 8
+ 1212 953
= 5220 442
imp 5219 5221
imp 403 5222
all 5223
+ 1075 807
= 5225 8
+ 1220 962
= 5227 234
imp 5226 5228
imp 447 5229
all 5230
all 5231
+ 1229 477
= 5233 234
imp 1228 5234
imp 447 5235
all 5236
all 5237
all 5238
spec 493 1035 506
spec 5239 761 5240
spec 5232 54 5241
spec 5224 1035 5242
spec 5217 96 5243
mp 403 5244 512
+ 1243 983
= 5246 1243
imp 770 5247
imp 517 5248
= 5246 442
imp 3284 5250
imp 517 5251
all 5252
= 5246 234
imp 3284 5254
imp 536 5255
all 5256
all 5257
spec 1266 1 1267
spec 5258 54 5259
spec 5253 1 5260
spec 5249 111 5261
mp 517 5262 585
mp 770 5263 848
mp 5211 5245 5264
mp 5175 5209 5265
mp 5139 5173 5266
mp 5111 5137 5267
= 4224 1283
imp 1012 5269
imp 1281 5270
= 225 11
imp 1018 5272
imp 1287 5273
all 5274
spec 1299 96 1300
spec 5275 1039 5276
spec 5271 765 5277
mp 1279 5278 1377
mp 1008 5279 2121
subst 5108 5109 2915 5268 5280
mp 5086 5107 5281
mp 1609 5282 2002
subst 5042 5056 4986 5085 5283
mp 5041 5055 5284
subst 4985 4987 4292 5040 5285
spec 214 4232 284
subst 4982 4983 4292 5286 5287
mp 4958 4981 5288
mp 2530 5289 3457
subst 4290 4880 4292 4957 5290
subst 4290 4292 4281 4879 5291
mp 4287 4288 5292
intro 5293
mp 4244 4285 5294
+ 4234 0
= 5296 4224
imp 5297 83
all 5298
imp 5299 83
+ 4248 0
= 5301 225
imp 5302 83
all 5303
imp 5304 83
+ 225 8
= 4254 5306
imp 5307 83
all 5308
imp 5309 83
imp 4215 5310
imp 5305 5311
+ 4479 0
= 5313 4265
imp 5314 83
all 5315
imp 5316 83
+ 4481 0
+ 4265 8
= 5318 5319
imp 5320 83
all 5321
imp 5322 83
imp 92 5323
imp 5317 5324
all 5325
s 223
+ 5327 468
+ 5328 0
= 5329 96
imp 5330 83
all 5331
imp 5332 83
+ 5328 20
+ 5334 0
= 5335 119
imp 5336 83
all 5337
imp 5338 83
imp 92 5339
imp 5333 5340
all 5341
all 5342
spec 128 4280 284
spec 5343 227 5344
spec 5326 3668 5345
spec 5312 259 5346
= 3669 224
imp 5348 83
all 5349
imp 5350 83
= 4204 223
imp 5352 83
all 5353
imp 5354 83
= 5301 3608
imp 5356 83
all 5357
imp 5358 83
imp 3639 5359
imp 5355 5360
= 4211 343
imp 5362 83
all 5363
imp 5364 83
+ 4639 0
= 5366 4149
imp 5367 83
all 5368
imp 5369 83
imp 92 5370
imp 5365 5371
all 5372
+ 5327 0
= 5374 96
imp 5375 83
all 5376
imp 5377 83
+ 5327 20
+ 5379 0
= 5380 119
imp 5381 83
all 5382
imp 5383 83
imp 92 5384
imp 5378 5385
all 5386
all 5387
spec 128 130 284
spec 5388 111 5389
spec 5373 111 5390
spec 5361 96 5391
mp 5351 5392 284
mp 3584 5393 3643
mp 5300 5347 5394
mp 4208 5395 284
mp 4240 5295 5396
mp 4231 4233 5397
intro 5398
mp 4209 4223 5399
mp 273 284 5400
mp 275 4202 5401
intro 5402
= 4211 253
imp 5404 83
all 5405
imp 5406 83
imp 5407 83
= 5374 8
imp 5409 83
all 5410
imp 5411 83
imp 5412 83
= 11 223
imp 5414 83
all 5415
imp 5416 83
imp 5413 5417
spec 201 111 284
spec 5418 259 5419
+ 224 253
s 5421
+ 5422 0
= 5423 5421
imp 5424 83
all 5425
imp 5426 83
+ 111 259
spec 143 5428 284
+ 3668 4210
+ 5430 0
= 5431 5421
imp 5432 83
all 5433
imp 5434 83
= 5423 5430
imp 5436 83
all 5437
imp 5438 83
+ 223 318
s 5440
+ 5441 0
+ 4203 5327
= 5442 5443
imp 5444 83
all 5445
imp 5446 83
+ 5443 0
= 5448 8
imp 5449 83
all 5450
imp 5451 83
= 5442 8
imp 5453 83
all 5454
imp 5455 83
imp 5452 5456
imp 5447 5457
+ 343 345
s 5459
+ 5460 0
= 5461 20
imp 5462 83
all 5463
imp 5464 83
= 5461 8
imp 5466 83
all 5467
imp 5468 83
imp 92 5469
imp 5465 5470
all 5471
+ 130 4203
s 5428
spec 109 5474 284
spec 5472 5473 5475
spec 5458 5428 5476
+ 5474 1
= 5478 5473
spec 5437 1 284
+ 5422 1
= 5481 0
+ 392 379
+ 375 5483
+ 391 5484
+ 51 5485
= 0 5430
= 5430 0
+ 216 757
+ 391 5489
+ 51 5490
+ 1380 5491
+ 1379 5490
= 5493 5485
+ 392 771
+ 216 5495
+ 1388 5496
+ 393 415
+ 376 5498
+ 216 5499
= 5497 5500
+ 51 5496
+ 1394 5502
+ 51 5500
= 5503 5504
imp 5501 5505
imp 770 5506
+ 393 786
+ 392 5508
+ 1400 5509
= 5510 8
+ 51 5509
+ 1406 5512
= 5513 798
imp 5511 5514
imp 770 5515
all 5516
+ 409 804
+ 393 5518
+ 1413 5519
= 5520 8
+ 51 5519
+ 1419 5522
= 5523 234
imp 5521 5524
imp 803 5525
all 5526
all 5527
spec 1441 5490 1442
spec 5528 1 5529
spec 5517 5485 5530
spec 5507 0 5531
mp 770 5532 848
+ 1040 5489
= 5534 5484
+ 1050 5495
= 5536 5499
+ 51 5495
+ 1452 5538
+ 51 5499
= 5539 5540
imp 5537 5541
imp 770 5542
+ 1064 5508
= 5544 8
+ 51 5508
+ 1460 5546
= 5547 798
imp 5545 5548
imp 770 5549
all 5550
+ 1079 5518
= 5552 8
+ 51 5518
+ 1469 5554
= 5555 234
imp 5553 5556
imp 803 5557
all 5558
all 5559
spec 3394 5489 3395
spec 5560 1 5561
spec 5551 5484 5562
spec 5543 8 5563
mp 770 5564 848
+ 395 757
= 5566 5483
+ 411 771
= 5568 5498
+ 51 771
+ 1161 5570
+ 55 5498
= 5571 5572
imp 5569 5573
imp 517 5574
+ 434 786
= 5576 8
+ 51 786
+ 1169 5578
= 5579 442
imp 5577 5580
imp 517 5581
all 5582
+ 455 804
= 5584 8
+ 51 804
+ 1178 5586
= 5587 234
imp 5585 5588
imp 536 5589
all 5590
all 5591
spec 1528 757 1529
spec 5592 54 5593
spec 5583 5483 5594
spec 5575 20 5595
mp 517 5596 585
+ 638 944
+ 51 415
= 5598 5599
imp 2668 5600
imp 770 5601
+ 647 952
= 5603 798
imp 2674 5604
imp 770 5605
all 5606
+ 656 961
= 5608 234
imp 2681 5609
imp 803 5610
all 5611
all 5612
spec 1570 386 1571
spec 5613 1 5614
spec 5607 379 5615
spec 5602 96 5616
mp 770 5617 848
mp 2666 5618 2727
mp 5567 5597 5619
mp 5535 5565 5620
mp 5494 5533 5621
= 4203 5491
= 5430 1612
imp 4474 5624
imp 4629 5625
= 5327 0
= 5443 11
imp 5627 5628
imp 4633 5629
all 5630
spec 4644 4203 4645
spec 5631 1380 5632
spec 5626 5491 5633
mp 4628 5634 4745
= 567 0
+ 1637 1039
+ 397 1038
= 5638 5490
+ 413 1049
= 5640 5496
+ 1646 1054
= 5642 5502
imp 5641 5643
imp 770 5644
+ 436 1063
= 5646 8
+ 1656 1068
= 5648 798
imp 5647 5649
imp 770 5650
all 5651
+ 457 1078
= 5653 8
+ 1667 1083
= 5655 234
imp 5654 5656
imp 803 5657
all 5658
all 5659
spec 3848 1038 3849
spec 5660 1 5661
spec 5652 5490 5662
spec 5645 0 5663
mp 770 5664 848
+ 396 1037
= 5666 5489
+ 412 1048
= 5668 5495
+ 521 1115
= 5670 5538
imp 5669 5671
imp 770 5672
+ 435 1062
= 5674 8
+ 530 1123
= 5676 798
imp 5675 5677
imp 770 5678
all 5679
+ 456 1077
= 5681 8
+ 540 1132
= 5683 234
imp 5682 5684
imp 803 5685
all 5686
all 5687
spec 2212 1037 2213
spec 5688 1 5689
spec 5680 5489 5690
spec 5673 8 5691
mp 770 5692 848
+ 592 1160
= 5694 5570
imp 4552 5695
imp 770 5696
+ 601 1168
= 5698 798
imp 4558 5699
imp 770 5700
all 5701
+ 610 1177
= 5703 234
imp 4565 5704
imp 803 5705
all 5706
all 5707
spec 2241 1036 2242
spec 5708 1 5709
spec 5702 757 5710
spec 5697 20 5711
mp 770 5712 848
mp 4550 5713 4624
mp 5667 5693 5714
mp 5639 5665 5715
= 567 2254
imp 1018 5717
imp 2253 5718
+ 54 223
= 5720 11
imp 3317 5721
imp 2258 5722
all 5723
spec 2264 111 2265
spec 5724 1637 5725
spec 5719 1039 5726
mp 1848 5727 2000
mp 1279 5728 1377
subst 5636 5637 5491 5716 5729
spec 214 111 284
subst 4474 4733 5491 5730 5731
mp 5623 5635 5732
subst 5488 5492 5486 5622 5733
refl 5473
law 5735
subst 5487 5473 5486 5734 5736
+ 5486 2312
+ 5485 2127
= 5739 5485
+ 5500 2132
= 5741 5500
+ 5504 2318
= 5743 5504
imp 5742 5744
imp 770 5745
+ 409 2323
+ 377 5747
+ 392 5748
+ 5749 2140
= 5750 8
+ 51 5749
+ 5752 2330
= 5753 798
imp 5751 5754
imp 770 5755
all 5756
+ 432 2336
+ 404 5758
+ 393 5759
+ 5760 2149
= 5761 8
+ 51 5760
+ 5763 2343
= 5764 234
imp 5762 5765
imp 803 5766
all 5767
all 5768
+ 453 2350
+ 427 5770
+ 409 5771
+ 5772 96
= 5773 8
+ 51 5772
+ 5775 550
= 5776 234
imp 5774 5777
imp 803 5778
all 5779
all 5780
all 5781
spec 841 5485 842
spec 5782 2127 5783
spec 5769 1 5784
spec 5757 5485 5785
spec 5746 0 5786
mp 770 5787 848
+ 5484 1382
= 5789 5484
+ 5499 1390
= 5791 5499
+ 5540 2181
= 5793 5540
imp 5792 5794
imp 770 5795
+ 5748 1402
= 5797 8
+ 51 5748
+ 5799 2188
= 5800 798
imp 5798 5801
imp 770 5802
all 5803
+ 5759 1415
= 5805 8
+ 51 5759
+ 5807 2196
= 5808 234
imp 5806 5809
imp 803 5810
all 5811
all 5812
+ 5771 96
= 5814 8
+ 51 5771
+ 5816 550
= 5817 234
imp 5815 5818
imp 803 5819
all 5820
all 5821
all 5822
spec 841 5484 842
spec 5823 1382 5824
spec 5813 1 5825
spec 5804 5484 5826
spec 5796 8 5827
mp 770 5828 848
+ 5483 1381
= 5830 5483
+ 5498 1389
= 5832 5498
+ 5572 1497
= 5834 5572
imp 5833 5835
imp 517 5836
+ 5747 1401
= 5838 8
+ 55 5747
+ 5840 1504
= 5841 442
imp 5839 5842
imp 517 5843
all 5844
+ 5758 1414
= 5846 8
+ 55 5758
+ 5848 1512
= 5849 234
imp 5847 5850
imp 536 5851
all 5852
all 5853
+ 5770 96
= 5855 8
+ 55 5770
+ 5857 550
= 5858 234
imp 5856 5859
imp 536 5860
all 5861
all 5862
all 5863
spec 566 5483 579
spec 5864 1381 5865
spec 5854 54 5866
spec 5845 5483 5867
spec 5837 20 5868
mp 517 5869 585
+ 5599 1539
= 5871 5599
imp 2455 5872
imp 770 5873
+ 51 2323
+ 5875 1546
= 5876 798
imp 2461 5877
imp 770 5878
all 5879
+ 51 2336
+ 5881 1554
= 5882 234
imp 2469 5883
imp 803 5884
all 5885
all 5886
+ 51 2350
+ 5888 550
= 5889 234
imp 2478 5890
imp 803 5891
all 5892
all 5893
all 5894
spec 841 379 842
spec 5895 761 5896
spec 5887 1 5897
spec 5880 379 5898
spec 5874 96 5899
mp 770 5900 848
mp 2453 5901 2525
mp 5831 5870 5902
mp 5790 5829 5903
mp 5740 5788 5904
= 5474 5486
+ 391 5500
= 5422 5907
+ 5907 0
= 5481 5909
imp 2534 5910
imp 5908 5911
= 5441 8
+ 5441 1
= 5914 11
imp 2534 5915
imp 5913 5916
all 5917
= 5460 8
+ 5460 20
= 5920 11
imp 204 5921
imp 5919 5922
all 5923
all 5924
spec 211 5474 284
spec 5925 1 5926
spec 5918 5486 5927
spec 5912 2312 5928
= 5422 0
+ 54 5428
+ 54 5421
= 5932 0
+ 1637 4296
+ 397 4295
= 5935 5485
+ 413 4304
= 5937 5500
+ 1646 4311
= 5939 5504
imp 5938 5940
imp 770 5941
+ 436 4318
= 5943 8
+ 1656 4324
= 5945 798
imp 5944 5946
imp 770 5947
all 5948
+ 457 4331
= 5950 8
+ 1667 4337
= 5952 234
imp 5951 5953
imp 803 5954
all 5955
all 5956
spec 3848 4295 3849
spec 5957 1 5958
spec 5949 5485 5959
spec 5942 0 5960
mp 770 5961 848
+ 396 758
= 5963 5484
+ 412 772
= 5965 5499
+ 521 4366
= 5967 5540
imp 5966 5968
imp 770 5969
+ 435 787
= 5971 8
+ 530 4375
= 5973 798
imp 5972 5974
imp 770 5975
all 5976
+ 456 805
= 5978 8
+ 540 4384
= 5980 234
imp 5979 5981
imp 803 5982
all 5983
all 5984
spec 2212 758 2213
spec 5985 1 5986
spec 5977 5484 5987
spec 5970 8 5988
mp 770 5989 848
+ 592 899
= 5991 5572
imp 5569 5992
imp 403 5993
+ 601 907
= 5995 442
imp 5577 5996
imp 403 5997
all 5998
+ 610 916
= 6000 234
imp 5585 6001
imp 447 6002
all 6003
all 6004
spec 2658 757 2659
spec 6005 54 6006
spec 5999 5483 6007
spec 5994 20 6008
mp 403 6009 512
mp 5567 6010 5619
mp 5964 5990 6011
mp 5936 5962 6012
= 5428 4296
= 5421 0
= 5932 2254
imp 6015 6016
imp 2253 6017
= 5440 0
+ 54 5440
= 6020 11
imp 6019 6021
imp 2258 6022
all 6023
spec 2264 5428 2265
spec 6024 1637 6025
spec 6018 4296 6026
mp 1848 6027 2000
+ 1039 1380
+ 1038 1379
= 6030 4295
+ 1049 1388
= 6032 4304
+ 1054 1394
= 6034 4311
imp 6033 6035
imp 770 6036
+ 1063 1400
= 6038 8
+ 1068 1406
= 6040 798
imp 6039 6041
imp 770 6042
all 6043
+ 1078 1413
= 6045 8
+ 1083 1419
= 6047 234
imp 6046 6048
imp 803 6049
all 6050
all 6051
spec 1104 1379 1105
spec 6052 1 6053
spec 6044 4295 6054
spec 6037 0 6055
mp 770 6056 848
+ 1115 1452
= 6058 4366
imp 1114 6059
imp 770 6060
+ 1123 1460
= 6062 798
imp 1122 6063
imp 770 6064
all 6065
+ 1132 1469
= 6067 234
imp 1131 6068
imp 803 6069
all 6070
all 6071
spec 5167 1040 5168
spec 6072 1 6073
spec 6066 758 6074
spec 6061 8 6075
mp 770 6076 848
mp 1112 6077 1275
mp 6031 6057 6078
= 5421 1283
imp 1633 6080
imp 1281 6081
= 5440 11
imp 5092 6083
imp 1287 6084
all 6085
spec 1299 259 1300
spec 6086 1039 6087
spec 6082 1380 6088
mp 1279 6089 1377
mp 1609 6090 2002
subst 6015 6029 4296 6079 6091
mp 6014 6028 6092
subst 5933 5934 5486 6013 6093
spec 214 5428 284
subst 5930 5931 5486 6094 6095
mp 5906 5929 6096
mp 2530 6097 3457
subst 5482 5738 5486 5905 6098
subst 5482 5486 5473 5737 6099
mp 5479 5480 6100
intro 6101
mp 5439 5477 6102
= 5448 3608
imp 6104 83
all 6105
imp 6106 83
imp 5412 6107
imp 5355 6108
spec 5373 4203 5390
spec 6109 259 6110
mp 5351 6111 284
mp 5407 6112 284
mp 5435 6103 6113
mp 5427 5429 6114
intro 6115
mp 5408 5420 6116
mp 258 284 6117
mp 261 5403 6118
intro 6119
imp 281 83
imp 276 6121
mp 281 284 284
intro 6123
intro 6124
mp 6122 284 6125
intro 6126
dne 6127
mp 281 6120 6128
intro 6129
mp 276 284 284
intro 6131
intro 6132
mp 6122 284 6133
intro 6134
dne 6135
mp 276 6130 6136
intro 6137
imp 269 83
imp 262 6139
mp 269 284 284
intro 6141
intro 6142
mp 6140 284 6143
intro 6144
dne 6145
mp 269 6138 6146
intro 6147
mp 262 284 284
intro 6149
intro 6150
mp 6140 284 6151
intro 6152
dne 6153
mp 262 6148 6154
intro 6155
imp 6122 83
+ 318 0
= 6158 224
imp 6159 83
all 6160
imp 6161 83
imp 6162 270
= 263 318
imp 6164 83
all 6165
imp 6166 83
imp 6167 145
imp 6168 83
imp 6163 6169
imp 6170 83
imp 6171 4220
= 28 223
imp 6173 83
all 6174
imp 6175 83
imp 6176 4217
= 3585 20
imp 6178 83
all 6179
imp 6180 83
imp 6181 145
imp 6182 83
imp 6177 6183
imp 6184 83
imp 6185 5417
all 6186
spec 190 96 284
spec 6187 259 6188
spec 6172 0 6189
mp 6157 6190 284
mp 252 6156 6191
intro 6192
imp 6140 83
= 6158 223
imp 6195 83
all 6196
imp 6197 83
imp 6198 255
= 3585 318
imp 6200 83
all 6201
imp 6202 83
imp 6203 145
imp 6204 83
imp 6199 6205
imp 6206 83
imp 6207 5417
= 28 343
imp 6209 83
all 6210
imp 6211 83
imp 6212 5414
= 3602 20
imp 6214 83
all 6215
imp 6216 83
imp 6217 145
imp 6218 83
imp 6213 6219
imp 6220 83
= 11 343
imp 6222 83
all 6223
imp 6224 83
imp 6221 6225
all 6226
spec 190 111 284
spec 6227 259 6228
spec 6208 8 6229
mp 6194 6230 284
mp 248 6193 6231
intro 6232
intro 6233
intro 6234
intro 6235
gen 6236
gen 6237
gen 6238
gen 6239
gen 6240
intro 6241
* 343 8
+ 6243 224
* 223 8
+ 6245 111
+ 6244 6246
= 6247 0
* 225 0
+ 6249 227
* 4265 8
+ 6251 4224
= 6252 0
+ 70 227
* 96 8
+ 6255 4224
+ 6255 0
= 6256 6257
refl 6254
law 6259
subst 6258 227 8 284 6260
+ 64 4224
= 6252 6262
refl 6250
law 6264
subst 6263 225 20 284 6265
subst 6253 6254 234 6261 6266
* 0 224
* 0 223
+ 6269 300
+ 6268 6270
= 0 6252
+ 6268 6269
+ 6273 300
* 8 223
* 8 343
+ 6275 6276
+ 6277 0
+ 6276 0
+ 6275 6279
= 6278 6280
* 20 343
+ 6282 8
+ 6283 0
+ 6282 11
= 6284 6285
all 6286
spec 26 6268 284
spec 6287 6269 6288
spec 6281 300 6289
+ 6273 227
+ 6277 4224
= 6292 6278
+ 0 224
= 263 6294
spec 18 111 284
spec 6295 96 6296
refl 6291
law 6298
subst 6293 227 300 6297 6299
+ 0 4224
= 6252 6301
= 6251 0
* 317 0
* 344 8
= 6305 0
+ 231 229
+ 6245 6243
= 6308 0
+ 6268 229
+ 6275 6243
+ 6275 0
= 6311 6312
* 343 0
* 0 343
= 6314 6315
spec 66 223 284
spec 6316 0 6317
refl 6310
law 6319
subst 6313 229 6269 6318 6320
+ 0 6243
= 6308 6322
= 229 6269
spec 66 224 284
spec 6324 0 6325
refl 6307
law 6327
subst 6323 231 6268 6326 6328
subst 6309 6310 6273 6321 6329
* 344 0
+ 229 6314
= 6331 6332
* 4149 0
+ 6314 59
= 6334 6335
all 6336
spec 80 224 284
spec 6337 223 6338
spec 6333 0 6339
subst 6306 6307 6273 6330 6340
= 6251 64
+ 0 343
= 3602 6343
spec 18 223 284
spec 6344 224 6345
refl 6249
law 6347
subst 6342 225 317 6346 6348
subst 6303 6304 6273 6341 6349
subst 6302 6249 6273 6350 6265
subst 6253 6291 6274 6300 6351
subst 6253 6274 6271 6290 6352
subst 6272 6250 6271 6353 6265
+ 6269 111
+ 6268 96
+ 6355 6356
+ 6276 224
+ 6275 111
+ 6358 6359
= 6360 0
+ 6268 300
+ 6269 6362
+ 6276 6312
= 6364 6280
* 20 468
+ 6366 11
+ 6366 0
+ 8 6368
= 6367 6369
all 6370
spec 37 6269 284
spec 6371 6268 6372
spec 6365 300 6373
+ 111 6356
+ 6269 6375
+ 224 6359
+ 6276 6377
= 6378 6279
= 6377 0
+ 6268 227
+ 6275 4224
= 6382 6312
refl 6381
law 6384
subst 6383 227 300 6297 6385
+ 224 6312
+ 6275 263
= 6387 6388
+ 223 11
+ 8 3585
= 6390 6391
all 6392
spec 37 111 284
spec 6393 6268 6394
spec 6389 96 6395
subst 6380 6381 6362 6386 6396
refl 6376
law 6398
subst 6379 6375 6362 6397 6399
+ 6358 0
+ 6276 263
= 6401 6402
+ 6366 8
+ 6404 0
= 6405 6367
all 6406
spec 26 6269 284
spec 6407 111 6408
spec 6403 6356 6409
subst 6361 6376 6363 6400 6410
subst 6361 6363 6271 6374 6411
+ 6355 232
+ 6358 6246
= 6414 6401
+ 0 111
= 6246 6416
refl 232
law 6418
subst 6417 231 6268 6326 6419
refl 6413
law 6421
subst 6415 232 6356 6420 6422
+ 0 6246
= 6247 6424
= 6244 6294
refl 230
law 6427
subst 6426 229 6269 6318 6428
refl 233
law 6430
subst 6425 230 6355 6429 6431
subst 6248 6413 6357 6423 6432
subst 6248 6357 6271 6412 6433
subst 6248 6271 6250 6354 6434
subst 6248 6250 234 6267 6435
intro 6436
intro 6437
gen 6438
gen 6439
gen 6440
gen 6441
gen 6442
gen 6443
gen 6444
mp 244 6242 6445
intro 6446
+ 392 8
= 0 6448
= 6448 0
spec 6 0 284
= 6448 16
refl 217
law 6453
subst 6452 216 1 1349 6454
subst 6450 5 0 6451 6455
subst 6449 217 0 6456 6454
subst 204 0 217 6457 284
intro 6458
gen 6459
gen 6460
gen 6461
mp 222 6447 6462
intro 6463
+ 0 54
spec 18 0 284
spec 17 54 6466
+ 8 54
= 0 6468
= 6468 0
s 2
s 2013
= 6472 147
refl 6471
law 6474
subst 6473 2 0 2274 6475
addS 0 1
law 6477
subst 6470 6471 147 6476 6478
refl 6465
law 6480
subst 6469 6465 147 6479 6481
subst 731 6465 213 6467 6482
gen 6483
mp 215 6464 6484
intro 6485
= 227 0
+ 8 20
+ 20 96
= 6489 28
refl 6488
law 6491
subst 6490 20 0 284 6492
+ 0 96
= 227 6494
refl 205
law 6496
subst 6495 96 8 284 6497
subst 6487 6488 11 6493 6498
intro 6499
intro 6500
gen 6501
gen 6502
gen 6503
gen 6504
mp 212 6486 6505
intro 6506
imp 158 83
spec 197 0 284
spec 196 8 6509
mp 6508 6510 284
mp 166 284 6511
intro 6512
dne 6513
intro 6514
gen 6515
gen 6516
mp 202 6507 6517
intro 6518
= 0 8
imp 6520 83
spec 169 0 284
spec 168 8 6522
imp 105 83
imp 6524 187
spec 160 8 284
spec 6525 0 6526
mp 154 6527 284
mp 158 6523 6528
imp 204 105
spec 94 8 284
spec 6530 0 6531
refl 0
law 6533
subst 6520 0 8 284 6534
mp 88 6532 6535
mp 92 284 6536
intro 6537
mp 6521 6529 6538
intro 6539
gen 6540
gen 6541
mp 198 6519 6542
intro 6543
imp 101 83
= 16 20
spec 185 8 284
= 6488 0
mp 179 284 284
intro 6549
intro 6550
mp 182 284 6551
intro 6552
dne 6553
= 112 8
imp 6555 83
all 6556
imp 6557 83
imp 6558 83
imp 6559 252
spec 160 20 284
spec 6560 8 6561
mp 6545 6562 284
mp 178 6554 6563
spec 17 8 6466
subst 6548 11 20 6564 6565
mp 6546 6547 6566
intro 6567
mp 187 284 6568
intro 6569
mp 180 284 284
intro 6571
intro 6572
mp 182 284 6573
intro 6574
dne 6575
mp 101 6576 284
subst 6520 0 1 6577 6534
spec 86 20 284
subst 252 1 0 6578 6579
mp 187 284 6580
intro 6581
mp 6545 6570 6582
intro 6583
dne 6584
intro 6585
gen 6586
gen 6587
gen 6588
mp 191 6544 6589
intro 6590
= 131 20
imp 6592 83
all 6593
imp 6594 83
spec 143 8 284
= 3669 20
imp 6597 83
all 6598
imp 6599 83
imp 92 3673
imp 6600 6601
= 4204 20
imp 6603 83
all 6604
imp 6605 83
= 4204 8
imp 6607 83
all 6608
imp 6609 83
imp 92 6610
imp 6606 6611
all 6612
spec 109 9 284
spec 6613 0 6614
spec 6602 8 6615
imp 204 83
imp 6617 3673
imp 105 6618
spec 169 8 284
spec 6619 0 6620
mp 92 6621 284
mp 162 6622 284
mp 166 6616 6623
mp 158 6624 284
mp 6595 6596 6625
intro 6626
dne 6627
intro 6628
intro 6629
gen 6630
gen 6631
mp 174 6591 6632
intro 6633
spec 152 0 284
mp 146 6635 284
= 4204 96
imp 6637 83
all 6638
imp 6639 83
spec 6638 0 284
+ 4203 8
= 6642 0
= 0 96
= 0 117
refl 119
law 6646
subst 6645 119 20 284 6647
refl 20
law 6649
subst 6644 20 119 6648 6650
= 6642 112
= 0 20
refl 8
law 6654
subst 6653 8 147 284 6655
+ 54 6494
+ 96 147
+ 111 9
= 0 6659
= 6659 0
+ 96 213
+ 111 2125
= 6663 0
+ 54 97
+ 111 8
+ 54 6666
= 6667 213
= 112 6416
spec 18 96 284
spec 6669 0 6670
refl 6665
law 6672
subst 6668 97 6494 6671 6673
+ 111 213
+ 54 112
= 6675 6676
+ 224 11
+ 8 263
= 6678 6679
all 6680
spec 37 96 284
spec 6681 54 6682
spec 6677 0 6683
subst 6664 6665 6657 6674 6684
= 6659 112
refl 6658
law 6687
subst 6686 147 213 6483 6688
subst 6661 6662 6657 6685 6689
subst 6660 6658 6657 6690 6688
+ 698 0
+ 4733 8
= 6693 0
+ 4733 0
= 6695 6676
+ 2125 0
+ 54 11
= 6697 6698
all 6699
spec 26 54 284
spec 6700 96 6701
spec 6696 0 6702
subst 6694 6665 6657 6674 6703
= 6642 16
spec 6669 54 6670
= 0 318
s 2075
s 1324
= 6709 147
refl 6708
law 6711
subst 6710 2075 96 2077 6712
addS 96 1
law 6714
subst 5092 6708 3668 6713 6715
refl 253
law 6717
subst 6707 253 3668 6716 6718
subst 4468 253 698 6706 6719
refl 3669
law 6721
subst 6705 3668 698 6720 6722
subst 6643 6692 6657 6704 6723
subst 6643 6657 6658 6691 6724
subst 6652 147 8 6656 6725
subst 6643 119 20 6651 6726
mp 6597 6641 6727
intro 6728
mp 6640 284 6729
intro 6730
gen 6731
mp 150 6636 6732
intro 6733
dne 6734
mp 6600 284 6735
intro 6736
= 96 97
subst 6520 0 1 284 6534
= 0 2075
refl 1885
law 6741
subst 6740 1885 20 1887 6742
subst 6738 1 0 6739 6743
subst 1617 28 8 284 6744
mp 40 284 6745
intro 6746
dne 6747
mp 6600 284 6748
intro 6749
mp 146 6737 6750
intro 6751
dne 6752
mp 6600 284 6753
intro 6754
gen 6755
mp 91 284 6756
intro 6757
dne 6758
intro 6759
intro 6760
gen 6761
gen 6762
mp 170 6634 6763
intro 6764
= 11 130
imp 6766 83
all 6767
imp 6768 83
imp 199 6769
all 6770
imp 160 6771
all 6772
imp 86 83
= 11 1
imp 6775 83
all 6776
imp 6777 83
imp 6774 6778
all 6779
ind 160
spec 86 0 284
mp 86 284 6782
intro 6783
dne 6784
intro 6785
gen 6786
mp 6780 6781 6787
= 28 3668
imp 6789 83
all 6790
imp 6791 83
= 11 4203
imp 6793 83
all 6794
imp 6795 83
spec 137 0 284
spec 136 20 6797
spec 6560 0 284
= 4204 9
imp 6800 83
all 6801
imp 6802 83
imp 6558 6803
spec 137 20 284
spec 6804 0 6805
mp 105 6806 284
subst 6610 147 8 6656 6807
mp 6600 284 6808
intro 6809
mp 6524 6799 6810
mp 187 6798 6811
subst 6796 147 8 6656 6812
mp 6792 284 6813
intro 6814
gen 6815
mp 150 6636 6816
intro 6817
dne 6818
mp 6769 284 6819
intro 6820
= 11 3668
imp 6822 83
all 6823
imp 6824 83
spec 86 9 284
subst 6825 1 0 6739 6826
mp 6769 284 6827
intro 6828
mp 146 6821 6829
intro 6830
dne 6831
intro 6832
gen 6833
intro 6834
gen 6835
mp 6773 6788 6836
mp 161 6765 6837
intro 6838
= 147 1
imp 6840 83
= 9 147
imp 6842 83
all 6843
imp 6844 83
imp 6841 6845
imp 152 6846
all 6847
imp 3446 83
= 1 147
imp 6850 83
all 6851
imp 6852 83
imp 6849 6853
ind 152
mp 3446 284 3452
intro 6856
dne 6857
intro 6858
mp 6854 6855 6859
= 147 147
spec 6843 0 284
refl 147
law 6863
mp 6861 6862 6864
intro 6865
intro 6866
intro 6867
gen 6868
mp 6848 6860 6869
mp 153 6839 6870
intro 6871
nz 0
law 6873
+ 8 147
= 6875 2013
+ 0 9
= 6877 2
= 9 1
imp 6878 6879
+ 0 130
= 6881 16
= 130 8
imp 6882 6883
all 6884
spec 49 147 284
spec 6885 1 6886
spec 6880 8 6887
+ 20 9
= 6889 0
+ 130 8
= 6891 0
= 0 1885
refl 2013
law 6894
subst 6893 2013 8 2015 6895
subst 6892 8 2013 6896 284
+ 54 16
= 0 6891
+ 2259 8
= 6900 0
+ 54 21
= 6902 213
= 28 45
spec 18 8 284
spec 6904 0 6905
refl 6698
law 6907
subst 6903 11 16 6906 6908
+ 2259 0
+ 54 28
= 6910 6911
spec 6700 8 6701
spec 6912 0 6913
subst 6901 6698 6898 6909 6914
= 6891 16
spec 6904 54 6905
= 0 259
= 259 0
s 1885
= 6920 147
refl 6472
law 6922
subst 6921 2013 8 2015 6923
addS 8 1
law 6925
subst 6919 6472 9 6924 6926
refl 6468
law 6928
subst 6918 6468 9 6927 6929
subst 737 6468 2125 6917 6930
refl 10
law 6932
subst 6916 9 2125 6931 6933
subst 6892 6697 6898 6915 6934
subst 6899 10 6898 6935 6933
+ 8 213
+ 20 2125
= 6938 0
+ 20 213
= 6940 6911
+ 96 11
+ 8 97
= 6942 6943
all 6944
spec 37 8 284
spec 6945 54 6946
spec 6941 0 6947
subst 6939 6698 6898 6909 6948
= 6889 28
refl 6875
law 6951
subst 6950 147 213 6483 6952
subst 6890 6937 6898 6949 6953
subst 6890 6898 10 6936 6954
subst 6890 10 2013 6897 6955
mp 6876 6888 6956
mp 6840 6874 6957
mp 83 284 6958
intro 6959
gen 6960
mp 141 284 6961
intro 6962
dne 6963
intro 6964
gen 6965
mp 144 6872 6966
intro 6967
= 3669 130
imp 6969 83
all 6970
imp 6971 83
spec 6970 0 284
+ 3668 8
= 6974 147
= 0 119
refl 28
law 6977
subst 6976 28 8 284 6978
subst 6653 8 28 6979 6655
= 6974 0
+ 54 45
s 28
s 119
= 0 6984
= 6984 0
+ 45 54
+ 8 96
+ 6988 54
= 6989 0
+ 0 2259
= 6937 6698
spec 37 0 284
spec 36 54 6993
spec 6992 20 6994
+ 0 259
+ 8 253
= 6997 11
= 97 6494
spec 18 20 284
spec 6999 54 7000
refl 6996
law 7002
subst 6998 259 2259 7001 7003
+ 6988 0
= 7005 6943
spec 26 0 284
spec 25 20 7007
spec 7006 54 7008
subst 6990 6996 6991 7004 7009
subst 6990 6991 6982 6995 7010
s 45
= 0 6989
+ 45 1
s 7014
+ 6988 1
s 7016
= 7017 147
add0 45
law 7019
refl 7015
law 7021
subst 7018 7014 45 7020 7022
addS 45 1
law 7024
subst 6990 7015 7012 7023 7025
refl 6987
law 7027
subst 7013 6987 7012 7026 7028
= 6984 147
spec 6999 0 7000
refl 6983
law 7032
subst 7030 28 45 7031 7033
subst 6986 7012 6987 7029 7034
subst 6986 6987 6982 7011 7035
subst 6985 6983 6982 7036 7033
+ 698 8
= 7038 0
+ 54 119
= 7040 213
refl 6911
law 7042
subst 7041 28 45 7031 7043
= 6692 6665
spec 6700 20 6701
spec 7045 0 7046
subst 7039 6911 6982 7044 7047
= 6974 16
= 0 253
= 6708 147
refl 6920
law 7052
subst 7051 1885 20 1887 7053
addS 20 1
law 7055
subst 1633 6920 130 7054 7056
refl 259
law 7058
subst 7050 259 130 7057 7059
subst 3808 259 2259 7001 7060
refl 131
law 7062
subst 7049 130 2259 7061 7063
subst 6981 6910 6982 7048 7064
subst 6981 6982 6983 7037 7065
subst 6975 28 8 6980 7066
mp 132 6973 7067
intro 7068
mp 6972 284 7069
intro 7070
gen 7071
mp 91 284 7072
intro 7073
dne 7074
intro 7075
gen 7076
gen 7077
mp 138 6968 7078
intro 7079
+ 224 96
+ 7081 0
= 7082 117
imp 7083 83
all 7084
imp 7085 83
+ 223 111
+ 7087 0
= 7088 7081
imp 7089 83
all 7090
imp 7091 83
+ 7081 11
= 7093 117
spec 7090 11 284
+ 7087 21
= 7096 6494
= 0 3322
refl 3595
law 7099
subst 7098 3595 111 284 7100
subst 4175 111 3595 7101 4177
= 7096 4148
= 0 6666
refl 97
law 7105
subst 7104 97 20 284 7106
subst 6644 20 97 7107 6650
= 7096 0
+ 96 224
+ 8 7110
+ 0 7111
+ 3595 97
+ 3322 6666
= 0 7114
= 7114 0
+ 8 224
+ 7117 6494
+ 20 223
+ 8 111
+ 7119 7120
= 7121 0
+ 0 7110
+ 8 7123
spec 6945 0 6946
spec 35 7110 7125
+ 224 6494
+ 8 7127
+ 223 7120
+ 20 7129
= 7130 28
= 7129 0
+ 0 7081
+ 8 7087
= 7134 11
+ 0 223
= 3585 7136
spec 18 224 284
spec 7137 96 7138
refl 7133
law 7140
subst 7135 7081 7110 7139 7141
+ 343 11
+ 8 3602
= 7143 7144
all 7145
spec 37 224 284
spec 7146 0 7147
spec 6392 96 7148
subst 7132 7133 7123 7142 7149
refl 7128
law 7151
subst 7131 7127 7123 7150 7152
+ 7119 0
+ 20 3585
= 7154 7155
+ 119 0
= 7157 6942
all 7158
spec 26 8 284
spec 7159 224 7160
spec 7156 6494 7161
subst 7122 7128 7124 7153 7162
subst 7122 7124 7112 7126 7163
+ 7117 97
+ 7119 6666
= 7166 7154
refl 7165
law 7168
subst 7167 97 6494 6671 7169
+ 0 6666
= 7114 7171
spec 7137 8 7138
refl 7113
law 7174
subst 7172 3595 7117 7173 7175
subst 7116 7165 7118 7170 7176
subst 7116 7118 7112 7164 7177
subst 7115 7113 7112 7178 7175
+ 7110 16
+ 111 223
+ 7181 6488
= 7182 0
+ 0 7117
+ 96 7184
+ 8 7119
+ 111 7186
= 7187 0
+ 96 7117
+ 0 7189
+ 111 7119
+ 8 7191
= 7192 11
+ 111 28
+ 20 112
= 7194 7195
spec 6681 8 6682
spec 7196 224 7197
refl 7190
law 7199
subst 7193 7189 7111 7198 7200
+ 111 11
+ 8 112
= 7202 7203
spec 6681 0 6682
spec 7204 7117 7205
subst 7188 7190 7112 7201 7206
+ 224 16
+ 96 7208
+ 223 6488
+ 111 7210
= 7211 112
= 7210 0
+ 0 3595
+ 8 3322
= 7215 11
refl 7214
law 7217
subst 7216 3595 7117 7173 7218
spec 6392 8 7148
subst 7213 7214 7184 7219 7220
refl 7209
law 7222
subst 7212 7208 7184 7221 7223
+ 7181 0
+ 111 3585
= 7225 7226
+ 3595 0
= 7228 6678
all 7229
spec 26 96 284
spec 7230 224 7231
spec 7227 16 7232
subst 7183 7209 7185 7224 7233
subst 7183 7185 7112 7207 7234
+ 7110 11
+ 7181 21
= 7237 7225
refl 7236
law 7239
subst 7238 11 16 6906 7240
+ 0 21
= 7096 7242
refl 7093
law 7244
subst 7243 7081 7110 7139 7245
subst 7109 7236 7180 7241 7246
subst 7109 7180 7112 7235 7247
subst 7109 7112 7113 7179 7248
subst 7103 97 20 7108 7249
subst 7097 3595 111 7102 7250
mp 7094 7095 7251
intro 7252
mp 7092 284 7253
intro 7254
gen 7255
mp 100 284 7256
intro 7257
dne 7258
mp 7086 284 7259
intro 7260
gen 7261
mp 115 284 7262
intro 7263
dne 7264
intro 7265
intro 7266
gen 7267
gen 7268
gen 7269
gen 7270
mp 129 7080 7271
intro 7272
= 112 20
imp 7274 83
all 7275
imp 7276 83
= 263 96
imp 7278 83
all 7279
imp 7280 83
= 7202 20
spec 7279 11 284
+ 224 21
= 7284 0
= 7284 16
= 0 111
= 0 1863
refl 6666
law 7289
subst 7288 6666 96 284 7290
refl 96
law 7292
subst 7287 96 6666 7291 7293
+ 0 7120
+ 6666 0
+ 1863 8
= 0 7297
= 7297 0
+ 7120 0
+ 20 224
+ 7301 8
= 7302 0
+ 8 6416
spec 35 111 7125
+ 20 3595
= 7306 28
spec 6295 0 6296
refl 7203
law 7309
subst 7307 112 6416 7308 7310
+ 7301 0
+ 20 263
= 7312 7313
spec 7159 111 7160
spec 7314 0 7315
subst 7303 7203 7304 7311 7316
subst 7303 7304 7295 7305 7317
= 7297 16
spec 6295 8 6296
refl 7296
law 7321
subst 7319 6666 7120 7320 7322
subst 7299 7300 7295 7318 7323
subst 7298 7296 7295 7324 7322
+ 111 16
+ 224 6488
= 7327 0
+ 8 1863
= 7329 11
refl 7171
law 7331
subst 7330 6666 7120 7320 7332
spec 6393 0 6394
spec 6680 8 7334
subst 7328 7171 7295 7333 7335
= 7284 263
refl 7202
law 7338
subst 7337 11 16 6906 7339
subst 7285 7326 7295 7336 7340
subst 7285 7295 7296 7325 7341
subst 7286 6666 96 7294 7342
subst 7285 97 20 7108 7343
mp 7282 7283 7344
intro 7345
mp 7281 284 7346
intro 7347
gen 7348
mp 100 284 7349
intro 7350
dne 7351
mp 7277 284 7352
intro 7353
gen 7354
mp 100 284 7355
intro 7356
dne 7357
intro 7358
intro 7359
gen 7360
gen 7361
gen 7362
mp 110 7273 7363
intro 7364
= 2013 0
spec 90 1 284
= 1885 0
subst 7368 8 0 284 2015
mp 7366 7367 7369
intro 7370
intro 7371
gen 7372
gen 7373
mp 95 7365 7374
intro 7375
spec 84 0 284
mp 6 7377 6451
intro 7378
gen 7379
mp 87 7376 7380
intro 7381
* 205 8
= 7383 0
* 0 21
* 8 205
= 7386 0
* 0 20
+ 7388 64
* 8 96
* 8 20
+ 7390 7391
= 7392 0
+ 70 64
+ 6255 7391
= 7395 6257
spec 66 0 284
spec 65 8 7397
refl 7394
law 7399
subst 7396 64 59 7398 7400
+ 0 7391
= 7392 7402
spec 65 20 7397
refl 7389
law 7405
subst 7403 7388 70 7404 7406
subst 7393 7394 77 7401 7407
* 8 97
+ 7390 59
= 7409 7410
spec 74 0 284
spec 73 20 7412
spec 7411 8 7413
subst 7387 7389 77 7408 7414
* 205 0
* 0 205
= 7416 7417
spec 66 21 284
spec 7418 0 7419
subst 7384 7385 77 7415 7420
gen 7421
gen 7422
gen 7423
mp 81 7382 7424
intro 7425
* 20 6875
* 20 147
+ 69 7428
= 7427 7429
imp 72 7430
all 7431
* 8 2
* 8 1
+ 59 7434
= 7433 7435
ind 72
* 20 2013
= 7438 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 7442 7443
* 20 1
= 0 7445
mul0 8
law 7447
refl 7434
law 7449
subst 7446 7434 1 7448 7450
refl 7441
law 7452
subst 7444 1 7434 7451 7453
= 0 7442
add0 59
law 7456
subst 7455 7441 59 7457 7453
subst 7440 7441 7435 7454 7458
= 7438 70
refl 7433
law 7461
subst 7460 2 0 2274 7462
subst 7439 59 7435 7459 7463
mp 7436 7437 7464
* 96 6889
= 7466 0
* 20 12
s 21
* 96 7469
= 7470 0
+ 68 20
* 96 21
+ 7473 96
= 7474 0
+ 71 20
* 96 20
+ 7477 6255
+ 7478 96
= 7479 0
+ 70 20
+ 69 7481
+ 6255 96
+ 7477 7483
+ 7477 0
= 7484 7485
* 96 9
= 0 7487
mulS 20 0
law 7489
refl 7428
law 7491
subst 7488 7428 7481 7490 7492
refl 7482
law 7494
subst 7486 7481 7428 7493 7495
+ 7478 0
+ 7477 6257
= 7497 7498
* 111 96
+ 7500 8
+ 7501 0
+ 7500 11
= 7502 7503
all 7504
spec 26 69 284
spec 7505 70 7506
spec 7499 20 7507
subst 7480 7482 7429 7496 7508
= 7474 6494
refl 7472
law 7511
subst 7510 68 71 284 7512
subst 7475 7476 7429 7509 7513
mulS 20 11
law 7515
subst 7471 7472 7429 7514 7516
* 96 0
= 7466 7518
addS 8 0
law 7520
refl 7427
law 7522
subst 7519 6875 12 7521 7523
subst 7467 7468 7429 7517 7524
intro 7525
gen 7526
mp 7432 7465 7527
gen 7528
gen 7529
mp 75 7426 7530
intro 7531
* 8 147
* 147 8
= 7533 7534
imp 65 7535
all 7536
* 0 1
= 7538 51
ind 65
= 7434 0
= 0 391
refl 51
law 7543
subst 7542 51 1 1371 7544
mul0 0
law 7546
subst 7541 1 51 7545 7547
mp 7539 7540 7548
* 20 9
= 7550 0
+ 59 8
+ 69 20
= 7553 0
+ 64 8
* 9 20
= 0 7556
spec 62 0 284
spec 61 8 7558
refl 7534
law 7560
subst 7557 7534 7555 7559 7561
= 7553 45
refl 7552
law 7564
subst 7563 59 64 284 7565
subst 7554 7555 7534 7562 7566
mulS 8 0
law 7568
subst 7551 7552 7534 7567 7569
intro 7570
gen 7571
mp 7537 7549 7572
gen 7573
mp 67 7532 7574
intro 7575
* 9 147
+ 7533 147
= 7577 7578
imp 61 7579
all 7580
* 147 1
+ 7538 1
= 7582 7583
ind 61
* 9 1
= 7586 0
+ 7434 1
= 0 7588
add0 7538
law 7590
refl 7583
law 7592
subst 7589 7583 7538 7591 7593
= 0 7434
refl 7538
law 7596
subst 7595 7538 1 7547 7597
subst 2534 7538 7583 7594 7598
mul0 147
law 7600
subst 7587 1 7583 7599 7601
mp 7584 7585 7602
* 130 9
= 7604 0
+ 58 9
* 130 8
+ 7607 130
= 7608 0
+ 60 9
+ 69 8
+ 7611 130
= 7612 0
+ 60 8
s 7614
+ 7611 20
s 7616
= 7617 0
+ 7552 0
s 7619
+ 7553 8
s 7621
= 7622 0
+ 7552 147
+ 7553 9
= 7625 6877
= 0 7550
refl 7533
law 7628
subst 7627 7533 7552 7569 7629
refl 7624
law 7631
subst 7626 7552 7533 7630 7632
= 0 7625
addS 7552 0
law 7635
subst 7634 7624 7620 7636 7632
subst 7623 7624 7578 7633 7637
= 7617 147
+ 7611 0
+ 7443 8
= 7640 7641
+ 7477 8
+ 7643 0
+ 7485 8
= 7644 7645
all 7646
spec 32 59 284
spec 7647 0 7648
spec 7642 8 7649
refl 7615
law 7651
subst 7639 7614 7619 7650 7652
subst 7618 7620 7578 7638 7653
addS 60 8
law 7655
subst 7613 7615 7578 7654 7656
= 7608 6881
refl 7606
law 7659
subst 7658 58 60 284 7660
subst 7609 7610 7578 7657 7661
mulS 9 0
law 7663
subst 7605 7606 7578 7662 7664
intro 7665
gen 7666
mp 7581 7603 7667
gen 7668
mp 63 7576 7669
intro 7670
* 54 147
= 7672 147
imp 56 7673
all 7674
* 54 1
= 7676 1
ind 56
mul0 54
law 7679
mp 7677 7678 7680
* 54 9
= 7682 0
+ 374 54
= 7684 0
s 1243
+ 374 1
s 7687
= 7688 0
s 55
s 374
= 7691 147
refl 7690
law 7693
subst 7692 55 0 284 7694
= 7688 147
add0 55
law 7697
refl 7686
law 7699
subst 7696 1243 55 7698 7700
subst 7689 7690 147 7695 7701
addS 55 1
law 7703
subst 7685 7686 147 7702 7704
mulS 54 0
law 7706
subst 7683 681 147 7705 7707
intro 7708
gen 7709
mp 7675 7681 7710
mp 57 7671 7711
intro 7712
* 1 147
= 7714 1
imp 52 7715
all 7716
* 1 1
= 7718 1
ind 52
mul0 1
law 7721
mp 7719 7720 7722
* 1 9
= 7724 0
+ 391 1
= 7726 0
add0 51
law 7728
subst 7727 51 1 284 7729
mulS 1 0
law 7731
subst 7725 983 1 7730 7732
intro 7733
gen 7734
mp 7717 7723 7735
mp 53 7713 7736
intro 7737
= 97 28
= 96 20
imp 7739 7740
= 112 11
imp 7742 1857
all 7743
spec 43 20 284
spec 7744 8 7745
spec 7741 0 7746
= 119 0
= 6988 0
subst 7749 16 11 6565 284
subst 7748 45 11 7750 7031
mp 39 7747 7751
intro 7752
gen 7753
gen 7754
gen 7755
mp 50 7738 7756
intro 7757
+ 20 147
= 7759 6875
imp 7760 40
imp 41 7761
all 7762
= 2013 2
imp 7764 88
ind 41
subst 7368 2 0 2274 284
subst 204 2013 0 7767 6896
intro 7768
mp 7765 7766 7769
= 6983 12
inj 28 11
law 7772
+ 96 9
= 7774 0
subst 7775 6875 12 7521 284
= 0 7774
addS 20 0
law 7778
refl 7759
law 7780
subst 7777 7759 6983 7779 7781
subst 6986 7759 12 7776 7782
mp 7771 7773 7783
mp 39 284 7784
intro 7785
intro 7786
gen 7787
mp 7763 7770 7788
gen 7789
gen 7790
mp 44 7758 7791
intro 7792
+ 96 21
= 7794 0
+ 205 8
= 7796 0
+ 6488 0
+ 6489 0
+ 20 97
= 7799 7800
spec 7159 20 7160
spec 7801 0 7802
= 7796 16
spec 6999 8 7000
refl 22
law 7806
subst 7804 21 6488 7805 7807
subst 7797 7798 34 7803 7808
= 0 7796
+ 205 0
+ 96 28
= 7811 7812
= 7296 7202
all 7814
spec 26 20 284
spec 7815 8 7816
spec 7813 0 7817
subst 7810 22 23 7818 7807
subst 7795 22 34 7809 7819
gen 7820
gen 7821
gen 7822
mp 38 7793 7823
intro 7824
+ 20 16
+ 119 20
= 0 7827
spec 7815 0 7816
spec 7158 8 7829
refl 29
law 7831
subst 7828 29 7826 7830 7832
= 7794 97
refl 23
law 7835
subst 7834 11 16 6906 7836
subst 7795 7826 29 7833 7837
subst 7797 23 29 7838 7818
gen 7839
gen 7840
gen 7841
mp 33 7825 7842
intro 7843
+ 21 147
+ 20 6875
= 7845 7846
imp 24 7847
all 7848
+ 11 1
+ 8 2
= 7850 7851
ind 24
+ 21 1
= 7854 0
= 21 28
= 0 2013
refl 2
law 7858
subst 7857 2 0 2274 7859
refl 11
law 7861
subst 7856 0 2 7860 7862
add0 11
law 7864
subst 7855 11 7851 7863 7865
mp 7852 7853 7866
+ 205 9
= 7868 0
s 22
s 7796
= 7871 0
s 23
s 7794
= 7874 0
+ 20 12
+ 96 7469
= 7877 97
= 0 6889
subst 7879 6875 12 7521 6952
refl 7876
law 7881
subst 7878 12 6875 7880 7882
= 0 7877
addS 20 11
law 7885
subst 7884 7876 7873 7886 7882
subst 7875 7876 7846 7883 7887
= 7871 147
refl 7870
law 7890
subst 7889 22 23 284 7891
subst 7872 7873 7846 7888 7892
addS 21 0
law 7894
subst 7869 7870 7846 7893 7895
intro 7896
gen 7897
mp 7849 7867 7898
gen 7899
gen 7900
mp 27 7844 7901
intro 7902
+ 147 8
= 6875 7904
imp 17 7905
all 7906
= 2 5
ind 17
= 0 2007
refl 5
law 7911
subst 7910 5 0 6451 7912
subst 7366 0 5 7913 2274
mp 7908 7909 7914
= 7469 0
s 16
+ 9 20
= 0 7918
spec 14 0 284
spec 13 8 7920
refl 7904
law 7922
subst 7919 7904 7917 7921 7923
= 7469 147
refl 12
law 7926
subst 7925 11 16 284 7927
subst 7916 7917 7904 7924 7928
subst 6890 12 7904 7929 7521
intro 7930
gen 7931
mp 7907 7915 7932
gen 7933
mp 19 7903 7934
intro 7935
+ 9 147
s 6875
= 7937 7938
imp 13 7939
all 7940
+ 147 1
= 7942 6471
ind 13
+ 9 1
= 7945 0
subst 6842 0 2 7860 6864
add0 147
law 7948
subst 7946 147 6471 7947 7949
mp 7943 7944 7950
+ 130 9
= 7952 0
s 10
s 6891
= 7955 0
s 12
s 7469
= 7958 147
refl 7957
law 7960
subst 7959 12 6875 7880 7961
= 7955 147
refl 7954
law 7964
subst 7963 10 12 284 7965
subst 7956 7957 7938 7962 7966
addS 9 0
law 7968
subst 7953 7954 7938 7967 7969
intro 7970
gen 7971
mp 7941 7951 7972
gen 7973
mp 15 7936 7974
intro 7975
+ 1 147
= 7977 147
imp 6 7978
all 7979
ind 6
mp 770 7981 1893
+ 1 9
= 7983 0
s 5
s 2007
= 7986 147
refl 7985
law 7988
subst 7987 5 0 284 7989
addS 1 0
law 7991
subst 7984 7985 147 7990 7992
intro 7993
gen 7994
mp 7980 7982 7995
mp 7 7976 7996
intro 7997
gen 2274
mp 4 7998 7999"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (((n2 + (Nat.succ 0)) + n4) = n1)) → ((((∀ n5 : Nat, (((n1 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → ((n0 = n1) → (n3 = n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n1)) → (((n2 + (Nat.succ 0)) + n4) = n1)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (n2 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → ((n0 = n1) → (n3 = n4)))))))))) :=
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
