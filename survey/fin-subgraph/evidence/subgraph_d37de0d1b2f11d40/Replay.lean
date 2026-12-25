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
imp 59 8
= 12 4
imp 61 8
imp 60 62
imp 62 60
imp 64 8
imp 63 65
imp 66 8
imp 58 67
imp 52 68
imp 46 69
imp 27 70
all 71
all 72
all 73
all 74
all 75"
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
imp 253 83
= 8 20
imp 255 83
imp 254 256
imp 256 254
hyp
+ 111 54
+ 260 0
= 261 224
imp 262 83
all 263
imp 264 83
+ 96 54
+ 266 8
= 267 111
imp 265 268
+ 224 0
= 270 260
imp 271 83
all 272
imp 273 83
= 8 1
imp 274 275
+ 266 0
= 277 224
imp 278 83
all 279
imp 280 83
+ 20 54
+ 282 0
= 283 111
imp 281 284
= 270 266
imp 286 83
all 287
imp 288 83
imp 289 145
imp 187 204
imp 105 291
spec 173 8 259
spec 292 20 293
s 96
+ 295 0
= 296 20
imp 297 83
all 298
imp 299 83
imp 300 83
s 111
+ 302 0
= 303 8
imp 304 83
all 305
imp 306 83
imp 307 83
= 11 111
imp 309 83
all 310
imp 311 83
imp 308 312
spec 201 20 259
spec 313 8 314
+ 111 224
+ 316 267
+ 317 20
s 318
+ 319 0
= 320 318
imp 321 83
all 322
imp 323 83
+ 96 111
+ 325 283
+ 326 8
spec 143 327 259
+ 260 20
+ 8 329
+ 330 224
+ 331 295
+ 332 0
= 333 318
imp 334 83
all 335
imp 336 83
= 320 332
imp 338 83
all 339
imp 340 83
+ 224 223
+ 342 329
+ 343 96
s 344
+ 345 0
+ 224 54
+ 347 96
+ 20 348
+ 349 223
+ 350 302
= 346 351
imp 352 83
all 353
imp 354 83
+ 351 0
= 356 8
imp 357 83
all 358
imp 359 83
= 346 8
imp 361 83
all 362
imp 363 83
imp 360 364
imp 355 365
v n7
+ 223 367
+ 368 348
+ 369 111
s 370
+ 371 0
= 372 20
imp 373 83
all 374
imp 375 83
= 372 8
imp 377 83
all 378
imp 379 83
imp 92 380
imp 376 381
all 382
+ 0 267
+ 384 111
+ 385 130
s 327
spec 109 387 259
spec 383 386 388
spec 366 327 389
+ 387 1
= 391 386
spec 339 1 259
+ 319 1
= 394 0
* 54 8
* 54 20
* 54 96
* 54 111
s 54
+ 399 400
+ 398 401
+ 397 402
+ 396 403
+ 55 404
= 0 332
= 332 0
+ 399 54
+ 398 408
+ 216 409
+ 396 410
+ 55 411
* 1 8
* 1 96
* 1 111
+ 415 54
+ 414 416
+ 397 417
+ 413 418
+ 51 419
+ 412 420
+ 411 419
= 422 404
+ 54 1
= 424 54
* 54 224
+ 426 54
+ 399 427
+ 414 428
+ 397 429
* 1 224
+ 431 54
+ 415 432
+ 398 433
+ 216 434
+ 430 435
+ 426 400
+ 399 437
+ 398 438
+ 397 439
= 436 440
+ 55 430
+ 51 435
+ 442 443
+ 55 440
= 444 445
imp 441 446
imp 425 447
* 54 223
+ 449 54
+ 426 450
+ 415 451
+ 398 452
* 1 223
+ 454 54
+ 431 455
+ 399 456
+ 414 457
+ 453 458
= 459 8
+ 55 453
+ 51 458
+ 461 462
+ 55 8
= 463 464
imp 460 465
imp 425 466
all 467
= 424 20
* 54 367
+ 470 54
+ 449 471
+ 431 472
+ 399 473
* 1 367
+ 475 54
+ 454 476
+ 426 477
+ 415 478
+ 474 479
= 480 8
+ 55 474
+ 51 479
+ 482 483
= 484 234
imp 481 485
imp 469 486
all 487
all 488
v n8
* 54 490
+ 491 54
+ 470 492
+ 454 493
+ 426 494
+ 495 96
= 496 8
+ 55 495
+ 51 96
+ 498 499
= 500 234
imp 497 501
imp 469 502
all 503
all 504
all 505
+ 55 111
+ 507 499
= 508 234
imp 228 509
imp 469 510
all 511
all 512
all 513
all 514
+ 54 224
= 516 20
+ 507 232
= 518 234
imp 228 519
imp 517 520
all 521
all 522
all 523
all 524
all 525
spec 243 54 259
spec 526 1 527
spec 515 411 528
spec 506 419 529
spec 489 54 530
spec 468 404 531
spec 448 0 532
spec 3 54 259
mp 425 533 534
+ 410 418
= 536 403
+ 429 434
= 538 439
+ 55 429
+ 51 434
+ 540 541
+ 55 439
= 542 543
imp 539 544
imp 425 545
+ 452 457
= 547 8
+ 55 452
+ 51 457
+ 549 550
= 551 464
imp 548 552
imp 425 553
all 554
+ 473 478
= 556 8
+ 55 473
+ 51 478
+ 558 559
= 560 234
imp 557 561
imp 469 562
all 563
all 564
+ 494 96
= 566 8
+ 55 494
+ 568 499
= 569 234
imp 567 570
imp 469 571
all 572
all 573
all 574
spec 515 410 528
spec 575 418 576
spec 565 54 577
spec 555 403 578
spec 546 8 579
mp 425 580 534
+ 409 417
= 582 402
+ 1 54
= 584 54
+ 428 433
= 586 438
+ 51 428
+ 55 433
+ 588 589
+ 55 438
= 590 591
imp 587 592
imp 585 593
+ 451 456
= 595 8
+ 51 451
+ 55 456
+ 597 598
= 599 464
imp 596 600
imp 585 601
all 602
= 584 20
+ 472 477
= 605 8
+ 51 472
+ 55 477
+ 607 608
= 609 234
imp 606 610
imp 604 611
all 612
all 613
+ 493 96
= 615 8
+ 51 493
+ 55 96
+ 617 618
= 619 234
imp 616 620
imp 604 621
all 622
all 623
all 624
+ 51 111
+ 626 618
= 627 234
imp 228 628
imp 604 629
all 630
all 631
all 632
all 633
+ 1 224
= 635 20
+ 626 232
= 637 234
imp 228 638
imp 636 639
all 640
all 641
all 642
all 643
all 644
spec 243 1 259
spec 645 54 646
spec 634 409 647
spec 625 417 648
spec 614 54 649
spec 603 402 650
spec 594 20 651
spec 6 54 259
mp 585 652 653
+ 408 416
= 655 401
+ 427 432
= 657 437
+ 55 427
+ 51 432
+ 659 660
+ 55 437
= 661 662
imp 658 663
imp 425 664
+ 450 455
= 666 8
+ 55 450
+ 51 455
+ 668 669
= 670 464
imp 667 671
imp 425 672
all 673
+ 471 476
= 675 8
+ 55 471
+ 51 476
+ 677 678
= 679 234
imp 676 680
imp 469 681
all 682
all 683
+ 492 96
= 685 8
+ 55 492
+ 687 499
= 688 234
imp 686 689
imp 469 690
all 691
all 692
all 693
spec 515 408 528
spec 694 416 695
spec 684 54 696
spec 674 401 697
spec 665 96 698
mp 425 699 534
+ 54 54
= 701 400
+ 55 54
+ 51 54
+ 703 704
+ 55 400
= 705 706
imp 702 707
imp 425 708
= 701 8
= 705 464
imp 710 711
imp 425 712
all 713
= 705 234
imp 710 715
imp 469 716
all 717
all 718
+ 54 96
= 720 8
+ 703 499
= 722 234
imp 721 723
imp 469 724
all 725
all 726
all 727
spec 515 54 528
spec 728 54 729
spec 719 54 730
spec 714 400 731
spec 709 111 732
mp 425 733 534
= 701 0
s 424
= 736 147
refl 736
law 738
subst 737 424 54 534 739
addS 54 1
law 741
subst 735 736 400 740 742
mp 702 734 743
mp 656 700 744
mp 583 654 745
mp 537 581 746
mp 423 535 747
= 130 420
= 385 412
+ 396 430
= 331 751
= 295 0
+ 751 0
= 332 754
imp 753 755
imp 752 756
= 350 8
= 302 0
= 351 11
imp 759 760
imp 758 761
all 762
+ 223 54
+ 764 111
+ 96 765
+ 766 367
= 767 8
+ 767 20
= 769 11
imp 204 770
imp 768 771
all 772
all 773
spec 211 385 259
spec 774 130 775
spec 763 412 776
spec 757 420 777
= 331 0
+ 398 416
+ 216 780
+ 396 781
+ 55 782
+ 399 1
+ 414 784
+ 216 785
+ 413 786
+ 51 787
+ 783 788
+ 782 787
= 790 411
+ 399 432
+ 414 792
+ 397 793
+ 426 1
+ 415 795
+ 414 796
+ 216 797
+ 794 798
= 799 430
+ 55 794
+ 51 798
+ 801 802
= 803 442
imp 800 804
imp 425 805
+ 426 455
+ 415 807
+ 398 808
+ 449 1
+ 431 810
+ 415 811
+ 414 812
+ 809 813
= 814 8
+ 55 809
+ 51 813
+ 816 817
= 818 464
imp 815 819
imp 425 820
all 821
+ 449 476
+ 431 823
+ 399 824
+ 470 1
+ 454 826
+ 431 827
+ 415 828
+ 825 829
= 830 8
+ 55 825
+ 51 829
+ 832 833
= 834 234
imp 831 835
imp 469 836
all 837
all 838
* 1 490
+ 840 54
+ 470 841
+ 454 842
+ 426 843
+ 844 96
= 845 8
+ 55 844
+ 847 499
= 848 234
imp 846 849
imp 469 850
all 851
all 852
all 853
spec 515 782 528
spec 854 787 855
spec 839 54 856
spec 822 411 857
spec 806 0 858
mp 425 859 534
+ 781 786
= 861 410
+ 793 797
= 863 429
+ 55 793
+ 51 797
+ 865 866
= 867 540
imp 864 868
imp 425 869
+ 808 812
= 871 8
+ 55 808
+ 51 812
+ 873 874
= 875 464
imp 872 876
imp 425 877
all 878
+ 824 828
= 880 8
+ 55 824
+ 51 828
+ 882 883
= 884 234
imp 881 885
imp 469 886
all 887
all 888
+ 843 96
= 890 8
+ 55 843
+ 892 499
= 893 234
imp 891 894
imp 469 895
all 896
all 897
all 898
spec 515 781 528
spec 899 786 900
spec 889 54 901
spec 879 410 902
spec 870 8 903
mp 425 904 534
+ 780 785
= 906 409
+ 1 1
= 908 1
+ 792 796
= 910 428
+ 51 792
+ 51 796
+ 912 913
= 914 588
imp 911 915
imp 909 916
+ 807 811
= 918 8
+ 51 807
+ 51 811
+ 920 921
+ 51 8
= 922 923
imp 919 924
imp 909 925
all 926
= 908 20
+ 823 827
= 929 8
+ 51 823
+ 51 827
+ 931 932
= 933 234
imp 930 934
imp 928 935
all 936
all 937
+ 842 96
= 939 8
+ 51 842
+ 941 499
= 942 234
imp 940 943
imp 928 944
all 945
all 946
all 947
+ 626 499
= 949 234
imp 228 950
imp 928 951
all 952
all 953
all 954
all 955
spec 645 1 646
spec 956 780 957
spec 948 785 958
spec 938 1 959
spec 927 409 960
spec 917 20 961
spec 3 1 259
mp 909 962 963
+ 416 784
= 965 408
+ 432 795
= 967 427
+ 55 432
+ 51 795
+ 969 970
= 971 659
imp 968 972
imp 425 973
+ 455 810
= 975 8
+ 55 455
+ 51 810
+ 977 978
= 979 464
imp 976 980
imp 425 981
all 982
+ 476 826
= 984 8
+ 55 476
+ 51 826
+ 986 987
= 988 234
imp 985 989
imp 469 990
all 991
all 992
+ 841 96
= 994 8
+ 55 841
+ 996 499
= 997 234
imp 995 998
imp 469 999
all 1000
all 1001
all 1002
spec 515 416 528
spec 1003 784 1004
spec 993 54 1005
spec 983 408 1006
spec 974 96 1007
mp 425 1008 534
+ 55 1
+ 704 1010
= 1011 703
imp 425 1012
imp 585 1013
= 424 8
= 1011 464
imp 1015 1016
imp 585 1017
all 1018
= 1011 234
imp 1015 1020
imp 604 1021
all 1022
all 1023
+ 704 618
= 1025 234
imp 721 1026
imp 604 1027
all 1028
all 1029
all 1030
spec 634 54 647
spec 1031 1 1032
spec 1024 54 1033
spec 1019 54 1034
spec 1014 111 1035
mp 585 1036 653
mp 425 1037 534
mp 966 1009 1038
mp 907 964 1039
mp 862 905 1040
mp 791 860 1041
= 111 788
= 384 783
+ 396 794
= 330 1045
= 224 0
+ 1045 0
= 331 1048
imp 1047 1049
imp 1046 1050
= 349 8
= 223 0
= 350 11
imp 1053 1054
imp 1052 1055
all 1056
= 766 8
+ 766 20
= 1059 11
imp 204 1060
imp 1058 1061
all 1062
all 1063
spec 211 384 259
spec 1064 111 1065
spec 1057 783 1066
spec 1051 788 1067
= 330 0
+ 415 1
+ 414 1070
+ 216 1071
+ 413 1072
+ 55 1073
+ 51 782
+ 1074 1075
+ 1073 782
= 1077 782
+ 431 1
+ 415 1079
+ 414 1080
+ 216 1081
+ 1082 794
= 1083 794
+ 55 1082
+ 51 794
+ 1085 1086
= 1087 801
imp 1084 1088
imp 425 1089
+ 454 1
+ 431 1091
+ 415 1092
+ 414 1093
+ 1094 809
= 1095 8
+ 55 1094
+ 51 809
+ 1097 1098
= 1099 464
imp 1096 1100
imp 425 1101
all 1102
+ 475 1
+ 454 1104
+ 431 1105
+ 415 1106
+ 1107 825
= 1108 8
+ 55 1107
+ 51 825
+ 1110 1111
= 1112 234
imp 1109 1113
imp 469 1114
all 1115
all 1116
+ 840 1
+ 475 1118
+ 454 1119
+ 431 1120
+ 1121 96
= 1122 8
+ 55 1121
+ 1124 499
= 1125 234
imp 1123 1126
imp 469 1127
all 1128
all 1129
all 1130
spec 515 1073 528
spec 1131 782 1132
spec 1117 54 1133
spec 1103 782 1134
spec 1090 0 1135
mp 425 1136 534
+ 1072 781
= 1138 781
+ 1081 793
= 1140 793
+ 51 1081
+ 1142 865
= 1143 865
imp 1141 1144
imp 585 1145
+ 1093 808
= 1147 8
+ 51 1093
+ 1149 873
= 1150 464
imp 1148 1151
imp 585 1152
all 1153
+ 1106 824
= 1155 8
+ 51 1106
+ 1157 882
= 1158 234
imp 1156 1159
imp 604 1160
all 1161
all 1162
+ 1120 96
= 1164 8
+ 51 1120
+ 1166 618
= 1167 234
imp 1165 1168
imp 604 1169
all 1170
all 1171
all 1172
spec 634 1072 647
spec 1173 781 1174
spec 1163 54 1175
spec 1154 781 1176
spec 1146 8 1177
mp 585 1178 653
+ 1071 780
= 1180 780
+ 1080 792
= 1182 792
+ 51 1080
+ 1184 912
= 1185 912
imp 1183 1186
imp 909 1187
+ 1092 807
= 1189 8
+ 51 1092
+ 1191 920
= 1192 923
imp 1190 1193
imp 909 1194
all 1195
+ 1105 823
= 1197 8
+ 51 1105
+ 1199 931
= 1200 234
imp 1198 1201
imp 928 1202
all 1203
all 1204
+ 1119 96
= 1206 8
+ 51 1119
+ 1208 499
= 1209 234
imp 1207 1210
imp 928 1211
all 1212
all 1213
all 1214
spec 956 1071 957
spec 1215 780 1216
spec 1205 1 1217
spec 1196 780 1218
spec 1188 20 1219
mp 909 1220 963
+ 1070 416
= 1222 416
+ 1079 432
= 1224 432
+ 51 1079
+ 1226 969
= 1227 969
imp 1225 1228
imp 585 1229
+ 1091 455
= 1231 8
+ 51 1091
+ 1233 977
= 1234 464
imp 1232 1235
imp 585 1236
all 1237
+ 1104 476
= 1239 8
+ 51 1104
+ 1241 986
= 1242 234
imp 1240 1243
imp 604 1244
all 1245
all 1246
+ 1118 96
= 1248 8
+ 51 1118
+ 1250 618
= 1251 234
imp 1249 1252
imp 604 1253
all 1254
all 1255
all 1256
spec 634 1070 647
spec 1257 416 1258
spec 1247 54 1259
spec 1238 416 1260
spec 1230 96 1261
mp 585 1262 653
+ 51 1
+ 1264 704
= 1265 704
imp 585 1266
imp 909 1267
= 584 8
= 1265 923
imp 1269 1270
imp 909 1271
all 1272
= 1265 234
imp 1269 1274
imp 928 1275
all 1276
all 1277
+ 1 96
= 1279 8
+ 1264 499
= 1281 234
imp 1280 1282
imp 928 1283
all 1284
all 1285
all 1286
spec 956 1 957
spec 1287 54 1288
spec 1278 1 1289
spec 1273 54 1290
spec 1268 111 1291
mp 909 1292 963
mp 585 1293 653
mp 1223 1263 1294
mp 1181 1221 1295
mp 1139 1179 1296
mp 1078 1137 1297
= 267 1075
= 0 1074
+ 396 1082
= 8 1301
= 329 0
+ 1301 0
= 330 1304
imp 1303 1305
imp 1302 1306
= 348 0
= 349 11
imp 1308 1309
imp 40 1310
all 1311
spec 211 0 259
spec 210 267 1313
spec 1312 1074 1314
spec 1307 1075 1315
= 0 1301
= 1301 0
add0 0
law 1319
+ 0 1073
+ 8 1082
= 1322 11
= 1082 0
add0 1
law 1325
+ 1 1072
+ 1 1081
= 1328 5
= 1081 0
+ 1 1071
+ 1 1080
= 1332 5
= 1080 0
+ 1 1070
+ 1 1079
= 1336 5
= 1079 0
= 1079 2
spec 52 111 259
refl 1070
law 1341
subst 1339 415 1 1340 1342
subst 1338 908 1 1326 1343
refl 1335
law 1345
subst 1337 1070 1 1344 1346
+ 0 1079
= 1080 1348
spec 52 96 259
refl 1071
law 1351
subst 1349 414 1 1350 1352
subst 1334 1335 908 1347 1353
subst 1334 908 1 1326 1354
refl 1331
law 1356
subst 1333 1071 1 1355 1357
+ 0 1080
= 1081 1359
spec 52 20 259
refl 1072
law 1362
subst 1360 216 1 1361 1363
subst 1330 1331 908 1358 1364
subst 1330 908 1 1326 1365
refl 1327
law 1367
subst 1329 1072 1 1366 1368
+ 0 1081
= 1082 1370
spec 52 8 259
refl 1073
law 1373
subst 1371 413 1 1372 1374
subst 1324 1327 908 1369 1375
subst 1324 908 1 1326 1376
refl 1321
law 1378
subst 1323 1073 1 1377 1379
+ 0 1082
= 1301 1381
spec 56 0 259
refl 1074
law 1384
subst 1382 55 0 1383 1385
subst 1318 1321 2 1380 1386
subst 1318 2 0 1320 1387
subst 1317 1074 0 1388 1385
mp 1300 1316 1389
+ 413 781
+ 51 1391
+ 396 1072
+ 51 1393
+ 1392 1394
+ 1391 1393
= 1396 782
+ 216 793
+ 397 1081
+ 1398 1399
= 1400 794
+ 51 1398
+ 51 1399
+ 1402 1403
= 1404 1086
imp 1401 1405
imp 909 1406
+ 414 808
+ 398 1093
+ 1408 1409
= 1410 8
+ 51 1408
+ 51 1409
+ 1412 1413
= 1414 923
imp 1411 1415
imp 909 1416
all 1417
+ 415 824
+ 399 1106
+ 1419 1420
= 1421 8
+ 51 1419
+ 51 1420
+ 1423 1424
= 1425 234
imp 1422 1426
imp 928 1427
all 1428
all 1429
+ 431 843
+ 1431 96
= 1432 8
+ 51 1431
+ 1434 499
= 1435 234
imp 1433 1436
imp 928 1437
all 1438
all 1439
all 1440
spec 956 1391 957
spec 1441 1393 1442
spec 1430 1 1443
spec 1418 782 1444
spec 1407 0 1445
mp 909 1446 963
+ 781 1072
= 1448 781
+ 793 1081
= 1450 793
+ 51 793
+ 55 1081
+ 1452 1453
= 1454 865
imp 1451 1455
imp 585 1456
+ 808 1093
= 1458 8
+ 51 808
+ 55 1093
+ 1460 1461
= 1462 464
imp 1459 1463
imp 585 1464
all 1465
+ 824 1106
= 1467 8
+ 51 824
+ 55 1106
+ 1469 1470
= 1471 234
imp 1468 1472
imp 604 1473
all 1474
all 1475
+ 51 843
+ 1477 618
= 1478 234
imp 891 1479
imp 604 1480
all 1481
all 1482
all 1483
spec 634 781 647
spec 1484 1072 1485
spec 1476 54 1486
spec 1466 781 1487
spec 1457 8 1488
mp 585 1489 653
+ 780 1071
= 1491 780
+ 792 1080
= 1493 792
+ 912 1184
= 1495 912
imp 1494 1496
imp 909 1497
+ 807 1092
= 1499 8
+ 920 1191
= 1501 923
imp 1500 1502
imp 909 1503
all 1504
+ 823 1105
= 1506 8
+ 931 1199
= 1508 234
imp 1507 1509
imp 928 1510
all 1511
all 1512
spec 948 1071 958
spec 1513 1 1514
spec 1505 780 1515
spec 1498 20 1516
mp 909 1517 963
+ 416 1070
= 1519 416
+ 432 1079
= 1521 432
+ 969 1226
= 1523 969
imp 1522 1524
imp 425 1525
+ 455 1091
= 1527 8
+ 977 1233
= 1529 464
imp 1528 1530
imp 425 1531
all 1532
+ 476 1104
= 1534 8
+ 986 1241
= 1536 234
imp 1535 1537
imp 469 1538
all 1539
all 1540
spec 1003 1070 1004
spec 1541 54 1542
spec 1533 416 1543
spec 1526 96 1544
mp 425 1545 534
+ 704 1264
= 1547 704
imp 425 1548
imp 909 1549
= 1547 923
imp 1015 1551
imp 909 1552
all 1553
= 1547 234
imp 1015 1555
imp 928 1556
all 1557
all 1558
+ 704 499
= 1560 234
imp 721 1561
imp 928 1562
all 1563
all 1564
all 1565
spec 956 54 957
spec 1566 1 1567
spec 1559 1 1568
spec 1554 54 1569
spec 1550 111 1570
mp 909 1571 963
mp 425 1572 534
mp 1520 1546 1573
mp 1492 1518 1574
mp 1449 1490 1575
mp 1397 1447 1576
= 8 1394
= 266 1392
+ 413 1398
= 260 1580
+ 1580 0
= 329 1582
imp 204 1583
imp 1581 1584
= 347 8
= 348 11
imp 253 1587
imp 1586 1588
all 1589
= 764 8
+ 764 20
= 1592 11
imp 204 1593
imp 1591 1594
all 1595
all 1596
spec 211 266 259
spec 1597 8 1598
spec 1590 1392 1599
spec 1585 1394 1600
= 260 0
+ 398 1070
+ 216 1603
+ 413 1604
+ 51 1605
+ 216 417
+ 413 1607
+ 51 1608
+ 1606 1609
+ 1605 1608
= 1611 1391
+ 399 1079
+ 414 1613
+ 216 1614
+ 414 433
+ 216 1616
+ 1615 1617
= 1618 1398
+ 51 1615
+ 51 1617
+ 1620 1621
= 1622 1402
imp 1619 1623
imp 909 1624
+ 426 1091
+ 415 1626
+ 414 1627
+ 415 456
+ 414 1629
+ 1628 1630
= 1631 8
+ 51 1628
+ 51 1630
+ 1633 1634
= 1635 923
imp 1632 1636
imp 909 1637
all 1638
+ 449 1104
+ 431 1640
+ 415 1641
+ 431 477
+ 415 1643
+ 1642 1644
= 1645 8
+ 51 1642
+ 51 1644
+ 1647 1648
= 1649 234
imp 1646 1650
imp 928 1651
all 1652
all 1653
+ 470 1118
+ 454 1655
+ 431 1656
+ 1657 96
= 1658 8
+ 51 1657
+ 1660 499
= 1661 234
imp 1659 1662
imp 928 1663
all 1664
all 1665
all 1666
spec 956 1605 957
spec 1667 1608 1668
spec 1654 1 1669
spec 1639 1391 1670
spec 1625 0 1671
mp 909 1672 963
+ 1604 1607
= 1674 781
+ 1614 1616
= 1676 793
+ 51 1614
+ 51 1616
+ 1678 1679
= 1680 1452
imp 1677 1681
imp 909 1682
+ 1627 1629
= 1684 8
+ 51 1627
+ 51 1629
+ 1686 1687
= 1688 923
imp 1685 1689
imp 909 1690
all 1691
+ 1641 1643
= 1693 8
+ 51 1641
+ 51 1643
+ 1695 1696
= 1697 234
imp 1694 1698
imp 928 1699
all 1700
all 1701
+ 1656 96
= 1703 8
+ 51 1656
+ 1705 499
= 1706 234
imp 1704 1707
imp 928 1708
all 1709
all 1710
all 1711
spec 956 1604 957
spec 1712 1607 1713
spec 1702 1 1714
spec 1692 781 1715
spec 1683 8 1716
mp 909 1717 963
+ 1603 417
= 1719 780
+ 1613 433
= 1721 792
+ 51 1613
+ 51 433
+ 1723 1724
= 1725 912
imp 1722 1726
imp 909 1727
+ 1626 456
= 1729 8
+ 51 1626
+ 51 456
+ 1731 1732
= 1733 923
imp 1730 1734
imp 909 1735
all 1736
+ 1640 477
= 1738 8
+ 51 1640
+ 51 477
+ 1740 1741
= 1742 234
imp 1739 1743
imp 928 1744
all 1745
all 1746
+ 1655 96
= 1748 8
+ 51 1655
+ 1750 499
= 1751 234
imp 1749 1752
imp 928 1753
all 1754
all 1755
all 1756
spec 956 1603 957
spec 1757 417 1758
spec 1747 1 1759
spec 1737 780 1760
spec 1728 20 1761
mp 909 1762 963
+ 55 1079
+ 1764 660
= 1765 969
imp 1225 1766
imp 425 1767
+ 55 1091
+ 1769 669
= 1770 464
imp 1232 1771
imp 425 1772
all 1773
+ 55 1104
+ 1775 678
= 1776 234
imp 1240 1777
imp 469 1778
all 1779
all 1780
+ 55 1118
+ 1782 499
= 1783 234
imp 1249 1784
imp 469 1785
all 1786
all 1787
all 1788
spec 515 1070 528
spec 1789 416 1790
spec 1781 54 1791
spec 1774 416 1792
spec 1768 96 1793
mp 425 1794 534
mp 1223 1795 1294
mp 1720 1763 1796
mp 1675 1718 1797
mp 1612 1673 1798
= 54 1609
= 96 1606
+ 413 1615
= 111 1802
= 54 0
+ 1802 0
= 260 1805
imp 1804 1806
imp 1803 1807
= 224 8
= 347 11
imp 1804 1810
imp 1809 1811
all 1812
= 223 8
+ 223 20
= 1815 11
imp 204 1816
imp 1814 1817
all 1818
all 1819
spec 211 96 259
spec 1820 54 1821
spec 1813 1606 1822
spec 1808 1609 1823
= 0 1802
= 1802 0
spec 6 96 259
+ 1 1605
+ 1 1615
= 1829 5
= 1615 0
+ 1 1604
+ 1 1614
= 1833 5
= 1614 0
+ 1 1603
+ 1 1613
= 1837 5
= 1613 0
+ 96 1
add0 96
law 1841
+ 96 1070
+ 111 1079
= 1844 112
refl 1843
law 1846
subst 1845 1070 1 1344 1847
= 1613 1348
spec 56 96 259
refl 1603
law 1851
subst 1849 398 96 1850 1852
subst 1839 1843 1840 1848 1853
subst 1839 1840 96 1842 1854
refl 1836
law 1856
subst 1838 1603 96 1855 1857
+ 0 1613
= 1614 1859
refl 1604
law 1861
subst 1860 216 1 1361 1862
subst 1835 1836 1279 1858 1863
subst 1835 1279 96 1827 1864
refl 1832
law 1866
subst 1834 1604 96 1865 1867
+ 0 1614
= 1615 1869
refl 1605
law 1871
subst 1870 413 1 1372 1872
subst 1831 1832 1279 1868 1873
subst 1831 1279 96 1827 1874
refl 1828
law 1876
subst 1830 1605 96 1875 1877
+ 0 1615
= 1802 1879
spec 52 0 259
refl 1606
law 1882
subst 1880 51 1 1881 1883
subst 1826 1828 1279 1878 1884
subst 1826 1279 96 1827 1885
subst 1825 1606 96 1886 1883
mp 1801 1824 1887
= 54 1608
+ 413 0
= 54 1890
imp 1804 1891
spec 221 0 259
spec 220 54 1893
spec 1892 1608 1894
= 54 1607
= 54 217
imp 1804 1897
+ 414 0
= 8 1899
imp 88 1900
all 1901
spec 221 8 259
spec 1902 54 1903
spec 1898 1607 1904
= 54 417
= 54 1899
imp 1804 1907
+ 415 0
= 8 1909
imp 88 1910
all 1911
spec 221 20 259
spec 1912 54 1913
spec 1908 417 1914
= 54 416
= 54 1909
imp 1804 1917
+ 431 0
= 8 1919
imp 88 1920
all 1921
spec 221 96 259
spec 1922 54 1923
spec 1918 416 1924
= 54 54
= 54 1919
imp 1804 1927
+ 454 0
= 8 1929
imp 88 1930
all 1931
spec 221 111 259
spec 1932 54 1933
spec 1928 54 1934
refl 54
law 1936
mp 1926 1935 1937
mp 1916 1925 1938
mp 1906 1915 1939
mp 1896 1905 1940
mp 1889 1895 1941
mp 1800 1888 1942
subst 1602 1610 1392 1799 1943
mp 1579 1601 1944
+ 413 1399
= 0 1946
= 1946 0
+ 1 8
spec 6 8 259
+ 1 1393
+ 1 1399
= 1952 5
= 1399 0
+ 8 1
add0 8
law 1956
+ 8 1072
+ 20 1081
= 1959 28
refl 1958
law 1961
subst 1960 1072 1 1366 1962
= 1399 1370
spec 56 8 259
refl 1393
law 1966
subst 1964 396 8 1965 1967
subst 1954 1958 1955 1963 1968
subst 1954 1955 8 1957 1969
refl 1951
law 1971
subst 1953 1393 8 1970 1972
+ 0 1399
= 1946 1974
refl 1394
law 1976
subst 1975 51 1 1881 1977
subst 1948 1951 1949 1973 1978
subst 1948 1949 8 1950 1979
subst 1947 1394 8 1980 1977
mp 1578 1945 1981
subst 1303 1395 1075 1577 1982
mp 1299 1390 1983
subst 1069 1076 783 1298 1984
mp 1044 1068 1985
+ 413 798
= 0 1987
= 1987 0
+ 1 111
spec 6 111 259
+ 1 787
+ 1 798
= 1993 5
= 798 0
+ 1 786
+ 1 797
= 1997 5
= 797 0
+ 1 785
+ 1 796
= 2001 5
= 796 0
+ 1 784
+ 1 795
= 2005 5
= 795 0
+ 111 1
add0 111
law 2009
= 795 2
spec 56 111 259
refl 784
law 2013
subst 2011 399 111 2012 2014
subst 2007 2008 111 2010 2015
refl 2004
law 2017
subst 2006 784 111 2016 2018
+ 0 795
= 796 2020
refl 785
law 2022
subst 2021 414 1 1350 2023
subst 2003 2004 1990 2019 2024
subst 2003 1990 111 1991 2025
refl 2000
law 2027
subst 2002 785 111 2026 2028
+ 0 796
= 797 2030
refl 786
law 2032
subst 2031 216 1 1361 2033
subst 1999 2000 1990 2029 2034
subst 1999 1990 111 1991 2035
refl 1996
law 2037
subst 1998 786 111 2036 2038
+ 0 797
= 798 2040
refl 787
law 2042
subst 2041 413 1 1372 2043
subst 1995 1996 1990 2039 2044
subst 1995 1990 111 1991 2045
refl 1992
law 2047
subst 1994 787 111 2046 2048
+ 0 798
= 1987 2050
refl 788
law 2052
subst 2051 51 1 1881 2053
subst 1989 1992 1990 2049 2054
subst 1989 1990 111 1991 2055
subst 1988 788 111 2056 2053
mp 1043 1986 2057
subst 779 789 412 1042 2058
mp 750 778 2059
+ 54 20
= 720 0
+ 397 1071
+ 413 2063
+ 51 2064
+ 1609 2065
+ 1608 2064
= 2067 419
+ 398 1080
+ 216 2069
+ 1617 2070
= 2071 435
+ 51 2070
+ 1621 2073
= 2074 443
imp 2072 2075
imp 909 2076
+ 399 1092
+ 414 2078
+ 1630 2079
= 2080 8
+ 51 2079
+ 1634 2082
= 2083 923
imp 2081 2084
imp 909 2085
all 2086
+ 426 1105
+ 415 2088
+ 1644 2089
= 2090 8
+ 51 2089
+ 1648 2092
= 2093 234
imp 2091 2094
imp 928 2095
all 2096
all 2097
+ 475 841
+ 454 2099
+ 431 2100
+ 2101 96
= 2102 8
+ 51 2101
+ 2104 499
= 2105 234
imp 2103 2106
imp 928 2107
all 2108
all 2109
all 2110
spec 956 1608 957
spec 2111 2064 2112
spec 2098 1 2113
spec 2087 419 2114
spec 2077 0 2115
mp 909 2116 963
+ 1607 2063
= 2118 418
+ 1616 2069
= 2120 434
+ 51 2069
+ 1679 2122
= 2123 541
imp 2121 2124
imp 909 2125
+ 1629 2078
= 2127 8
+ 51 2078
+ 1687 2129
= 2130 923
imp 2128 2131
imp 909 2132
all 2133
+ 1643 2088
= 2135 8
+ 51 2088
+ 1696 2137
= 2138 234
imp 2136 2139
imp 928 2140
all 2141
all 2142
+ 2100 96
= 2144 8
+ 51 2100
+ 2146 499
= 2147 234
imp 2145 2148
imp 928 2149
all 2150
all 2151
all 2152
spec 956 1607 957
spec 2153 2063 2154
spec 2143 1 2155
spec 2134 418 2156
spec 2126 8 2157
mp 909 2158 963
+ 417 1071
= 2160 417
+ 433 1080
= 2162 433
+ 55 1080
+ 1724 2164
= 2165 589
imp 2163 2166
imp 585 2167
+ 456 1092
= 2169 8
+ 55 1092
+ 1732 2171
= 2172 464
imp 2170 2173
imp 585 2174
all 2175
+ 477 1105
= 2177 8
+ 55 1105
+ 1741 2179
= 2180 234
imp 2178 2181
imp 604 2182
all 2183
all 2184
+ 2099 96
= 2186 8
+ 51 2099
+ 2188 618
= 2189 234
imp 2187 2190
imp 604 2191
all 2192
all 2193
all 2194
spec 634 417 647
spec 2195 1071 2196
spec 2185 54 2197
spec 2176 417 2198
spec 2168 20 2199
mp 585 2200 653
+ 660 1226
= 2202 660
imp 1522 2203
imp 909 2204
+ 669 1233
= 2206 923
imp 1528 2207
imp 909 2208
all 2209
+ 678 1241
= 2211 234
imp 1535 2212
imp 928 2213
all 2214
all 2215
+ 51 841
+ 2217 499
= 2218 234
imp 995 2219
imp 928 2220
all 2221
all 2222
all 2223
spec 956 416 957
spec 2224 1070 2225
spec 2216 1 2226
spec 2210 416 2227
spec 2205 96 2228
mp 909 2229 963
mp 1520 2230 1573
mp 2161 2201 2231
mp 2119 2159 2232
mp 2068 2117 2233
= 20 2065
+ 413 1617
= 54 2236
+ 2236 0
= 720 2238
imp 253 2239
imp 2237 2240
= 54 8
= 111 0
+ 54 111
= 2244 11
imp 2243 2245
imp 2242 2246
all 2247
= 2061 11
imp 204 2249
imp 2242 2250
all 2251
all 2252
spec 211 54 259
spec 2253 20 2254
spec 2248 1609 2255
spec 2241 2065 2256
mp 1800 2257 1942
+ 413 2070
= 0 2259
= 2259 0
+ 1 20
spec 6 20 259
+ 1 2064
+ 1 2070
= 2265 5
= 2070 0
+ 1 2063
+ 1 2069
= 2269 5
= 2069 0
+ 20 1
add0 20
law 2273
+ 20 1071
+ 96 1080
= 2276 97
refl 2275
law 2278
subst 2277 1071 1 1355 2279
= 2069 1359
spec 56 20 259
refl 2063
law 2283
subst 2281 397 20 2282 2284
subst 2271 2275 2272 2280 2285
subst 2271 2272 20 2274 2286
refl 2268
law 2288
subst 2270 2063 20 2287 2289
+ 0 2069
= 2070 2291
refl 2064
law 2293
subst 2292 413 1 1372 2294
subst 2267 2268 2262 2290 2295
subst 2267 2262 20 2263 2296
refl 2264
law 2298
subst 2266 2064 20 2297 2299
+ 0 2070
= 2259 2301
refl 2065
law 2303
subst 2302 51 1 1881 2304
subst 2261 2264 2262 2300 2305
subst 2261 2262 20 2263 2306
subst 2260 2065 20 2307 2304
mp 2235 2258 2308
subst 2062 2066 420 2234 2309
spec 214 20 259
subst 753 2061 420 2310 2311
mp 749 2060 2312
subst 407 421 405 748 2313
refl 386
law 2315
subst 406 386 405 2314 2316
+ 51 1073
+ 405 2318
+ 404 1073
= 2320 404
+ 440 1082
= 2322 440
+ 51 1082
+ 445 2324
= 2325 445
imp 2323 2326
imp 425 2327
+ 449 400
+ 426 2329
+ 399 2330
+ 398 2331
+ 2332 1094
= 2333 8
+ 55 2332
+ 51 1094
+ 2335 2336
= 2337 464
imp 2334 2338
imp 425 2339
all 2340
+ 470 400
+ 449 2342
+ 426 2343
+ 399 2344
+ 2345 1107
= 2346 8
+ 55 2345
+ 51 1107
+ 2348 2349
= 2350 234
imp 2347 2351
imp 469 2352
all 2353
all 2354
+ 491 400
+ 470 2356
+ 449 2357
+ 426 2358
+ 2359 96
= 2360 8
+ 55 2359
+ 2362 499
= 2363 234
imp 2361 2364
imp 469 2365
all 2366
all 2367
all 2368
spec 515 404 528
spec 2369 1073 2370
spec 2355 54 2371
spec 2341 404 2372
spec 2328 0 2373
mp 425 2374 534
+ 403 1072
= 2376 403
+ 439 1081
= 2378 439
+ 543 1142
= 2380 543
imp 2379 2381
imp 425 2382
+ 2331 1093
= 2384 8
+ 55 2331
+ 2386 1149
= 2387 464
imp 2385 2388
imp 425 2389
all 2390
+ 2344 1106
= 2392 8
+ 55 2344
+ 2394 1157
= 2395 234
imp 2393 2396
imp 469 2397
all 2398
all 2399
+ 2358 96
= 2401 8
+ 55 2358
+ 2403 499
= 2404 234
imp 2402 2405
imp 469 2406
all 2407
all 2408
all 2409
spec 515 403 528
spec 2410 1072 2411
spec 2400 54 2412
spec 2391 403 2413
spec 2383 8 2414
mp 425 2415 534
+ 402 1071
= 2417 402
+ 438 1080
= 2419 438
+ 591 1184
= 2421 591
imp 2420 2422
imp 425 2423
+ 2330 1092
= 2425 8
+ 55 2330
+ 2427 1191
= 2428 464
imp 2426 2429
imp 425 2430
all 2431
+ 2343 1105
= 2433 8
+ 55 2343
+ 2435 1199
= 2436 234
imp 2434 2437
imp 469 2438
all 2439
all 2440
+ 2357 96
= 2442 8
+ 55 2357
+ 2444 499
= 2445 234
imp 2443 2446
imp 469 2447
all 2448
all 2449
all 2450
spec 515 402 528
spec 2451 1071 2452
spec 2441 54 2453
spec 2432 402 2454
spec 2424 20 2455
mp 425 2456 534
+ 401 1070
= 2458 401
+ 437 1079
= 2460 437
+ 662 1226
= 2462 662
imp 2461 2463
imp 425 2464
+ 2329 1091
= 2466 8
+ 55 2329
+ 2468 1233
= 2469 464
imp 2467 2470
imp 425 2471
all 2472
+ 2342 1104
= 2474 8
+ 55 2342
+ 2476 1241
= 2477 234
imp 2475 2478
imp 469 2479
all 2480
all 2481
+ 2356 96
= 2483 8
+ 55 2356
+ 2485 499
= 2486 234
imp 2484 2487
imp 469 2488
all 2489
all 2490
all 2491
spec 515 401 528
spec 2492 1070 2493
spec 2482 54 2494
spec 2473 401 2495
spec 2465 96 2496
mp 425 2497 534
+ 400 1
= 2499 400
+ 706 1264
= 2501 706
imp 2500 2502
imp 425 2503
= 2499 8
= 2501 464
imp 2505 2506
imp 425 2507
all 2508
= 2501 234
imp 2505 2510
imp 469 2511
all 2512
all 2513
+ 400 96
= 2515 8
+ 706 499
= 2517 234
imp 2516 2518
imp 469 2519
all 2520
all 2521
all 2522
spec 515 400 528
spec 2523 1 2524
spec 2514 54 2525
spec 2509 400 2526
spec 2504 111 2527
mp 425 2528 534
spec 3 400 259
mp 2500 2529 2530
mp 2459 2498 2531
mp 2418 2457 2532
mp 2377 2416 2533
mp 2321 2375 2534
= 1 2318
= 387 405
+ 396 440
= 319 2538
= 1 0
+ 2538 0
= 394 2541
imp 2540 2542
imp 2539 2543
= 345 8
+ 345 1
= 2546 11
imp 2540 2547
imp 2545 2548
all 2549
= 371 8
+ 371 20
= 2552 11
imp 204 2553
imp 2551 2554
all 2555
all 2556
spec 211 387 259
spec 2557 1 2558
spec 2550 405 2559
spec 2544 2318 2560
= 319 0
+ 54 327
+ 54 318
= 2564 0
+ 397 409
+ 396 2566
+ 55 2567
+ 1609 2568
+ 1608 2567
= 2570 404
+ 398 428
+ 397 2572
+ 1617 2573
= 2574 440
+ 55 2573
+ 1621 2576
= 2577 445
imp 2575 2578
imp 585 2579
+ 399 451
+ 398 2581
+ 1630 2582
= 2583 8
+ 55 2582
+ 1634 2585
= 2586 464
imp 2584 2587
imp 585 2588
all 2589
+ 426 472
+ 399 2591
+ 1644 2592
= 2593 8
+ 55 2592
+ 1648 2595
= 2596 234
imp 2594 2597
imp 604 2598
all 2599
all 2600
+ 2104 618
= 2602 234
imp 2103 2603
imp 604 2604
all 2605
all 2606
all 2607
spec 634 1608 647
spec 2608 2567 2609
spec 2601 54 2610
spec 2590 404 2611
spec 2580 0 2612
mp 585 2613 653
+ 1607 2566
= 2615 403
+ 1616 2572
= 2617 439
+ 55 2572
+ 1679 2619
= 2620 543
imp 2618 2621
imp 585 2622
+ 1629 2581
= 2624 8
+ 55 2581
+ 1687 2626
= 2627 464
imp 2625 2628
imp 585 2629
all 2630
+ 1643 2591
= 2632 8
+ 55 2591
+ 1696 2634
= 2635 234
imp 2633 2636
imp 604 2637
all 2638
all 2639
+ 2146 618
= 2641 234
imp 2145 2642
imp 604 2643
all 2644
all 2645
all 2646
spec 634 1607 647
spec 2647 2566 2648
spec 2640 54 2649
spec 2631 403 2650
spec 2623 8 2651
mp 585 2652 653
+ 417 409
= 2654 402
+ 433 428
= 2656 438
+ 55 428
+ 1724 2658
= 2659 591
imp 2657 2660
imp 585 2661
+ 456 451
= 2663 8
+ 55 451
+ 1732 2665
= 2666 464
imp 2664 2667
imp 585 2668
all 2669
+ 477 472
= 2671 8
+ 55 472
+ 1741 2673
= 2674 234
imp 2672 2675
imp 604 2676
all 2677
all 2678
spec 2195 409 2196
spec 2679 54 2680
spec 2670 402 2681
spec 2662 20 2682
mp 585 2683 653
+ 416 408
= 2685 401
+ 432 427
= 2687 437
+ 660 659
= 2689 662
imp 2688 2690
imp 585 2691
+ 455 450
= 2693 8
+ 669 668
= 2695 464
imp 2694 2696
imp 585 2697
all 2698
+ 476 471
= 2700 8
+ 678 677
= 2702 234
imp 2701 2703
imp 604 2704
all 2705
all 2706
+ 2217 618
= 2708 234
imp 995 2709
imp 604 2710
all 2711
all 2712
all 2713
spec 634 416 647
spec 2714 408 2715
spec 2707 54 2716
spec 2699 401 2717
spec 2692 96 2718
mp 585 2719 653
+ 704 703
= 2721 706
imp 702 2722
imp 585 2723
= 2721 464
imp 710 2725
imp 585 2726
all 2727
= 2721 234
imp 710 2729
imp 604 2730
all 2731
all 2732
spec 1031 54 1032
spec 2733 54 2734
spec 2728 400 2735
spec 2724 111 2736
mp 585 2737 653
mp 702 2738 743
mp 2686 2720 2739
mp 2655 2684 2740
mp 2616 2653 2741
mp 2571 2614 2742
= 327 2568
= 318 0
= 2564 2238
imp 2745 2746
imp 2237 2747
= 344 0
+ 54 344
= 2750 11
imp 2749 2751
imp 2242 2752
all 2753
spec 2253 327 2254
spec 2754 1609 2755
spec 2748 2568 2756
mp 1800 2757 1942
+ 413 2566
+ 55 2759
+ 2760 1394
+ 2759 1393
= 2762 2567
+ 216 2572
+ 2764 1399
= 2765 2573
+ 55 2764
+ 2767 1403
= 2768 2576
imp 2766 2769
imp 425 2770
+ 414 2581
+ 2772 1409
= 2773 8
+ 55 2772
+ 2775 1413
= 2776 464
imp 2774 2777
imp 425 2778
all 2779
+ 415 2591
+ 2781 1420
= 2782 8
+ 55 2781
+ 2784 1424
= 2785 234
imp 2783 2786
imp 469 2787
all 2788
all 2789
+ 449 493
+ 431 2791
+ 2792 96
= 2793 8
+ 55 2792
+ 2795 499
= 2796 234
imp 2794 2797
imp 469 2798
all 2799
all 2800
all 2801
spec 515 2759 528
spec 2802 1393 2803
spec 2790 54 2804
spec 2780 2567 2805
spec 2771 0 2806
mp 425 2807 534
+ 2566 1072
= 2809 2566
+ 2572 1081
= 2811 2572
+ 51 2572
+ 2813 1453
= 2814 2619
imp 2812 2815
imp 585 2816
+ 2581 1093
= 2818 8
+ 51 2581
+ 2820 1461
= 2821 464
imp 2819 2822
imp 585 2823
all 2824
+ 2591 1106
= 2826 8
+ 51 2591
+ 2828 1470
= 2829 234
imp 2827 2830
imp 604 2831
all 2832
all 2833
+ 2791 96
= 2835 8
+ 51 2791
+ 2837 618
= 2838 234
imp 2836 2839
imp 604 2840
all 2841
all 2842
all 2843
spec 634 2566 647
spec 2844 1072 2845
spec 2834 54 2846
spec 2825 2566 2847
spec 2817 8 2848
mp 585 2849 653
+ 409 1071
= 2851 409
+ 428 1080
= 2853 428
+ 2658 1184
= 2855 2658
imp 2854 2856
imp 425 2857
+ 451 1092
= 2859 8
+ 2665 1191
= 2861 464
imp 2860 2862
imp 425 2863
all 2864
+ 472 1105
= 2866 8
+ 2673 1199
= 2868 234
imp 2867 2869
imp 469 2870
all 2871
all 2872
+ 55 493
+ 2874 499
= 2875 234
imp 616 2876
imp 469 2877
all 2878
all 2879
all 2880
spec 515 409 528
spec 2881 1071 2882
spec 2873 54 2883
spec 2865 409 2884
spec 2858 20 2885
mp 425 2886 534
+ 408 1070
= 2888 408
+ 427 1079
= 2890 427
+ 659 1226
= 2892 659
imp 2891 2893
imp 425 2894
+ 450 1091
= 2896 8
+ 668 1233
= 2898 464
imp 2897 2899
imp 425 2900
all 2901
+ 471 1104
= 2903 8
+ 677 1241
= 2905 234
imp 2904 2906
imp 469 2907
all 2908
all 2909
spec 694 1070 695
spec 2910 54 2911
spec 2902 408 2912
spec 2895 96 2913
mp 425 2914 534
+ 703 1264
= 2916 703
imp 425 2917
imp 425 2918
= 2916 464
imp 1015 2920
imp 425 2921
all 2922
= 2916 234
imp 1015 2924
imp 469 2925
all 2926
all 2927
spec 728 1 729
spec 2928 54 2929
spec 2923 54 2930
spec 2919 111 2931
mp 425 2932 534
mp 425 2933 534
mp 2889 2915 2934
mp 2852 2887 2935
mp 2810 2850 2936
mp 2763 2808 2937
= 326 2760
+ 396 2764
= 317 2940
+ 2940 0
= 318 2942
imp 204 2943
imp 2941 2944
= 343 8
= 344 11
imp 253 2947
imp 2946 2948
all 2949
= 369 8
+ 369 20
= 2952 11
imp 204 2953
imp 2951 2954
all 2955
all 2956
spec 211 326 259
spec 2957 8 2958
spec 2950 2760 2959
spec 2945 1394 2960
= 317 0
+ 398 784
+ 216 2963
+ 413 2964
+ 51 2965
+ 55 419
+ 2966 2967
+ 2965 419
= 2969 2759
+ 399 795
+ 414 2971
+ 216 2972
+ 2973 435
= 2974 2764
+ 51 2973
+ 55 435
+ 2976 2977
= 2978 2767
imp 2975 2979
imp 585 2980
+ 426 810
+ 415 2982
+ 414 2983
+ 2984 458
= 2985 8
+ 51 2984
+ 55 458
+ 2987 2988
= 2989 464
imp 2986 2990
imp 585 2991
all 2992
+ 449 826
+ 431 2994
+ 415 2995
+ 2996 479
= 2997 8
+ 51 2996
+ 55 479
+ 2999 3000
= 3001 234
imp 2998 3002
imp 604 3003
all 3004
all 3005
+ 491 1
+ 470 3007
+ 454 3008
+ 431 3009
+ 3010 96
= 3011 8
+ 51 3010
+ 3013 618
= 3014 234
imp 3012 3015
imp 604 3016
all 3017
all 3018
all 3019
spec 634 2965 647
spec 3020 419 3021
spec 3006 54 3022
spec 2993 2759 3023
spec 2981 0 3024
mp 585 3025 653
+ 2964 418
= 3027 2566
+ 2972 434
= 3029 2572
+ 51 2972
+ 3031 541
= 3032 2813
imp 3030 3033
imp 909 3034
+ 2983 457
= 3036 8
+ 51 2983
+ 3038 550
= 3039 923
imp 3037 3040
imp 909 3041
all 3042
+ 2995 478
= 3044 8
+ 51 2995
+ 3046 559
= 3047 234
imp 3045 3048
imp 928 3049
all 3050
all 3051
+ 3009 96
= 3053 8
+ 51 3009
+ 3055 499
= 3056 234
imp 3054 3057
imp 928 3058
all 3059
all 3060
all 3061
spec 956 2964 957
spec 3062 418 3063
spec 3052 1 3064
spec 3043 2566 3065
spec 3035 8 3066
mp 909 3067 963
+ 2963 417
= 3069 409
+ 2971 433
= 3071 428
+ 51 2971
+ 3073 589
= 3074 2658
imp 3072 3075
imp 585 3076
+ 2982 456
= 3078 8
+ 51 2982
+ 3080 598
= 3081 464
imp 3079 3082
imp 585 3083
all 3084
+ 2994 477
= 3086 8
+ 51 2994
+ 3088 608
= 3089 234
imp 3087 3090
imp 604 3091
all 3092
all 3093
+ 3008 96
= 3095 8
+ 51 3008
+ 3097 618
= 3098 234
imp 3096 3099
imp 604 3100
all 3101
all 3102
all 3103
spec 634 2963 647
spec 3104 417 3105
spec 3094 54 3106
spec 3085 409 3107
spec 3077 20 3108
mp 585 3109 653
+ 784 416
= 3111 408
+ 795 432
= 3113 427
+ 55 795
+ 3115 660
= 3116 659
imp 3114 3117
imp 425 3118
+ 810 455
= 3120 8
+ 55 810
+ 3122 669
= 3123 464
imp 3121 3124
imp 425 3125
all 3126
+ 826 476
= 3128 8
+ 55 826
+ 3130 678
= 3131 234
imp 3129 3132
imp 469 3133
all 3134
all 3135
+ 3007 96
= 3137 8
+ 55 3007
+ 3139 499
= 3140 234
imp 3138 3141
imp 469 3142
all 3143
all 3144
all 3145
spec 515 784 528
spec 3146 416 3147
spec 3136 54 3148
spec 3127 408 3149
spec 3119 96 3150
mp 425 3151 534
+ 1010 704
= 3153 703
imp 585 3154
imp 425 3155
= 3153 464
imp 1269 3157
imp 425 3158
all 3159
= 3153 234
imp 1269 3161
imp 469 3162
all 3163
all 3164
+ 1010 499
= 3166 234
imp 1280 3167
imp 469 3168
all 3169
all 3170
all 3171
spec 515 1 528
spec 3172 54 3173
spec 3165 54 3174
spec 3160 54 3175
spec 3156 111 3176
mp 425 3177 534
mp 585 3178 653
mp 3112 3152 3179
mp 3070 3110 3180
mp 3028 3068 3181
mp 2970 3026 3182
= 283 2967
= 325 2966
+ 413 2973
= 316 3186
= 267 0
+ 3186 0
= 317 3189
imp 3188 3190
imp 3187 3191
= 342 8
= 343 11
imp 1303 3194
imp 3193 3195
all 3196
= 368 8
+ 368 20
= 3199 11
imp 204 3200
imp 3198 3201
all 3202
all 3203
spec 211 325 259
spec 3204 283 3205
spec 3197 2966 3206
spec 3192 2967 3207
= 316 0
+ 1606 788
+ 1605 787
= 3211 2965
+ 1615 798
= 3213 2973
+ 1620 802
= 3215 2976
imp 3214 3216
imp 909 3217
+ 1628 813
= 3219 8
+ 1633 817
= 3221 923
imp 3220 3222
imp 909 3223
all 3224
+ 1642 829
= 3226 8
+ 1647 833
= 3228 234
imp 3227 3229
imp 928 3230
all 3231
all 3232
spec 1667 787 1668
spec 3233 1 3234
spec 3225 2965 3235
spec 3218 0 3236
mp 909 3237 963
+ 1604 786
= 3239 2964
+ 1614 797
= 3241 2972
+ 1678 866
= 3243 3031
imp 3242 3244
imp 909 3245
+ 1627 812
= 3247 8
+ 1686 874
= 3249 923
imp 3248 3250
imp 909 3251
all 3252
+ 1641 828
= 3254 8
+ 1695 883
= 3256 234
imp 3255 3257
imp 928 3258
all 3259
all 3260
spec 1712 786 1713
spec 3261 1 3262
spec 3253 2964 3263
spec 3246 8 3264
mp 909 3265 963
+ 1603 785
= 3267 2963
+ 1613 796
= 3269 2971
+ 1723 913
= 3271 3073
imp 3270 3272
imp 909 3273
+ 1626 811
= 3275 8
+ 1731 921
= 3277 923
imp 3276 3278
imp 909 3279
all 3280
+ 1640 827
= 3282 8
+ 1740 932
= 3284 234
imp 3283 3285
imp 928 3286
all 3287
all 3288
spec 1757 785 1758
spec 3289 1 3290
spec 3281 2963 3291
spec 3274 20 3292
mp 909 3293 963
+ 1070 784
= 3295 784
+ 1079 795
= 3297 795
+ 1764 970
= 3299 3115
imp 3298 3300
imp 425 3301
+ 1091 810
= 3303 8
+ 1769 978
= 3305 464
imp 3304 3306
imp 425 3307
all 3308
+ 1104 826
= 3310 8
+ 1775 987
= 3312 234
imp 3311 3313
imp 469 3314
all 3315
all 3316
spec 1789 784 1790
spec 3317 54 3318
spec 3309 784 3319
spec 3302 96 3320
mp 425 3321 534
+ 1264 1010
= 3323 1010
imp 909 3324
imp 585 3325
= 908 8
= 3323 464
imp 3327 3328
imp 585 3329
all 3330
= 3323 234
imp 3327 3332
imp 604 3333
all 3334
all 3335
+ 1264 618
= 3337 234
imp 1280 3338
imp 604 3339
all 3340
all 3341
all 3342
spec 634 1 647
spec 3343 1 3344
spec 3336 54 3345
spec 3331 1 3346
spec 3326 111 3347
mp 585 3348 653
mp 909 3349 963
mp 3296 3322 3350
mp 3268 3294 3351
mp 3240 3266 3352
mp 3212 3238 3353
= 316 1805
imp 1047 3355
imp 1803 3356
= 342 11
imp 1053 3358
imp 1809 3359
all 3360
spec 1820 111 1821
spec 3361 1606 3362
spec 3357 788 3363
mp 1801 3364 1887
mp 1043 3365 2057
subst 3209 3210 2966 3354 3366
mp 3185 3208 3367
+ 420 1074
+ 419 1073
= 3370 419
+ 435 1082
= 3372 435
+ 443 1085
= 3374 2977
imp 3373 3375
imp 585 3376
+ 458 1094
= 3378 8
+ 462 1097
= 3380 464
imp 3379 3381
imp 585 3382
all 3383
+ 479 1107
= 3385 8
+ 483 1110
= 3387 234
imp 3386 3388
imp 604 3389
all 3390
all 3391
+ 449 2099
+ 431 3393
+ 3394 96
= 3395 8
+ 51 3394
+ 3397 618
= 3398 234
imp 3396 3399
imp 604 3400
all 3401
all 3402
all 3403
spec 634 419 647
spec 3404 1073 3405
spec 3392 54 3406
spec 3384 419 3407
spec 3377 0 3408
mp 585 3409 653
+ 418 1072
= 3411 418
+ 434 1081
= 3413 434
+ 541 1142
= 3415 541
imp 3414 3416
imp 909 3417
+ 457 1093
= 3419 8
+ 550 1149
= 3421 923
imp 3420 3422
imp 909 3423
all 3424
+ 478 1106
= 3426 8
+ 559 1157
= 3428 234
imp 3427 3429
imp 928 3430
all 3431
all 3432
+ 3393 96
= 3434 8
+ 51 3393
+ 3436 499
= 3437 234
imp 3435 3438
imp 928 3439
all 3440
all 3441
all 3442
spec 956 418 957
spec 3443 1072 3444
spec 3433 1 3445
spec 3425 418 3446
spec 3418 8 3447
mp 909 3448 963
+ 589 1184
= 3450 589
imp 2163 3451
imp 425 3452
+ 598 1191
= 3454 464
imp 2170 3455
imp 425 3456
all 3457
+ 608 1199
= 3459 234
imp 2178 3460
imp 469 3461
all 3462
all 3463
+ 55 2099
+ 3465 499
= 3466 234
imp 2187 3467
imp 469 3468
all 3469
all 3470
all 3471
spec 515 417 528
spec 3472 1071 3473
spec 3464 54 3474
spec 3458 417 3475
spec 3453 20 3476
mp 425 3477 534
mp 2161 3478 2231
mp 3412 3449 3479
mp 3371 3410 3480
= 282 420
+ 413 435
= 266 3483
+ 3483 0
= 267 3485
imp 88 3486
imp 3484 3487
= 260 8
= 329 11
imp 204 3490
imp 3489 3491
all 3492
+ 347 20
= 3494 11
imp 204 3495
imp 1586 3496
all 3497
all 3498
spec 211 282 259
spec 3499 0 3500
spec 3493 420 3501
spec 3488 1074 3502
= 266 0
+ 2065 1609
+ 2064 1608
= 3506 419
+ 2070 1617
= 3508 435
+ 2073 1621
= 3510 443
imp 3509 3511
imp 909 3512
+ 2079 1630
= 3514 8
+ 2082 1634
= 3516 923
imp 3515 3517
imp 909 3518
all 3519
+ 2089 1644
= 3521 8
+ 2092 1648
= 3523 234
imp 3522 3524
imp 928 3525
all 3526
all 3527
+ 449 1119
+ 431 3529
+ 3530 96
= 3531 8
+ 51 3530
+ 3533 499
= 3534 234
imp 3532 3535
imp 928 3536
all 3537
all 3538
all 3539
spec 956 2064 957
spec 3540 1608 3541
spec 3528 1 3542
spec 3520 419 3543
spec 3513 0 3544
mp 909 3545 963
+ 2063 1607
= 3547 418
+ 2069 1616
= 3549 434
+ 2122 1679
= 3551 541
imp 3550 3552
imp 909 3553
+ 2078 1629
= 3555 8
+ 2129 1687
= 3557 923
imp 3556 3558
imp 909 3559
all 3560
+ 2088 1643
= 3562 8
+ 2137 1696
= 3564 234
imp 3563 3565
imp 928 3566
all 3567
all 3568
+ 3529 96
= 3570 8
+ 51 3529
+ 3572 499
= 3573 234
imp 3571 3574
imp 928 3575
all 3576
all 3577
all 3578
spec 956 2063 957
spec 3579 1607 3580
spec 3569 1 3581
spec 3561 418 3582
spec 3554 8 3583
mp 909 3584 963
+ 1071 417
= 3586 417
+ 1080 433
= 3588 433
+ 2164 1724
= 3590 589
imp 3589 3591
imp 425 3592
+ 1092 456
= 3594 8
+ 2171 1732
= 3596 464
imp 3595 3597
imp 425 3598
all 3599
+ 1105 477
= 3601 8
+ 2179 1741
= 3603 234
imp 3602 3604
imp 469 3605
all 3606
all 3607
+ 55 1119
+ 3609 499
= 3610 234
imp 1207 3611
imp 469 3612
all 3613
all 3614
all 3615
spec 515 1071 528
spec 3616 417 3617
spec 3608 54 3618
spec 3600 417 3619
spec 3593 20 3620
mp 425 3621 534
+ 1226 660
= 3623 660
imp 1225 3624
imp 909 3625
+ 1233 669
= 3627 923
imp 1232 3628
imp 909 3629
all 3630
+ 1241 678
= 3632 234
imp 1240 3633
imp 928 3634
all 3635
all 3636
+ 1250 499
= 3638 234
imp 1249 3639
imp 928 3640
all 3641
all 3642
all 3643
spec 956 1070 957
spec 3644 416 3645
spec 3637 1 3646
spec 3631 416 3647
spec 3626 96 3648
mp 909 3649 963
mp 1223 3650 1294
mp 3587 3622 3651
mp 3548 3585 3652
mp 3507 3546 3653
= 96 2259
+ 2259 0
= 266 3656
imp 1804 3657
imp 3655 3658
= 111 8
= 260 11
imp 1804 3661
imp 3660 3662
all 3663
+ 224 20
= 3665 11
imp 204 3666
imp 1809 3667
all 3668
all 3669
spec 211 20 259
spec 3670 54 3671
spec 3664 2065 3672
spec 3659 1609 3673
mp 2235 3674 2308
mp 1800 3675 1942
subst 3504 3505 420 3654 3676
mp 3482 3503 3677
mp 1300 3678 1389
subst 3188 3369 2967 3481 3679
mp 3184 3368 3680
subst 2962 2968 2760 3183 3681
mp 2939 2961 3682
mp 1578 3683 1981
subst 2745 2761 2568 2938 3684
mp 2744 2758 3685
subst 2565 2569 405 2743 3686
spec 214 327 259
subst 2562 2563 405 3687 3688
mp 2537 2561 3689
= 1 1073
= 1 1890
imp 2540 3692
spec 220 1 1893
spec 3693 1073 3694
= 1 1072
= 1 217
imp 2540 3697
spec 1902 1 1903
spec 3698 1072 3699
= 1 1071
= 1 1899
imp 2540 3702
spec 1912 1 1913
spec 3703 1071 3704
= 1 1070
= 1 1909
imp 2540 3707
spec 1922 1 1923
spec 3708 1070 3709
= 1 1
= 1 1919
imp 2540 3712
spec 1932 1 1933
spec 3713 1 3714
refl 1
law 3716
mp 3711 3715 3717
mp 3706 3710 3718
mp 3701 3705 3719
mp 3696 3700 3720
mp 3691 3695 3721
mp 2536 3690 3722
subst 395 2319 405 2535 3723
subst 395 405 386 2317 3724
mp 392 393 3725
intro 3726
mp 341 390 3727
+ 331 0
= 3729 317
imp 3730 83
all 3731
imp 3732 83
+ 350 0
= 3734 343
imp 3735 83
all 3736
imp 3737 83
+ 343 8
= 356 3739
imp 3740 83
all 3741
imp 3742 83
imp 307 3743
imp 3738 3744
+ 767 0
= 3746 369
imp 3747 83
all 3748
imp 3749 83
+ 769 0
+ 369 8
= 3751 3752
imp 3753 83
all 3754
imp 3755 83
imp 92 3756
imp 3750 3757
all 3758
+ 367 54
+ 3760 224
+ 111 3761
+ 3762 490
+ 3763 0
= 3764 96
imp 3765 83
all 3766
imp 3767 83
+ 3763 20
+ 3769 0
= 3770 119
imp 3771 83
all 3772
imp 3773 83
imp 92 3774
imp 3768 3775
all 3776
all 3777
spec 128 385 259
spec 3778 326 3779
spec 3759 130 3780
spec 3745 8 3781
= 270 267
imp 3783 83
all 3784
imp 3785 83
+ 330 0
= 3787 316
imp 3788 83
all 3789
imp 3790 83
+ 349 0
= 3792 342
imp 3793 83
all 3794
imp 3795 83
+ 223 0
= 3797 8
imp 3798 83
all 3799
imp 3800 83
+ 342 8
= 3734 3802
imp 3803 83
all 3804
imp 3805 83
imp 3801 3806
imp 3796 3807
+ 766 0
= 3809 368
imp 3810 83
all 3811
imp 3812 83
+ 1059 0
+ 368 8
= 3814 3815
imp 3816 83
all 3817
imp 3818 83
imp 92 3819
imp 3813 3820
all 3821
+ 3762 0
= 3823 96
imp 3824 83
all 3825
imp 3826 83
+ 3762 20
+ 3828 0
= 3829 119
imp 3830 83
all 3831
imp 3832 83
imp 92 3833
imp 3827 3834
all 3835
all 3836
spec 128 384 259
spec 3837 325 3838
spec 3822 111 3839
spec 3808 283 3840
+ 329 0
= 3842 224
imp 3843 83
all 3844
imp 3845 83
+ 348 0
= 3847 8
imp 3848 83
all 3849
imp 3850 83
+ 224 8
= 3792 3852
imp 3853 83
all 3854
imp 3855 83
imp 3851 3856
imp 248 3857
= 97 223
imp 3859 83
all 3860
imp 3861 83
+ 205 0
+ 223 8
= 3863 3864
imp 3865 83
all 3866
imp 3867 83
imp 92 3868
imp 3862 3869
all 3870
spec 128 0 259
spec 127 96 3872
spec 3871 267 3873
spec 3858 111 3874
= 0 96
spec 94 0 259
spec 93 96 3877
= 0 111
refl 96
law 3880
subst 3879 96 0 259 3881
mp 3876 3878 3882
mp 312 3875 3883
imp 1303 3851
spec 94 267 259
spec 3885 111 3886
mp 268 3887 259
mp 3846 3884 3888
mp 3791 3841 3889
= 111 283
imp 1047 3801
spec 94 111 259
spec 3892 283 3893
= 0 267
refl 283
law 3896
subst 3895 283 111 259 3897
mp 3891 3894 3898
mp 3786 3890 3899
mp 3733 3782 3900
mp 300 3901 259
mp 337 3728 3902
mp 324 328 3903
intro 3904
mp 301 315 3905
mp 178 294 3906
= 131 96
imp 3908 83
all 3909
imp 3910 83
imp 3911 83
= 296 8
imp 3913 83
all 3914
imp 3915 83
imp 3916 83
imp 3917 187
spec 201 8 259
spec 3918 20 3919
+ 331 96
s 3921
+ 3922 0
= 3923 3921
imp 3924 83
all 3925
imp 3926 83
+ 385 20
spec 143 3928 259
+ 317 130
+ 3930 0
= 3931 3921
imp 3932 83
all 3933
imp 3934 83
= 3923 3930
imp 3936 83
all 3937
imp 3938 83
+ 350 111
s 3940
+ 3941 0
+ 343 295
= 3942 3943
imp 3944 83
all 3945
imp 3946 83
+ 3943 0
= 3948 8
imp 3949 83
all 3950
imp 3951 83
= 3942 8
imp 3953 83
all 3954
imp 3955 83
imp 3952 3956
imp 3947 3957
+ 767 224
s 3959
+ 3960 0
= 3961 20
imp 3962 83
all 3963
imp 3964 83
= 3961 8
imp 3966 83
all 3967
imp 3968 83
imp 92 3969
imp 3965 3970
all 3971
+ 326 9
s 3928
spec 109 3974 259
spec 3972 3973 3975
spec 3958 3928 3976
+ 3974 1
= 3978 3973
spec 3937 1 259
+ 3922 1
= 3981 0
= 0 3930
= 3930 0
+ 396 1607
+ 51 3985
+ 2760 3986
+ 2759 3985
= 3988 404
+ 397 1616
+ 2764 3990
= 3991 440
+ 51 3990
+ 2767 3993
= 3994 445
imp 3992 3995
imp 425 3996
+ 398 1629
+ 2772 3998
= 3999 8
+ 51 3998
+ 2775 4001
= 4002 464
imp 4000 4003
imp 425 4004
all 4005
+ 399 1643
+ 2781 4007
= 4008 8
+ 51 4007
+ 2784 4010
= 4011 234
imp 4009 4012
imp 469 4013
all 4014
all 4015
spec 2802 3985 2803
spec 4016 54 4017
spec 4006 404 4018
spec 3997 0 4019
mp 425 4020 534
+ 2566 1607
= 4022 403
+ 2572 1616
= 4024 439
+ 55 1616
+ 2813 4026
= 4027 543
imp 4025 4028
imp 585 4029
+ 2581 1629
= 4031 8
+ 55 1629
+ 2820 4033
= 4034 464
imp 4032 4035
imp 585 4036
all 4037
+ 2591 1643
= 4039 8
+ 55 1643
+ 2828 4041
= 4042 234
imp 4040 4043
imp 604 4044
all 4045
all 4046
spec 2844 1607 2845
spec 4047 54 4048
spec 4038 403 4049
spec 4030 8 4050
mp 585 4051 653
+ 2658 1724
= 4053 591
imp 587 4054
imp 425 4055
+ 2665 1732
= 4057 464
imp 596 4058
imp 425 4059
all 4060
+ 2673 1741
= 4062 234
imp 606 4063
imp 469 4064
all 4065
all 4066
spec 2881 417 2882
spec 4067 54 4068
spec 4061 402 4069
spec 4056 20 4070
mp 425 4071 534
mp 583 4072 745
mp 4023 4052 4073
mp 3989 4021 4074
= 9 3986
= 130 0
= 3930 2942
imp 4077 4078
imp 2941 4079
= 3943 11
imp 753 4081
imp 2946 4082
all 4083
spec 2957 9 2958
spec 4084 2760 4085
spec 4080 3986 4086
mp 2939 4087 3682
+ 54 8
= 2061 0
+ 1609 1394
+ 1608 1393
= 4092 3985
+ 1617 1399
= 4094 3990
+ 1621 1403
= 4096 3993
imp 4095 4097
imp 909 4098
+ 1630 1409
= 4100 8
+ 1634 1413
= 4102 923
imp 4101 4103
imp 909 4104
all 4105
+ 1644 1420
= 4107 8
+ 1648 1424
= 4109 234
imp 4108 4110
imp 928 4111
all 4112
all 4113
spec 2111 1393 2112
spec 4114 1 4115
spec 4106 3985 4116
spec 4099 0 4117
mp 909 4118 963
+ 1607 1072
= 4120 1607
+ 1616 1081
= 4122 1616
+ 1679 1453
= 4124 4026
imp 4123 4125
imp 585 4126
+ 1629 1093
= 4128 8
+ 1687 1461
= 4130 464
imp 4129 4131
imp 585 4132
all 4133
+ 1643 1106
= 4135 8
+ 1696 1470
= 4137 234
imp 4136 4138
imp 604 4139
all 4140
all 4141
spec 2647 1072 2648
spec 4142 54 4143
spec 4134 1607 4144
spec 4127 8 4145
mp 585 4146 653
+ 1724 1184
= 4148 1724
imp 2163 4149
imp 909 4150
+ 1732 1191
= 4152 923
imp 2170 4153
imp 909 4154
all 4155
+ 1741 1199
= 4157 234
imp 2178 4158
imp 928 4159
all 4160
all 4161
+ 2188 499
= 4163 234
imp 2187 4164
imp 928 4165
all 4166
all 4167
all 4168
spec 956 417 957
spec 4169 1071 4170
spec 4162 1 4171
spec 4156 417 4172
spec 4151 20 4173
mp 909 4174 963
mp 2161 4175 2231
mp 4121 4147 4176
mp 4093 4119 4177
= 2061 2238
imp 204 4179
imp 2237 4180
= 720 11
imp 253 4182
imp 2242 4183
all 4184
spec 2253 8 2254
spec 4185 1609 4186
spec 4181 1394 4187
mp 1800 4188 1942
mp 1578 4189 1981
subst 4090 4091 3986 4178 4190
spec 214 8 259
subst 4077 4089 3986 4191 4192
mp 4076 4088 4193
subst 3984 3987 405 4075 4194
refl 3973
law 4196
subst 3983 3973 405 4195 4197
= 3974 405
= 3922 2538
= 3981 2541
imp 2540 4201
imp 4200 4202
= 3941 8
+ 3941 1
= 4205 11
imp 2540 4206
imp 4204 4207
all 4208
= 3960 8
+ 3960 20
= 4211 11
imp 204 4212
imp 4210 4213
all 4214
all 4215
spec 211 3974 259
spec 4216 1 4217
spec 4209 405 4218
spec 4203 2318 4219
= 3922 0
+ 54 3928
+ 54 3921
= 4223 0
= 3928 2568
= 3921 0
= 4223 2238
imp 4226 4227
imp 2237 4228
= 3940 0
+ 54 3940
= 4231 11
imp 4230 4232
imp 2242 4233
all 4234
spec 2253 3928 2254
spec 4235 1609 4236
spec 4229 2568 4237
mp 1800 4238 1942
+ 412 2065
+ 411 2064
= 4241 2567
+ 430 2070
= 4243 2573
+ 442 2073
= 4245 2576
imp 4244 4246
imp 425 4247
+ 453 2079
= 4249 8
+ 461 2082
= 4251 464
imp 4250 4252
imp 425 4253
all 4254
+ 474 2089
= 4256 8
+ 482 2092
= 4258 234
imp 4257 4259
imp 469 4260
all 4261
all 4262
spec 506 2064 529
spec 4263 54 4264
spec 4255 2567 4265
spec 4248 0 4266
mp 425 4267 534
+ 410 2063
= 4269 2566
+ 429 2069
= 4271 2572
+ 540 2122
= 4273 2619
imp 4272 4274
imp 425 4275
+ 452 2078
= 4277 8
+ 549 2129
= 4279 464
imp 4278 4280
imp 425 4281
all 4282
+ 473 2088
= 4284 8
+ 558 2137
= 4286 234
imp 4285 4287
imp 469 4288
all 4289
all 4290
spec 575 2063 576
spec 4291 54 4292
spec 4283 2566 4293
spec 4276 8 4294
mp 425 4295 534
+ 588 2164
= 4297 2658
imp 2854 4298
imp 585 4299
+ 597 2171
= 4301 464
imp 2860 4302
imp 585 4303
all 4304
+ 607 2179
= 4306 234
imp 2867 4307
imp 604 4308
all 4309
all 4310
spec 625 1071 648
spec 4311 54 4312
spec 4305 409 4313
spec 4300 20 4314
mp 585 4315 653
mp 2852 4316 2935
mp 4270 4296 4317
mp 4242 4268 4318
= 3921 754
imp 253 4320
imp 752 4321
= 3940 11
imp 2243 4323
imp 758 4324
all 4325
spec 774 20 775
spec 4326 412 4327
spec 4322 2065 4328
mp 750 4329 2059
mp 2235 4330 2308
subst 4226 4240 2568 4319 4331
mp 4225 4239 4332
subst 4224 2569 405 2743 4333
spec 214 3928 259
subst 4221 4222 405 4334 4335
mp 4199 4220 4336
mp 2536 4337 3722
subst 3982 2319 405 2535 4338
subst 3982 405 3973 4198 4339
mp 3979 3980 4340
intro 4341
mp 3939 3977 4342
+ 317 0
= 4344 331
imp 4345 83
all 4346
imp 4347 83
+ 343 0
= 4349 350
imp 4350 83
all 4351
imp 4352 83
+ 350 8
= 3948 4354
imp 4355 83
all 4356
imp 4357 83
imp 3916 4358
imp 4353 4359
+ 369 0
= 4361 767
imp 4362 83
all 4363
imp 4364 83
+ 2952 0
+ 767 8
= 4366 4367
imp 4368 83
all 4369
imp 4370 83
imp 92 4371
imp 4365 4372
all 4373
+ 367 490
+ 4375 765
+ 4376 0
= 4377 96
imp 4378 83
all 4379
imp 4380 83
+ 4376 20
+ 4382 0
= 4383 119
imp 4384 83
all 4385
imp 4386 83
imp 92 4387
imp 4381 4388
all 4389
all 4390
spec 128 326 259
spec 4391 385 4392
spec 4374 9 4393
spec 4360 20 4394
+ 267 0
= 4396 224
imp 4397 83
all 4398
imp 4399 83
+ 316 0
= 4401 330
imp 4402 83
all 4403
imp 4404 83
+ 342 0
= 4406 349
imp 4407 83
all 4408
imp 4409 83
= 3842 8
imp 4411 83
all 4412
imp 4413 83
+ 349 8
= 4349 4415
imp 4416 83
all 4417
imp 4418 83
imp 4414 4419
imp 4410 4420
+ 368 0
= 4422 766
imp 4423 83
all 4424
imp 4425 83
+ 3199 0
+ 766 8
= 4427 4428
imp 4429 83
all 4430
imp 4431 83
imp 92 4432
imp 4426 4433
all 4434
+ 4375 0
= 4436 96
imp 4437 83
all 4438
imp 4439 83
+ 4375 20
+ 4441 0
= 4442 119
imp 4443 83
all 4444
imp 4445 83
imp 92 4446
imp 4440 4447
all 4448
all 4449
spec 128 325 259
spec 4450 384 4451
spec 4435 283 4452
spec 4421 111 4453
= 270 329
imp 4455 83
all 4456
imp 4457 83
= 112 8
imp 4459 83
all 4460
imp 4461 83
= 270 20
imp 4463 83
all 4464
imp 4465 83
= 4406 21
imp 4467 83
all 4468
imp 4469 83
imp 3801 4470
imp 4466 4471
= 3797 96
imp 4473 83
all 4474
imp 4475 83
+ 1815 0
= 4477 119
imp 4478 83
all 4479
imp 4480 83
imp 92 4481
imp 4476 4482
all 4483
+ 367 0
= 4485 96
imp 4486 83
all 4487
imp 4488 83
+ 367 20
+ 4490 0
= 4491 119
imp 4492 83
all 4493
imp 4494 83
imp 92 4495
imp 4489 4496
all 4497
all 4498
spec 128 96 259
spec 4499 0 4500
spec 4484 111 4501
spec 4472 267 4502
= 270 8
imp 4504 83
all 4505
imp 4506 83
imp 2243 4507
spec 94 96 259
spec 4508 0 4509
mp 253 4510 259
mp 4462 4503 4511
= 111 267
spec 3892 267 3893
= 0 329
refl 267
law 4516
subst 4515 267 111 259 4517
mp 4513 4514 4518
mp 4458 4512 4519
mp 4405 4454 4520
imp 3188 4414
spec 94 283 259
spec 4522 111 4523
mp 284 4524 259
mp 4400 4521 4525
mp 4348 4395 4526
mp 3911 4527 259
mp 3935 4343 4528
mp 3927 3929 4529
intro 4530
mp 3912 3920 4531
mp 101 3907 4532
intro 4533
s 224
+ 4535 0
= 4536 266
imp 4537 83
all 4538
imp 4539 83
imp 4540 83
s 223
+ 4542 0
= 4543 8
imp 4544 83
all 4545
imp 4546 83
imp 4547 83
= 11 223
imp 4549 83
all 4550
imp 4551 83
imp 4548 4552
spec 201 111 259
spec 4553 282 4554
+ 224 266
s 4556
+ 4557 0
= 4558 4556
imp 4559 83
all 4560
imp 4561 83
+ 111 282
spec 143 4563 259
+ 295 4535
+ 4565 0
= 4566 4556
imp 4567 83
all 4568
imp 4569 83
= 4558 4565
imp 4571 83
all 4572
imp 4573 83
+ 223 260
s 4575
+ 4576 0
+ 302 4542
= 4577 4578
imp 4579 83
all 4580
imp 4581 83
+ 4578 0
= 4583 8
imp 4584 83
all 4585
imp 4586 83
= 4577 8
imp 4588 83
all 4589
imp 4590 83
imp 4587 4591
imp 4582 4592
+ 367 347
s 4594
+ 4595 0
= 4596 20
imp 4597 83
all 4598
imp 4599 83
= 4596 8
imp 4601 83
all 4602
imp 4603 83
imp 92 4604
imp 4600 4605
all 4606
+ 130 302
s 4563
spec 109 4609 259
spec 4607 4608 4610
spec 4593 4563 4611
+ 4609 1
= 4613 4608
spec 4572 1 259
+ 4557 1
= 4616 0
+ 414 401
+ 397 4618
+ 413 4619
+ 51 4620
= 0 4565
= 4565 0
+ 414 408
+ 216 4624
+ 413 4625
+ 51 4626
+ 420 4627
+ 419 4626
= 4629 4620
+ 415 427
+ 414 4631
+ 216 4632
+ 435 4633
+ 415 437
+ 398 4635
+ 216 4636
= 4634 4637
+ 51 4633
+ 443 4639
+ 51 4637
= 4640 4641
imp 4638 4642
imp 909 4643
+ 431 450
+ 415 4645
+ 414 4646
+ 458 4647
= 4648 8
+ 51 4647
+ 462 4650
= 4651 923
imp 4649 4652
imp 909 4653
all 4654
+ 454 471
+ 431 4656
+ 415 4657
+ 479 4658
= 4659 8
+ 51 4658
+ 483 4661
= 4662 234
imp 4660 4663
imp 928 4664
all 4665
all 4666
+ 3397 499
= 4668 234
imp 3396 4669
imp 928 4670
all 4671
all 4672
all 4673
spec 956 419 957
spec 4674 4626 4675
spec 4667 1 4676
spec 4655 4620 4677
spec 4644 0 4678
mp 909 4679 963
+ 418 4625
= 4681 4619
+ 434 4632
= 4683 4636
+ 51 4632
+ 541 4685
+ 51 4636
= 4686 4687
imp 4684 4688
imp 909 4689
+ 457 4646
= 4691 8
+ 51 4646
+ 550 4693
= 4694 923
imp 4692 4695
imp 909 4696
all 4697
+ 478 4657
= 4699 8
+ 51 4657
+ 559 4701
= 4702 234
imp 4700 4703
imp 928 4704
all 4705
all 4706
spec 3443 4625 3444
spec 4707 1 4708
spec 4698 4619 4709
spec 4690 8 4710
mp 909 4711 963
+ 417 4624
= 4713 4618
+ 433 4631
= 4715 4635
+ 51 4631
+ 589 4717
+ 55 4635
= 4718 4719
imp 4716 4720
imp 425 4721
+ 456 4645
= 4723 8
+ 51 4645
+ 598 4725
= 4726 464
imp 4724 4727
imp 425 4728
all 4729
+ 477 4656
= 4731 8
+ 51 4656
+ 608 4733
= 4734 234
imp 4732 4735
imp 469 4736
all 4737
all 4738
spec 3472 4624 3473
spec 4739 54 4740
spec 4730 4618 4741
spec 4722 20 4742
mp 425 4743 534
+ 51 427
+ 660 4745
+ 51 437
= 4746 4747
imp 2688 4748
imp 909 4749
+ 51 450
+ 669 4751
= 4752 923
imp 2694 4753
imp 909 4754
all 4755
+ 51 471
+ 678 4757
= 4758 234
imp 2701 4759
imp 928 4760
all 4761
all 4762
spec 2224 408 2225
spec 4763 1 4764
spec 4756 401 4765
spec 4750 96 4766
mp 909 4767 963
mp 2686 4768 2739
mp 4714 4744 4769
mp 4682 4712 4770
mp 4630 4680 4771
= 302 4627
= 295 3483
= 4535 0
= 4565 3485
imp 4775 4776
imp 4774 4777
= 302 8
= 4542 0
= 4578 11
imp 4780 4781
imp 4779 4782
all 4783
= 4535 8
+ 4535 20
= 4786 11
imp 204 4787
imp 4785 4788
all 4789
all 4790
spec 211 130 259
spec 4791 302 4792
spec 4784 420 4793
spec 4778 4627 4794
mp 749 4795 2312
= 516 0
+ 1609 788
+ 1608 787
= 4799 4626
+ 1617 798
= 4801 4633
+ 1621 802
= 4803 4639
imp 4802 4804
imp 909 4805
+ 1630 813
= 4807 8
+ 1634 817
= 4809 923
imp 4808 4810
imp 909 4811
all 4812
+ 1644 829
= 4814 8
+ 1648 833
= 4816 234
imp 4815 4817
imp 928 4818
all 4819
all 4820
spec 2111 787 2112
spec 4821 1 4822
spec 4813 4626 4823
spec 4806 0 4824
mp 909 4825 963
+ 1607 786
= 4827 4625
+ 1616 797
= 4829 4632
+ 1679 866
= 4831 4685
imp 4830 4832
imp 909 4833
+ 1629 812
= 4835 8
+ 1687 874
= 4837 923
imp 4836 4838
imp 909 4839
all 4840
+ 1643 828
= 4842 8
+ 1696 883
= 4844 234
imp 4843 4845
imp 928 4846
all 4847
all 4848
spec 2153 786 2154
spec 4849 1 4850
spec 4841 4625 4851
spec 4834 8 4852
mp 909 4853 963
+ 417 785
= 4855 4624
+ 433 796
= 4857 4631
+ 1724 913
= 4859 4717
imp 4858 4860
imp 909 4861
+ 456 811
= 4863 8
+ 1732 921
= 4865 923
imp 4864 4866
imp 909 4867
all 4868
+ 477 827
= 4870 8
+ 1741 932
= 4872 234
imp 4871 4873
imp 928 4874
all 4875
all 4876
spec 4169 785 4170
spec 4877 1 4878
spec 4869 4624 4879
spec 4862 20 4880
mp 909 4881 963
+ 660 970
= 4883 4745
imp 968 4884
imp 909 4885
+ 669 978
= 4887 923
imp 976 4888
imp 909 4889
all 4890
+ 678 987
= 4892 234
imp 985 4893
imp 928 4894
all 4895
all 4896
spec 2224 784 2225
spec 4897 1 4898
spec 4891 408 4899
spec 4886 96 4900
mp 909 4901 963
mp 966 4902 1038
mp 4856 4882 4903
mp 4828 4854 4904
mp 4800 4826 4905
= 516 2238
imp 1047 4907
imp 2237 4908
+ 54 223
= 4910 11
imp 1053 4911
imp 2242 4912
all 4913
spec 2253 111 2254
spec 4914 1609 4915
spec 4909 788 4916
mp 1800 4917 1942
mp 1043 4918 2057
subst 4797 4798 4627 4906 4919
spec 214 111 259
subst 4775 2244 4627 4920 4921
mp 4773 4796 4922
subst 4623 4628 4621 4772 4923
refl 4608
law 4925
subst 4622 4608 4621 4924 4926
+ 4621 2318
+ 4620 1073
= 4929 4620
+ 4637 1082
= 4931 4637
+ 4641 2324
= 4933 4641
imp 4932 4934
imp 909 4935
+ 431 2329
+ 399 4937
+ 414 4938
+ 4939 1094
= 4940 8
+ 51 4939
+ 4942 2336
= 4943 923
imp 4941 4944
imp 909 4945
all 4946
+ 454 2342
+ 426 4948
+ 415 4949
+ 4950 1107
= 4951 8
+ 51 4950
+ 4953 2349
= 4954 234
imp 4952 4955
imp 928 4956
all 4957
all 4958
+ 475 2356
+ 449 4960
+ 431 4961
+ 4962 96
= 4963 8
+ 51 4962
+ 4965 499
= 4966 234
imp 4964 4967
imp 928 4968
all 4969
all 4970
all 4971
spec 956 4620 957
spec 4972 1073 4973
spec 4959 1 4974
spec 4947 4620 4975
spec 4936 0 4976
mp 909 4977 963
+ 4619 1072
= 4979 4619
+ 4636 1081
= 4981 4636
+ 4687 1142
= 4983 4687
imp 4982 4984
imp 909 4985
+ 4938 1093
= 4987 8
+ 51 4938
+ 4989 1149
= 4990 923
imp 4988 4991
imp 909 4992
all 4993
+ 4949 1106
= 4995 8
+ 51 4949
+ 4997 1157
= 4998 234
imp 4996 4999
imp 928 5000
all 5001
all 5002
+ 4961 96
= 5004 8
+ 51 4961
+ 5006 499
= 5007 234
imp 5005 5008
imp 928 5009
all 5010
all 5011
all 5012
spec 956 4619 957
spec 5013 1072 5014
spec 5003 1 5015
spec 4994 4619 5016
spec 4986 8 5017
mp 909 5018 963
+ 4618 1071
= 5020 4618
+ 4635 1080
= 5022 4635
+ 4719 1184
= 5024 4719
imp 5023 5025
imp 425 5026
+ 4937 1092
= 5028 8
+ 55 4937
+ 5030 1191
= 5031 464
imp 5029 5032
imp 425 5033
all 5034
+ 4948 1105
= 5036 8
+ 55 4948
+ 5038 1199
= 5039 234
imp 5037 5040
imp 469 5041
all 5042
all 5043
+ 4960 96
= 5045 8
+ 55 4960
+ 5047 499
= 5048 234
imp 5046 5049
imp 469 5050
all 5051
all 5052
all 5053
spec 515 4618 528
spec 5054 1071 5055
spec 5044 54 5056
spec 5035 4618 5057
spec 5027 20 5058
mp 425 5059 534
+ 4747 1226
= 5061 4747
imp 2461 5062
imp 909 5063
+ 51 2329
+ 5065 1233
= 5066 923
imp 2467 5067
imp 909 5068
all 5069
+ 51 2342
+ 5071 1241
= 5072 234
imp 2475 5073
imp 928 5074
all 5075
all 5076
+ 51 2356
+ 5078 499
= 5079 234
imp 2484 5080
imp 928 5081
all 5082
all 5083
all 5084
spec 956 401 957
spec 5085 1070 5086
spec 5077 1 5087
spec 5070 401 5088
spec 5064 96 5089
mp 909 5090 963
mp 2459 5091 2531
mp 5021 5060 5092
mp 4980 5019 5093
mp 4930 4978 5094
= 4609 4621
+ 413 4637
= 4557 5097
+ 5097 0
= 4616 5099
imp 2540 5100
imp 5098 5101
= 4576 8
+ 4576 1
= 5104 11
imp 2540 5105
imp 5103 5106
all 5107
= 4595 8
+ 4595 20
= 5110 11
imp 204 5111
imp 5109 5112
all 5113
all 5114
spec 211 4609 259
spec 5115 1 5116
spec 5108 4621 5117
spec 5102 2318 5118
= 4557 0
+ 54 4563
+ 54 4556
= 5122 0
+ 397 4624
+ 413 5124
+ 51 5125
+ 1609 5126
+ 1608 5125
= 5128 4620
+ 398 4631
+ 216 5130
+ 1617 5131
= 5132 4637
+ 51 5131
+ 1621 5134
= 5135 4641
imp 5133 5136
imp 909 5137
+ 399 4645
+ 414 5139
+ 1630 5140
= 5141 8
+ 51 5140
+ 1634 5143
= 5144 923
imp 5142 5145
imp 909 5146
all 5147
+ 426 4656
+ 415 5149
+ 1644 5150
= 5151 8
+ 51 5150
+ 1648 5153
= 5154 234
imp 5152 5155
imp 928 5156
all 5157
all 5158
spec 2111 5125 2112
spec 5159 1 5160
spec 5148 4620 5161
spec 5138 0 5162
mp 909 5163 963
+ 1607 5124
= 5165 4619
+ 1616 5130
= 5167 4636
+ 51 5130
+ 1679 5169
= 5170 4687
imp 5168 5171
imp 909 5172
+ 1629 5139
= 5174 8
+ 51 5139
+ 1687 5176
= 5177 923
imp 5175 5178
imp 909 5179
all 5180
+ 1643 5149
= 5182 8
+ 51 5149
+ 1696 5184
= 5185 234
imp 5183 5186
imp 928 5187
all 5188
all 5189
spec 2153 5124 2154
spec 5190 1 5191
spec 5181 4619 5192
spec 5173 8 5193
mp 909 5194 963
+ 55 4631
+ 1724 5196
= 5197 4719
imp 4716 5198
imp 585 5199
+ 55 4645
+ 1732 5201
= 5202 464
imp 4724 5203
imp 585 5204
all 5205
+ 55 4656
+ 1741 5207
= 5208 234
imp 4732 5209
imp 604 5210
all 5211
all 5212
spec 2195 4624 2196
spec 5213 54 5214
spec 5206 4618 5215
spec 5200 20 5216
mp 585 5217 653
mp 4714 5218 4769
mp 5166 5195 5219
mp 5129 5164 5220
= 4563 5126
= 4556 0
= 5122 2238
imp 5223 5224
imp 2237 5225
= 4575 0
+ 54 4575
= 5228 11
imp 5227 5229
imp 2242 5230
all 5231
spec 2253 4563 2254
spec 5232 1609 5233
spec 5226 5126 5234
mp 1800 5235 1942
+ 788 420
+ 787 419
= 5238 5125
+ 798 435
= 5240 5131
+ 802 443
= 5242 5134
imp 5241 5243
imp 909 5244
+ 813 458
= 5246 8
+ 817 462
= 5248 923
imp 5247 5249
imp 909 5250
all 5251
+ 829 479
= 5253 8
+ 833 483
= 5255 234
imp 5254 5256
imp 928 5257
all 5258
all 5259
+ 475 3007
+ 454 5261
+ 431 5262
+ 5263 96
= 5264 8
+ 51 5263
+ 5266 499
= 5267 234
imp 5265 5268
imp 928 5269
all 5270
all 5271
all 5272
spec 956 787 957
spec 5273 419 5274
spec 5260 1 5275
spec 5252 5125 5276
spec 5245 0 5277
mp 909 5278 963
+ 786 418
= 5280 5124
+ 797 434
= 5282 5130
+ 866 541
= 5284 5169
imp 5283 5285
imp 909 5286
+ 812 457
= 5288 8
+ 874 550
= 5290 923
imp 5289 5291
imp 909 5292
all 5293
+ 828 478
= 5295 8
+ 883 559
= 5297 234
imp 5296 5298
imp 928 5299
all 5300
all 5301
+ 5262 96
= 5303 8
+ 51 5262
+ 5305 499
= 5306 234
imp 5304 5307
imp 928 5308
all 5309
all 5310
all 5311
spec 956 786 957
spec 5312 418 5313
spec 5302 1 5314
spec 5294 5124 5315
spec 5287 8 5316
mp 909 5317 963
+ 785 417
= 5319 4624
+ 796 433
= 5321 4631
+ 913 589
= 5323 5196
imp 5322 5324
imp 585 5325
+ 811 456
= 5327 8
+ 921 598
= 5329 464
imp 5328 5330
imp 585 5331
all 5332
+ 827 477
= 5334 8
+ 932 608
= 5336 234
imp 5335 5337
imp 604 5338
all 5339
all 5340
+ 5261 96
= 5342 8
+ 51 5261
+ 5344 618
= 5345 234
imp 5343 5346
imp 604 5347
all 5348
all 5349
all 5350
spec 634 785 647
spec 5351 417 5352
spec 5341 54 5353
spec 5333 4624 5354
spec 5326 20 5355
mp 585 5356 653
+ 970 660
= 5358 4745
imp 3114 5359
imp 909 5360
+ 978 669
= 5362 923
imp 3121 5363
imp 909 5364
all 5365
+ 987 678
= 5367 234
imp 3129 5368
imp 928 5369
all 5370
all 5371
+ 51 3007
+ 5373 499
= 5374 234
imp 3138 5375
imp 928 5376
all 5377
all 5378
all 5379
spec 956 784 957
spec 5380 416 5381
spec 5372 1 5382
spec 5366 408 5383
spec 5361 96 5384
mp 909 5385 963
mp 3112 5386 3179
mp 5320 5357 5387
mp 5281 5318 5388
mp 5239 5279 5389
= 224 1987
+ 1987 0
= 4556 5392
imp 3504 5393
imp 5391 5394
= 4575 11
imp 1602 5396
imp 1814 5397
all 5398
= 367 8
= 4490 11
imp 204 5401
imp 5400 5402
all 5403
all 5404
spec 211 111 259
spec 5405 282 5406
spec 5399 788 5407
spec 5395 420 5408
mp 1043 5409 2057
mp 3482 5410 3677
subst 5223 5237 5126 5390 5411
mp 5222 5236 5412
subst 5123 5127 4621 5221 5413
spec 214 4563 259
subst 5120 5121 4621 5414 5415
mp 5096 5119 5416
mp 2536 5417 3722
subst 4617 4928 4621 5095 5418
subst 4617 4621 4608 4927 5419
mp 4614 4615 5420
intro 5421
mp 4574 4612 5422
= 296 224
imp 5424 83
all 5425
imp 5426 83
= 303 223
imp 5428 83
all 5429
imp 5430 83
= 4583 3864
imp 5432 83
all 5433
imp 5434 83
imp 4547 5435
imp 5431 5436
= 4536 367
imp 5438 83
all 5439
imp 5440 83
+ 4786 0
+ 367 8
= 5442 5443
imp 5444 83
all 5445
imp 5446 83
imp 92 5447
imp 5441 5448
all 5449
= 4543 96
imp 5451 83
all 5452
imp 5453 83
+ 4542 20
+ 5455 0
= 5456 119
imp 5457 83
all 5458
imp 5459 83
imp 92 5460
imp 5454 5461
all 5462
all 5463
spec 128 130 259
spec 5464 111 5465
spec 5450 302 5466
spec 5437 282 5467
mp 5427 5468 259
mp 4540 5469 259
mp 4570 5423 5470
mp 4562 4564 5471
intro 5472
mp 4541 4555 5473
mp 281 259 5474
mp 284 4534 5475
intro 5476
= 4536 260
imp 5478 83
all 5479
imp 5480 83
imp 5481 83
spec 4553 266 4554
+ 224 260
s 5484
+ 5485 0
= 5486 5484
imp 5487 83
all 5488
imp 5489 83
+ 111 266
spec 143 5491 259
+ 302 4535
+ 5493 0
= 5494 5484
imp 5495 83
all 5496
imp 5497 83
= 5486 5493
imp 5499 83
all 5500
imp 5501 83
+ 223 347
s 5503
+ 5504 0
+ 4535 4542
= 5505 5506
imp 5507 83
all 5508
imp 5509 83
+ 5506 0
= 5511 8
imp 5512 83
all 5513
imp 5514 83
= 5505 8
imp 5516 83
all 5517
imp 5518 83
imp 5515 5519
imp 5510 5520
+ 367 764
s 5522
+ 5523 0
= 5524 20
imp 5525 83
all 5526
imp 5527 83
= 5524 8
imp 5529 83
all 5530
imp 5531 83
imp 92 5532
imp 5528 5533
all 5534
+ 295 302
s 5491
spec 109 5537 259
spec 5535 5536 5538
spec 5521 5491 5539
+ 5537 1
= 5541 5536
spec 5500 1 259
+ 5485 1
= 5544 0
+ 216 402
+ 413 5546
+ 51 5547
= 0 5493
= 5493 0
+ 1392 4627
+ 1391 4626
= 5552 5547
+ 1398 4633
+ 414 438
+ 216 5555
= 5554 5556
+ 1402 4639
+ 51 5556
= 5558 5559
imp 5557 5560
imp 909 5561
+ 1408 4647
= 5563 8
+ 1412 4650
= 5565 923
imp 5564 5566
imp 909 5567
all 5568
+ 1419 4658
= 5570 8
+ 1423 4661
= 5572 234
imp 5571 5573
imp 928 5574
all 5575
all 5576
spec 1441 4626 1442
spec 5577 1 5578
spec 5569 5547 5579
spec 5562 0 5580
mp 909 5581 963
+ 781 4625
= 5583 5546
+ 793 4632
= 5585 5555
+ 1452 4685
+ 51 5555
= 5587 5588
imp 5586 5589
imp 909 5590
+ 808 4646
= 5592 8
+ 1460 4693
= 5594 923
imp 5593 5595
imp 909 5596
all 5597
+ 824 4657
= 5599 8
+ 1469 4701
= 5601 234
imp 5600 5602
imp 928 5603
all 5604
all 5605
+ 1477 499
= 5607 234
imp 891 5608
imp 928 5609
all 5610
all 5611
all 5612
spec 956 781 957
spec 5613 4625 5614
spec 5606 1 5615
spec 5598 5546 5616
spec 5591 8 5617
mp 909 5618 963
+ 780 4624
= 5620 402
+ 792 4631
= 5622 438
+ 912 4717
+ 51 438
= 5624 5625
imp 5623 5626
imp 909 5627
+ 807 4645
= 5629 8
+ 920 4725
= 5631 923
imp 5630 5632
imp 909 5633
all 5634
+ 823 4656
= 5636 8
+ 931 4733
= 5638 234
imp 5637 5639
imp 928 5640
all 5641
all 5642
spec 948 4624 958
spec 5643 1 5644
spec 5635 402 5645
spec 5628 20 5646
mp 909 5647 963
+ 969 4745
= 5649 662
imp 2688 5650
imp 425 5651
+ 977 4751
= 5653 464
imp 2694 5654
imp 425 5655
all 5656
+ 986 4757
= 5658 234
imp 2701 5659
imp 469 5660
all 5661
all 5662
spec 1003 408 1004
spec 5663 54 5664
spec 5657 401 5665
spec 5652 96 5666
mp 425 5667 534
mp 2686 5668 2739
mp 5621 5648 5669
mp 5584 5619 5670
mp 5553 5582 5671
= 295 1392
= 302 1580
= 5493 1582
imp 4775 5675
imp 5674 5676
= 5506 11
imp 4780 5678
imp 4785 5679
all 5680
= 4542 8
= 5455 11
imp 204 5683
imp 5682 5684
all 5685
all 5686
spec 211 295 259
spec 5687 302 5688
spec 5681 1392 5689
spec 5677 4627 5690
= 2244 0
+ 1609 1606
+ 1608 1605
= 5694 1391
+ 1617 1615
= 5696 1398
+ 1621 1620
= 5698 1402
imp 5697 5699
imp 909 5700
+ 1630 1628
= 5702 8
+ 1634 1633
= 5704 923
imp 5703 5705
imp 909 5706
all 5707
+ 1644 1642
= 5709 8
+ 1648 1647
= 5711 234
imp 5710 5712
imp 928 5713
all 5714
all 5715
spec 2111 1605 2112
spec 5716 1 5717
spec 5708 1391 5718
spec 5701 0 5719
mp 909 5720 963
+ 1607 1604
= 5722 781
+ 1616 1614
= 5724 793
+ 1679 1678
= 5726 1452
imp 5725 5727
imp 909 5728
+ 1629 1627
= 5730 8
+ 1687 1686
= 5732 923
imp 5731 5733
imp 909 5734
all 5735
+ 1643 1641
= 5737 8
+ 1696 1695
= 5739 234
imp 5738 5740
imp 928 5741
all 5742
all 5743
spec 2153 1604 2154
spec 5744 1 5745
spec 5736 781 5746
spec 5729 8 5747
mp 909 5748 963
+ 417 1603
= 5750 780
+ 433 1613
= 5752 792
+ 1724 1723
= 5754 912
imp 5753 5755
imp 909 5756
+ 456 1626
= 5758 8
+ 1732 1731
= 5760 923
imp 5759 5761
imp 909 5762
all 5763
+ 477 1640
= 5765 8
+ 1741 1740
= 5767 234
imp 5766 5768
imp 928 5769
all 5770
all 5771
spec 4169 1603 4170
spec 5772 1 5773
spec 5764 780 5774
spec 5757 20 5775
mp 909 5776 963
+ 660 1764
= 5778 969
imp 1522 5779
imp 585 5780
+ 669 1769
= 5782 464
imp 1528 5783
imp 585 5784
all 5785
+ 678 1775
= 5787 234
imp 1535 5788
imp 604 5789
all 5790
all 5791
spec 2714 1070 2715
spec 5792 54 5793
spec 5786 416 5794
spec 5781 96 5795
mp 585 5796 653
mp 1520 5797 1573
mp 5751 5777 5798
mp 5723 5749 5799
mp 5695 5721 5800
= 2244 2238
imp 2243 5802
imp 2237 5803
= 516 11
imp 1047 5805
imp 2242 5806
all 5807
spec 2253 96 2254
spec 5808 1609 5809
spec 5804 1606 5810
mp 1800 5811 1942
mp 1801 5812 1887
subst 5692 5693 1392 5801 5813
spec 214 96 259
subst 759 720 1392 5814 5815
mp 5673 5691 5816
mp 4773 5817 4922
subst 5550 5551 5548 5672 5818
refl 5536
law 5820
subst 5549 5536 5548 5819 5821
+ 5548 2318
+ 5547 1073
= 5824 5547
+ 5556 1082
= 5826 5556
+ 5559 2324
= 5828 5559
imp 5827 5829
imp 909 5830
+ 415 2330
+ 414 5832
+ 5833 1094
= 5834 8
+ 51 5833
+ 5836 2336
= 5837 923
imp 5835 5838
imp 909 5839
all 5840
+ 431 2343
+ 415 5842
+ 5843 1107
= 5844 8
+ 51 5843
+ 5846 2349
= 5847 234
imp 5845 5848
imp 928 5849
all 5850
all 5851
+ 454 2357
+ 431 5853
+ 5854 96
= 5855 8
+ 51 5854
+ 5857 499
= 5858 234
imp 5856 5859
imp 928 5860
all 5861
all 5862
all 5863
spec 956 5547 957
spec 5864 1073 5865
spec 5852 1 5866
spec 5841 5547 5867
spec 5831 0 5868
mp 909 5869 963
+ 5546 1072
= 5871 5546
+ 5555 1081
= 5873 5555
+ 5588 1142
= 5875 5588
imp 5874 5876
imp 909 5877
+ 5832 1093
= 5879 8
+ 51 5832
+ 5881 1149
= 5882 923
imp 5880 5883
imp 909 5884
all 5885
+ 5842 1106
= 5887 8
+ 51 5842
+ 5889 1157
= 5890 234
imp 5888 5891
imp 928 5892
all 5893
all 5894
+ 5853 96
= 5896 8
+ 51 5853
+ 5898 499
= 5899 234
imp 5897 5900
imp 928 5901
all 5902
all 5903
all 5904
spec 956 5546 957
spec 5905 1072 5906
spec 5895 1 5907
spec 5886 5546 5908
spec 5878 8 5909
mp 909 5910 963
+ 5625 1184
= 5912 5625
imp 2420 5913
imp 909 5914
+ 51 2330
+ 5916 1191
= 5917 923
imp 2426 5918
imp 909 5919
all 5920
+ 51 2343
+ 5922 1199
= 5923 234
imp 2434 5924
imp 928 5925
all 5926
all 5927
+ 51 2357
+ 5929 499
= 5930 234
imp 2443 5931
imp 928 5932
all 5933
all 5934
all 5935
spec 956 402 957
spec 5936 1071 5937
spec 5928 1 5938
spec 5921 402 5939
spec 5915 20 5940
mp 909 5941 963
mp 2418 5942 2532
mp 5872 5911 5943
mp 5825 5870 5944
= 5537 5548
+ 413 5556
= 5485 5947
+ 5947 0
= 5544 5949
imp 2540 5950
imp 5948 5951
= 5504 8
+ 5504 1
= 5954 11
imp 2540 5955
imp 5953 5956
all 5957
= 5523 8
+ 5523 20
= 5960 11
imp 204 5961
imp 5959 5962
all 5963
all 5964
spec 211 5537 259
spec 5965 1 5966
spec 5958 5548 5967
spec 5952 2318 5968
= 5485 0
+ 54 5491
+ 54 5484
= 5972 0
+ 413 410
+ 51 5974
+ 1609 5975
+ 1608 5974
= 5977 5547
+ 216 429
+ 1617 5979
= 5980 5556
+ 51 5979
+ 1621 5982
= 5983 5559
imp 5981 5984
imp 909 5985
+ 414 452
+ 1630 5987
= 5988 8
+ 51 5987
+ 1634 5990
= 5991 923
imp 5989 5992
imp 909 5993
all 5994
+ 415 473
+ 1644 5996
= 5997 8
+ 51 5996
+ 1648 5999
= 6000 234
imp 5998 6001
imp 928 6002
all 6003
all 6004
spec 2111 5974 2112
spec 6005 1 6006
spec 5995 5547 6007
spec 5986 0 6008
mp 909 6009 963
+ 1607 410
= 6011 5546
+ 1616 429
= 6013 5555
+ 51 429
+ 1679 6015
= 6016 5588
imp 6014 6017
imp 909 6018
+ 1629 452
= 6020 8
+ 51 452
+ 1687 6022
= 6023 923
imp 6021 6024
imp 909 6025
all 6026
+ 1643 473
= 6028 8
+ 51 473
+ 1696 6030
= 6031 234
imp 6029 6032
imp 928 6033
all 6034
all 6035
spec 2153 410 2154
spec 6036 1 6037
spec 6027 5546 6038
spec 6019 8 6039
mp 909 6040 963
+ 1724 588
= 6042 5625
imp 2657 6043
imp 909 6044
+ 1732 597
= 6046 923
imp 2664 6047
imp 909 6048
all 6049
+ 1741 607
= 6051 234
imp 2672 6052
imp 928 6053
all 6054
all 6055
spec 4169 409 4170
spec 6056 1 6057
spec 6050 402 6058
spec 6045 20 6059
mp 909 6060 963
mp 2655 6061 2740
mp 6012 6041 6062
mp 5978 6010 6063
= 5491 5975
= 5484 0
= 5972 2238
imp 6066 6067
imp 2237 6068
= 5503 0
+ 54 5503
= 6071 11
imp 6070 6072
imp 2242 6073
all 6074
spec 2253 5491 2254
spec 6075 1609 6076
spec 6069 5975 6077
mp 1800 6078 1942
+ 788 1392
+ 787 1391
= 6081 5974
+ 798 1398
= 6083 5979
+ 802 1402
= 6085 5982
imp 6084 6086
imp 909 6087
+ 813 1408
= 6089 8
+ 817 1412
= 6091 923
imp 6090 6092
imp 909 6093
all 6094
+ 829 1419
= 6096 8
+ 833 1423
= 6098 234
imp 6097 6099
imp 928 6100
all 6101
all 6102
spec 5273 1391 5274
spec 6103 1 6104
spec 6095 5974 6105
spec 6088 0 6106
mp 909 6107 963
+ 786 781
= 6109 410
+ 797 793
= 6111 429
+ 866 1452
= 6113 6015
imp 6112 6114
imp 909 6115
+ 812 808
= 6117 8
+ 874 1460
= 6119 923
imp 6118 6120
imp 909 6121
all 6122
+ 828 824
= 6124 8
+ 883 1469
= 6126 234
imp 6125 6127
imp 928 6128
all 6129
all 6130
spec 5312 781 5313
spec 6131 1 6132
spec 6123 410 6133
spec 6116 8 6134
mp 909 6135 963
+ 785 780
= 6137 409
+ 796 792
= 6139 428
+ 913 912
= 6141 588
imp 6140 6142
imp 909 6143
+ 811 807
= 6145 8
+ 921 920
= 6147 923
imp 6146 6148
imp 909 6149
all 6150
+ 827 823
= 6152 8
+ 932 931
= 6154 234
imp 6153 6155
imp 928 6156
all 6157
all 6158
+ 5344 499
= 6160 234
imp 5343 6161
imp 928 6162
all 6163
all 6164
all 6165
spec 956 785 957
spec 6166 780 6167
spec 6159 1 6168
spec 6151 409 6169
spec 6144 20 6170
mp 909 6171 963
+ 970 969
= 6173 659
imp 3114 6174
imp 585 6175
+ 978 977
= 6177 464
imp 3121 6178
imp 585 6179
all 6180
+ 987 986
= 6182 234
imp 3129 6183
imp 604 6184
all 6185
all 6186
+ 5373 618
= 6188 234
imp 3138 6189
imp 604 6190
all 6191
all 6192
all 6193
spec 634 784 647
spec 6194 416 6195
spec 6187 54 6196
spec 6181 408 6197
spec 6176 96 6198
mp 585 6199 653
mp 3112 6200 3179
mp 6138 6172 6201
mp 6110 6136 6202
mp 6082 6108 6203
= 5484 5392
imp 1602 6205
imp 5391 6206
= 347 0
= 5503 11
imp 6208 6209
imp 1814 6210
all 6211
spec 5405 266 5406
spec 6212 788 6213
spec 6207 1392 6214
mp 1043 6215 2057
mp 1579 6216 1944
subst 6066 6080 5975 6204 6217
mp 6065 6079 6218
subst 5973 5976 5548 6064 6219
spec 214 5491 259
subst 5970 5971 5548 6220 6221
mp 5946 5969 6222
mp 2536 6223 3722
subst 5545 5823 5548 5945 6224
subst 5545 5548 5536 5822 6225
mp 5542 5543 6226
intro 6227
mp 5502 5540 6228
= 303 224
imp 6230 83
all 6231
imp 6232 83
= 4536 223
imp 6234 83
all 6235
imp 6236 83
= 5511 3864
imp 6238 83
all 6239
imp 6240 83
imp 4547 6241
imp 6237 6242
= 4543 367
imp 6244 83
all 6245
imp 6246 83
= 5456 5443
imp 6248 83
all 6249
imp 6250 83
imp 92 6251
imp 6247 6252
all 6253
s 367
+ 6255 0
= 6256 96
imp 6257 83
all 6258
imp 6259 83
+ 6255 20
+ 6261 0
= 6262 119
imp 6263 83
all 6264
imp 6265 83
imp 92 6266
imp 6260 6267
all 6268
all 6269
spec 128 295 259
spec 6270 111 6271
spec 6254 302 6272
spec 6243 266 6273
mp 6233 6274 259
mp 5481 6275 259
mp 5498 6229 6276
mp 5490 5492 6277
intro 6278
mp 5482 5483 6279
mp 265 259 6280
mp 268 5477 6281
intro 6282
imp 290 83
imp 285 6284
mp 290 259 259
intro 6286
intro 6287
mp 6285 259 6288
intro 6289
dne 6290
mp 290 6283 6291
intro 6292
mp 285 259 259
intro 6294
intro 6295
mp 6285 259 6296
intro 6297
dne 6298
mp 285 6293 6299
intro 6300
imp 276 83
imp 269 6302
mp 276 259 259
intro 6304
intro 6305
mp 6303 259 6306
intro 6307
dne 6308
mp 276 6301 6309
intro 6310
mp 269 259 259
intro 6312
intro 6313
mp 6303 259 6314
intro 6315
dne 6316
mp 269 6311 6317
mp 255 259 6318
intro 6319
intro 6320
mp 258 259 6321
imp 252 2243
imp 4507 6323
spec 173 96 259
spec 6324 0 6325
= 10 111
imp 6327 83
all 6328
imp 6329 83
imp 6330 83
spec 201 0 259
spec 200 96 6332
+ 20 224
+ 6334 267
+ 6335 111
s 6336
+ 6337 0
= 6338 6336
imp 6339 83
all 6340
imp 6341 83
+ 8 111
+ 6343 283
+ 6344 96
spec 143 6345 259
+ 96 329
+ 6347 224
+ 6348 9
+ 6349 0
= 6350 6336
imp 6351 83
all 6352
imp 6353 83
= 6338 6349
imp 6355 83
all 6356
imp 6357 83
+ 96 223
+ 6359 329
+ 6360 224
s 6361
+ 6362 0
+ 111 348
+ 6364 223
+ 6365 130
= 6363 6366
imp 6367 83
all 6368
imp 6369 83
+ 6366 0
= 6371 8
imp 6372 83
all 6373
imp 6374 83
= 6363 8
imp 6376 83
all 6377
imp 6378 83
imp 6375 6379
imp 6370 6380
+ 111 367
+ 6382 348
+ 6383 223
s 6384
+ 6385 0
= 6386 20
imp 6387 83
all 6388
imp 6389 83
= 6386 8
imp 6391 83
all 6392
imp 6393 83
imp 92 6394
imp 6390 6395
all 6396
+ 20 267
+ 6398 111
+ 6399 147
s 6345
spec 109 6401 259
spec 6397 6400 6402
spec 6381 6345 6403
+ 6401 1
= 6405 6400
spec 6356 1 259
+ 6337 1
= 6408 0
= 0 6349
= 6349 0
+ 51 2567
+ 55 1608
+ 6412 6413
+ 2567 1608
= 6415 404
+ 2573 1617
= 6417 440
+ 51 2573
+ 55 1617
+ 6419 6420
= 6421 445
imp 6418 6422
imp 585 6423
+ 2582 1630
= 6425 8
+ 51 2582
+ 55 1630
+ 6427 6428
= 6429 464
imp 6426 6430
imp 585 6431
all 6432
+ 2592 1644
= 6434 8
+ 51 2592
+ 55 1644
+ 6436 6437
= 6438 234
imp 6435 6439
imp 604 6440
all 6441
all 6442
+ 426 2791
+ 6444 96
= 6445 8
+ 51 6444
+ 6447 618
= 6448 234
imp 6446 6449
imp 604 6450
all 6451
all 6452
all 6453
spec 634 2567 647
spec 6454 1608 6455
spec 6443 54 6456
spec 6433 404 6457
spec 6424 0 6458
mp 585 6459 653
+ 2619 1679
= 6461 543
imp 4025 6462
imp 425 6463
+ 2626 1687
= 6465 464
imp 4032 6466
imp 425 6467
all 6468
+ 2634 1696
= 6470 234
imp 4040 6471
imp 469 6472
all 6473
all 6474
+ 55 2791
+ 6476 499
= 6477 234
imp 2836 6478
imp 469 6479
all 6480
all 6481
all 6482
spec 515 2566 528
spec 6483 1607 6484
spec 6475 54 6485
spec 6469 403 6486
spec 6464 8 6487
mp 425 6488 534
mp 4023 6489 4073
mp 6416 6460 6490
= 147 6413
= 6399 6412
+ 413 2573
= 6348 6494
= 9 0
+ 6494 0
= 6349 6497
imp 6496 6498
imp 6495 6499
= 6365 8
= 6366 11
imp 4077 6502
imp 6501 6503
all 6504
+ 224 765
+ 6506 367
= 6507 8
+ 6507 20
= 6509 11
imp 204 6510
imp 6508 6511
all 6512
all 6513
spec 211 6399 259
spec 6514 147 6515
spec 6505 6412 6516
spec 6500 6413 6517
= 6348 0
+ 397 780
+ 396 6520
+ 51 6521
+ 6522 788
+ 6521 787
= 6524 2567
+ 398 792
+ 397 6526
+ 6527 798
= 6528 2573
+ 51 6527
+ 6530 802
= 6531 6419
imp 6529 6532
imp 909 6533
+ 399 807
+ 398 6535
+ 6536 813
= 6537 8
+ 51 6536
+ 6539 817
= 6540 923
imp 6538 6541
imp 909 6542
all 6543
+ 426 823
+ 399 6545
+ 6546 829
= 6547 8
+ 51 6546
+ 6549 833
= 6550 234
imp 6548 6551
imp 928 6552
all 6553
all 6554
+ 449 842
+ 426 6556
+ 6557 96
= 6558 8
+ 51 6557
+ 6560 499
= 6561 234
imp 6559 6562
imp 928 6563
all 6564
all 6565
all 6566
spec 956 6521 957
spec 6567 787 6568
spec 6555 1 6569
spec 6544 2567 6570
spec 6534 0 6571
mp 909 6572 963
+ 6520 786
= 6574 2566
+ 6526 797
= 6576 2572
+ 55 6526
+ 6578 866
= 6579 2619
imp 6577 6580
imp 425 6581
+ 6535 812
= 6583 8
+ 55 6535
+ 6585 874
= 6586 464
imp 6584 6587
imp 425 6588
all 6589
+ 6545 828
= 6591 8
+ 55 6545
+ 6593 883
= 6594 234
imp 6592 6595
imp 469 6596
all 6597
all 6598
+ 6556 96
= 6600 8
+ 55 6556
+ 6602 499
= 6603 234
imp 6601 6604
imp 469 6605
all 6606
all 6607
all 6608
spec 515 6520 528
spec 6609 786 6610
spec 6599 54 6611
spec 6590 2566 6612
spec 6582 8 6613
mp 425 6614 534
+ 55 792
+ 6616 913
= 6617 2658
imp 911 6618
imp 425 6619
+ 55 807
+ 6621 921
= 6622 464
imp 919 6623
imp 425 6624
all 6625
+ 55 823
+ 6627 932
= 6628 234
imp 930 6629
imp 469 6630
all 6631
all 6632
+ 55 842
+ 6634 499
= 6635 234
imp 940 6636
imp 469 6637
all 6638
all 6639
all 6640
spec 515 780 528
spec 6641 785 6642
spec 6633 54 6643
spec 6626 409 6644
spec 6620 20 6645
mp 425 6646 534
mp 907 6647 1039
mp 6575 6615 6648
mp 6525 6573 6649
= 6398 6522
+ 413 6527
= 6347 6652
+ 6652 0
= 6348 6654
imp 1047 6655
imp 6653 6656
= 6364 8
= 6365 11
imp 1053 6659
imp 6658 6660
all 6661
= 6506 8
+ 6506 20
= 6664 11
imp 204 6665
imp 6663 6666
all 6667
all 6668
spec 211 6398 259
spec 6669 111 6670
spec 6662 6522 6671
spec 6657 788 6672
= 6347 0
+ 2065 1075
+ 2064 782
= 6676 6521
+ 2070 794
= 6678 6527
+ 2073 1086
= 6680 6530
imp 6679 6681
imp 909 6682
+ 2079 809
= 6684 8
+ 2082 1098
= 6686 923
imp 6685 6687
imp 909 6688
all 6689
+ 2089 825
= 6691 8
+ 2092 1111
= 6693 234
imp 6692 6694
imp 928 6695
all 6696
all 6697
spec 3540 782 3541
spec 6698 1 6699
spec 6690 6521 6700
spec 6683 0 6701
mp 909 6702 963
+ 2063 781
= 6704 6520
+ 2069 793
= 6706 6526
+ 2122 865
= 6708 6578
imp 6707 6709
imp 585 6710
+ 2078 808
= 6712 8
+ 2129 873
= 6714 464
imp 6713 6715
imp 585 6716
all 6717
+ 2088 824
= 6719 8
+ 2137 882
= 6721 234
imp 6720 6722
imp 604 6723
all 6724
all 6725
+ 3572 618
= 6727 234
imp 3571 6728
imp 604 6729
all 6730
all 6731
all 6732
spec 634 2063 647
spec 6733 781 6734
spec 6726 54 6735
spec 6718 6520 6736
spec 6711 8 6737
mp 585 6738 653
+ 2164 912
= 6740 6616
imp 1183 6741
imp 425 6742
+ 2171 920
= 6744 464
imp 1190 6745
imp 425 6746
all 6747
+ 2179 931
= 6749 234
imp 1198 6750
imp 469 6751
all 6752
all 6753
spec 3616 780 3617
spec 6754 54 6755
spec 6748 780 6756
spec 6743 20 6757
mp 425 6758 534
mp 1181 6759 1295
mp 6705 6739 6760
mp 6677 6703 6761
= 6347 3656
imp 1303 6763
imp 3655 6764
= 6364 11
imp 1308 6766
imp 3660 6767
all 6768
spec 3670 267 3671
spec 6769 2065 6770
spec 6765 1075 6771
mp 2235 6772 2308
mp 1299 6773 1983
subst 6674 6675 6522 6762 6774
mp 6651 6673 6775
mp 1043 6776 2057
subst 6519 6523 6412 6650 6777
mp 6493 6518 6778
= 4089 0
+ 1609 1074
+ 1608 1073
= 6782 1608
+ 1617 1082
= 6784 1617
+ 1621 1085
= 6786 6420
imp 6785 6787
imp 585 6788
+ 1630 1094
= 6790 8
+ 1634 1097
= 6792 464
imp 6791 6793
imp 585 6794
all 6795
+ 1644 1107
= 6797 8
+ 1648 1110
= 6799 234
imp 6798 6800
imp 604 6801
all 6802
all 6803
spec 2608 1073 2609
spec 6804 54 6805
spec 6796 1608 6806
spec 6789 0 6807
mp 585 6808 653
+ 1679 1142
= 6810 1679
imp 4123 6811
imp 909 6812
+ 1687 1149
= 6814 923
imp 4129 6815
imp 909 6816
all 6817
+ 1696 1157
= 6819 234
imp 4136 6820
imp 928 6821
all 6822
all 6823
spec 2153 1072 2154
spec 6824 1 6825
spec 6818 1607 6826
spec 6813 8 6827
mp 909 6828 963
mp 4121 6829 4176
mp 6783 6809 6830
= 4089 2238
imp 88 6832
imp 2237 6833
spec 2253 0 2254
spec 2252 1609 6835
spec 6834 1074 6836
mp 1800 6837 1942
mp 1300 6838 1389
subst 6780 6781 6413 6831 6839
spec 214 0 259
subst 6496 213 6413 6840 6841
mp 6492 6779 6842
subst 6411 6414 405 6491 6843
refl 6400
law 6845
subst 6410 6400 405 6844 6846
= 6401 405
= 6337 2538
= 6408 2541
imp 2540 6850
imp 6849 6851
= 6362 8
+ 6362 1
= 6854 11
imp 2540 6855
imp 6853 6856
all 6857
= 6385 8
+ 6385 20
= 6860 11
imp 204 6861
imp 6859 6862
all 6863
all 6864
spec 211 6401 259
spec 6865 1 6866
spec 6858 405 6867
spec 6852 2318 6868
= 6337 0
+ 54 6345
+ 54 6336
= 6872 0
= 6345 2568
= 6336 0
= 6872 2238
imp 6875 6876
imp 2237 6877
= 6361 0
+ 54 6361
= 6880 11
imp 6879 6881
imp 2242 6882
all 6883
spec 2253 6345 2254
spec 6884 1609 6885
spec 6878 2568 6886
mp 1800 6887 1942
+ 396 5124
+ 55 6889
+ 6890 1606
+ 6889 1605
= 6892 2567
+ 397 5130
+ 6894 1615
= 6895 2573
+ 55 6894
+ 6897 1620
= 6898 2576
imp 6896 6899
imp 425 6900
+ 398 5139
+ 6902 1628
= 6903 8
+ 55 6902
+ 6905 1633
= 6906 464
imp 6904 6907
imp 425 6908
all 6909
+ 399 5149
+ 6911 1642
= 6912 8
+ 55 6911
+ 6914 1647
= 6915 234
imp 6913 6916
imp 469 6917
all 6918
all 6919
+ 475 492
+ 449 6921
+ 426 6922
+ 6923 96
= 6924 8
+ 55 6923
+ 6926 499
= 6927 234
imp 6925 6928
imp 469 6929
all 6930
all 6931
all 6932
spec 515 6889 528
spec 6933 1605 6934
spec 6920 54 6935
spec 6910 2567 6936
spec 6901 0 6937
mp 425 6938 534
+ 5124 1604
= 6940 2566
+ 5130 1614
= 6942 2572
+ 55 5130
+ 6944 1678
= 6945 2619
imp 6943 6946
imp 425 6947
+ 5139 1627
= 6949 8
+ 55 5139
+ 6951 1686
= 6952 464
imp 6950 6953
imp 425 6954
all 6955
+ 5149 1641
= 6957 8
+ 55 5149
+ 6959 1695
= 6960 234
imp 6958 6961
imp 469 6962
all 6963
all 6964
+ 6922 96
= 6966 8
+ 55 6922
+ 6968 499
= 6969 234
imp 6967 6970
imp 469 6971
all 6972
all 6973
all 6974
spec 515 5124 528
spec 6975 1604 6976
spec 6965 54 6977
spec 6956 2566 6978
spec 6948 8 6979
mp 425 6980 534
+ 4624 1603
= 6982 409
+ 4631 1613
= 6984 428
+ 5196 1723
= 6986 2658
imp 6985 6987
imp 425 6988
+ 4645 1626
= 6990 8
+ 5201 1731
= 6992 464
imp 6991 6993
imp 425 6994
all 6995
+ 4656 1640
= 6997 8
+ 5207 1740
= 6999 234
imp 6998 7000
imp 469 7001
all 7002
all 7003
+ 6921 96
= 7005 8
+ 55 6921
+ 7007 499
= 7008 234
imp 7006 7009
imp 469 7010
all 7011
all 7012
all 7013
spec 515 4624 528
spec 7014 1603 7015
spec 7004 54 7016
spec 6996 409 7017
spec 6989 20 7018
mp 425 7019 534
+ 4745 1764
= 7021 659
imp 2891 7022
imp 585 7023
+ 4751 1769
= 7025 464
imp 2897 7026
imp 585 7027
all 7028
+ 4757 1775
= 7030 234
imp 2904 7031
imp 604 7032
all 7033
all 7034
+ 51 492
+ 7036 618
= 7037 234
imp 686 7038
imp 604 7039
all 7040
all 7041
all 7042
spec 634 408 647
spec 7043 1070 7044
spec 7035 54 7045
spec 7029 408 7046
spec 7024 96 7047
mp 585 7048 653
mp 2889 7049 2934
mp 6983 7020 7050
mp 6941 6981 7051
mp 6893 6939 7052
= 6344 6890
+ 396 6894
= 6335 7055
+ 7055 0
= 6336 7057
imp 2243 7058
imp 7056 7059
= 6360 8
= 6361 11
imp 1047 7062
imp 7061 7063
all 7064
= 6383 8
+ 6383 20
= 7067 11
imp 204 7068
imp 7066 7069
all 7070
all 7071
spec 211 6344 259
spec 7072 96 7073
spec 7065 6890 7074
spec 7060 1606 7075
= 6335 0
+ 396 786
+ 51 7078
+ 7079 2967
+ 7078 419
= 7081 6889
+ 397 797
+ 7083 435
= 7084 6894
+ 51 7083
+ 7086 2977
= 7087 6897
imp 7085 7088
imp 585 7089
+ 398 812
+ 7091 458
= 7092 8
+ 51 7091
+ 7094 2988
= 7095 464
imp 7093 7096
imp 585 7097
all 7098
+ 399 828
+ 7100 479
= 7101 8
+ 51 7100
+ 7103 3000
= 7104 234
imp 7102 7105
imp 604 7106
all 7107
all 7108
+ 426 5262
+ 7110 96
= 7111 8
+ 51 7110
+ 7113 618
= 7114 234
imp 7112 7115
imp 604 7116
all 7117
all 7118
all 7119
spec 634 7078 647
spec 7120 419 7121
spec 7109 54 7122
spec 7099 6889 7123
spec 7090 0 7124
mp 585 7125 653
+ 55 797
+ 7127 541
= 7128 6944
imp 5283 7129
imp 425 7130
+ 55 812
+ 7132 550
= 7133 464
imp 5289 7134
imp 425 7135
all 7136
+ 55 828
+ 7138 559
= 7139 234
imp 5296 7140
imp 469 7141
all 7142
all 7143
+ 55 5262
+ 7145 499
= 7146 234
imp 5304 7147
imp 469 7148
all 7149
all 7150
all 7151
spec 515 786 528
spec 7152 418 7153
spec 7144 54 7154
spec 7137 5124 7155
spec 7131 8 7156
mp 425 7157 534
mp 5281 7158 5388
mp 7082 7126 7159
= 6343 7079
+ 413 7083
= 6334 7162
+ 7162 0
= 6335 7164
imp 3188 7165
imp 7163 7166
= 6359 8
= 6360 11
imp 1303 7169
imp 7168 7170
all 7171
= 6382 8
+ 6382 20
= 7174 11
imp 204 7175
imp 7173 7176
all 7177
all 7178
spec 211 6343 259
spec 7179 283 7180
spec 7172 7079 7181
spec 7167 2967 7182
= 6334 0
+ 1394 788
+ 1393 787
= 7186 7078
+ 1399 798
= 7188 7083
+ 1403 802
= 7190 7086
imp 7189 7191
imp 909 7192
+ 1409 813
= 7194 8
+ 1413 817
= 7196 923
imp 7195 7197
imp 909 7198
all 7199
+ 1420 829
= 7201 8
+ 1424 833
= 7203 234
imp 7202 7204
imp 928 7205
all 7206
all 7207
+ 426 1120
+ 7209 96
= 7210 8
+ 51 7209
+ 7212 499
= 7213 234
imp 7211 7214
imp 928 7215
all 7216
all 7217
all 7218
spec 956 1393 957
spec 7219 787 7220
spec 7208 1 7221
spec 7200 7078 7222
spec 7193 0 7223
mp 909 7224 963
+ 1072 786
= 7226 786
+ 1081 797
= 7228 797
+ 1453 866
= 7230 7127
imp 7229 7231
imp 425 7232
+ 1093 812
= 7234 8
+ 1461 874
= 7236 464
imp 7235 7237
imp 425 7238
all 7239
+ 1106 828
= 7241 8
+ 1470 883
= 7243 234
imp 7242 7244
imp 469 7245
all 7246
all 7247
+ 55 1120
+ 7249 499
= 7250 234
imp 1165 7251
imp 469 7252
all 7253
all 7254
all 7255
spec 515 1072 528
spec 7256 786 7257
spec 7248 54 7258
spec 7240 786 7259
spec 7233 8 7260
mp 425 7261 534
+ 1071 785
= 7263 785
+ 1080 796
= 7265 796
+ 1184 913
= 7267 913
imp 7266 7268
imp 909 7269
+ 1092 811
= 7271 8
+ 1191 921
= 7273 923
imp 7272 7274
imp 909 7275
all 7276
+ 1105 827
= 7278 8
+ 1199 932
= 7280 234
imp 7279 7281
imp 928 7282
all 7283
all 7284
spec 1215 785 1216
spec 7285 1 7286
spec 7277 785 7287
spec 7270 20 7288
mp 909 7289 963
+ 1226 970
= 7291 970
imp 3298 7292
imp 909 7293
+ 1233 978
= 7295 923
imp 3304 7296
imp 909 7297
all 7298
+ 1241 987
= 7300 234
imp 3311 7301
imp 928 7302
all 7303
all 7304
spec 3644 784 3645
spec 7305 1 7306
spec 7299 784 7307
spec 7294 96 7308
mp 909 7309 963
mp 3296 7310 3350
mp 7264 7290 7311
mp 7227 7262 7312
mp 7187 7225 7313
= 20 1946
+ 1946 0
= 6334 7316
imp 1047 7317
imp 7315 7318
= 6359 11
imp 1053 7320
imp 203 7321
all 7322
= 117 11
imp 204 7324
imp 3660 7325
all 7326
all 7327
spec 211 8 259
spec 7328 111 7329
spec 7323 1394 7330
spec 7319 788 7331
mp 1578 7332 1981
mp 1043 7333 2057
subst 7184 7185 7079 7314 7334
mp 7161 7183 7335
mp 3184 7336 3680
subst 7077 7080 6890 7160 7337
mp 7054 7076 7338
mp 1801 7339 1887
subst 6875 6891 2568 7053 7340
mp 6874 6888 7341
subst 6873 2569 405 2743 7342
spec 214 6345 259
subst 6870 6871 405 7343 7344
mp 6848 6869 7345
mp 2536 7346 3722
subst 6409 2319 405 2535 7347
subst 6409 405 6400 6847 7348
mp 6406 6407 7349
intro 7350
mp 6358 6404 7351
+ 6348 0
= 7353 6335
imp 7354 83
all 7355
imp 7356 83
+ 6365 0
= 7358 6360
imp 7359 83
all 7360
imp 7361 83
+ 6360 8
= 6371 7363
imp 7364 83
all 7365
imp 7366 83
imp 166 7367
imp 7362 7368
+ 6507 0
= 7370 6383
imp 7371 83
all 7372
imp 7373 83
+ 6509 0
+ 6383 8
= 7375 7376
imp 7377 83
all 7378
imp 7379 83
imp 92 7380
imp 7374 7381
all 7382
+ 223 3761
+ 7384 490
+ 7385 0
= 7386 96
imp 7387 83
all 7388
imp 7389 83
+ 7385 20
+ 7391 0
= 7392 119
imp 7393 83
all 7394
imp 7395 83
imp 92 7396
imp 7390 7397
all 7398
all 7399
spec 128 6399 259
spec 7400 6344 7401
spec 7383 147 7402
spec 7369 96 7403
+ 6347 0
= 7405 6334
imp 7406 83
all 7407
imp 7408 83
+ 6364 0
= 7410 6359
imp 7411 83
all 7412
imp 7413 83
+ 6359 8
= 7358 7415
imp 7416 83
all 7417
imp 7418 83
imp 3801 7419
imp 7414 7420
+ 6506 0
= 7422 6382
imp 7423 83
all 7424
imp 7425 83
+ 6664 0
+ 6382 8
= 7427 7428
imp 7429 83
all 7430
imp 7431 83
imp 92 7432
imp 7426 7433
all 7434
+ 7384 0
= 7436 96
imp 7437 83
all 7438
imp 7439 83
+ 7384 20
+ 7441 0
= 7442 119
imp 7443 83
all 7444
imp 7445 83
imp 92 7446
imp 7440 7447
all 7448
all 7449
spec 128 6398 259
spec 7450 6343 7451
spec 7435 111 7452
spec 7421 283 7453
= 7410 119
imp 7455 83
all 7456
imp 7457 83
imp 3851 7458
imp 116 7459
= 270 111
imp 7461 83
all 7462
imp 7463 83
+ 3665 0
+ 111 8
= 7465 7466
imp 7467 83
all 7468
imp 7469 83
imp 92 7470
imp 7464 7471
all 7472
all 4484
spec 128 20 259
spec 7474 8 7475
spec 7473 267 7476
spec 7460 111 7477
imp 253 4462
spec 94 20 259
spec 7479 8 7480
= 0 20
refl 8
law 7483
subst 7482 8 20 259 7484
mp 40 7481 7485
mp 101 7478 7486
mp 3846 7487 3888
mp 7409 7454 7488
mp 3786 7489 3899
mp 7357 7404 7490
mp 6330 7491 259
mp 6354 7352 7492
mp 6342 6346 7493
intro 7494
mp 6331 6333 7495
mp 4462 6326 7496
= 4536 8
imp 7498 83
all 7499
imp 7500 83
imp 7501 83
imp 7502 252
spec 201 96 259
spec 7503 0 7504
+ 6348 8
s 7506
+ 7507 0
= 7508 7506
imp 7509 83
all 7510
imp 7511 83
+ 6399 0
spec 143 7513 259
+ 6335 302
+ 7515 0
= 7516 7506
imp 7517 83
all 7518
imp 7519 83
= 7508 7515
imp 7521 83
all 7522
imp 7523 83
+ 6365 20
s 7525
+ 7526 0
+ 6360 4535
= 7527 7528
imp 7529 83
all 7530
imp 7531 83
+ 7528 0
= 7533 8
imp 7534 83
all 7535
imp 7536 83
= 7527 8
imp 7538 83
all 7539
imp 7540 83
imp 7537 7541
imp 7532 7542
+ 6507 96
s 7544
+ 7545 0
= 7546 20
imp 7547 83
all 7548
imp 7549 83
= 7546 8
imp 7551 83
all 7552
imp 7553 83
imp 92 7554
imp 7550 7555
all 7556
+ 6344 295
s 7513
spec 109 7559 259
spec 7557 7558 7560
spec 7543 7513 7561
+ 7559 1
= 7563 7558
spec 7522 1 259
+ 7507 1
= 7566 0
= 0 7515
= 7515 0
+ 6890 1392
+ 6889 1391
= 7571 404
+ 6894 1398
= 7573 440
+ 6897 1402
= 7575 445
imp 7574 7576
imp 425 7577
+ 6902 1408
= 7579 8
+ 6905 1412
= 7581 464
imp 7580 7582
imp 425 7583
all 7584
+ 6911 1419
= 7586 8
+ 6914 1423
= 7588 234
imp 7587 7589
imp 469 7590
all 7591
all 7592
spec 6933 1391 6934
spec 7593 54 7594
spec 7585 404 7595
spec 7578 0 7596
mp 425 7597 534
+ 5124 781
= 7599 403
+ 5130 793
= 7601 439
+ 6944 1452
= 7603 543
imp 7602 7604
imp 425 7605
+ 5139 808
= 7607 8
+ 6951 1460
= 7609 464
imp 7608 7610
imp 425 7611
all 7612
+ 5149 824
= 7614 8
+ 6959 1469
= 7616 234
imp 7615 7617
imp 469 7618
all 7619
all 7620
spec 6975 781 6976
spec 7621 54 7622
spec 7613 403 7623
spec 7606 8 7624
mp 425 7625 534
+ 4624 780
= 7627 402
+ 4631 792
= 7629 438
+ 5196 912
= 7631 591
imp 7630 7632
imp 425 7633
+ 4645 807
= 7635 8
+ 5201 920
= 7637 464
imp 7636 7638
imp 425 7639
all 7640
+ 4656 823
= 7642 8
+ 5207 931
= 7644 234
imp 7643 7645
imp 469 7646
all 7647
all 7648
spec 7014 780 7015
spec 7649 54 7650
spec 7641 402 7651
spec 7634 20 7652
mp 425 7653 534
+ 4745 969
= 7655 662
imp 658 7656
imp 585 7657
+ 4751 977
= 7659 464
imp 667 7660
imp 585 7661
all 7662
+ 4757 986
= 7664 234
imp 676 7665
imp 604 7666
all 7667
all 7668
spec 7043 416 7044
spec 7669 54 7670
spec 7663 401 7671
spec 7658 96 7672
mp 585 7673 653
mp 656 7674 744
mp 7628 7654 7675
mp 7600 7626 7676
mp 7572 7598 7677
= 7515 7057
imp 759 7679
imp 7056 7680
= 7528 11
imp 4775 7682
imp 7061 7683
all 7684
spec 7072 295 7073
spec 7685 6890 7686
spec 7681 1392 7687
mp 7054 7688 7338
mp 5673 7689 5816
subst 7569 7570 405 7678 7690
refl 7558
law 7692
subst 7568 7558 405 7691 7693
= 7559 405
= 7507 2538
= 7566 2541
imp 2540 7697
imp 7696 7698
= 7526 8
+ 7526 1
= 7701 11
imp 2540 7702
imp 7700 7703
all 7704
= 7545 8
+ 7545 20
= 7707 11
imp 204 7708
imp 7706 7709
all 7710
all 7711
spec 211 7559 259
spec 7712 1 7713
spec 7705 405 7714
spec 7699 2318 7715
= 7507 0
+ 54 7513
+ 54 7506
= 7719 0
= 7513 2568
= 7506 0
= 7719 2238
imp 7722 7723
imp 2237 7724
= 7525 0
+ 54 7525
= 7727 11
imp 7726 7728
imp 2242 7729
all 7730
spec 2253 7513 2254
spec 7731 1609 7732
spec 7725 2568 7733
mp 1800 7734 1942
+ 6412 1074
+ 2567 1073
= 7737 2567
+ 2573 1082
= 7739 2573
+ 6419 1085
= 7741 2576
imp 7740 7742
imp 585 7743
+ 2582 1094
= 7745 8
+ 6427 1097
= 7747 464
imp 7746 7748
imp 585 7749
all 7750
+ 2592 1107
= 7752 8
+ 6436 1110
= 7754 234
imp 7753 7755
imp 604 7756
all 7757
all 7758
spec 6454 1073 6455
spec 7759 54 7760
spec 7751 2567 7761
spec 7744 0 7762
mp 585 7763 653
+ 2619 1142
= 7765 2619
imp 2812 7766
imp 425 7767
+ 2626 1149
= 7769 464
imp 2819 7770
imp 425 7771
all 7772
+ 2634 1157
= 7774 234
imp 2827 7775
imp 469 7776
all 7777
all 7778
spec 6483 1072 6484
spec 7779 54 7780
spec 7773 2566 7781
spec 7768 8 7782
mp 425 7783 534
mp 2810 7784 2936
mp 7738 7764 7785
= 7506 6497
imp 88 7787
imp 6495 7788
= 7525 11
imp 204 7790
imp 6501 7791
all 7792
spec 6514 0 6515
spec 7793 6412 7794
spec 7789 1074 7795
mp 6493 7796 6778
mp 1300 7797 1389
subst 7722 7736 2568 7786 7798
mp 7721 7735 7799
subst 7720 2569 405 2743 7800
spec 214 7513 259
subst 7717 7718 405 7801 7802
mp 7695 7716 7803
mp 2536 7804 3722
subst 7567 2319 405 2535 7805
subst 7567 405 7558 7694 7806
mp 7564 7565 7807
intro 7808
mp 7524 7562 7809
+ 6335 0
= 7811 6348
imp 7812 83
all 7813
imp 7814 83
+ 6360 0
= 7816 6365
imp 7817 83
all 7818
imp 7819 83
+ 6365 8
= 7533 7821
imp 7822 83
all 7823
imp 7824 83
imp 7501 7825
imp 7820 7826
+ 6383 0
= 7828 6507
imp 7829 83
all 7830
imp 7831 83
+ 7067 0
+ 6507 8
= 7833 7834
imp 7835 83
all 7836
imp 7837 83
imp 92 7838
imp 7832 7839
all 7840
+ 224 490
+ 7842 765
+ 7843 0
= 7844 96
imp 7845 83
all 7846
imp 7847 83
+ 7843 20
+ 7849 0
= 7850 119
imp 7851 83
all 7852
imp 7853 83
imp 92 7854
imp 7848 7855
all 7856
all 7857
spec 128 6344 259
spec 7858 6399 7859
spec 7841 295 7860
spec 7827 0 7861
+ 6334 0
= 7863 6347
imp 7864 83
all 7865
imp 7866 83
+ 6359 0
= 7868 6364
imp 7869 83
all 7870
imp 7871 83
+ 6364 8
= 7816 7873
imp 7874 83
all 7875
imp 7876 83
imp 4414 7877
imp 7872 7878
+ 6382 0
= 7880 6506
imp 7881 83
all 7882
imp 7883 83
+ 7174 0
+ 6506 8
= 7885 7886
imp 7887 83
all 7888
imp 7889 83
imp 92 7890
imp 7884 7891
all 7892
+ 7842 0
= 7894 96
imp 7895 83
all 7896
imp 7897 83
+ 7842 20
+ 7899 0
= 7900 119
imp 7901 83
all 7902
imp 7903 83
imp 92 7904
imp 7898 7905
all 7906
all 7907
spec 128 6343 259
spec 7908 6398 7909
spec 7893 283 7910
spec 7879 111 7911
= 97 111
imp 7913 83
all 7914
imp 7915 83
= 7868 7466
imp 7917 83
all 7918
imp 7919 83
imp 3801 7920
imp 7916 7921
= 112 224
imp 7923 83
all 7924
imp 7925 83
= 118 3852
imp 7927 83
all 7928
imp 7929 83
imp 92 7930
imp 7926 7931
all 7932
= 270 96
imp 7934 83
all 7935
imp 7936 83
= 7465 119
imp 7938 83
all 7939
imp 7940 83
imp 92 7941
imp 7937 7942
all 7943
all 7944
spec 128 8 259
spec 7945 20 7946
spec 7933 111 7947
spec 7922 267 7948
imp 204 105
spec 94 8 259
spec 7950 20 7951
mp 255 7952 259
mp 178 7949 7953
mp 4458 7954 4519
mp 7867 7912 7955
mp 4400 7956 4525
mp 7815 7862 7957
mp 307 7958 259
mp 7520 7810 7959
mp 7512 7514 7960
intro 7961
mp 308 7505 7962
mp 312 7497 7963
intro 7964
mp 284 7965 5475
intro 7966
mp 268 7967 6281
intro 7968
mp 290 7969 6291
intro 7970
mp 285 7971 6299
intro 7972
mp 276 7973 6309
intro 7974
mp 269 7975 6317
mp 253 259 7976
intro 7977
intro 7978
mp 257 6322 7979
intro 7980
intro 7981
imp 6285 83
= 261 223
imp 7984 83
all 7985
imp 7986 83
imp 7987 278
= 3797 260
imp 7989 83
all 7990
imp 7991 83
imp 7992 145
imp 7993 83
imp 7988 7994
imp 7995 83
imp 7996 4552
= 28 367
imp 7998 83
all 7999
imp 8000 83
imp 8001 4549
= 4485 20
imp 8003 83
all 8004
imp 8005 83
imp 8006 145
imp 8007 83
imp 8002 8008
imp 8009 83
= 11 367
imp 8011 83
all 8012
imp 8013 83
imp 8010 8014
all 8015
spec 190 111 259
spec 8016 282 8017
spec 7997 0 8018
mp 7983 8019 259
mp 252 7982 8020
intro 8021
imp 6303 83
+ 347 0
= 8024 223
imp 8025 83
all 8026
imp 8027 83
imp 8028 262
= 3797 347
imp 8030 83
all 8031
imp 8032 83
imp 8033 145
imp 8034 83
imp 8029 8035
imp 8036 83
imp 8037 4552
spec 8016 266 8017
spec 8038 8 8039
mp 8023 8040 259
mp 248 8022 8041
intro 8042
intro 8043
intro 8044
intro 8045
gen 8046
gen 8047
gen 8048
gen 8049
gen 8050
intro 8051
* 367 8
+ 8053 224
* 223 8
+ 8055 111
+ 8054 8056
= 8057 0
* 225 0
+ 8059 227
+ 367 223
* 8061 8
+ 224 111
+ 8062 8063
= 8064 0
+ 70 227
* 96 8
+ 8067 8063
+ 8067 0
= 8068 8069
refl 8066
law 8071
subst 8070 227 8 259 8072
+ 64 8063
= 8064 8074
refl 8060
law 8076
subst 8075 225 20 259 8077
subst 8065 8066 234 8073 8078
* 0 224
* 0 223
+ 8081 325
+ 8080 8082
= 0 8064
+ 8080 8081
+ 8085 325
* 8 223
* 8 367
+ 8087 8088
+ 8089 0
+ 8088 0
+ 8087 8091
= 8090 8092
* 20 367
+ 8094 8
+ 8095 0
+ 8094 11
= 8096 8097
all 8098
spec 26 8080 259
spec 8099 8081 8100
spec 8093 325 8101
+ 8085 227
+ 8089 8063
= 8104 8090
+ 0 224
= 270 8106
spec 18 111 259
spec 8107 96 8108
refl 8103
law 8110
subst 8105 227 325 8109 8111
+ 0 8063
= 8064 8113
= 8062 0
* 342 0
* 368 8
= 8117 0
+ 231 229
+ 8055 8053
= 8120 0
+ 8080 229
+ 8087 8053
+ 8087 0
= 8123 8124
* 367 0
* 0 367
= 8126 8127
spec 66 223 259
spec 8128 0 8129
refl 8122
law 8131
subst 8125 229 8081 8130 8132
+ 0 8053
= 8120 8134
= 229 8081
spec 66 224 259
spec 8136 0 8137
refl 8119
law 8139
subst 8135 231 8080 8138 8140
subst 8121 8122 8085 8133 8141
* 368 0
+ 229 8126
= 8143 8144
* 5443 0
+ 8126 59
= 8146 8147
all 8148
spec 80 224 259
spec 8149 223 8150
spec 8145 0 8151
subst 8118 8119 8085 8142 8152
= 8062 64
+ 0 367
= 4485 8155
spec 18 223 259
spec 8156 224 8157
refl 8059
law 8159
subst 8154 225 342 8158 8160
subst 8115 8116 8085 8153 8161
subst 8114 8059 8085 8162 8077
subst 8065 8103 8086 8112 8163
subst 8065 8086 8083 8102 8164
subst 8084 8060 8083 8165 8077
+ 8081 111
+ 8080 96
+ 8167 8168
+ 8088 224
+ 8087 111
+ 8170 8171
= 8172 0
+ 8080 325
+ 8081 8174
+ 8088 8124
= 8176 8092
* 20 490
+ 8178 11
+ 8178 0
+ 8 8180
= 8179 8181
all 8182
spec 37 8081 259
spec 8183 8080 8184
spec 8177 325 8185
+ 111 8168
+ 8081 8187
+ 224 8171
+ 8088 8189
= 8190 8091
= 8189 0
+ 8080 227
+ 8087 8063
= 8194 8124
refl 8193
law 8196
subst 8195 227 325 8109 8197
+ 224 8124
+ 8087 270
= 8199 8200
+ 223 11
+ 8 3797
= 8202 8203
all 8204
spec 37 111 259
spec 8205 8080 8206
spec 8201 96 8207
subst 8192 8193 8174 8198 8208
refl 8188
law 8210
subst 8191 8187 8174 8209 8211
+ 8170 0
+ 8088 270
= 8213 8214
+ 8178 8
+ 8216 0
= 8217 8179
all 8218
spec 26 8081 259
spec 8219 111 8220
spec 8215 8168 8221
subst 8173 8188 8175 8212 8222
subst 8173 8175 8083 8186 8223
+ 8167 232
+ 8170 8056
= 8226 8213
+ 0 111
= 8056 8228
refl 232
law 8230
subst 8229 231 8080 8138 8231
refl 8225
law 8233
subst 8227 232 8168 8232 8234
+ 0 8056
= 8057 8236
= 8054 8106
refl 230
law 8239
subst 8238 229 8081 8130 8240
refl 233
law 8242
subst 8237 230 8167 8241 8243
subst 8058 8225 8169 8235 8244
subst 8058 8169 8083 8224 8245
subst 8058 8083 8060 8166 8246
subst 8058 8060 234 8079 8247
intro 8248
intro 8249
gen 8250
gen 8251
gen 8252
gen 8253
gen 8254
gen 8255
gen 8256
mp 244 8052 8257
intro 8258
+ 414 8
= 0 8260
= 8260 0
spec 6 0 259
= 8260 16
refl 217
law 8265
subst 8264 216 1 1361 8266
subst 8262 5 0 8263 8267
subst 8261 217 0 8268 8266
subst 204 0 217 8269 259
intro 8270
gen 8271
gen 8272
gen 8273
mp 222 8259 8274
intro 8275
+ 0 54
spec 18 0 259
spec 17 54 8278
+ 8 54
= 0 8280
= 8280 0
s 2
s 1955
= 8284 147
refl 8283
law 8286
subst 8285 2 0 1320 8287
addS 0 1
law 8289
subst 8282 8283 147 8288 8290
refl 8277
law 8292
subst 8281 8277 147 8291 8293
subst 6496 8277 213 8279 8294
gen 8295
mp 215 8276 8296
intro 8297
= 227 0
+ 8 20
+ 20 96
= 8301 28
refl 8300
law 8303
subst 8302 20 0 259 8304
+ 0 96
= 227 8306
refl 205
law 8308
subst 8307 96 8 259 8309
subst 8299 8300 11 8305 8310
intro 8311
intro 8312
gen 8313
gen 8314
gen 8315
gen 8316
mp 212 8298 8317
intro 8318
imp 158 83
spec 197 0 259
spec 196 8 8321
mp 8320 8322 259
mp 166 259 8323
intro 8324
dne 8325
intro 8326
gen 8327
gen 8328
mp 202 8319 8329
intro 8330
= 0 8
imp 8332 83
spec 169 0 259
spec 168 8 8334
imp 105 83
imp 8336 187
spec 160 8 259
spec 8337 0 8338
mp 154 8339 259
mp 158 8335 8340
spec 7950 0 7951
refl 0
law 8343
subst 8332 0 8 259 8344
mp 88 8342 8345
mp 92 259 8346
intro 8347
mp 8333 8341 8348
intro 8349
gen 8350
gen 8351
mp 198 8331 8352
intro 8353
imp 101 83
= 16 20
spec 185 8 259
= 8300 0
mp 179 259 259
intro 8359
intro 8360
mp 182 259 8361
intro 8362
dne 8363
imp 4462 83
imp 8365 312
spec 160 20 259
spec 8366 8 8367
mp 8355 8368 259
mp 178 8364 8369
spec 17 8 8278
subst 8358 11 20 8370 8371
mp 8356 8357 8372
intro 8373
mp 187 259 8374
intro 8375
mp 180 259 259
intro 8377
intro 8378
mp 182 259 8379
intro 8380
dne 8381
mp 101 8382 259
subst 8332 0 1 8383 8344
spec 86 20 259
subst 312 1 0 8384 8385
mp 187 259 8386
intro 8387
mp 8355 8376 8388
intro 8389
dne 8390
intro 8391
gen 8392
gen 8393
gen 8394
mp 191 8354 8395
intro 8396
= 131 20
imp 8398 83
all 8399
imp 8400 83
spec 143 8 259
imp 92 3916
imp 300 8403
= 303 20
imp 8405 83
all 8406
imp 8407 83
imp 92 307
imp 8408 8409
all 8410
spec 109 9 259
spec 8411 0 8412
spec 8404 8 8413
imp 204 83
imp 8415 3916
imp 105 8416
spec 169 8 259
spec 8417 0 8418
mp 92 8419 259
mp 162 8420 259
mp 166 8414 8421
mp 158 8422 259
mp 8401 8402 8423
intro 8424
dne 8425
intro 8426
intro 8427
gen 8428
gen 8429
mp 174 8397 8430
intro 8431
spec 152 0 259
mp 146 8433 259
= 303 96
imp 8435 83
all 8436
imp 8437 83
spec 8436 0 259
+ 302 8
= 8440 0
= 0 117
refl 119
law 8443
subst 8442 119 20 259 8444
refl 20
law 8446
subst 3876 20 119 8445 8447
= 8440 112
subst 7482 8 147 259 7484
+ 54 8306
+ 96 147
+ 111 9
= 0 8453
= 8453 0
+ 96 213
+ 111 4089
= 8457 0
+ 54 97
+ 54 7466
= 8460 213
= 112 8228
spec 18 96 259
spec 8462 0 8463
refl 8459
law 8465
subst 8461 97 8306 8464 8466
+ 111 213
+ 54 112
= 8468 8469
+ 224 11
+ 8 270
= 8471 8472
all 8473
spec 37 96 259
spec 8474 54 8475
spec 8470 0 8476
subst 8458 8459 8451 8467 8477
= 8453 112
refl 8452
law 8480
subst 8479 147 213 8295 8481
subst 8455 8456 8451 8478 8482
subst 8454 8452 8451 8483 8481
+ 720 0
+ 2244 8
= 8486 0
+ 2244 0
= 8488 8469
+ 4089 0
+ 54 11
= 8490 8491
all 8492
spec 26 54 259
spec 8493 96 8494
spec 8489 0 8495
subst 8487 8459 8451 8467 8496
= 8440 16
spec 8462 54 8463
= 0 260
s 1840
s 2008
= 8502 147
refl 8501
law 8504
subst 8503 1840 96 1842 8505
addS 96 1
law 8507
subst 1602 8501 295 8506 8508
refl 266
law 8510
subst 8500 266 295 8509 8511
subst 759 266 720 8499 8512
refl 296
law 8514
subst 8498 295 720 8513 8515
subst 8441 8485 8451 8497 8516
subst 8441 8451 8452 8484 8517
subst 8449 147 8 8450 8518
subst 8441 119 20 8448 8519
mp 297 8439 8520
intro 8521
mp 8438 259 8522
intro 8523
gen 8524
mp 150 8434 8525
intro 8526
dne 8527
mp 300 259 8528
intro 8529
= 96 97
subst 8332 0 1 259 8344
= 0 1840
refl 2272
law 8534
subst 8533 2272 20 2274 8535
subst 8531 1 0 8532 8536
subst 253 28 8 259 8537
mp 40 259 8538
intro 8539
dne 8540
mp 300 259 8541
intro 8542
mp 146 8530 8543
intro 8544
dne 8545
mp 300 259 8546
intro 8547
gen 8548
mp 91 259 8549
intro 8550
dne 8551
intro 8552
intro 8553
gen 8554
gen 8555
mp 170 8432 8556
intro 8557
= 11 130
imp 8559 83
all 8560
imp 8561 83
imp 199 8562
all 8563
imp 160 8564
all 8565
imp 86 83
= 11 1
imp 8568 83
all 8569
imp 8570 83
imp 8567 8571
all 8572
ind 160
spec 86 0 259
mp 86 259 8575
intro 8576
dne 8577
intro 8578
gen 8579
mp 8573 8574 8580
= 28 295
imp 8582 83
all 8583
imp 8584 83
= 11 302
imp 8586 83
all 8587
imp 8588 83
spec 137 0 259
spec 136 20 8590
spec 8366 0 259
= 303 9
imp 8593 83
all 8594
imp 8595 83
imp 4462 8596
spec 137 20 259
spec 8597 0 8598
mp 105 8599 259
subst 307 147 8 8450 8600
mp 300 259 8601
intro 8602
mp 8336 8592 8603
mp 187 8591 8604
subst 8589 147 8 8450 8605
mp 8585 259 8606
intro 8607
gen 8608
mp 150 8434 8609
intro 8610
dne 8611
mp 8562 259 8612
intro 8613
= 11 295
imp 8615 83
all 8616
imp 8617 83
spec 86 9 259
subst 8618 1 0 8532 8619
mp 8562 259 8620
intro 8621
mp 146 8614 8622
intro 8623
dne 8624
intro 8625
gen 8626
intro 8627
gen 8628
mp 8566 8581 8629
mp 161 8558 8630
intro 8631
= 147 1
imp 8633 83
= 9 147
imp 8635 83
all 8636
imp 8637 83
imp 8634 8638
imp 152 8639
all 8640
imp 3711 83
= 1 147
imp 8643 83
all 8644
imp 8645 83
imp 8642 8646
ind 152
mp 3711 259 3717
intro 8649
dne 8650
intro 8651
mp 8647 8648 8652
= 147 147
spec 8636 0 259
refl 147
law 8656
mp 8654 8655 8657
intro 8658
intro 8659
intro 8660
gen 8661
mp 8641 8653 8662
mp 153 8632 8663
intro 8664
nz 0
law 8666
+ 8 147
= 8668 1955
+ 0 9
= 8670 2
= 9 1
imp 8671 8672
+ 0 130
= 8674 16
= 130 8
imp 8675 8676
all 8677
spec 49 147 259
spec 8678 1 8679
spec 8673 8 8680
+ 20 9
= 8682 0
+ 130 8
= 8684 0
= 0 2272
refl 1955
law 8687
subst 8686 1955 8 1957 8688
subst 8685 8 1955 8689 259
+ 54 16
= 0 8684
+ 2061 8
= 8693 0
+ 54 21
= 8695 213
= 28 45
spec 18 8 259
spec 8697 0 8698
refl 8491
law 8700
subst 8696 11 16 8699 8701
+ 2061 0
+ 54 28
= 8703 8704
spec 8493 8 8494
spec 8705 0 8706
subst 8694 8491 8691 8702 8707
= 8684 16
spec 8697 54 8698
= 0 282
= 282 0
s 2272
= 8713 147
refl 8284
law 8715
subst 8714 1955 8 1957 8716
addS 8 1
law 8718
subst 8712 8284 9 8717 8719
refl 8280
law 8721
subst 8711 8280 9 8720 8722
subst 4077 8280 4089 8710 8723
refl 10
law 8725
subst 8709 9 4089 8724 8726
subst 8685 8490 8691 8708 8727
subst 8692 10 8691 8728 8726
+ 8 213
+ 20 4089
= 8731 0
+ 20 213
= 8733 8704
+ 96 11
+ 8 97
= 8735 8736
all 8737
spec 37 8 259
spec 8738 54 8739
spec 8734 0 8740
subst 8732 8491 8691 8702 8741
= 8682 28
refl 8668
law 8744
subst 8743 147 213 8295 8745
subst 8683 8730 8691 8742 8746
subst 8683 8691 10 8729 8747
subst 8683 10 1955 8690 8748
mp 8669 8681 8749
mp 8633 8667 8750
mp 83 259 8751
intro 8752
gen 8753
mp 141 259 8754
intro 8755
dne 8756
intro 8757
gen 8758
mp 144 8665 8759
intro 8760
= 296 130
imp 8762 83
all 8763
imp 8764 83
spec 8763 0 259
+ 295 8
= 8767 147
= 0 119
refl 28
law 8770
subst 8769 28 8 259 8771
subst 7482 8 28 8772 7484
= 8767 0
+ 54 45
s 28
s 119
= 0 8777
= 8777 0
+ 45 54
+ 8 96
+ 8781 54
= 8782 0
+ 0 2061
= 8730 8491
spec 37 0 259
spec 36 54 8786
spec 8785 20 8787
+ 0 282
+ 8 266
= 8790 11
= 97 8306
spec 18 20 259
spec 8792 54 8793
refl 8789
law 8795
subst 8791 282 2061 8794 8796
+ 8781 0
= 8798 8736
spec 26 0 259
spec 25 20 8800
spec 8799 54 8801
subst 8783 8789 8784 8797 8802
subst 8783 8784 8775 8788 8803
s 45
= 0 8782
+ 45 1
s 8807
+ 8781 1
s 8809
= 8810 147
add0 45
law 8812
refl 8808
law 8814
subst 8811 8807 45 8813 8815
addS 45 1
law 8817
subst 8783 8808 8805 8816 8818
refl 8780
law 8820
subst 8806 8780 8805 8819 8821
= 8777 147
spec 8792 0 8793
refl 8776
law 8825
subst 8823 28 45 8824 8826
subst 8779 8805 8780 8822 8827
subst 8779 8780 8775 8804 8828
subst 8778 8776 8775 8829 8826
+ 720 8
= 8831 0
+ 54 119
= 8833 213
refl 8704
law 8835
subst 8834 28 45 8824 8836
= 8485 8459
spec 8493 20 8494
spec 8838 0 8839
subst 8832 8704 8775 8837 8840
= 8767 16
= 0 266
= 8501 147
refl 8713
law 8845
subst 8844 2272 20 2274 8846
addS 20 1
law 8848
subst 3504 8713 130 8847 8849
refl 282
law 8851
subst 8843 282 130 8850 8852
subst 753 282 2061 8794 8853
refl 131
law 8855
subst 8842 130 2061 8854 8856
subst 8774 8703 8775 8841 8857
subst 8774 8775 8776 8830 8858
subst 8768 28 8 8773 8859
mp 132 8766 8860
intro 8861
mp 8765 259 8862
intro 8863
gen 8864
mp 91 259 8865
intro 8866
dne 8867
intro 8868
gen 8869
gen 8870
mp 138 8761 8871
intro 8872
+ 224 96
+ 8874 0
= 8875 117
imp 8876 83
all 8877
imp 8878 83
+ 223 111
+ 8880 0
= 8881 8874
imp 8882 83
all 8883
imp 8884 83
+ 8874 11
= 8886 117
spec 8883 11 259
+ 8880 21
= 8889 8306
= 0 224
= 0 1815
refl 3852
law 8893
subst 8892 3852 111 259 8894
refl 111
law 8896
subst 8891 111 3852 8895 8897
= 8889 4477
= 0 7466
refl 97
law 8901
subst 8900 97 20 259 8902
subst 3876 20 97 8903 8447
= 8889 0
+ 96 224
+ 8 8906
+ 0 8907
+ 3852 97
+ 1815 7466
= 0 8910
= 8910 0
+ 8 224
+ 8913 8306
+ 20 223
+ 8915 6343
= 8916 0
+ 0 8906
+ 8 8918
spec 8738 0 8739
spec 35 8906 8920
+ 224 8306
+ 8 8922
+ 223 6343
+ 20 8924
= 8925 28
= 8924 0
+ 0 8874
+ 8 8880
= 8929 11
+ 0 223
= 3797 8931
spec 18 224 259
spec 8932 96 8933
refl 8928
law 8935
subst 8930 8874 8906 8934 8936
+ 367 11
+ 8 4485
= 8938 8939
all 8940
spec 37 224 259
spec 8941 0 8942
spec 8204 96 8943
subst 8927 8928 8918 8937 8944
refl 8923
law 8946
subst 8926 8922 8918 8945 8947
+ 8915 0
+ 20 3797
= 8949 8950
+ 119 0
= 8952 8735
all 8953
spec 26 8 259
spec 8954 224 8955
spec 8951 8306 8956
subst 8917 8923 8919 8948 8957
subst 8917 8919 8908 8921 8958
+ 8913 97
+ 8915 7466
= 8961 8949
refl 8960
law 8963
subst 8962 97 8306 8464 8964
+ 0 7466
= 8910 8966
spec 8932 8 8933
refl 8909
law 8969
subst 8967 3852 8913 8968 8970
subst 8912 8960 8914 8965 8971
subst 8912 8914 8908 8959 8972
subst 8911 8909 8908 8973 8970
+ 8906 16
+ 111 223
+ 8976 8300
= 8977 0
+ 0 8913
+ 96 8979
+ 8 8915
+ 111 8981
= 8982 0
+ 96 8913
+ 0 8984
+ 111 8915
+ 8 8986
= 8987 11
+ 111 28
+ 20 112
= 8989 8990
spec 8474 8 8475
spec 8991 224 8992
refl 8985
law 8994
subst 8988 8984 8907 8993 8995
+ 111 11
+ 8 112
= 8997 8998
spec 8474 0 8475
spec 8999 8913 9000
subst 8983 8985 8908 8996 9001
+ 224 16
+ 96 9003
+ 223 8300
+ 111 9005
= 9006 112
= 9005 0
+ 0 3852
+ 8 1815
= 9010 11
refl 9009
law 9012
subst 9011 3852 8913 8968 9013
spec 8204 8 8943
subst 9008 9009 8979 9014 9015
refl 9004
law 9017
subst 9007 9003 8979 9016 9018
+ 8976 0
+ 111 3797
= 9020 9021
+ 3852 0
= 9023 8471
all 9024
spec 26 96 259
spec 9025 224 9026
spec 9022 16 9027
subst 8978 9004 8980 9019 9028
subst 8978 8980 8908 9002 9029
+ 8906 11
+ 8976 21
= 9032 9020
refl 9031
law 9034
subst 9033 11 16 8699 9035
+ 0 21
= 8889 9037
refl 8886
law 9039
subst 9038 8874 8906 8934 9040
subst 8905 9031 8975 9036 9041
subst 8905 8975 8908 9030 9042
subst 8905 8908 8909 8974 9043
subst 8899 97 20 8904 9044
subst 8890 3852 111 8898 9045
mp 8887 8888 9046
intro 9047
mp 8885 259 9048
intro 9049
gen 9050
mp 100 259 9051
intro 9052
dne 9053
mp 8879 259 9054
intro 9055
gen 9056
mp 115 259 9057
intro 9058
dne 9059
intro 9060
intro 9061
gen 9062
gen 9063
gen 9064
gen 9065
mp 129 8873 9066
intro 9067
= 112 20
imp 9069 83
all 9070
imp 9071 83
= 8997 20
spec 7935 11 259
+ 224 21
= 9075 0
= 9075 16
= 0 3665
refl 7466
law 9079
subst 9078 7466 96 259 9080
subst 3879 96 7466 9081 3881
+ 0 6343
+ 7466 0
+ 3665 8
= 0 9085
= 9085 0
+ 6343 0
+ 6334 8
= 9089 0
+ 8 8228
spec 35 111 8920
+ 20 3852
= 9093 28
spec 8107 0 8108
refl 8998
law 9096
subst 9094 112 8228 9095 9097
+ 20 270
= 7863 9099
spec 8954 111 8955
spec 9100 0 9101
subst 9090 8998 9091 9098 9102
subst 9090 9091 9083 9092 9103
= 9085 16
spec 8107 8 8108
refl 9084
law 9107
subst 9105 7466 6343 9106 9108
subst 9087 9088 9083 9104 9109
subst 9086 9084 9083 9110 9108
+ 111 16
+ 224 8300
= 9113 0
+ 8 3665
= 9115 11
refl 8966
law 9117
subst 9116 7466 6343 9106 9118
spec 8205 0 8206
spec 8473 8 9120
subst 9114 8966 9083 9119 9121
= 9075 270
refl 8997
law 9124
subst 9123 11 16 8699 9125
subst 9076 9112 9083 9122 9126
subst 9076 9083 9084 9111 9127
subst 9077 7466 96 9082 9128
subst 9076 97 20 8904 9129
mp 9073 9074 9130
intro 9131
mp 7937 259 9132
intro 9133
gen 9134
mp 100 259 9135
intro 9136
dne 9137
mp 9072 259 9138
intro 9139
gen 9140
mp 100 259 9141
intro 9142
dne 9143
intro 9144
intro 9145
gen 9146
gen 9147
gen 9148
mp 110 9068 9149
intro 9150
= 1955 0
spec 90 1 259
= 2272 0
subst 9154 8 0 259 1957
mp 9152 9153 9155
intro 9156
intro 9157
gen 9158
gen 9159
mp 95 9151 9160
intro 9161
spec 84 0 259
mp 6 9163 8263
intro 9164
gen 9165
mp 87 9162 9166
intro 9167
* 205 8
= 9169 0
* 0 21
* 8 205
= 9172 0
* 0 20
+ 9174 64
* 8 96
* 8 20
+ 9176 9177
= 9178 0
+ 70 64
+ 8067 9177
= 9181 8069
spec 66 0 259
spec 65 8 9183
refl 9180
law 9185
subst 9182 64 59 9184 9186
+ 0 9177
= 9178 9188
spec 65 20 9183
refl 9175
law 9191
subst 9189 9174 70 9190 9192
subst 9179 9180 77 9187 9193
* 8 97
+ 9176 59
= 9195 9196
spec 74 0 259
spec 73 20 9198
spec 9197 8 9199
subst 9173 9175 77 9194 9200
* 205 0
* 0 205
= 9202 9203
spec 66 21 259
spec 9204 0 9205
subst 9170 9171 77 9201 9206
gen 9207
gen 9208
gen 9209
mp 81 9168 9210
intro 9211
* 20 8668
* 20 147
+ 69 9214
= 9213 9215
imp 72 9216
all 9217
* 8 2
* 8 1
+ 59 9220
= 9219 9221
ind 72
* 20 1955
= 9224 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 9228 9229
* 20 1
= 0 9231
mul0 8
law 9233
refl 9220
law 9235
subst 9232 9220 1 9234 9236
refl 9227
law 9238
subst 9230 1 9220 9237 9239
= 0 9228
add0 59
law 9242
subst 9241 9227 59 9243 9239
subst 9226 9227 9221 9240 9244
= 9224 70
refl 9219
law 9247
subst 9246 2 0 1320 9248
subst 9225 59 9221 9245 9249
mp 9222 9223 9250
* 96 8682
= 9252 0
* 20 12
s 21
* 96 9255
= 9256 0
+ 68 20
* 96 21
+ 9259 96
= 9260 0
+ 71 20
* 96 20
+ 9263 8067
+ 9264 96
= 9265 0
+ 70 20
+ 69 9267
+ 8067 96
+ 9263 9269
+ 9263 0
= 9270 9271
* 96 9
= 0 9273
mulS 20 0
law 9275
refl 9214
law 9277
subst 9274 9214 9267 9276 9278
refl 9268
law 9280
subst 9272 9267 9214 9279 9281
+ 9264 0
+ 9263 8069
= 9283 9284
* 111 96
+ 9286 8
+ 9287 0
+ 9286 11
= 9288 9289
all 9290
spec 26 69 259
spec 9291 70 9292
spec 9285 20 9293
subst 9266 9268 9215 9282 9294
= 9260 8306
refl 9258
law 9297
subst 9296 68 71 259 9298
subst 9261 9262 9215 9295 9299
mulS 20 11
law 9301
subst 9257 9258 9215 9300 9302
* 96 0
= 9252 9304
addS 8 0
law 9306
refl 9213
law 9308
subst 9305 8668 12 9307 9309
subst 9253 9254 9215 9303 9310
intro 9311
gen 9312
mp 9218 9251 9313
gen 9314
gen 9315
mp 75 9212 9316
intro 9317
* 8 147
* 147 8
= 9319 9320
imp 65 9321
all 9322
* 0 1
= 9324 51
ind 65
= 9220 0
= 0 413
refl 51
law 9329
subst 9328 51 1 1881 9330
mul0 0
law 9332
subst 9327 1 51 9331 9333
mp 9325 9326 9334
* 20 9
= 9336 0
+ 59 8
+ 69 20
= 9339 0
+ 64 8
* 9 20
= 0 9342
spec 62 0 259
spec 61 8 9344
refl 9320
law 9346
subst 9343 9320 9341 9345 9347
= 9339 45
refl 9338
law 9350
subst 9349 59 64 259 9351
subst 9340 9341 9320 9348 9352
mulS 8 0
law 9354
subst 9337 9338 9320 9353 9355
intro 9356
gen 9357
mp 9323 9335 9358
gen 9359
mp 67 9318 9360
intro 9361
* 9 147
+ 9319 147
= 9363 9364
imp 61 9365
all 9366
* 147 1
+ 9324 1
= 9368 9369
ind 61
* 9 1
= 9372 0
+ 9220 1
= 0 9374
add0 9324
law 9376
refl 9369
law 9378
subst 9375 9369 9324 9377 9379
= 0 9220
refl 9324
law 9382
subst 9381 9324 1 9333 9383
subst 2540 9324 9369 9380 9384
mul0 147
law 9386
subst 9373 1 9369 9385 9387
mp 9370 9371 9388
* 130 9
= 9390 0
+ 58 9
* 130 8
+ 9393 130
= 9394 0
+ 60 9
+ 69 8
+ 9397 130
= 9398 0
+ 60 8
s 9400
+ 9397 20
s 9402
= 9403 0
+ 9338 0
s 9405
+ 9339 8
s 9407
= 9408 0
+ 9338 147
+ 9339 9
= 9411 8670
= 0 9336
refl 9319
law 9414
subst 9413 9319 9338 9355 9415
refl 9410
law 9417
subst 9412 9338 9319 9416 9418
= 0 9411
addS 9338 0
law 9421
subst 9420 9410 9406 9422 9418
subst 9409 9410 9364 9419 9423
= 9403 147
+ 9397 0
+ 9229 8
= 9426 9427
+ 9263 8
+ 9429 0
+ 9271 8
= 9430 9431
all 9432
spec 32 59 259
spec 9433 0 9434
spec 9428 8 9435
refl 9401
law 9437
subst 9425 9400 9405 9436 9438
subst 9404 9406 9364 9424 9439
addS 60 8
law 9441
subst 9399 9401 9364 9440 9442
= 9394 8674
refl 9392
law 9445
subst 9444 58 60 259 9446
subst 9395 9396 9364 9443 9447
mulS 9 0
law 9449
subst 9391 9392 9364 9448 9450
intro 9451
gen 9452
mp 9367 9389 9453
gen 9454
mp 63 9362 9455
intro 9456
* 54 147
= 9458 147
imp 56 9459
all 9460
* 54 1
= 9462 1
ind 56
mul0 54
law 9465
mp 9463 9464 9466
* 54 9
= 9468 0
+ 396 54
= 9470 0
s 1010
+ 396 1
s 9473
= 9474 0
s 55
s 396
= 9477 147
refl 9476
law 9479
subst 9478 55 0 259 9480
= 9474 147
add0 55
law 9483
refl 9472
law 9485
subst 9482 1010 55 9484 9486
subst 9475 9476 147 9481 9487
addS 55 1
law 9489
subst 9471 9472 147 9488 9490
mulS 54 0
law 9492
subst 9469 703 147 9491 9493
intro 9494
gen 9495
mp 9461 9467 9496
mp 57 9457 9497
intro 9498
* 1 147
= 9500 1
imp 52 9501
all 9502
* 1 1
= 9504 1
ind 52
mul0 1
law 9507
mp 9505 9506 9508
* 1 9
= 9510 0
+ 413 1
= 9512 0
add0 51
law 9514
subst 9513 51 1 259 9515
mulS 1 0
law 9517
subst 9511 1264 1 9516 9518
intro 9519
gen 9520
mp 9503 9509 9521
mp 53 9499 9522
intro 9523
= 97 28
= 96 20
imp 9525 9526
= 112 11
imp 9528 3660
all 9529
spec 43 20 259
spec 9530 8 9531
spec 9527 0 9532
= 119 0
= 8781 0
subst 9535 16 11 8371 259
subst 9534 45 11 9536 8824
mp 39 9533 9537
intro 9538
gen 9539
gen 9540
gen 9541
mp 50 9524 9542
intro 9543
+ 20 147
= 9545 8668
imp 9546 40
imp 41 9547
all 9548
= 1955 2
imp 9550 88
ind 41
subst 9154 2 0 1320 259
subst 204 1955 0 9553 8689
intro 9554
mp 9551 9552 9555
= 8776 12
inj 28 11
law 9558
+ 96 9
= 9560 0
subst 9561 8668 12 9307 259
= 0 9560
addS 20 0
law 9564
refl 9545
law 9566
subst 9563 9545 8776 9565 9567
subst 8779 9545 12 9562 9568
mp 9557 9559 9569
mp 39 259 9570
intro 9571
intro 9572
gen 9573
mp 9549 9556 9574
gen 9575
gen 9576
mp 44 9544 9577
intro 9578
+ 96 21
= 9580 0
+ 205 8
= 9582 0
+ 8300 0
+ 8301 0
+ 20 97
= 9585 9586
spec 8954 20 8955
spec 9587 0 9588
= 9582 16
spec 8792 8 8793
refl 22
law 9592
subst 9590 21 8300 9591 9593
subst 9583 9584 34 9589 9594
= 0 9582
+ 96 28
= 3863 9597
= 9084 8997
all 9599
spec 26 20 259
spec 9600 8 9601
spec 9598 0 9602
subst 9596 22 23 9603 9593
subst 9581 22 34 9595 9604
gen 9605
gen 9606
gen 9607
mp 38 9579 9608
intro 9609
+ 20 16
+ 119 20
= 0 9612
spec 9600 0 9601
spec 8953 8 9614
refl 29
law 9616
subst 9613 29 9611 9615 9617
= 9580 97
refl 23
law 9620
subst 9619 11 16 8699 9621
subst 9581 9611 29 9618 9622
subst 9583 23 29 9623 9603
gen 9624
gen 9625
gen 9626
mp 33 9610 9627
intro 9628
+ 21 147
+ 20 8668
= 9630 9631
imp 24 9632
all 9633
+ 11 1
+ 8 2
= 9635 9636
ind 24
+ 21 1
= 9639 0
= 21 28
= 0 1955
refl 2
law 9643
subst 9642 2 0 1320 9644
refl 11
law 9646
subst 9641 0 2 9645 9647
add0 11
law 9649
subst 9640 11 9636 9648 9650
mp 9637 9638 9651
+ 205 9
= 9653 0
s 22
s 9582
= 9656 0
s 23
s 9580
= 9659 0
+ 20 12
+ 96 9255
= 9662 97
= 0 8682
subst 9664 8668 12 9307 8745
refl 9661
law 9666
subst 9663 12 8668 9665 9667
= 0 9662
addS 20 11
law 9670
subst 9669 9661 9658 9671 9667
subst 9660 9661 9631 9668 9672
= 9656 147
refl 9655
law 9675
subst 9674 22 23 259 9676
subst 9657 9658 9631 9673 9677
addS 21 0
law 9679
subst 9654 9655 9631 9678 9680
intro 9681
gen 9682
mp 9634 9652 9683
gen 9684
gen 9685
mp 27 9629 9686
intro 9687
+ 147 8
= 8668 9689
imp 17 9690
all 9691
= 2 5
ind 17
= 0 1949
refl 5
law 9696
subst 9695 5 0 8263 9697
subst 9152 0 5 9698 1320
mp 9693 9694 9699
= 9255 0
s 16
+ 9 20
= 0 9703
spec 14 0 259
spec 13 8 9705
refl 9689
law 9707
subst 9704 9689 9702 9706 9708
= 9255 147
refl 12
law 9711
subst 9710 11 16 259 9712
subst 9701 9702 9689 9709 9713
subst 8683 12 9689 9714 9307
intro 9715
gen 9716
mp 9692 9700 9717
gen 9718
mp 19 9688 9719
intro 9720
+ 9 147
s 8668
= 9722 9723
imp 13 9724
all 9725
+ 147 1
= 9727 8283
ind 13
+ 9 1
= 9730 0
subst 8635 0 2 9645 8657
add0 147
law 9733
subst 9731 147 8283 9732 9734
mp 9728 9729 9735
+ 130 9
= 9737 0
s 10
s 8684
= 9740 0
s 12
s 9255
= 9743 147
refl 9742
law 9745
subst 9744 12 8668 9665 9746
= 9740 147
refl 9739
law 9749
subst 9748 10 12 259 9750
subst 9741 9742 9723 9747 9751
addS 9 0
law 9753
subst 9738 9739 9723 9752 9754
intro 9755
gen 9756
mp 9726 9736 9757
gen 9758
mp 15 9721 9759
intro 9760
+ 1 147
= 9762 147
imp 6 9763
all 9764
ind 6
mp 909 9766 1326
+ 1 9
= 9768 0
s 5
s 1949
= 9771 147
refl 9770
law 9773
subst 9772 5 0 259 9774
addS 1 0
law 9776
subst 9769 9770 147 9775 9777
intro 9778
gen 9779
mp 9765 9767 9780
mp 7 9761 9781
intro 9782
gen 1320
mp 4 9783 9784"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n1 + (Nat.succ 0)) + n3) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((n2 + (Nat.succ 0)) + n5) = n0) → False)) → False) → (((n2 + (Nat.succ 0)) + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = (n2 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ n2) + n5) = n0) → False)) → False) → (((((n3 = n2) → False) → ((n1 = n4) → False)) → ((((n1 = n4) → False) → ((n3 = n2) → False)) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (((n1 + (Nat.succ 0)) + n3) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n1 + (Nat.succ 0)))) → (n3 = 0))) → ((((∃ n5 : Nat, (((n2 + (Nat.succ 0)) + n5) = n0)) → (((n2 + (Nat.succ 0)) + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = (n2 + (Nat.succ 0)))) → (n4 = 0))) → ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ n2) + n5) = n0)) → (((((n3 = n2) → False) → ((n1 = n4) → False)) → (((n1 = n4) → False) ∧ (n3 = n2))) → False)))))))))) :=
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
