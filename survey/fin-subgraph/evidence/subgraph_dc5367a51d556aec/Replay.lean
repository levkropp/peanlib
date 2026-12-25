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
v n3
+ 6 2
= 5 7
bot
imp 8 9
all 10
imp 11 9
v n1
+ 13 2
+ 14 4
= 15 3
imp 12 16
+ 7 4
= 18 3
imp 19 9
all 20
imp 21 9
= 4 1
imp 22 23
imp 24 9
imp 17 25
imp 26 9
s 0
+ 28 4
= 29 7
imp 30 9
all 31
imp 32 9
+ 13 4
= 34 0
imp 33 35
imp 27 36
all 37
all 38
all 39"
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
+ 96 54
= 11 245
imp 246 83
all 247
imp 248 83
+ 20 54
+ 250 0
= 251 245
imp 252 83
all 253
imp 254 83
+ 8 54
+ 256 0
= 257 250
imp 255 258
+ 245 0
= 260 250
imp 261 83
all 262
imp 263 83
imp 264 145
= 97 21
imp 266 83
all 267
imp 268 83
= 22 96
imp 270 83
all 271
imp 272 83
+ 205 0
= 274 8
imp 275 83
all 276
imp 277 83
= 11 205
imp 279 83
all 280
imp 281 83
= 21 0
imp 282 283
imp 278 284
hyp
spec 173 11 286
spec 285 20 287
s 96
+ 289 0
= 290 21
imp 291 83
all 292
imp 293 83
imp 294 83
s 111
+ 296 0
= 297 8
imp 298 83
all 299
imp 300 83
imp 301 83
= 11 111
imp 303 83
all 304
imp 305 83
imp 302 306
spec 201 20 286
spec 307 11 308
+ 245 21
s 310
+ 311 0
= 312 310
imp 313 83
all 314
imp 315 83
+ 250 11
spec 143 317 286
+ 250 8
+ 319 289
+ 320 0
= 321 310
imp 322 83
all 323
imp 324 83
= 312 320
imp 326 83
all 327
imp 328 83
+ 111 54
+ 330 205
s 331
+ 332 0
+ 245 20
+ 334 296
= 333 335
imp 336 83
all 337
imp 338 83
+ 335 0
= 340 8
imp 341 83
all 342
imp 343 83
= 333 8
imp 345 83
all 346
imp 347 83
imp 344 348
imp 339 349
+ 224 54
+ 351 227
s 352
+ 353 0
= 354 20
imp 355 83
all 356
imp 357 83
= 354 8
imp 359 83
all 360
imp 361 83
imp 92 362
imp 358 363
all 364
+ 257 130
s 317
spec 109 367 286
spec 365 366 368
spec 350 317 369
+ 367 1
= 371 366
spec 327 1 286
+ 311 1
= 374 0
* 54 8
* 54 20
s 54
+ 377 378
+ 376 379
+ 55 380
= 0 320
= 320 0
+ 216 54
+ 376 384
+ 55 385
* 1 8
+ 377 54
+ 387 388
+ 51 389
+ 386 390
+ 385 389
= 392 380
+ 54 1
= 394 54
* 1 96
+ 396 54
+ 377 397
* 54 96
+ 399 54
+ 216 400
+ 398 401
+ 399 378
+ 377 403
= 402 404
+ 55 398
+ 51 401
+ 406 407
+ 55 404
= 408 409
imp 405 410
imp 395 411
* 1 111
+ 413 54
+ 399 414
* 54 111
+ 416 54
+ 396 417
+ 415 418
= 419 8
+ 55 415
+ 51 418
+ 421 422
+ 55 8
= 423 424
imp 420 425
imp 395 426
all 427
= 394 20
* 1 224
+ 430 54
+ 416 431
* 54 224
+ 433 54
+ 413 434
+ 432 435
= 436 8
+ 55 432
+ 51 435
+ 438 439
= 440 234
imp 437 441
imp 429 442
all 443
all 444
* 1 223
+ 446 54
+ 433 447
+ 448 96
= 449 8
+ 55 448
+ 51 96
+ 451 452
= 453 234
imp 450 454
imp 429 455
all 456
all 457
all 458
+ 55 111
+ 460 452
= 461 234
imp 228 462
imp 429 463
all 464
all 465
all 466
all 467
+ 54 224
= 469 20
+ 460 232
= 471 234
imp 228 472
imp 470 473
all 474
all 475
all 476
all 477
all 478
spec 243 54 286
spec 479 1 480
spec 468 385 481
spec 459 389 482
spec 445 54 483
spec 428 380 484
spec 412 0 485
spec 3 54 286
mp 395 486 487
+ 384 388
= 489 379
+ 397 400
= 491 403
+ 55 397
+ 51 400
+ 493 494
+ 55 403
= 495 496
imp 492 497
imp 395 498
+ 414 417
= 500 8
+ 55 414
+ 51 417
+ 502 503
= 504 424
imp 501 505
imp 395 506
all 507
+ 431 434
= 509 8
+ 55 431
+ 51 434
+ 511 512
= 513 234
imp 510 514
imp 429 515
all 516
all 517
+ 447 96
= 519 8
+ 55 447
+ 521 452
= 522 234
imp 520 523
imp 429 524
all 525
all 526
all 527
spec 468 384 481
spec 528 388 529
spec 518 54 530
spec 508 379 531
spec 499 8 532
mp 395 533 487
+ 54 54
= 535 378
+ 1 54
= 537 54
+ 51 54
+ 55 54
+ 539 540
+ 55 378
= 541 542
imp 536 543
imp 538 544
= 535 8
= 541 424
imp 546 547
imp 538 548
all 549
= 537 20
= 541 234
imp 546 552
imp 551 553
all 554
all 555
+ 54 96
= 557 8
+ 55 96
+ 539 559
= 560 234
imp 558 561
imp 551 562
all 563
all 564
all 565
+ 51 111
+ 567 559
= 568 234
imp 228 569
imp 551 570
all 571
all 572
all 573
all 574
+ 1 224
= 576 20
+ 567 232
= 578 234
imp 228 579
imp 577 580
all 581
all 582
all 583
all 584
all 585
spec 243 1 286
spec 586 54 587
spec 575 54 588
spec 566 54 589
spec 556 54 590
spec 550 378 591
spec 545 20 592
spec 6 54 286
mp 538 593 594
= 535 0
s 394
= 597 147
refl 597
law 599
subst 598 394 54 487 600
addS 54 1
law 602
subst 596 597 378 601 603
mp 536 595 604
mp 490 534 605
mp 393 488 606
= 130 390
= 257 386
+ 376 398
= 319 610
= 289 0
+ 610 0
= 320 613
imp 612 614
imp 611 615
= 334 8
= 296 0
= 335 11
imp 618 619
imp 617 620
all 621
+ 330 96
= 623 8
+ 623 20
= 625 11
imp 204 626
imp 624 627
all 628
all 629
spec 211 257 286
spec 630 130 631
spec 622 386 632
spec 616 390 633
= 319 0
+ 51 385
+ 216 1
+ 387 637
+ 55 638
+ 636 639
+ 385 638
= 641 385
+ 396 1
+ 216 643
+ 398 644
= 645 398
+ 51 398
+ 55 644
+ 647 648
= 649 406
imp 646 650
imp 538 651
+ 413 1
+ 396 653
+ 415 654
= 655 8
+ 51 415
+ 55 654
+ 657 658
= 659 424
imp 656 660
imp 538 661
all 662
+ 430 1
+ 413 664
+ 432 665
= 666 8
+ 51 432
+ 55 665
+ 668 669
= 670 234
imp 667 671
imp 551 672
all 673
all 674
+ 51 448
+ 676 559
= 677 234
imp 450 678
imp 551 679
all 680
all 681
all 682
spec 575 385 588
spec 683 638 684
spec 675 54 685
spec 663 385 686
spec 652 0 687
mp 538 688 594
+ 384 637
= 690 384
+ 397 643
= 692 397
+ 51 643
+ 493 694
= 695 493
imp 693 696
imp 395 697
+ 414 653
= 699 8
+ 51 653
+ 502 701
= 702 424
imp 700 703
imp 395 704
all 705
+ 431 664
= 707 8
+ 51 664
+ 511 709
= 710 234
imp 708 711
imp 429 712
all 713
all 714
spec 528 637 529
spec 715 54 716
spec 706 384 717
spec 698 8 718
mp 395 719 487
+ 1 1
= 721 1
+ 51 1
+ 539 723
= 724 539
imp 395 725
imp 722 726
= 394 8
+ 51 8
= 724 729
imp 728 730
imp 722 731
all 732
= 721 20
= 724 234
imp 728 735
imp 734 736
all 737
all 738
+ 539 452
= 740 234
imp 558 741
imp 734 742
all 743
all 744
all 745
+ 567 452
= 747 234
imp 228 748
imp 734 749
all 750
all 751
all 752
all 753
spec 586 1 587
spec 754 54 755
spec 746 1 756
spec 739 1 757
spec 733 54 758
spec 727 20 759
spec 3 1 286
mp 722 760 761
mp 395 762 487
mp 691 720 763
mp 642 689 764
= 0 639
= 256 636
+ 387 398
= 250 768
+ 768 0
= 319 770
imp 88 771
imp 769 772
= 245 8
= 334 11
imp 204 775
imp 774 776
all 777
= 330 8
+ 330 20
= 780 11
imp 204 781
imp 779 782
all 783
all 784
spec 211 256 286
spec 785 0 786
spec 778 636 787
spec 773 639 788
= 250 0
+ 376 637
+ 51 791
+ 387 384
+ 51 793
+ 792 794
+ 791 793
= 796 385
+ 377 643
+ 216 397
+ 798 799
= 800 398
+ 51 798
+ 51 799
+ 802 803
= 804 647
imp 801 805
imp 722 806
+ 399 653
+ 396 414
+ 808 809
= 810 8
+ 51 808
+ 51 809
+ 812 813
= 814 729
imp 811 815
imp 722 816
all 817
+ 416 664
+ 413 431
+ 819 820
= 821 8
+ 51 819
+ 51 820
+ 823 824
= 825 234
imp 822 826
imp 734 827
all 828
all 829
+ 446 1
+ 433 831
+ 832 96
= 833 8
+ 51 832
+ 835 452
= 836 234
imp 834 837
imp 734 838
all 839
all 840
all 841
spec 754 791 755
spec 842 793 843
spec 830 1 844
spec 818 385 845
spec 807 0 846
mp 722 847 761
+ 637 384
= 849 384
+ 643 397
= 851 397
+ 55 643
+ 51 397
+ 853 854
= 855 493
imp 852 856
imp 395 857
+ 653 414
= 859 8
+ 55 653
+ 51 414
+ 861 862
= 863 424
imp 860 864
imp 395 865
all 866
+ 664 431
= 868 8
+ 55 664
+ 51 431
+ 870 871
= 872 234
imp 869 873
imp 429 874
all 875
all 876
+ 831 96
= 878 8
+ 55 831
+ 880 452
= 881 234
imp 879 882
imp 429 883
all 884
all 885
all 886
spec 468 637 481
spec 887 384 888
spec 877 54 889
spec 867 384 890
spec 858 8 891
mp 395 892 487
+ 723 539
= 894 539
imp 538 895
imp 722 896
= 537 8
= 894 729
imp 898 899
imp 722 900
all 901
= 894 234
imp 898 903
imp 734 904
all 905
all 906
+ 1 96
= 908 8
+ 723 452
= 910 234
imp 909 911
imp 734 912
all 913
all 914
all 915
spec 754 1 755
spec 916 54 917
spec 907 1 918
spec 902 54 919
spec 897 20 920
mp 722 921 761
mp 538 922 594
mp 850 893 923
mp 797 848 924
= 54 794
= 8 792
+ 387 798
= 20 928
= 54 0
+ 928 0
= 250 931
imp 930 932
imp 929 933
= 245 11
imp 930 935
imp 203 936
all 937
= 111 8
= 117 11
imp 204 940
imp 939 941
all 942
all 943
spec 211 8 286
spec 944 54 945
spec 938 792 946
spec 934 794 947
= 0 928
= 928 0
+ 1 8
spec 6 8 286
+ 1 791
+ 1 798
= 954 5
= 798 0
+ 8 1
add0 8
law 958
+ 8 637
+ 20 643
= 961 28
= 643 0
add0 1
law 964
= 643 2
spec 52 20 286
refl 637
law 968
subst 966 216 1 967 969
subst 963 721 1 965 970
refl 960
law 972
subst 962 637 1 971 973
+ 0 643
= 798 975
spec 56 8 286
refl 791
law 978
subst 976 376 8 977 979
subst 956 960 957 974 980
subst 956 957 8 959 981
refl 953
law 983
subst 955 791 8 982 984
+ 0 798
= 928 986
spec 52 0 286
refl 792
law 989
subst 987 51 1 988 990
subst 950 953 951 985 991
subst 950 951 8 952 992
subst 949 792 8 993 990
mp 927 948 994
= 54 793
+ 387 0
= 54 997
imp 930 998
spec 221 0 286
spec 220 54 1000
spec 999 793 1001
= 54 384
= 54 217
imp 930 1004
+ 396 0
= 8 1006
imp 88 1007
all 1008
spec 221 8 286
spec 1009 54 1010
spec 1005 384 1011
= 54 54
= 54 1006
imp 930 1014
+ 413 0
= 8 1016
imp 88 1017
all 1018
spec 221 20 286
spec 1019 54 1020
spec 1015 54 1021
refl 54
law 1023
mp 1013 1022 1024
mp 1003 1012 1025
mp 996 1002 1026
mp 926 995 1027
subst 790 795 636 925 1028
mp 767 789 1029
+ 376 644
= 0 1031
= 1031 0
add0 0
law 1034
+ 0 638
+ 8 644
= 1037 11
= 644 0
+ 1 637
+ 1 643
= 1041 5
refl 1040
law 1043
subst 1042 637 1 971 1044
= 644 975
spec 52 8 286
refl 638
law 1048
subst 1046 387 1 1047 1049
subst 1039 1040 721 1045 1050
subst 1039 721 1 965 1051
refl 1036
law 1053
subst 1038 638 1 1052 1054
+ 0 644
= 1031 1056
spec 56 0 286
refl 639
law 1059
subst 1057 55 0 1058 1060
subst 1033 1036 2 1055 1061
subst 1033 2 0 1035 1062
subst 1032 639 0 1063 1060
mp 766 1030 1064
subst 635 640 386 765 1065
mp 609 634 1066
+ 54 20
= 557 0
+ 377 1
+ 387 1070
+ 51 1071
+ 794 1072
+ 793 1071
= 1074 389
+ 399 1
+ 216 1076
+ 799 1077
= 1078 401
+ 51 1077
+ 803 1080
= 1081 407
imp 1079 1082
imp 722 1083
+ 416 1
+ 396 1085
+ 809 1086
= 1087 8
+ 51 1086
+ 813 1089
= 1090 729
imp 1088 1091
imp 722 1092
all 1093
+ 433 1
+ 413 1095
+ 820 1096
= 1097 8
+ 51 1096
+ 824 1099
= 1100 234
imp 1098 1101
imp 734 1102
all 1103
all 1104
+ 430 447
+ 1106 96
= 1107 8
+ 51 1106
+ 1109 452
= 1110 234
imp 1108 1111
imp 734 1112
all 1113
all 1114
all 1115
spec 754 793 755
spec 1116 1071 1117
spec 1105 1 1118
spec 1094 389 1119
spec 1084 0 1120
mp 722 1121 761
+ 384 1070
= 1123 388
+ 397 1076
= 1125 400
+ 51 1076
+ 854 1127
= 1128 494
imp 1126 1129
imp 722 1130
+ 414 1085
= 1132 8
+ 51 1085
+ 862 1134
= 1135 729
imp 1133 1136
imp 722 1137
all 1138
+ 431 1095
= 1140 8
+ 51 1095
+ 871 1142
= 1143 234
imp 1141 1144
imp 734 1145
all 1146
all 1147
+ 51 447
+ 1149 452
= 1150 234
imp 520 1151
imp 734 1152
all 1153
all 1154
all 1155
spec 754 384 755
spec 1156 1070 1157
spec 1148 1 1158
spec 1139 388 1159
spec 1131 8 1160
mp 722 1161 761
+ 55 1
+ 539 1163
= 1164 540
imp 395 1165
imp 538 1166
= 1164 424
imp 728 1168
imp 538 1169
all 1170
= 1164 234
imp 728 1172
imp 551 1173
all 1174
all 1175
spec 566 1 589
spec 1176 54 1177
spec 1171 54 1178
spec 1167 20 1179
mp 538 1180 594
mp 395 1181 487
mp 1124 1162 1182
mp 1075 1122 1183
= 20 1072
+ 387 799
= 54 1186
= 96 0
+ 1186 0
= 557 1189
imp 1188 1190
imp 1187 1191
= 54 8
= 111 0
+ 54 111
= 1195 11
imp 1194 1196
imp 1193 1197
all 1198
= 1068 11
imp 204 1200
imp 1193 1201
all 1202
all 1203
spec 211 54 286
spec 1204 20 1205
spec 1199 794 1206
spec 1192 1072 1207
mp 926 1208 1027
+ 387 1077
= 0 1210
= 1210 0
+ 1 20
spec 6 20 286
+ 1 1071
+ 1 1077
= 1216 5
= 1077 0
+ 1 1070
+ 1 1076
= 1220 5
= 1076 0
+ 20 1
add0 20
law 1224
= 1076 2
spec 56 20 286
refl 1070
law 1228
subst 1226 377 20 1227 1229
subst 1222 1223 20 1225 1230
refl 1219
law 1232
subst 1221 1070 20 1231 1233
+ 0 1076
= 1077 1235
refl 1071
law 1237
subst 1236 387 1 1047 1238
subst 1218 1219 1213 1234 1239
subst 1218 1213 20 1214 1240
refl 1215
law 1242
subst 1217 1071 20 1241 1243
+ 0 1077
= 1210 1245
refl 1072
law 1247
subst 1246 51 1 988 1248
subst 1212 1215 1213 1244 1249
subst 1212 1213 20 1214 1250
subst 1211 1072 20 1251 1248
mp 1185 1209 1252
subst 1069 1073 390 1184 1253
spec 214 20 286
subst 612 1068 390 1254 1255
mp 608 1067 1256
subst 383 391 381 607 1257
refl 366
law 1259
subst 382 366 381 1258 1260
+ 51 638
+ 381 1262
+ 380 638
= 1264 380
+ 404 644
= 1266 404
+ 51 644
+ 409 1268
= 1269 409
imp 1267 1270
imp 395 1271
+ 416 378
+ 399 1273
+ 1274 654
= 1275 8
+ 55 1274
+ 51 654
+ 1277 1278
= 1279 424
imp 1276 1280
imp 395 1281
all 1282
+ 433 378
+ 416 1284
+ 1285 665
= 1286 8
+ 55 1285
+ 51 665
+ 1288 1289
= 1290 234
imp 1287 1291
imp 429 1292
all 1293
all 1294
* 54 223
+ 1296 378
+ 433 1297
+ 1298 96
= 1299 8
+ 55 1298
+ 1301 452
= 1302 234
imp 1300 1303
imp 429 1304
all 1305
all 1306
all 1307
spec 468 380 481
spec 1308 638 1309
spec 1295 54 1310
spec 1283 380 1311
spec 1272 0 1312
mp 395 1313 487
+ 379 637
= 1315 379
+ 403 643
= 1317 403
+ 496 694
= 1319 496
imp 1318 1320
imp 395 1321
+ 1273 653
= 1323 8
+ 55 1273
+ 1325 701
= 1326 424
imp 1324 1327
imp 395 1328
all 1329
+ 1284 664
= 1331 8
+ 55 1284
+ 1333 709
= 1334 234
imp 1332 1335
imp 429 1336
all 1337
all 1338
+ 1297 96
= 1340 8
+ 55 1297
+ 1342 452
= 1343 234
imp 1341 1344
imp 429 1345
all 1346
all 1347
all 1348
spec 468 379 481
spec 1349 637 1350
spec 1339 54 1351
spec 1330 379 1352
spec 1322 8 1353
mp 395 1354 487
+ 378 1
= 1356 378
+ 542 723
= 1358 542
imp 1357 1359
imp 395 1360
= 1356 8
= 1358 424
imp 1362 1363
imp 395 1364
all 1365
= 1358 234
imp 1362 1367
imp 429 1368
all 1369
all 1370
+ 378 96
= 1372 8
+ 542 452
= 1374 234
imp 1373 1375
imp 429 1376
all 1377
all 1378
all 1379
spec 468 378 481
spec 1380 1 1381
spec 1371 54 1382
spec 1366 378 1383
spec 1361 20 1384
mp 395 1385 487
spec 3 378 286
mp 1357 1386 1387
mp 1316 1355 1388
mp 1265 1314 1389
= 1 1262
= 367 381
+ 376 404
= 311 1393
= 1 0
+ 1393 0
= 374 1396
imp 1395 1397
imp 1394 1398
= 332 8
+ 332 1
= 1401 11
imp 1395 1402
imp 1400 1403
all 1404
= 353 8
+ 353 20
= 1407 11
imp 204 1408
imp 1406 1409
all 1410
all 1411
spec 211 367 286
spec 1412 1 1413
spec 1405 381 1414
spec 1399 1262 1415
= 311 0
+ 54 317
+ 54 310
= 1419 0
+ 376 388
+ 55 1421
+ 794 1422
+ 793 1421
= 1424 380
+ 377 400
+ 799 1426
= 1427 404
+ 55 1426
+ 803 1429
= 1430 409
imp 1428 1431
imp 538 1432
+ 399 417
+ 809 1434
= 1435 8
+ 55 1434
+ 813 1437
= 1438 424
imp 1436 1439
imp 538 1440
all 1441
+ 416 434
+ 820 1443
= 1444 8
+ 55 1443
+ 824 1446
= 1447 234
imp 1445 1448
imp 551 1449
all 1450
all 1451
+ 1109 559
= 1453 234
imp 1108 1454
imp 551 1455
all 1456
all 1457
all 1458
spec 575 793 588
spec 1459 1421 1460
spec 1452 54 1461
spec 1442 380 1462
spec 1433 0 1463
mp 538 1464 594
+ 55 400
+ 854 1466
= 1467 496
imp 492 1468
imp 538 1469
+ 55 417
+ 862 1471
= 1472 424
imp 501 1473
imp 538 1474
all 1475
+ 55 434
+ 871 1477
= 1478 234
imp 510 1479
imp 551 1480
all 1481
all 1482
+ 1149 559
= 1484 234
imp 520 1485
imp 551 1486
all 1487
all 1488
all 1489
spec 575 384 588
spec 1490 388 1491
spec 1483 54 1492
spec 1476 379 1493
spec 1470 8 1494
mp 538 1495 594
mp 490 1496 605
mp 1425 1465 1497
= 317 1422
= 310 0
= 1419 1189
imp 1500 1501
imp 1187 1502
= 331 0
+ 54 331
= 1505 11
imp 1504 1506
imp 1193 1507
all 1508
spec 1204 317 1205
spec 1509 794 1510
spec 1503 1422 1511
mp 926 1512 1027
+ 55 791
+ 390 1514
+ 389 791
= 1516 1421
+ 401 798
= 1518 1426
+ 55 798
+ 407 1520
= 1521 1429
imp 1519 1522
imp 538 1523
+ 418 808
= 1525 8
+ 55 808
+ 422 1527
= 1528 424
imp 1526 1529
imp 538 1530
all 1531
+ 435 819
= 1533 8
+ 55 819
+ 439 1535
= 1536 234
imp 1534 1537
imp 551 1538
all 1539
all 1540
+ 1296 54
+ 430 1542
+ 1543 96
= 1544 8
+ 51 1543
+ 1546 559
= 1547 234
imp 1545 1548
imp 551 1549
all 1550
all 1551
all 1552
spec 575 389 588
spec 1553 791 1554
spec 1541 54 1555
spec 1532 1421 1556
spec 1524 0 1557
mp 538 1558 594
+ 388 637
= 1560 388
+ 400 643
= 1562 400
+ 494 853
= 1564 1466
imp 1563 1565
imp 538 1566
+ 417 653
= 1568 8
+ 503 861
= 1570 424
imp 1569 1571
imp 538 1572
all 1573
+ 434 664
= 1575 8
+ 512 870
= 1577 234
imp 1576 1578
imp 551 1579
all 1580
all 1581
+ 1542 96
= 1583 8
+ 51 1542
+ 1585 559
= 1586 234
imp 1584 1587
imp 551 1588
all 1589
all 1590
all 1591
spec 575 388 588
spec 1592 637 1593
spec 1582 54 1594
spec 1574 388 1595
spec 1567 8 1596
mp 538 1597 594
+ 540 723
= 1599 540
imp 395 1600
imp 395 1601
= 1599 424
imp 728 1603
imp 395 1604
all 1605
= 1599 234
imp 728 1607
imp 429 1608
all 1609
all 1610
+ 540 452
= 1612 234
imp 558 1613
imp 429 1614
all 1615
all 1616
all 1617
spec 468 54 481
spec 1618 1 1619
spec 1611 54 1620
spec 1606 54 1621
spec 1602 20 1622
mp 395 1623 487
mp 395 1624 487
mp 1561 1598 1625
mp 1517 1559 1626
= 11 1514
= 250 390
+ 387 401
= 245 1630
+ 1630 0
= 310 1632
imp 283 1633
imp 1631 1634
= 205 0
= 331 11
imp 1636 1637
imp 779 1638
all 1639
= 351 8
+ 351 20
= 1642 11
imp 204 1643
imp 1641 1644
all 1645
all 1646
spec 211 250 286
spec 1647 11 1648
spec 1640 390 1649
spec 1635 1514 1650
= 245 0
+ 1072 794
+ 1071 793
= 1654 389
+ 1077 799
= 1656 401
+ 1080 803
= 1658 407
imp 1657 1659
imp 722 1660
+ 1086 809
= 1662 8
+ 1089 813
= 1664 729
imp 1663 1665
imp 722 1666
all 1667
+ 1096 820
= 1669 8
+ 1099 824
= 1671 234
imp 1670 1672
imp 734 1673
all 1674
all 1675
+ 1296 1
+ 430 1677
+ 1678 96
= 1679 8
+ 51 1678
+ 1681 452
= 1682 234
imp 1680 1683
imp 734 1684
all 1685
all 1686
all 1687
spec 754 1071 755
spec 1688 793 1689
spec 1676 1 1690
spec 1668 389 1691
spec 1661 0 1692
mp 722 1693 761
+ 1070 384
= 1695 388
+ 1076 397
= 1697 400
+ 1127 854
= 1699 494
imp 1698 1700
imp 722 1701
+ 1085 414
= 1703 8
+ 1134 862
= 1705 729
imp 1704 1706
imp 722 1707
all 1708
+ 1095 431
= 1710 8
+ 1142 871
= 1712 234
imp 1711 1713
imp 734 1714
all 1715
all 1716
+ 1677 96
= 1718 8
+ 51 1677
+ 1720 452
= 1721 234
imp 1719 1722
imp 734 1723
all 1724
all 1725
all 1726
spec 754 1070 755
spec 1727 384 1728
spec 1717 1 1729
spec 1709 388 1730
spec 1702 8 1731
mp 722 1732 761
+ 1163 539
= 1734 540
imp 538 1735
imp 395 1736
= 1734 424
imp 898 1738
imp 395 1739
all 1740
= 1734 234
imp 898 1742
imp 429 1743
all 1744
all 1745
+ 1163 452
= 1747 234
imp 909 1748
imp 429 1749
all 1750
all 1751
all 1752
spec 468 1 481
spec 1753 54 1754
spec 1746 54 1755
spec 1741 54 1756
spec 1737 20 1757
mp 395 1758 487
mp 538 1759 594
mp 1696 1733 1760
mp 1655 1694 1761
= 96 1210
+ 1210 0
= 245 1764
imp 930 1765
imp 1763 1766
= 330 11
imp 930 1768
imp 939 1769
all 1770
= 224 8
+ 224 20
= 1773 11
imp 204 1774
imp 1772 1775
all 1776
all 1777
spec 211 20 286
spec 1778 54 1779
spec 1771 1072 1780
spec 1767 794 1781
mp 1185 1782 1252
mp 926 1783 1027
subst 1652 1653 390 1762 1784
mp 1629 1651 1785
+ 792 639
+ 791 638
= 1788 791
+ 798 644
= 1790 798
+ 802 648
= 1792 1520
imp 1791 1793
imp 538 1794
+ 808 654
= 1796 8
+ 812 658
= 1798 424
imp 1797 1799
imp 538 1800
all 1801
+ 819 665
= 1803 8
+ 823 669
= 1805 234
imp 1804 1806
imp 551 1807
all 1808
all 1809
+ 835 559
= 1811 234
imp 834 1812
imp 551 1813
all 1814
all 1815
all 1816
spec 575 791 588
spec 1817 638 1818
spec 1810 54 1819
spec 1802 791 1820
spec 1795 0 1821
mp 538 1822 594
+ 637 637
= 1824 637
+ 643 643
= 1826 643
+ 853 694
= 1828 853
imp 1827 1829
imp 395 1830
+ 653 653
= 1832 8
+ 861 701
= 1834 424
imp 1833 1835
imp 395 1836
all 1837
+ 664 664
= 1839 8
+ 870 709
= 1841 234
imp 1840 1842
imp 429 1843
all 1844
all 1845
spec 887 637 888
spec 1846 54 1847
spec 1838 637 1848
spec 1831 8 1849
mp 395 1850 487
+ 723 723
= 1852 723
imp 722 1853
imp 722 1854
= 721 8
= 1852 729
imp 1856 1857
imp 722 1858
all 1859
= 1852 234
imp 1856 1861
imp 734 1862
all 1863
all 1864
spec 916 1 917
spec 1865 1 1866
spec 1860 1 1867
spec 1855 20 1868
mp 722 1869 761
mp 722 1870 761
mp 1825 1851 1871
mp 1789 1823 1872
= 21 931
imp 88 1874
imp 929 1875
spec 944 0 945
spec 209 792 1877
spec 1876 639 1878
mp 927 1879 994
mp 766 1880 1064
subst 283 1787 1514 1873 1881
mp 1628 1786 1882
subst 1500 1515 1422 1627 1883
mp 1499 1513 1884
subst 1420 1423 381 1498 1885
spec 214 317 286
subst 1417 1418 381 1886 1887
mp 1392 1416 1888
= 1 638
= 1 997
imp 1395 1891
spec 220 1 1000
spec 1892 638 1893
= 1 637
= 1 217
imp 1395 1896
spec 1009 1 1010
spec 1897 637 1898
= 1 1
= 1 1006
imp 1395 1901
spec 1019 1 1020
spec 1902 1 1903
refl 1
law 1905
mp 1900 1904 1906
mp 1895 1899 1907
mp 1890 1894 1908
mp 1391 1889 1909
subst 375 1263 381 1390 1910
subst 375 381 366 1261 1911
mp 372 373 1912
intro 1913
mp 329 370 1914
+ 319 0
= 1916 245
imp 1917 83
all 1918
imp 1919 83
+ 334 0
= 1921 330
imp 1922 83
all 1923
imp 1924 83
+ 330 8
= 340 1926
imp 1927 83
all 1928
imp 1929 83
imp 301 1930
imp 1925 1931
+ 623 0
= 1933 351
imp 1934 83
all 1935
imp 1936 83
+ 625 0
+ 351 8
= 1938 1939
imp 1940 83
all 1941
imp 1942 83
imp 92 1943
imp 1937 1944
all 1945
+ 351 111
+ 1947 0
= 1948 96
imp 1949 83
all 1950
imp 1951 83
+ 1947 20
+ 1953 0
= 1954 119
imp 1955 83
all 1956
imp 1957 83
imp 92 1958
imp 1952 1959
all 1960
all 1961
spec 128 257 286
spec 1962 250 1963
spec 1946 130 1964
spec 1932 11 1965
= 1921 8
imp 1967 83
all 1968
imp 1969 83
imp 635 1970
spec 94 257 286
spec 1971 250 1972
mp 258 1973 286
mp 1920 1966 1974
mp 294 1975 286
mp 325 1915 1976
mp 316 318 1977
intro 1978
mp 295 309 1979
mp 273 288 1980
s 21
+ 1982 0
= 1983 96
imp 1984 83
all 1985
imp 1986 83
imp 1987 83
s 205
+ 1989 0
= 1990 8
imp 1991 83
all 1992
imp 1993 83
imp 1994 83
imp 1995 282
spec 201 11 286
spec 1996 20 1997
+ 319 96
s 1999
+ 2000 0
= 2001 1999
imp 2002 83
all 2003
imp 2004 83
+ 257 20
spec 143 2006 286
+ 245 1982
+ 2008 0
= 2009 1999
imp 2010 83
all 2011
imp 2012 83
= 2001 2008
imp 2014 83
all 2015
imp 2016 83
+ 334 111
s 2018
+ 2019 0
+ 330 1989
= 2020 2021
imp 2022 83
all 2023
imp 2024 83
+ 2021 0
= 2026 8
imp 2027 83
all 2028
imp 2029 83
= 2020 8
imp 2031 83
all 2032
imp 2033 83
imp 2030 2034
imp 2025 2035
+ 623 224
s 2037
+ 2038 0
= 2039 20
imp 2040 83
all 2041
imp 2042 83
= 2039 8
imp 2044 83
all 2045
imp 2046 83
imp 92 2047
imp 2043 2048
all 2049
+ 250 12
s 2006
spec 109 2052 286
spec 2050 2051 2053
spec 2036 2006 2054
+ 2052 1
= 2056 2051
spec 2015 1 286
+ 2000 1
= 2059 0
= 0 2008
= 2008 0
+ 390 386
+ 389 385
= 2064 380
+ 401 398
= 2066 404
+ 407 406
= 2068 409
imp 2067 2069
imp 538 2070
+ 418 415
= 2072 8
+ 422 421
= 2074 424
imp 2073 2075
imp 538 2076
all 2077
+ 435 432
= 2079 8
+ 439 438
= 2081 234
imp 2080 2082
imp 551 2083
all 2084
all 2085
spec 1553 385 1554
spec 2086 54 2087
spec 2078 380 2088
spec 2071 0 2089
mp 538 2090 594
+ 388 384
= 2092 379
+ 400 397
= 2094 403
+ 494 493
= 2096 496
imp 2095 2097
imp 538 2098
+ 417 414
= 2100 8
+ 503 502
= 2102 424
imp 2101 2103
imp 538 2104
all 2105
+ 434 431
= 2107 8
+ 512 511
= 2109 234
imp 2108 2110
imp 551 2111
all 2112
all 2113
spec 1592 384 1593
spec 2114 54 2115
spec 2106 379 2116
spec 2099 8 2117
mp 538 2118 594
+ 540 539
= 2120 542
imp 536 2121
imp 395 2122
= 2120 424
imp 546 2124
imp 395 2125
all 2126
= 2120 234
imp 546 2128
imp 429 2129
all 2130
all 2131
spec 1618 54 1619
spec 2132 54 2133
spec 2127 378 2134
spec 2123 20 2135
mp 395 2136 487
mp 536 2137 604
mp 2093 2119 2138
mp 2065 2091 2139
= 12 386
= 1982 0
= 2008 1632
imp 2142 2143
imp 1631 2144
= 1989 0
= 2021 11
imp 2146 2147
imp 779 2148
all 2149
spec 1647 12 1648
spec 2150 390 2151
spec 2145 386 2152
mp 1629 2153 1785
+ 54 11
+ 54 21
= 2156 0
+ 794 1514
+ 793 791
= 2159 385
+ 799 798
= 2161 398
+ 803 1520
= 2163 406
imp 2162 2164
imp 538 2165
+ 809 808
= 2167 8
+ 813 1527
= 2169 424
imp 2168 2170
imp 538 2171
all 2172
+ 820 819
= 2174 8
+ 824 1535
= 2176 234
imp 2175 2177
imp 551 2178
all 2179
all 2180
spec 1459 791 1460
spec 2181 54 2182
spec 2173 385 2183
spec 2166 0 2184
mp 538 2185 594
+ 854 853
= 2187 493
imp 693 2188
imp 538 2189
+ 862 861
= 2191 424
imp 700 2192
imp 538 2193
all 2194
+ 871 870
= 2196 234
imp 708 2197
imp 551 2198
all 2199
all 2200
spec 1490 637 1491
spec 2201 54 2202
spec 2195 384 2203
spec 2190 8 2204
mp 538 2205 594
mp 691 2206 763
mp 2160 2186 2207
= 2156 1189
imp 283 2209
imp 1187 2210
+ 54 205
= 2212 11
imp 1636 2213
imp 1193 2214
all 2215
spec 1204 11 1205
spec 2216 794 2217
spec 2211 1514 2218
mp 926 2219 1027
mp 1628 2220 1882
subst 2157 2158 386 2208 2221
spec 214 11 286
subst 2142 2155 386 2222 2223
mp 2141 2154 2224
subst 2062 2063 381 2140 2225
refl 2051
law 2227
subst 2061 2051 381 2226 2228
= 2052 381
= 2000 1393
= 2059 1396
imp 1395 2232
imp 2231 2233
= 2019 8
+ 2019 1
= 2236 11
imp 1395 2237
imp 2235 2238
all 2239
= 2038 8
+ 2038 20
= 2242 11
imp 204 2243
imp 2241 2244
all 2245
all 2246
spec 211 2052 286
spec 2247 1 2248
spec 2240 381 2249
spec 2234 1262 2250
= 2000 0
+ 54 2006
+ 54 1999
= 2254 0
= 2006 1422
= 1999 0
= 2254 1189
imp 2257 2258
imp 1187 2259
= 2018 0
+ 54 2018
= 2262 11
imp 2261 2263
imp 1193 2264
all 2265
spec 1204 2006 1205
spec 2266 794 2267
spec 2260 1422 2268
mp 926 2269 1027
+ 386 1072
+ 385 1071
= 2272 1421
+ 398 1077
= 2274 1426
+ 406 1080
= 2276 1429
imp 2275 2277
imp 395 2278
+ 415 1086
= 2280 8
+ 421 1089
= 2282 424
imp 2281 2283
imp 395 2284
all 2285
+ 432 1096
= 2287 8
+ 438 1099
= 2289 234
imp 2288 2290
imp 429 2291
all 2292
all 2293
spec 459 1071 482
spec 2294 54 2295
spec 2286 1421 2296
spec 2279 0 2297
mp 395 2298 487
+ 493 1127
= 2300 1466
imp 1126 2301
imp 395 2302
+ 502 1134
= 2304 424
imp 1133 2305
imp 395 2306
all 2307
+ 511 1142
= 2309 234
imp 1141 2310
imp 429 2311
all 2312
all 2313
spec 528 1070 529
spec 2314 54 2315
spec 2308 388 2316
spec 2303 8 2317
mp 395 2318 487
mp 1124 2319 1182
mp 2273 2299 2320
= 1999 613
imp 1188 2322
imp 611 2323
= 2018 11
imp 1194 2325
imp 617 2326
all 2327
spec 630 20 631
spec 2328 386 2329
spec 2324 1072 2330
mp 609 2331 1066
mp 1185 2332 1252
subst 2257 2271 1422 2321 2333
mp 2256 2270 2334
subst 2255 1423 381 1498 2335
spec 214 2006 286
subst 2252 2253 381 2336 2337
mp 2230 2251 2338
mp 1391 2339 1909
subst 2060 1263 381 1390 2340
subst 2060 381 2051 2229 2341
mp 2057 2058 2342
intro 2343
mp 2017 2055 2344
= 260 319
imp 2346 83
all 2347
imp 2348 83
+ 330 0
= 2350 334
imp 2351 83
all 2352
imp 2353 83
+ 334 8
= 2026 2355
imp 2356 83
all 2357
imp 2358 83
imp 1994 2359
imp 2354 2360
+ 351 0
= 2362 623
imp 2363 83
all 2364
imp 2365 83
+ 1642 0
+ 623 8
= 2367 2368
imp 2369 83
all 2370
imp 2371 83
imp 92 2372
imp 2366 2373
all 2374
+ 223 54
+ 2376 0
= 2377 96
imp 2378 83
all 2379
imp 2380 83
+ 2376 20
+ 2382 0
= 2383 119
imp 2384 83
all 2385
imp 2386 83
imp 92 2387
imp 2381 2388
all 2389
all 2390
spec 128 250 286
spec 2391 257 2392
spec 2375 12 2393
spec 2361 20 2394
= 250 257
= 2350 8
imp 2397 83
all 2398
imp 2399 83
imp 1652 2400
spec 94 250 286
spec 2401 257 2402
= 0 319
refl 257
law 2405
subst 2404 257 250 286 2406
mp 2396 2403 2407
mp 2349 2395 2408
mp 1987 2409 286
mp 2013 2345 2410
mp 2005 2007 2411
intro 2412
mp 1988 1998 2413
mp 269 1981 2414
intro 2415
s 245
+ 2417 0
= 2418 250
imp 2419 83
all 2420
imp 2421 83
imp 2422 83
s 330
+ 2424 0
= 2425 8
imp 2426 83
all 2427
imp 2428 83
imp 2429 83
= 11 330
imp 2431 83
all 2432
imp 2433 83
imp 2430 2434
spec 201 250 286
spec 2435 256 2436
+ 245 250
s 2438
+ 2439 0
= 2440 2438
imp 2441 83
all 2442
imp 2443 83
+ 250 256
spec 143 2445 286
+ 130 2417
+ 2447 0
= 2448 2438
imp 2449 83
all 2450
imp 2451 83
= 2440 2447
imp 2453 83
all 2454
imp 2455 83
+ 330 245
s 2457
+ 2458 0
+ 289 2424
= 2459 2460
imp 2461 83
all 2462
imp 2463 83
+ 2460 0
= 2465 8
imp 2466 83
all 2467
imp 2468 83
= 2459 8
imp 2470 83
all 2471
imp 2472 83
imp 2469 2473
imp 2464 2474
+ 351 330
s 2476
+ 2477 0
= 2478 20
imp 2479 83
all 2480
imp 2481 83
= 2478 8
imp 2483 83
all 2484
imp 2485 83
imp 92 2486
imp 2482 2487
all 2488
s 250
+ 9 2490
s 2445
spec 109 2492 286
spec 2489 2491 2493
spec 2475 2445 2494
+ 2492 1
= 2496 2491
spec 2454 1 286
+ 2439 1
= 2499 0
s 378
+ 377 2501
+ 376 2502
+ 51 2503
= 0 2447
= 2447 0
+ 387 379
+ 51 2507
+ 636 2508
+ 385 2507
= 2510 2503
+ 216 403
+ 398 2512
+ 399 2501
+ 377 2514
= 2513 2515
+ 51 2512
+ 647 2517
+ 51 2515
= 2518 2519
imp 2516 2520
imp 722 2521
+ 396 1273
+ 415 2523
= 2524 8
+ 51 2523
+ 657 2526
= 2527 729
imp 2525 2528
imp 722 2529
all 2530
+ 413 1284
+ 432 2532
= 2533 8
+ 51 2532
+ 668 2535
= 2536 234
imp 2534 2537
imp 734 2538
all 2539
all 2540
+ 676 452
= 2542 234
imp 450 2543
imp 734 2544
all 2545
all 2546
all 2547
spec 754 385 755
spec 2548 2507 2549
spec 2541 1 2550
spec 2531 2503 2551
spec 2522 0 2552
mp 722 2553 761
+ 384 379
= 2555 2502
+ 397 403
= 2557 2514
+ 51 403
+ 493 2559
+ 55 2514
= 2560 2561
imp 2558 2562
imp 395 2563
+ 414 1273
= 2565 8
+ 51 1273
+ 502 2567
= 2568 424
imp 2566 2569
imp 395 2570
all 2571
+ 431 1284
= 2573 8
+ 51 1284
+ 511 2575
= 2576 234
imp 2574 2577
imp 429 2578
all 2579
all 2580
spec 528 379 529
spec 2581 54 2582
spec 2572 2502 2583
spec 2564 8 2584
mp 395 2585 487
+ 54 378
= 2587 2501
+ 539 542
+ 55 2501
= 2589 2590
imp 2588 2591
imp 538 2592
= 2587 8
= 2589 424
imp 2594 2595
imp 538 2596
all 2597
= 2589 234
imp 2594 2599
imp 551 2600
all 2601
all 2602
spec 566 378 589
spec 2603 54 2604
spec 2598 2501 2605
spec 2593 20 2606
mp 538 2607 594
= 2587 0
+ 378 54
= 2610 0
s 1356
= 2612 147
refl 2612
law 2614
subst 2613 1356 378 1387 2615
addS 378 1
law 2617
subst 2611 2612 2501 2616 2618
+ 0 54
= 213 2620
spec 18 54 286
spec 2621 378 2622
subst 2609 2610 2501 2619 2623
mp 2588 2608 2624
mp 2556 2586 2625
mp 2511 2554 2626
= 2490 2508
= 9 636
= 130 768
= 2417 0
= 2447 770
imp 2631 2632
imp 2630 2633
= 289 8
= 2424 0
= 2460 11
imp 2636 2637
imp 2635 2638
all 2639
= 296 8
+ 296 20
= 2642 11
imp 204 2643
imp 2641 2644
all 2645
all 2646
spec 211 9 286
spec 2647 2490 2648
spec 2640 636 2649
spec 2634 2508 2650
= 130 0
+ 54 8
= 1068 0
+ 794 792
+ 803 802
= 2656 647
imp 2162 2657
imp 722 2658
+ 813 812
= 2660 729
imp 2168 2661
imp 722 2662
all 2663
+ 824 823
= 2665 234
imp 2175 2666
imp 734 2667
all 2668
all 2669
spec 1116 791 1117
spec 2670 1 2671
spec 2664 385 2672
spec 2659 0 2673
mp 722 2674 761
mp 2160 2675 2207
= 1068 1189
imp 204 2677
imp 1187 2678
= 557 11
imp 1188 2680
imp 1193 2681
all 2682
spec 1204 8 1205
spec 2683 794 2684
spec 2679 792 2685
mp 926 2686 1027
mp 927 2687 994
subst 2654 2655 636 2676 2688
spec 214 8 286
subst 2652 2653 636 2689 2690
mp 2629 2651 2691
+ 54 250
+ 54 245
= 2694 0
+ 794 390
+ 793 389
= 2697 2507
+ 799 401
= 2699 2512
+ 803 407
= 2701 2517
imp 2700 2702
imp 722 2703
+ 809 418
= 2705 8
+ 813 422
= 2707 729
imp 2706 2708
imp 722 2709
all 2710
+ 820 435
= 2712 8
+ 824 439
= 2714 234
imp 2713 2715
imp 734 2716
all 2717
all 2718
spec 1116 389 1117
spec 2719 1 2720
spec 2711 2507 2721
spec 2704 0 2722
mp 722 2723 761
+ 854 494
= 2725 2559
imp 492 2726
imp 722 2727
+ 862 503
= 2729 729
imp 501 2730
imp 722 2731
all 2732
+ 871 512
= 2734 234
imp 510 2735
imp 734 2736
all 2737
all 2738
spec 1156 388 1157
spec 2739 1 2740
spec 2733 379 2741
spec 2728 8 2742
mp 722 2743 761
mp 490 2744 605
mp 2698 2724 2745
= 2694 1189
imp 1652 2747
imp 1187 2748
= 330 0
+ 54 330
= 2751 11
imp 2750 2752
imp 1193 2753
all 2754
spec 1204 250 1205
spec 2755 794 2756
spec 2749 390 2757
mp 926 2758 1027
mp 1629 2759 1785
subst 2695 2696 2508 2746 2760
spec 214 250 286
subst 2631 2693 2508 2761 2762
mp 2628 2692 2763
subst 2506 2509 2504 2627 2764
refl 2491
law 2766
subst 2505 2491 2504 2765 2767
+ 2504 1262
+ 2503 638
= 2770 2503
+ 2515 644
= 2772 2515
+ 2519 1268
= 2774 2519
imp 2773 2775
imp 722 2776
+ 416 2501
+ 399 2778
+ 2779 654
= 2780 8
+ 51 2779
+ 2782 1278
= 2783 729
imp 2781 2784
imp 722 2785
all 2786
+ 433 2501
+ 416 2788
+ 2789 665
= 2790 8
+ 51 2789
+ 2792 1289
= 2793 234
imp 2791 2794
imp 734 2795
all 2796
all 2797
+ 1296 2501
+ 433 2799
+ 2800 96
= 2801 8
+ 51 2800
+ 2803 452
= 2804 234
imp 2802 2805
imp 734 2806
all 2807
all 2808
all 2809
spec 754 2503 755
spec 2810 638 2811
spec 2798 1 2812
spec 2787 2503 2813
spec 2777 0 2814
mp 722 2815 761
+ 2502 637
= 2817 2502
+ 2514 643
= 2819 2514
+ 2561 694
= 2821 2561
imp 2820 2822
imp 395 2823
+ 2778 653
= 2825 8
+ 55 2778
+ 2827 701
= 2828 424
imp 2826 2829
imp 395 2830
all 2831
+ 2788 664
= 2833 8
+ 55 2788
+ 2835 709
= 2836 234
imp 2834 2837
imp 429 2838
all 2839
all 2840
+ 2799 96
= 2842 8
+ 55 2799
+ 2844 452
= 2845 234
imp 2843 2846
imp 429 2847
all 2848
all 2849
all 2850
spec 468 2502 481
spec 2851 637 2852
spec 2841 54 2853
spec 2832 2502 2854
spec 2824 8 2855
mp 395 2856 487
+ 2501 1
= 2858 2501
+ 2590 723
= 2860 2590
imp 2859 2861
imp 395 2862
= 2858 8
= 2860 424
imp 2864 2865
imp 395 2866
all 2867
= 2860 234
imp 2864 2869
imp 429 2870
all 2871
all 2872
+ 2501 96
= 2874 8
+ 2590 452
= 2876 234
imp 2875 2877
imp 429 2878
all 2879
all 2880
all 2881
spec 468 2501 481
spec 2882 1 2883
spec 2873 54 2884
spec 2868 2501 2885
spec 2863 20 2886
mp 395 2887 487
spec 3 2501 286
mp 2859 2888 2889
mp 2818 2857 2890
mp 2771 2816 2891
= 2492 2504
+ 387 2515
= 2439 2894
+ 2894 0
= 2499 2896
imp 1395 2897
imp 2895 2898
= 2458 8
+ 2458 1
= 2901 11
imp 1395 2902
imp 2900 2903
all 2904
= 2477 8
+ 2477 20
= 2907 11
imp 204 2908
imp 2906 2909
all 2910
all 2911
spec 211 2492 286
spec 2912 1 2913
spec 2905 2504 2914
spec 2899 1262 2915
= 2439 0
+ 54 2445
+ 54 2438
= 2919 0
+ 51 380
+ 794 2921
+ 793 380
= 2923 2503
+ 799 404
= 2925 2515
+ 51 404
+ 803 2927
= 2928 2519
imp 2926 2929
imp 722 2930
+ 809 1274
= 2932 8
+ 51 1274
+ 813 2934
= 2935 729
imp 2933 2936
imp 722 2937
all 2938
+ 820 1285
= 2940 8
+ 51 1285
+ 824 2942
= 2943 234
imp 2941 2944
imp 734 2945
all 2946
all 2947
spec 1116 380 1117
spec 2948 1 2949
spec 2939 2503 2950
spec 2931 0 2951
mp 722 2952 761
+ 854 496
= 2954 2561
imp 2558 2955
imp 538 2956
+ 862 1325
= 2958 424
imp 2566 2959
imp 538 2960
all 2961
+ 871 1333
= 2963 234
imp 2574 2964
imp 551 2965
all 2966
all 2967
spec 1490 379 1491
spec 2968 54 2969
spec 2962 2502 2970
spec 2957 8 2971
mp 538 2972 594
mp 2556 2973 2625
mp 2924 2953 2974
= 2445 2921
= 2438 0
= 2919 1189
imp 2977 2978
imp 1187 2979
= 2457 0
+ 54 2457
= 2982 11
imp 2981 2983
imp 1193 2984
all 2985
spec 1204 2445 1205
spec 2986 794 2987
spec 2980 2921 2988
mp 926 2989 1027
+ 390 636
+ 407 647
= 2992 2927
imp 2067 2993
imp 722 2994
+ 422 657
= 2996 729
imp 2073 2997
imp 722 2998
all 2999
+ 439 668
= 3001 234
imp 2080 3002
imp 734 3003
all 3004
all 3005
+ 1546 452
= 3007 234
imp 1545 3008
imp 734 3009
all 3010
all 3011
all 3012
spec 754 389 755
spec 3013 385 3014
spec 3006 1 3015
spec 3000 380 3016
spec 2995 0 3017
mp 722 3018 761
mp 2065 3019 2139
= 2438 1632
imp 790 3021
imp 1631 3022
= 2457 11
imp 1652 3024
imp 779 3025
all 3026
spec 1647 256 1648
spec 3027 390 3028
spec 3023 636 3029
mp 1629 3030 1785
mp 767 3031 1029
subst 2977 2991 2921 3020 3032
mp 2976 2990 3033
subst 2920 2922 2504 2975 3034
spec 214 2445 286
subst 2917 2918 2504 3035 3036
mp 2893 2916 3037
mp 1391 3038 1909
subst 2500 2769 2504 2892 3039
subst 2500 2504 2491 2768 3040
mp 2497 2498 3041
intro 3042
mp 2456 2495 3043
= 131 245
imp 3045 83
all 3046
imp 3047 83
= 290 330
imp 3049 83
all 3050
imp 3051 83
= 2465 1926
imp 3053 83
all 3054
imp 3055 83
imp 2429 3056
imp 3052 3057
= 297 351
imp 3059 83
all 3060
imp 3061 83
+ 2642 0
= 3063 1939
imp 3064 83
all 3065
imp 3066 83
imp 92 3067
imp 3062 3068
all 3069
s 224
+ 3071 0
= 3072 96
imp 3073 83
all 3074
imp 3075 83
+ 3071 20
+ 3077 0
= 3078 119
imp 3079 83
all 3080
imp 3081 83
imp 92 3082
imp 3076 3083
all 3084
all 3085
spec 128 9 286
spec 3086 250 3087
spec 3070 2490 3088
spec 3058 256 3089
mp 3048 3090 286
mp 2422 3091 286
mp 2452 3044 3092
mp 2444 2446 3093
intro 3094
mp 2423 2437 3095
mp 255 286 3096
mp 258 2416 3097
intro 3098
imp 265 83
imp 259 3100
mp 265 286 286
intro 3102
intro 3103
mp 3101 286 3104
intro 3105
dne 3106
mp 265 3099 3107
intro 3108
mp 259 286 286
intro 3110
intro 3111
mp 3101 286 3112
intro 3113
dne 3114
mp 259 3109 3115
intro 3116
imp 3101 83
= 260 330
imp 3119 83
all 3120
imp 3121 83
imp 3122 252
= 2350 245
imp 3124 83
all 3125
imp 3126 83
imp 3127 145
imp 3128 83
imp 3123 3129
imp 3130 83
imp 3131 2434
= 28 351
imp 3133 83
all 3134
imp 3135 83
imp 3136 2431
= 2362 20
imp 3138 83
all 3139
imp 3140 83
imp 3141 145
imp 3142 83
imp 3137 3143
imp 3144 83
= 11 351
imp 3146 83
all 3147
imp 3148 83
imp 3145 3149
all 3150
spec 190 250 286
spec 3151 256 3152
spec 3132 0 3153
mp 3118 3154 286
mp 249 3117 3155
intro 3156
intro 3157
gen 3158
gen 3159
gen 3160
intro 3161
v n7
* 3163 8
+ 3164 224
* 223 8
+ 3166 111
+ 3165 3167
= 3168 0
* 225 0
+ 3170 227
+ 3163 223
* 3172 8
+ 224 111
+ 3173 3174
= 3175 0
+ 70 227
* 96 8
+ 3178 3174
+ 3178 0
= 3179 3180
refl 3177
law 3182
subst 3181 227 8 286 3183
+ 64 3174
= 3175 3185
refl 3171
law 3187
subst 3186 225 20 286 3188
subst 3176 3177 234 3184 3189
* 0 224
* 0 223
+ 96 111
+ 3192 3193
+ 3191 3194
= 0 3175
+ 3191 3192
+ 3197 3193
* 8 223
* 8 3163
+ 3199 3200
+ 3201 0
+ 3200 0
+ 3199 3203
= 3202 3204
* 20 3163
+ 3206 8
+ 3207 0
+ 3206 11
= 3208 3209
all 3210
spec 26 3191 286
spec 3211 3192 3212
spec 3205 3193 3213
+ 3197 227
+ 3201 3174
= 3216 3202
+ 224 0
+ 0 224
= 3218 3219
spec 18 111 286
spec 3220 96 3221
refl 3215
law 3223
subst 3217 227 3193 3222 3224
+ 0 3174
= 3175 3226
= 3173 0
+ 224 223
* 3229 0
+ 223 3163
* 3231 8
= 3232 0
+ 231 229
+ 3166 3164
= 3235 0
+ 3191 229
+ 3199 3164
+ 3199 0
= 3238 3239
* 3163 0
* 0 3163
= 3241 3242
spec 66 223 286
spec 3243 0 3244
refl 3237
law 3246
subst 3240 229 3192 3245 3247
+ 0 3164
= 3235 3249
= 229 3192
spec 66 224 286
spec 3251 0 3252
refl 3234
law 3254
subst 3250 231 3191 3253 3255
subst 3236 3237 3197 3248 3256
* 3231 0
+ 229 3241
= 3258 3259
+ 3163 8
* 3261 0
+ 3241 59
= 3262 3263
all 3264
spec 80 224 286
spec 3265 223 3266
spec 3260 0 3267
subst 3233 3234 3197 3257 3268
= 3173 64
+ 3163 0
+ 0 3163
= 3271 3272
spec 18 223 286
spec 3273 224 3274
refl 3170
law 3276
subst 3270 225 3229 3275 3277
subst 3228 3230 3197 3269 3278
subst 3227 3170 3197 3279 3188
subst 3176 3215 3198 3225 3280
subst 3176 3198 3195 3214 3281
subst 3196 3171 3195 3282 3188
+ 3192 111
+ 3191 96
+ 3284 3285
+ 3200 224
+ 3199 111
+ 3287 3288
= 3289 0
+ 3191 3193
+ 3192 3291
+ 3200 3239
= 3293 3204
v n8
* 20 3295
+ 3296 11
+ 3296 0
+ 8 3298
= 3297 3299
all 3300
spec 37 3192 286
spec 3301 3191 3302
spec 3294 3193 3303
+ 111 3285
+ 3192 3305
+ 224 3288
+ 3200 3307
= 3308 3203
= 3307 0
+ 3191 227
+ 3199 3174
= 3312 3239
refl 3311
law 3314
subst 3313 227 3193 3222 3315
+ 224 3239
+ 3199 3218
= 3317 3318
+ 223 11
+ 223 0
+ 8 3321
= 3320 3322
all 3323
spec 37 111 286
spec 3324 3191 3325
spec 3319 96 3326
subst 3310 3311 3291 3316 3327
refl 3306
law 3329
subst 3309 3305 3291 3328 3330
+ 3287 0
+ 3200 3218
= 3332 3333
+ 3296 8
+ 3335 0
= 3336 3297
all 3337
spec 26 3192 286
spec 3338 111 3339
spec 3334 3285 3340
subst 3290 3306 3292 3331 3341
subst 3290 3292 3195 3304 3342
+ 3284 232
+ 3287 3167
= 3345 3332
+ 0 111
= 3167 3347
refl 232
law 3349
subst 3348 231 3191 3253 3350
refl 3344
law 3352
subst 3346 232 3285 3351 3353
+ 0 3167
= 3168 3355
= 3165 3219
refl 230
law 3358
subst 3357 229 3192 3245 3359
refl 233
law 3361
subst 3356 230 3284 3360 3362
subst 3169 3344 3286 3354 3363
subst 3169 3286 3195 3343 3364
subst 3169 3195 3171 3283 3365
subst 3169 3171 234 3190 3366
intro 3367
intro 3368
gen 3369
gen 3370
gen 3371
gen 3372
gen 3373
gen 3374
gen 3375
mp 244 3162 3376
intro 3377
+ 396 8
= 0 3379
= 3379 0
spec 6 0 286
= 3379 16
refl 217
law 3384
subst 3383 216 1 967 3385
subst 3381 5 0 3382 3386
subst 3380 217 0 3387 3385
subst 204 0 217 3388 286
intro 3389
gen 3390
gen 3391
gen 3392
mp 222 3378 3393
intro 3394
= 9 0
spec 18 0 286
spec 17 54 3397
= 0 256
= 256 0
s 2
s 957
= 3402 147
refl 3401
law 3404
subst 3403 2 0 1035 3405
addS 0 1
law 3407
subst 3400 3401 147 3406 3408
refl 2620
law 3410
subst 3399 2620 147 3409 3411
subst 3396 2620 213 3398 3412
gen 3413
mp 215 3395 3414
intro 3415
= 227 0
+ 8 20
+ 20 96
= 3419 28
refl 3418
law 3421
subst 3420 20 0 286 3422
+ 0 96
= 227 3424
refl 205
law 3426
subst 3425 96 8 286 3427
subst 3417 3418 11 3423 3428
intro 3429
intro 3430
gen 3431
gen 3432
gen 3433
gen 3434
mp 212 3416 3435
intro 3436
imp 158 83
spec 197 0 286
spec 196 8 3439
mp 3438 3440 286
mp 166 286 3441
intro 3442
dne 3443
intro 3444
gen 3445
gen 3446
mp 202 3437 3447
intro 3448
= 0 8
imp 3450 83
spec 169 0 286
spec 168 8 3452
imp 105 83
imp 3454 187
spec 160 8 286
spec 3455 0 3456
mp 154 3457 286
mp 158 3453 3458
imp 204 105
spec 94 8 286
spec 3460 0 3461
refl 0
law 3463
subst 3450 0 8 286 3464
mp 88 3462 3465
mp 92 286 3466
intro 3467
mp 3451 3459 3468
intro 3469
gen 3470
gen 3471
mp 198 3449 3472
intro 3473
imp 101 83
= 16 20
spec 185 8 286
= 3418 0
mp 179 286 286
intro 3479
intro 3480
mp 182 286 3481
intro 3482
dne 3483
= 112 8
imp 3485 83
all 3486
imp 3487 83
imp 3488 83
imp 3489 306
spec 160 20 286
spec 3490 8 3491
mp 3475 3492 286
mp 178 3484 3493
spec 17 8 3397
subst 3478 11 20 3494 3495
mp 3476 3477 3496
intro 3497
mp 187 286 3498
intro 3499
mp 180 286 286
intro 3501
intro 3502
mp 182 286 3503
intro 3504
dne 3505
mp 101 3506 286
subst 3450 0 1 3507 3464
spec 86 20 286
subst 306 1 0 3508 3509
mp 187 286 3510
intro 3511
mp 3475 3500 3512
intro 3513
dne 3514
intro 3515
gen 3516
gen 3517
gen 3518
mp 191 3474 3519
intro 3520
= 131 20
imp 3522 83
all 3523
imp 3524 83
spec 143 8 286
= 290 20
imp 3527 83
all 3528
imp 3529 83
= 290 8
imp 3531 83
all 3532
imp 3533 83
imp 92 3534
imp 3530 3535
= 297 20
imp 3537 83
all 3538
imp 3539 83
imp 92 301
imp 3540 3541
all 3542
spec 109 9 286
spec 3543 0 3544
spec 3536 8 3545
imp 204 83
imp 3547 3534
imp 105 3548
spec 169 8 286
spec 3549 0 3550
mp 92 3551 286
mp 162 3552 286
mp 166 3546 3553
mp 158 3554 286
mp 3525 3526 3555
intro 3556
dne 3557
intro 3558
intro 3559
gen 3560
gen 3561
mp 174 3521 3562
intro 3563
spec 152 0 286
mp 146 3565 286
= 297 96
imp 3567 83
all 3568
imp 3569 83
spec 3568 0 286
+ 296 8
= 3572 0
= 0 96
= 0 117
refl 119
law 3576
subst 3575 119 20 286 3577
refl 20
law 3579
subst 3574 20 119 3578 3580
= 3572 112
= 0 20
refl 8
law 3584
subst 3583 8 147 286 3585
+ 54 3424
+ 96 147
+ 111 9
= 0 3589
= 3589 0
+ 96 213
+ 111 2653
= 3593 0
+ 54 97
+ 111 8
+ 54 3596
= 3597 213
= 112 3347
spec 18 96 286
spec 3599 0 3600
refl 3595
law 3602
subst 3598 97 3424 3601 3603
+ 111 213
+ 54 112
= 3605 3606
+ 224 11
+ 8 3218
= 3608 3609
all 3610
spec 37 96 286
spec 3611 54 3612
spec 3607 0 3613
subst 3594 3595 3587 3604 3614
= 3589 112
refl 3588
law 3617
subst 3616 147 213 3413 3618
subst 3591 3592 3587 3615 3619
subst 3590 3588 3587 3620 3618
+ 557 0
+ 1195 8
= 3623 0
+ 1195 0
= 3625 3606
+ 2653 0
= 3627 2155
all 3628
spec 26 54 286
spec 3629 96 3630
spec 3626 0 3631
subst 3624 3595 3587 3604 3632
= 3572 16
spec 3599 54 3600
= 0 330
+ 96 1
s 3637
+ 111 1
s 3639
= 3640 147
add0 96
law 3642
refl 3638
law 3644
subst 3641 3637 96 3643 3645
addS 96 1
law 3647
subst 2750 3638 289 3646 3648
refl 245
law 3650
subst 3636 245 289 3649 3651
subst 618 245 557 3635 3652
refl 290
law 3654
subst 3634 289 557 3653 3655
subst 3573 3622 3587 3633 3656
subst 3573 3587 3588 3621 3657
subst 3582 147 8 3586 3658
subst 3573 119 20 3581 3659
mp 3527 3571 3660
intro 3661
mp 3570 286 3662
intro 3663
gen 3664
mp 150 3566 3665
intro 3666
dne 3667
mp 3530 286 3668
intro 3669
= 96 97
subst 3450 0 1 286 3464
= 0 3637
refl 1223
law 3674
subst 3673 1223 20 1225 3675
subst 3671 1 0 3672 3676
subst 1188 28 8 286 3677
mp 40 286 3678
intro 3679
dne 3680
mp 3530 286 3681
intro 3682
mp 146 3670 3683
intro 3684
dne 3685
mp 3530 286 3686
intro 3687
gen 3688
mp 91 286 3689
intro 3690
dne 3691
intro 3692
intro 3693
gen 3694
gen 3695
mp 170 3564 3696
intro 3697
= 11 130
imp 3699 83
all 3700
imp 3701 83
imp 199 3702
all 3703
imp 160 3704
all 3705
imp 86 83
= 11 1
imp 3708 83
all 3709
imp 3710 83
imp 3707 3711
all 3712
ind 160
spec 86 0 286
mp 86 286 3715
intro 3716
dne 3717
intro 3718
gen 3719
mp 3713 3714 3720
= 28 289
imp 3722 83
all 3723
imp 3724 83
= 11 296
imp 3726 83
all 3727
imp 3728 83
spec 137 0 286
spec 136 20 3730
spec 3490 0 286
= 297 9
imp 3733 83
all 3734
imp 3735 83
imp 3488 3736
spec 137 20 286
spec 3737 0 3738
mp 105 3739 286
subst 301 147 8 3586 3740
mp 3530 286 3741
intro 3742
mp 3454 3732 3743
mp 187 3731 3744
subst 3729 147 8 3586 3745
mp 3725 286 3746
intro 3747
gen 3748
mp 150 3566 3749
intro 3750
dne 3751
mp 3702 286 3752
intro 3753
= 11 289
imp 3755 83
all 3756
imp 3757 83
spec 86 9 286
subst 3758 1 0 3672 3759
mp 3702 286 3760
intro 3761
mp 146 3754 3762
intro 3763
dne 3764
intro 3765
gen 3766
intro 3767
gen 3768
mp 3706 3721 3769
mp 161 3698 3770
intro 3771
= 147 1
imp 3773 83
= 9 147
imp 3775 83
all 3776
imp 3777 83
imp 3774 3778
imp 152 3779
all 3780
imp 1900 83
= 1 147
imp 3783 83
all 3784
imp 3785 83
imp 3782 3786
ind 152
mp 1900 286 1906
intro 3789
dne 3790
intro 3791
mp 3787 3788 3792
= 147 147
spec 3776 0 286
refl 147
law 3796
mp 3794 3795 3797
intro 3798
intro 3799
intro 3800
gen 3801
mp 3781 3793 3802
mp 153 3772 3803
intro 3804
nz 0
law 3806
+ 8 147
= 3808 957
+ 0 9
= 3810 2
= 9 1
imp 3811 3812
+ 0 130
= 3814 16
= 130 8
imp 3815 3816
all 3817
spec 49 147 286
spec 3818 1 3819
spec 3813 8 3820
+ 20 9
= 3822 0
+ 130 8
= 3824 0
= 0 1223
refl 957
law 3827
subst 3826 957 8 959 3828
subst 3825 8 957 3829 286
+ 54 16
= 0 3824
+ 1068 8
= 3833 0
= 2156 213
= 28 45
spec 18 8 286
spec 3836 0 3837
refl 2155
law 3839
subst 3835 11 16 3838 3840
+ 1068 0
+ 54 28
= 3842 3843
spec 3629 8 3630
spec 3844 0 3845
subst 3834 2155 3831 3841 3846
= 3824 16
spec 3836 54 3837
= 0 250
s 1223
= 3851 147
refl 3402
law 3853
subst 3852 957 8 959 3854
addS 8 1
law 3856
subst 790 3402 9 3855 3857
refl 256
law 3859
subst 3850 256 9 3858 3860
subst 2652 256 2653 3849 3861
refl 10
law 3863
subst 3848 9 2653 3862 3864
subst 3825 3627 3831 3847 3865
subst 3832 10 3831 3866 3864
+ 8 213
+ 20 2653
= 3869 0
+ 20 213
= 3871 3843
+ 96 11
+ 8 97
= 3873 3874
all 3875
spec 37 8 286
spec 3876 54 3877
spec 3872 0 3878
subst 3870 2155 3831 3841 3879
= 3822 28
refl 3808
law 3882
subst 3881 147 213 3413 3883
subst 3823 3868 3831 3880 3884
subst 3823 3831 10 3867 3885
subst 3823 10 957 3830 3886
mp 3809 3821 3887
mp 3773 3807 3888
mp 83 286 3889
intro 3890
gen 3891
mp 141 286 3892
intro 3893
dne 3894
intro 3895
gen 3896
mp 144 3805 3897
intro 3898
= 290 130
imp 3900 83
all 3901
imp 3902 83
spec 3901 0 286
+ 289 8
= 3905 147
= 0 119
refl 28
law 3908
subst 3907 28 8 286 3909
subst 3583 8 28 3910 3585
= 3905 0
+ 54 45
s 28
s 119
= 0 3915
= 3915 0
+ 45 54
+ 8 96
+ 3919 54
= 3920 0
+ 0 1068
= 3868 2155
spec 37 0 286
spec 36 54 3924
spec 3923 20 3925
+ 0 250
+ 8 245
= 3928 11
= 97 3424
spec 18 20 286
spec 3930 54 3931
refl 3927
law 3933
subst 3929 250 1068 3932 3934
+ 3919 0
= 3936 3874
spec 26 0 286
spec 25 20 3938
spec 3937 54 3939
subst 3921 3927 3922 3935 3940
subst 3921 3922 3913 3926 3941
s 45
= 0 3920
+ 45 1
s 3945
+ 3919 1
s 3947
= 3948 147
add0 45
law 3950
refl 3946
law 3952
subst 3949 3945 45 3951 3953
addS 45 1
law 3955
subst 3921 3946 3943 3954 3956
refl 3918
law 3958
subst 3944 3918 3943 3957 3959
= 3915 147
spec 3930 0 3931
refl 3914
law 3963
subst 3961 28 45 3962 3964
subst 3917 3943 3918 3960 3965
subst 3917 3918 3913 3942 3966
subst 3916 3914 3913 3967 3964
+ 557 8
= 3969 0
+ 54 119
= 3971 213
refl 3843
law 3973
subst 3972 28 45 3962 3974
= 3622 3595
spec 3629 20 3630
spec 3976 0 3977
subst 3970 3843 3913 3975 3978
= 3905 16
= 0 245
= 3638 147
refl 3851
law 3983
subst 3982 1223 20 1225 3984
addS 20 1
law 3986
subst 1652 3851 130 3985 3987
refl 250
law 3989
subst 3981 250 130 3988 3990
subst 612 250 1068 3932 3991
refl 131
law 3993
subst 3980 130 1068 3992 3994
subst 3912 3842 3913 3979 3995
subst 3912 3913 3914 3968 3996
subst 3906 28 8 3911 3997
mp 132 3904 3998
intro 3999
mp 3903 286 4000
intro 4001
gen 4002
mp 91 286 4003
intro 4004
dne 4005
intro 4006
gen 4007
gen 4008
mp 138 3899 4009
intro 4010
+ 224 96
+ 4012 0
= 4013 117
imp 4014 83
all 4015
imp 4016 83
+ 223 111
+ 4018 0
= 4019 4012
imp 4020 83
all 4021
imp 4022 83
+ 4012 11
= 4024 117
spec 4021 11 286
+ 4018 21
= 4027 3424
+ 224 8
= 0 224
+ 223 20
= 0 4031
refl 4029
law 4033
subst 4032 4029 111 286 4034
refl 111
law 4036
subst 4030 111 4029 4035 4037
+ 4031 0
= 4027 4039
= 0 3596
refl 97
law 4042
subst 4041 97 20 286 4043
subst 3574 20 97 4044 3580
= 4027 0
+ 96 224
+ 8 4047
+ 0 4048
+ 4029 97
+ 4031 3596
= 0 4051
= 4051 0
+ 8 224
+ 4054 3424
+ 20 223
+ 8 111
+ 4056 4057
= 4058 0
+ 0 4047
+ 8 4060
spec 3876 0 3877
spec 35 4047 4062
+ 224 3424
+ 8 4064
+ 223 4057
+ 20 4066
= 4067 28
= 4066 0
+ 0 4012
+ 8 4018
= 4071 11
+ 0 223
= 3321 4073
spec 18 224 286
spec 4074 96 4075
refl 4070
law 4077
subst 4072 4012 4047 4076 4078
+ 3163 11
+ 8 3271
= 4080 4081
all 4082
spec 37 224 286
spec 4083 0 4084
spec 3323 96 4085
subst 4069 4070 4060 4079 4086
refl 4065
law 4088
subst 4068 4064 4060 4087 4089
+ 4056 0
+ 20 3321
= 4091 4092
+ 119 0
= 4094 3873
all 4095
spec 26 8 286
spec 4096 224 4097
spec 4093 3424 4098
subst 4059 4065 4061 4090 4099
subst 4059 4061 4049 4063 4100
+ 4054 97
+ 4056 3596
= 4103 4091
refl 4102
law 4105
subst 4104 97 3424 3601 4106
+ 0 3596
= 4051 4108
spec 4074 8 4075
refl 4050
law 4111
subst 4109 4029 4054 4110 4112
subst 4053 4102 4055 4107 4113
subst 4053 4055 4049 4101 4114
subst 4052 4050 4049 4115 4112
+ 4047 16
+ 111 223
+ 4118 3418
= 4119 0
+ 0 4054
+ 96 4121
+ 8 4056
+ 111 4123
= 4124 0
+ 96 4054
+ 0 4126
+ 111 4056
+ 8 4128
= 4129 11
+ 111 28
+ 20 112
= 4131 4132
spec 3611 8 3612
spec 4133 224 4134
refl 4127
law 4136
subst 4130 4126 4048 4135 4137
+ 111 11
+ 8 112
= 4139 4140
spec 3611 0 3612
spec 4141 4054 4142
subst 4125 4127 4049 4138 4143
+ 224 16
+ 96 4145
+ 223 3418
+ 111 4147
= 4148 112
= 4147 0
+ 0 4029
+ 8 4031
= 4152 11
refl 4151
law 4154
subst 4153 4029 4054 4110 4155
spec 3323 8 4085
subst 4150 4151 4121 4156 4157
refl 4146
law 4159
subst 4149 4145 4121 4158 4160
+ 4118 0
+ 111 3321
= 4162 4163
+ 4029 0
= 4165 3608
all 4166
spec 26 96 286
spec 4167 224 4168
spec 4164 16 4169
subst 4120 4146 4122 4161 4170
subst 4120 4122 4049 4144 4171
+ 4047 11
+ 4118 21
= 4174 4162
refl 4173
law 4176
subst 4175 11 16 3838 4177
+ 0 21
= 4027 4179
refl 4024
law 4181
subst 4180 4012 4047 4076 4182
subst 4046 4173 4117 4178 4183
subst 4046 4117 4049 4172 4184
subst 4046 4049 4050 4116 4185
subst 4040 97 20 4045 4186
subst 4028 4029 111 4038 4187
mp 4025 4026 4188
intro 4189
mp 4023 286 4190
intro 4191
gen 4192
mp 100 286 4193
intro 4194
dne 4195
mp 4017 286 4196
intro 4197
gen 4198
mp 115 286 4199
intro 4200
dne 4201
intro 4202
intro 4203
gen 4204
gen 4205
gen 4206
gen 4207
mp 129 4011 4208
intro 4209
= 112 20
imp 4211 83
all 4212
imp 4213 83
= 3218 96
imp 4215 83
all 4216
imp 4217 83
= 4139 20
spec 4216 11 286
+ 224 21
= 4221 0
= 4221 16
= 0 111
= 0 1773
refl 3596
law 4226
subst 4225 3596 96 286 4227
refl 96
law 4229
subst 4224 96 3596 4228 4230
+ 0 4057
+ 3596 0
+ 1773 8
= 0 4234
= 4234 0
+ 4057 0
+ 20 224
+ 4238 8
= 4239 0
+ 8 3347
spec 35 111 4062
+ 20 4029
= 4243 28
spec 3220 0 3221
refl 4140
law 4246
subst 4244 112 3347 4245 4247
+ 4238 0
+ 20 3218
= 4249 4250
spec 4096 111 4097
spec 4251 0 4252
subst 4240 4140 4241 4248 4253
subst 4240 4241 4232 4242 4254
= 4234 16
spec 3220 8 3221
refl 4233
law 4258
subst 4256 3596 4057 4257 4259
subst 4236 4237 4232 4255 4260
subst 4235 4233 4232 4261 4259
+ 111 16
+ 224 3418
= 4264 0
+ 8 1773
= 4266 11
refl 4108
law 4268
subst 4267 3596 4057 4257 4269
spec 3324 0 3325
spec 3610 8 4271
subst 4265 4108 4232 4270 4272
= 4221 3218
refl 4139
law 4275
subst 4274 11 16 3838 4276
subst 4222 4263 4232 4273 4277
subst 4222 4232 4233 4262 4278
subst 4223 3596 96 4231 4279
subst 4222 97 20 4045 4280
mp 4219 4220 4281
intro 4282
mp 4218 286 4283
intro 4284
gen 4285
mp 100 286 4286
intro 4287
dne 4288
mp 4214 286 4289
intro 4290
gen 4291
mp 100 286 4292
intro 4293
dne 4294
intro 4295
intro 4296
gen 4297
gen 4298
gen 4299
mp 110 4210 4300
intro 4301
= 957 0
spec 90 1 286
= 1223 0
subst 4305 8 0 286 959
mp 4303 4304 4306
intro 4307
intro 4308
gen 4309
gen 4310
mp 95 4302 4311
intro 4312
spec 84 0 286
mp 6 4314 3382
intro 4315
gen 4316
mp 87 4313 4317
intro 4318
* 205 8
= 4320 0
* 0 21
* 8 205
= 4323 0
* 0 20
+ 4325 64
* 8 96
* 8 20
+ 4327 4328
= 4329 0
+ 70 64
+ 3178 4328
= 4332 3180
spec 66 0 286
spec 65 8 4334
refl 4331
law 4336
subst 4333 64 59 4335 4337
+ 0 4328
= 4329 4339
spec 65 20 4334
refl 4326
law 4342
subst 4340 4325 70 4341 4343
subst 4330 4331 77 4338 4344
* 8 97
+ 4327 59
= 4346 4347
spec 74 0 286
spec 73 20 4349
spec 4348 8 4350
subst 4324 4326 77 4345 4351
* 205 0
* 0 205
= 4353 4354
spec 66 21 286
spec 4355 0 4356
subst 4321 4322 77 4352 4357
gen 4358
gen 4359
gen 4360
mp 81 4319 4361
intro 4362
* 20 3808
* 20 147
+ 69 4365
= 4364 4366
imp 72 4367
all 4368
* 8 2
* 8 1
+ 59 4371
= 4370 4372
ind 72
* 20 957
= 4375 0
= 69 0
+ 59 1
+ 69 1
+ 69 0
= 4379 4380
* 20 1
= 0 4382
mul0 8
law 4384
refl 4371
law 4386
subst 4383 4371 1 4385 4387
refl 4378
law 4389
subst 4381 1 4371 4388 4390
= 0 4379
add0 59
law 4393
subst 4392 4378 59 4394 4390
subst 4377 4378 4372 4391 4395
= 4375 70
refl 4370
law 4398
subst 4397 2 0 1035 4399
subst 4376 59 4372 4396 4400
mp 4373 4374 4401
* 96 3822
= 4403 0
* 20 12
* 96 1982
= 4406 0
+ 68 20
* 96 21
+ 4409 96
= 4410 0
+ 71 20
* 96 20
+ 4413 3178
+ 4414 96
= 4415 0
+ 70 20
+ 69 4417
+ 3178 96
+ 4413 4419
+ 4413 0
= 4420 4421
* 96 9
= 0 4423
mulS 20 0
law 4425
refl 4365
law 4427
subst 4424 4365 4417 4426 4428
refl 4418
law 4430
subst 4422 4417 4365 4429 4431
+ 4414 0
+ 4413 3180
= 4433 4434
* 111 96
+ 4436 8
+ 4437 0
+ 4436 11
= 4438 4439
all 4440
spec 26 69 286
spec 4441 70 4442
spec 4435 20 4443
subst 4416 4418 4366 4432 4444
= 4410 3424
refl 4408
law 4447
subst 4446 68 71 286 4448
subst 4411 4412 4366 4445 4449
mulS 20 11
law 4451
subst 4407 4408 4366 4450 4452
* 96 0
= 4403 4454
addS 8 0
law 4456
refl 4364
law 4458
subst 4455 3808 12 4457 4459
subst 4404 4405 4366 4453 4460
intro 4461
gen 4462
mp 4369 4402 4463
gen 4464
gen 4465
mp 75 4363 4466
intro 4467
* 8 147
* 147 8
= 4469 4470
imp 65 4471
all 4472
* 0 1
= 4474 51
ind 65
= 4371 0
= 0 387
refl 51
law 4479
subst 4478 51 1 988 4480
mul0 0
law 4482
subst 4477 1 51 4481 4483
mp 4475 4476 4484
* 20 9
= 4486 0
+ 59 8
+ 69 20
= 4489 0
+ 64 8
* 9 20
= 0 4492
spec 62 0 286
spec 61 8 4494
refl 4470
law 4496
subst 4493 4470 4491 4495 4497
= 4489 45
refl 4488
law 4500
subst 4499 59 64 286 4501
subst 4490 4491 4470 4498 4502
mulS 8 0
law 4504
subst 4487 4488 4470 4503 4505
intro 4506
gen 4507
mp 4473 4485 4508
gen 4509
mp 67 4468 4510
intro 4511
* 9 147
+ 4469 147
= 4513 4514
imp 61 4515
all 4516
* 147 1
+ 4474 1
= 4518 4519
ind 61
* 9 1
= 4522 0
+ 4371 1
= 0 4524
add0 4474
law 4526
refl 4519
law 4528
subst 4525 4519 4474 4527 4529
= 0 4371
refl 4474
law 4532
subst 4531 4474 1 4483 4533
subst 1395 4474 4519 4530 4534
mul0 147
law 4536
subst 4523 1 4519 4535 4537
mp 4520 4521 4538
* 130 9
= 4540 0
+ 58 9
* 130 8
+ 4543 130
= 4544 0
+ 60 9
+ 69 8
+ 4547 130
= 4548 0
+ 60 8
s 4550
+ 4547 20
s 4552
= 4553 0
+ 4488 0
s 4555
+ 4489 8
s 4557
= 4558 0
+ 4488 147
+ 4489 9
= 4561 3810
= 0 4486
refl 4469
law 4564
subst 4563 4469 4488 4505 4565
refl 4560
law 4567
subst 4562 4488 4469 4566 4568
= 0 4561
addS 4488 0
law 4571
subst 4570 4560 4556 4572 4568
subst 4559 4560 4514 4569 4573
= 4553 147
+ 4547 0
+ 4380 8
= 4576 4577
+ 4413 8
+ 4579 0
+ 4421 8
= 4580 4581
all 4582
spec 32 59 286
spec 4583 0 4584
spec 4578 8 4585
refl 4551
law 4587
subst 4575 4550 4555 4586 4588
subst 4554 4556 4514 4574 4589
addS 60 8
law 4591
subst 4549 4551 4514 4590 4592
= 4544 3814
refl 4542
law 4595
subst 4594 58 60 286 4596
subst 4545 4546 4514 4593 4597
mulS 9 0
law 4599
subst 4541 4542 4514 4598 4600
intro 4601
gen 4602
mp 4517 4539 4603
gen 4604
mp 63 4512 4605
intro 4606
* 54 147
= 4608 147
imp 56 4609
all 4610
* 54 1
= 4612 1
ind 56
mul0 54
law 4615
mp 4613 4614 4616
* 54 9
= 4618 0
+ 376 54
= 4620 0
s 1163
+ 376 1
s 4623
= 4624 0
s 55
s 376
= 4627 147
refl 4626
law 4629
subst 4628 55 0 286 4630
= 4624 147
add0 55
law 4633
refl 4622
law 4635
subst 4632 1163 55 4634 4636
subst 4625 4626 147 4631 4637
addS 55 1
law 4639
subst 4621 4622 147 4638 4640
mulS 54 0
law 4642
subst 4619 540 147 4641 4643
intro 4644
gen 4645
mp 4611 4617 4646
mp 57 4607 4647
intro 4648
* 1 147
= 4650 1
imp 52 4651
all 4652
* 1 1
= 4654 1
ind 52
mul0 1
law 4657
mp 4655 4656 4658
* 1 9
= 4660 0
+ 387 1
= 4662 0
add0 51
law 4664
subst 4663 51 1 286 4665
mulS 1 0
law 4667
subst 4661 723 1 4666 4668
intro 4669
gen 4670
mp 4653 4659 4671
mp 53 4649 4672
intro 4673
= 97 28
= 96 20
imp 4675 4676
= 112 11
imp 4678 939
all 4679
spec 43 20 286
spec 4680 8 4681
spec 4677 0 4682
= 119 0
= 3919 0
subst 4685 16 11 3495 286
subst 4684 45 11 4686 3962
mp 39 4683 4687
intro 4688
gen 4689
gen 4690
gen 4691
mp 50 4674 4692
intro 4693
+ 20 147
= 4695 3808
imp 4696 40
imp 41 4697
all 4698
= 957 2
imp 4700 88
ind 41
subst 4305 2 0 1035 286
subst 204 957 0 4703 3829
intro 4704
mp 4701 4702 4705
= 3914 12
inj 28 11
law 4708
+ 96 9
= 4710 0
subst 4711 3808 12 4457 286
= 0 4710
addS 20 0
law 4714
refl 4695
law 4716
subst 4713 4695 3914 4715 4717
subst 3917 4695 12 4712 4718
mp 4707 4709 4719
mp 39 286 4720
intro 4721
intro 4722
gen 4723
mp 4699 4706 4724
gen 4725
gen 4726
mp 44 4694 4727
intro 4728
+ 96 21
= 4730 0
+ 205 8
= 4732 0
+ 3418 0
+ 3419 0
+ 20 97
= 4735 4736
spec 4096 20 4097
spec 4737 0 4738
= 4732 16
spec 3930 8 3931
refl 22
law 4742
subst 4740 21 3418 4741 4743
subst 4733 4734 34 4739 4744
= 0 4732
+ 96 28
= 274 4747
= 4233 4139
all 4749
spec 26 20 286
spec 4750 8 4751
spec 4748 0 4752
subst 4746 22 23 4753 4743
subst 4731 22 34 4745 4754
gen 4755
gen 4756
gen 4757
mp 38 4729 4758
intro 4759
+ 20 16
+ 119 20
= 0 4762
spec 4750 0 4751
spec 4095 8 4764
refl 29
law 4766
subst 4763 29 4761 4765 4767
= 4730 97
refl 23
law 4770
subst 4769 11 16 3838 4771
subst 4731 4761 29 4768 4772
subst 4733 23 29 4773 4753
gen 4774
gen 4775
gen 4776
mp 33 4760 4777
intro 4778
+ 21 147
+ 20 3808
= 4780 4781
imp 24 4782
all 4783
+ 11 1
+ 8 2
= 4785 4786
ind 24
+ 21 1
= 4789 0
= 21 28
= 0 957
refl 2
law 4793
subst 4792 2 0 1035 4794
refl 11
law 4796
subst 4791 0 2 4795 4797
add0 11
law 4799
subst 4790 11 4786 4798 4800
mp 4787 4788 4801
+ 205 9
= 4803 0
s 22
s 4732
= 4806 0
s 23
s 4730
= 4809 0
+ 20 12
+ 96 1982
= 4812 97
= 0 3822
subst 4814 3808 12 4457 3883
refl 4811
law 4816
subst 4813 12 3808 4815 4817
= 0 4812
addS 20 11
law 4820
subst 4819 4811 4808 4821 4817
subst 4810 4811 4781 4818 4822
= 4806 147
refl 4805
law 4825
subst 4824 22 23 286 4826
subst 4807 4808 4781 4823 4827
addS 21 0
law 4829
subst 4804 4805 4781 4828 4830
intro 4831
gen 4832
mp 4784 4802 4833
gen 4834
gen 4835
mp 27 4779 4836
intro 4837
+ 147 8
= 3808 4839
imp 17 4840
all 4841
= 2 5
ind 17
= 0 951
refl 5
law 4846
subst 4845 5 0 3382 4847
subst 4303 0 5 4848 1035
mp 4843 4844 4849
s 16
+ 9 20
= 0 4852
spec 14 0 286
spec 13 8 4854
refl 4839
law 4856
subst 4853 4839 4851 4855 4857
= 1982 147
refl 12
law 4860
subst 4859 11 16 286 4861
subst 2142 4851 4839 4858 4862
subst 3823 12 4839 4863 4457
intro 4864
gen 4865
mp 4842 4850 4866
gen 4867
mp 19 4838 4868
intro 4869
+ 9 147
s 3808
= 4871 4872
imp 13 4873
all 4874
+ 147 1
= 4876 3401
ind 13
+ 9 1
= 4879 0
subst 3775 0 2 4795 3797
add0 147
law 4882
subst 4880 147 3401 4881 4883
mp 4877 4878 4884
+ 130 9
= 4886 0
s 10
s 3824
= 4889 0
s 12
s 1982
= 4892 147
refl 4891
law 4894
subst 4893 12 3808 4815 4895
= 4889 147
refl 4888
law 4898
subst 4897 10 12 286 4899
subst 4890 4891 4872 4896 4900
addS 9 0
law 4902
subst 4887 4888 4872 4901 4903
intro 4904
gen 4905
mp 4875 4885 4906
gen 4907
mp 15 4870 4908
intro 4909
+ 1 147
= 4911 147
imp 6 4912
all 4913
ind 6
mp 722 4915 965
+ 1 9
= 4917 0
s 5
s 951
= 4920 147
refl 4919
law 4922
subst 4921 5 0 286 4923
addS 1 0
law 4925
subst 4918 4919 147 4924 4926
intro 4927
gen 4928
mp 4914 4916 4929
mp 7 4910 4930
intro 4931
gen 1035
mp 4 4932 4933"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((n1 + (Nat.succ 0)) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (((n1 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0)))) → ((((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = (n1 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ n1) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n2) = n0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((n1 + (Nat.succ 0)) + n3) = (n0 + (Nat.succ 0)))) → (((n1 + (Nat.succ 0)) + n2) = (n0 + (Nat.succ 0)))) ∧ ((∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = (n1 + (Nat.succ 0)))) → (n2 = 0))) → ((∃ n3 : Nat, (((Nat.succ n1) + n3) = (n0 + (Nat.succ 0)))) → ((n1 + n2) = n0)))))) :=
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
