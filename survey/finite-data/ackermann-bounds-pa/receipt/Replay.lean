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
s 0
v n0
+ 1 2
v n5
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
v n3
s 11
+ 12 2
z
s 14
s 15
s 16
* 17 0
s 18
v n6
* 19 20
s 21
= 13 22
imp 23 7
all 24
imp 25 7
v n7
* 2 22
+ 28 11
= 27 29
imp 30 7
all 31
imp 32 7
imp 33 7
imp 26 34
imp 35 7
v n2
s 37
+ 38 2
+ 18 15
s 40
* 41 20
s 42
= 39 43
imp 44 7
all 45
imp 46 7
* 2 43
+ 48 37
= 27 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 47 54
imp 55 7
v n1
s 57
+ 58 2
+ 18 16
s 60
* 61 20
s 62
= 59 63
imp 64 7
all 65
imp 66 7
* 2 63
+ 68 57
= 27 69
imp 70 7
all 71
imp 72 7
imp 73 7
imp 67 74
imp 75 7
imp 76 7
imp 56 77
imp 78 7
imp 79 7
imp 36 80
imp 81 7
= 37 14
= 2 58
imp 83 84
s 2
= 11 86
= 59 20
imp 88 7
all 89
imp 90 7
* 17 57
s 92
v n8
* 93 94
s 95
= 39 96
imp 97 7
all 98
imp 99 7
v n9
* 2 96
+ 102 37
= 101 103
imp 104 7
all 105
imp 106 7
imp 107 7
imp 100 108
imp 109 7
+ 16 2
+ 92 15
s 112
* 113 94
s 114
= 111 115
imp 116 7
all 117
imp 118 7
* 2 115
+ 120 15
= 101 121
imp 122 7
all 123
imp 124 7
imp 125 7
imp 119 126
imp 127 7
+ 92 16
s 129
* 130 94
s 131
= 13 132
imp 133 7
all 134
imp 135 7
* 2 132
+ 137 11
= 101 138
imp 139 7
all 140
imp 141 7
imp 142 7
imp 136 143
imp 144 7
imp 145 7
imp 128 146
imp 147 7
imp 148 7
imp 110 149
imp 150 7
imp 151 7
imp 91 152
imp 153 7
imp 154 7
all 155
imp 156 7
imp 83 157
imp 87 158
all 159
= 0 58
= 59 94
imp 162 7
all 163
imp 164 7
s 27
+ 166 2
v n10
* 93 168
s 169
= 167 170
imp 171 7
all 172
imp 173 7
v n11
* 2 170
+ 176 27
= 175 177
imp 178 7
all 179
imp 180 7
imp 181 7
imp 174 182
imp 183 7
* 113 168
s 185
= 13 186
imp 187 7
all 188
imp 189 7
* 2 186
+ 191 11
= 175 192
imp 193 7
all 194
imp 195 7
imp 196 7
imp 190 197
imp 198 7
* 130 168
s 200
= 39 201
imp 202 7
all 203
imp 204 7
* 2 201
+ 206 37
= 175 207
imp 208 7
all 209
imp 210 7
imp 211 7
imp 205 212
imp 213 7
imp 214 7
imp 199 215
imp 216 7
imp 217 7
imp 184 218
imp 219 7
imp 220 7
imp 165 221
imp 222 7
imp 223 7
all 224
imp 225 7
= 3 170
imp 227 7
all 228
imp 229 7
+ 176 0
= 175 231
imp 232 7
all 233
imp 234 7
imp 235 7
imp 230 236
imp 237 7
= 39 186
imp 239 7
all 240
imp 241 7
+ 191 37
= 175 243
imp 244 7
all 245
imp 246 7
imp 247 7
imp 242 248
imp 249 7
+ 5 2
= 251 201
imp 252 7
all 253
imp 254 7
+ 206 4
= 175 256
imp 257 7
all 258
imp 259 7
imp 260 7
imp 255 261
imp 262 7
imp 263 7
imp 250 264
imp 265 7
imp 266 7
imp 238 267
imp 268 7
imp 269 7
imp 165 270
imp 271 7
imp 272 7
all 273
imp 274 7
imp 275 7
imp 226 276
imp 277 7
imp 278 7
all 279
imp 280 7
imp 87 281
imp 161 282
all 283
all 284
imp 285 7
imp 160 286
imp 287 7
imp 288 7
imp 85 289
imp 290 7
imp 82 291
imp 10 292
all 293
all 294
all 295
all 296
s 20
+ 298 2
* 93 37
s 300
= 299 301
imp 302 7
all 303
imp 304 7
* 2 301
+ 306 20
= 11 307
imp 308 7
all 309
imp 310 7
imp 311 7
imp 305 312
imp 313 7
* 113 37
s 315
= 251 316
imp 317 7
all 318
imp 319 7
* 2 316
+ 321 4
= 11 322
imp 323 7
all 324
imp 325 7
imp 326 7
imp 320 327
imp 328 7
* 130 37
s 330
= 3 331
imp 332 7
all 333
imp 334 7
* 2 331
+ 336 0
= 11 337
imp 338 7
all 339
imp 340 7
imp 341 7
imp 335 342
imp 343 7
imp 344 7
imp 329 345
imp 346 7
imp 347 7
imp 314 348
imp 349 7
imp 350 7
imp 297 351
imp 352 7
imp 353 7
all 354
imp 355 7
imp 356 7
all 357
imp 358 7
imp 359 7
all 360
imp 361 7
+ 11 37
s 363
+ 364 2
= 365 57
imp 366 7
all 367
imp 368 7
imp 362 369
all 370
all 371
all 372
= 167 301
imp 374 7
all 375
imp 376 7
+ 306 27
= 11 378
imp 379 7
all 380
imp 381 7
imp 382 7
imp 377 383
imp 384 7
= 299 316
imp 386 7
all 387
imp 388 7
+ 321 20
= 11 390
imp 391 7
all 392
imp 393 7
imp 394 7
imp 389 395
imp 396 7
= 251 331
imp 398 7
all 399
imp 400 7
+ 336 4
= 11 402
imp 403 7
all 404
imp 405 7
imp 406 7
imp 401 407
imp 408 7
imp 409 7
imp 397 410
imp 411 7
imp 412 7
imp 385 413
imp 414 7
imp 415 7
imp 297 416
imp 417 7
imp 418 7
all 419
imp 420 7
imp 421 7
all 422
imp 423 7
imp 424 7
all 425
imp 426 7
s 298
+ 428 2
= 429 316
imp 430 7
all 431
imp 432 7
+ 321 298
= 11 434
imp 435 7
all 436
imp 437 7
imp 438 7
imp 433 439
imp 440 7
imp 441 345
imp 442 7
imp 443 7
imp 385 444
imp 445 7
imp 446 7
imp 297 447
imp 448 7
imp 449 7
all 450
imp 451 7
imp 452 7
all 453
imp 454 7
imp 455 7
all 456
imp 457 7
= 39 57
imp 459 7
all 460
imp 461 7
imp 458 462
imp 427 463
all 464
all 465
all 466
all 467
= 13 0
imp 469 7
all 470
imp 471 7
s 94
+ 473 2
= 474 301
imp 475 7
all 476
imp 477 7
+ 306 94
= 11 479
imp 480 7
all 481
imp 482 7
imp 483 7
imp 478 484
imp 485 7
imp 486 413
imp 487 7
imp 488 7
imp 297 489
imp 490 7
imp 491 7
all 492
imp 493 7
imp 494 7
all 495
imp 496 7
imp 497 7
all 498
imp 499 7
= 167 316
imp 501 7
all 502
imp 503 7
+ 321 27
= 11 505
imp 506 7
all 507
imp 508 7
imp 509 7
imp 504 510
imp 511 7
imp 512 345
imp 513 7
imp 514 7
imp 486 515
imp 516 7
imp 517 7
imp 297 518
imp 519 7
imp 520 7
all 521
imp 522 7
imp 523 7
all 524
imp 525 7
imp 526 7
all 527
imp 528 7
imp 529 462
imp 500 530
imp 472 531
all 532
all 533
all 534
all 535
all 536
s 166
+ 538 2
= 539 301
imp 540 7
all 541
imp 542 7
+ 306 166
= 11 544
imp 545 7
all 546
imp 547 7
imp 548 7
imp 543 549
imp 550 7
imp 397 345
imp 552 7
imp 553 7
imp 551 554
imp 555 7
imp 556 7
imp 297 557
imp 558 7
imp 559 7
all 560
imp 561 7
imp 562 7
all 563
imp 564 7
imp 565 7
all 566
imp 567 7
imp 568 462
imp 427 569
all 570
all 571
all 572
all 573
= 474 316
imp 575 7
all 576
imp 577 7
+ 321 94
= 11 579
imp 580 7
all 581
imp 582 7
imp 583 7
imp 578 584
imp 585 7
imp 586 410
imp 587 7
imp 588 7
imp 314 589
imp 590 7
imp 591 7
imp 297 592
imp 593 7
imp 594 7
all 595
imp 596 7
imp 597 7
all 598
imp 599 7
imp 600 7
all 601
imp 602 7
imp 586 345
imp 604 7
imp 605 7
imp 385 606
imp 607 7
imp 608 7
imp 297 609
imp 610 7
imp 611 7
all 612
imp 613 7
imp 614 7
all 615
imp 616 7
imp 617 7
all 618
imp 619 7
imp 620 462
imp 603 621
imp 472 622
all 623
all 624
all 625
all 626
all 627
= 111 301
imp 629 7
all 630
imp 631 7
+ 306 15
= 11 633
imp 634 7
all 635
imp 636 7
imp 637 7
imp 632 638
imp 639 7
imp 640 348
imp 641 7
imp 642 7
imp 297 643
imp 644 7
imp 645 7
all 646
imp 647 7
imp 648 7
all 649
imp 650 7
imp 651 7
all 652
imp 653 7
+ 57 16
= 2 655
imp 654 656
all 657
all 658
+ 17 2
= 660 301
imp 661 7
all 662
imp 663 7
+ 306 16
= 11 665
imp 666 7
all 667
imp 668 7
imp 669 7
imp 664 670
imp 671 7
imp 672 348
imp 673 7
imp 674 7
imp 297 675
imp 676 7
imp 677 7
all 678
imp 679 7
imp 680 7
all 681
imp 682 7
imp 683 7
all 684
imp 685 7
* 16 57
+ 687 17
= 2 688
imp 686 689
all 690
all 691
imp 692 7
imp 659 693
imp 694 7
imp 695 7
imp 628 696
imp 697 7
imp 698 7
imp 574 699
imp 700 7
imp 701 7
imp 537 702
imp 703 7
imp 704 7
imp 468 705
imp 706 7
imp 707 7
imp 373 708
imp 709 7"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
s 112
= 7 222
imp 223 89
all 224
imp 225 89
* 222 1
+ 227 5
= 228 17
imp 229 89
all 230
imp 231 89
imp 232 89
imp 226 233
imp 234 89
imp 235 89
all 236
imp 237 89
all 238
all 239
* 168 112
s 241
= 7 242
imp 243 89
all 244
imp 245 89
* 242 1
+ 247 5
= 248 127
imp 249 89
all 250
imp 251 89
imp 252 89
imp 246 253
imp 254 89
* 1 242
+ 256 5
= 127 257
imp 258 89
all 259
imp 260 89
imp 261 89
imp 246 262
imp 263 89
imp 255 264
all 265
all 266
all 267
all 268
imp 264 89
all 270
imp 271 89
all 272
all 273
all 274
= 216 17
imp 276 89
all 277
imp 278 89
= 216 5
imp 280 89
all 281
imp 282 89
= 216 69
imp 284 89
all 285
imp 286 89
imp 283 287
imp 279 288
all 289
all 290
* 112 1
= 292 17
imp 293 89
all 294
imp 295 89
= 292 69
imp 297 89
all 298
imp 299 89
imp 296 300
all 301
all 302
all 303
imp 173 108
all 305
all 306
= 25 69
imp 308 89
all 309
imp 310 89
imp 283 311
all 312
all 313
= 8 112
imp 315 89
all 316
imp 317 89
= 59 17
imp 319 89
all 320
imp 321 89
imp 318 322
imp 283 323
all 324
imp 121 89
imp 325 326
imp 327 89
imp 328 89
imp 283 329
imp 330 89
imp 331 89
all 332
imp 333 89
all 334
all 335
imp 283 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 283 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 283 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 222 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 283 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 222 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 279 440
all 441
all 442
s 227
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 222
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 318 497
imp 283 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 318 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 264 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 222
imp 583 89
all 584
imp 585 89
+ 227 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 228 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 226 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 264 255
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 325 658
imp 283 659
all 660
all 661
all 662
all 663
+ 222 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 264
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
= 562 112
imp 717 89
all 718
imp 719 89
s 133
+ 721 1
= 722 135
imp 723 89
all 724
imp 725 89
imp 108 726
imp 720 727
all 728
all 729
all 730
all 731
* 168 690
s 733
= 7 734
imp 735 89
all 736
imp 737 89
v n9
* 1 734
+ 740 5
= 739 741
imp 742 89
all 743
imp 744 89
imp 745 89
imp 738 746
imp 747 89
imp 748 528
imp 511 749
all 750
all 751
= 169 112
imp 753 89
all 754
imp 755 89
= 364 643
imp 757 89
all 758
imp 759 89
imp 760 89
imp 641 761
imp 762 89
imp 763 528
imp 756 764
imp 752 765
all 766
all 767
all 768
all 769
all 770
all 771
all 772
imp 186 89
imp 774 204
all 775
all 776
s 135
+ 778 1
= 779 18
imp 780 89
all 781
imp 782 89
= 665 17
imp 784 89
all 785
imp 786 89
imp 783 787
all 788
all 789
all 790
* 168 739
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n10
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 264
imp 683 808
all 809
all 810
+ 512 17
s 812
* 813 112
s 814
= 7 815
imp 816 89
all 817
imp 818 89
* 1 815
+ 820 5
= 127 821
imp 822 89
all 823
imp 824 89
imp 825 89
imp 819 826
imp 827 89
imp 699 828
imp 511 829
all 830
all 831
imp 832 89
imp 811 833
imp 834 89
imp 835 89
all 836
imp 837 89
imp 838 89
all 839
imp 840 89
all 841
all 842
all 843
all 844
all 845
all 846
s 51
s 848
* 849 519
= 169 850
imp 851 89
all 852
imp 853 89
* 168 798
s 855
= 7 856
imp 857 89
all 858
imp 859 89
v n11
* 1 856
+ 862 5
= 861 863
imp 864 89
all 865
imp 866 89
imp 867 89
imp 860 868
imp 869 89
imp 870 748
imp 854 871
all 872
all 873
= 562 364
imp 875 89
all 876
imp 877 89
* 849 127
s 879
* 880 690
s 881
= 665 882
imp 883 89
all 884
imp 885 89
* 1 882
+ 887 112
= 739 888
imp 889 89
all 890
imp 891 89
imp 892 89
imp 886 893
imp 894 89
+ 879 51
s 896
* 897 690
s 898
= 169 899
imp 900 89
all 901
imp 902 89
* 1 899
+ 904 17
= 739 905
imp 906 89
all 907
imp 908 89
imp 909 89
imp 903 910
imp 911 89
+ 879 848
s 913
* 914 690
s 915
= 7 916
imp 917 89
all 918
imp 919 89
* 1 916
+ 921 5
= 739 922
imp 923 89
all 924
imp 925 89
imp 926 89
imp 920 927
imp 928 89
imp 929 89
imp 912 930
imp 931 89
imp 932 89
imp 895 933
imp 934 89
* 880 512
s 936
= 665 937
imp 938 89
all 939
imp 940 89
* 1 937
+ 942 112
= 519 943
imp 944 89
all 945
imp 946 89
imp 947 89
imp 941 948
imp 949 89
* 897 512
s 951
= 169 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 17
= 519 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
* 914 512
s 966
= 7 967
imp 968 89
all 969
imp 970 89
* 1 967
+ 972 5
= 519 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 971 978
imp 979 89
imp 980 89
imp 965 981
imp 982 89
imp 983 89
imp 950 984
imp 985 89
imp 935 986
imp 878 987
imp 874 988
all 989
all 990
all 991
all 992
all 993
all 994
all 995
all 996
all 997
imp 986 935
imp 878 999
imp 874 1000
all 1001
all 1002
all 1003
all 1004
all 1005
all 1006
all 1007
all 1008
all 1009
* 849 690
= 169 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 808
all 1016
all 1017
+ 563 1
* 849 512
s 1020
* 1021 5
s 1022
= 1019 1023
imp 1024 89
all 1025
imp 1026 89
* 1 1023
+ 1028 364
= 17 1029
imp 1030 89
all 1031
imp 1032 89
imp 1033 89
imp 1027 1034
imp 1035 89
+ 1020 51
s 1037
* 1038 5
s 1039
= 562 1040
imp 1041 89
all 1042
imp 1043 89
* 1 1040
+ 1045 127
= 17 1046
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
imp 1044 1051
imp 1052 89
+ 1020 848
s 1054
* 1055 5
s 1056
= 665 1057
imp 1058 89
all 1059
imp 1060 89
* 1 1057
+ 1062 112
= 17 1063
imp 1064 89
all 1065
imp 1066 89
imp 1067 89
imp 1061 1068
imp 1069 89
imp 1070 89
imp 1053 1071
imp 1072 89
imp 1073 89
imp 1036 1074
imp 1075 89
imp 1076 89
imp 1018 1077
imp 1078 89
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
all 1083
imp 1084 89
all 1085
all 1086
all 1087
all 1088
all 1089
all 1090
* 168 861
s 1092
= 7 1093
imp 1094 89
all 1095
imp 1096 89
v n12
* 1 1093
+ 1099 5
= 1098 1100
imp 1101 89
all 1102
imp 1103 89
imp 1104 89
imp 1097 1105
imp 1106 89
+ 1011 17
s 1108
* 1109 739
s 1110
= 7 1111
imp 1112 89
all 1113
imp 1114 89
* 1 1111
+ 1116 5
= 798 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 1115 1122
imp 1123 89
imp 1107 1124
imp 854 1125
all 1126
all 1127
* 880 739
s 1129
= 665 1130
imp 1131 89
all 1132
imp 1133 89
* 1 1130
+ 1135 112
= 798 1136
imp 1137 89
all 1138
imp 1139 89
imp 1140 89
imp 1134 1141
imp 1142 89
* 897 739
s 1144
= 169 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 17
= 798 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
* 914 739
s 1159
= 7 1160
imp 1161 89
all 1162
imp 1163 89
* 1 1160
+ 1165 5
= 798 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
imp 1164 1171
imp 1172 89
imp 1173 89
imp 1158 1174
imp 1175 89
imp 1176 89
imp 1143 1177
imp 1178 89
+ 512 127
* 849 1180
s 1181
* 1182 519
s 1183
= 665 1184
imp 1185 89
all 1186
imp 1187 89
* 1 1184
+ 1189 112
= 690 1190
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
imp 1188 1195
imp 1196 89
+ 1181 51
s 1198
* 1199 519
s 1200
= 169 1201
imp 1202 89
all 1203
imp 1204 89
* 1 1201
+ 1206 17
= 690 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
imp 1205 1212
imp 1213 89
+ 1181 848
s 1215
* 1216 519
s 1217
= 7 1218
imp 1219 89
all 1220
imp 1221 89
* 1 1218
+ 1223 5
= 690 1224
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
imp 1222 1229
imp 1230 89
imp 1231 89
imp 1214 1232
imp 1233 89
imp 1234 89
imp 1197 1235
imp 1236 89
imp 1179 1237
imp 878 1238
imp 1128 1239
all 1240
all 1241
all 1242
all 1243
all 1244
all 1245
all 1246
all 1247
all 1248
all 1249
imp 1237 1179
imp 878 1251
imp 1128 1252
all 1253
all 1254
all 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
s 512
+ 1264 1
s 850
* 1266 690
s 1267
= 1265 1268
imp 1269 89
all 1270
imp 1271 89
* 1 1268
+ 1273 512
= 739 1274
imp 1275 89
all 1276
imp 1277 89
imp 1278 89
imp 1272 1279
imp 1280 89
+ 850 51
s 1282
* 1283 690
s 1284
= 1019 1285
imp 1286 89
all 1287
imp 1288 89
* 1 1285
+ 1290 364
= 739 1291
imp 1292 89
all 1293
imp 1294 89
imp 1295 89
imp 1289 1296
imp 1297 89
+ 850 848
s 1299
* 1300 690
s 1301
= 562 1302
imp 1303 89
all 1304
imp 1305 89
* 1 1302
+ 1307 127
= 739 1308
imp 1309 89
all 1310
imp 1311 89
imp 1312 89
imp 1306 1313
imp 1314 89
imp 1315 89
imp 1298 1316
imp 1317 89
imp 1318 89
imp 1281 1319
imp 1320 89
= 665 1268
imp 1322 89
all 1323
imp 1324 89
+ 1273 112
= 739 1326
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
imp 1325 1331
imp 1332 89
= 169 1285
imp 1334 89
all 1335
imp 1336 89
+ 1290 17
= 739 1338
imp 1339 89
all 1340
imp 1341 89
imp 1342 89
imp 1337 1343
imp 1344 89
= 7 1302
imp 1346 89
all 1347
imp 1348 89
+ 1307 5
= 739 1350
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1349 1355
imp 1356 89
imp 1357 89
imp 1345 1358
imp 1359 89
imp 1360 89
imp 1333 1361
imp 1362 89
= 364 17
= 127 5
= 112 1
imp 1366 89
imp 1365 1367
imp 1368 89
imp 1369 89
imp 1364 1370
imp 1371 89
imp 1363 1372
imp 1321 1373
all 1374
all 1375
all 1376
all 1377
all 1378
all 1379
all 1380
all 1381
all 1382
= 6 193
imp 1384 104
all 1385
all 1386
= 128 364
imp 1388 89
all 1389
imp 1390 89
= 7 364
imp 1392 89
all 1393
imp 1394 89
* 849 5
s 1396
* 1397 739
s 1398
= 562 1399
imp 1400 89
all 1401
imp 1402 89
* 1 1399
+ 1404 127
= 798 1405
imp 1406 89
all 1407
imp 1408 89
imp 1409 89
imp 1403 1410
imp 1411 89
+ 1396 51
s 1413
* 1414 739
s 1415
= 665 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 112
= 798 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
+ 1396 848
s 1430
* 1431 739
s 1432
= 169 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 17
= 798 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1446 89
imp 1429 1447
imp 1448 89
imp 1449 89
imp 1412 1450
imp 1451 89
imp 1452 89
imp 1395 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
* 1397 519
s 1459
= 562 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 127
= 690 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
* 1414 519
s 1474
= 665 1475
imp 1476 89
all 1477
imp 1478 89
* 1 1475
+ 1480 112
= 690 1481
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
imp 1479 1486
imp 1487 89
* 1431 519
s 1489
= 169 1490
imp 1491 89
all 1492
imp 1493 89
* 1 1490
+ 1495 17
= 690 1496
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
imp 1494 1501
imp 1502 89
imp 1503 89
imp 1488 1504
imp 1505 89
imp 1506 89
imp 1473 1507
imp 1508 89
imp 1509 89
imp 1395 1510
imp 1511 89
imp 1512 89
all 1513
imp 1514 89
imp 1458 1515
imp 1391 1516
imp 874 1517
all 1518
all 1519
all 1520
all 1521
all 1522
all 1523
all 1524
all 1525
all 1526
* 1397 798
s 1528
= 562 1529
imp 1530 89
all 1531
imp 1532 89
* 1 1529
+ 1534 127
= 861 1535
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
imp 1533 1540
imp 1541 89
* 1414 798
s 1543
= 665 1544
imp 1545 89
all 1546
imp 1547 89
* 1 1544
+ 1549 112
= 861 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
imp 1548 1555
imp 1556 89
* 1431 798
s 1558
= 169 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 17
= 861 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 89
imp 1557 1573
imp 1574 89
imp 1575 89
imp 1542 1576
imp 1577 89
imp 1578 89
imp 1395 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
+ 519 364
= 7 1585
imp 1586 89
all 1587
imp 1588 89
* 1397 690
s 1590
= 562 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 127
= 739 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
* 1414 690
s 1605
= 665 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 112
= 739 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
* 1431 690
s 1620
= 169 1621
imp 1622 89
all 1623
imp 1624 89
* 1 1621
+ 1626 17
= 739 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1625 1632
imp 1633 89
imp 1634 89
imp 1619 1635
imp 1636 89
imp 1637 89
imp 1604 1638
imp 1639 89
imp 1640 89
imp 1589 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1584 1646
imp 1391 1647
imp 1128 1648
all 1649
all 1650
all 1651
all 1652
all 1653
all 1654
all 1655
all 1656
all 1657
all 1658
= 17 0
= 1 6
imp 1660 1661
= 112 193
= 7 512
imp 1664 89
all 1665
imp 1666 89
= 169 1529
imp 1668 89
all 1669
imp 1670 89
+ 1534 17
= 861 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
imp 1671 1677
imp 1678 89
+ 848 1
= 1680 1544
imp 1681 89
all 1682
imp 1683 89
+ 1549 51
= 861 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1684 1690
imp 1691 89
= 665 1559
imp 1693 89
all 1694
imp 1695 89
+ 1564 112
= 861 1697
imp 1698 89
all 1699
imp 1700 89
imp 1701 89
imp 1696 1702
imp 1703 89
imp 1704 89
imp 1692 1705
imp 1706 89
imp 1707 89
imp 1679 1708
imp 1709 89
imp 1710 89
imp 1667 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1660 1716
imp 1663 1717
all 1718
= 127 6
= 7 690
imp 1721 89
all 1722
imp 1723 89
s 519
+ 1725 1
* 1397 1098
s 1727
= 1726 1728
imp 1729 89
all 1730
imp 1731 89
v n13
* 1 1728
+ 1734 519
= 1733 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1732 1740
imp 1741 89
* 1414 1098
s 1743
= 665 1744
imp 1745 89
all 1746
imp 1747 89
* 1 1744
+ 1749 112
= 1733 1750
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
imp 1748 1755
imp 1756 89
* 1431 1098
s 1758
= 169 1759
imp 1760 89
all 1761
imp 1762 89
* 1 1759
+ 1764 17
= 1733 1765
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1763 1770
imp 1771 89
imp 1772 89
imp 1757 1773
imp 1774 89
imp 1775 89
imp 1742 1776
imp 1777 89
imp 1778 89
imp 1724 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
= 562 1728
imp 1785 89
all 1786
imp 1787 89
+ 1734 127
= 1733 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1788 1794
imp 1795 89
= 169 1744
imp 1797 89
all 1798
imp 1799 89
+ 1749 17
= 1733 1801
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
imp 1800 1806
imp 1807 89
= 1019 1759
imp 1809 89
all 1810
imp 1811 89
+ 1764 364
= 1733 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
imp 1820 89
imp 1808 1821
imp 1822 89
imp 1823 89
imp 1796 1824
imp 1825 89
imp 1826 89
imp 1724 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
imp 1784 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1663 1838
imp 1720 1839
all 1840
all 1841
imp 1842 89
imp 1719 1843
imp 1844 89
imp 1845 89
imp 1662 1846
imp 1847 89
= 169 1591
imp 1849 89
all 1850
imp 1851 89
+ 1596 17
= 739 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1852 1858
imp 1859 89
= 1680 1606
imp 1861 89
all 1862
imp 1863 89
+ 1611 51
= 739 1865
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
imp 1864 1870
imp 1871 89
= 665 1621
imp 1873 89
all 1874
imp 1875 89
+ 1626 112
= 739 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1872 1885
imp 1886 89
imp 1887 89
imp 1860 1888
imp 1889 89
imp 1890 89
imp 1667 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1660 1896
imp 1663 1897
all 1898
= 1726 1529
imp 1900 89
all 1901
imp 1902 89
+ 1534 519
= 861 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 1911 1576
imp 1912 89
imp 1913 89
imp 1724 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
= 169 1544
imp 1920 89
all 1921
imp 1922 89
+ 1549 17
= 861 1924
imp 1925 89
all 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
= 1019 1559
imp 1932 89
all 1933
imp 1934 89
+ 1564 364
= 861 1936
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1935 1941
imp 1942 89
imp 1943 89
imp 1931 1944
imp 1945 89
imp 1946 89
imp 1542 1947
imp 1948 89
imp 1949 89
imp 1724 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1919 1956
imp 1957 89
imp 1958 89
all 1959
imp 1960 89
imp 1663 1961
imp 1720 1962
all 1963
all 1964
imp 1965 89
imp 1899 1966
imp 1967 89
imp 1968 89
imp 1662 1969
imp 1970 89
imp 1848 1971
imp 1391 1972
imp 874 1973
all 1974
all 1975
all 1976
all 1977
all 1978
all 1979
all 1980
all 1981
all 1982
* 1397 861
s 1984
= 169 1985
imp 1986 89
all 1987
imp 1988 89
* 1 1985
+ 1990 17
= 1098 1991
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
imp 1989 1996
imp 1997 89
* 1414 861
s 1999
= 1680 2000
imp 2001 89
all 2002
imp 2003 89
* 1 2000
+ 2005 51
= 1098 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2004 2011
imp 2012 89
* 1431 861
s 2014
= 665 2015
imp 2016 89
all 2017
imp 2018 89
* 1 2015
+ 2020 112
= 1098 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2019 2026
imp 2027 89
imp 2028 89
imp 2013 2029
imp 2030 89
imp 2031 89
imp 1998 2032
imp 2033 89
imp 2034 89
imp 1667 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 1660 2040
imp 1663 2041
all 2042
* 1397 1733
s 2044
= 1726 2045
imp 2046 89
all 2047
imp 2048 89
v n14
* 1 2045
+ 2051 519
= 2050 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2049 2057
imp 2058 89
* 1414 1733
s 2060
= 665 2061
imp 2062 89
all 2063
imp 2064 89
* 1 2061
+ 2066 112
= 2050 2067
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2065 2072
imp 2073 89
* 1431 1733
s 2075
= 169 2076
imp 2077 89
all 2078
imp 2079 89
* 1 2076
+ 2081 17
= 2050 2082
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
imp 2080 2087
imp 2088 89
imp 2089 89
imp 2074 2090
imp 2091 89
imp 2092 89
imp 2059 2093
imp 2094 89
imp 2095 89
imp 1724 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
= 562 2045
imp 2102 89
all 2103
imp 2104 89
+ 2051 127
= 2050 2106
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
= 169 2061
imp 2114 89
all 2115
imp 2116 89
+ 2066 17
= 2050 2118
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
imp 2117 2123
imp 2124 89
= 1019 2076
imp 2126 89
all 2127
imp 2128 89
+ 2081 364
= 2050 2130
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
imp 2129 2135
imp 2136 89
imp 2137 89
imp 2125 2138
imp 2139 89
imp 2140 89
imp 2113 2141
imp 2142 89
imp 2143 89
imp 1724 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 2101 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 1663 2155
imp 1720 2156
all 2157
all 2158
imp 2159 89
imp 2043 2160
imp 2161 89
imp 2162 89
imp 1662 2163
imp 2164 89
+ 690 512
= 7 2166
imp 2167 89
all 2168
imp 2169 89
= 169 1399
imp 2171 89
all 2172
imp 2173 89
+ 1404 17
= 798 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2174 2180
imp 2181 89
= 1680 1416
imp 2183 89
all 2184
imp 2185 89
+ 1421 51
= 798 2187
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
imp 2186 2192
imp 2193 89
= 665 1433
imp 2195 89
all 2196
imp 2197 89
+ 1438 112
= 798 2199
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
imp 2198 2204
imp 2205 89
imp 2206 89
imp 2194 2207
imp 2208 89
imp 2209 89
imp 2182 2210
imp 2211 89
imp 2212 89
imp 2170 2213
imp 2214 89
imp 2215 89
all 2216
imp 2217 89
imp 1660 2218
imp 1663 2219
all 2220
+ 798 690
= 7 2222
imp 2223 89
all 2224
imp 2225 89
= 1726 1985
imp 2227 89
all 2228
imp 2229 89
+ 1990 519
= 1098 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
= 665 2000
imp 2239 89
all 2240
imp 2241 89
+ 2005 112
= 1098 2243
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2242 2248
imp 2249 89
= 169 2015
imp 2251 89
all 2252
imp 2253 89
+ 2020 17
= 1098 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2254 2260
imp 2261 89
imp 2262 89
imp 2250 2263
imp 2264 89
imp 2265 89
imp 2238 2266
imp 2267 89
imp 2268 89
imp 2226 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
= 562 1985
imp 2275 89
all 2276
imp 2277 89
+ 1990 127
= 1098 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2278 2284
imp 2285 89
= 169 2000
imp 2287 89
all 2288
imp 2289 89
+ 2005 17
= 1098 2291
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
imp 2290 2296
imp 2297 89
= 1019 2015
imp 2299 89
all 2300
imp 2301 89
+ 2020 364
= 1098 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2310 89
imp 2298 2311
imp 2312 89
imp 2313 89
imp 2286 2314
imp 2315 89
imp 2316 89
imp 2226 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2274 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 1663 2328
imp 1720 2329
all 2330
all 2331
imp 2332 89
imp 2221 2333
imp 2334 89
imp 2335 89
imp 1662 2336
imp 2337 89
imp 2165 2338
imp 1391 2339
imp 1128 2340
all 2341
all 2342
all 2343
all 2344
all 2345
all 2346
all 2347
all 2348
all 2349
all 2350
* 849 112
= 169 2352
imp 2353 89
all 2354
imp 2355 89
imp 528 763
imp 2356 2357
all 2358
all 2359
imp 935 1848
imp 878 2361
all 2362
all 2363
all 2364
all 2365
imp 986 1971
imp 878 2367
all 2368
all 2369
all 2370
all 2371
imp 2366 2372
imp 2360 2373
all 2374
all 2375
all 2376
all 2377
all 2378
= 169 879
imp 2380 89
all 2381
imp 2382 89
= 7 381
imp 2384 89
all 2385
imp 2386 89
* 1 381
+ 2388 5
= 512 2389
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
imp 2387 2394
imp 2395 89
imp 807 2396
imp 2383 2397
all 2398
all 2399
+ 879 17
s 2401
* 2402 364
s 2403
= 7 2404
imp 2405 89
all 2406
imp 2407 89
* 1 2404
+ 2409 5
= 512 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2408 2415
imp 2416 89
imp 699 2417
imp 2356 2418
all 2419
all 2420
= 562 512
imp 2422 89
all 2423
imp 2424 89
* 880 861
s 2426
= 665 2427
imp 2428 89
all 2429
imp 2430 89
* 1 2427
+ 2432 112
= 1098 2433
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
imp 2431 2438
imp 2439 89
* 897 861
s 2441
= 169 2442
imp 2443 89
all 2444
imp 2445 89
* 1 2442
+ 2447 17
= 1098 2448
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
imp 2446 2453
imp 2454 89
* 914 861
s 2456
= 7 2457
imp 2458 89
all 2459
imp 2460 89
* 1 2457
+ 2462 5
= 1098 2463
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
imp 2461 2468
imp 2469 89
imp 2470 89
imp 2455 2471
imp 2472 89
imp 2473 89
imp 2440 2474
imp 2475 89
= 169 2045
imp 2477 89
all 2478
imp 2479 89
+ 2051 17
= 2050 2481
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
imp 2480 2486
imp 2487 89
= 1680 2061
imp 2489 89
all 2490
imp 2491 89
+ 2066 51
= 2050 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
= 665 2076
imp 2501 89
all 2502
imp 2503 89
+ 2081 112
= 2050 2505
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
imp 2504 2510
imp 2511 89
imp 2512 89
imp 2500 2513
imp 2514 89
imp 2515 89
imp 2488 2516
imp 2517 89
imp 2518 89
imp 1667 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 1660 2524
imp 1663 2525
all 2526
v n15
* 1397 2528
s 2529
= 1726 2530
imp 2531 89
all 2532
imp 2533 89
v n16
* 1 2530
+ 2536 519
= 2535 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
imp 2534 2542
imp 2543 89
* 1414 2528
s 2545
= 665 2546
imp 2547 89
all 2548
imp 2549 89
* 1 2546
+ 2551 112
= 2535 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
imp 2550 2557
imp 2558 89
* 1431 2528
s 2560
= 169 2561
imp 2562 89
all 2563
imp 2564 89
* 1 2561
+ 2566 17
= 2535 2567
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
imp 2565 2572
imp 2573 89
imp 2574 89
imp 2559 2575
imp 2576 89
imp 2577 89
imp 2544 2578
imp 2579 89
imp 2580 89
imp 1724 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
= 562 2530
imp 2587 89
all 2588
imp 2589 89
+ 2536 127
= 2535 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2590 2596
imp 2597 89
= 169 2546
imp 2599 89
all 2600
imp 2601 89
+ 2551 17
= 2535 2603
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
imp 2602 2608
imp 2609 89
= 1019 2561
imp 2611 89
all 2612
imp 2613 89
+ 2566 364
= 2535 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 89
imp 2610 2623
imp 2624 89
imp 2625 89
imp 2598 2626
imp 2627 89
imp 2628 89
imp 1724 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2586 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 1663 2640
imp 1720 2641
all 2642
all 2643
imp 2644 89
imp 2527 2645
imp 2646 89
imp 2647 89
imp 1662 2648
imp 2649 89
imp 2476 2650
imp 2425 2651
all 2652
all 2653
all 2654
all 2655
imp 1179 2165
imp 878 2657
all 2658
all 2659
all 2660
all 2661
+ 512 364
= 562 2663
imp 2664 89
all 2665
imp 2666 89
* 880 519
s 2668
= 665 2669
imp 2670 89
all 2671
imp 2672 89
* 1 2669
+ 2674 112
= 690 2675
imp 2676 89
all 2677
imp 2678 89
imp 2679 89
imp 2673 2680
imp 2681 89
* 897 519
s 2683
= 169 2684
imp 2685 89
all 2686
imp 2687 89
* 1 2684
+ 2689 17
= 690 2690
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 2688 2695
imp 2696 89
* 914 519
s 2698
= 7 2699
imp 2700 89
all 2701
imp 2702 89
* 1 2699
+ 2704 5
= 690 2705
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
imp 2703 2710
imp 2711 89
imp 2712 89
imp 2697 2713
imp 2714 89
imp 2715 89
imp 2682 2716
imp 2717 89
imp 1667 2213
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 1660 2723
imp 1663 2724
all 2725
imp 1724 2269
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 1724 2317
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
imp 2731 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 1663 2742
imp 1720 2743
all 2744
all 2745
imp 2746 89
imp 2726 2747
imp 2748 89
imp 2749 89
imp 1662 2750
imp 2751 89
imp 2718 2752
imp 2667 2753
all 2754
all 2755
all 2756
all 2757
imp 2662 2758
imp 2656 2759
imp 2421 2760
imp 2400 2761
all 2762
all 2763
all 2764
all 2765
all 2766
all 2767
all 2768
all 2769
= 169 1020
imp 2771 89
all 2772
imp 2773 89
imp 807 699
imp 2774 2775
all 2776
all 2777
= 562 690
imp 2779 89
all 2780
imp 2781 89
imp 2782 2651
all 2783
all 2784
all 2785
all 2786
* 880 364
s 2788
= 665 2789
imp 2790 89
all 2791
imp 2792 89
* 1 2789
+ 2794 112
= 512 2795
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
imp 2793 2800
imp 2801 89
* 897 364
s 2803
= 169 2804
imp 2805 89
all 2806
imp 2807 89
* 1 2804
+ 2809 17
= 512 2810
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
imp 2808 2815
imp 2816 89
* 914 364
s 2818
= 7 2819
imp 2820 89
all 2821
imp 2822 89
* 1 2819
+ 2824 5
= 512 2825
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
imp 2823 2830
imp 2831 89
imp 2832 89
imp 2817 2833
imp 2834 89
imp 2835 89
imp 2802 2836
imp 2837 89
= 169 1460
imp 2839 89
all 2840
imp 2841 89
+ 1465 17
= 690 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
= 1680 1475
imp 2851 89
all 2852
imp 2853 89
+ 1480 51
= 690 2855
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
imp 2854 2860
imp 2861 89
= 665 1490
imp 2863 89
all 2864
imp 2865 89
+ 1495 112
= 690 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2866 2872
imp 2873 89
imp 2874 89
imp 2862 2875
imp 2876 89
imp 2877 89
imp 2850 2878
imp 2879 89
imp 2880 89
imp 1667 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 1660 2886
imp 1663 2887
all 2888
= 1726 1399
imp 2890 89
all 2891
imp 2892 89
+ 1404 519
= 798 2894
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
imp 2893 2899
imp 2900 89
imp 2901 1450
imp 2902 89
imp 2903 89
imp 1724 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
= 169 1416
imp 2910 89
all 2911
imp 2912 89
+ 1421 17
= 798 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
imp 2913 2919
imp 2920 89
= 1019 1433
imp 2922 89
all 2923
imp 2924 89
+ 1438 364
= 798 2926
imp 2927 89
all 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 2921 2934
imp 2935 89
imp 2936 89
imp 1412 2937
imp 2938 89
imp 2939 89
imp 1724 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2909 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 1663 2951
imp 1720 2952
all 2953
all 2954
imp 2955 89
imp 2889 2956
imp 2957 89
imp 2958 89
imp 1662 2959
imp 2960 89
s 690
= 562 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 2657
all 2967
all 2968
all 2969
all 2970
imp 2961 2971
imp 2838 2972
imp 2787 2973
imp 2778 2974
all 2975
all 2976
all 2977
all 2978
all 2979
all 2980
all 2981
all 2982
= 562 739
imp 2984 89
all 2985
imp 2986 89
* 880 798
s 2988
= 665 2989
imp 2990 89
all 2991
imp 2992 89
* 1 2989
+ 2994 112
= 861 2995
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
imp 2993 3000
imp 3001 89
* 897 798
s 3003
= 169 3004
imp 3005 89
all 3006
imp 3007 89
* 1 3004
+ 3009 17
= 861 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3008 3015
imp 3016 89
* 914 798
s 3018
= 7 3019
imp 3020 89
all 3021
imp 3022 89
* 1 3019
+ 3024 5
= 861 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3023 3030
imp 3031 89
imp 3032 89
imp 3017 3033
imp 3034 89
imp 3035 89
imp 3002 3036
imp 3037 89
= 169 1728
imp 3039 89
all 3040
imp 3041 89
+ 1734 17
= 1733 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
= 1680 1744
imp 3051 89
all 3052
imp 3053 89
+ 1749 51
= 1733 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3054 3060
imp 3061 89
= 665 1759
imp 3063 89
all 3064
imp 3065 89
+ 1764 112
= 1733 3067
imp 3068 89
all 3069
imp 3070 89
imp 3071 89
imp 3066 3072
imp 3073 89
imp 3074 89
imp 3062 3075
imp 3076 89
imp 3077 89
imp 3050 3078
imp 3079 89
imp 3080 89
imp 1667 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 1660 3086
imp 1663 3087
all 3088
* 1397 2050
s 3090
= 1726 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 519
= 2528 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
* 1414 2050
s 3105
= 665 3106
imp 3107 89
all 3108
imp 3109 89
* 1 3106
+ 3111 112
= 2528 3112
imp 3113 89
all 3114
imp 3115 89
imp 3116 89
imp 3110 3117
imp 3118 89
* 1431 2050
s 3120
= 169 3121
imp 3122 89
all 3123
imp 3124 89
* 1 3121
+ 3126 17
= 2528 3127
imp 3128 89
all 3129
imp 3130 89
imp 3131 89
imp 3125 3132
imp 3133 89
imp 3134 89
imp 3119 3135
imp 3136 89
imp 3137 89
imp 3104 3138
imp 3139 89
imp 3140 89
imp 1724 3141
imp 3142 89
imp 3143 89
all 3144
imp 3145 89
= 562 3091
imp 3147 89
all 3148
imp 3149 89
+ 3096 127
= 2528 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
= 169 3106
imp 3159 89
all 3160
imp 3161 89
+ 3111 17
= 2528 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3162 3168
imp 3169 89
= 1019 3121
imp 3171 89
all 3172
imp 3173 89
+ 3126 364
= 2528 3175
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
imp 3174 3180
imp 3181 89
imp 3182 89
imp 3170 3183
imp 3184 89
imp 3185 89
imp 3158 3186
imp 3187 89
imp 3188 89
imp 1724 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
imp 3146 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 1663 3200
imp 1720 3201
all 3202
all 3203
imp 3204 89
imp 3089 3205
imp 3206 89
imp 3207 89
imp 1662 3208
imp 3209 89
imp 3038 3210
imp 2987 3211
all 3212
all 3213
all 3214
all 3215
imp 567 2367
all 3217
all 3218
all 3219
all 3220
* 1397 17
s 3222
= 1265 3223
imp 3224 89
all 3225
imp 3226 89
* 1 3223
+ 3228 512
= 112 3229
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
imp 3227 3234
imp 3235 89
* 1414 17
s 3237
= 1019 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 364
= 112 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
* 1431 17
s 3252
= 562 3253
imp 3254 89
all 3255
imp 3256 89
* 1 3253
+ 3258 127
= 112 3259
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
imp 3257 3264
imp 3265 89
imp 3266 89
imp 3251 3267
imp 3268 89
imp 3269 89
imp 3236 3270
imp 3271 89
imp 3272 89
imp 3221 3273
imp 3274 89
imp 3275 89
all 3276
imp 3277 89
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 986 3284
imp 878 3285
imp 3216 3286
all 3287
all 3288
all 3289
all 3290
all 3291
all 3292
all 3293
= 216 3223
imp 3295 89
all 3296
imp 3297 89
+ 3228 0
= 112 3299
imp 3300 89
all 3301
imp 3302 89
imp 3303 89
imp 3298 3304
imp 3305 89
imp 3306 3270
imp 3307 89
imp 3308 89
imp 3221 3309
imp 3310 89
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 1661
all 3321
all 3322
s 563
+ 3324 1
= 3325 3223
imp 3326 89
all 3327
imp 3328 89
+ 3228 563
= 112 3330
imp 3331 89
all 3332
imp 3333 89
imp 3334 89
imp 3329 3335
imp 3336 89
= 216 3238
imp 3338 89
all 3339
imp 3340 89
+ 3243 0
= 112 3342
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
imp 3341 3347
imp 3348 89
imp 3349 3267
imp 3350 89
imp 3351 89
imp 3337 3352
imp 3353 89
imp 3354 89
imp 3221 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
= 1019 3223
imp 3367 89
all 3368
imp 3369 89
+ 3228 364
= 112 3371
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
imp 3370 3376
imp 3377 89
= 1680 3238
imp 3379 89
all 3380
imp 3381 89
+ 3243 51
= 112 3383
imp 3384 89
all 3385
imp 3386 89
imp 3387 89
imp 3382 3388
imp 3389 89
imp 3390 3267
imp 3391 89
imp 3392 89
imp 3378 3393
imp 3394 89
imp 3395 89
imp 3221 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3366 3407
all 3408
all 3409
s 1264
+ 3411 1
= 3412 3223
imp 3413 89
all 3414
imp 3415 89
+ 3228 1264
= 112 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3416 3422
imp 3423 89
= 3325 3238
imp 3425 89
all 3426
imp 3427 89
+ 3243 563
= 112 3429
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 3428 3434
imp 3435 89
imp 3436 3267
imp 3437 89
imp 3438 89
imp 3424 3439
imp 3440 89
imp 3441 89
imp 3221 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
s 1725
+ 3454 1
= 3455 3223
imp 3456 89
all 3457
imp 3458 89
+ 3228 1725
= 112 3460
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 3459 3465
imp 3466 89
= 1265 3238
imp 3468 89
all 3469
imp 3470 89
+ 3243 512
= 112 3472
imp 3473 89
all 3474
imp 3475 89
imp 3476 89
imp 3471 3477
imp 3478 89
imp 3479 3267
imp 3480 89
imp 3481 89
imp 3467 3482
imp 3483 89
imp 3484 89
imp 3221 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 3493 89
all 3494
imp 3495 89
= 1726 3223
imp 3497 89
all 3498
imp 3499 89
+ 3228 519
= 112 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
imp 3500 3506
imp 3507 89
= 562 3238
imp 3509 89
all 3510
imp 3511 89
+ 3243 127
= 112 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
= 1019 3253
imp 3521 89
all 3522
imp 3523 89
+ 3258 364
= 112 3525
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
imp 3524 3530
imp 3531 89
imp 3532 89
imp 3520 3533
imp 3534 89
imp 3535 89
imp 3508 3536
imp 3537 89
imp 3538 89
imp 3221 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
imp 3496 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3453 3556
all 3557
all 3558
all 3559
= 562 0
imp 3561 89
all 3562
imp 3563 89
imp 2838 2961
imp 3564 3565
all 3566
all 3567
all 3568
all 3569
all 3570
all 3571
s 561
+ 3573 1
= 3574 3253
imp 3575 89
all 3576
imp 3577 89
+ 3258 561
= 112 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3578 3584
imp 3585 89
imp 3586 89
imp 3520 3587
imp 3588 89
imp 3589 89
imp 3306 3590
imp 3591 89
imp 3592 89
imp 3221 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
all 3604
imp 3407 3366
all 3606
all 3607
imp 3479 3533
imp 3609 89
imp 3610 89
imp 3467 3611
imp 3612 89
imp 3613 89
imp 3221 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3508 3270
imp 3626 89
imp 3627 89
imp 3221 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
= 3412 3238
imp 3640 89
all 3641
imp 3642 89
+ 3243 1264
= 112 3644
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
imp 3643 3649
imp 3650 89
imp 3651 3267
imp 3652 89
imp 3653 89
imp 3467 3654
imp 3655 89
imp 3656 89
imp 3221 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3639 3668
imp 3625 3669
all 3670
all 3671
all 3672
all 3673
imp 3284 89
all 3675
imp 3676 89
all 3677
all 3678
imp 3508 3611
imp 3680 89
imp 3681 89
imp 3221 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3508 3482
imp 3694 89
imp 3695 89
imp 3221 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3704 89
all 3705
imp 3706 89
imp 3707 104
imp 3693 3708
all 3709
all 3710
all 3711
all 3712
+ 112 17
s 3714
+ 3715 1
= 3716 5
imp 3717 89
all 3718
imp 3719 89
imp 3284 3720
all 3721
all 3722
all 3723
imp 3508 3654
imp 3725 89
imp 3726 89
imp 3221 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 186
imp 3693 3739
all 3740
all 3741
all 3742
all 3743
= 665 127
imp 3745 89
all 3746
imp 3747 89
+ 2962 1
= 3749 3223
imp 3750 89
all 3751
imp 3752 89
+ 3228 690
= 112 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 3611
imp 3762 89
imp 3763 89
imp 3221 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
= 1726 3238
imp 3776 89
all 3777
imp 3778 89
+ 3243 519
= 112 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 3267
imp 3788 89
imp 3789 89
imp 3761 3790
imp 3791 89
imp 3792 89
imp 3221 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 186
imp 3775 3805
imp 3748 3806
all 3807
all 3808
all 3809
all 3810
all 3811
imp 3496 186
imp 3693 3813
all 3814
all 3815
all 3816
all 3817
= 3749 3238
imp 3819 89
all 3820
imp 3821 89
+ 3243 690
= 112 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 3533
imp 3831 89
imp 3832 89
imp 3236 3833
imp 3834 89
imp 3835 89
imp 3221 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3830 3267
imp 3848 89
imp 3849 89
imp 3508 3850
imp 3851 89
imp 3852 89
imp 3221 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 186
imp 3847 3865
imp 3748 3866
all 3867
all 3868
all 3869
all 3870
all 3871
= 1680 3223
imp 3873 89
all 3874
imp 3875 89
+ 3228 51
= 112 3877
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
imp 3876 3882
imp 3883 89
imp 3884 3270
imp 3885 89
imp 3886 89
imp 3221 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
+ 5 848
= 1 3899
imp 3898 3900
all 3901
all 3902
+ 849 1
= 3904 3223
imp 3905 89
all 3906
imp 3907 89
+ 3228 848
= 112 3909
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
imp 3908 3914
imp 3915 89
imp 3916 3270
imp 3917 89
imp 3918 89
imp 3221 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
* 848 5
+ 3931 849
= 1 3932
imp 3930 3933
all 3934
all 3935
imp 3936 89
imp 3903 3937
imp 3938 89
imp 3939 89
imp 3872 3940
imp 3941 89
imp 3942 89
imp 3818 3943
imp 3944 89
imp 3945 89
imp 3812 3946
imp 3947 89
imp 3948 89
imp 3744 3949
imp 3950 89
hyp
imp 3424 3270
imp 3953 89
imp 3954 89
imp 3221 3955
imp 3956 89
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
+ 222 17
s 3967
+ 3968 1
= 3969 5
imp 3970 89
all 3971
imp 3972 89
imp 3966 3973
all 3974
all 3975
imp 3723 3976
all 3977
+ 0 17
s 3979
+ 3980 1
= 3981 5
imp 3982 89
all 3983
imp 3984 89
imp 3320 3985
all 3986
all 3987
ind 3723
+ 0 112
s 3990
+ 3991 1
= 3992 5
imp 3993 89
all 3994
imp 3995 89
= 1 5
imp 3306 3482
imp 3998 89
imp 3999 89
imp 3221 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
= 1 168
imp 4011 4012
spec 3322 5 3952
spec 4013 1 4014
mp 3320 4015 3952
refl 1
law 4017
subst 3997 1 6 4016 4018
+ 0 5
s 4020
= 4021 6
= 3980 1
imp 4023 3996
spec 110 4021 3952
spec 4024 6 4025
+ 51 5
= 168 1
+ 5 51
= 25 42
spec 15 5 3952
spec 4030 51 4031
+ 17 51
= 1 4033
= 4033 1
+ 5 0
s 4036
+ 17 0
s 4038
= 4039 193
add0 5
law 4041
refl 4037
law 4043
subst 4040 4036 5 4042 4044
addS 5 0
law 4046
subst 4035 4037 6 4045 4047
refl 4029
law 4049
subst 4034 4029 6 4048 4050
subst 4028 4029 4027 4032 4051
refl 6
law 4053
subst 4012 6 4027 4052 4054
= 3980 193
spec 3 5 3952
refl 4021
law 4058
subst 4056 4020 5 4057 4059
subst 4023 6 4029 4051 4060
subst 4023 4029 4027 4032 4061
subst 4023 4027 6 4055 4062
mp 4022 4026 4063
subst 3996 6 1 4019 4064
intro 4065
gen 4066
gen 4067
mp 3988 3989 4068
+ 222 168
s 4070
+ 4071 1
= 4072 5
imp 4073 89
all 4074
imp 4075 89
imp 3453 4076
all 4077
imp 3975 4078
all 4079
+ 168 0
s 4081
+ 4082 1
= 4083 5
imp 4084 89
all 4085
imp 4086 89
imp 3366 4087
all 4088
ind 3975
+ 6 0
= 1 4081
= 4081 1
+ 4027 0
add0 4027
law 4095
+ 1 0
= 4081 4097
refl 4091
law 4099
subst 4098 6 4027 4052 4100
subst 4093 4094 4027 4096 4101
subst 4092 4091 4027 4102 4100
subst 4035 4027 4091 4103 4032
imp 3236 3393
imp 4105 89
imp 4106 89
imp 3221 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
+ 112 51
s 4119
+ 4120 1
= 4121 5
imp 4122 89
all 4123
imp 4124 89
imp 4118 4125
= 722 5
imp 4127 89
all 4128
imp 4129 89
imp 3639 4130
all 4131
spec 4132 51 3952
spec 4126 1 4133
imp 3424 3352
imp 4135 89
imp 4136 89
imp 3221 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 4118
spec 3409 5 3952
spec 4149 1 4150
mp 3366 4151 3952
mp 3407 4134 4152
subst 379 4029 4091 4104 4153
intro 4154
gen 4155
mp 4089 4090 4156
s 2962
+ 4158 1
= 4159 3223
imp 4160 89
all 4161
imp 4162 89
+ 3228 2962
= 112 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
imp 4171 3790
imp 4172 89
imp 4173 89
imp 3221 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 3761 3536
imp 4186 89
imp 4187 89
imp 3221 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4185 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 3668 4205
imp 4171 3439
imp 4207 89
imp 4208 89
imp 3221 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
s 739
s 4221
+ 4222 1
= 4223 3223
imp 4224 89
all 4225
imp 4226 89
+ 3228 4221
= 112 4228
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
imp 4227 4233
imp 4234 89
imp 4235 3482
imp 4236 89
imp 4237 89
imp 3221 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
+ 4221 1
= 4250 3223
imp 4251 89
all 4252
imp 4253 89
+ 3228 739
= 112 4255
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
imp 4254 4260
imp 4261 89
imp 4262 3536
imp 4263 89
imp 4264 89
imp 3221 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
imp 4249 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4220 4282
all 4283
spec 3559 17 3952
spec 4284 5 4285
spec 4206 1 4286
mp 3453 4287 3952
+ 561 222
s 4289
+ 4290 1
= 4291 17
imp 4292 89
all 4293
imp 4294 89
+ 127 5
s 4296
+ 4297 1
= 4298 17
imp 4299 89
all 4300
imp 4301 89
= 4291 4297
imp 4303 89
all 4304
imp 4305 89
+ 563 561
s 4307
+ 4308 1
+ 364 17
s 4310
= 4309 4311
imp 4312 89
all 4313
imp 4314 89
+ 4311 1
= 4316 5
imp 4317 89
all 4318
imp 4319 89
= 4309 5
imp 4321 89
all 4322
imp 4323 89
imp 4320 4324
imp 4315 4325
+ 1264 563
s 4327
+ 4328 1
= 4329 17
imp 4330 89
all 4331
imp 4332 89
= 4329 5
imp 4334 89
all 4335
imp 4336 89
imp 108 4337
imp 4333 4338
all 4339
s 113
spec 125 4071 3952
spec 4340 4341 4342
spec 4326 5 4343
+ 4289 1
= 4345 4296
imp 4346 89
all 4347
imp 4348 89
+ 4307 1
= 4350 5
imp 4351 89
all 4352
imp 4353 89
= 4309 6
imp 4355 89
all 4356
imp 4357 89
imp 4354 4358
spec 175 4070 3952
spec 4359 113 4360
= 8 4296
imp 4362 89
all 4363
imp 4364 89
= 4345 5
imp 4366 89
all 4367
imp 4368 89
= 4350 17
imp 4370 89
all 4371
imp 4372 89
imp 108 4354
imp 4373 4374
+ 4327 1
= 4376 17
imp 4377 89
all 4378
imp 4379 89
= 4376 5
imp 4381 89
all 4382
imp 4383 89
imp 108 4384
imp 4380 4385
all 4386
spec 125 4070 3952
spec 4387 1 4388
spec 4375 113 4389
+ 561 112
s 4391
+ 4392 1
= 4393 5
imp 4394 89
all 4395
imp 4396 89
= 4345 4392
imp 4398 89
all 4399
imp 4400 89
+ 563 127
s 4402
= 4350 4403
imp 4404 89
all 4405
imp 4406 89
+ 4403 1
= 4408 5
imp 4409 89
all 4410
imp 4411 89
imp 4412 4354
imp 4407 4413
spec 4387 3968 4388
spec 4414 1 4415
= 4070 3968
= 4289 1
imp 4418 4354
spec 110 4070 3952
spec 4419 3968 4420
+ 17 112
+ 51 4422
+ 51 4423
= 1 4392
= 4392 1
+ 4423 51
+ 112 127
+ 51 4428
+ 4429 51
= 4430 1
+ 4422 51
+ 51 4432
+ 4428 51
+ 51 4434
= 4435 216
= 4434 1
+ 51 112
+ 17 4438
+ 112 216
+ 51 113
= 4440 4441
+ 127 8
+ 5 128
= 4443 4444
all 4445
spec 34 17 3952
spec 4446 51 4447
spec 4442 112 4448
+ 17 4119
+ 127 51
+ 112 4451
= 4452 113
+ 1 127
= 128 4454
spec 15 112 3952
spec 4455 51 4456
refl 4450
law 4458
subst 4453 4119 4438 4457 4459
+ 4428 1
+ 112 128
= 4461 4462
+ 4296 1
= 4464 4443
all 4465
spec 23 17 3952
spec 4466 112 4467
spec 4463 51 4468
subst 4437 4450 4439 4460 4469
subst 4437 4439 4423 4449 4470
refl 4433
law 4472
subst 4436 4432 4423 4471 4473
+ 4429 1
+ 51 4461
= 4475 4476
+ 4027 1
+ 51 8
= 4478 4479
all 4480
spec 23 51 3952
spec 4481 4422 4482
spec 4477 51 4483
subst 4431 4433 4424 4474 4484
s 4423
= 1 4430
+ 4423 0
s 4488
+ 4429 0
s 4490
= 4491 193
add0 4423
law 4493
refl 4489
law 4495
subst 4492 4488 4423 4494 4496
addS 4423 0
law 4498
subst 4431 4489 4486 4497 4499
refl 4427
law 4501
subst 4487 4427 4486 4500 4502
= 4392 193
= 4391 1
+ 4438 17
+ 51 127
+ 4507 112
= 4508 1
+ 51 3714
+ 127 112
+ 51 4511
= 4512 216
spec 4455 17 4456
refl 4510
law 4515
subst 4513 3714 4422 4514 4516
+ 4507 1
+ 51 128
= 4518 4519
spec 4481 112 4482
spec 4520 17 4521
subst 4509 4510 4423 4517 4522
+ 1 112
= 4391 4524
= 561 1
= 1 4451
= 4451 1
+ 112 0
s 4529
+ 127 0
s 4531
= 4532 193
add0 112
law 4534
refl 4530
law 4536
subst 4533 4529 112 4535 4537
addS 112 0
law 4539
subst 4528 4530 222 4538 4540
refl 4119
law 4542
subst 4527 4119 222 4541 4543
subst 4526 4119 4438 4457 4544
refl 3967
law 4546
subst 4525 222 4438 4545 4547
subst 4505 4506 4423 4523 4548
refl 3968
law 4550
subst 4504 3967 4423 4549 4551
subst 4426 4486 4427 4503 4552
subst 4426 4427 4424 4485 4553
subst 4425 3968 4424 4554 4551
+ 51 17
+ 4438 4556
+ 4507 4438
= 4558 1
+ 112 4556
+ 51 4560
+ 127 4438
+ 51 4562
= 4563 216
= 4562 1
+ 127 216
= 4566 4519
+ 364 8
+ 364 1
+ 5 4569
= 4568 4570
all 4571
spec 34 112 3952
spec 4572 51 4573
spec 4567 17 4574
subst 4565 4510 4423 4517 4575
refl 4561
law 4577
subst 4564 4560 4423 4576 4578
spec 4520 4556 4521
subst 4559 4561 4424 4579 4580
+ 4438 168
+ 4507 222
= 4583 4518
= 222 1
= 113 4524
spec 15 17 3952
spec 4586 51 4587
= 1 4119
= 4119 1
= 4530 193
add0 17
law 4592
refl 4039
law 4594
subst 4591 4038 17 4593 4595
addS 17 0
law 4597
subst 4590 4039 168 4596 4598
refl 4033
law 4600
subst 4589 4033 168 4599 4601
subst 4585 4033 4556 4588 4602
refl 4582
law 4604
subst 4584 168 4556 4603 4605
+ 1 222
= 4289 4607
refl 4070
law 4609
subst 4608 222 4438 4545 4610
subst 4418 4582 4557 4606 4611
subst 4418 4557 4424 4581 4612
subst 4418 4424 3968 4555 4613
mp 4417 4421 4614
mp 4401 4416 4615
imp 4185 4412
spec 4617 1 3952
mp 3496 4618 3952
mp 4397 4616 4619
mp 4369 4390 4620
= 4524 113
spec 4363 112 3952
= 1 4296
spec 4455 1 4456
refl 113
law 4626
subst 4624 113 4524 4625 4627
mp 4622 4623 4628
intro 4629
mp 4365 4621 4630
mp 4349 4361 4631
mp 4306 4344 4632
imp 3761 3270
imp 4634 89
imp 4635 89
imp 3221 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 4647 4320
imp 4262 3270
imp 4649 89
imp 4650 89
imp 3221 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
+ 813 1
= 4663 5
imp 4664 89
all 4665
imp 4666 89
imp 4662 4667
all 4668
spec 4669 1 3952
spec 4648 5 4670
mp 3550 4671 3952
mp 4302 4633 4672
intro 4673
mp 3550 3952 3952
intro 4675
intro 4676
mp 3552 3952 4677
intro 4678
dne 4679
mp 3550 4674 4680
intro 4681
mp 3496 3952 3952
intro 4683
intro 4684
mp 3552 3952 4685
intro 4686
dne 4687
mp 3496 4682 4688
intro 4689
mp 3553 4690 3952
mp 4295 3952 4691
intro 4692
gen 4693
mp 3555 4288 4694
intro 4695
dne 4696
intro 4697
gen 4698
intro 4699
gen 4700
mp 4080 4157 4701
intro 4702
gen 4703
mp 3978 4069 4704
mp 3724 3952 4705
imp 3668 186
imp 3625 4707
all 4708
all 4709
all 4710
imp 3743 4711
all 4712
imp 3306 3611
imp 4714 89
imp 4715 89
imp 3221 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 3306 3654
imp 4728 89
imp 4729 89
imp 3221 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 186
imp 4727 4742
all 4743
all 4744
all 4745
ind 3743
= 665 5
imp 4748 89
all 4749
imp 4750 89
s 168
= 3455 3238
imp 4753 89
all 4754
imp 4755 89
+ 3243 1725
= 112 4757
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
imp 4756 4762
imp 4763 89
imp 4764 3267
imp 4765 89
imp 4766 89
imp 3306 4767
imp 4768 89
imp 4769 89
imp 3221 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
s 222
= 1 4782
imp 4781 4783
spec 3322 168 3952
spec 4784 1 4785
mp 4741 4786 3952
subst 3997 1 4752 4787 4018
= 7 3573
imp 4789 89
all 4790
imp 4791 89
= 1 17
imp 3306 3790
imp 4794 89
imp 4795 89
imp 3221 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
= 1 222
imp 4807 4808
spec 3322 17 3952
spec 4809 5 4810
mp 4727 4811 3952
refl 5
law 4813
subst 4793 5 168 4812 4814
spec 92 4752 3952
subst 4792 168 5 4815 4816
subst 4751 4752 1 4788 4817
intro 4818
intro 4819
gen 4820
gen 4821
gen 4822
mp 4746 4747 4823
imp 4171 4767
imp 4825 89
imp 4826 89
imp 3221 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4235 3850
imp 4839 89
imp 4840 89
imp 3221 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 4277
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4838 4857
imp 4235 3439
imp 4859 89
imp 4860 89
imp 3221 4861
imp 4862 89
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
s 798
s 4873
+ 4874 1
= 4875 3223
imp 4876 89
all 4877
imp 4878 89
+ 3228 4873
= 112 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
imp 4879 4885
imp 4886 89
imp 4887 3482
imp 4888 89
imp 4889 89
imp 3221 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
+ 4873 1
= 4902 3223
imp 4903 89
all 4904
imp 4905 89
+ 3228 798
= 112 4907
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
imp 4906 4912
imp 4913 89
imp 4914 3536
imp 4915 89
imp 4916 89
imp 3221 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4901 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4872 4934
all 4935
spec 3559 112 3952
spec 4936 17 4937
spec 4858 1 4938
mp 3668 4939 3952
= 1265 3253
imp 4941 89
all 4942
imp 4943 89
+ 3258 512
= 112 4945
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
imp 4944 4950
imp 4951 89
imp 4952 89
imp 3787 4953
imp 4954 89
imp 4955 89
imp 4171 4956
imp 4957 89
imp 4958 89
imp 3221 4959
imp 4960 89
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4235 3833
imp 4971 89
imp 4972 89
imp 3221 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4852 104
imp 4984 4985
= 4250 3238
imp 4987 89
all 4988
imp 4989 89
+ 3243 739
= 112 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 3533
imp 4999 89
imp 5000 89
imp 4887 5001
imp 5002 89
imp 5003 89
imp 3221 5004
imp 5005 89
imp 5006 89
all 5007
imp 5008 89
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 4998 3267
imp 5016 89
imp 5017 89
imp 4887 5018
imp 5019 89
imp 5020 89
imp 3221 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 104
imp 5015 5033
all 5034
s 861
s 5036
+ 5037 1
= 5038 3223
imp 5039 89
all 5040
imp 5041 89
+ 3228 5036
= 112 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5042 5048
imp 5049 89
imp 5050 3611
imp 5051 89
imp 5052 89
imp 3221 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 5050 3482
imp 5065 89
imp 5066 89
imp 3221 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 104
imp 5064 5079
all 5080
all 5081
spec 3712 561 3952
spec 5082 112 5083
spec 5035 1 5084
spec 4986 17 5085
mp 4185 5086 3952
mp 4970 5087 3952
s 475
+ 5089 1
= 5090 17
imp 5091 89
all 5092
imp 5093 89
= 7 5089
imp 5095 89
all 5096
imp 5097 89
= 169 813
imp 5099 89
all 5100
imp 5101 89
imp 4667 186
imp 5102 5103
imp 108 4751
imp 787 5105
all 5106
s 128
spec 125 193 3952
spec 5107 5108 5109
spec 5104 5 5110
= 8 475
imp 5112 89
all 5113
imp 5114 89
spec 175 1 3952
spec 174 128 5116
= 4454 128
spec 5113 127 3952
= 1 475
+ 1 364
= 4569 5121
spec 15 127 3952
spec 5122 1 5123
refl 128
law 5125
subst 5120 128 4454 5124 5126
mp 5118 5119 5127
intro 5128
mp 5115 5117 5129
mp 5098 5111 5130
imp 4914 3270
imp 5132 89
imp 5133 89
imp 3221 5134
imp 5135 89
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
+ 519 17
s 5146
+ 5147 1
= 5148 5
imp 5149 89
all 5150
imp 5151 89
imp 5145 5152
all 5153
spec 3723 127 3952
spec 5154 1 5155
spec 4668 5 5156
mp 4199 5157 3952
mp 5094 5131 5158
subst 423 1 17 5088 5159
intro 5160
mp 4199 3952 3952
intro 5162
intro 5163
mp 4201 3952 5164
intro 5165
dne 5166
mp 4199 5161 5167
intro 5168
mp 4185 3952 3952
intro 5170
intro 5171
mp 4201 3952 5172
intro 5173
dne 5174
mp 4185 5169 5175
intro 5176
mp 4202 5177 3952
mp 787 3952 5178
intro 5179
gen 5180
mp 4204 4940 5181
intro 5182
dne 5183
intro 5184
intro 5185
gen 5186
gen 5187
gen 5188
intro 5189
gen 5190
mp 4713 4824 5191
mp 3744 3952 5192
= 665 561
imp 5194 89
all 5195
imp 5196 89
imp 3761 4767
imp 5198 89
imp 5199 89
imp 3221 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 186
imp 3775 5212
imp 5197 5213
all 5214
all 5215
all 5216
imp 3810 5217
all 5218
= 665 0
imp 5220 89
all 5221
imp 5222 89
imp 3508 3352
imp 5224 89
imp 5225 89
imp 3221 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 186
imp 3693 5238
imp 5223 5239
all 5240
all 5241
all 5242
ind 3810
= 665 112
imp 5245 89
all 5246
imp 5247 89
spec 181 17 3952
= 2 112
imp 5250 89
all 5251
imp 5252 89
= 562 5
imp 5254 89
all 5255
imp 5256 89
imp 97 5257
imp 3564 5258
= 1019 17
imp 5260 89
all 5261
imp 5262 89
= 1019 5
imp 5264 89
all 5265
imp 5266 89
imp 108 5267
imp 5263 5268
all 5269
spec 125 168 3952
spec 5270 0 5271
spec 5259 17 5272
mp 5223 5273 3952
spec 97 17 3952
mp 5253 5274 5275
mp 5248 5249 5276
intro 5277
dne 5278
intro 5279
intro 5280
intro 5281
gen 5282
gen 5283
gen 5284
mp 5243 5244 5285
= 17 112
imp 5287 89
imp 4262 3850
imp 5289 89
imp 5290 89
imp 3221 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5145 89
all 5305
imp 5306 89
spec 3678 127 3952
spec 5307 112 5308
= 562 17
imp 5310 89
all 5311
imp 5312 89
imp 108 5257
imp 5313 5314
spec 5270 1 5271
spec 5315 5 5316
imp 4262 4956
imp 5318 89
imp 5319 89
imp 3221 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
= 1019 512
imp 5332 89
all 5333
imp 5334 89
= 1726 3253
imp 5336 89
all 5337
imp 5338 89
+ 3258 519
= 112 5340
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
imp 5339 5345
imp 5346 89
imp 5347 89
imp 3830 5348
imp 5349 89
imp 5350 89
imp 4914 5351
imp 5352 89
imp 5353 89
imp 3221 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 4914 5018
imp 5366 89
imp 5367 89
imp 3221 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 5257
imp 5365 5380
imp 5335 5381
= 1265 519
imp 5383 89
all 5384
imp 5385 89
+ 5036 1
= 5387 3223
imp 5388 89
all 5389
imp 5390 89
+ 3228 861
= 112 5392
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 5391 5397
imp 5398 89
imp 5399 5001
imp 5400 89
imp 5401 89
imp 3221 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
= 4902 3238
imp 5414 89
all 5415
imp 5416 89
+ 3243 798
= 112 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5417 5423
imp 5424 89
imp 5425 3267
imp 5426 89
imp 5427 89
imp 5399 5428
imp 5429 89
imp 5430 89
imp 3221 5431
imp 5432 89
imp 5433 89
all 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 186
imp 5413 5443
imp 5386 5444
all 5445
= 665 690
imp 5447 89
all 5448
imp 5449 89
s 1098
+ 5451 1
= 5452 3223
imp 5453 89
all 5454
imp 5455 89
+ 3228 1098
= 112 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
imp 5464 3611
imp 5465 89
imp 5466 89
imp 3221 5467
imp 5468 89
imp 5469 89
all 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
= 5387 3238
imp 5479 89
all 5480
imp 5481 89
+ 3243 861
= 112 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5482 5488
imp 5489 89
imp 5490 3267
imp 5491 89
imp 5492 89
imp 5464 5493
imp 5494 89
imp 5495 89
imp 3221 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 186
imp 5478 5508
imp 5450 5509
all 5510
all 5511
spec 5512 112 3952
spec 5446 17 5513
spec 5382 1 5514
mp 878 5515 3952
mp 5331 5516 3952
mp 5302 5517 3952
mp 4751 5317 5518
= 25 168
imp 5520 89
all 5521
imp 5522 89
imp 186 108
imp 5523 5524
spec 125 1 3952
spec 124 193 5526
spec 5525 5 5527
spec 102 1 3952
mp 102 5528 5529
= 4159 3238
imp 5531 89
all 5532
imp 5533 89
+ 3243 2962
= 112 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5534 5540
imp 5541 89
imp 5542 3533
imp 5543 89
imp 5544 89
imp 4262 5545
imp 5546 89
imp 5547 89
imp 3221 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 4914 5001
imp 5560 89
imp 5561 89
imp 3221 5562
imp 5563 89
imp 5564 89
all 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
= 4223 3238
imp 5574 89
all 5575
imp 5576 89
+ 3243 4221
= 112 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5577 5583
imp 5584 89
imp 5585 3267
imp 5586 89
imp 5587 89
imp 4914 5588
imp 5589 89
imp 5590 89
imp 3221 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
all 5600
imp 5601 89
imp 5602 186
imp 5573 5603
imp 5425 3533
imp 5605 89
imp 5606 89
imp 5399 5607
imp 5608 89
imp 5609 89
imp 3221 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
= 4875 3238
imp 5622 89
all 5623
imp 5624 89
+ 3243 4873
= 112 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
imp 5633 3267
imp 5634 89
imp 5635 89
imp 5399 5636
imp 5637 89
imp 5638 89
imp 3221 5639
imp 5640 89
imp 5641 89
all 5642
imp 5643 89
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 186
imp 5621 5651
all 5652
imp 5464 3654
imp 5654 89
imp 5655 89
imp 3221 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 186
imp 5478 5668
all 5669
all 5670
spec 3743 364 3952
spec 5671 127 5672
spec 5653 1 5673
spec 5604 5 5674
mp 5302 5675 3952
mp 5559 5676 3952
mp 379 5530 5677
mp 204 5519 5678
mp 787 3952 5679
intro 5680
gen 5681
mp 5304 5309 5682
intro 5683
dne 5684
intro 5685
= 113 127
imp 5687 89
all 5688
imp 5689 89
imp 1367 5257
imp 635 5691
spec 210 17 3952
spec 5692 112 5693
= 562 6
imp 5695 89
all 5696
imp 5697 89
imp 5698 635
spec 306 17 3952
spec 5699 112 5700
mp 5197 5701 3952
mp 5690 5694 5702
mp 5288 5703 3952
mp 3748 5686 5704
mp 186 3952 5705
intro 5706
imp 3787 3533
imp 5708 89
imp 5709 89
imp 3761 5710
imp 5711 89
imp 5712 89
imp 3221 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
imp 3830 4953
imp 5725 89
imp 5726 89
imp 4262 5727
imp 5728 89
imp 5729 89
imp 3221 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5542 3267
imp 5742 89
imp 5743 89
imp 4262 5744
imp 5745 89
imp 5746 89
imp 3221 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 4751
imp 5741 5759
all 5604
imp 5399 3611
imp 5762 89
imp 5763 89
imp 3221 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
imp 5772 89
all 5773
imp 5774 89
imp 5399 3654
imp 5776 89
imp 5777 89
imp 3221 5778
imp 5779 89
imp 5780 89
all 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 186
imp 5775 5790
all 5791
all 5792
spec 3743 127 3952
spec 5793 112 5794
spec 5761 5 5795
spec 5760 1 5796
imp 3520 4953
imp 5798 89
imp 5799 89
imp 4262 5800
imp 5801 89
imp 5802 89
imp 3221 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
subst 5814 17 112 3952 3952
mp 5724 5797 5815
mp 5211 5816 3952
subst 787 17 112 3952 5817
mp 186 3952 5818
intro 5819
mp 5288 5707 5820
intro 5821
dne 5822
intro 5823
intro 5824
intro 5825
gen 5826
gen 5827
gen 5828
intro 5829
gen 5830
mp 5219 5286 5831
gen 5832
mp 3812 3952 5833
s 3454
+ 5835 1
= 5836 3223
imp 5837 89
all 5838
imp 5839 89
+ 3228 3454
= 112 5841
imp 5842 89
all 5843
imp 5844 89
imp 5845 89
imp 5840 5846
imp 5847 89
imp 5848 3482
imp 5849 89
imp 5850 89
imp 3221 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5859 89
all 5860
imp 5861 89
imp 5862 186
imp 3625 5863
all 5864
all 5865
all 5866
imp 3817 5867
all 5868
imp 3884 3482
imp 5870 89
imp 5871 89
imp 3221 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
imp 5883 186
imp 4727 5884
all 5885
all 5886
all 5887
ind 3817
refl 168
law 5890
subst 4808 168 4556 4603 5891
imp 3884 3790
imp 5893 89
imp 5894 89
imp 3221 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
s 4507
+ 5907 1
= 5908 5
imp 5909 89
all 5910
imp 5911 89
imp 5906 5912
s 4556
+ 5914 1
= 5915 5
imp 5916 89
all 5917
imp 5918 89
imp 3898 5919
all 5920
spec 3723 51 3952
spec 5921 17 5922
spec 5913 1 5923
mp 5883 5924 3952
subst 379 4556 168 5892 5925
subst 379 168 5 4815 5926
intro 5927
intro 5928
gen 5929
gen 5930
gen 5931
mp 5888 5889 5932
imp 3651 3533
imp 5934 89
imp 5935 89
imp 3467 5936
imp 5937 89
imp 5938 89
imp 3221 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5848 3654
imp 5951 89
imp 5952 89
imp 3221 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 186
imp 5950 5965
all 5966
all 5967
imp 5866 5968
all 5969
imp 3349 3533
imp 5971 89
imp 5972 89
imp 3424 5973
imp 5974 89
imp 5975 89
imp 3221 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
s 3411
+ 5988 1
= 5989 3223
imp 5990 89
all 5991
imp 5992 89
+ 3228 3411
= 112 5994
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
imp 5993 5999
imp 6000 89
imp 6001 3352
imp 6002 89
imp 6003 89
imp 3221 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 186
imp 5987 6016
all 6017
all 6018
ind 5866
imp 3424 3393
imp 6021 89
imp 6022 89
imp 3221 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 3390 3533
imp 6035 89
imp 6036 89
imp 3236 6037
imp 6038 89
imp 6039 89
imp 3221 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 3390 4953
imp 6052 89
imp 6053 89
imp 3508 6054
imp 6055 89
imp 6056 89
imp 3221 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 3467 3393
imp 6069 89
imp 6070 89
imp 3221 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
all 6080
imp 6081 89
imp 6082 4751
imp 6068 6083
imp 3761 6037
imp 6085 89
imp 6086 89
imp 3221 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 4171 3393
imp 6099 89
imp 6100 89
imp 3221 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 186
imp 6098 6113
all 6114
imp 4262 3611
imp 6116 89
imp 6117 89
imp 3221 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 4249 186
imp 6129 6130
all 6131
all 6132
spec 6133 51 3952
spec 6115 5 6134
spec 6084 1 6135
imp 3467 3352
imp 6137 89
imp 6138 89
imp 3221 6139
imp 6140 89
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 3508 3393
imp 6151 89
imp 6152 89
imp 3221 6153
imp 6154 89
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
all 6162
imp 6163 89
imp 6150 6164
spec 3409 17 3952
spec 6165 5 6166
mp 5987 6167 3952
mp 6051 6136 6168
imp 5848 3352
imp 6170 89
imp 6171 89
imp 3221 6172
imp 6173 89
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 6082
spec 3409 168 3952
spec 6184 1 6185
mp 6015 6186 3952
mp 6034 6169 6187
intro 6188
intro 6189
gen 6190
gen 6191
mp 6019 6020 6192
imp 3761 5800
imp 6194 89
imp 6195 89
imp 3221 6196
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 6201 89
all 6202
imp 6203 89
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 4185 6208
imp 6209 89
imp 6210 89
all 6211
spec 4858 5 4938
mp 5950 6213 3952
s 4222
+ 6215 1
= 6216 3223
imp 6217 89
all 6218
imp 6219 89
+ 3228 4222
= 112 6221
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
imp 6220 6226
imp 6227 89
imp 6228 3850
imp 6229 89
imp 6230 89
imp 3221 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 89
all 6237
imp 6238 89
imp 6239 89
all 6240
imp 6241 89
imp 4235 5800
imp 6243 89
imp 6244 89
imp 3221 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 6242 6257
imp 6258 89
imp 6259 89
all 6260
s 4158
+ 6262 1
= 6263 3223
imp 6264 89
all 6265
imp 6266 89
+ 3228 4158
= 112 6268
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
imp 6267 6273
imp 6274 89
imp 4764 3533
imp 6276 89
imp 6277 89
imp 6275 6278
imp 6279 89
imp 6280 89
imp 3221 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6228 5744
imp 6293 89
imp 6294 89
imp 3221 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
s 4874
+ 6307 1
= 6308 3223
imp 6309 89
all 6310
imp 6311 89
+ 3228 4874
= 112 6313
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
imp 6312 6318
imp 6319 89
imp 6320 5018
imp 6321 89
imp 6322 89
imp 3221 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
all 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 4887 3536
imp 6335 89
imp 6336 89
imp 3221 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6334 6349
imp 6350 89
imp 6351 89
all 6352
imp 6353 89
imp 6306 6354
imp 6320 3439
imp 6356 89
imp 6357 89
imp 3221 6358
imp 6359 89
imp 6360 89
all 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
s 5037
+ 6370 1
= 6371 3223
imp 6372 89
all 6373
imp 6374 89
+ 3228 5037
= 112 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 6383 3482
imp 6384 89
imp 6385 89
imp 3221 6386
imp 6387 89
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 5050 3536
imp 6398 89
imp 6399 89
imp 3221 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
imp 6397 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6369 6417
all 6418
spec 3559 561 3952
spec 6419 112 6420
spec 6355 5 6421
mp 6292 6422 3952
imp 4901 89
all 6424
imp 5050 3270
imp 6426 89
imp 6427 89
imp 3221 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
spec 3678 563 3952
spec 6442 5 6443
= 1019 127
imp 6445 89
all 6446
imp 6447 89
= 1265 17
imp 6449 89
all 6450
imp 6451 89
= 1265 5
imp 6453 89
all 6454
imp 6455 89
imp 108 6456
imp 6452 6457
= 1726 17
imp 6459 89
all 6460
imp 6461 89
= 1726 5
imp 6463 89
all 6464
imp 6465 89
imp 108 6466
imp 6462 6467
all 6468
spec 125 561 3952
spec 6469 1 6470
spec 6458 112 6471
mp 5267 6472 3952
= 7 127
imp 6474 89
all 6475
imp 6476 89
spec 5525 112 5527
mp 102 6478 5529
imp 3251 5348
imp 6480 89
imp 6481 89
imp 4887 6482
imp 6483 89
imp 6484 89
imp 3221 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 5050 5710
imp 6497 89
imp 6498 89
imp 3221 6499
imp 6500 89
imp 6501 89
all 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 5078 186
imp 6510 6511
imp 720 6512
s 5451
+ 6514 1
= 6515 3223
imp 6516 89
all 6517
imp 6518 89
+ 3228 5451
= 112 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6519 6525
imp 6526 89
imp 6527 3833
imp 6528 89
imp 6529 89
imp 3221 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
imp 6527 3790
imp 6542 89
imp 6543 89
imp 3221 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 186
imp 6541 6556
imp 6448 6557
all 6558
= 665 364
imp 6560 89
all 6561
imp 6562 89
s 1733
s 6564
+ 6565 1
= 6566 3223
imp 6567 89
all 6568
imp 6569 89
+ 3228 6564
= 112 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 3611
imp 6579 89
imp 6580 89
imp 3221 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
all 6590
imp 6591 89
imp 6578 3850
imp 6593 89
imp 6594 89
imp 3221 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 6606 186
imp 6592 6607
imp 6563 6608
all 6609
all 6610
s 2050
s 6612
+ 6613 1
= 6614 3223
imp 6615 89
all 6616
imp 6617 89
+ 3228 6612
= 112 6619
imp 6620 89
all 6621
imp 6622 89
imp 6623 89
imp 6618 6624
imp 6625 89
imp 6626 3611
imp 6627 89
imp 6628 89
imp 3221 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6626 3790
imp 6641 89
imp 6642 89
imp 3221 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6654 186
imp 6640 6655
imp 3748 6656
all 6657
all 6658
all 6659
spec 3811 1264 3952
spec 6660 5 6661
spec 6611 17 6662
spec 6559 1 6663
spec 6513 112 6664
mp 787 6665 3952
mp 4901 6666 3952
mp 6496 6667 3952
mp 6477 6479 6668
mp 363 6473 6669
intro 6670
imp 6320 5001
imp 6672 89
imp 6673 89
imp 3221 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
imp 4998 4953
imp 6686 89
imp 6687 89
imp 4887 6688
imp 6689 89
imp 6690 89
imp 3221 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 5425 5348
imp 6703 89
imp 6704 89
imp 5050 6705
imp 6706 89
imp 6707 89
imp 3221 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
imp 6383 5428
imp 6720 89
imp 6721 89
imp 3221 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 5257
imp 6719 6734
imp 5490 3533
imp 6736 89
imp 6737 89
imp 6527 6738
imp 6739 89
imp 6740 89
imp 3221 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
imp 6749 89
all 6750
imp 6751 89
s 6514
+ 6753 1
= 6754 3223
imp 6755 89
all 6756
imp 6757 89
+ 3228 6514
= 112 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6758 6764
imp 6765 89
imp 6766 5493
imp 6767 89
imp 6768 89
imp 3221 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 186
imp 6752 6781
all 6782
spec 6783 17 3952
spec 6735 5 6784
mp 6702 6785 3952
mp 6685 6786 3952
mp 787 6671 6787
intro 6788
= 3749 3253
imp 6790 89
all 6791
imp 6792 89
+ 3258 690
= 112 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 89
imp 3479 6802
imp 6803 89
imp 6804 89
imp 4914 6805
imp 6806 89
imp 6807 89
imp 3221 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
= 4250 3253
imp 6820 89
all 6821
imp 6822 89
+ 3258 739
= 112 6824
imp 6825 89
all 6826
imp 6827 89
imp 6828 89
imp 6823 6829
imp 6830 89
imp 6831 89
imp 3787 6832
imp 6833 89
imp 6834 89
imp 5399 6835
imp 6836 89
imp 6837 89
imp 3221 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 5050 3790
imp 6850 89
imp 6851 89
imp 3221 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 6456
imp 6849 6864
imp 5464 3833
imp 6866 89
imp 6867 89
imp 3221 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6527 3850
imp 6880 89
imp 6881 89
imp 3221 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
imp 6893 186
imp 6879 6894
all 6895
+ 6564 1
= 6897 3223
imp 6898 89
all 6899
imp 6900 89
+ 3228 1733
= 112 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6901 6907
imp 6908 89
imp 6909 3611
imp 6910 89
imp 6911 89
imp 3221 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
imp 6578 3482
imp 6924 89
imp 6925 89
imp 3221 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
all 6935
imp 6936 89
imp 6937 186
imp 6923 6938
all 6939
all 6940
spec 6941 17 3952
spec 6896 127 6942
spec 6865 1 6943
mp 6819 6944 3952
mp 4901 6945 3952
mp 5267 6789 6946
mp 6448 3952 6947
intro 6948
gen 6949
mp 6425 6444 6950
intro 6951
dne 6952
intro 6953
mp 6256 3952 3952
intro 6955
intro 6956
mp 6258 3952 6957
intro 6958
dne 6959
mp 6256 6954 6960
intro 6961
mp 6242 3952 3952
intro 6963
intro 6964
mp 6258 3952 6965
intro 6966
dne 6967
mp 6242 6962 6968
intro 6969
mp 6259 6970 3952
mp 720 3952 6971
intro 6972
gen 6973
mp 6261 6423 6974
intro 6975
dne 6976
intro 6977
mp 6207 3952 3952
intro 6979
intro 6980
mp 6209 3952 6981
intro 6982
dne 6983
mp 6207 6978 6984
intro 6985
mp 6209 3952 5172
intro 6987
dne 6988
mp 4185 6986 6989
intro 6990
mp 6210 6991 3952
mp 787 3952 6992
intro 6993
gen 6994
mp 6212 6214 6995
intro 6996
dne 6997
intro 6998
intro 6999
gen 7000
gen 7001
intro 7002
gen 7003
mp 5970 6193 7004
intro 7005
gen 7006
mp 5869 5933 7007
mp 3818 3952 7008
imp 3467 3850
imp 7010 89
imp 7011 89
imp 3221 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 186
imp 3847 7024
imp 5197 7025
all 7026
all 7027
all 7028
imp 3870 7029
all 7030
imp 3236 5710
imp 7032 89
imp 7033 89
imp 3221 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 4807 186
imp 7045 7046
imp 5223 7047
all 7048
all 7049
all 7050
ind 3870
mp 7051 7052 5285
imp 3761 5018
imp 7054 89
imp 7055 89
imp 3221 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 4662 89
all 7070
imp 7071 89
spec 3678 112 3952
spec 7072 127 7073
imp 3508 6688
imp 7075 89
imp 7076 89
imp 3221 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 7082 89
all 7083
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 3761 6705
imp 7089 89
imp 7090 89
imp 3221 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 4262 5428
imp 7103 89
imp 7104 89
imp 3221 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7116 5257
imp 7102 7117
imp 5335 7118
imp 4262 6738
imp 7120 89
imp 7121 89
imp 3221 7122
imp 7123 89
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 4914 5493
imp 7134 89
imp 7135 89
imp 3221 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 186
imp 7133 7148
imp 5386 7149
all 7150
= 5452 3238
imp 7152 89
all 7153
imp 7154 89
+ 3243 1098
= 112 7156
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7155 7161
imp 7162 89
imp 7163 3533
imp 7164 89
imp 7165 89
imp 3236 7166
imp 7167 89
imp 7168 89
imp 3221 7169
imp 7170 89
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
all 7178
imp 7179 89
imp 7163 3267
imp 7181 89
imp 7182 89
imp 5399 7183
imp 7184 89
imp 7185 89
imp 3221 7186
imp 7187 89
imp 7188 89
all 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 186
imp 7180 7198
imp 5450 7199
all 7200
all 7201
spec 7202 112 3952
spec 7151 17 7203
spec 7119 1 7204
mp 878 7205 3952
mp 7088 7206 3952
mp 7067 7207 3952
mp 4751 5317 7208
imp 4171 5001
imp 7210 89
imp 7211 89
imp 3221 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 4262 5607
imp 7224 89
imp 7225 89
imp 3221 7226
imp 7227 89
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
imp 4235 5428
imp 7238 89
imp 7239 89
imp 3221 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7251 186
imp 7237 7252
imp 4914 6738
imp 7254 89
imp 7255 89
imp 3221 7256
imp 7257 89
imp 7258 89
all 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 4887 5493
imp 7268 89
imp 7269 89
imp 3221 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 186
imp 7267 7282
all 7283
imp 5775 6511
all 7285
all 7286
spec 3817 127 3952
spec 7287 364 7288
spec 7284 1 7289
spec 7253 5 7290
mp 7067 7291 3952
mp 7223 7292 3952
mp 379 5530 7293
mp 204 7209 7294
mp 787 3952 7295
intro 7296
gen 7297
mp 7069 7074 7298
intro 7299
dne 7300
intro 7301
mp 3748 7302 5704
mp 186 3952 7303
intro 7304
imp 3508 3833
imp 7306 89
imp 7307 89
imp 3221 7308
imp 7309 89
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
all 7317
imp 7318 89
imp 3761 6688
imp 7320 89
imp 7321 89
imp 3221 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 4171 5018
imp 7334 89
imp 7335 89
imp 3221 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 4751
imp 7333 7348
all 7253
imp 4914 3611
imp 7351 89
imp 7352 89
imp 3221 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
imp 4901 186
imp 7364 7365
all 7366
all 7367
spec 3817 112 3952
spec 7368 127 7369
spec 7350 5 7370
spec 7349 1 7371
= 562 3223
imp 7373 89
all 7374
imp 7375 89
+ 3228 127
= 112 7377
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
imp 7376 7382
imp 7383 89
imp 7384 6688
imp 7385 89
imp 7386 89
imp 3221 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
subst 7398 17 112 3952 3952
mp 7319 7372 7399
mp 7023 7400 3952
mp 186 3952 7401
intro 7402
mp 5288 7305 7403
intro 7404
dne 7405
intro 7406
intro 7407
intro 7408
gen 7409
gen 7410
gen 7411
intro 7412
gen 7413
mp 7031 7053 7414
gen 7415
mp 3872 3952 7416
imp 3884 3439
imp 7418 89
imp 7419 89
imp 3221 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
+ 6 848
= 1 7432
imp 7431 7433
all 7434
imp 3902 7435
all 7436
imp 3884 3352
imp 7438 89
imp 7439 89
imp 3221 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
+ 0 848
= 1 7452
imp 7451 7453
all 7454
ind 3902
= 848 1
+ 51 51
= 7452 1
+ 0 7458
spec 3 7458 3952
= 7452 2
= 1 7458
= 7458 1
+ 51 0
s 7465
= 7466 193
add0 51
law 7468
refl 7466
law 7470
subst 7467 7465 51 7469 7471
addS 51 0
law 7473
subst 7464 7466 848 7472 7474
refl 7458
law 7476
subst 7463 7458 848 7475 7477
refl 7452
law 7479
subst 7462 848 7458 7478 7480
subst 7459 7460 7458 7461 7481
subst 7453 7452 7458 7482 7480
subst 7457 7458 7452 7483 7478
imp 3306 3393
imp 7485 89
imp 7486 89
imp 3221 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
= 1 848
imp 7498 7499
spec 3322 51 3952
spec 7500 1 7501
imp 7451 7498
spec 3409 0 3952
spec 7503 1 7504
mp 7451 7505 3952
mp 7498 7502 7506
subst 104 848 7452 7484 7507
intro 7508
gen 7509
mp 7455 7456 7510
imp 3306 3536
imp 7512 89
imp 7513 89
imp 3221 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 5883 7526
imp 7527 89
imp 7528 89
all 7529
imp 3884 3654
imp 7531 89
imp 7532 89
imp 3221 7533
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
imp 7541 89
all 7542
imp 7543 89
imp 5906 7526
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7544 7549
imp 7530 89
imp 7431 7551
all 7552
spec 3559 0 3952
spec 7553 5 7554
spec 7550 1 7555
mp 7431 7556 3952
+ 168 848
= 5 7558
= 17 1
= 6 1
+ 17 848
s 7562
+ 112 848
s 7564
= 7565 1
+ 51 4556
+ 51 7567
+ 222 848
= 1 7569
= 7569 1
+ 4556 7458
+ 4438 7458
= 7573 1
+ 17 7458
+ 51 7575
+ 112 7458
+ 51 7577
= 7578 216
= 7577 1
+ 51 4033
+ 51 4119
= 7582 216
refl 7581
law 7584
subst 7583 4033 4556 4588 7585
spec 4442 51 4448
subst 7580 7581 7567 7586 7587
refl 7576
law 7589
subst 7579 7575 7567 7588 7590
+ 4438 1
= 7592 4441
spec 4481 17 4482
spec 7593 7458 7594
subst 7574 7576 7568 7591 7595
+ 4556 848
+ 4438 848
= 7598 7592
refl 7597
law 7600
subst 7599 848 7458 7478 7601
+ 1 848
= 7569 7603
refl 7558
law 7605
subst 7604 168 4556 4603 7606
subst 7571 7597 7572 7602 7607
subst 7571 7572 7568 7596 7608
subst 7570 7558 7568 7609 7606
+ 7567 51
+ 51 4438
+ 7612 51
= 7613 1
+ 4556 51
+ 51 7615
+ 4438 51
+ 51 7617
= 7618 216
= 7617 1
spec 7593 51 7594
subst 7620 7581 7567 7586 7621
refl 7616
law 7623
subst 7619 7615 7567 7622 7624
+ 7612 1
+ 51 7592
= 7626 7627
spec 4481 4556 4482
spec 7628 51 7629
subst 7614 7616 7568 7625 7630
s 7567
= 1 7613
+ 7567 0
s 7634
+ 7612 0
s 7636
= 7637 193
add0 7567
law 7639
refl 7635
law 7641
subst 7638 7634 7567 7640 7642
addS 7567 0
law 7644
subst 7614 7635 7632 7643 7645
refl 7611
law 7647
subst 7633 7611 7632 7646 7648
= 7565 193
= 7564 1
= 7564 113
refl 7562
law 7653
subst 7652 848 7458 7478 7654
subst 7651 7575 7567 7588 7655
refl 7563
law 7657
subst 7650 7562 7567 7656 7658
subst 7566 7632 7611 7649 7659
subst 7566 7611 7568 7631 7660
subst 7566 7568 7558 7610 7661
= 1 7564
imp 5906 7663
spec 7664 1 3952
mp 5883 7665 3952
refl 193
law 7667
subst 1384 1 7562 7666 7668
subst 7561 7563 7558 7662 7669
spec 3322 1 3952
spec 3321 5 7671
mp 7525 7672 3952
subst 7560 193 7558 7670 7673
intro 7674
mp 7525 3952 3952
intro 7676
intro 7677
mp 7527 3952 7678
intro 7679
dne 7680
mp 7525 7675 7681
intro 7682
mp 5883 3952 3952
intro 7684
intro 7685
mp 7527 3952 7686
intro 7687
dne 7688
mp 5883 7683 7689
intro 7690
mp 7528 7691 3952
mp 7559 3952 7692
intro 7693
gen 7694
mp 7530 7557 7695
intro 7696
dne 7697
intro 7698
gen 7699
intro 7700
gen 7701
mp 7437 7511 7702
mp 3903 3952 7703
imp 3916 3439
imp 7705 89
imp 7706 89
imp 3221 7707
imp 7708 89
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
* 848 6
+ 7719 849
= 1 7720
imp 7718 7721
all 7722
imp 3935 7723
all 7724
imp 3916 3352
imp 7726 89
imp 7727 89
imp 3221 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
* 848 0
+ 7740 849
= 1 7741
imp 7739 7742
all 7743
ind 3935
+ 51 848
= 7746 1
+ 51 7458
= 7741 1
+ 0 7748
spec 3 7748 3952
+ 0 849
= 7752 2
= 849 1
+ 7458 51
+ 7458 1
+ 51 216
= 7756 7757
spec 4481 51 4482
spec 7758 51 7759
s 7458
= 1 7755
= 7755 1
+ 7458 0
s 7764
= 7765 193
add0 7458
law 7767
refl 7765
law 7769
subst 7766 7764 7458 7768 7770
addS 7458 0
law 7772
subst 7763 7765 7761 7771 7773
refl 7755
law 7775
subst 7762 7755 7761 7774 7776
= 849 193
refl 849
law 7779
subst 7778 848 7458 7478 7780
subst 7754 7761 7755 7777 7781
subst 7754 7755 7748 7760 7782
refl 7752
law 7784
subst 7753 849 7748 7783 7785
+ 1 849
= 7741 7787
= 7740 1
* 7458 0
mul0 7458
law 7791
* 1 0
= 7740 7793
refl 7740
law 7795
subst 7794 848 7458 7478 7796
subst 7789 7790 0 7792 7797
refl 7741
law 7799
subst 7788 7740 0 7798 7800
subst 7749 7752 7750 7786 7801
subst 7749 7750 7748 7751 7802
subst 7742 7741 7748 7803 7800
= 7746 216
refl 7746
law 7806
subst 7805 848 7458 7478 7807
subst 7747 7748 7741 7804 7808
imp 3884 3393
imp 7810 89
imp 7811 89
imp 3221 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
all 7821
imp 7822 89
= 1 7746
imp 7823 7824
spec 3902 51 3952
spec 7825 1 7826
imp 7739 7823
spec 3409 51 3952
spec 7828 1 7829
mp 7739 7830 3952
mp 7823 7827 7831
subst 104 7746 7741 7809 7832
intro 7833
gen 7834
mp 7744 7745 7835
imp 3916 3482
imp 7837 89
imp 7838 89
imp 3221 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
imp 3884 3536
imp 7851 89
imp 7852 89
imp 3221 7853
imp 7854 89
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 7850 7865
imp 7866 89
imp 7867 89
all 7868
imp 3916 3654
imp 7870 89
imp 7871 89
imp 3221 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 7877 89
all 7878
imp 7879 89
imp 7880 89
all 7881
imp 7882 89
imp 3916 3790
imp 7884 89
imp 7885 89
imp 3221 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 7897 7865
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 7883 7902
imp 7869 89
imp 7718 7904
all 7905
spec 3559 51 3952
spec 7906 5 7907
spec 7903 1 7908
mp 7718 7909 3952
* 848 168
+ 7911 849
= 5 7912
= 3899 1
* 848 17
+ 7915 849
+ 7916 848
* 848 112
+ 7918 849
+ 7919 848
= 7920 1
+ 17 17
+ 51 7922
+ 51 7923
+ 51 7924
+ 51 7925
+ 51 7926
* 848 222
+ 7928 849
= 1 7929
= 7929 1
+ 7924 7748
+ 112 112
+ 51 7933
+ 51 7934
+ 7935 7748
= 7936 1
+ 7923 7748
+ 51 7938
+ 7934 7748
+ 51 7940
= 7941 216
= 7940 1
+ 7922 7748
+ 51 7944
+ 7933 7748
+ 51 7946
= 7947 216
= 7946 1
+ 17 7568
+ 51 7612
+ 112 7951
= 7952 1
+ 17 7567
+ 51 7954
+ 112 7612
+ 51 7956
= 7957 216
= 7956 1
+ 17 4556
+ 51 7960
+ 112 4438
+ 51 7962
= 7963 216
spec 4442 17 4448
refl 7961
law 7966
subst 7964 7960 7923 7965 7967
spec 4442 4556 4448
subst 7959 7961 7924 7968 7969
refl 7955
law 7971
subst 7958 7954 7924 7970 7972
spec 4442 7567 4448
subst 7953 7955 7925 7973 7974
+ 17 7748
+ 17 7976
+ 112 7748
+ 112 7978
= 7979 113
= 7978 1
spec 4442 7458 4448
subst 7981 7576 7568 7591 7982
refl 7977
law 7984
subst 7980 7976 7568 7983 7985
+ 7933 1
+ 112 113
= 7987 7988
spec 4466 17 4467
spec 7989 7748 7990
subst 7949 7977 7950 7986 7991
subst 7949 7950 7925 7975 7992
refl 7945
law 7994
subst 7948 7944 7925 7993 7995
+ 7934 1
+ 51 7987
= 7997 7998
spec 4481 7922 4482
spec 7999 7748 8000
subst 7943 7945 7926 7996 8001
refl 7939
law 8003
subst 7942 7938 7926 8002 8004
+ 7935 1
+ 51 7997
= 8006 8007
spec 4481 7923 4482
spec 8008 7748 8009
subst 7937 7939 7927 8005 8010
+ 7924 849
+ 7935 849
= 8013 8006
refl 8012
law 8015
subst 8014 849 7748 7783 8016
= 7929 7787
= 7928 1
* 7458 4556
* 7458 4438
= 8021 1
+ 4556 4556
+ 4438 4438
= 8024 1
spec 7593 4556 7594
subst 8025 7961 7924 7968 8026
* 51 4556
+ 8028 8028
* 51 4438
+ 8030 8030
= 8031 1
+ 4556 8028
+ 4438 8030
= 8034 7592
= 8030 1
* 51 51
* 51 17
+ 8037 8038
* 51 112
+ 8037 8040
= 8041 1
+ 51 8038
+ 51 8040
= 8044 216
spec 56 17 3952
refl 8043
law 8047
subst 8045 8038 17 8046 8048
+ 1 8040
= 8041 8050
spec 56 51 3952
refl 8039
law 8053
subst 8051 8037 51 8052 8054
subst 8042 8043 4556 8049 8055
* 51 216
+ 8037 55
= 8057 8058
* 51 8
* 51 5
+ 8061 55
= 8060 8062
all 8063
spec 74 51 3952
spec 8064 51 8065
spec 8059 17 8066
subst 8036 8039 4556 8056 8067
refl 8033
law 8069
subst 8035 8028 4556 8068 8070
+ 1 8030
= 8031 8072
refl 8029
law 8074
subst 8073 8028 4556 8068 8075
subst 8032 8033 8023 8071 8076
* 7458 1
+ 55 55
= 8078 8079
* 4027 1
+ 55 59
= 8081 8082
all 8083
spec 80 51 3952
spec 8084 51 8085
spec 8080 4556 8086
subst 8022 8029 8023 8077 8087
subst 8022 8023 7924 8027 8088
* 7458 168
* 7458 222
= 8091 8078
refl 8090
law 8093
subst 8092 168 4556 4603 8094
* 1 222
= 7928 8096
refl 7911
law 8098
subst 8097 848 7458 7478 8099
subst 8019 8090 8020 8095 8100
subst 8019 8020 7924 8089 8101
refl 7912
law 8103
subst 8018 7911 7924 8102 8104
subst 7931 8012 7932 8017 8105
subst 7931 7932 7927 8011 8106
subst 7930 7912 7927 8107 8104
+ 7925 7458
+ 51 7935
+ 8110 7458
= 8111 1
+ 7924 7458
+ 51 8113
+ 7935 7458
+ 51 8115
= 8116 216
= 8115 1
+ 7923 7458
+ 51 8119
+ 7934 7458
+ 51 8121
= 8122 216
= 8121 1
+ 7922 7458
+ 51 8125
+ 7933 7458
+ 51 8127
= 8128 216
= 8127 1
+ 17 7575
+ 112 7577
= 8132 113
refl 8131
law 8134
subst 8133 7575 7567 7588 8135
spec 7989 7458 7990
subst 8130 8131 7954 8136 8137
subst 8130 7954 7924 7970 8138
refl 8126
law 8140
subst 8129 8125 7924 8139 8141
spec 7999 7458 8000
subst 8124 8126 7925 8142 8143
refl 8120
law 8145
subst 8123 8119 7925 8144 8146
spec 8008 7458 8009
subst 8118 8120 7926 8147 8148
refl 8114
law 8150
subst 8117 8113 7926 8149 8151
+ 8110 1
+ 51 8006
= 8153 8154
spec 4481 7924 4482
spec 8155 7458 8156
subst 8112 8114 7927 8152 8157
+ 7925 848
+ 8110 848
= 8160 8153
refl 8159
law 8162
subst 8161 848 7458 7478 8163
= 7920 7603
= 7919 1
+ 7922 849
+ 7933 849
= 8168 7987
refl 8167
law 8170
subst 8169 849 7748 7783 8171
= 7919 7787
= 7918 1
* 7458 17
* 7458 112
= 8176 1
+ 8038 8038
+ 8040 8040
= 8179 1
+ 17 8038
+ 112 8040
= 8182 113
refl 8181
law 8184
subst 8183 8038 17 8046 8185
= 8179 8050
refl 8178
law 8188
subst 8187 8038 17 8046 8189
subst 8180 8181 7922 8186 8190
spec 8080 17 8086
subst 8177 8178 7922 8191 8192
* 1 112
= 7918 8194
refl 7915
law 8196
subst 8195 848 7458 7478 8197
subst 8174 8175 7922 8193 8198
refl 7916
law 8200
subst 8173 7915 7922 8199 8201
subst 8166 8167 7944 8172 8202
subst 8166 7944 7925 7993 8203
refl 7917
law 8205
subst 8165 7916 7925 8204 8206
subst 7921 8159 8109 8164 8207
subst 7921 8109 7927 8158 8208
subst 7921 7927 7912 8108 8209
= 3899 7603
= 1 7919
imp 7897 8212
spec 8213 1 3952
mp 7850 8214 3952
refl 7603
law 8216
subst 8211 1 7916 8215 8217
subst 7914 7917 7912 8210 8218
spec 3902 1 3952
spec 3901 5 8220
mp 7864 8221 3952
subst 7560 7603 7912 8219 8222
intro 8223
mp 7864 3952 3952
intro 8225
intro 8226
mp 7866 3952 8227
intro 8228
dne 8229
mp 7864 8224 8230
intro 8231
mp 7850 3952 3952
intro 8233
intro 8234
mp 7866 3952 8235
intro 8236
dne 8237
mp 7850 8232 8238
intro 8239
mp 7867 8240 3952
mp 7913 3952 8241
intro 8242
gen 8243
mp 7869 7910 8244
intro 8245
dne 8246
intro 8247
gen 8248
intro 8249
gen 8250
mp 7725 7836 8251
mp 3936 7704 8252
intro 8253
mp 3939 7417 8254
intro 8255
mp 3942 7009 8256
intro 8257
mp 3945 5834 8258
intro 8259
mp 3948 5193 8260
intro 8261
mp 3951 4706 8262
intro 8263
intro 8264
mp 3936 8265 8252
intro 8266
mp 3903 8267 7703
intro 8268
mp 3872 8269 7416
intro 8270
mp 3818 8271 7008
intro 8272
mp 3812 8273 5833
intro 8274
mp 3744 8275 5192
intro 8276
mp 3724 8277 4705
intro 8278
imp 3496 104
imp 3625 8280
all 8281
all 8282
all 8283
imp 3712 8284
all 8285
imp 4011 104
imp 4727 8287
all 8288
all 8289
all 8290
ind 3712
spec 4809 1 4810
mp 4011 8293 3952
subst 3997 1 168 8294 4018
subst 7560 168 1 8295 4812
intro 8296
intro 8297
gen 8298
gen 8299
gen 8300
mp 8291 8292 8301
imp 3668 104
imp 5950 8303
all 8304
all 8305
imp 8283 8306
all 8307
imp 4148 104
imp 5987 8309
all 8310
all 8311
ind 8283
imp 6164 7560
imp 6068 8314
imp 3761 3393
imp 8316 89
imp 8317 89
imp 3221 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 8329 104
imp 6098 8330
all 8331
imp 4262 3482
imp 8333 89
imp 8334 89
imp 3221 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
all 8344
imp 8345 89
imp 8346 104
imp 6129 8347
all 8348
all 8349
spec 8350 51 3952
spec 8332 5 8351
spec 8315 1 8352
mp 6051 8353 6168
spec 6165 1 6166
mp 4148 8355 3952
mp 4118 8354 8356
intro 8357
intro 8358
gen 8359
gen 8360
mp 8312 8313 8361
imp 5814 89
imp 4852 8363
imp 8364 89
imp 8365 89
all 8366
imp 4171 6278
imp 8368 89
imp 8369 89
imp 3221 8370
imp 8371 89
imp 8372 89
all 8373
imp 8374 89
imp 8375 89
all 8376
imp 8377 89
imp 8378 89
all 8379
imp 8380 89
imp 4235 5744
imp 8382 89
imp 8383 89
imp 3221 8384
imp 8385 89
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
all 8393
imp 8394 89
imp 5032 4929
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8395 8400
imp 4887 3439
imp 8402 89
imp 8403 89
imp 3221 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
all 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 5399 3536
imp 8416 89
imp 8417 89
imp 3221 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 5078 8430
imp 8431 89
imp 8432 89
all 8433
imp 8434 89
imp 8415 8435
all 8436
spec 3559 127 3952
spec 8437 112 8438
spec 8401 5 8439
mp 8381 8440 3952
= 112 17
imp 3251 4953
imp 8443 89
imp 8444 89
imp 4262 8445
imp 8446 89
imp 8447 89
imp 3221 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
all 8457
imp 8458 89
imp 4262 6482
imp 8460 89
imp 8461 89
imp 3221 8462
imp 8463 89
imp 8464 89
all 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 4914 3482
imp 8474 89
imp 8475 89
imp 3221 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
= 127 1
imp 8487 8488
imp 6819 8489
imp 5399 5710
imp 8491 89
imp 8492 89
imp 3221 8493
imp 8494 89
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
all 8499
imp 8500 89
imp 8501 89
all 8502
imp 8503 89
imp 5399 3790
imp 8505 89
imp 8506 89
imp 3221 8507
imp 8508 89
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
all 8516
imp 8517 89
imp 8518 104
imp 8504 8519
all 8520
imp 5464 3482
imp 8522 89
imp 8523 89
imp 3221 8524
imp 8525 89
imp 8526 89
all 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 104
imp 5478 8536
all 8537
all 8538
spec 8539 5 3952
spec 8521 112 8540
spec 8490 17 8541
mp 8473 8542 3952
imp 3520 5348
imp 8544 89
imp 8545 89
imp 4914 8546
imp 8547 89
imp 8548 89
imp 3221 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
subst 4793 5 1 3952 4814
subst 8560 1 5 8561 3952
mp 8459 8543 8562
intro 8563
imp 5032 7560
imp 6702 8565
imp 5050 5607
imp 8567 89
imp 8568 89
imp 3221 8569
imp 8570 89
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
all 8578
imp 8579 89
imp 5050 5428
imp 8581 89
imp 8582 89
imp 3221 8583
imp 8584 89
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
all 8592
imp 8593 89
imp 8594 104
imp 8580 8595
all 8596
spec 8597 5 3952
spec 8566 1 8598
mp 4984 8599 3952
mp 4852 8600 3952
mp 104 8564 8601
intro 8602
mp 5814 3952 3952
intro 8604
intro 8605
mp 8364 3952 8606
intro 8607
dne 8608
mp 5814 8603 8609
intro 8610
mp 4852 3952 3952
intro 8612
intro 8613
mp 8364 3952 8614
intro 8615
dne 8616
mp 4852 8611 8617
intro 8618
mp 8365 8619 3952
mp 8442 3952 8620
intro 8621
gen 8622
mp 8367 8441 8623
intro 8624
dne 8625
intro 8626
mp 6207 8627 6984
intro 8628
mp 4185 8629 6989
intro 8630
mp 6210 8631 3952
mp 37 3952 8632
intro 8633
gen 8634
mp 6212 6214 8635
intro 8636
dne 8637
intro 8638
intro 8639
gen 8640
gen 8641
intro 8642
gen 8643
mp 8308 8362 8644
intro 8645
gen 8646
mp 8286 8302 8647
mp 3713 8279 8648
intro 8649
imp 3966 89
all 8651
imp 8652 89
all 8653
imp 3678 8654
all 8655
imp 3320 89
all 8657
imp 8658 89
all 8659
ind 3678
spec 8657 193 3952
spec 3604 1 3952
mp 3604 8662 8663
intro 8664
gen 8665
mp 8660 8661 8666
imp 3453 89
all 8668
imp 8669 89
imp 8653 8670
all 8671
imp 3366 89
all 8673
imp 8674 89
ind 8653
imp 3407 89
all 8677
spec 3677 51 3952
imp 4148 89
all 8680
imp 8681 89
spec 8680 1 3952
imp 4118 4148
spec 3607 5 3952
spec 8684 1 8685
mp 3407 8686 3952
mp 3366 8683 8687
intro 8688
mp 8682 3952 8689
intro 8690
gen 8691
mp 8678 8679 8692
intro 8693
dne 8694
mp 8675 8676 8695
imp 3668 89
all 8697
imp 8698 89
imp 3639 89
all 8700
imp 4647 89
all 8702
imp 8703 89
spec 8704 1 3952
imp 4838 89
all 8706
imp 8707 89
spec 8706 1 3952
imp 3761 3482
imp 8710 89
imp 8711 89
imp 3221 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
all 8721
imp 8722 89
imp 8723 4838
imp 4970 8724
imp 4662 8395
imp 4984 8726
all 8727
imp 4887 3611
imp 8729 89
imp 8730 89
imp 3221 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
imp 8739 89
all 8740
imp 8741 89
imp 4887 3654
imp 8743 89
imp 8744 89
imp 3221 8745
imp 8746 89
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 5145 8756
imp 8742 8757
all 8758
all 8759
spec 3673 112 3952
spec 8760 17 8761
spec 8728 5 8762
spec 8725 1 8763
mp 3625 8764 3952
mp 3639 8765 3952
mp 3668 8709 8766
intro 8767
mp 8708 3952 8768
intro 8769
gen 8770
mp 8701 8705 8771
intro 8772
dne 8773
mp 8699 3952 8774
intro 8775
gen 8776
mp 8652 3952 8777
intro 8778
dne 8779
intro 8780
gen 8781
mp 8672 8696 8782
intro 8783
gen 8784
mp 8656 8667 8785
mp 3679 8650 8786
intro 8787
imp 5542 4953
imp 8789 89
imp 8790 89
imp 4235 8791
imp 8792 89
imp 8793 89
imp 3221 8794
imp 8795 89
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
all 8803
imp 8804 89
imp 5585 5348
imp 8806 89
imp 8807 89
imp 4887 8808
imp 8809 89
imp 8810 89
imp 3221 8811
imp 8812 89
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
all 8820
imp 8821 89
imp 5633 6802
imp 8823 89
imp 8824 89
imp 5050 8825
imp 8826 89
imp 8827 89
imp 3221 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
all 8837
imp 8838 89
= 5038 3238
imp 8840 89
all 8841
imp 8842 89
+ 3243 5036
= 112 8844
imp 8845 89
all 8846
imp 8847 89
imp 8848 89
imp 8843 8849
imp 8850 89
imp 8851 6832
imp 8852 89
imp 8853 89
imp 6527 8854
imp 8855 89
imp 8856 89
imp 3221 8857
imp 8858 89
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
= 6515 3238
imp 8869 89
all 8870
imp 8871 89
+ 3243 5451
= 112 8873
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
imp 8872 8878
imp 8879 89
= 4902 3253
imp 8881 89
all 8882
imp 8883 89
+ 3258 798
= 112 8885
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 8884 8890
imp 8891 89
imp 8892 89
imp 8880 8893
imp 8894 89
imp 8895 89
imp 6578 8896
imp 8897 89
imp 8898 89
imp 3221 8899
imp 8900 89
imp 8901 89
all 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
all 8908
imp 8909 89
* 849 2962
= 169 8911
imp 8912 89
all 8913
imp 8914 89
imp 8915 808
all 8916
all 8917
* 849 563
= 169 8919
imp 8920 89
all 8921
imp 8922 89
+ 8911 17
s 8924
* 8925 112
s 8926
= 7 8927
imp 8928 89
all 8929
imp 8930 89
* 1 8927
+ 8932 5
= 127 8933
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 8931 8938
imp 8939 89
imp 528 8940
imp 8923 8941
all 8942
all 8943
imp 8944 89
imp 8918 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
* 849 4221
= 169 8953
imp 8954 89
all 8955
imp 8956 89
imp 870 264
imp 8957 8958
all 8959
all 8960
+ 8953 17
s 8962
* 8963 112
s 8964
= 7 8965
imp 8966 89
all 8967
imp 8968 89
* 1 8965
+ 8970 5
= 127 8971
imp 8972 89
all 8973
imp 8974 89
imp 8975 89
imp 8969 8976
imp 8977 89
imp 699 8978
imp 511 8979
all 8980
all 8981
imp 8982 89
imp 8961 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
* 849 193
imp 1107 264
imp 683 8993
all 8994
all 8995
imp 748 828
imp 511 8997
all 8998
all 8999
imp 9000 89
imp 8996 9001
imp 9002 89
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
all 9007
imp 9008 89
all 9009
* 849 222
* 168 1098
s 9012
= 7 9013
imp 9014 89
all 9015
imp 9016 89
* 1 9013
+ 9018 5
= 1733 9019
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 9017 9024
imp 9025 89
imp 9026 264
imp 683 9027
all 9028
all 9029
= 798 692
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
imp 689 9035
imp 9036 89
imp 9037 828
imp 511 9038
all 9039
all 9040
imp 9041 89
imp 9030 9042
imp 9043 89
imp 9044 89
all 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
all 9050
all 9051
* 168 1733
s 9053
= 7 9054
imp 9055 89
all 9056
imp 9057 89
* 1 9054
+ 9059 5
= 2050 9060
imp 9061 89
all 9062
imp 9063 89
imp 9064 89
imp 9058 9065
imp 9066 89
imp 9067 264
imp 683 9068
all 9069
all 9070
imp 9071 833
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
all 9079
all 9080
all 9081
= 2528 800
imp 9083 89
all 9084
imp 9085 89
imp 9086 89
imp 797 9087
imp 9088 89
imp 9089 264
imp 683 9090
all 9091
all 9092
imp 9093 833
imp 9094 89
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
all 9099
imp 9100 89
all 9101
all 9102
all 9103
all 9104
spec 846 364 3952
spec 9105 127 9106
spec 9082 17 9107
spec 9052 5 9108
spec 9010 9011 9109
spec 8991 8992 9110
= 6566 3238
imp 9112 89
all 9113
imp 9114 89
+ 3243 6564
= 112 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9115 9121
imp 9122 89
= 5387 3253
imp 9124 89
all 9125
imp 9126 89
+ 3258 861
= 112 9128
imp 9129 89
all 9130
imp 9131 89
imp 9132 89
imp 9127 9133
imp 9134 89
imp 9135 89
imp 9123 9136
imp 9137 89
imp 9138 89
imp 6626 9139
imp 9140 89
imp 9141 89
imp 3221 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
s 2528
s 9154
+ 9155 1
= 9156 3223
imp 9157 89
all 9158
imp 9159 89
+ 3228 9154
= 112 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 9160 9166
imp 9167 89
= 6614 3238
imp 9169 89
all 9170
imp 9171 89
+ 3243 6612
= 112 9173
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9172 9178
imp 9179 89
= 5452 3253
imp 9181 89
all 9182
imp 9183 89
+ 3258 1098
= 112 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9184 9190
imp 9191 89
imp 9192 89
imp 9180 9193
imp 9194 89
imp 9195 89
imp 9168 9196
imp 9197 89
imp 9198 89
imp 3221 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
+ 4873 1725
= 562 9211
imp 9212 89
all 9213
imp 9214 89
imp 9215 3565
all 9216
all 9217
all 9218
all 9219
= 6515 1023
imp 9221 89
all 9222
imp 9223 89
+ 1028 5451
= 17 9225
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
imp 9224 9230
imp 9231 89
= 5387 1040
imp 9233 89
all 9234
imp 9235 89
+ 1045 861
= 17 9237
imp 9238 89
all 9239
imp 9240 89
imp 9241 89
imp 9236 9242
imp 9243 89
= 4902 1057
imp 9245 89
all 9246
imp 9247 89
+ 1062 798
= 17 9249
imp 9250 89
all 9251
imp 9252 89
imp 9253 89
imp 9248 9254
imp 9255 89
imp 9256 89
imp 9244 9257
imp 9258 89
imp 9259 89
imp 9232 9260
imp 9261 89
+ 1264 112
* 849 9263
s 9264
* 9265 5
s 9266
= 5452 9267
imp 9268 89
all 9269
imp 9270 89
* 1 9267
+ 9272 1098
= 17 9273
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 9271 9278
imp 9279 89
+ 9264 51
s 9281
* 9282 5
s 9283
= 4902 9284
imp 9285 89
all 9286
imp 9287 89
* 1 9284
+ 9289 798
= 17 9290
imp 9291 89
all 9292
imp 9293 89
imp 9294 89
imp 9288 9295
imp 9296 89
+ 9264 848
s 9298
* 9299 5
s 9300
= 4250 9301
imp 9302 89
all 9303
imp 9304 89
* 1 9301
+ 9306 739
= 17 9307
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 9305 9312
imp 9313 89
imp 9314 89
imp 9297 9315
imp 9316 89
imp 9317 89
imp 9280 9318
imp 9319 89
* 849 9211
= 169 9321
imp 9322 89
all 9323
imp 9324 89
imp 2396 264
imp 9325 9326
all 9327
all 9328
+ 2962 563
* 849 9330
s 9331
* 9332 5
s 9333
= 6614 9334
imp 9335 89
all 9336
imp 9337 89
* 1 9334
+ 9339 6612
= 17 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9338 9345
imp 9346 89
+ 9331 51
s 9348
* 9349 5
s 9350
= 6566 9351
imp 9352 89
all 9353
imp 9354 89
* 1 9351
+ 9356 6564
= 17 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9355 9362
imp 9363 89
+ 9331 848
s 9365
* 9366 5
s 9367
= 5387 9368
imp 9369 89
all 9370
imp 9371 89
* 1 9368
+ 9373 861
= 17 9374
imp 9375 89
all 9376
imp 9377 89
imp 9378 89
imp 9372 9379
imp 9380 89
imp 9381 89
imp 9364 9382
imp 9383 89
imp 9384 89
imp 9347 9385
imp 9386 89
imp 9387 89
imp 9329 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
+ 5036 2962
* 849 9396
= 169 9397
imp 9398 89
all 9399
imp 9400 89
imp 528 264
imp 9401 9402
all 9403
all 9404
+ 4221 1264
* 849 9406
s 9407
* 9408 5
s 9409
= 9156 9410
imp 9411 89
all 9412
imp 9413 89
* 1 9410
+ 9415 9154
= 17 9416
imp 9417 89
all 9418
imp 9419 89
imp 9420 89
imp 9414 9421
imp 9422 89
+ 9407 51
s 9424
* 9425 5
s 9426
= 6614 9427
imp 9428 89
all 9429
imp 9430 89
* 1 9427
+ 9432 6612
= 17 9433
imp 9434 89
all 9435
imp 9436 89
imp 9437 89
imp 9431 9438
imp 9439 89
+ 9407 848
s 9441
* 9442 5
s 9443
= 665 9444
imp 9445 89
all 9446
imp 9447 89
* 1 9444
+ 9449 112
= 17 9450
imp 9451 89
all 9452
imp 9453 89
imp 9454 89
imp 9448 9455
imp 9456 89
imp 9457 89
imp 9440 9458
imp 9459 89
imp 9460 89
imp 9423 9461
imp 9462 89
imp 9463 89
imp 9405 9464
imp 9465 89
imp 9466 89
all 9467
imp 9468 89
imp 9469 89
all 9470
imp 9471 89
+ 5451 4221
* 849 9473
= 169 9474
imp 9475 89
all 9476
imp 9477 89
imp 9478 700
all 9479
all 9480
s 2535
s 9482
+ 9483 1
s 9321
* 9485 5
s 9486
= 9484 9487
imp 9488 89
all 9489
imp 9490 89
* 1 9487
+ 9492 9482
= 17 9493
imp 9494 89
all 9495
imp 9496 89
imp 9497 89
imp 9491 9498
imp 9499 89
+ 9321 51
s 9501
* 9502 5
s 9503
= 562 9504
imp 9505 89
all 9506
imp 9507 89
* 1 9504
+ 9509 127
= 17 9510
imp 9511 89
all 9512
imp 9513 89
imp 9514 89
imp 9508 9515
imp 9516 89
+ 9321 848
s 9518
* 9519 5
s 9520
= 665 9521
imp 9522 89
all 9523
imp 9524 89
* 1 9521
+ 9526 112
= 17 9527
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
imp 9525 9532
imp 9533 89
imp 9534 89
imp 9517 9535
imp 9536 89
imp 9537 89
imp 9500 9538
imp 9539 89
imp 9540 89
imp 9481 9541
imp 9542 89
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
all 9549
+ 6564 4873
* 849 9551
= 169 9552
imp 9553 89
all 9554
imp 9555 89
imp 748 264
imp 9556 9557
all 9558
all 9559
s 9397
* 9561 5
s 9562
= 1019 9563
imp 9564 89
all 9565
imp 9566 89
* 1 9563
+ 9568 364
= 17 9569
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 9567 9574
imp 9575 89
+ 9397 51
s 9577
* 9578 5
s 9579
= 562 9580
imp 9581 89
all 9582
imp 9583 89
* 1 9580
+ 9585 127
= 17 9586
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 9584 9591
imp 9592 89
+ 9397 848
s 9594
* 9595 5
s 9596
= 665 9597
imp 9598 89
all 9599
imp 9600 89
* 1 9597
+ 9602 112
= 17 9603
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
imp 9601 9608
imp 9609 89
imp 9610 89
imp 9593 9611
imp 9612 89
imp 9613 89
imp 9576 9614
imp 9615 89
imp 9616 89
imp 9560 9617
imp 9618 89
imp 9619 89
all 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
all 9625
all 9626
+ 563 168
= 861 800
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 797 9633
imp 9634 89
imp 9635 264
imp 1015 9636
all 9637
all 9638
imp 9639 1077
imp 9640 89
imp 9641 89
all 9642
imp 9643 89
imp 9644 89
all 9645
imp 9646 89
all 9647
all 9648
all 9649
all 9650
spec 1090 5 3952
spec 9651 1 9652
spec 1088 9628 9653
spec 9627 5036 9654
spec 9550 4873 9655
spec 9472 690 9656
= 9484 3223
imp 9658 89
all 9659
imp 9660 89
+ 3228 9482
= 112 9662
imp 9663 89
all 9664
imp 9665 89
imp 9666 89
imp 9661 9667
imp 9668 89
= 9156 3238
imp 9670 89
all 9671
imp 9672 89
+ 3243 9154
= 112 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9673 9679
imp 9680 89
= 6897 3253
imp 9682 89
all 9683
imp 9684 89
+ 3258 1733
= 112 9686
imp 9687 89
all 9688
imp 9689 89
imp 9690 89
imp 9685 9691
imp 9692 89
imp 9693 89
imp 9681 9694
imp 9695 89
imp 9696 89
imp 9669 9697
imp 9698 89
imp 9699 89
imp 3221 9700
imp 9701 89
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
all 9706
imp 9707 89
imp 9708 89
all 9709
imp 9710 89
v n17
s 9712
s 9713
+ 9714 1
= 9715 3223
imp 9716 89
all 9717
imp 9718 89
+ 3228 9713
= 112 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9719 9725
imp 9726 89
= 9484 3238
imp 9728 89
all 9729
imp 9730 89
+ 3243 9482
= 112 9732
imp 9733 89
all 9734
imp 9735 89
imp 9736 89
imp 9731 9737
imp 9738 89
+ 6612 1
= 9740 3253
imp 9741 89
all 9742
imp 9743 89
+ 3258 2050
= 112 9745
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
imp 9744 9750
imp 9751 89
imp 9752 89
imp 9739 9753
imp 9754 89
imp 9755 89
imp 9727 9756
imp 9757 89
imp 9758 89
imp 3221 9759
imp 9760 89
imp 9761 89
all 9762
imp 9763 89
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
all 9768
imp 9769 89
= 7 9406
imp 9771 89
all 9772
imp 9773 89
= 9740 3238
imp 9775 89
all 9776
imp 9777 89
+ 3243 2050
= 112 9779
imp 9780 89
all 9781
imp 9782 89
imp 9783 89
imp 9778 9784
imp 9785 89
imp 9786 9694
imp 9787 89
imp 9788 89
imp 9168 9789
imp 9790 89
imp 9791 89
imp 9774 9792
imp 9793 89
imp 9794 89
all 9795
imp 9796 89
+ 9154 1
= 9798 3223
imp 9799 89
all 9800
imp 9801 89
+ 3228 2528
= 112 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9802 9808
imp 9809 89
= 6897 3238
imp 9811 89
all 9812
imp 9813 89
+ 3243 1733
= 112 9815
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
imp 9814 9820
imp 9821 89
imp 9822 9193
imp 9823 89
imp 9824 89
imp 9810 9825
imp 9826 89
imp 9827 89
imp 9774 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
imp 9797 9834
imp 9835 89
= 7 9211
imp 9837 89
all 9838
imp 9839 89
* 1397 112
s 9841
= 9484 9842
imp 9843 89
all 9844
imp 9845 89
* 1 9842
+ 9847 9482
= 127 9848
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 9846 9853
imp 9854 89
* 1414 112
s 9856
= 9798 9857
imp 9858 89
all 9859
imp 9860 89
* 1 9857
+ 9862 2528
= 127 9863
imp 9864 89
all 9865
imp 9866 89
imp 9867 89
imp 9861 9868
imp 9869 89
* 1431 112
s 9871
= 169 9872
imp 9873 89
all 9874
imp 9875 89
* 1 9872
+ 9877 17
= 127 9878
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
imp 9876 9883
imp 9884 89
imp 9885 89
imp 9870 9886
imp 9887 89
imp 9888 89
imp 9855 9889
imp 9890 89
imp 9891 89
imp 9840 9892
imp 9893 89
imp 9894 89
all 9895
imp 9896 89
+ 9482 1
= 9898 9842
imp 9899 89
all 9900
imp 9901 89
+ 9847 2535
= 127 9903
imp 9904 89
all 9905
imp 9906 89
imp 9907 89
imp 9902 9908
imp 9909 89
= 169 9857
imp 9911 89
all 9912
imp 9913 89
+ 9862 17
= 127 9915
imp 9916 89
all 9917
imp 9918 89
imp 9919 89
imp 9914 9920
imp 9921 89
= 6897 9872
imp 9923 89
all 9924
imp 9925 89
+ 9877 1733
= 127 9927
imp 9928 89
all 9929
imp 9930 89
imp 9931 89
imp 9926 9932
imp 9933 89
imp 9934 89
imp 9922 9935
imp 9936 89
imp 9937 89
imp 9910 9938
imp 9939 89
imp 9940 89
imp 9840 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9897 9947
imp 9948 89
imp 9949 89
all 9950
imp 9951 89
= 6564 0
= 798 6514
imp 9953 9954
= 6612 193
= 169 9842
imp 9957 89
all 9958
imp 9959 89
+ 9847 17
= 127 9961
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 9960 9966
imp 9967 89
= 1680 9857
imp 9969 89
all 9970
imp 9971 89
+ 9862 51
= 127 9973
imp 9974 89
all 9975
imp 9976 89
imp 9977 89
imp 9972 9978
imp 9979 89
imp 9980 9935
imp 9981 89
imp 9982 89
imp 9968 9983
imp 9984 89
imp 9985 89
imp 9840 9986
imp 9987 89
imp 9988 89
all 9989
imp 9990 89
imp 9953 9991
imp 9956 9992
all 9993
= 9154 6
= 7 9473
imp 9996 89
all 9997
imp 9998 89
v n18
s 10000
s 10001
+ 10002 1
* 1397 364
s 10004
= 10003 10005
imp 10006 89
all 10007
imp 10008 89
* 1 10005
+ 10010 10001
= 512 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10009 10016
imp 10017 89
* 1414 364
s 10019
= 665 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 112
= 512 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
* 1431 364
s 10034
= 169 10035
imp 10036 89
all 10037
imp 10038 89
* 1 10035
+ 10040 17
= 512 10041
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 10039 10046
imp 10047 89
imp 10048 89
imp 10033 10049
imp 10050 89
imp 10051 89
imp 10018 10052
imp 10053 89
imp 10054 89
imp 9999 10055
imp 10056 89
imp 10057 89
all 10058
imp 10059 89
= 562 10005
imp 10061 89
all 10062
imp 10063 89
+ 10010 127
= 512 10065
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
imp 10064 10070
imp 10071 89
= 169 10020
imp 10073 89
all 10074
imp 10075 89
+ 10025 17
= 512 10077
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
imp 10076 10082
imp 10083 89
= 9798 10035
imp 10085 89
all 10086
imp 10087 89
+ 10040 2528
= 512 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10088 10094
imp 10095 89
imp 10096 89
imp 10084 10097
imp 10098 89
imp 10099 89
imp 10072 10100
imp 10101 89
imp 10102 89
imp 9999 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
imp 10108 89
imp 10060 10109
imp 10110 89
imp 10111 89
all 10112
imp 10113 89
imp 9956 10114
imp 9995 10115
all 10116
all 10117
imp 10118 89
imp 9994 10119
imp 10120 89
imp 10121 89
imp 9955 10122
imp 10123 89
= 690 943
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 941 10129
imp 10130 89
= 690 958
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 956 10136
imp 10137 89
= 690 973
imp 10139 89
all 10140
imp 10141 89
imp 10142 89
imp 971 10143
imp 10144 89
imp 10145 89
imp 10138 10146
imp 10147 89
imp 10148 89
imp 10131 10149
imp 10150 89
= 798 1853
imp 10152 89
all 10153
imp 10154 89
imp 10155 89
imp 1852 10156
imp 10157 89
= 798 1865
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
imp 1864 10163
imp 10164 89
= 798 1877
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 1876 10170
imp 10171 89
imp 10172 89
imp 10165 10173
imp 10174 89
imp 10175 89
imp 10158 10176
imp 10177 89
imp 10178 89
imp 1667 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
imp 1660 10184
imp 1663 10185
all 10186
= 1098 1904
imp 10188 89
all 10189
imp 10190 89
imp 10191 89
imp 1903 10192
imp 10193 89
= 1098 1550
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
imp 1548 10199
imp 10200 89
= 1098 1565
imp 10202 89
all 10203
imp 10204 89
imp 10205 89
imp 1563 10206
imp 10207 89
imp 10208 89
imp 10201 10209
imp 10210 89
imp 10211 89
imp 10194 10212
imp 10213 89
imp 10214 89
imp 1724 10215
imp 10216 89
imp 10217 89
all 10218
imp 10219 89
= 1098 1535
imp 10221 89
all 10222
imp 10223 89
imp 10224 89
imp 1533 10225
imp 10226 89
= 1098 1924
imp 10228 89
all 10229
imp 10230 89
imp 10231 89
imp 1923 10232
imp 10233 89
= 1098 1936
imp 10235 89
all 10236
imp 10237 89
imp 10238 89
imp 1935 10239
imp 10240 89
imp 10241 89
imp 10234 10242
imp 10243 89
imp 10244 89
imp 10227 10245
imp 10246 89
imp 10247 89
imp 1724 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10220 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 1663 10259
imp 1720 10260
all 10261
all 10262
imp 10263 89
imp 10187 10264
imp 10265 89
imp 10266 89
imp 1662 10267
imp 10268 89
imp 10151 10269
imp 567 10270
all 10271
all 10272
all 10273
all 10274
= 127 9662
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 9661 10280
imp 10281 89
= 127 9674
imp 10283 89
all 10284
imp 10285 89
imp 10286 89
imp 9673 10287
imp 10288 89
= 127 9686
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 9685 10294
imp 10295 89
imp 10296 89
imp 10289 10297
imp 10298 89
imp 10299 89
imp 10282 10300
imp 10301 89
imp 10302 89
imp 10275 10303
imp 10304 89
imp 10305 89
all 10306
imp 10307 89
imp 10308 89
all 10309
imp 10310 89
spec 9768 5 3952
spec 10309 1 3952
s 9473
= 562 10314
imp 10315 89
all 10316
imp 10317 89
imp 10318 3565
all 10319
all 10320
all 10321
all 10322
imp 10323 9388
imp 10324 89
+ 1725 561
spec 9202 10326 3952
= 562 9473
imp 10328 89
all 10329
imp 10330 89
imp 10331 2753
all 10332
all 10333
all 10334
all 10335
imp 9401 2357
all 10337
all 10338
= 562 9551
imp 10340 89
all 10341
imp 10342 89
imp 10343 2361
all 10344
all 10345
all 10346
all 10347
* 9408 17
s 10349
= 9156 10350
imp 10351 89
all 10352
imp 10353 89
* 1 10350
+ 10355 9154
= 112 10356
imp 10357 89
all 10358
imp 10359 89
imp 10360 89
imp 10354 10361
imp 10362 89
* 9425 17
s 10364
= 6614 10365
imp 10366 89
all 10367
imp 10368 89
* 1 10365
+ 10370 6612
= 112 10371
imp 10372 89
all 10373
imp 10374 89
imp 10375 89
imp 10369 10376
imp 10377 89
* 9442 17
s 10379
= 7 10380
imp 10381 89
all 10382
imp 10383 89
* 1 10380
+ 10385 5
= 112 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 10384 10391
imp 10392 89
imp 10393 89
imp 10378 10394
imp 10395 89
imp 10396 89
imp 10363 10397
imp 10398 89
= 6612 0
= 1 6565
imp 10400 10401
= 9154 193
= 7 9396
imp 10404 89
all 10405
imp 10406 89
* 1397 127
s 10408
= 169 10409
imp 10410 89
all 10411
imp 10412 89
* 1 10409
+ 10414 17
= 364 10415
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 10413 10420
imp 10421 89
* 1414 127
s 10423
= 1680 10424
imp 10425 89
all 10426
imp 10427 89
* 1 10424
+ 10429 51
= 364 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10428 10435
imp 10436 89
* 1431 127
s 10438
= 665 10439
imp 10440 89
all 10441
imp 10442 89
* 1 10439
+ 10444 112
= 364 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10443 10450
imp 10451 89
imp 10452 89
imp 10437 10453
imp 10454 89
imp 10455 89
imp 10422 10456
imp 10457 89
imp 10458 89
imp 10407 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
imp 10400 10464
imp 10403 10465
all 10466
= 9482 6
= 7 9551
imp 10469 89
all 10470
imp 10471 89
v n19
s 10473
s 10474
+ 10475 1
* 1397 512
s 10477
= 10476 10478
imp 10479 89
all 10480
imp 10481 89
* 1 10478
+ 10483 10474
= 519 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10482 10489
imp 10490 89
* 1414 512
s 10492
= 665 10493
imp 10494 89
all 10495
imp 10496 89
* 1 10493
+ 10498 112
= 519 10499
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
imp 10497 10504
imp 10505 89
* 1431 512
s 10507
= 169 10508
imp 10509 89
all 10510
imp 10511 89
* 1 10508
+ 10513 17
= 519 10514
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
imp 10512 10519
imp 10520 89
imp 10521 89
imp 10506 10522
imp 10523 89
imp 10524 89
imp 10491 10525
imp 10526 89
imp 10527 89
imp 10472 10528
imp 10529 89
imp 10530 89
all 10531
imp 10532 89
= 562 10478
imp 10534 89
all 10535
imp 10536 89
+ 10483 127
= 519 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10537 10543
imp 10544 89
= 169 10493
imp 10546 89
all 10547
imp 10548 89
+ 10498 17
= 519 10550
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
imp 10549 10555
imp 10556 89
= 1019 10508
imp 10558 89
all 10559
imp 10560 89
+ 10513 364
= 519 10562
imp 10563 89
all 10564
imp 10565 89
imp 10566 89
imp 10561 10567
imp 10568 89
imp 10569 89
imp 10557 10570
imp 10571 89
imp 10572 89
imp 10545 10573
imp 10574 89
imp 10575 89
imp 10472 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
imp 10533 10582
imp 10583 89
imp 10584 89
all 10585
imp 10586 89
imp 10403 10587
imp 10468 10588
all 10589
all 10590
imp 10591 89
imp 10467 10592
imp 10593 89
imp 10594 89
imp 10402 10595
imp 10596 89
s 9551
= 562 10598
imp 10599 89
all 10600
imp 10601 89
imp 10602 2367
all 10603
all 10604
all 10605
all 10606
imp 10597 10607
imp 10399 10608
imp 10348 10609
imp 10339 10610
imp 699 2396
imp 9478 10612
all 10613
all 10614
+ 6612 5036
= 562 10616
imp 10617 89
all 10618
imp 10619 89
imp 10620 2657
all 10621
all 10622
all 10623
all 10624
* 9485 112
s 10626
= 9484 10627
imp 10628 89
all 10629
imp 10630 89
* 1 10627
+ 10632 9482
= 127 10633
imp 10634 89
all 10635
imp 10636 89
imp 10637 89
imp 10631 10638
imp 10639 89
* 9502 112
s 10641
= 169 10642
imp 10643 89
all 10644
imp 10645 89
* 1 10642
+ 10647 17
= 127 10648
imp 10649 89
all 10650
imp 10651 89
imp 10652 89
imp 10646 10653
imp 10654 89
* 9519 112
s 10656
= 7 10657
imp 10658 89
all 10659
imp 10660 89
* 1 10657
+ 10662 5
= 127 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10661 10668
imp 10669 89
imp 10670 89
imp 10655 10671
imp 10672 89
imp 10673 89
imp 10640 10674
imp 10675 89
= 9154 0
imp 10677 1661
= 9482 193
= 169 10005
imp 10680 89
all 10681
imp 10682 89
+ 10010 17
= 512 10684
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10683 10689
imp 10690 89
= 1680 10020
imp 10692 89
all 10693
imp 10694 89
+ 10025 51
= 512 10696
imp 10697 89
all 10698
imp 10699 89
imp 10700 89
imp 10695 10701
imp 10702 89
= 665 10035
imp 10704 89
all 10705
imp 10706 89
+ 10040 112
= 512 10708
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
imp 10707 10713
imp 10714 89
imp 10715 89
imp 10703 10716
imp 10717 89
imp 10718 89
imp 10691 10719
imp 10720 89
imp 10721 89
imp 9999 10722
imp 10723 89
imp 10724 89
all 10725
imp 10726 89
imp 1660 10727
imp 10679 10728
all 10729
= 9713 6
= 7 10616
imp 10732 89
all 10733
imp 10734 89
v n20
s 10736
s 10737
+ 10738 1
= 10739 1460
imp 10740 89
all 10741
imp 10742 89
+ 1465 10737
= 690 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10743 10749
imp 10750 89
imp 10751 1507
imp 10752 89
imp 10753 89
imp 10735 10754
imp 10755 89
imp 10756 89
all 10757
imp 10758 89
= 169 1475
imp 10760 89
all 10761
imp 10762 89
+ 1480 17
= 690 10764
imp 10765 89
all 10766
imp 10767 89
imp 10768 89
imp 10763 10769
imp 10770 89
= 1019 1490
imp 10772 89
all 10773
imp 10774 89
+ 1495 364
= 690 10776
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
imp 10775 10781
imp 10782 89
imp 10783 89
imp 10771 10784
imp 10785 89
imp 10786 89
imp 1473 10787
imp 10788 89
imp 10789 89
imp 10735 10790
imp 10791 89
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10759 10796
imp 10797 89
imp 10798 89
all 10799
imp 10800 89
imp 1663 10801
imp 10731 10802
all 10803
all 10804
imp 10805 89
imp 10730 10806
imp 10807 89
imp 10808 89
imp 10678 10809
imp 10810 89
s 10616
= 562 10812
imp 10813 89
all 10814
imp 10815 89
imp 10816 2753
all 10817
all 10818
all 10819
all 10820
imp 10811 10821
imp 10676 10822
imp 10625 10823
imp 10615 10824
all 10825
imp 9556 749
all 10827
all 10828
+ 9154 5451
= 562 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 3211
all 10835
all 10836
all 10837
all 10838
* 9561 127
s 10840
= 665 10841
imp 10842 89
all 10843
imp 10844 89
* 1 10841
+ 10846 112
= 364 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10845 10852
imp 10853 89
* 9578 127
s 10855
= 169 10856
imp 10857 89
all 10858
imp 10859 89
* 1 10856
+ 10861 17
= 364 10862
imp 10863 89
all 10864
imp 10865 89
imp 10866 89
imp 10860 10867
imp 10868 89
* 9595 127
s 10870
= 7 10871
imp 10872 89
all 10873
imp 10874 89
* 1 10871
+ 10876 5
= 364 10877
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
imp 10875 10882
imp 10883 89
imp 10884 89
imp 10869 10885
imp 10886 89
imp 10887 89
imp 10854 10888
imp 10889 89
= 169 10478
imp 10891 89
all 10892
imp 10893 89
+ 10483 17
= 519 10895
imp 10896 89
all 10897
imp 10898 89
imp 10899 89
imp 10894 10900
imp 10901 89
= 1680 10493
imp 10903 89
all 10904
imp 10905 89
+ 10498 51
= 519 10907
imp 10908 89
all 10909
imp 10910 89
imp 10911 89
imp 10906 10912
imp 10913 89
= 665 10508
imp 10915 89
all 10916
imp 10917 89
+ 10513 112
= 519 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10918 10924
imp 10925 89
imp 10926 89
imp 10914 10927
imp 10928 89
imp 10929 89
imp 10902 10930
imp 10931 89
imp 10932 89
imp 10472 10933
imp 10934 89
imp 10935 89
all 10936
imp 10937 89
imp 1660 10938
imp 1663 10939
all 10940
= 7 10830
imp 10942 89
all 10943
imp 10944 89
= 1726 1591
imp 10946 89
all 10947
imp 10948 89
+ 1596 519
= 739 10950
imp 10951 89
all 10952
imp 10953 89
imp 10954 89
imp 10949 10955
imp 10956 89
imp 10957 1638
imp 10958 89
imp 10959 89
imp 10945 10960
imp 10961 89
imp 10962 89
all 10963
imp 10964 89
= 169 1606
imp 10966 89
all 10967
imp 10968 89
+ 1611 17
= 739 10970
imp 10971 89
all 10972
imp 10973 89
imp 10974 89
imp 10969 10975
imp 10976 89
= 1019 1621
imp 10978 89
all 10979
imp 10980 89
+ 1626 364
= 739 10982
imp 10983 89
all 10984
imp 10985 89
imp 10986 89
imp 10981 10987
imp 10988 89
imp 10989 89
imp 10977 10990
imp 10991 89
imp 10992 89
imp 1604 10993
imp 10994 89
imp 10995 89
imp 10945 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 11001 89
imp 10965 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
imp 1663 11007
imp 1720 11008
all 11009
all 11010
imp 11011 89
imp 10941 11012
imp 11013 89
imp 11014 89
imp 1662 11015
imp 11016 89
s 10830
= 562 11018
imp 11019 89
all 11020
imp 11021 89
imp 11022 2361
all 11023
all 11024
all 11025
all 11026
imp 11017 11027
imp 10890 11028
imp 10839 11029
imp 10829 11030
all 11031
all 11032
= 739 692
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 689 11038
imp 11039 89
imp 870 11040
imp 2774 11041
all 11042
all 11043
* 880 1098
s 11045
= 665 11046
imp 11047 89
all 11048
imp 11049 89
* 1 11046
+ 11051 112
= 1733 11052
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11050 11057
imp 11058 89
* 897 1098
s 11060
= 169 11061
imp 11062 89
all 11063
imp 11064 89
* 1 11061
+ 11066 17
= 1733 11067
imp 11068 89
all 11069
imp 11070 89
imp 11071 89
imp 11065 11072
imp 11073 89
* 914 1098
s 11075
= 7 11076
imp 11077 89
all 11078
imp 11079 89
* 1 11076
+ 11081 5
= 1733 11082
imp 11083 89
all 11084
imp 11085 89
imp 11086 89
imp 11080 11087
imp 11088 89
imp 11089 89
imp 11074 11090
imp 11091 89
imp 11092 89
imp 11059 11093
imp 11094 89
= 169 3091
imp 11096 89
all 11097
imp 11098 89
+ 3096 17
= 2528 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11099 11105
imp 11106 89
= 1680 3106
imp 11108 89
all 11109
imp 11110 89
+ 3111 51
= 2528 11112
imp 11113 89
all 11114
imp 11115 89
imp 11116 89
imp 11111 11117
imp 11118 89
= 665 3121
imp 11120 89
all 11121
imp 11122 89
+ 3126 112
= 2528 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11123 11129
imp 11130 89
imp 11131 89
imp 11119 11132
imp 11133 89
imp 11134 89
imp 11107 11135
imp 11136 89
imp 11137 89
imp 1667 11138
imp 11139 89
imp 11140 89
all 11141
imp 11142 89
imp 1660 11143
imp 1663 11144
all 11145
* 1397 2535
s 11147
= 1726 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 519
= 9712 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
* 1414 2535
s 11162
= 665 11163
imp 11164 89
all 11165
imp 11166 89
* 1 11163
+ 11168 112
= 9712 11169
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 11167 11174
imp 11175 89
* 1431 2535
s 11177
= 169 11178
imp 11179 89
all 11180
imp 11181 89
* 1 11178
+ 11183 17
= 9712 11184
imp 11185 89
all 11186
imp 11187 89
imp 11188 89
imp 11182 11189
imp 11190 89
imp 11191 89
imp 11176 11192
imp 11193 89
imp 11194 89
imp 11161 11195
imp 11196 89
imp 11197 89
imp 1724 11198
imp 11199 89
imp 11200 89
all 11201
imp 11202 89
= 562 11148
imp 11204 89
all 11205
imp 11206 89
+ 11153 127
= 9712 11208
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
imp 11207 11213
imp 11214 89
= 169 11163
imp 11216 89
all 11217
imp 11218 89
+ 11168 17
= 9712 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
imp 11219 11225
imp 11226 89
= 1019 11178
imp 11228 89
all 11229
imp 11230 89
+ 11183 364
= 9712 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
imp 11239 89
imp 11227 11240
imp 11241 89
imp 11242 89
imp 11215 11243
imp 11244 89
imp 11245 89
imp 1724 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11203 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 1663 11257
imp 1720 11258
all 11259
all 11260
imp 11261 89
imp 11146 11262
imp 11263 89
imp 11264 89
imp 1662 11265
imp 11266 89
imp 11095 11267
imp 2782 11268
all 11269
all 11270
all 11271
all 11272
= 519 2795
imp 11274 89
all 11275
imp 11276 89
imp 11277 89
imp 2793 11278
imp 11279 89
= 519 2810
imp 11281 89
all 11282
imp 11283 89
imp 11284 89
imp 2808 11285
imp 11286 89
= 519 2825
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 2823 11292
imp 11293 89
imp 11294 89
imp 11287 11295
imp 11296 89
imp 11297 89
imp 11280 11298
imp 11299 89
= 739 2843
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 2842 11305
imp 11306 89
= 739 2855
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 2854 11312
imp 11313 89
= 739 2867
imp 11315 89
all 11316
imp 11317 89
imp 11318 89
imp 2866 11319
imp 11320 89
imp 11321 89
imp 11314 11322
imp 11323 89
imp 11324 89
imp 11307 11325
imp 11326 89
imp 11327 89
imp 1667 11328
imp 11329 89
imp 11330 89
all 11331
imp 11332 89
imp 1660 11333
imp 1663 11334
all 11335
= 861 2894
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 2893 11341
imp 11342 89
= 861 1422
imp 11344 89
all 11345
imp 11346 89
imp 11347 89
imp 1420 11348
imp 11349 89
= 861 1439
imp 11351 89
all 11352
imp 11353 89
imp 11354 89
imp 1437 11355
imp 11356 89
imp 11357 89
imp 11350 11358
imp 11359 89
imp 11360 89
imp 11343 11361
imp 11362 89
imp 11363 89
imp 1724 11364
imp 11365 89
imp 11366 89
all 11367
imp 11368 89
= 861 1405
imp 11370 89
all 11371
imp 11372 89
imp 11373 89
imp 1403 11374
imp 11375 89
= 861 2914
imp 11377 89
all 11378
imp 11379 89
imp 11380 89
imp 2913 11381
imp 11382 89
= 861 2926
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
imp 2925 11388
imp 11389 89
imp 11390 89
imp 11383 11391
imp 11392 89
imp 11393 89
imp 11376 11394
imp 11395 89
imp 11396 89
imp 1724 11397
imp 11398 89
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11369 11403
imp 11404 89
imp 11405 89
all 11406
imp 11407 89
imp 1663 11408
imp 1720 11409
all 11410
all 11411
imp 11412 89
imp 11336 11413
imp 11414 89
imp 11415 89
imp 1662 11416
imp 11417 89
= 861 1136
imp 11419 89
all 11420
imp 11421 89
imp 11422 89
imp 1134 11423
imp 11424 89
= 861 1151
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 1149 11430
imp 11431 89
= 861 1166
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
imp 1164 11437
imp 11438 89
imp 11439 89
imp 11432 11440
imp 11441 89
imp 11442 89
imp 11425 11443
imp 11444 89
= 1733 1991
imp 11446 89
all 11447
imp 11448 89
imp 11449 89
imp 1989 11450
imp 11451 89
= 1733 2006
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 2004 11457
imp 11458 89
= 1733 2021
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 2019 11464
imp 11465 89
imp 11466 89
imp 11459 11467
imp 11468 89
imp 11469 89
imp 11452 11470
imp 11471 89
imp 11472 89
imp 1667 11473
imp 11474 89
imp 11475 89
all 11476
imp 11477 89
imp 1660 11478
imp 1663 11479
all 11480
= 2528 2052
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
imp 2049 11486
imp 11487 89
= 2528 2067
imp 11489 89
all 11490
imp 11491 89
imp 11492 89
imp 2065 11493
imp 11494 89
= 2528 2082
imp 11496 89
all 11497
imp 11498 89
imp 11499 89
imp 2080 11500
imp 11501 89
imp 11502 89
imp 11495 11503
imp 11504 89
imp 11505 89
imp 11488 11506
imp 11507 89
imp 11508 89
imp 1724 11509
imp 11510 89
imp 11511 89
all 11512
imp 11513 89
= 2528 2106
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 2105 11519
imp 11520 89
= 2528 2118
imp 11522 89
all 11523
imp 11524 89
imp 11525 89
imp 2117 11526
imp 11527 89
= 2528 2130
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 2129 11533
imp 11534 89
imp 11535 89
imp 11528 11536
imp 11537 89
imp 11538 89
imp 11521 11539
imp 11540 89
imp 11541 89
imp 1724 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
imp 11514 11548
imp 11549 89
imp 11550 89
all 11551
imp 11552 89
imp 1663 11553
imp 1720 11554
all 11555
all 11556
imp 11557 89
imp 11481 11558
imp 11559 89
imp 11560 89
imp 1662 11561
imp 11562 89
imp 11445 11563
imp 2966 11564
all 11565
all 11566
all 11567
all 11568
imp 11418 11569
imp 11300 11570
imp 11273 11571
imp 11044 11572
all 11573
all 11574
all 11575
all 11576
imp 1107 699
imp 2774 11578
all 11579
all 11580
* 880 1733
s 11582
= 665 11583
imp 11584 89
all 11585
imp 11586 89
* 1 11583
+ 11588 112
= 2050 11589
imp 11590 89
all 11591
imp 11592 89
imp 11593 89
imp 11587 11594
imp 11595 89
* 897 1733
s 11597
= 169 11598
imp 11599 89
all 11600
imp 11601 89
* 1 11598
+ 11603 17
= 2050 11604
imp 11605 89
all 11606
imp 11607 89
imp 11608 89
imp 11602 11609
imp 11610 89
* 914 1733
s 11612
= 7 11613
imp 11614 89
all 11615
imp 11616 89
* 1 11613
+ 11618 5
= 2050 11619
imp 11620 89
all 11621
imp 11622 89
imp 11623 89
imp 11617 11624
imp 11625 89
imp 11626 89
imp 11611 11627
imp 11628 89
imp 11629 89
imp 11596 11630
imp 11631 89
= 169 2530
imp 11633 89
all 11634
imp 11635 89
+ 2536 17
= 2535 11637
imp 11638 89
all 11639
imp 11640 89
imp 11641 89
imp 11636 11642
imp 11643 89
= 1680 2546
imp 11645 89
all 11646
imp 11647 89
+ 2551 51
= 2535 11649
imp 11650 89
all 11651
imp 11652 89
imp 11653 89
imp 11648 11654
imp 11655 89
= 665 2561
imp 11657 89
all 11658
imp 11659 89
+ 2566 112
= 2535 11661
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
imp 11660 11666
imp 11667 89
imp 11668 89
imp 11656 11669
imp 11670 89
imp 11671 89
imp 11644 11672
imp 11673 89
imp 11674 89
imp 1667 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 1660 11680
imp 1663 11681
all 11682
* 1397 9712
s 11684
= 1726 11685
imp 11686 89
all 11687
imp 11688 89
* 1 11685
+ 11690 519
= 10000 11691
imp 11692 89
all 11693
imp 11694 89
imp 11695 89
imp 11689 11696
imp 11697 89
* 1414 9712
s 11699
= 665 11700
imp 11701 89
all 11702
imp 11703 89
* 1 11700
+ 11705 112
= 10000 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
imp 11704 11711
imp 11712 89
* 1431 9712
s 11714
= 169 11715
imp 11716 89
all 11717
imp 11718 89
* 1 11715
+ 11720 17
= 10000 11721
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
imp 11719 11726
imp 11727 89
imp 11728 89
imp 11713 11729
imp 11730 89
imp 11731 89
imp 11698 11732
imp 11733 89
imp 11734 89
imp 1724 11735
imp 11736 89
imp 11737 89
all 11738
imp 11739 89
= 562 11685
imp 11741 89
all 11742
imp 11743 89
+ 11690 127
= 10000 11745
imp 11746 89
all 11747
imp 11748 89
imp 11749 89
imp 11744 11750
imp 11751 89
= 169 11700
imp 11753 89
all 11754
imp 11755 89
+ 11705 17
= 10000 11757
imp 11758 89
all 11759
imp 11760 89
imp 11761 89
imp 11756 11762
imp 11763 89
= 1019 11715
imp 11765 89
all 11766
imp 11767 89
+ 11720 364
= 10000 11769
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
imp 11768 11774
imp 11775 89
imp 11776 89
imp 11764 11777
imp 11778 89
imp 11779 89
imp 11752 11780
imp 11781 89
imp 11782 89
imp 1724 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
imp 11740 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 1663 11794
imp 1720 11795
all 11796
all 11797
imp 11798 89
imp 11683 11799
imp 11800 89
imp 11801 89
imp 1662 11802
imp 11803 89
imp 11632 11804
imp 2782 11805
all 11806
all 11807
all 11808
all 11809
imp 11810 2973
imp 11581 11811
all 11812
all 11813
all 11814
all 11815
all 11816
= 1733 800
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 797 11822
imp 11823 89
imp 11824 699
imp 2774 11825
all 11826
all 11827
= 2528 2433
imp 11829 89
all 11830
imp 11831 89
imp 11832 89
imp 2431 11833
imp 11834 89
= 2528 2448
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 2446 11840
imp 11841 89
= 2528 2463
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 2461 11847
imp 11848 89
imp 11849 89
imp 11842 11850
imp 11851 89
imp 11852 89
imp 11835 11853
imp 11854 89
= 9712 2481
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 2480 11860
imp 11861 89
= 9712 2493
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 2492 11867
imp 11868 89
= 9712 2505
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 2504 11874
imp 11875 89
imp 11876 89
imp 11869 11877
imp 11878 89
imp 11879 89
imp 11862 11880
imp 11881 89
imp 11882 89
imp 1667 11883
imp 11884 89
imp 11885 89
all 11886
imp 11887 89
imp 1660 11888
imp 1663 11889
all 11890
= 10473 2537
imp 11892 89
all 11893
imp 11894 89
imp 11895 89
imp 2534 11896
imp 11897 89
= 10473 2552
imp 11899 89
all 11900
imp 11901 89
imp 11902 89
imp 2550 11903
imp 11904 89
= 10473 2567
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 2565 11910
imp 11911 89
imp 11912 89
imp 11905 11913
imp 11914 89
imp 11915 89
imp 11898 11916
imp 11917 89
imp 11918 89
imp 1724 11919
imp 11920 89
imp 11921 89
all 11922
imp 11923 89
= 10473 2591
imp 11925 89
all 11926
imp 11927 89
imp 11928 89
imp 2590 11929
imp 11930 89
= 10473 2603
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 2602 11936
imp 11937 89
= 10473 2615
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 2614 11943
imp 11944 89
imp 11945 89
imp 11938 11946
imp 11947 89
imp 11948 89
imp 11931 11949
imp 11950 89
imp 11951 89
imp 1724 11952
imp 11953 89
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11924 11958
imp 11959 89
imp 11960 89
all 11961
imp 11962 89
imp 1663 11963
imp 1720 11964
all 11965
all 11966
imp 11967 89
imp 11891 11968
imp 11969 89
imp 11970 89
imp 1662 11971
imp 11972 89
imp 11855 11973
imp 2782 11974
all 11975
all 11976
all 11977
all 11978
imp 11979 2973
imp 11828 11980
all 11981
all 11982
all 11983
all 11984
all 11985
all 11986
spec 2982 112 3952
spec 11987 17 11988
spec 11817 5 11989
spec 11577 1 11990
spec 2978 10326 11991
spec 11033 6564 11992
spec 10826 5451 11993
spec 10611 798 11994
mp 9329 11995 3952
mp 10336 11996 3952
mp 9387 11997 3952
mp 10124 11998 3952
mp 10323 3952 11999
mp 9387 12000 3952
intro 12001
mp 10325 10327 12002
intro 12003
mp 9204 10313 12004
intro 12005
mp 10311 10312 12006
intro 12007
intro 12008
= 0 6564
= 216 6612
imp 12011 89
all 12012
imp 12013 89
= 0 1
imp 12015 89
imp 283 12016
spec 189 0 3952
spec 12017 6564 12018
spec 220 1733 3952
mp 12014 12019 12020
= 1 6612
refl 6564
law 12023
subst 12022 6564 0 3952 12024
mp 12010 12021 12025
intro 12026
dne 12027
intro 12028
mp 9955 3952 12029
intro 12029
gen 12031
mp 9994 3952 12032
= 1019 10478
imp 12034 89
all 12035
imp 12036 89
+ 10483 364
= 519 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 89
imp 12037 12043
imp 12044 89
= 9898 10508
imp 12046 89
all 12047
imp 12048 89
+ 10513 2535
= 519 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12049 12055
imp 12056 89
imp 12057 89
imp 10557 12058
imp 12059 89
imp 12060 89
imp 12045 12061
imp 12062 89
imp 12063 89
imp 10472 12064
imp 12065 89
imp 12066 89
all 12067
imp 12068 89
imp 12069 89
imp 10533 12070
imp 12071 89
imp 12072 89
all 12073
imp 12074 89
= 2528 1
imp 10403 12076
spec 1386 2050 3952
spec 12077 1 12078
mp 9956 12079 3952
+ 10001 1
= 12081 10493
imp 12082 89
all 12083
imp 12084 89
+ 10498 10000
= 519 12086
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 12085 12091
imp 12092 89
imp 12093 10522
imp 12094 89
imp 12095 89
imp 10491 12096
imp 12097 89
imp 12098 89
imp 10472 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
= 665 10478
imp 12105 89
all 12106
imp 12107 89
+ 10483 112
= 519 12109
imp 12110 89
all 12111
imp 12112 89
imp 12113 89
imp 12108 12114
imp 12115 89
imp 12116 12061
imp 12117 89
imp 12118 89
imp 10472 12119
imp 12120 89
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12104 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
= 2535 1
imp 10679 12131
spec 1386 2528 3952
spec 12132 5 12133
mp 9995 12134 3952
subst 12130 2528 5 12135 3952
subst 12075 2050 1 12080 12136
intro 12137
intro 12138
gen 12139
gen 12140
mp 10118 12033 12141
intro 12142
mp 10121 12030 12143
intro 12144
mp 10124 12009 12145
intro 12146
spec 9950 861 3952
mp 9836 12148 3952
intro 12149
mp 9952 12147 12150
intro 12151
= 3749 9330
imp 12153 89
all 12154
imp 12155 89
s 1011
* 12157 5
s 12158
= 6614 12159
imp 12160 89
all 12161
imp 12162 89
* 1 12159
+ 12164 6612
= 17 12165
imp 12166 89
all 12167
imp 12168 89
imp 12169 89
imp 12163 12170
imp 12171 89
+ 1011 51
s 12173
* 12174 5
s 12175
= 6897 12176
imp 12177 89
all 12178
imp 12179 89
* 1 12176
+ 12181 1733
= 17 12182
imp 12183 89
all 12184
imp 12185 89
imp 12186 89
imp 12180 12187
imp 12188 89
+ 1011 848
s 12190
* 12191 5
s 12192
= 5452 12193
imp 12194 89
all 12195
imp 12196 89
* 1 12193
+ 12198 1098
= 17 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12197 12204
imp 12205 89
imp 12206 89
imp 12189 12207
imp 12208 89
imp 12209 89
imp 12172 12210
imp 12211 89
imp 12212 89
imp 12156 12213
imp 12214 89
spec 9795 519 3952
= 3749 2962
imp 12217 89
all 12218
imp 12219 89
= 4250 4221
imp 12221 89
all 12222
imp 12223 89
= 4250 5
imp 12225 89
all 12226
imp 12227 89
imp 12228 12228
imp 12224 12229
= 4902 17
imp 12231 89
all 12232
imp 12233 89
= 4902 5
imp 12235 89
all 12236
imp 12237 89
imp 108 12238
imp 12234 12239
all 12240
spec 125 1725 3952
spec 12241 1725 12242
spec 12230 10326 12243
spec 92 1725 3952
mp 12220 12244 12245
= 10326 10326
spec 12154 561 3952
refl 10326
law 12249
mp 12247 12248 12250
intro 12251
mp 12156 12246 12252
mp 12156 3952 12253
* 12157 112
s 12255
= 6614 12256
imp 12257 89
all 12258
imp 12259 89
* 1 12256
+ 12261 6612
= 127 12262
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 12260 12267
imp 12268 89
* 12174 112
s 12270
= 6897 12271
imp 12272 89
all 12273
imp 12274 89
* 1 12271
+ 12276 1733
= 127 12277
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 12275 12282
imp 12283 89
* 12191 112
s 12285
= 5452 12286
imp 12287 89
all 12288
imp 12289 89
* 1 12286
+ 12291 1098
= 127 12292
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
imp 12290 12297
imp 12298 89
imp 12299 89
imp 12284 12300
imp 12301 89
imp 12302 89
imp 12269 12303
imp 12304 89
= 4250 9406
imp 12306 89
all 12307
imp 12308 89
* 849 739
s 12310
* 12311 127
s 12312
= 9156 12313
imp 12314 89
all 12315
imp 12316 89
* 1 12313
+ 12318 9154
= 364 12319
imp 12320 89
all 12321
imp 12322 89
imp 12323 89
imp 12317 12324
imp 12325 89
+ 12310 51
s 12327
* 12328 127
s 12329
= 9740 12330
imp 12331 89
all 12332
imp 12333 89
* 1 12330
+ 12335 2050
= 364 12336
imp 12337 89
all 12338
imp 12339 89
imp 12340 89
imp 12334 12341
imp 12342 89
+ 12310 848
s 12344
* 12345 127
s 12346
= 7 12347
imp 12348 89
all 12349
imp 12350 89
* 1 12347
+ 12352 5
= 364 12353
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 12351 12358
imp 12359 89
imp 12360 89
imp 12343 12361
imp 12362 89
imp 12363 89
imp 12326 12364
imp 12365 89
* 12311 17
s 12367
= 9156 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 9154
= 112 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
* 12328 17
s 12382
= 9740 12383
imp 12384 89
all 12385
imp 12386 89
* 1 12383
+ 12388 2050
= 112 12389
imp 12390 89
all 12391
imp 12392 89
imp 12393 89
imp 12387 12394
imp 12395 89
* 12345 17
s 12397
= 7 12398
imp 12399 89
all 12400
imp 12401 89
* 1 12398
+ 12403 5
= 112 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 12402 12409
imp 12410 89
imp 12411 89
imp 12396 12412
imp 12413 89
imp 12414 89
imp 12381 12415
imp 12416 89
imp 12366 12417
imp 12309 12418
imp 10339 12419
= 4902 9211
imp 12421 89
all 12422
imp 12423 89
* 849 798
s 12425
* 12426 364
s 12427
= 9484 12428
imp 12429 89
all 12430
imp 12431 89
* 1 12428
+ 12433 9482
= 512 12434
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 12432 12439
imp 12440 89
+ 12425 51
s 12442
* 12443 364
s 12444
= 169 12445
imp 12446 89
all 12447
imp 12448 89
* 1 12445
+ 12450 17
= 512 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12449 12456
imp 12457 89
+ 12425 848
s 12459
* 12460 364
s 12461
= 7 12462
imp 12463 89
all 12464
imp 12465 89
* 1 12462
+ 12467 5
= 512 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12466 12473
imp 12474 89
imp 12475 89
imp 12458 12476
imp 12477 89
imp 12478 89
imp 12441 12479
imp 12480 89
* 12426 112
s 12482
= 9484 12483
imp 12484 89
all 12485
imp 12486 89
* 1 12483
+ 12488 9482
= 127 12489
imp 12490 89
all 12491
imp 12492 89
imp 12493 89
imp 12487 12494
imp 12495 89
* 12443 112
s 12497
= 169 12498
imp 12499 89
all 12500
imp 12501 89
* 1 12498
+ 12503 17
= 127 12504
imp 12505 89
all 12506
imp 12507 89
imp 12508 89
imp 12502 12509
imp 12510 89
* 12460 112
s 12512
= 7 12513
imp 12514 89
all 12515
imp 12516 89
* 1 12513
+ 12518 5
= 127 12519
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 12517 12524
imp 12525 89
imp 12526 89
imp 12511 12527
imp 12528 89
imp 12529 89
imp 12496 12530
imp 12531 89
imp 12481 12532
imp 12424 12533
imp 10615 12534
all 12535
= 5387 9396
imp 12537 89
all 12538
imp 12539 89
* 849 861
s 12541
* 12542 512
s 12543
= 665 12544
imp 12545 89
all 12546
imp 12547 89
* 1 12544
+ 12549 112
= 519 12550
imp 12551 89
all 12552
imp 12553 89
imp 12554 89
imp 12548 12555
imp 12556 89
+ 12541 51
s 12558
* 12559 512
s 12560
= 169 12561
imp 12562 89
all 12563
imp 12564 89
* 1 12561
+ 12566 17
= 519 12567
imp 12568 89
all 12569
imp 12570 89
imp 12571 89
imp 12565 12572
imp 12573 89
+ 12541 848
s 12575
* 12576 512
s 12577
= 7 12578
imp 12579 89
all 12580
imp 12581 89
* 1 12578
+ 12583 5
= 519 12584
imp 12585 89
all 12586
imp 12587 89
imp 12588 89
imp 12582 12589
imp 12590 89
imp 12591 89
imp 12574 12592
imp 12593 89
imp 12594 89
imp 12557 12595
imp 12596 89
* 12542 127
s 12598
= 665 12599
imp 12600 89
all 12601
imp 12602 89
* 1 12599
+ 12604 112
= 364 12605
imp 12606 89
all 12607
imp 12608 89
imp 12609 89
imp 12603 12610
imp 12611 89
* 12559 127
s 12613
= 169 12614
imp 12615 89
all 12616
imp 12617 89
* 1 12614
+ 12619 17
= 364 12620
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 12618 12625
imp 12626 89
* 12576 127
s 12628
= 7 12629
imp 12630 89
all 12631
imp 12632 89
* 1 12629
+ 12634 5
= 364 12635
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
imp 12633 12640
imp 12641 89
imp 12642 89
imp 12627 12643
imp 12644 89
imp 12645 89
imp 12612 12646
imp 12647 89
imp 12597 12648
imp 12540 12649
imp 10829 12650
all 12651
all 12652
* 849 10616
= 169 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 2775
all 12659
all 12660
imp 2718 2838
imp 10331 12662
imp 12661 12663
all 12664
all 12665
all 12666
= 798 741
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 738 12672
imp 12673 89
imp 1107 12674
imp 854 12675
all 12676
all 12677
imp 1179 10151
imp 878 12679
imp 12678 12680
all 12681
all 12682
all 12683
all 12684
all 12685
imp 9026 748
imp 854 12687
all 12688
all 12689
imp 3038 986
imp 878 12691
imp 12690 12692
all 12693
all 12694
all 12695
all 12696
all 12697
all 12698
= 2050 863
imp 12700 89
all 12701
imp 12702 89
imp 12703 89
imp 860 12704
imp 12705 89
imp 12706 748
imp 854 12707
all 12708
all 12709
= 1098 888
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 886 12715
imp 12716 89
= 1098 905
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
imp 903 12722
imp 12723 89
= 1098 922
imp 12725 89
all 12726
imp 12727 89
imp 12728 89
imp 920 12729
imp 12730 89
imp 12731 89
imp 12724 12732
imp 12733 89
imp 12734 89
imp 12717 12735
imp 12736 89
imp 12737 986
imp 878 12738
imp 12710 12739
all 12740
all 12741
all 12742
all 12743
all 12744
all 12745
all 12746
spec 997 112 3952
spec 12747 17 12748
spec 12699 5 12749
spec 12686 1 12750
spec 993 10326 12751
spec 12667 519 12752
spec 12653 6564 12753
spec 12536 1098 12754
spec 12420 861 12755
mp 9329 12756 3952
mp 12156 12757 12253
mp 12305 12758 3952
mp 12212 12254 12759
intro 12760
mp 12215 12216 12761
intro 12762
mp 9797 3952 12763
+ 2962 364
s 12765
+ 12766 1
= 12767 9330
imp 12768 89
all 12769
imp 12770 89
* 849 12765
s 12772
* 12773 5
s 12774
= 9740 12775
imp 12776 89
all 12777
imp 12778 89
* 1 12775
+ 12780 2050
= 17 12781
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
imp 12779 12786
imp 12787 89
+ 12772 51
s 12789
* 12790 5
s 12791
= 5452 12792
imp 12793 89
all 12794
imp 12795 89
* 1 12792
+ 12797 1098
= 17 12798
imp 12799 89
all 12800
imp 12801 89
imp 12802 89
imp 12796 12803
imp 12804 89
+ 12772 848
s 12806
* 12807 5
s 12808
= 5387 12809
imp 12810 89
all 12811
imp 12812 89
* 1 12809
+ 12814 861
= 17 12815
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
imp 12813 12820
imp 12821 89
imp 12822 89
imp 12805 12823
imp 12824 89
imp 12825 89
imp 12788 12826
imp 12827 89
imp 12828 89
imp 12771 12829
imp 12830 89
+ 1725 127
spec 9831 12832 3952
+ 4221 512
s 12834
+ 12835 1
= 12836 5
imp 12837 89
all 12838
imp 12839 89
+ 561 1725
+ 563 2962
= 12842 1
+ 127 519
+ 51 12844
+ 51 12845
= 1 9330
= 9330 1
+ 51 519
+ 12849 4507
+ 51 690
+ 51 364
+ 12851 12852
= 12853 1
+ 519 4507
+ 51 12855
+ 690 12852
+ 51 12857
= 12858 216
= 12857 1
+ 519 127
+ 51 12861
+ 690 364
+ 51 12863
= 12864 216
+ 690 1
+ 1 690
= 12866 12867
spec 15 519 3952
spec 12868 127 12869
refl 12862
law 12871
subst 12865 12861 12844 12870 12872
+ 690 216
+ 51 12866
= 12874 12875
+ 739 8
+ 739 1
+ 5 12878
= 12877 12879
all 12880
spec 34 519 3952
spec 12881 51 12882
spec 12876 127 12883
subst 12860 12862 12845 12873 12884
refl 12856
law 12886
subst 12859 12855 12845 12885 12887
+ 12851 1
= 12889 12875
spec 4481 519 4482
spec 12890 4507 12891
subst 12854 12856 12846 12888 12892
+ 12849 561
+ 12851 563
= 12895 12889
= 563 1
spec 5122 51 5123
+ 364 51
= 1 12899
= 12899 1
+ 364 0
s 12902
= 12903 193
add0 127
law 12905
refl 4532
law 12907
subst 12904 4531 127 12906 12908
addS 127 0
law 12910
subst 12901 4532 561 12909 12911
refl 4451
law 12913
subst 12900 4451 561 12912 12914
subst 12897 4451 4507 12898 12915
refl 12894
law 12917
subst 12896 561 4507 12916 12918
+ 1 563
= 9330 12920
= 2962 1
+ 519 51
spec 12868 51 12869
+ 690 51
= 1 12925
= 12925 1
+ 519 0
s 12928
+ 690 0
s 12930
= 12931 193
add0 519
law 12933
refl 12929
law 12935
subst 12932 12928 519 12934 12936
addS 519 0
law 12938
subst 12927 12929 1725 12937 12939
refl 12923
law 12941
subst 12926 12923 1725 12940 12942
subst 12922 12923 12849 12924 12943
subst 12921 1725 12849 12944 12250
subst 12848 12894 12850 12919 12945
subst 12848 12850 12846 12893 12946
subst 12847 10326 12846 12947 12250
+ 4507 12849
+ 12852 12851
= 12950 1
+ 127 12849
+ 51 12952
+ 364 12851
+ 51 12954
= 12955 216
+ 364 216
+ 51 4569
= 12957 12958
+ 512 8
+ 512 1
+ 5 12961
= 12960 12962
all 12963
spec 34 127 3952
spec 12964 51 12965
spec 12959 519 12966
refl 12953
law 12968
subst 12956 12952 12845 12967 12969
+ 12852 1
= 12971 12958
spec 4481 127 4482
spec 12972 12849 12973
subst 12951 12953 12846 12970 12974
+ 4507 1725
+ 12852 2962
= 12977 12971
refl 12976
law 12979
subst 12978 1725 12849 12944 12980
+ 1 2962
= 12842 12982
refl 12841
law 12984
subst 12983 561 4507 12916 12985
subst 12843 12976 12949 12981 12986
subst 12843 12949 12846 12975 12987
subst 12843 12846 10326 12948 12988
+ 1264 4221
= 7 12990
imp 12991 89
all 12992
imp 12993 89
+ 127 1725
+ 364 2962
= 12996 1
= 1 12765
= 12765 1
+ 12849 127
+ 12851 364
= 13001 1
spec 12890 127 12891
subst 13002 12862 12845 12873 13003
= 12765 5121
refl 12832
law 13006
subst 13005 1725 12849 12944 13007
subst 12999 13000 12845 13004 13008
subst 12998 12832 12845 13009 13007
= 12996 4569
refl 12995
law 13012
subst 13011 1725 12849 12944 13013
subst 12997 12952 12845 12967 13014
subst 12997 12845 12832 13010 13015
= 1019 563
imp 13017 89
all 13018
imp 13019 89
= 1265 1264
imp 13021 89
all 13022
imp 13023 89
+ 512 4221
s 13025
+ 13026 1
+ 1264 5
= 13027 13028
imp 13029 89
all 13030
imp 13031 89
imp 12228 13032
imp 13024 13033
= 1726 1725
imp 13035 89
all 13036
imp 13037 89
+ 1725 5
= 5148 13039
imp 13040 89
all 13041
imp 13042 89
imp 108 13043
imp 13038 13044
all 13045
= 3749 112
imp 13047 89
all 13048
imp 13049 89
+ 690 17
s 13051
+ 13052 1
= 13053 135
imp 13054 89
all 13055
imp 13056 89
imp 108 13057
imp 13050 13058
all 13059
all 13060
spec 731 127 3952
spec 13061 561 13062
spec 13046 1725 13063
spec 13034 1725 13064
spec 92 561 3952
mp 13020 13065 13066
mp 12220 13067 12245
subst 12994 12995 12832 13016 13068
subst 12840 12841 10326 12989 13069
mp 12771 3952 13070
* 12773 112
s 13072
= 9740 13073
imp 13074 89
all 13075
imp 13076 89
* 1 13073
+ 13078 2050
= 127 13079
imp 13080 89
all 13081
imp 13082 89
imp 13083 89
imp 13077 13084
imp 13085 89
* 12790 112
s 13087
= 5452 13088
imp 13089 89
all 13090
imp 13091 89
* 1 13088
+ 13093 1098
= 127 13094
imp 13095 89
all 13096
imp 13097 89
imp 13098 89
imp 13092 13099
imp 13100 89
* 12807 112
s 13102
= 5387 13103
imp 13104 89
all 13105
imp 13106 89
* 1 13103
+ 13108 861
= 127 13109
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 13107 13114
imp 13115 89
imp 13116 89
imp 13101 13117
imp 13118 89
imp 13119 89
imp 13086 13120
imp 13121 89
= 12836 9406
imp 13123 89
all 13124
imp 13125 89
* 849 12834
s 13127
* 13128 127
s 13129
= 9798 13130
imp 13131 89
all 13132
imp 13133 89
* 1 13130
+ 13135 2528
= 364 13136
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 13134 13141
imp 13142 89
+ 13127 51
s 13144
* 13145 127
s 13146
= 6897 13147
imp 13148 89
all 13149
imp 13150 89
* 1 13147
+ 13152 1733
= 364 13153
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 13151 13158
imp 13159 89
+ 13127 848
s 13161
* 13162 127
s 13163
= 7 13164
imp 13165 89
all 13166
imp 13167 89
* 1 13164
+ 13169 5
= 364 13170
imp 13171 89
all 13172
imp 13173 89
imp 13174 89
imp 13168 13175
imp 13176 89
imp 13177 89
imp 13160 13178
imp 13179 89
imp 13180 89
imp 13143 13181
imp 13182 89
* 13128 17
s 13184
= 9798 13185
imp 13186 89
all 13187
imp 13188 89
* 1 13185
+ 13190 2528
= 112 13191
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 13189 13196
imp 13197 89
* 13145 17
s 13199
= 6897 13200
imp 13201 89
all 13202
imp 13203 89
* 1 13200
+ 13205 1733
= 112 13206
imp 13207 89
all 13208
imp 13209 89
imp 13210 89
imp 13204 13211
imp 13212 89
* 13162 17
s 13214
= 7 13215
imp 13216 89
all 13217
imp 13218 89
* 1 13215
+ 13220 5
= 112 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13219 13226
imp 13227 89
imp 13228 89
imp 13213 13229
imp 13230 89
imp 13231 89
imp 13198 13232
imp 13233 89
imp 13183 13234
imp 13126 13235
imp 10339 13236
+ 4873 519
s 13238
+ 13239 1
= 13240 9211
imp 13241 89
all 13242
imp 13243 89
* 849 13238
s 13245
* 13246 364
s 13247
= 9898 13248
imp 13249 89
all 13250
imp 13251 89
* 1 13248
+ 13253 2535
= 512 13254
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 13252 13259
imp 13260 89
+ 13245 51
s 13262
* 13263 364
s 13264
= 169 13265
imp 13266 89
all 13267
imp 13268 89
* 1 13265
+ 13270 17
= 512 13271
imp 13272 89
all 13273
imp 13274 89
imp 13275 89
imp 13269 13276
imp 13277 89
+ 13245 848
s 13279
* 13280 364
s 13281
= 7 13282
imp 13283 89
all 13284
imp 13285 89
* 1 13282
+ 13287 5
= 512 13288
imp 13289 89
all 13290
imp 13291 89
imp 13292 89
imp 13286 13293
imp 13294 89
imp 13295 89
imp 13278 13296
imp 13297 89
imp 13298 89
imp 13261 13299
imp 13300 89
* 13246 112
s 13302
= 9898 13303
imp 13304 89
all 13305
imp 13306 89
* 1 13303
+ 13308 2535
= 127 13309
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 13307 13314
imp 13315 89
* 13263 112
s 13317
= 169 13318
imp 13319 89
all 13320
imp 13321 89
* 1 13318
+ 13323 17
= 127 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13322 13329
imp 13330 89
* 13280 112
s 13332
= 7 13333
imp 13334 89
all 13335
imp 13336 89
* 1 13333
+ 13338 5
= 127 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13337 13344
imp 13345 89
imp 13346 89
imp 13331 13347
imp 13348 89
imp 13349 89
imp 13316 13350
imp 13351 89
imp 13301 13352
imp 13244 13353
imp 10615 13354
all 13355
+ 5036 690
s 13357
+ 13358 1
= 13359 9396
imp 13360 89
all 13361
imp 13362 89
* 849 13357
s 13364
* 13365 512
s 13366
= 665 13367
imp 13368 89
all 13369
imp 13370 89
* 1 13367
+ 13372 112
= 519 13373
imp 13374 89
all 13375
imp 13376 89
imp 13377 89
imp 13371 13378
imp 13379 89
+ 13364 51
s 13381
* 13382 512
s 13383
= 169 13384
imp 13385 89
all 13386
imp 13387 89
* 1 13384
+ 13389 17
= 519 13390
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 13388 13395
imp 13396 89
+ 13364 848
s 13398
* 13399 512
s 13400
= 7 13401
imp 13402 89
all 13403
imp 13404 89
* 1 13401
+ 13406 5
= 519 13407
imp 13408 89
all 13409
imp 13410 89
imp 13411 89
imp 13405 13412
imp 13413 89
imp 13414 89
imp 13397 13415
imp 13416 89
imp 13417 89
imp 13380 13418
imp 13419 89
* 13365 127
s 13421
= 665 13422
imp 13423 89
all 13424
imp 13425 89
* 1 13422
+ 13427 112
= 364 13428
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13426 13433
imp 13434 89
* 13382 127
s 13436
= 169 13437
imp 13438 89
all 13439
imp 13440 89
* 1 13437
+ 13442 17
= 364 13443
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 13441 13448
imp 13449 89
* 13399 127
s 13451
= 7 13452
imp 13453 89
all 13454
imp 13455 89
* 1 13452
+ 13457 5
= 364 13458
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 13456 13463
imp 13464 89
imp 13465 89
imp 13450 13466
imp 13467 89
imp 13468 89
imp 13435 13469
imp 13470 89
imp 13420 13471
imp 13363 13472
imp 10829 13473
all 13474
all 13475
spec 12667 12832 12752
spec 13476 1733 13477
spec 13356 861 13478
spec 13237 798 13479
mp 9329 13480 3952
mp 12771 13481 13070
mp 13122 13482 3952
mp 12828 13071 13483
intro 13484
mp 12831 12833 13485
intro 13486
mp 9833 12764 13487
intro 13488
mp 9836 12152 13489
intro 13490
mp 9387 3952 3952
intro 13492
intro 13493
mp 9389 3952 13494
intro 13495
dne 13496
mp 9387 13491 13497
intro 13498
mp 9329 3952 3952
intro 13500
intro 13501
mp 9389 3952 13502
intro 13503
dne 13504
mp 9329 13499 13505
intro 13506
mp 9390 13507 3952
mp 9770 3952 13508
intro 13509
gen 13510
mp 9392 3952 13511
intro 13512
dne 13513
mp 9711 3952 13514
intro 13515
gen 13516
mp 9395 9657 13517
intro 13518
dne 13519
intro 13520
s 2352
* 13522 127
s 13523
= 5452 13524
imp 13525 89
all 13526
imp 13527 89
* 1 13524
+ 13529 1098
= 364 13530
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 13528 13535
imp 13536 89
+ 2352 51
s 13538
* 13539 127
s 13540
= 4902 13541
imp 13542 89
all 13543
imp 13544 89
* 1 13541
+ 13546 798
= 364 13547
imp 13548 89
all 13549
imp 13550 89
imp 13551 89
imp 13545 13552
imp 13553 89
+ 2352 848
s 13555
* 13556 127
s 13557
= 4250 13558
imp 13559 89
all 13560
imp 13561 89
* 1 13558
+ 13563 739
= 364 13564
imp 13565 89
all 13566
imp 13567 89
imp 13568 89
imp 13562 13569
imp 13570 89
imp 13571 89
imp 13554 13572
imp 13573 89
imp 13574 89
imp 13537 13575
imp 13576 89
= 665 222
imp 13578 89
all 13579
imp 13580 89
* 849 1264
= 169 13582
imp 13583 89
all 13584
imp 13585 89
* 8963 127
s 13587
= 7 13588
imp 13589 89
all 13590
imp 13591 89
* 1 13588
+ 13593 5
= 364 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13592 13599
imp 13600 89
imp 699 13601
imp 13586 13602
all 13603
all 13604
= 562 561
imp 13606 89
all 13607
imp 13608 89
= 6897 2789
imp 13610 89
all 13611
imp 13612 89
+ 2794 1733
= 512 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13613 13619
imp 13620 89
= 5387 2804
imp 13622 89
all 13623
imp 13624 89
+ 2809 861
= 512 13626
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 13625 13631
imp 13632 89
imp 13633 2833
imp 13634 89
imp 13635 89
imp 13621 13636
imp 13637 89
* 849 12832
s 13639
* 13640 17
s 13641
= 6897 13642
imp 13643 89
all 13644
imp 13645 89
* 1 13642
+ 13647 1733
= 112 13648
imp 13649 89
all 13650
imp 13651 89
imp 13652 89
imp 13646 13653
imp 13654 89
+ 13639 51
s 13656
* 13657 17
s 13658
= 5387 13659
imp 13660 89
all 13661
imp 13662 89
* 1 13659
+ 13664 861
= 112 13665
imp 13666 89
all 13667
imp 13668 89
imp 13669 89
imp 13663 13670
imp 13671 89
+ 13639 848
s 13673
* 13674 17
s 13675
= 7 13676
imp 13677 89
all 13678
imp 13679 89
* 1 13676
+ 13681 5
= 112 13682
imp 13683 89
all 13684
imp 13685 89
imp 13686 89
imp 13680 13687
imp 13688 89
imp 13689 89
imp 13672 13690
imp 13691 89
imp 13692 89
imp 13655 13693
imp 13694 89
imp 13638 13695
imp 13609 13696
imp 13605 13697
* 849 1725
= 169 13699
imp 13700 89
all 13701
imp 13702 89
* 849 4873
+ 13704 17
s 13705
* 13706 364
s 13707
= 7 13708
imp 13709 89
all 13710
imp 13711 89
* 1 13708
+ 13713 5
= 512 13714
imp 13715 89
all 13716
imp 13717 89
imp 13718 89
imp 13712 13719
imp 13720 89
imp 748 13721
imp 13703 13722
all 13723
all 13724
* 849 364
s 13726
* 13727 512
s 13728
= 9740 13729
imp 13730 89
all 13731
imp 13732 89
* 1 13729
+ 13734 2050
= 519 13735
imp 13736 89
all 13737
imp 13738 89
imp 13739 89
imp 13733 13740
imp 13741 89
+ 13726 51
s 13743
* 13744 512
s 13745
= 169 13746
imp 13747 89
all 13748
imp 13749 89
* 1 13746
+ 13751 17
= 519 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13750 13757
imp 13758 89
+ 13726 848
s 13760
* 13761 512
s 13762
= 7 13763
imp 13764 89
all 13765
imp 13766 89
* 1 13763
+ 13768 5
= 519 13769
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
imp 13767 13774
imp 13775 89
imp 13776 89
imp 13759 13777
imp 13778 89
imp 13779 89
imp 13742 13780
imp 13781 89
= 169 13088
imp 13783 89
all 13784
imp 13785 89
+ 13093 17
= 127 13787
imp 13788 89
all 13789
imp 13790 89
imp 13791 89
imp 13786 13792
imp 13793 89
= 7 13103
imp 13795 89
all 13796
imp 13797 89
+ 13108 5
= 127 13799
imp 13800 89
all 13801
imp 13802 89
imp 13803 89
imp 13798 13804
imp 13805 89
imp 13806 89
imp 13794 13807
imp 13808 89
imp 13809 89
imp 13086 13810
imp 13811 89
imp 13782 13812
imp 13020 13813
imp 13725 13814
all 13815
* 849 5036
+ 13817 17
s 13818
* 13819 512
s 13820
= 7 13821
imp 13822 89
all 13823
imp 13824 89
* 1 13821
+ 13826 5
= 519 13827
imp 13828 89
all 13829
imp 13830 89
imp 13831 89
imp 13825 13832
imp 13833 89
imp 807 13834
imp 8915 13835
all 13836
all 13837
* 1021 519
s 13839
= 665 13840
imp 13841 89
all 13842
imp 13843 89
* 1 13840
+ 13845 112
= 690 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13844 13851
imp 13852 89
* 1038 519
s 13854
= 169 13855
imp 13856 89
all 13857
imp 13858 89
* 1 13855
+ 13860 17
= 690 13861
imp 13862 89
all 13863
imp 13864 89
imp 13865 89
imp 13859 13866
imp 13867 89
* 1055 519
s 13869
= 7 13870
imp 13871 89
all 13872
imp 13873 89
* 1 13870
+ 13875 5
= 690 13876
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13874 13881
imp 13882 89
imp 13883 89
imp 13868 13884
imp 13885 89
imp 13886 89
imp 13853 13887
imp 13888 89
= 665 13130
imp 13890 89
all 13891
imp 13892 89
+ 13135 112
= 364 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
= 169 13147
imp 13902 89
all 13903
imp 13904 89
+ 13152 17
= 364 13906
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
imp 13905 13911
imp 13912 89
imp 13913 13178
imp 13914 89
imp 13915 89
imp 13901 13916
imp 13917 89
imp 13889 13918
imp 13024 13919
imp 13838 13920
all 13921
all 13922
* 849 5451
+ 13924 17
s 13925
* 13926 519
s 13927
= 7 13928
imp 13929 89
all 13930
imp 13931 89
* 1 13928
+ 13933 5
= 690 13934
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 13932 13939
imp 13940 89
imp 870 13941
imp 8957 13942
all 13943
all 13944
= 562 1725
imp 13946 89
all 13947
imp 13948 89
+ 4873 127
* 849 13950
s 13951
* 13952 364
s 13953
= 665 13954
imp 13955 89
all 13956
imp 13957 89
* 1 13954
+ 13959 112
= 512 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13958 13965
imp 13966 89
+ 13951 51
s 13968
* 13969 364
s 13970
= 169 13971
imp 13972 89
all 13973
imp 13974 89
* 1 13971
+ 13976 17
= 512 13977
imp 13978 89
all 13979
imp 13980 89
imp 13981 89
imp 13975 13982
imp 13983 89
+ 13951 848
s 13985
* 13986 364
s 13987
= 7 13988
imp 13989 89
all 13990
imp 13991 89
* 1 13988
+ 13993 5
= 512 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13992 13999
imp 14000 89
imp 14001 89
imp 13984 14002
imp 14003 89
imp 14004 89
imp 13967 14005
imp 14006 89
imp 935 14007
imp 13949 14008
imp 13945 14009
all 14010
all 14011
all 14012
* 849 6564
+ 14014 17
s 14015
* 14016 690
s 14017
= 7 14018
imp 14019 89
all 14020
imp 14021 89
* 1 14018
+ 14023 5
= 739 14024
imp 14025 89
all 14026
imp 14027 89
imp 14028 89
imp 14022 14029
imp 14030 89
imp 1107 14031
imp 854 14032
all 14033
all 14034
+ 5036 127
* 849 14036
s 14037
* 14038 512
s 14039
= 665 14040
imp 14041 89
all 14042
imp 14043 89
* 1 14040
+ 14045 112
= 519 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14044 14051
imp 14052 89
+ 14037 51
s 14054
* 14055 512
s 14056
= 169 14057
imp 14058 89
all 14059
imp 14060 89
* 1 14057
+ 14062 17
= 519 14063
imp 14064 89
all 14065
imp 14066 89
imp 14067 89
imp 14061 14068
imp 14069 89
+ 14037 848
s 14071
* 14072 512
s 14073
= 7 14074
imp 14075 89
all 14076
imp 14077 89
* 1 14074
+ 14079 5
= 519 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14078 14085
imp 14086 89
imp 14087 89
imp 14070 14088
imp 14089 89
imp 14090 89
imp 14053 14091
imp 14092 89
imp 1179 14093
imp 878 14094
imp 14035 14095
all 14096
all 14097
all 14098
all 14099
imp 9026 1124
imp 854 14101
all 14102
all 14103
imp 3038 1237
imp 878 14105
imp 14104 14106
all 14107
all 14108
all 14109
all 14110
all 14111
= 861 1117
imp 14113 89
all 14114
imp 14115 89
imp 14116 89
imp 1115 14117
imp 14118 89
imp 9067 14119
imp 854 14120
all 14121
all 14122
= 739 1190
imp 14124 89
all 14125
imp 14126 89
imp 14127 89
imp 1188 14128
imp 14129 89
= 739 1207
imp 14131 89
all 14132
imp 14133 89
imp 14134 89
imp 1205 14135
imp 14136 89
= 739 1224
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 1222 14142
imp 14143 89
imp 14144 89
imp 14137 14145
imp 14146 89
imp 14147 89
imp 14130 14148
imp 14149 89
imp 2476 14150
imp 878 14151
imp 14123 14152
all 14153
all 14154
all 14155
all 14156
all 14157
all 14158
* 168 2050
s 14160
= 7 14161
imp 14162 89
all 14163
imp 14164 89
* 1 14161
+ 14166 5
= 2528 14167
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 14165 14172
imp 14173 89
imp 14174 1124
imp 854 14175
all 14176
all 14177
imp 11095 1237
imp 878 14179
imp 14178 14180
all 14181
all 14182
all 14183
all 14184
all 14185
all 14186
all 14187
= 2535 1100
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 1097 14193
imp 14194 89
imp 14195 1124
imp 854 14196
all 14197
all 14198
= 2050 1136
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 1134 14204
imp 14205 89
= 2050 1151
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 1149 14211
imp 14212 89
= 2050 1166
imp 14214 89
all 14215
imp 14216 89
imp 14217 89
imp 1164 14218
imp 14219 89
imp 14220 89
imp 14213 14221
imp 14222 89
imp 14223 89
imp 14206 14224
imp 14225 89
imp 14226 1237
imp 878 14227
imp 14199 14228
all 14229
all 14230
all 14231
all 14232
all 14233
all 14234
all 14235
all 14236
spec 1249 127 3952
spec 14237 112 14238
spec 14188 5 14239
spec 14159 1 14240
spec 14112 563 14241
spec 14100 168 14242
spec 14013 17 14243
spec 13923 861 14244
spec 13816 739 14245
spec 13698 690 14246
mp 8944 14247 3952
spec 92 168 3952
mp 13581 14248 14249
mp 13577 14250 3952
mp 9320 13521 14251
intro 14252
= 6515 13840
imp 14254 89
all 14255
imp 14256 89
+ 13845 5451
= 690 14258
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 14257 14263
imp 14264 89
= 5387 13855
imp 14266 89
all 14267
imp 14268 89
+ 13860 861
= 690 14270
imp 14271 89
all 14272
imp 14273 89
imp 14274 89
imp 14269 14275
imp 14276 89
= 4902 13870
imp 14278 89
all 14279
imp 14280 89
+ 13875 798
= 690 14282
imp 14283 89
all 14284
imp 14285 89
imp 14286 89
imp 14281 14287
imp 14288 89
imp 14289 89
imp 14277 14290
imp 14291 89
imp 14292 89
imp 14265 14293
imp 14294 89
imp 870 763
imp 8957 14296
all 14297
all 14298
= 6566 1268
imp 14300 89
all 14301
imp 14302 89
+ 1273 6564
= 739 14304
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 14303 14309
imp 14310 89
= 5452 1285
imp 14312 89
all 14313
imp 14314 89
+ 1290 1098
= 739 14316
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 14315 14321
imp 14322 89
imp 14323 1358
imp 14324 89
imp 14325 89
imp 14311 14326
imp 14327 89
* 1266 17
s 14329
= 6566 14330
imp 14331 89
all 14332
imp 14333 89
* 1 14330
+ 14335 6564
= 112 14336
imp 14337 89
all 14338
imp 14339 89
imp 14340 89
imp 14334 14341
imp 14342 89
* 1283 17
s 14344
= 5452 14345
imp 14346 89
all 14347
imp 14348 89
* 1 14345
+ 14350 1098
= 112 14351
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 14349 14356
imp 14357 89
* 1300 17
s 14359
= 7 14360
imp 14361 89
all 14362
imp 14363 89
* 1 14360
+ 14365 5
= 112 14366
imp 14367 89
all 14368
imp 14369 89
imp 14370 89
imp 14364 14371
imp 14372 89
imp 14373 89
imp 14358 14374
imp 14375 89
imp 14376 89
imp 14343 14377
imp 14378 89
imp 14328 14379
imp 13038 14380
imp 14299 14381
= 169 13704
imp 14383 89
all 14384
imp 14385 89
imp 1107 2396
imp 14386 14387
all 14388
all 14389
* 12157 739
s 14391
= 6614 14392
imp 14393 89
all 14394
imp 14395 89
* 1 14392
+ 14397 6612
= 798 14398
imp 14399 89
all 14400
imp 14401 89
imp 14402 89
imp 14396 14403
imp 14404 89
* 12174 739
s 14406
= 169 14407
imp 14408 89
all 14409
imp 14410 89
* 1 14407
+ 14412 17
= 798 14413
imp 14414 89
all 14415
imp 14416 89
imp 14417 89
imp 14411 14418
imp 14419 89
* 12191 739
s 14421
= 7 14422
imp 14423 89
all 14424
imp 14425 89
* 1 14422
+ 14427 5
= 798 14428
imp 14429 89
all 14430
imp 14431 89
imp 14432 89
imp 14426 14433
imp 14434 89
imp 14435 89
imp 14420 14436
imp 14437 89
imp 14438 89
imp 14405 14439
imp 14440 89
= 169 12271
imp 14442 89
all 14443
imp 14444 89
+ 12276 17
= 127 14446
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 14445 14451
imp 14452 89
= 7 12286
imp 14454 89
all 14455
imp 14456 89
+ 12291 5
= 127 14458
imp 14459 89
all 14460
imp 14461 89
imp 14462 89
imp 14457 14463
imp 14464 89
imp 14465 89
imp 14453 14466
imp 14467 89
imp 14468 89
imp 12269 14469
imp 14470 89
imp 14441 14471
imp 12220 14472
imp 14390 14473
all 14474
= 169 13817
imp 14476 89
all 14477
imp 14478 89
imp 9026 528
imp 14479 14480
all 14481
all 14482
* 12311 798
s 14484
= 665 14485
imp 14486 89
all 14487
imp 14488 89
* 1 14485
+ 14490 112
= 861 14491
imp 14492 89
all 14493
imp 14494 89
imp 14495 89
imp 14489 14496
imp 14497 89
* 12328 798
s 14499
= 169 14500
imp 14501 89
all 14502
imp 14503 89
* 1 14500
+ 14505 17
= 861 14506
imp 14507 89
all 14508
imp 14509 89
imp 14510 89
imp 14504 14511
imp 14512 89
* 12345 798
s 14514
= 7 14515
imp 14516 89
all 14517
imp 14518 89
* 1 14515
+ 14520 5
= 861 14521
imp 14522 89
all 14523
imp 14524 89
imp 14525 89
imp 14519 14526
imp 14527 89
imp 14528 89
imp 14513 14529
imp 14530 89
imp 14531 89
imp 14498 14532
imp 14533 89
= 665 12313
imp 14535 89
all 14536
imp 14537 89
+ 12318 112
= 364 14539
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 14538 14544
imp 14545 89
= 169 12330
imp 14547 89
all 14548
imp 14549 89
+ 12335 17
= 364 14551
imp 14552 89
all 14553
imp 14554 89
imp 14555 89
imp 14550 14556
imp 14557 89
imp 14558 12361
imp 14559 89
imp 14560 89
imp 14546 14561
imp 14562 89
imp 14534 14563
imp 12224 14564
imp 14483 14565
all 14566
all 14567
= 169 13924
imp 14569 89
all 14570
imp 14571 89
imp 9067 699
imp 14572 14573
all 14574
all 14575
= 562 4873
imp 14577 89
all 14578
imp 14579 89
imp 2476 2838
imp 14580 14581
imp 14576 14582
all 14583
all 14584
all 14585
imp 14174 748
imp 854 14587
all 14588
all 14589
imp 11095 986
imp 878 14591
imp 14590 14592
all 14593
all 14594
all 14595
all 14596
* 168 2528
s 14598
= 7 14599
imp 14600 89
all 14601
imp 14602 89
* 1 14599
+ 14604 5
= 2535 14605
imp 14606 89
all 14607
imp 14608 89
imp 14609 89
imp 14603 14610
imp 14611 89
imp 14612 12674
imp 854 14613
all 14614
all 14615
imp 11632 10151
imp 878 14617
imp 14616 14618
all 14619
all 14620
all 14621
all 14622
all 14623
* 168 2535
s 14625
= 7 14626
imp 14627 89
all 14628
imp 14629 89
* 1 14626
+ 14631 5
= 9712 14632
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
imp 14630 14637
imp 14638 89
imp 14639 748
imp 854 14640
all 14641
all 14642
* 880 2050
s 14644
= 665 14645
imp 14646 89
all 14647
imp 14648 89
* 1 14645
+ 14650 112
= 2528 14651
imp 14652 89
all 14653
imp 14654 89
imp 14655 89
imp 14649 14656
imp 14657 89
* 897 2050
s 14659
= 169 14660
imp 14661 89
all 14662
imp 14663 89
* 1 14660
+ 14665 17
= 2528 14666
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
imp 14664 14671
imp 14672 89
* 914 2050
s 14674
= 7 14675
imp 14676 89
all 14677
imp 14678 89
* 1 14675
+ 14680 5
= 2528 14681
imp 14682 89
all 14683
imp 14684 89
imp 14685 89
imp 14679 14686
imp 14687 89
imp 14688 89
imp 14673 14689
imp 14690 89
imp 14691 89
imp 14658 14692
imp 14693 89
imp 14694 986
imp 878 14695
imp 14643 14696
all 14697
all 14698
all 14699
all 14700
all 14701
all 14702
= 10000 863
imp 14704 89
all 14705
imp 14706 89
imp 14707 89
imp 860 14708
imp 14709 89
imp 14710 748
imp 854 14711
all 14712
all 14713
= 2535 888
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 886 14719
imp 14720 89
= 2535 905
imp 14722 89
all 14723
imp 14724 89
imp 14725 89
imp 903 14726
imp 14727 89
= 2535 922
imp 14729 89
all 14730
imp 14731 89
imp 14732 89
imp 920 14733
imp 14734 89
imp 14735 89
imp 14728 14736
imp 14737 89
imp 14738 89
imp 14721 14739
imp 14740 89
imp 14741 986
imp 878 14742
imp 14714 14743
all 14744
all 14745
all 14746
all 14747
all 14748
all 14749
all 14750
spec 997 519 3952
spec 14751 512 14752
spec 14703 5 14753
spec 14624 1 14754
spec 14597 563 14755
spec 14586 364 14756
spec 14568 5036 14757
spec 14475 798 14758
spec 14382 739 14759
mp 8918 14760 3952
spec 92 563 3952
mp 13024 14761 14762
mp 14295 14763 3952
mp 9262 14253 14764
intro 14765
imp 13949 2361
all 14767
all 14768
all 14769
all 14770
imp 14580 2651
all 14772
all 14773
all 14774
all 14775
imp 2356 13602
all 14777
all 14778
= 562 5036
imp 14780 89
all 14781
imp 14782 89
imp 14783 11268
all 14784
all 14785
all 14786
all 14787
+ 5036 364
= 562 14789
imp 14790 89
all 14791
imp 14792 89
imp 14793 2367
all 14794
all 14795
all 14796
all 14797
imp 2662 14798
imp 14788 14799
imp 14779 14800
imp 14299 14801
imp 2383 14387
all 14803
all 14804
imp 748 2417
imp 2356 14806
all 14807
all 14808
imp 2425 11805
all 14810
all 14811
all 14812
all 14813
imp 878 3211
all 14815
all 14816
all 14817
all 14818
imp 14819 2758
imp 14814 14820
imp 14809 14821
imp 14805 14822
all 14823
= 519 2389
imp 14825 89
all 14826
imp 14827 89
imp 14828 89
imp 2387 14829
imp 14830 89
imp 9026 14831
imp 2383 14832
all 14833
all 14834
= 519 2410
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 2408 14840
imp 14841 89
imp 807 14842
imp 2356 14843
all 14844
all 14845
= 169 11148
imp 14847 89
all 14848
imp 14849 89
+ 11153 17
= 9712 14851
imp 14852 89
all 14853
imp 14854 89
imp 14855 89
imp 14850 14856
imp 14857 89
= 1680 11163
imp 14859 89
all 14860
imp 14861 89
+ 11168 51
= 9712 14863
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 14862 14868
imp 14869 89
= 665 11178
imp 14871 89
all 14872
imp 14873 89
+ 11183 112
= 9712 14875
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
imp 14874 14880
imp 14881 89
imp 14882 89
imp 14870 14883
imp 14884 89
imp 14885 89
imp 14858 14886
imp 14887 89
imp 14888 89
imp 1667 14889
imp 14890 89
imp 14891 89
all 14892
imp 14893 89
imp 1660 14894
imp 1663 14895
all 14896
* 1397 10000
s 14898
= 1726 14899
imp 14900 89
all 14901
imp 14902 89
* 1 14899
+ 14904 519
= 10473 14905
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
imp 14903 14910
imp 14911 89
* 1414 10000
s 14913
= 665 14914
imp 14915 89
all 14916
imp 14917 89
* 1 14914
+ 14919 112
= 10473 14920
imp 14921 89
all 14922
imp 14923 89
imp 14924 89
imp 14918 14925
imp 14926 89
* 1431 10000
s 14928
= 169 14929
imp 14930 89
all 14931
imp 14932 89
* 1 14929
+ 14934 17
= 10473 14935
imp 14936 89
all 14937
imp 14938 89
imp 14939 89
imp 14933 14940
imp 14941 89
imp 14942 89
imp 14927 14943
imp 14944 89
imp 14945 89
imp 14912 14946
imp 14947 89
imp 14948 89
imp 1724 14949
imp 14950 89
imp 14951 89
all 14952
imp 14953 89
= 562 14899
imp 14955 89
all 14956
imp 14957 89
+ 14904 127
= 10473 14959
imp 14960 89
all 14961
imp 14962 89
imp 14963 89
imp 14958 14964
imp 14965 89
= 169 14914
imp 14967 89
all 14968
imp 14969 89
+ 14919 17
= 10473 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14970 14976
imp 14977 89
= 1019 14929
imp 14979 89
all 14980
imp 14981 89
+ 14934 364
= 10473 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14982 14988
imp 14989 89
imp 14990 89
imp 14978 14991
imp 14992 89
imp 14993 89
imp 14966 14994
imp 14995 89
imp 14996 89
imp 1724 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
imp 15002 89
imp 14954 15003
imp 15004 89
imp 15005 89
all 15006
imp 15007 89
imp 1663 15008
imp 1720 15009
all 15010
all 15011
imp 15012 89
imp 14897 15013
imp 15014 89
imp 15015 89
imp 1662 15016
imp 15017 89
imp 14694 15018
imp 2425 15019
all 15020
all 15021
all 15022
all 15023
imp 878 2651
all 15025
all 15026
all 15027
all 15028
= 739 2675
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 2673 15034
imp 15035 89
= 739 2690
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 2688 15041
imp 15042 89
= 739 2705
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 2703 15048
imp 15049 89
imp 15050 89
imp 15043 15051
imp 15052 89
imp 15053 89
imp 15036 15054
imp 15055 89
= 861 2175
imp 15057 89
all 15058
imp 15059 89
imp 15060 89
imp 2174 15061
imp 15062 89
= 861 2187
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 2186 15068
imp 15069 89
= 861 2199
imp 15071 89
all 15072
imp 15073 89
imp 15074 89
imp 2198 15075
imp 15076 89
imp 15077 89
imp 15070 15078
imp 15079 89
imp 15080 89
imp 15063 15081
imp 15082 89
imp 15083 89
imp 1667 15084
imp 15085 89
imp 15086 89
all 15087
imp 15088 89
imp 1660 15089
imp 1663 15090
all 15091
= 1733 2231
imp 15093 89
all 15094
imp 15095 89
imp 15096 89
imp 2230 15097
imp 15098 89
= 1733 2243
imp 15100 89
all 15101
imp 15102 89
imp 15103 89
imp 2242 15104
imp 15105 89
= 1733 2255
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
imp 2254 15111
imp 15112 89
imp 15113 89
imp 15106 15114
imp 15115 89
imp 15116 89
imp 15099 15117
imp 15118 89
imp 15119 89
imp 1724 15120
imp 15121 89
imp 15122 89
all 15123
imp 15124 89
= 1733 2279
imp 15126 89
all 15127
imp 15128 89
imp 15129 89
imp 2278 15130
imp 15131 89
= 1733 2291
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 2290 15137
imp 15138 89
= 1733 2303
imp 15140 89
all 15141
imp 15142 89
imp 15143 89
imp 2302 15144
imp 15145 89
imp 15146 89
imp 15139 15147
imp 15148 89
imp 15149 89
imp 15132 15150
imp 15151 89
imp 15152 89
imp 1724 15153
imp 15154 89
imp 15155 89
all 15156
imp 15157 89
imp 15158 89
imp 15125 15159
imp 15160 89
imp 15161 89
all 15162
imp 15163 89
imp 1663 15164
imp 1720 15165
all 15166
all 15167
imp 15168 89
imp 15092 15169
imp 15170 89
imp 15171 89
imp 1662 15172
imp 15173 89
imp 15056 15174
imp 2667 15175
all 15176
all 15177
all 15178
all 15179
imp 15029 15180
imp 15024 15181
imp 14846 15182
imp 14835 15183
all 15184
all 15185
imp 9067 2396
imp 2383 15187
all 15188
all 15189
imp 870 2417
imp 2356 15191
all 15192
all 15193
* 880 2528
s 15195
= 665 15196
imp 15197 89
all 15198
imp 15199 89
* 1 15196
+ 15201 112
= 2535 15202
imp 15203 89
all 15204
imp 15205 89
imp 15206 89
imp 15200 15207
imp 15208 89
* 897 2528
s 15210
= 169 15211
imp 15212 89
all 15213
imp 15214 89
* 1 15211
+ 15216 17
= 2535 15217
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 15215 15222
imp 15223 89
* 914 2528
s 15225
= 7 15226
imp 15227 89
all 15228
imp 15229 89
* 1 15226
+ 15231 5
= 2535 15232
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15230 15237
imp 15238 89
imp 15239 89
imp 15224 15240
imp 15241 89
imp 15242 89
imp 15209 15243
imp 15244 89
= 169 11685
imp 15246 89
all 15247
imp 15248 89
+ 11690 17
= 10000 15250
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 15249 15255
imp 15256 89
= 1680 11700
imp 15258 89
all 15259
imp 15260 89
+ 11705 51
= 10000 15262
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 15261 15267
imp 15268 89
= 665 11715
imp 15270 89
all 15271
imp 15272 89
+ 11720 112
= 10000 15274
imp 15275 89
all 15276
imp 15277 89
imp 15278 89
imp 15273 15279
imp 15280 89
imp 15281 89
imp 15269 15282
imp 15283 89
imp 15284 89
imp 15257 15285
imp 15286 89
imp 15287 89
imp 1667 15288
imp 15289 89
imp 15290 89
all 15291
imp 15292 89
imp 1660 15293
imp 1663 15294
all 15295
* 1397 10473
s 15297
= 1726 15298
imp 15299 89
all 15300
imp 15301 89
* 1 15298
+ 15303 519
= 10736 15304
imp 15305 89
all 15306
imp 15307 89
imp 15308 89
imp 15302 15309
imp 15310 89
* 1414 10473
s 15312
= 665 15313
imp 15314 89
all 15315
imp 15316 89
* 1 15313
+ 15318 112
= 10736 15319
imp 15320 89
all 15321
imp 15322 89
imp 15323 89
imp 15317 15324
imp 15325 89
* 1431 10473
s 15327
= 169 15328
imp 15329 89
all 15330
imp 15331 89
* 1 15328
+ 15333 17
= 10736 15334
imp 15335 89
all 15336
imp 15337 89
imp 15338 89
imp 15332 15339
imp 15340 89
imp 15341 89
imp 15326 15342
imp 15343 89
imp 15344 89
imp 15311 15345
imp 15346 89
imp 15347 89
imp 1724 15348
imp 15349 89
imp 15350 89
all 15351
imp 15352 89
= 562 15298
imp 15354 89
all 15355
imp 15356 89
+ 15303 127
= 10736 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15357 15363
imp 15364 89
= 169 15313
imp 15366 89
all 15367
imp 15368 89
+ 15318 17
= 10736 15370
imp 15371 89
all 15372
imp 15373 89
imp 15374 89
imp 15369 15375
imp 15376 89
= 1019 15328
imp 15378 89
all 15379
imp 15380 89
+ 15333 364
= 10736 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 15381 15387
imp 15388 89
imp 15389 89
imp 15377 15390
imp 15391 89
imp 15392 89
imp 15365 15393
imp 15394 89
imp 15395 89
imp 1724 15396
imp 15397 89
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15353 15402
imp 15403 89
imp 15404 89
all 15405
imp 15406 89
imp 1663 15407
imp 1720 15408
all 15409
all 15410
imp 15411 89
imp 15296 15412
imp 15413 89
imp 15414 89
imp 1662 15415
imp 15416 89
imp 15245 15417
imp 2425 15418
all 15419
all 15420
all 15421
all 15422
imp 878 11268
all 15424
all 15425
all 15426
all 15427
imp 15428 2758
imp 15423 15429
imp 15194 15430
imp 15190 15431
all 15432
all 15433
all 15434
imp 14174 2396
imp 2383 15436
all 15437
all 15438
= 1098 692
imp 15440 89
all 15441
imp 15442 89
imp 15443 89
imp 689 15444
imp 15445 89
imp 15446 2417
imp 2356 15447
all 15448
all 15449
* 880 2535
s 15451
= 665 15452
imp 15453 89
all 15454
imp 15455 89
* 1 15452
+ 15457 112
= 9712 15458
imp 15459 89
all 15460
imp 15461 89
imp 15462 89
imp 15456 15463
imp 15464 89
* 897 2535
s 15466
= 169 15467
imp 15468 89
all 15469
imp 15470 89
* 1 15467
+ 15472 17
= 9712 15473
imp 15474 89
all 15475
imp 15476 89
imp 15477 89
imp 15471 15478
imp 15479 89
* 914 2535
s 15481
= 7 15482
imp 15483 89
all 15484
imp 15485 89
* 1 15482
+ 15487 5
= 9712 15488
imp 15489 89
all 15490
imp 15491 89
imp 15492 89
imp 15486 15493
imp 15494 89
imp 15495 89
imp 15480 15496
imp 15497 89
imp 15498 89
imp 15465 15499
imp 15500 89
= 169 14899
imp 15502 89
all 15503
imp 15504 89
+ 14904 17
= 10473 15506
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15505 15511
imp 15512 89
= 1680 14914
imp 15514 89
all 15515
imp 15516 89
+ 14919 51
= 10473 15518
imp 15519 89
all 15520
imp 15521 89
imp 15522 89
imp 15517 15523
imp 15524 89
= 665 14929
imp 15526 89
all 15527
imp 15528 89
+ 14934 112
= 10473 15530
imp 15531 89
all 15532
imp 15533 89
imp 15534 89
imp 15529 15535
imp 15536 89
imp 15537 89
imp 15525 15538
imp 15539 89
imp 15540 89
imp 15513 15541
imp 15542 89
imp 15543 89
imp 1667 15544
imp 15545 89
imp 15546 89
all 15547
imp 15548 89
imp 1660 15549
imp 1663 15550
all 15551
* 1397 10736
s 15553
= 1726 15554
imp 15555 89
all 15556
imp 15557 89
v n21
* 1 15554
+ 15560 519
= 15559 15561
imp 15562 89
all 15563
imp 15564 89
imp 15565 89
imp 15558 15566
imp 15567 89
* 1414 10736
s 15569
= 665 15570
imp 15571 89
all 15572
imp 15573 89
* 1 15570
+ 15575 112
= 15559 15576
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 15574 15581
imp 15582 89
* 1431 10736
s 15584
= 169 15585
imp 15586 89
all 15587
imp 15588 89
* 1 15585
+ 15590 17
= 15559 15591
imp 15592 89
all 15593
imp 15594 89
imp 15595 89
imp 15589 15596
imp 15597 89
imp 15598 89
imp 15583 15599
imp 15600 89
imp 15601 89
imp 15568 15602
imp 15603 89
imp 15604 89
imp 1724 15605
imp 15606 89
imp 15607 89
all 15608
imp 15609 89
= 562 15554
imp 15611 89
all 15612
imp 15613 89
+ 15560 127
= 15559 15615
imp 15616 89
all 15617
imp 15618 89
imp 15619 89
imp 15614 15620
imp 15621 89
= 169 15570
imp 15623 89
all 15624
imp 15625 89
+ 15575 17
= 15559 15627
imp 15628 89
all 15629
imp 15630 89
imp 15631 89
imp 15626 15632
imp 15633 89
= 1019 15585
imp 15635 89
all 15636
imp 15637 89
+ 15590 364
= 15559 15639
imp 15640 89
all 15641
imp 15642 89
imp 15643 89
imp 15638 15644
imp 15645 89
imp 15646 89
imp 15634 15647
imp 15648 89
imp 15649 89
imp 15622 15650
imp 15651 89
imp 15652 89
imp 1724 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
imp 15658 89
imp 15610 15659
imp 15660 89
imp 15661 89
all 15662
imp 15663 89
imp 1663 15664
imp 1720 15665
all 15666
all 15667
imp 15668 89
imp 15552 15669
imp 15670 89
imp 15671 89
imp 1662 15672
imp 15673 89
imp 15501 15674
imp 2425 15675
all 15676
all 15677
all 15678
all 15679
= 2535 1991
imp 15681 89
all 15682
imp 15683 89
imp 15684 89
imp 1989 15685
imp 15686 89
= 2535 2006
imp 15688 89
all 15689
imp 15690 89
imp 15691 89
imp 2004 15692
imp 15693 89
= 2535 2021
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 2019 15699
imp 15700 89
imp 15701 89
imp 15694 15702
imp 15703 89
imp 15704 89
imp 15687 15705
imp 15706 89
imp 15707 89
imp 1667 15708
imp 15709 89
imp 15710 89
all 15711
imp 15712 89
imp 1660 15713
imp 1663 15714
all 15715
= 10000 2052
imp 15717 89
all 15718
imp 15719 89
imp 15720 89
imp 2049 15721
imp 15722 89
= 10000 2067
imp 15724 89
all 15725
imp 15726 89
imp 15727 89
imp 2065 15728
imp 15729 89
= 10000 2082
imp 15731 89
all 15732
imp 15733 89
imp 15734 89
imp 2080 15735
imp 15736 89
imp 15737 89
imp 15730 15738
imp 15739 89
imp 15740 89
imp 15723 15741
imp 15742 89
imp 15743 89
imp 1724 15744
imp 15745 89
imp 15746 89
all 15747
imp 15748 89
= 10000 2106
imp 15750 89
all 15751
imp 15752 89
imp 15753 89
imp 2105 15754
imp 15755 89
= 10000 2118
imp 15757 89
all 15758
imp 15759 89
imp 15760 89
imp 2117 15761
imp 15762 89
= 10000 2130
imp 15764 89
all 15765
imp 15766 89
imp 15767 89
imp 2129 15768
imp 15769 89
imp 15770 89
imp 15763 15771
imp 15772 89
imp 15773 89
imp 15756 15774
imp 15775 89
imp 15776 89
imp 1724 15777
imp 15778 89
imp 15779 89
all 15780
imp 15781 89
imp 15782 89
imp 15749 15783
imp 15784 89
imp 15785 89
all 15786
imp 15787 89
imp 1663 15788
imp 1720 15789
all 15790
all 15791
imp 15792 89
imp 15716 15793
imp 15794 89
imp 15795 89
imp 1662 15796
imp 15797 89
imp 14226 15798
imp 878 15799
all 15800
all 15801
all 15802
all 15803
imp 15804 2758
imp 15680 15805
imp 15450 15806
imp 15439 15807
all 15808
all 15809
all 15810
all 15811
imp 14612 2396
imp 2383 15813
all 15814
all 15815
* 880 9712
s 15817
= 665 15818
imp 15819 89
all 15820
imp 15821 89
* 1 15818
+ 15823 112
= 10000 15824
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 15822 15829
imp 15830 89
* 897 9712
s 15832
= 169 15833
imp 15834 89
all 15835
imp 15836 89
* 1 15833
+ 15838 17
= 10000 15839
imp 15840 89
all 15841
imp 15842 89
imp 15843 89
imp 15837 15844
imp 15845 89
* 914 9712
s 15847
= 7 15848
imp 15849 89
all 15850
imp 15851 89
* 1 15848
+ 15853 5
= 10000 15854
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
imp 15852 15859
imp 15860 89
imp 15861 89
imp 15846 15862
imp 15863 89
imp 15864 89
imp 15831 15865
imp 15866 89
= 169 15298
imp 15868 89
all 15869
imp 15870 89
+ 15303 17
= 10736 15872
imp 15873 89
all 15874
imp 15875 89
imp 15876 89
imp 15871 15877
imp 15878 89
= 1680 15313
imp 15880 89
all 15881
imp 15882 89
+ 15318 51
= 10736 15884
imp 15885 89
all 15886
imp 15887 89
imp 15888 89
imp 15883 15889
imp 15890 89
= 665 15328
imp 15892 89
all 15893
imp 15894 89
+ 15333 112
= 10736 15896
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 15895 15901
imp 15902 89
imp 15903 89
imp 15891 15904
imp 15905 89
imp 15906 89
imp 15879 15907
imp 15908 89
imp 15909 89
imp 1667 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
imp 1660 15915
imp 1663 15916
all 15917
* 1397 15559
s 15919
= 1726 15920
imp 15921 89
all 15922
imp 15923 89
v n22
* 1 15920
+ 15926 519
= 15925 15927
imp 15928 89
all 15929
imp 15930 89
imp 15931 89
imp 15924 15932
imp 15933 89
* 1414 15559
s 15935
= 665 15936
imp 15937 89
all 15938
imp 15939 89
* 1 15936
+ 15941 112
= 15925 15942
imp 15943 89
all 15944
imp 15945 89
imp 15946 89
imp 15940 15947
imp 15948 89
* 1431 15559
s 15950
= 169 15951
imp 15952 89
all 15953
imp 15954 89
* 1 15951
+ 15956 17
= 15925 15957
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 15955 15962
imp 15963 89
imp 15964 89
imp 15949 15965
imp 15966 89
imp 15967 89
imp 15934 15968
imp 15969 89
imp 15970 89
imp 1724 15971
imp 15972 89
imp 15973 89
all 15974
imp 15975 89
= 562 15920
imp 15977 89
all 15978
imp 15979 89
+ 15926 127
= 15925 15981
imp 15982 89
all 15983
imp 15984 89
imp 15985 89
imp 15980 15986
imp 15987 89
= 169 15936
imp 15989 89
all 15990
imp 15991 89
+ 15941 17
= 15925 15993
imp 15994 89
all 15995
imp 15996 89
imp 15997 89
imp 15992 15998
imp 15999 89
= 1019 15951
imp 16001 89
all 16002
imp 16003 89
+ 15956 364
= 15925 16005
imp 16006 89
all 16007
imp 16008 89
imp 16009 89
imp 16004 16010
imp 16011 89
imp 16012 89
imp 16000 16013
imp 16014 89
imp 16015 89
imp 15988 16016
imp 16017 89
imp 16018 89
imp 1724 16019
imp 16020 89
imp 16021 89
all 16022
imp 16023 89
imp 16024 89
imp 15976 16025
imp 16026 89
imp 16027 89
all 16028
imp 16029 89
imp 1663 16030
imp 1720 16031
all 16032
all 16033
imp 16034 89
imp 15918 16035
imp 16036 89
imp 16037 89
imp 1662 16038
imp 16039 89
imp 15867 16040
imp 2425 16041
all 16042
all 16043
all 16044
all 16045
imp 16046 2759
imp 2421 16047
imp 15816 16048
all 16049
all 16050
all 16051
all 16052
all 16053
= 9712 800
imp 16055 89
all 16056
imp 16057 89
imp 16058 89
imp 797 16059
imp 16060 89
imp 16061 2396
imp 2383 16062
all 16063
all 16064
= 10473 2433
imp 16066 89
all 16067
imp 16068 89
imp 16069 89
imp 2431 16070
imp 16071 89
= 10473 2448
imp 16073 89
all 16074
imp 16075 89
imp 16076 89
imp 2446 16077
imp 16078 89
= 10473 2463
imp 16080 89
all 16081
imp 16082 89
imp 16083 89
imp 2461 16084
imp 16085 89
imp 16086 89
imp 16079 16087
imp 16088 89
imp 16089 89
imp 16072 16090
imp 16091 89
= 15559 2481
imp 16093 89
all 16094
imp 16095 89
imp 16096 89
imp 2480 16097
imp 16098 89
= 15559 2493
imp 16100 89
all 16101
imp 16102 89
imp 16103 89
imp 2492 16104
imp 16105 89
= 15559 2505
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 2504 16111
imp 16112 89
imp 16113 89
imp 16106 16114
imp 16115 89
imp 16116 89
imp 16099 16117
imp 16118 89
imp 16119 89
imp 1667 16120
imp 16121 89
imp 16122 89
all 16123
imp 16124 89
imp 1660 16125
imp 1663 16126
all 16127
v n23
= 16129 2537
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
imp 2534 16134
imp 16135 89
= 16129 2552
imp 16137 89
all 16138
imp 16139 89
imp 16140 89
imp 2550 16141
imp 16142 89
= 16129 2567
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 2565 16148
imp 16149 89
imp 16150 89
imp 16143 16151
imp 16152 89
imp 16153 89
imp 16136 16154
imp 16155 89
imp 16156 89
imp 1724 16157
imp 16158 89
imp 16159 89
all 16160
imp 16161 89
= 16129 2591
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 2590 16167
imp 16168 89
= 16129 2603
imp 16170 89
all 16171
imp 16172 89
imp 16173 89
imp 2602 16174
imp 16175 89
= 16129 2615
imp 16177 89
all 16178
imp 16179 89
imp 16180 89
imp 2614 16181
imp 16182 89
imp 16183 89
imp 16176 16184
imp 16185 89
imp 16186 89
imp 16169 16187
imp 16188 89
imp 16189 89
imp 1724 16190
imp 16191 89
imp 16192 89
all 16193
imp 16194 89
imp 16195 89
imp 16162 16196
imp 16197 89
imp 16198 89
all 16199
imp 16200 89
imp 1663 16201
imp 1720 16202
all 16203
all 16204
imp 16205 89
imp 16128 16206
imp 16207 89
imp 16208 89
imp 1662 16209
imp 16210 89
imp 16092 16211
imp 2425 16212
all 16213
all 16214
all 16215
all 16216
imp 16217 2759
imp 2421 16218
imp 16065 16219
all 16220
all 16221
all 16222
all 16223
all 16224
all 16225
spec 2769 519 3952
spec 16226 512 16227
spec 16054 127 16228
spec 15812 112 16229
spec 15435 5 16230
spec 15186 1 16231
spec 14824 563 16232
spec 14802 168 16233
mp 8918 16234 3952
mp 8944 16235 3952
mp 14776 16236 3952
mp 14771 16237 3952
mp 9220 14766 16238
intro 16239
mp 8944 3952 3952
intro 16241
intro 16242
mp 8946 3952 16243
intro 16244
dne 16245
mp 8944 16240 16246
intro 16247
mp 8918 3952 3952
intro 16249
intro 16250
mp 8946 3952 16251
intro 16252
dne 16253
mp 8918 16248 16254
intro 16255
mp 8947 16256 3952
mp 9210 3952 16257
intro 16258
gen 16259
mp 8949 3952 16260
intro 16261
dne 16262
mp 9153 3952 16263
intro 16264
gen 16265
mp 8952 9111 16266
intro 16267
dne 16268
intro 16269
mp 5353 3952 3952
intro 16271
intro 16272
mp 5355 3952 16273
intro 16274
dne 16275
mp 5353 16270 16276
intro 16277
mp 3221 3952 3952
intro 16279
intro 16280
mp 5355 3952 16281
intro 16282
dne 16283
mp 3221 16278 16284
intro 16285
mp 5356 16286 3952
mp 8910 3952 16287
intro 16288
gen 16289
mp 5358 3952 16290
intro 16291
dne 16292
mp 8868 3952 16293
intro 16294
gen 16295
mp 5361 3952 16296
intro 16297
dne 16298
mp 8839 3952 16299
intro 16300
gen 16301
mp 5364 3952 16302
intro 16303
dne 16304
intro 16305
mp 3613 3952 3952
intro 16307
intro 16308
mp 3615 3952 16309
intro 16310
dne 16311
mp 3613 16306 16312
intro 16313
mp 3615 3952 16281
intro 16315
dne 16316
mp 3221 16314 16317
intro 16318
mp 3616 16319 3952
mp 8822 3952 16320
intro 16321
gen 16322
mp 3618 3952 16323
intro 16324
dne 16325
mp 8805 3952 16326
intro 16327
gen 16328
mp 3621 3952 16329
intro 16330
dne 16331
mp 8381 3952 16332
intro 16333
gen 16334
mp 3624 3952 16335
intro 16336
dne 16337
intro 16338
intro 16339
gen 16340
gen 16341
gen 16342
gen 16343
mp 3674 8788 16344
intro 16345
imp 3349 4953
imp 16347 89
imp 16348 89
imp 3467 16349
imp 16350 89
imp 16351 89
imp 3221 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 3349 5348
imp 16364 89
imp 16365 89
imp 4171 16366
imp 16367 89
imp 16368 89
imp 3221 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
all 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
imp 8923 9402
all 16381
all 16382
s 9011
* 16384 5
s 16385
= 3455 16386
imp 16387 89
all 16388
imp 16389 89
* 1 16386
+ 16391 1725
= 17 16392
imp 16393 89
all 16394
imp 16395 89
imp 16396 89
imp 16390 16397
imp 16398 89
+ 9011 51
s 16400
* 16401 5
s 16402
= 216 16403
imp 16404 89
all 16405
imp 16406 89
* 1 16403
+ 16408 0
= 17 16409
imp 16410 89
all 16411
imp 16412 89
imp 16413 89
imp 16407 16414
imp 16415 89
+ 9011 848
s 16417
* 16418 5
s 16419
= 1265 16420
imp 16421 89
all 16422
imp 16423 89
* 1 16420
+ 16425 512
= 17 16426
imp 16427 89
all 16428
imp 16429 89
imp 16430 89
imp 16424 16431
imp 16432 89
imp 16433 89
imp 16416 16434
imp 16435 89
imp 16436 89
imp 16399 16437
imp 16438 89
imp 16439 89
imp 16383 16440
imp 16441 89
imp 16442 89
all 16443
imp 16444 89
imp 16445 89
all 16446
imp 13586 700
all 16448
all 16449
* 849 561
s 16451
* 16452 5
s 16453
= 4159 16454
imp 16455 89
all 16456
imp 16457 89
* 1 16454
+ 16459 2962
= 17 16460
imp 16461 89
all 16462
imp 16463 89
imp 16464 89
imp 16458 16465
imp 16466 89
+ 16451 51
s 16468
* 16469 5
s 16470
= 216 16471
imp 16472 89
all 16473
imp 16474 89
* 1 16471
+ 16476 0
= 17 16477
imp 16478 89
all 16479
imp 16480 89
imp 16481 89
imp 16475 16482
imp 16483 89
+ 16451 848
s 16485
* 16486 5
s 16487
= 665 16488
imp 16489 89
all 16490
imp 16491 89
* 1 16488
+ 16493 112
= 17 16494
imp 16495 89
all 16496
imp 16497 89
imp 16498 89
imp 16492 16499
imp 16500 89
imp 16501 89
imp 16484 16502
imp 16503 89
imp 16504 89
imp 16467 16505
imp 16506 89
imp 16507 89
imp 16450 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
imp 16513 89
all 16514
imp 16515 89
imp 13703 9557
all 16517
all 16518
s 8919
* 16520 5
s 16521
= 4223 16522
imp 16523 89
all 16524
imp 16525 89
* 1 16522
+ 16527 4221
= 17 16528
imp 16529 89
all 16530
imp 16531 89
imp 16532 89
imp 16526 16533
imp 16534 89
+ 8919 51
s 16536
* 16537 5
s 16538
= 562 16539
imp 16540 89
all 16541
imp 16542 89
* 1 16539
+ 16544 127
= 17 16545
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 16543 16550
imp 16551 89
+ 8919 848
s 16553
* 16554 5
s 16555
= 665 16556
imp 16557 89
all 16558
imp 16559 89
* 1 16556
+ 16561 112
= 17 16562
imp 16563 89
all 16564
imp 16565 89
imp 16566 89
imp 16560 16567
imp 16568 89
imp 16569 89
imp 16552 16570
imp 16571 89
imp 16572 89
imp 16535 16573
imp 16574 89
imp 16575 89
imp 16519 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
all 16584
s 13582
* 16586 5
s 16587
= 1019 16588
imp 16589 89
all 16590
imp 16591 89
* 1 16588
+ 16593 364
= 17 16594
imp 16595 89
all 16596
imp 16597 89
imp 16598 89
imp 16592 16599
imp 16600 89
+ 13582 51
s 16602
* 16603 5
s 16604
= 562 16605
imp 16606 89
all 16607
imp 16608 89
* 1 16605
+ 16610 127
= 17 16611
imp 16612 89
all 16613
imp 16614 89
imp 16615 89
imp 16609 16616
imp 16617 89
+ 13582 848
s 16619
* 16620 5
s 16621
= 665 16622
imp 16623 89
all 16624
imp 16625 89
* 1 16622
+ 16627 112
= 17 16628
imp 16629 89
all 16630
imp 16631 89
imp 16632 89
imp 16626 16633
imp 16634 89
imp 16635 89
imp 16618 16636
imp 16637 89
imp 16638 89
imp 16601 16639
imp 16640 89
imp 16641 89
imp 8918 16642
imp 16643 89
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
all 16648
imp 16649 89
all 16650
all 16651
imp 1015 8958
all 16653
all 16654
imp 16655 1077
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
all 16663
all 16664
all 16665
= 1098 800
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 797 16671
imp 16672 89
imp 16673 264
imp 1015 16674
all 16675
all 16676
imp 16677 1077
imp 16678 89
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
all 16683
imp 16684 89
all 16685
all 16686
all 16687
all 16688
spec 1090 17 3952
spec 16689 5 16690
spec 16666 193 16691
spec 16652 561 16692
spec 16585 0 16693
spec 16516 112 16694
imp 3349 6802
imp 16696 89
imp 16697 89
imp 4235 16698
imp 16699 89
imp 16700 89
imp 3221 16701
imp 16702 89
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
all 16707
imp 16708 89
imp 16709 89
all 16710
imp 16711 89
imp 3349 6832
imp 16713 89
imp 16714 89
imp 4887 16715
imp 16716 89
imp 16717 89
imp 3221 16718
imp 16719 89
imp 16720 89
all 16721
imp 16722 89
imp 16723 89
all 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
= 7 561
imp 16730 89
all 16731
imp 16732 89
imp 3390 5348
imp 16734 89
imp 16735 89
imp 3761 16736
imp 16737 89
imp 16738 89
imp 16733 16739
imp 16740 89
imp 16741 89
all 16742
imp 16743 89
= 1264 0
= 364 51
imp 16745 16746
= 1725 193
= 0 0
= 7 563
imp 16750 89
all 16751
imp 16752 89
= 3749 9872
imp 16754 89
all 16755
imp 16756 89
+ 9877 690
= 127 16758
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 16757 16763
imp 16764 89
imp 16765 89
imp 9980 16766
imp 16767 89
imp 16768 89
imp 9968 16769
imp 16770 89
imp 16771 89
imp 16753 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16749 16777
imp 16748 16778
all 16779
= 2962 6
= 0 193
= 7 1725
imp 16783 89
all 16784
imp 16785 89
= 5038 10005
imp 16787 89
all 16788
imp 16789 89
+ 10010 5036
= 512 16791
imp 16792 89
all 16793
imp 16794 89
imp 16795 89
imp 16790 16796
imp 16797 89
imp 16798 10052
imp 16799 89
imp 16800 89
imp 16786 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
= 4902 10035
imp 16807 89
all 16808
imp 16809 89
+ 10040 798
= 512 16811
imp 16812 89
all 16813
imp 16814 89
imp 16815 89
imp 16810 16816
imp 16817 89
imp 16818 89
imp 10084 16819
imp 16820 89
imp 16821 89
imp 10072 16822
imp 16823 89
imp 16824 89
imp 16786 16825
imp 16826 89
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 16806 16831
imp 16832 89
imp 16833 89
all 16834
imp 16835 89
imp 16782 16836
imp 16781 16837
all 16838
all 16839
imp 16840 89
imp 16780 16841
imp 16842 89
imp 16843 89
imp 16747 16844
imp 16845 89
= 127 4228
imp 16847 89
all 16848
imp 16849 89
imp 16850 89
imp 4227 16851
imp 16852 89
= 127 3342
imp 16854 89
all 16855
imp 16856 89
imp 16857 89
imp 3341 16858
imp 16859 89
= 127 6794
imp 16861 89
all 16862
imp 16863 89
imp 16864 89
imp 6793 16865
imp 16866 89
imp 16867 89
imp 16860 16868
imp 16869 89
imp 16870 89
imp 16853 16871
imp 16872 89
imp 16873 89
imp 10275 16874
imp 16875 89
imp 16876 89
all 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
spec 16727 5 3952
spec 16880 1 3952
= 562 3454
imp 16885 89
all 16886
imp 16887 89
imp 16888 3565
all 16889
all 16890
all 16891
all 16892
imp 16893 16440
imp 16894 89
spec 16372 168 3952
imp 699 763
imp 13586 16897
all 16898
all 16899
* 16452 17
s 16901
= 4159 16902
imp 16903 89
all 16904
imp 16905 89
* 1 16902
+ 16907 2962
= 112 16908
imp 16909 89
all 16910
imp 16911 89
imp 16912 89
imp 16906 16913
imp 16914 89
* 16469 17
s 16916
= 216 16917
imp 16918 89
all 16919
imp 16920 89
* 1 16917
+ 16922 0
= 112 16923
imp 16924 89
all 16925
imp 16926 89
imp 16927 89
imp 16921 16928
imp 16929 89
* 16486 17
s 16931
= 7 16932
imp 16933 89
all 16934
imp 16935 89
* 1 16932
+ 16937 5
= 112 16938
imp 16939 89
all 16940
imp 16941 89
imp 16942 89
imp 16936 16943
imp 16944 89
imp 16945 89
imp 16930 16946
imp 16947 89
imp 16948 89
imp 16915 16949
imp 16950 89
= 1725 0
= 1 51
imp 16952 16953
= 2962 193
= 7 1264
imp 16956 89
all 16957
imp 16958 89
imp 16959 10459
imp 16960 89
imp 16961 89
all 16962
imp 16963 89
imp 16749 16964
imp 16955 16965
all 16966
= 4221 6
= 7 2962
imp 16969 89
all 16970
imp 16971 89
= 6515 10478
imp 16973 89
all 16974
imp 16975 89
+ 10483 5451
= 519 16977
imp 16978 89
all 16979
imp 16980 89
imp 16981 89
imp 16976 16982
imp 16983 89
imp 16984 10525
imp 16985 89
imp 16986 89
imp 16972 16987
imp 16988 89
imp 16989 89
all 16990
imp 16991 89
imp 16972 10576
imp 16993 89
imp 16994 89
all 16995
imp 16996 89
imp 16997 89
imp 16992 16998
imp 16999 89
imp 17000 89
all 17001
imp 17002 89
imp 16782 17003
imp 16968 17004
all 17005
all 17006
imp 17007 89
imp 16967 17008
imp 17009 89
imp 17010 89
imp 16954 17011
imp 17012 89
= 562 4158
imp 17014 89
all 17015
imp 17016 89
imp 17017 2367
all 17018
all 17019
all 17020
all 17021
imp 17013 17022
imp 16951 17023
imp 2971 17024
imp 16900 17025
imp 748 2396
imp 13703 17027
all 17028
all 17029
= 562 4221
imp 17031 89
all 17032
imp 17033 89
imp 17034 3211
all 17035
all 17036
all 17037
all 17038
* 16520 112
s 17040
= 4223 17041
imp 17042 89
all 17043
imp 17044 89
* 1 17041
+ 17046 4221
= 127 17047
imp 17048 89
all 17049
imp 17050 89
imp 17051 89
imp 17045 17052
imp 17053 89
* 16537 112
s 17055
= 169 17056
imp 17057 89
all 17058
imp 17059 89
* 1 17056
+ 17061 17
= 127 17062
imp 17063 89
all 17064
imp 17065 89
imp 17066 89
imp 17060 17067
imp 17068 89
* 16554 112
s 17070
= 7 17071
imp 17072 89
all 17073
imp 17074 89
* 1 17071
+ 17076 5
= 127 17077
imp 17078 89
all 17079
imp 17080 89
imp 17081 89
imp 17075 17082
imp 17083 89
imp 17084 89
imp 17069 17085
imp 17086 89
imp 17087 89
imp 17054 17088
imp 17089 89
= 2962 0
imp 17091 1661
= 4221 193
imp 16786 10722
imp 17094 89
imp 17095 89
all 17096
imp 17097 89
imp 1660 17098
imp 17093 17099
all 17100
= 4873 6
= 7 4221
imp 17103 89
all 17104
imp 17105 89
= 6566 1460
imp 17107 89
all 17108
imp 17109 89
+ 1465 6564
= 690 17111
imp 17112 89
all 17113
imp 17114 89
imp 17115 89
imp 17110 17116
imp 17117 89
imp 17118 1507
imp 17119 89
imp 17120 89
imp 17106 17121
imp 17122 89
imp 17123 89
all 17124
imp 17125 89
imp 17106 10790
imp 17127 89
imp 17128 89
all 17129
imp 17130 89
imp 17131 89
imp 17126 17132
imp 17133 89
imp 17134 89
all 17135
imp 17136 89
imp 1663 17137
imp 17102 17138
all 17139
all 17140
imp 17141 89
imp 17101 17142
imp 17143 89
imp 17144 89
imp 17092 17145
imp 17146 89
= 562 4222
imp 17148 89
all 17149
imp 17150 89
imp 17151 2753
all 17152
all 17153
all 17154
all 17155
imp 17147 17156
imp 17090 17157
imp 17039 17158
imp 17030 17159
all 17160
imp 807 528
imp 8915 17162
all 17163
all 17164
* 16586 127
s 17166
= 665 17167
imp 17168 89
all 17169
imp 17170 89
* 1 17167
+ 17172 112
= 364 17173
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 17171 17178
imp 17179 89
* 16603 127
s 17181
= 169 17182
imp 17183 89
all 17184
imp 17185 89
* 1 17182
+ 17187 17
= 364 17188
imp 17189 89
all 17190
imp 17191 89
imp 17192 89
imp 17186 17193
imp 17194 89
* 16620 127
s 17196
= 7 17197
imp 17198 89
all 17199
imp 17200 89
* 1 17197
+ 17202 5
= 364 17203
imp 17204 89
all 17205
imp 17206 89
imp 17207 89
imp 17201 17208
imp 17209 89
imp 17210 89
imp 17195 17211
imp 17212 89
imp 17213 89
imp 17180 17214
imp 17215 89
imp 16972 10933
imp 17217 89
imp 17218 89
all 17219
imp 17220 89
imp 1660 17221
imp 1663 17222
all 17223
= 7 4873
imp 17225 89
all 17226
imp 17227 89
imp 17228 10960
imp 17229 89
imp 17230 89
all 17231
imp 17232 89
imp 17228 10996
imp 17234 89
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17233 17239
imp 17240 89
imp 17241 89
all 17242
imp 17243 89
imp 1663 17244
imp 1720 17245
all 17246
all 17247
imp 17248 89
imp 17224 17249
imp 17250 89
imp 17251 89
imp 1662 17252
imp 17253 89
= 562 4874
imp 17255 89
all 17256
imp 17257 89
imp 17258 2361
all 17259
all 17260
all 17261
all 17262
imp 17254 17263
imp 17216 17264
imp 14776 17265
imp 17165 17266
all 17267
all 17268
imp 870 699
imp 2774 17270
all 17271
all 17272
imp 11273 2973
imp 17273 17274
all 17275
all 17276
all 17277
imp 1107 11040
imp 2774 17279
all 17280
all 17281
imp 11810 11571
imp 17282 17283
all 17284
all 17285
all 17286
all 17287
imp 9026 699
imp 2774 17289
all 17290
all 17291
imp 2782 15019
all 17293
all 17294
all 17295
all 17296
imp 17297 2973
imp 17292 17298
all 17299
all 17300
all 17301
all 17302
all 17303
= 2050 800
imp 17305 89
all 17306
imp 17307 89
imp 17308 89
imp 797 17309
imp 17310 89
imp 17311 699
imp 2774 17312
all 17313
all 17314
= 2535 2433
imp 17316 89
all 17317
imp 17318 89
imp 17319 89
imp 2431 17320
imp 17321 89
= 2535 2448
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
imp 2446 17327
imp 17328 89
= 2535 2463
imp 17330 89
all 17331
imp 17332 89
imp 17333 89
imp 2461 17334
imp 17335 89
imp 17336 89
imp 17329 17337
imp 17338 89
imp 17339 89
imp 17322 17340
imp 17341 89
= 10000 2481
imp 17343 89
all 17344
imp 17345 89
imp 17346 89
imp 2480 17347
imp 17348 89
= 10000 2493
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
imp 2492 17354
imp 17355 89
= 10000 2505
imp 17357 89
all 17358
imp 17359 89
imp 17360 89
imp 2504 17361
imp 17362 89
imp 17363 89
imp 17356 17364
imp 17365 89
imp 17366 89
imp 17349 17367
imp 17368 89
imp 17369 89
imp 1667 17370
imp 17371 89
imp 17372 89
all 17373
imp 17374 89
imp 1660 17375
imp 1663 17376
all 17377
= 10736 2537
imp 17379 89
all 17380
imp 17381 89
imp 17382 89
imp 2534 17383
imp 17384 89
= 10736 2552
imp 17386 89
all 17387
imp 17388 89
imp 17389 89
imp 2550 17390
imp 17391 89
= 10736 2567
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
imp 2565 17397
imp 17398 89
imp 17399 89
imp 17392 17400
imp 17401 89
imp 17402 89
imp 17385 17403
imp 17404 89
imp 17405 89
imp 1724 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
= 10736 2591
imp 17412 89
all 17413
imp 17414 89
imp 17415 89
imp 2590 17416
imp 17417 89
= 10736 2603
imp 17419 89
all 17420
imp 17421 89
imp 17422 89
imp 2602 17423
imp 17424 89
= 10736 2615
imp 17426 89
all 17427
imp 17428 89
imp 17429 89
imp 2614 17430
imp 17431 89
imp 17432 89
imp 17425 17433
imp 17434 89
imp 17435 89
imp 17418 17436
imp 17437 89
imp 17438 89
imp 1724 17439
imp 17440 89
imp 17441 89
all 17442
imp 17443 89
imp 17444 89
imp 17411 17445
imp 17446 89
imp 17447 89
all 17448
imp 17449 89
imp 1663 17450
imp 1720 17451
all 17452
all 17453
imp 17454 89
imp 17378 17455
imp 17456 89
imp 17457 89
imp 1662 17458
imp 17459 89
imp 17342 17460
imp 2782 17461
all 17462
all 17463
all 17464
all 17465
imp 17466 2973
imp 17315 17467
all 17468
all 17469
all 17470
all 17471
all 17472
all 17473
spec 2982 127 3952
spec 17474 112 17475
spec 17304 5 17476
spec 17288 1 17477
spec 17278 168 17478
spec 17269 1264 17479
spec 17161 0 17480
spec 17026 364 17481
mp 16383 17482 3952
mp 14771 17483 3952
mp 16439 17484 3952
mp 16846 17485 3952
mp 16893 3952 17486
mp 16439 17487 3952
intro 17488
mp 16895 16896 17489
intro 17490
mp 16374 16884 17491
intro 17492
mp 16882 16883 17493
intro 17494
intro 17495
= 0 1264
= 216 1725
imp 17498 89
all 17499
imp 17500 89
spec 12017 1264 12018
spec 220 512 3952
mp 17501 17502 17503
= 1 1725
refl 1264
law 17506
subst 17505 1264 0 3952 17507
mp 17497 17504 17508
intro 17509
dne 17510
intro 17511
mp 16747 3952 17512
= 4250 10439
imp 17514 89
all 17515
imp 17516 89
+ 10444 739
= 364 17518
imp 17519 89
all 17520
imp 17521 89
imp 17522 89
imp 17517 17523
imp 17524 89
imp 17525 89
imp 10437 17526
imp 17527 89
imp 17528 89
imp 10422 17529
imp 17530 89
imp 17531 89
imp 16959 17532
imp 17533 89
imp 17534 89
all 17535
imp 17536 89
= 690 1
imp 16955 17538
spec 1386 519 3952
spec 17539 1 17540
mp 16748 17541 3952
subst 17537 519 1 17542 3952
intro 17543
intro 17544
gen 17545
mp 16780 3952 17546
spec 12017 193 12018
spec 220 1 3952
mp 220 17548 17549
mp 16782 17550 3952
intro 17551
dne 17552
intro 17553
intro 17554
gen 17555
gen 17556
mp 16840 17547 17557
intro 17558
mp 16843 17513 17559
intro 17560
mp 16846 17496 17561
intro 17562
* 13522 5
s 17564
= 1726 17565
imp 17566 89
all 17567
imp 17568 89
* 1 17565
+ 17570 519
= 17 17571
imp 17572 89
all 17573
imp 17574 89
imp 17575 89
imp 17569 17576
imp 17577 89
* 13539 5
s 17579
= 1680 17580
imp 17581 89
all 17582
imp 17583 89
* 1 17580
+ 17585 51
= 17 17586
imp 17587 89
all 17588
imp 17589 89
imp 17590 89
imp 17584 17591
imp 17592 89
* 13556 5
s 17594
= 1265 17595
imp 17596 89
all 17597
imp 17598 89
* 1 17595
+ 17600 512
= 17 17601
imp 17602 89
all 17603
imp 17604 89
imp 17605 89
imp 17599 17606
imp 17607 89
imp 17608 89
imp 17593 17609
imp 17610 89
imp 17611 89
imp 17578 17612
imp 17613 89
imp 17614 89
imp 13581 17615
imp 17616 89
spec 16742 17 3952
mp 13581 3952 14249
= 1726 13524
imp 17620 89
all 17621
imp 17622 89
+ 13529 519
= 364 17624
imp 17625 89
all 17626
imp 17627 89
imp 17628 89
imp 17623 17629
imp 17630 89
= 1680 13541
imp 17632 89
all 17633
imp 17634 89
+ 13546 51
= 364 17636
imp 17637 89
all 17638
imp 17639 89
imp 17640 89
imp 17635 17641
imp 17642 89
= 1265 13558
imp 17644 89
all 17645
imp 17646 89
+ 13563 512
= 364 17648
imp 17649 89
all 17650
imp 17651 89
imp 17652 89
imp 17647 17653
imp 17654 89
imp 17655 89
imp 17643 17656
imp 17657 89
imp 17658 89
imp 17631 17659
imp 17660 89
= 3749 2789
imp 17662 89
all 17663
imp 17664 89
+ 2794 690
= 512 17666
imp 17667 89
all 17668
imp 17669 89
imp 17670 89
imp 17665 17671
imp 17672 89
= 1680 2804
imp 17674 89
all 17675
imp 17676 89
+ 2809 51
= 512 17678
imp 17679 89
all 17680
imp 17681 89
imp 17682 89
imp 17677 17683
imp 17684 89
imp 17685 2833
imp 17686 89
imp 17687 89
imp 17673 17688
imp 17689 89
* 880 17
s 17691
= 3749 17692
imp 17693 89
all 17694
imp 17695 89
* 1 17692
+ 17697 690
= 112 17698
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
imp 17696 17703
imp 17704 89
* 897 17
s 17706
= 1680 17707
imp 17708 89
all 17709
imp 17710 89
* 1 17707
+ 17712 51
= 112 17713
imp 17714 89
all 17715
imp 17716 89
imp 17717 89
imp 17711 17718
imp 17719 89
* 914 17
s 17721
= 7 17722
imp 17723 89
all 17724
imp 17725 89
* 1 17722
+ 17727 5
= 112 17728
imp 17729 89
all 17730
imp 17731 89
imp 17732 89
imp 17726 17733
imp 17734 89
imp 17735 89
imp 17720 17736
imp 17737 89
imp 17738 89
imp 17705 17739
imp 17740 89
imp 17690 17741
imp 13609 17742
imp 16900 17743
= 4250 13729
imp 17745 89
all 17746
imp 17747 89
+ 13734 739
= 519 17749
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
imp 17748 17754
imp 17755 89
imp 17756 13780
imp 17757 89
* 13727 112
s 17759
= 4250 17760
imp 17761 89
all 17762
imp 17763 89
* 1 17760
+ 17765 739
= 127 17766
imp 17767 89
all 17768
imp 17769 89
imp 17770 89
imp 17764 17771
imp 17772 89
* 13744 112
s 17774
= 169 17775
imp 17776 89
all 17777
imp 17778 89
* 1 17775
+ 17780 17
= 127 17781
imp 17782 89
all 17783
imp 17784 89
imp 17785 89
imp 17779 17786
imp 17787 89
* 13761 112
s 17789
= 7 17790
imp 17791 89
all 17792
imp 17793 89
* 1 17790
+ 17795 5
= 127 17796
imp 17797 89
all 17798
imp 17799 89
imp 17800 89
imp 17794 17801
imp 17802 89
imp 17803 89
imp 17788 17804
imp 17805 89
imp 17806 89
imp 17773 17807
imp 17808 89
imp 17758 17809
imp 13020 17810
imp 17030 17811
all 17812
* 1021 127
s 17814
= 665 17815
imp 17816 89
all 17817
imp 17818 89
* 1 17815
+ 17820 112
= 364 17821
imp 17822 89
all 17823
imp 17824 89
imp 17825 89
imp 17819 17826
imp 17827 89
* 1038 127
s 17829
= 169 17830
imp 17831 89
all 17832
imp 17833 89
* 1 17830
+ 17835 17
= 364 17836
imp 17837 89
all 17838
imp 17839 89
imp 17840 89
imp 17834 17841
imp 17842 89
* 1055 127
s 17844
= 7 17845
imp 17846 89
all 17847
imp 17848 89
* 1 17845
+ 17850 5
= 364 17851
imp 17852 89
all 17853
imp 17854 89
imp 17855 89
imp 17849 17856
imp 17857 89
imp 17858 89
imp 17843 17859
imp 17860 89
imp 17861 89
imp 17828 17862
imp 17863 89
imp 13889 17864
imp 13024 17865
imp 17165 17866
all 17867
all 17868
imp 8957 17270
all 17870
all 17871
imp 935 2838
imp 13949 17873
imp 17872 17874
all 17875
all 17876
all 17877
imp 1107 748
imp 854 17879
all 17880
all 17881
imp 1179 986
imp 878 17883
imp 17882 17884
all 17885
all 17886
all 17887
all 17888
imp 9026 12674
imp 854 17890
all 17891
all 17892
imp 3038 10151
imp 878 17894
imp 17893 17895
all 17896
all 17897
all 17898
all 17899
all 17900
imp 9067 748
imp 854 17902
all 17903
all 17904
imp 2476 986
imp 878 17906
imp 17905 17907
all 17908
all 17909
all 17910
all 17911
all 17912
all 17913
= 2528 863
imp 17915 89
all 17916
imp 17917 89
imp 17918 89
imp 860 17919
imp 17920 89
imp 17921 748
imp 854 17922
all 17923
all 17924
= 1733 888
imp 17926 89
all 17927
imp 17928 89
imp 17929 89
imp 886 17930
imp 17931 89
= 1733 905
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
imp 903 17937
imp 17938 89
= 1733 922
imp 17940 89
all 17941
imp 17942 89
imp 17943 89
imp 920 17944
imp 17945 89
imp 17946 89
imp 17939 17947
imp 17948 89
imp 17949 89
imp 17932 17950
imp 17951 89
imp 17952 986
imp 878 17953
imp 17925 17954
all 17955
all 17956
all 17957
all 17958
all 17959
all 17960
all 17961
spec 997 127 3952
spec 17962 112 17963
spec 17914 5 17964
spec 17901 1 17965
spec 17889 168 17966
spec 17878 17 17967
spec 17869 512 17968
spec 17813 51 17969
spec 17744 364 17970
mp 16383 17971 3952
mp 13581 17972 14249
mp 17661 17973 3952
mp 17614 17619 17974
intro 17975
mp 17617 17618 17976
intro 17977
mp 16744 17563 17978
intro 17979
mp 16439 3952 3952
intro 17981
intro 17982
mp 16441 3952 17983
intro 17984
dne 17985
mp 16439 17980 17986
intro 17987
mp 16383 3952 3952
intro 17989
intro 17990
mp 16441 3952 17991
intro 17992
dne 17993
mp 16383 17988 17994
intro 17995
mp 16442 17996 3952
mp 16729 3952 17997
intro 17998
gen 17999
mp 16444 3952 18000
intro 18001
dne 18002
mp 16712 3952 18003
intro 18004
gen 18005
mp 16447 16695 18006
intro 18007
dne 18008
intro 18009
mp 3395 3952 3952
intro 18011
intro 18012
mp 3397 3952 18013
intro 18014
dne 18015
mp 3395 18010 18016
intro 18017
mp 3397 3952 16281
intro 18019
dne 18020
mp 3221 18018 18021
intro 18022
mp 3398 18023 3952
mp 16380 3952 18024
intro 18025
gen 18026
mp 3400 3952 18027
intro 18028
dne 18029
mp 16363 3952 18030
intro 18031
gen 18032
mp 3403 3952 18033
intro 18034
dne 18035
mp 5987 3952 18036
intro 18037
gen 18038
mp 3406 3952 18039
intro 18040
dne 18041
intro 18042
gen 18043
gen 18044
mp 3608 16346 18045
intro 18046
* 849 0
= 169 18048
imp 18049 89
all 18050
imp 18051 89
* 168 0
s 18053
= 7 18054
imp 18055 89
all 18056
imp 18057 89
* 1 18054
+ 18059 5
= 0 18060
imp 18061 89
all 18062
imp 18063 89
imp 18064 89
imp 18058 18065
imp 18066 89
imp 18067 264
imp 18052 18068
all 18069
all 18070
s 18048
* 18072 5
s 18073
= 216 18074
imp 18075 89
all 18076
imp 18077 89
* 1 18074
+ 18079 0
= 17 18080
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 18078 18085
imp 18086 89
+ 18048 51
s 18088
* 18089 5
s 18090
= 665 18091
imp 18092 89
all 18093
imp 18094 89
* 1 18091
+ 18096 112
= 17 18097
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
imp 18095 18102
imp 18103 89
+ 4782 1
+ 18048 848
s 18106
* 18107 5
s 18108
= 18105 18109
imp 18110 89
all 18111
imp 18112 89
* 1 18109
+ 18114 222
= 17 18115
imp 18116 89
all 18117
imp 18118 89
imp 18119 89
imp 18113 18120
imp 18121 89
imp 18122 89
imp 18104 18123
imp 18124 89
imp 18125 89
imp 18087 18126
imp 18127 89
imp 18128 89
imp 18071 18129
imp 18130 89
imp 18131 89
all 18132
imp 18133 89
imp 18134 89
all 18135
= 562 18091
imp 18137 89
all 18138
imp 18139 89
+ 18096 127
= 17 18141
imp 18142 89
all 18143
imp 18144 89
imp 18145 89
imp 18140 18146
imp 18147 89
= 665 18109
imp 18149 89
all 18150
imp 18151 89
+ 18114 112
= 17 18153
imp 18154 89
all 18155
imp 18156 89
imp 18157 89
imp 18152 18158
imp 18159 89
imp 18160 89
imp 18148 18161
imp 18162 89
imp 18163 89
imp 18087 18164
imp 18165 89
imp 18166 89
imp 18071 18167
imp 18168 89
imp 18169 89
all 18170
imp 18171 89
imp 18172 89
all 18173
imp 18174 89
all 18175
= 1019 18074
imp 18177 89
all 18178
imp 18179 89
+ 18079 364
= 17 18181
imp 18182 89
all 18183
imp 18184 89
imp 18185 89
imp 18180 18186
imp 18187 89
imp 18188 18164
imp 18189 89
imp 18190 89
imp 18071 18191
imp 18192 89
imp 18193 89
all 18194
imp 18195 89
imp 18196 89
all 18197
imp 18198 89
all 18199
all 18200
imp 1015 18068
all 18202
all 18203
imp 18204 1077
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
all 18212
all 18213
all 18214
= 0 800
imp 18216 89
all 18217
imp 18218 89
imp 18219 89
imp 797 18220
imp 18221 89
imp 18222 264
imp 1015 18223
all 18224
all 18225
imp 18226 1077
imp 18227 89
imp 18228 89
all 18229
imp 18230 89
imp 18231 89
all 18232
imp 18233 89
all 18234
all 18235
all 18236
all 18237
spec 1090 0 3952
spec 18238 0 18239
spec 18215 0 18240
spec 18201 0 18241
spec 18176 1 18242
spec 18175 193 18243
= 3325 3253
imp 18245 89
all 18246
imp 18247 89
+ 3258 563
= 112 18249
imp 18250 89
all 18251
imp 18252 89
imp 18253 89
imp 18248 18254
imp 18255 89
imp 18256 89
imp 3251 18257
imp 18258 89
imp 18259 89
imp 3306 18260
imp 18261 89
imp 18262 89
imp 3221 18263
imp 18264 89
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
= 3412 3253
imp 18275 89
all 18276
imp 18277 89
+ 3258 1264
= 112 18279
imp 18280 89
all 18281
imp 18282 89
imp 18283 89
imp 18278 18284
imp 18285 89
imp 18286 89
imp 3479 18287
imp 18288 89
imp 18289 89
imp 3306 18290
imp 18291 89
imp 18292 89
imp 3221 18293
imp 18294 89
imp 18295 89
all 18296
imp 18297 89
imp 18298 89
all 18299
imp 18300 89
imp 18301 89
all 18302
imp 18303 89
* 880 0
s 18305
= 665 18306
imp 18307 89
all 18308
imp 18309 89
* 1 18306
+ 18311 112
= 0 18312
imp 18313 89
all 18314
imp 18315 89
imp 18316 89
imp 18310 18317
imp 18318 89
* 897 0
s 18320
= 169 18321
imp 18322 89
all 18323
imp 18324 89
* 1 18321
+ 18326 17
= 0 18327
imp 18328 89
all 18329
imp 18330 89
imp 18331 89
imp 18325 18332
imp 18333 89
* 914 0
s 18335
= 7 18336
imp 18337 89
all 18338
imp 18339 89
* 1 18336
+ 18341 5
= 0 18342
imp 18343 89
all 18344
imp 18345 89
imp 18346 89
imp 18340 18347
imp 18348 89
imp 18349 89
imp 18334 18350
imp 18351 89
imp 18352 89
imp 18319 18353
imp 18354 89
* 1397 0
s 18356
= 169 18357
imp 18358 89
all 18359
imp 18360 89
* 1 18357
+ 18362 17
= 0 18363
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
imp 18361 18368
imp 18369 89
* 1414 0
s 18371
= 1680 18372
imp 18373 89
all 18374
imp 18375 89
* 1 18372
+ 18377 51
= 0 18378
imp 18379 89
all 18380
imp 18381 89
imp 18382 89
imp 18376 18383
imp 18384 89
* 1431 0
s 18386
= 665 18387
imp 18388 89
all 18389
imp 18390 89
* 1 18387
+ 18392 112
= 0 18393
imp 18394 89
all 18395
imp 18396 89
imp 18397 89
imp 18391 18398
imp 18399 89
imp 18400 89
imp 18385 18401
imp 18402 89
imp 18403 89
imp 18370 18404
imp 18405 89
imp 18406 89
imp 1667 18407
imp 18408 89
imp 18409 89
all 18410
imp 18411 89
imp 1660 18412
imp 1663 18413
all 18414
= 1726 18357
imp 18416 89
all 18417
imp 18418 89
+ 18362 519
= 0 18420
imp 18421 89
all 18422
imp 18423 89
imp 18424 89
imp 18419 18425
imp 18426 89
= 665 18372
imp 18428 89
all 18429
imp 18430 89
+ 18377 112
= 0 18432
imp 18433 89
all 18434
imp 18435 89
imp 18436 89
imp 18431 18437
imp 18438 89
= 169 18387
imp 18440 89
all 18441
imp 18442 89
+ 18392 17
= 0 18444
imp 18445 89
all 18446
imp 18447 89
imp 18448 89
imp 18443 18449
imp 18450 89
imp 18451 89
imp 18439 18452
imp 18453 89
imp 18454 89
imp 18427 18455
imp 18456 89
imp 18457 89
imp 1724 18458
imp 18459 89
imp 18460 89
all 18461
imp 18462 89
= 562 18357
imp 18464 89
all 18465
imp 18466 89
+ 18362 127
= 0 18468
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
imp 18467 18473
imp 18474 89
= 169 18372
imp 18476 89
all 18477
imp 18478 89
+ 18377 17
= 0 18480
imp 18481 89
all 18482
imp 18483 89
imp 18484 89
imp 18479 18485
imp 18486 89
= 1019 18387
imp 18488 89
all 18489
imp 18490 89
+ 18392 364
= 0 18492
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
imp 18491 18497
imp 18498 89
imp 18499 89
imp 18487 18500
imp 18501 89
imp 18502 89
imp 18475 18503
imp 18504 89
imp 18505 89
imp 1724 18506
imp 18507 89
imp 18508 89
all 18509
imp 18510 89
imp 18511 89
imp 18463 18512
imp 18513 89
imp 18514 89
all 18515
imp 18516 89
imp 1663 18517
imp 1720 18518
all 18519
all 18520
imp 18521 89
imp 18415 18522
imp 18523 89
imp 18524 89
imp 1662 18525
imp 18526 89
imp 18355 18527
imp 3564 18528
all 18529
all 18530
all 18531
all 18532
= 168 168
imp 16749 18534
= 112 0
= 7 0
imp 18537 89
all 18538
imp 18539 89
= 3325 9872
imp 18541 89
all 18542
imp 18543 89
+ 9877 563
= 127 18545
imp 18546 89
all 18547
imp 18548 89
imp 18549 89
imp 18544 18550
imp 18551 89
imp 18552 89
imp 9980 18553
imp 18554 89
imp 18555 89
imp 9968 18556
imp 18557 89
imp 18558 89
imp 18540 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 18536 18564
imp 16782 18565
all 18566
= 0 6
= 127 193
= 216 10005
imp 18570 89
all 18571
imp 18572 89
+ 10010 0
= 512 18574
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
imp 18573 18579
imp 18580 89
imp 18581 10052
imp 18582 89
imp 18583 89
imp 18540 18584
imp 18585 89
imp 18586 89
all 18587
imp 18588 89
= 3455 10035
imp 18590 89
all 18591
imp 18592 89
+ 10040 1725
= 512 18594
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
imp 18593 18599
imp 18600 89
imp 18601 89
imp 10084 18602
imp 18603 89
imp 18604 89
imp 10072 18605
imp 18606 89
imp 18607 89
imp 18540 18608
imp 18609 89
imp 18610 89
all 18611
imp 18612 89
imp 18613 89
imp 18589 18614
imp 18615 89
imp 18616 89
all 18617
imp 18618 89
imp 18569 18619
imp 18568 18620
all 18621
all 18622
imp 18623 89
imp 18567 18624
imp 18625 89
imp 18626 89
imp 18535 18627
imp 18628 89
= 127 3299
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
imp 3298 18634
imp 18635 89
= 127 3244
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
imp 3242 18641
imp 18642 89
= 127 18249
imp 18644 89
all 18645
imp 18646 89
imp 18647 89
imp 18248 18648
imp 18649 89
imp 18650 89
imp 18643 18651
imp 18652 89
imp 18653 89
imp 18636 18654
imp 18655 89
imp 18656 89
imp 10275 18657
imp 18658 89
imp 18659 89
all 18660
imp 18661 89
imp 18662 89
all 18663
imp 18664 89
spec 18302 5 3952
spec 18663 1 3952
= 562 51
imp 18668 89
all 18669
imp 18670 89
imp 18671 3565
all 18672
all 18673
all 18674
all 18675
imp 18676 18129
imp 18677 89
spec 3596 0 3952
imp 18067 763
imp 18052 18680
all 18681
all 18682
* 18072 17
s 18684
= 216 18685
imp 18686 89
all 18687
imp 18688 89
* 1 18685
+ 18690 0
= 112 18691
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 18689 18696
imp 18697 89
* 18089 17
s 18699
= 562 18700
imp 18701 89
all 18702
imp 18703 89
* 1 18700
+ 18705 127
= 112 18706
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
imp 18704 18711
imp 18712 89
* 18107 17
s 18714
= 7 18715
imp 18716 89
all 18717
imp 18718 89
* 1 18715
+ 18720 5
= 112 18721
imp 18722 89
all 18723
imp 18724 89
imp 18725 89
imp 18719 18726
imp 18727 89
imp 18728 89
imp 18713 18729
imp 18730 89
imp 18731 89
imp 18698 18732
imp 18733 89
imp 16749 4808
= 127 0
imp 18540 10459
imp 18737 89
imp 18738 89
all 18739
imp 18740 89
imp 18736 18741
imp 16782 18742
all 18743
= 364 193
= 216 10478
imp 18746 89
all 18747
imp 18748 89
+ 10483 0
= 519 18750
imp 18751 89
all 18752
imp 18753 89
imp 18754 89
imp 18749 18755
imp 18756 89
imp 18757 10525
imp 18758 89
imp 18759 89
imp 18540 18760
imp 18761 89
imp 18762 89
all 18763
imp 18764 89
imp 18540 10576
imp 18766 89
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
imp 18765 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
imp 18745 18776
imp 18568 18777
all 18778
all 18779
imp 18780 89
imp 18744 18781
imp 18782 89
imp 18783 89
imp 18735 18784
imp 18785 89
imp 18671 2367
all 18787
all 18788
all 18789
all 18790
imp 18786 18791
imp 18734 18792
imp 18533 18793
imp 18683 18794
imp 18067 2396
imp 18052 18796
all 18797
all 18798
* 18072 112
s 18800
= 216 18801
imp 18802 89
all 18803
imp 18804 89
* 1 18801
+ 18806 0
= 127 18807
imp 18808 89
all 18809
imp 18810 89
imp 18811 89
imp 18805 18812
imp 18813 89
* 18089 112
s 18815
= 169 18816
imp 18817 89
all 18818
imp 18819 89
* 1 18816
+ 18821 17
= 127 18822
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
imp 18820 18827
imp 18828 89
* 18107 112
s 18830
= 7 18831
imp 18832 89
all 18833
imp 18834 89
* 1 18831
+ 18836 5
= 127 18837
imp 18838 89
all 18839
imp 18840 89
imp 18841 89
imp 18835 18842
imp 18843 89
imp 18844 89
imp 18829 18845
imp 18846 89
imp 18847 89
imp 18814 18848
imp 18849 89
imp 16749 1661
imp 18540 10722
imp 18852 89
imp 18853 89
all 18854
imp 18855 89
imp 1660 18856
imp 16782 18857
all 18858
= 216 1460
imp 18860 89
all 18861
imp 18862 89
+ 1465 0
= 690 18864
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
imp 18863 18869
imp 18870 89
imp 18871 1507
imp 18872 89
imp 18873 89
imp 18540 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18540 10790
imp 18880 89
imp 18881 89
all 18882
imp 18883 89
imp 18884 89
imp 18879 18885
imp 18886 89
imp 18887 89
all 18888
imp 18889 89
imp 1663 18890
imp 18568 18891
all 18892
all 18893
imp 18894 89
imp 18859 18895
imp 18896 89
imp 18897 89
imp 18851 18898
imp 18899 89
imp 18671 2753
all 18901
all 18902
all 18903
all 18904
imp 18900 18905
imp 18850 18906
imp 18533 18907
imp 18799 18908
all 18909
imp 18067 528
imp 18052 18911
all 18912
all 18913
* 18072 127
s 18915
= 665 18916
imp 18917 89
all 18918
imp 18919 89
* 1 18916
+ 18921 112
= 364 18922
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
imp 18920 18927
imp 18928 89
* 18089 127
s 18930
= 169 18931
imp 18932 89
all 18933
imp 18934 89
* 1 18931
+ 18936 17
= 364 18937
imp 18938 89
all 18939
imp 18940 89
imp 18941 89
imp 18935 18942
imp 18943 89
* 18107 127
s 18945
= 7 18946
imp 18947 89
all 18948
imp 18949 89
* 1 18946
+ 18951 5
= 364 18952
imp 18953 89
all 18954
imp 18955 89
imp 18956 89
imp 18950 18957
imp 18958 89
imp 18959 89
imp 18944 18960
imp 18961 89
imp 18962 89
imp 18929 18963
imp 18964 89
imp 18540 10933
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 1660 18970
imp 1663 18971
all 18972
imp 18540 10960
imp 18974 89
imp 18975 89
all 18976
imp 18977 89
imp 18540 10996
imp 18979 89
imp 18980 89
all 18981
imp 18982 89
imp 18983 89
imp 18978 18984
imp 18985 89
imp 18986 89
all 18987
imp 18988 89
imp 1663 18989
imp 1720 18990
all 18991
all 18992
imp 18993 89
imp 18973 18994
imp 18995 89
imp 18996 89
imp 1662 18997
imp 18998 89
imp 18671 2361
all 19000
all 19001
all 19002
all 19003
imp 18999 19004
imp 18965 19005
imp 18533 19006
imp 18914 19007
all 19008
all 19009
imp 18067 699
imp 2774 19011
all 19012
all 19013
imp 2782 18528
all 19015
all 19016
all 19017
all 19018
imp 19019 2973
imp 19014 19020
all 19021
all 19022
all 19023
imp 18067 11040
imp 2774 19025
all 19026
all 19027
imp 19019 11571
imp 19028 19029
all 19030
all 19031
all 19032
all 19033
all 19024
all 19035
imp 18222 699
imp 2774 19037
all 19038
all 19039
= 0 2433
imp 19041 89
all 19042
imp 19043 89
imp 19044 89
imp 2431 19045
imp 19046 89
= 0 2448
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
imp 2446 19052
imp 19053 89
= 0 2463
imp 19055 89
all 19056
imp 19057 89
imp 19058 89
imp 2461 19059
imp 19060 89
imp 19061 89
imp 19054 19062
imp 19063 89
imp 19064 89
imp 19047 19065
imp 19066 89
= 0 2481
imp 19068 89
all 19069
imp 19070 89
imp 19071 89
imp 2480 19072
imp 19073 89
= 0 2493
imp 19075 89
all 19076
imp 19077 89
imp 19078 89
imp 2492 19079
imp 19080 89
= 0 2505
imp 19082 89
all 19083
imp 19084 89
imp 19085 89
imp 2504 19086
imp 19087 89
imp 19088 89
imp 19081 19089
imp 19090 89
imp 19091 89
imp 19074 19092
imp 19093 89
imp 19094 89
imp 1667 19095
imp 19096 89
imp 19097 89
all 19098
imp 19099 89
imp 1660 19100
imp 1663 19101
all 19102
= 0 2537
imp 19104 89
all 19105
imp 19106 89
imp 19107 89
imp 2534 19108
imp 19109 89
= 0 2552
imp 19111 89
all 19112
imp 19113 89
imp 19114 89
imp 2550 19115
imp 19116 89
= 0 2567
imp 19118 89
all 19119
imp 19120 89
imp 19121 89
imp 2565 19122
imp 19123 89
imp 19124 89
imp 19117 19125
imp 19126 89
imp 19127 89
imp 19110 19128
imp 19129 89
imp 19130 89
imp 1724 19131
imp 19132 89
imp 19133 89
all 19134
imp 19135 89
= 0 2591
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
imp 2590 19141
imp 19142 89
= 0 2603
imp 19144 89
all 19145
imp 19146 89
imp 19147 89
imp 2602 19148
imp 19149 89
= 0 2615
imp 19151 89
all 19152
imp 19153 89
imp 19154 89
imp 2614 19155
imp 19156 89
imp 19157 89
imp 19150 19158
imp 19159 89
imp 19160 89
imp 19143 19161
imp 19162 89
imp 19163 89
imp 1724 19164
imp 19165 89
imp 19166 89
all 19167
imp 19168 89
imp 19169 89
imp 19136 19170
imp 19171 89
imp 19172 89
all 19173
imp 19174 89
imp 1663 19175
imp 1720 19176
all 19177
all 19178
imp 19179 89
imp 19103 19180
imp 19181 89
imp 19182 89
imp 1662 19183
imp 19184 89
imp 19067 19185
imp 2782 19186
all 19187
all 19188
all 19189
all 19190
imp 19191 2973
imp 19040 19192
all 19193
all 19194
all 19195
all 19196
all 19197
all 19198
spec 2982 0 3952
spec 19199 0 19200
spec 19036 5 19201
spec 19034 1 19202
spec 19024 0 19203
spec 19010 0 19204
spec 18910 17 19205
spec 18795 168 19206
mp 18071 19207 3952
mp 18533 19208 3952
mp 18128 19209 3952
mp 18629 19210 3952
mp 18676 3952 19211
mp 18128 19212 3952
intro 19213
mp 18678 18679 19214
intro 19215
mp 3598 18667 19216
intro 19217
mp 18665 18666 19218
intro 19219
intro 19220
intro 5891
mp 18535 3952 19222
mp 18567 3952 17556
= 216 168
imp 19225 89
all 19226
imp 19227 89
spec 12017 6 12018
spec 220 5 3952
mp 19228 19229 19230
mp 18568 19231 3952
intro 19232
dne 19233
intro 19234
intro 19235
gen 19236
gen 19237
mp 18623 19224 19238
intro 19239
mp 18626 19223 19240
intro 19241
mp 18629 19221 19242
intro 19243
= 0 2795
imp 19245 89
all 19246
imp 19247 89
imp 19248 89
imp 2793 19249
imp 19250 89
= 0 2810
imp 19252 89
all 19253
imp 19254 89
imp 19255 89
imp 2808 19256
imp 19257 89
= 0 2825
imp 19259 89
all 19260
imp 19261 89
imp 19262 89
imp 2823 19263
imp 19264 89
imp 19265 89
imp 19258 19266
imp 19267 89
imp 19268 89
imp 19251 19269
imp 19270 89
= 0 2843
imp 19272 89
all 19273
imp 19274 89
imp 19275 89
imp 2842 19276
imp 19277 89
= 0 2855
imp 19279 89
all 19280
imp 19281 89
imp 19282 89
imp 2854 19283
imp 19284 89
= 0 2867
imp 19286 89
all 19287
imp 19288 89
imp 19289 89
imp 2866 19290
imp 19291 89
imp 19292 89
imp 19285 19293
imp 19294 89
imp 19295 89
imp 19278 19296
imp 19297 89
imp 19298 89
imp 1667 19299
imp 19300 89
imp 19301 89
all 19302
imp 19303 89
imp 1660 19304
imp 1663 19305
all 19306
= 0 2894
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 2893 19312
imp 19313 89
= 0 1422
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
imp 1420 19319
imp 19320 89
= 0 1439
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
imp 1437 19326
imp 19327 89
imp 19328 89
imp 19321 19329
imp 19330 89
imp 19331 89
imp 19314 19332
imp 19333 89
imp 19334 89
imp 1724 19335
imp 19336 89
imp 19337 89
all 19338
imp 19339 89
= 0 1405
imp 19341 89
all 19342
imp 19343 89
imp 19344 89
imp 1403 19345
imp 19346 89
= 0 2914
imp 19348 89
all 19349
imp 19350 89
imp 19351 89
imp 2913 19352
imp 19353 89
= 0 2926
imp 19355 89
all 19356
imp 19357 89
imp 19358 89
imp 2925 19359
imp 19360 89
imp 19361 89
imp 19354 19362
imp 19363 89
imp 19364 89
imp 19347 19365
imp 19366 89
imp 19367 89
imp 1724 19368
imp 19369 89
imp 19370 89
all 19371
imp 19372 89
imp 19373 89
imp 19340 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 1663 19379
imp 1720 19380
all 19381
all 19382
imp 19383 89
imp 19307 19384
imp 19385 89
imp 19386 89
imp 1662 19387
imp 19388 89
imp 19271 19389
imp 3564 19390
all 19391
all 19392
all 19393
all 19394
spec 3571 0 3952
spec 19395 0 19396
mp 18533 19244 19397
intro 19398
mp 18128 3952 3952
intro 19400
intro 19401
mp 18130 3952 19402
intro 19403
dne 19404
mp 18128 19399 19405
intro 19406
mp 18071 3952 3952
intro 19408
intro 19409
mp 18130 3952 19410
intro 19411
dne 19412
mp 18071 19407 19413
intro 19414
mp 18131 19415 3952
mp 18304 3952 19416
intro 19417
gen 19418
mp 18133 3952 19419
intro 19420
dne 19421
mp 18274 3952 19422
intro 19423
gen 19424
mp 18136 18244 19425
intro 19426
dne 19427
gen 19428
mp 3605 18047 19429
intro 19430
= 562 127
imp 19432 89
all 19433
imp 19434 89
spec 181 112 3952
= 2 127
imp 19437 89
all 19438
imp 19439 89
= 1019 0
imp 19441 89
all 19442
imp 19443 89
imp 97 5267
imp 19444 19445
all 6458
spec 125 222 3952
spec 19447 0 19448
spec 19446 112 19449
mp 3564 19450 3952
spec 97 112 3952
mp 19440 19451 19452
mp 19435 19436 19453
intro 19454
dne 19455
intro 19456
intro 19457
gen 19458
gen 19459
gen 19460
gen 19461
gen 19462
gen 19463
mp 3572 19431 19464
intro 19465
imp 6212 89
imp 4262 8546
imp 19468 89
imp 19469 89
imp 3221 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 19478 89
all 19479
imp 19480 89
imp 19481 89
imp 4852 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
imp 3520 6802
imp 19488 89
imp 19489 89
imp 4914 19490
imp 19491 89
imp 19492 89
imp 3221 19493
imp 19494 89
imp 19495 89
all 19496
imp 19497 89
imp 19498 89
all 19499
imp 19500 89
imp 19501 89
all 19502
imp 19503 89
imp 19504 89
imp 5032 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
= 4159 10409
imp 19511 89
all 19512
imp 19513 89
+ 10414 2962
= 364 19515
imp 19516 89
all 19517
imp 19518 89
imp 19519 89
imp 19514 19520
imp 19521 89
= 1726 10424
imp 19523 89
all 19524
imp 19525 89
+ 10429 519
= 364 19527
imp 19528 89
all 19529
imp 19530 89
imp 19531 89
imp 19526 19532
imp 19533 89
= 169 10439
imp 19535 89
all 19536
imp 19537 89
+ 10444 17
= 364 19539
imp 19540 89
all 19541
imp 19542 89
imp 19543 89
imp 19538 19544
imp 19545 89
imp 19546 89
imp 19534 19547
imp 19548 89
imp 19549 89
imp 19522 19550
imp 19551 89
imp 19552 89
imp 423 19553
imp 19554 89
imp 19555 89
all 19556
imp 19557 89
= 3749 10409
imp 19559 89
all 19560
imp 19561 89
+ 10414 690
= 364 19563
imp 19564 89
all 19565
imp 19566 89
imp 19567 89
imp 19562 19568
imp 19569 89
= 169 10424
imp 19571 89
all 19572
imp 19573 89
+ 10429 17
= 364 19575
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
imp 19574 19580
imp 19581 89
= 1265 10439
imp 19583 89
all 19584
imp 19585 89
+ 10444 512
= 364 19587
imp 19588 89
all 19589
imp 19590 89
imp 19591 89
imp 19586 19592
imp 19593 89
imp 19594 89
imp 19582 19595
imp 19596 89
imp 19597 89
imp 19570 19598
imp 19599 89
imp 19600 89
imp 423 19601
imp 19602 89
imp 19603 89
all 19604
imp 19605 89
imp 19606 89
imp 19558 19607
imp 19608 89
imp 19609 89
all 19610
= 561 561
= 563 563
= 1264 1264
= 563 193
= 4223 10005
imp 19616 89
all 19617
imp 19618 89
+ 10010 4221
= 512 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
imp 19619 19625
imp 19626 89
imp 19627 10052
imp 19628 89
imp 19629 89
imp 6477 19630
imp 19631 89
imp 19632 89
all 19633
imp 19634 89
= 4250 10005
imp 19636 89
all 19637
imp 19638 89
+ 10010 739
= 512 19640
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
imp 19639 19645
imp 19646 89
= 1726 10035
imp 19648 89
all 19649
imp 19650 89
+ 10040 519
= 512 19652
imp 19653 89
all 19654
imp 19655 89
imp 19656 89
imp 19651 19657
imp 19658 89
imp 19659 89
imp 10084 19660
imp 19661 89
imp 19662 89
imp 19647 19663
imp 19664 89
imp 19665 89
imp 6477 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19671 89
imp 19635 19672
imp 19673 89
imp 19674 89
all 19675
imp 19676 89
imp 19615 19677
imp 19614 19678
= 1725 6
= 1264 193
= 4875 10478
imp 19682 89
all 19683
imp 19684 89
+ 10483 4873
= 519 19686
imp 19687 89
all 19688
imp 19689 89
imp 19690 89
imp 19685 19691
imp 19692 89
imp 19693 10525
imp 19694 89
imp 19695 89
imp 1395 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
= 3749 10508
imp 19702 89
all 19703
imp 19704 89
+ 10513 690
= 519 19706
imp 19707 89
all 19708
imp 19709 89
imp 19710 89
imp 19705 19711
imp 19712 89
imp 19713 89
imp 10557 19714
imp 19715 89
imp 19716 89
imp 10545 19717
imp 19718 89
imp 19719 89
imp 1395 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 19725 89
imp 19701 19726
imp 19727 89
imp 19728 89
all 19729
imp 19730 89
imp 19681 19731
imp 19680 19732
all 19733
= 563 0
imp 10437 19595
imp 19736 89
imp 19737 89
imp 10422 19738
imp 19739 89
imp 19740 89
imp 423 19741
imp 19742 89
imp 19743 89
all 19744
imp 19745 89
imp 19735 19746
imp 19681 19747
all 19748
all 19734
imp 19750 89
imp 19749 19751
= 112 3573
imp 19735 19753
imp 19752 89
imp 19755 89
imp 19754 19756
= 7 6
imp 19758 89
all 19759
imp 19760 89
= 169 168
imp 19762 89
all 19763
imp 19764 89
* 849 17
s 19766
* 19767 112
s 19768
= 3455 19769
imp 19770 89
all 19771
imp 19772 89
* 1 19769
+ 19774 1725
= 127 19775
imp 19776 89
all 19777
imp 19778 89
imp 19779 89
imp 19773 19780
imp 19781 89
+ 19766 51
s 19783
* 19784 112
s 19785
= 3412 19786
imp 19787 89
all 19788
imp 19789 89
* 1 19786
+ 19791 1264
= 127 19792
imp 19793 89
all 19794
imp 19795 89
imp 19796 89
imp 19790 19797
imp 19798 89
+ 19766 848
s 19800
* 19801 112
s 19802
= 7 19803
imp 19804 89
all 19805
imp 19806 89
* 1 19803
+ 19808 5
= 127 19809
imp 19810 89
all 19811
imp 19812 89
imp 19813 89
imp 19807 19814
imp 19815 89
imp 19816 89
imp 19799 19817
imp 19818 89
imp 19819 89
imp 19782 19820
imp 19821 89
= 1 3324
imp 16745 19823
imp 6477 10722
imp 19825 89
imp 19826 89
all 19827
imp 19828 89
imp 16745 19829
imp 16748 19830
all 19831
= 5038 1460
imp 19833 89
all 19834
imp 19835 89
+ 1465 5036
= 690 19837
imp 19838 89
all 19839
imp 19840 89
imp 19841 89
imp 19836 19842
imp 19843 89
imp 19844 1507
imp 19845 89
imp 19846 89
imp 1667 19847
imp 19848 89
imp 19849 89
all 19850
imp 19851 89
imp 1667 10790
imp 19853 89
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
imp 19852 19858
imp 19859 89
imp 19860 89
all 19861
imp 19862 89
imp 16748 19863
imp 16781 19864
all 19865
all 19866
imp 19867 89
imp 19832 19868
imp 19869 89
imp 19870 89
imp 19824 19871
imp 19872 89
imp 19822 19873
imp 19765 19874
= 4159 13524
imp 19876 89
all 19877
imp 19878 89
+ 13529 2962
= 364 19880
imp 19881 89
all 19882
imp 19883 89
imp 19884 89
imp 19879 19885
imp 19886 89
= 169 13541
imp 19888 89
all 19889
imp 19890 89
+ 13546 17
= 364 19892
imp 19893 89
all 19894
imp 19895 89
imp 19896 89
imp 19891 19897
imp 19898 89
= 7 13558
imp 19900 89
all 19901
imp 19902 89
+ 13563 5
= 364 19904
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
imp 19903 19909
imp 19910 89
imp 19911 89
imp 19899 19912
imp 19913 89
imp 19914 89
imp 19887 19915
imp 19916 89
imp 16952 1661
imp 1395 10933
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
imp 1660 19923
imp 16955 19924
all 19925
= 7 519
imp 19927 89
all 19928
imp 19929 89
= 6515 1591
imp 19931 89
all 19932
imp 19933 89
+ 1596 5451
= 739 19935
imp 19936 89
all 19937
imp 19938 89
imp 19939 89
imp 19934 19940
imp 19941 89
imp 19942 1638
imp 19943 89
imp 19944 89
imp 19930 19945
imp 19946 89
imp 19947 89
all 19948
imp 19949 89
imp 19930 10996
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
imp 19950 19956
imp 19957 89
imp 19958 89
all 19959
imp 19960 89
imp 1663 19961
imp 16968 19962
all 19963
all 19964
imp 19965 89
imp 19926 19966
imp 19967 89
imp 19968 89
imp 19918 19969
imp 19970 89
imp 19917 19971
imp 13581 19972
all 19973
imp 13609 3565
all 19975
all 19976
spec 3220 1 3952
spec 19977 563 19978
spec 19974 561 19979
spec 19875 112 19980
spec 92 193 3952
mp 19761 19981 19982
mp 3441 19983 3952
mp 19755 3952 3952
intro 19985
intro 19986
mp 19757 19984 19987
intro 19988
dne 19989
mp 19750 3952 3952
intro 19991
intro 19992
mp 19752 19990 19993
intro 19994
dne 19995
spec 19734 364 19996
spec 19679 127 19997
refl 563
law 19999
mp 19613 19998 20000
refl 561
law 20002
mp 19612 20001 20003
imp 3520 6832
imp 20005 89
imp 20006 89
imp 5399 20007
imp 20008 89
imp 20009 89
imp 3221 20010
imp 20011 89
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
all 20016
imp 20017 89
imp 20018 89
all 20019
imp 20020 89
imp 20021 89
imp 8594 20022
imp 20023 89
imp 20024 89
all 20025
imp 20026 89
spec 20025 1 3952
= 169 561
imp 20029 89
all 20030
imp 20031 89
* 19767 364
s 20033
= 4223 20034
imp 20035 89
all 20036
imp 20037 89
* 1 20034
+ 20039 4221
= 512 20040
imp 20041 89
all 20042
imp 20043 89
imp 20044 89
imp 20038 20045
imp 20046 89
* 19784 364
s 20048
= 3749 20049
imp 20050 89
all 20051
imp 20052 89
* 1 20049
+ 20054 690
= 512 20055
imp 20056 89
all 20057
imp 20058 89
imp 20059 89
imp 20053 20060
imp 20061 89
* 19801 364
s 20063
= 7 20064
imp 20065 89
all 20066
imp 20067 89
* 1 20064
+ 20069 5
= 512 20070
imp 20071 89
all 20072
imp 20073 89
imp 20074 89
imp 20068 20075
imp 20076 89
imp 20077 89
imp 20062 20078
imp 20079 89
imp 20080 89
imp 20047 20081
imp 20082 89
imp 6527 5493
imp 20084 89
imp 20085 89
imp 3221 20086
imp 20087 89
imp 20088 89
all 20089
imp 20090 89
imp 20091 89
all 20092
imp 20093 89
imp 20094 89
all 20095
imp 20096 89
imp 20083 20097
imp 20032 20098
imp 2971 20099
= 665 563
imp 20101 89
all 20102
imp 20103 89
* 13522 512
s 20105
= 4875 20106
imp 20107 89
all 20108
imp 20109 89
* 1 20106
+ 20111 4873
= 519 20112
imp 20113 89
all 20114
imp 20115 89
imp 20116 89
imp 20110 20117
imp 20118 89
* 13539 512
s 20120
= 169 20121
imp 20122 89
all 20123
imp 20124 89
* 1 20121
+ 20126 17
= 519 20127
imp 20128 89
all 20129
imp 20130 89
imp 20131 89
imp 20125 20132
imp 20133 89
* 13556 512
s 20135
= 7 20136
imp 20137 89
all 20138
imp 20139 89
* 1 20136
+ 20141 5
= 519 20142
imp 20143 89
all 20144
imp 20145 89
imp 20146 89
imp 20140 20147
imp 20148 89
imp 20149 89
imp 20134 20150
imp 20151 89
imp 20152 89
imp 20119 20153
imp 20154 89
imp 6578 3270
imp 20156 89
imp 20157 89
imp 3221 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 20163 89
all 20164
imp 20165 89
imp 20166 89
all 20167
imp 20168 89
imp 20155 20169
imp 20104 20170
imp 17039 20171
all 20172
= 562 1264
imp 20174 89
all 20175
imp 20176 89
imp 2718 3284
imp 20177 20178
imp 14776 20179
all 20180
all 20181
imp 935 3284
imp 13949 20183
imp 14788 20184
all 20185
all 20186
all 20187
imp 2987 11805
all 20189
all 20190
all 20191
all 20192
imp 1179 3284
imp 878 20194
imp 20193 20195
all 20196
all 20197
all 20198
all 20199
= 2528 2995
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
imp 2993 20205
imp 20206 89
= 2528 3010
imp 20208 89
all 20209
imp 20210 89
imp 20211 89
imp 3008 20212
imp 20213 89
= 2528 3025
imp 20215 89
all 20216
imp 20217 89
imp 20218 89
imp 3023 20219
imp 20220 89
imp 20221 89
imp 20214 20222
imp 20223 89
imp 20224 89
imp 20207 20225
imp 20226 89
= 9712 3043
imp 20228 89
all 20229
imp 20230 89
imp 20231 89
imp 3042 20232
imp 20233 89
= 9712 3055
imp 20235 89
all 20236
imp 20237 89
imp 20238 89
imp 3054 20239
imp 20240 89
= 9712 3067
imp 20242 89
all 20243
imp 20244 89
imp 20245 89
imp 3066 20246
imp 20247 89
imp 20248 89
imp 20241 20249
imp 20250 89
imp 20251 89
imp 20234 20252
imp 20253 89
imp 20254 89
imp 1667 20255
imp 20256 89
imp 20257 89
all 20258
imp 20259 89
imp 1660 20260
imp 1663 20261
all 20262
= 10473 3097
imp 20264 89
all 20265
imp 20266 89
imp 20267 89
imp 3095 20268
imp 20269 89
= 10473 3112
imp 20271 89
all 20272
imp 20273 89
imp 20274 89
imp 3110 20275
imp 20276 89
= 10473 3127
imp 20278 89
all 20279
imp 20280 89
imp 20281 89
imp 3125 20282
imp 20283 89
imp 20284 89
imp 20277 20285
imp 20286 89
imp 20287 89
imp 20270 20288
imp 20289 89
imp 20290 89
imp 1724 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
= 10473 3151
imp 20297 89
all 20298
imp 20299 89
imp 20300 89
imp 3150 20301
imp 20302 89
= 10473 3163
imp 20304 89
all 20305
imp 20306 89
imp 20307 89
imp 3162 20308
imp 20309 89
= 10473 3175
imp 20311 89
all 20312
imp 20313 89
imp 20314 89
imp 3174 20315
imp 20316 89
imp 20317 89
imp 20310 20318
imp 20319 89
imp 20320 89
imp 20303 20321
imp 20322 89
imp 20323 89
imp 1724 20324
imp 20325 89
imp 20326 89
all 20327
imp 20328 89
imp 20329 89
imp 20296 20330
imp 20331 89
imp 20332 89
all 20333
imp 20334 89
imp 1663 20335
imp 1720 20336
all 20337
all 20338
imp 20339 89
imp 20263 20340
imp 20341 89
imp 20342 89
imp 1662 20343
imp 20344 89
imp 20227 20345
imp 2987 20346
all 20347
all 20348
all 20349
all 20350
= 861 943
imp 20352 89
all 20353
imp 20354 89
imp 20355 89
imp 941 20356
imp 20357 89
= 861 958
imp 20359 89
all 20360
imp 20361 89
imp 20362 89
imp 956 20363
imp 20364 89
= 861 973
imp 20366 89
all 20367
imp 20368 89
imp 20369 89
imp 971 20370
imp 20371 89
imp 20372 89
imp 20365 20373
imp 20374 89
imp 20375 89
imp 20358 20376
imp 20377 89
imp 20378 3284
imp 878 20379
imp 20351 20380
all 20381
all 20382
all 20383
all 20384
all 20385
spec 3293 127 3952
spec 20386 112 20387
spec 20200 168 20388
spec 20188 1 20389
spec 20182 1725 20390
spec 20173 512 20391
spec 20100 5 20392
mp 14771 20393 3952
= 113 222
imp 20395 89
all 20396
imp 20397 89
= 169 127
imp 20399 89
all 20400
imp 20401 89
imp 635 186
imp 20402 20403
spec 5107 17 5109
spec 20404 168 20405
mp 423 20406 3952
spec 102 17 3952
mp 20398 20407 20408
mp 226 20394 20409
mp 19552 20410 3952
intro 20411
mp 19552 3952 3952
intro 20413
intro 20414
mp 19554 3952 20415
intro 20416
dne 20417
mp 19552 20412 20418
intro 20419
mp 423 3952 3952
intro 20421
intro 20422
mp 19554 3952 20423
intro 20424
dne 20425
mp 423 20420 20426
intro 20427
mp 19555 20428 3952
mp 8580 3952 20429
intro 20430
gen 20431
mp 19557 3952 20432
intro 20433
dne 20434
mp 5032 3952 20435
imp 3251 6832
imp 20437 89
imp 20438 89
imp 5399 20439
imp 20440 89
imp 20441 89
imp 3221 20442
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
imp 20447 89
all 20448
imp 20449 89
imp 20450 89
all 20451
imp 20452 89
= 4250 20034
imp 20454 89
all 20455
imp 20456 89
+ 20039 739
= 512 20458
imp 20459 89
all 20460
imp 20461 89
imp 20462 89
imp 20457 20463
imp 20464 89
= 665 20049
imp 20466 89
all 20467
imp 20468 89
+ 20054 112
= 512 20470
imp 20471 89
all 20472
imp 20473 89
imp 20474 89
imp 20469 20475
imp 20476 89
imp 20477 20078
imp 20478 89
imp 20479 89
imp 20465 20480
imp 20481 89
imp 20482 8535
imp 20032 20483
imp 2971 20484
= 4902 20106
imp 20486 89
all 20487
imp 20488 89
+ 20111 798
= 519 20490
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
imp 20489 20495
imp 20496 89
imp 20497 20153
imp 20498 89
imp 6909 3270
imp 20500 89
imp 20501 89
imp 3221 20502
imp 20503 89
imp 20504 89
all 20505
imp 20506 89
imp 20507 89
all 20508
imp 20509 89
imp 20510 89
all 20511
imp 20512 89
imp 20499 20513
imp 20104 20514
imp 17039 20515
all 20516
spec 20182 519 20390
spec 20517 5 20518
spec 20485 364 20519
mp 14771 20520 3952
mp 226 20521 20409
mp 19600 20522 3952
intro 20523
mp 19600 3952 3952
intro 20525
intro 20526
mp 19602 3952 20527
intro 20528
dne 20529
mp 19600 20524 20530
intro 20531
mp 19602 3952 20423
intro 20533
dne 20534
mp 423 20532 20535
intro 20536
mp 19603 20537 3952
mp 20453 3952 20538
intro 20539
gen 20540
mp 19605 3952 20541
intro 20542
dne 20543
mp 19504 20436 20544
intro 20545
mp 19507 20028 20546
intro 20547
intro 20548
mp 19606 3952 3952
intro 20550
intro 20551
mp 19608 3952 20552
intro 20553
dne 20554
mp 19606 20549 20555
intro 20556
mp 19558 3952 3952
intro 20558
intro 20559
mp 19608 3952 20560
intro 20561
dne 20562
mp 19558 20557 20563
intro 20564
mp 19609 20565 3952
mp 20027 3952 20566
intro 20567
gen 20568
mp 19611 20004 20569
intro 20570
dne 20571
intro 20572
mp 3441 3952 3952
intro 20574
intro 20575
mp 3443 3952 20576
intro 20577
dne 20578
mp 3441 20573 20579
intro 20580
mp 3443 3952 16281
intro 20582
dne 20583
mp 3221 20581 20584
intro 20585
mp 3444 20586 3952
mp 19510 3952 20587
intro 20588
gen 20589
mp 3446 3952 20590
intro 20591
dne 20592
mp 19487 3952 20593
intro 20594
gen 20595
mp 3449 3952 20596
intro 20597
dne 20598
mp 19467 3952 20599
intro 20600
gen 20601
mp 3452 3952 20602
intro 20603
dne 20604
intro 20605
gen 20606
gen 20607
gen 20608
mp 3560 19466 20609
intro 20610
imp 3221 16739
imp 20612 89
imp 20613 89
all 20614
imp 20615 89
imp 20616 89
all 20617
imp 20618 89
imp 20619 89
all 20620
imp 20621 89
= 1265 9842
imp 20623 89
all 20624
imp 20625 89
+ 9847 512
= 127 20627
imp 20628 89
all 20629
imp 20630 89
imp 20631 89
imp 20626 20632
imp 20633 89
= 1019 9872
imp 20635 89
all 20636
imp 20637 89
+ 9877 364
= 127 20639
imp 20640 89
all 20641
imp 20642 89
imp 20643 89
imp 20638 20644
imp 20645 89
imp 20646 89
imp 9980 20647
imp 20648 89
imp 20649 89
imp 20634 20650
imp 20651 89
imp 20652 89
imp 379 20653
imp 20654 89
imp 20655 89
all 20656
imp 16749 19746
imp 19615 20658
all 20659
= 1264 6
= 4223 10478
imp 20662 89
all 20663
imp 20664 89
+ 10483 4221
= 519 20666
imp 20667 89
all 20668
imp 20669 89
imp 20670 89
imp 20665 20671
imp 20672 89
imp 20673 10525
imp 20674 89
imp 20675 89
imp 1395 20676
imp 20677 89
imp 20678 89
all 20679
imp 20680 89
imp 20681 19726
imp 20682 89
imp 20683 89
all 20684
imp 20685 89
imp 16782 20686
imp 20661 20687
all 20688
all 20689
imp 20690 89
imp 20660 20691
= 561 0
= 112 51
imp 20693 20694
imp 20692 89
imp 20696 89
imp 20695 20697
= 3412 19769
imp 20699 89
all 20700
imp 20701 89
+ 19774 1264
= 127 20703
imp 20704 89
all 20705
imp 20706 89
imp 20707 89
imp 20702 20708
imp 20709 89
= 216 19786
imp 20711 89
all 20712
imp 20713 89
+ 19791 0
= 127 20715
imp 20716 89
all 20717
imp 20718 89
imp 20719 89
imp 20714 20720
imp 20721 89
imp 20722 19817
imp 20723 89
imp 20724 89
imp 20710 20725
imp 20726 89
imp 19735 16953
imp 16749 19829
imp 19681 20729
all 20730
= 4875 1460
imp 20732 89
all 20733
imp 20734 89
+ 1465 4873
= 690 20736
imp 20737 89
all 20738
imp 20739 89
imp 20740 89
imp 20735 20741
imp 20742 89
imp 20743 1507
imp 20744 89
imp 20745 89
imp 1667 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 19858
imp 20752 89
imp 20753 89
all 20754
imp 20755 89
imp 16782 20756
imp 19680 20757
all 20758
all 20759
imp 20760 89
imp 20731 20761
imp 20762 89
imp 20763 89
imp 20728 20764
imp 20765 89
imp 20727 20766
imp 19765 20767
= 3455 13524
imp 20769 89
all 20770
imp 20771 89
+ 13529 1725
= 364 20773
imp 20774 89
all 20775
imp 20776 89
imp 20777 89
imp 20772 20778
imp 20779 89
imp 20780 19915
imp 20781 89
imp 16745 1661
imp 16748 19924
all 20784
= 5038 1591
imp 20786 89
all 20787
imp 20788 89
+ 1596 5036
= 739 20790
imp 20791 89
all 20792
imp 20793 89
imp 20794 89
imp 20789 20795
imp 20796 89
imp 20797 1638
imp 20798 89
imp 20799 89
imp 19930 20800
imp 20801 89
imp 20802 89
all 20803
imp 20804 89
imp 20805 19956
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
imp 1663 20810
imp 16781 20811
all 20812
all 20813
imp 20814 89
imp 20785 20815
imp 20816 89
imp 20817 89
imp 20783 20818
imp 20819 89
imp 20782 20820
imp 13581 20821
all 20822
spec 19977 561 19978
spec 20823 0 20824
spec 20768 112 20825
mp 19761 20826 19982
mp 3354 20827 3952
mp 20696 3952 3952
intro 20829
intro 20830
mp 20698 20828 20831
intro 20832
dne 20833
mp 20660 3952 3952
intro 20835
intro 20836
mp 20692 20834 20837
intro 20838
dne 20839
spec 20659 127 20840
mp 19612 20841 20003
refl 0
law 20843
mp 16749 20842 20844
imp 3390 6802
imp 20846 89
imp 20847 89
imp 4262 20848
imp 20849 89
imp 20850 89
imp 3221 20851
imp 20852 89
imp 20853 89
all 20854
imp 20855 89
imp 20856 89
all 20857
imp 20858 89
imp 20859 89
all 20860
imp 20861 89
= 7 168
imp 20863 89
all 20864
imp 20865 89
imp 20177 2753
all 20867
all 20868
all 20869
all 20870
* 19767 127
s 20872
= 1726 20873
imp 20874 89
all 20875
imp 20876 89
* 1 20873
+ 20878 519
= 364 20879
imp 20880 89
all 20881
imp 20882 89
imp 20883 89
imp 20877 20884
imp 20885 89
* 19784 127
s 20887
= 1680 20888
imp 20889 89
all 20890
imp 20891 89
* 1 20888
+ 20893 51
= 364 20894
imp 20895 89
all 20896
imp 20897 89
imp 20898 89
imp 20892 20899
imp 20900 89
* 19801 127
s 20902
= 7 20903
imp 20904 89
all 20905
imp 20906 89
* 1 20903
+ 20908 5
= 364 20909
imp 20910 89
all 20911
imp 20912 89
imp 20913 89
imp 20907 20914
imp 20915 89
imp 20916 89
imp 20901 20917
imp 20918 89
imp 20919 89
imp 20886 20920
imp 20921 89
imp 4914 3393
imp 20923 89
imp 20924 89
imp 3221 20925
imp 20926 89
imp 20927 89
all 20928
imp 20929 89
imp 20930 89
all 20931
imp 20932 89
imp 20933 89
all 20934
imp 20935 89
imp 20922 20936
imp 586 20937
imp 14771 20938
* 13522 364
s 20940
= 3749 20941
imp 20942 89
all 20943
imp 20944 89
* 1 20941
+ 20946 690
= 512 20947
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
imp 20945 20952
imp 20953 89
* 13539 364
s 20955
= 169 20956
imp 20957 89
all 20958
imp 20959 89
* 1 20956
+ 20961 17
= 512 20962
imp 20963 89
all 20964
imp 20965 89
imp 20966 89
imp 20960 20967
imp 20968 89
* 13556 364
s 20970
= 7 20971
imp 20972 89
all 20973
imp 20974 89
* 1 20971
+ 20976 5
= 512 20977
imp 20978 89
all 20979
imp 20980 89
imp 20981 89
imp 20975 20982
imp 20983 89
imp 20984 89
imp 20969 20985
imp 20986 89
imp 20987 89
imp 20954 20988
imp 20989 89
imp 5399 3270
imp 20991 89
imp 20992 89
imp 3221 20993
imp 20994 89
imp 20995 89
all 20996
imp 20997 89
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
imp 20990 21004
imp 5197 21005
imp 2971 21006
all 21007
imp 567 3285
imp 17039 21009
all 21010
all 21011
all 20182
imp 2987 11268
all 21014
all 21015
all 21016
all 21017
imp 878 20183
imp 21018 21019
all 21020
all 21021
all 21022
all 21023
= 2050 2995
imp 21025 89
all 21026
imp 21027 89
imp 21028 89
imp 2993 21029
imp 21030 89
= 2050 3010
imp 21032 89
all 21033
imp 21034 89
imp 21035 89
imp 3008 21036
imp 21037 89
= 2050 3025
imp 21039 89
all 21040
imp 21041 89
imp 21042 89
imp 3023 21043
imp 21044 89
imp 21045 89
imp 21038 21046
imp 21047 89
imp 21048 89
imp 21031 21049
imp 21050 89
= 2535 3043
imp 21052 89
all 21053
imp 21054 89
imp 21055 89
imp 3042 21056
imp 21057 89
= 2535 3055
imp 21059 89
all 21060
imp 21061 89
imp 21062 89
imp 3054 21063
imp 21064 89
= 2535 3067
imp 21066 89
all 21067
imp 21068 89
imp 21069 89
imp 3066 21070
imp 21071 89
imp 21072 89
imp 21065 21073
imp 21074 89
imp 21075 89
imp 21058 21076
imp 21077 89
imp 21078 89
imp 1667 21079
imp 21080 89
imp 21081 89
all 21082
imp 21083 89
imp 1660 21084
imp 1663 21085
all 21086
= 10000 3097
imp 21088 89
all 21089
imp 21090 89
imp 21091 89
imp 3095 21092
imp 21093 89
= 10000 3112
imp 21095 89
all 21096
imp 21097 89
imp 21098 89
imp 3110 21099
imp 21100 89
= 10000 3127
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
imp 3125 21106
imp 21107 89
imp 21108 89
imp 21101 21109
imp 21110 89
imp 21111 89
imp 21094 21112
imp 21113 89
imp 21114 89
imp 1724 21115
imp 21116 89
imp 21117 89
all 21118
imp 21119 89
= 10000 3151
imp 21121 89
all 21122
imp 21123 89
imp 21124 89
imp 3150 21125
imp 21126 89
= 10000 3163
imp 21128 89
all 21129
imp 21130 89
imp 21131 89
imp 3162 21132
imp 21133 89
= 10000 3175
imp 21135 89
all 21136
imp 21137 89
imp 21138 89
imp 3174 21139
imp 21140 89
imp 21141 89
imp 21134 21142
imp 21143 89
imp 21144 89
imp 21127 21145
imp 21146 89
imp 21147 89
imp 1724 21148
imp 21149 89
imp 21150 89
all 21151
imp 21152 89
imp 21153 89
imp 21120 21154
imp 21155 89
imp 21156 89
all 21157
imp 21158 89
imp 1663 21159
imp 1720 21160
all 21161
all 21162
imp 21163 89
imp 21087 21164
imp 21165 89
imp 21166 89
imp 1662 21167
imp 21168 89
imp 21051 21169
imp 2987 21170
all 21171
all 21172
all 21173
all 21174
= 798 943
imp 21176 89
all 21177
imp 21178 89
imp 21179 89
imp 941 21180
imp 21181 89
= 798 958
imp 21183 89
all 21184
imp 21185 89
imp 21186 89
imp 956 21187
imp 21188 89
= 798 973
imp 21190 89
all 21191
imp 21192 89
imp 21193 89
imp 971 21194
imp 21195 89
imp 21196 89
imp 21189 21197
imp 21198 89
imp 21199 89
imp 21182 21200
imp 21201 89
imp 21202 3284
imp 878 21203
imp 21175 21204
all 21205
all 21206
all 21207
all 21208
all 21209
spec 3293 112 3952
spec 21210 17 21211
spec 21024 6 21212
spec 21013 1 21213
spec 21012 364 21214
spec 21008 51 21215
spec 20939 127 21216
mp 20871 21217 3952
imp 121 186
imp 756 21219
spec 5107 5 5109
spec 21220 6 21221
mp 379 21222 3952
spec 102 5 3952
mp 5523 21223 21224
mp 20866 21218 21225
mp 20652 21226 3952
intro 21227
mp 20652 3952 3952
intro 21229
intro 21230
mp 20654 3952 21231
intro 21232
dne 21233
mp 20652 21228 21234
intro 21235
mp 379 3952 3952
intro 21237
intro 21238
mp 20654 3952 21239
intro 21240
dne 21241
mp 379 21236 21242
intro 21243
mp 20655 21244 3952
mp 20862 3952 21245
intro 21246
gen 21247
mp 20657 20845 21248
intro 21249
dne 21250
intro 21251
mp 3354 3952 3952
intro 21253
intro 21254
mp 3356 3952 21255
intro 21256
dne 21257
mp 3354 21252 21258
intro 21259
mp 3356 3952 16281
intro 21261
dne 21262
mp 3221 21260 21263
intro 21264
mp 3357 21265 3952
mp 20622 3952 21266
intro 21267
gen 21268
mp 3359 3952 21269
intro 21270
dne 21271
mp 6068 3952 21272
intro 21273
gen 21274
mp 3362 3952 21275
intro 21276
dne 21277
mp 6051 3952 21278
intro 21279
gen 21280
mp 3365 3952 21281
intro 21282
dne 21283
intro 21284
gen 21285
gen 21286
mp 3410 20611 21287
intro 21288
= 5 168
= 17 222
= 112 561
imp 16749 21292
= 364 0
imp 21294 19746
imp 16782 21295
all 21296
= 512 193
imp 1395 18760
imp 21299 89
imp 21300 89
all 21301
imp 21302 89
imp 21303 19726
imp 21304 89
imp 21305 89
all 21306
imp 21307 89
imp 21298 21308
imp 18568 21309
all 21310
all 21311
imp 21312 89
imp 21297 21313
imp 21314 89
imp 21315 89
imp 21293 21316
= 216 19769
imp 21318 89
all 21319
imp 21320 89
+ 19774 0
= 127 21322
imp 21323 89
all 21324
imp 21325 89
imp 21326 89
imp 21321 21327
imp 21328 89
= 1265 19786
imp 21330 89
all 21331
imp 21332 89
+ 19791 512
= 127 21334
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
imp 21333 21339
imp 21340 89
imp 21341 19817
imp 21342 89
imp 21343 89
imp 21329 21344
imp 21345 89
= 1 563
imp 16749 21347
= 512 0
imp 21349 19829
imp 16782 21350
all 21351
= 519 193
imp 1667 18874
imp 21354 89
imp 21355 89
all 21356
imp 21357 89
imp 21358 19858
imp 21359 89
imp 21360 89
all 21361
imp 21362 89
imp 21353 21363
imp 18568 21364
all 21365
all 21366
imp 21367 89
imp 21352 21368
imp 21369 89
imp 21370 89
imp 21348 21371
imp 21372 89
imp 21346 21373
imp 19765 21374
= 216 13524
imp 21376 89
all 21377
imp 21378 89
+ 13529 0
= 364 21380
imp 21381 89
all 21382
imp 21383 89
imp 21384 89
imp 21379 21385
imp 21386 89
imp 21387 19915
imp 21388 89
imp 16782 19924
all 21390
= 216 1591
imp 21392 89
all 21393
imp 21394 89
+ 1596 0
= 739 21396
imp 21397 89
all 21398
imp 21399 89
imp 21400 89
imp 21395 21401
imp 21402 89
imp 21403 1638
imp 21404 89
imp 21405 89
imp 19930 21406
imp 21407 89
imp 21408 89
all 21409
imp 21410 89
imp 21411 19956
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
imp 1663 21416
imp 18568 21417
all 21418
all 21419
imp 21420 89
imp 21391 21421
imp 21422 89
imp 21423 89
imp 18851 21424
imp 21425 89
imp 21389 21426
imp 13581 21427
all 21428
spec 19977 0 19978
spec 21429 127 21430
spec 21375 112 21431
mp 19761 21432 19982
mp 3308 21433 3952
mp 21293 3952 3952
intro 21435
intro 21436
mp 21317 21434 21437
intro 21438
dne 21439
mp 16749 21440 20844
intro 21441
mp 3308 3952 3952
intro 21443
intro 21444
mp 3310 3952 21445
intro 21446
dne 21447
mp 3308 21442 21448
intro 21449
mp 3310 3952 16281
intro 21451
dne 21452
mp 3221 21450 21453
intro 21454
mp 3311 21455 3952
mp 21292 3952 21456
intro 21457
gen 21458
mp 3313 3952 21459
intro 21460
dne 21461
mp 21291 3952 21462
intro 21463
gen 21464
mp 3316 3952 21465
intro 21466
dne 21467
mp 21290 3952 21468
intro 21469
gen 21470
mp 3319 3952 21471
intro 21472
dne 21473
intro 21474
gen 21475
gen 21476
mp 3323 21289 21477
intro 21478
= 1733 943
imp 21480 89
all 21481
imp 21482 89
imp 21483 89
imp 941 21484
imp 21485 89
= 1733 958
imp 21487 89
all 21488
imp 21489 89
imp 21490 89
imp 956 21491
imp 21492 89
= 1733 973
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
imp 971 21498
imp 21499 89
imp 21500 89
imp 21493 21501
imp 21502 89
imp 21503 89
imp 21486 21504
imp 21505 89
= 2528 1853
imp 21507 89
all 21508
imp 21509 89
imp 21510 89
imp 1852 21511
imp 21512 89
= 2528 1865
imp 21514 89
all 21515
imp 21516 89
imp 21517 89
imp 1864 21518
imp 21519 89
= 2528 1877
imp 21521 89
all 21522
imp 21523 89
imp 21524 89
imp 1876 21525
imp 21526 89
imp 21527 89
imp 21520 21528
imp 21529 89
imp 21530 89
imp 21513 21531
imp 21532 89
imp 21533 89
imp 1667 21534
imp 21535 89
imp 21536 89
all 21537
imp 21538 89
imp 1660 21539
imp 1663 21540
all 21541
= 9712 1904
imp 21543 89
all 21544
imp 21545 89
imp 21546 89
imp 1903 21547
imp 21548 89
= 9712 1550
imp 21550 89
all 21551
imp 21552 89
imp 21553 89
imp 1548 21554
imp 21555 89
= 9712 1565
imp 21557 89
all 21558
imp 21559 89
imp 21560 89
imp 1563 21561
imp 21562 89
imp 21563 89
imp 21556 21564
imp 21565 89
imp 21566 89
imp 21549 21567
imp 21568 89
imp 21569 89
imp 1724 21570
imp 21571 89
imp 21572 89
all 21573
imp 21574 89
= 9712 1535
imp 21576 89
all 21577
imp 21578 89
imp 21579 89
imp 1533 21580
imp 21581 89
= 9712 1924
imp 21583 89
all 21584
imp 21585 89
imp 21586 89
imp 1923 21587
imp 21588 89
= 9712 1936
imp 21590 89
all 21591
imp 21592 89
imp 21593 89
imp 1935 21594
imp 21595 89
imp 21596 89
imp 21589 21597
imp 21598 89
imp 21599 89
imp 21582 21600
imp 21601 89
imp 21602 89
imp 1724 21603
imp 21604 89
imp 21605 89
all 21606
imp 21607 89
imp 21608 89
imp 21575 21609
imp 21610 89
imp 21611 89
all 21612
imp 21613 89
imp 1663 21614
imp 1720 21615
all 21616
all 21617
imp 21618 89
imp 21542 21619
imp 21620 89
imp 21621 89
imp 1662 21622
imp 21623 89
imp 21506 21624
imp 567 21625
all 21626
all 21627
all 21628
all 21629
= 739 3371
imp 21631 89
all 21632
imp 21633 89
imp 21634 89
imp 3370 21635
imp 21636 89
= 739 3513
imp 21638 89
all 21639
imp 21640 89
imp 21641 89
imp 3512 21642
imp 21643 89
= 665 3253
imp 21645 89
all 21646
imp 21647 89
+ 3258 112
= 739 21649
imp 21650 89
all 21651
imp 21652 89
imp 21653 89
imp 21648 21654
imp 21655 89
imp 21656 89
imp 21644 21657
imp 21658 89
imp 21659 89
imp 21637 21660
imp 21661 89
imp 21662 89
imp 21630 21663
imp 21664 89
imp 21665 89
all 21666
imp 21667 89
imp 21668 89
all 21669
imp 21670 89
spec 3282 512 3952
imp 567 2651
all 21673
all 21674
all 21675
all 21676
imp 21677 1510
imp 21678 89
imp 21679 89
all 21680
imp 21681 89
spec 21669 364 3952
imp 2966 3211
all 21684
all 21685
all 21686
all 21687
imp 986 89
imp 21688 21689
imp 21690 89
spec 21680 112 3952
= 1019 798
imp 21693 89
all 21694
imp 21695 89
* 13727 861
s 21697
= 562 21698
imp 21699 89
all 21700
imp 21701 89
* 1 21698
+ 21703 127
= 1098 21704
imp 21705 89
all 21706
imp 21707 89
imp 21708 89
imp 21702 21709
imp 21710 89
* 13744 861
s 21712
= 665 21713
imp 21714 89
all 21715
imp 21716 89
* 1 21713
+ 21718 112
= 1098 21719
imp 21720 89
all 21721
imp 21722 89
imp 21723 89
imp 21717 21724
imp 21725 89
* 13761 861
s 21727
= 7 21728
imp 21729 89
all 21730
imp 21731 89
* 1 21728
+ 21733 5
= 1098 21734
imp 21735 89
all 21736
imp 21737 89
imp 21738 89
imp 21732 21739
imp 21740 89
imp 21741 89
imp 21726 21742
imp 21743 89
imp 21744 89
imp 21711 21745
imp 21746 89
imp 18536 4012
imp 19930 2519
imp 21749 89
imp 21750 89
all 21751
imp 21752 89
imp 18536 21753
imp 18569 21754
all 21755
= 364 6
= 7 739
imp 21758 89
all 21759
imp 21760 89
= 3749 2530
imp 21762 89
all 21763
imp 21764 89
+ 2536 690
= 2535 21766
imp 21767 89
all 21768
imp 21769 89
imp 21770 89
imp 21765 21771
imp 21772 89
imp 21773 2578
imp 21774 89
imp 21775 89
imp 21761 21776
imp 21777 89
imp 21778 89
all 21779
imp 21780 89
imp 21761 2629
imp 21782 89
imp 21783 89
all 21784
imp 21785 89
imp 21786 89
imp 21781 21787
imp 21788 89
imp 21789 89
all 21790
imp 21791 89
imp 18569 21792
imp 21757 21793
all 21794
all 21795
imp 21796 89
imp 21756 21797
imp 21798 89
imp 21799 89
imp 21748 21800
imp 21801 89
imp 21747 21802
imp 21696 21803
= 1265 861
imp 21805 89
all 21806
imp 21807 89
* 1021 1098
s 21809
= 1019 21810
imp 21811 89
all 21812
imp 21813 89
* 1 21810
+ 21815 364
= 1733 21816
imp 21817 89
all 21818
imp 21819 89
imp 21820 89
imp 21814 21821
imp 21822 89
* 1038 1098
s 21824
= 169 21825
imp 21826 89
all 21827
imp 21828 89
* 1 21825
+ 21830 17
= 1733 21831
imp 21832 89
all 21833
imp 21834 89
imp 21835 89
imp 21829 21836
imp 21837 89
* 1055 1098
s 21839
= 7 21840
imp 21841 89
all 21842
imp 21843 89
* 1 21840
+ 21845 5
= 1733 21846
imp 21847 89
all 21848
imp 21849 89
imp 21850 89
imp 21844 21851
imp 21852 89
imp 21853 89
imp 21838 21854
imp 21855 89
imp 21856 89
imp 21823 21857
imp 21858 89
imp 18736 1661
imp 1724 11138
imp 21861 89
imp 21862 89
all 21863
imp 21864 89
imp 1660 21865
imp 18745 21866
all 21867
= 512 6
= 7 798
imp 21870 89
all 21871
imp 21872 89
= 4250 11148
imp 21874 89
all 21875
imp 21876 89
+ 11153 739
= 9712 21878
imp 21879 89
all 21880
imp 21881 89
imp 21882 89
imp 21877 21883
imp 21884 89
imp 21885 11195
imp 21886 89
imp 21887 89
imp 21873 21888
imp 21889 89
imp 21890 89
all 21891
imp 21892 89
imp 21873 11246
imp 21894 89
imp 21895 89
all 21896
imp 21897 89
imp 21898 89
imp 21893 21899
imp 21900 89
imp 21901 89
all 21902
imp 21903 89
imp 1663 21904
imp 21869 21905
all 21906
all 21907
imp 21908 89
imp 21868 21909
imp 21910 89
imp 21911 89
imp 21860 21912
imp 21913 89
imp 21859 21914
imp 21808 21915
all 21916
= 1726 1098
imp 21918 89
all 21919
imp 21920 89
* 1266 1733
s 21922
= 665 21923
imp 21924 89
all 21925
imp 21926 89
* 1 21923
+ 21928 112
= 2050 21929
imp 21930 89
all 21931
imp 21932 89
imp 21933 89
imp 21927 21934
imp 21935 89
* 1283 1733
s 21937
= 169 21938
imp 21939 89
all 21940
imp 21941 89
* 1 21938
+ 21943 17
= 2050 21944
imp 21945 89
all 21946
imp 21947 89
imp 21948 89
imp 21942 21949
imp 21950 89
* 1300 1733
s 21952
= 7 21953
imp 21954 89
all 21955
imp 21956 89
* 1 21953
+ 21958 5
= 2050 21959
imp 21960 89
all 21961
imp 21962 89
imp 21963 89
imp 21957 21964
imp 21965 89
imp 21966 89
imp 21951 21967
imp 21968 89
imp 21969 89
imp 21936 21970
imp 21971 89
imp 21761 11675
imp 21973 89
imp 21974 89
all 21975
imp 21976 89
imp 1660 21977
imp 1663 21978
all 21979
= 7 861
imp 21981 89
all 21982
imp 21983 89
imp 21984 11735
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21984 11783
imp 21990 89
imp 21991 89
all 21992
imp 21993 89
imp 21994 89
imp 21989 21995
imp 21996 89
imp 21997 89
all 21998
imp 21999 89
imp 1663 22000
imp 1720 22001
all 22002
all 22003
imp 22004 89
imp 21980 22005
imp 22006 89
imp 22007 89
imp 1662 22008
imp 22009 89
imp 21972 22010
imp 21921 22011
all 22012
all 22013
= 562 1733
imp 22015 89
all 22016
imp 22017 89
imp 22018 15019
all 22019
all 22020
all 22021
spec 22022 112 3952
spec 22014 17 22023
spec 21917 5 22024
spec 21804 1 22025
= 3749 739
imp 22027 89
all 22028
imp 22029 89
= 1019 4221
imp 22031 89
all 22032
imp 22033 89
imp 12228 5267
imp 22034 22035
spec 19447 1725 19448
spec 22036 690 22037
mp 2966 22038 3952
mp 22030 22039 3952
mp 2987 22026 22040
mp 3038 22041 3952
intro 22042
intro 22043
gen 22044
gen 22045
gen 22046
gen 22047
mp 21688 3952 22048
mp 986 22049 3952
intro 22050
mp 21691 21692 22051
intro 22052
mp 21682 21683 22053
intro 22054
mp 21671 21672 22055
intro 22056
intro 22057
intro 22058
intro 22059
gen 22060
gen 22061
gen 22062
gen 22063
gen 22064
gen 22065
gen 22066
mp 3294 21479 22067
intro 22068
= 112 519
imp 22070 89
= 128 690
imp 22072 89
all 22073
imp 22074 89
= 169 12425
imp 22076 89
all 22077
imp 22078 89
imp 9067 1107
imp 22079 22080
all 22081
all 22082
= 169 12541
imp 22084 89
all 22085
imp 22086 89
imp 14174 9026
imp 22087 22088
all 22089
all 22090
= 4569 739
imp 22092 89
all 22093
imp 22094 89
imp 19930 11138
imp 22096 89
imp 22097 89
all 22098
imp 22099 89
imp 18536 22100
imp 18569 22101
all 22102
= 3749 11148
imp 22104 89
all 22105
imp 22106 89
+ 11153 690
= 9712 22108
imp 22109 89
all 22110
imp 22111 89
imp 22112 89
imp 22107 22113
imp 22114 89
imp 22115 11195
imp 22116 89
imp 22117 89
imp 21761 22118
imp 22119 89
imp 22120 89
all 22121
imp 22122 89
imp 21761 11246
imp 22124 89
imp 22125 89
all 22126
imp 22127 89
imp 22128 89
imp 22123 22129
imp 22130 89
imp 22131 89
all 22132
imp 22133 89
imp 18569 22134
imp 21757 22135
all 22136
all 22137
imp 22138 89
imp 22103 22139
imp 22140 89
imp 22141 89
imp 21748 22142
imp 22143 89
imp 19930 3081
imp 22145 89
imp 22146 89
all 22147
imp 22148 89
imp 18536 22149
imp 18569 22150
all 22151
= 3749 3091
imp 22153 89
all 22154
imp 22155 89
+ 3096 690
= 2528 22157
imp 22158 89
all 22159
imp 22160 89
imp 22161 89
imp 22156 22162
imp 22163 89
imp 22164 3138
imp 22165 89
imp 22166 89
imp 21761 22167
imp 22168 89
imp 22169 89
all 22170
imp 22171 89
imp 21761 3189
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
imp 22177 89
imp 22172 22178
imp 22179 89
imp 22180 89
all 22181
imp 22182 89
imp 18569 22183
imp 21757 22184
all 22185
all 22186
imp 22187 89
imp 22152 22188
imp 22189 89
imp 22190 89
imp 21748 22191
imp 22192 89
imp 22144 22193
imp 22095 22194
imp 22091 22195
* 849 1098
= 169 22197
imp 22198 89
all 22199
imp 22200 89
imp 14612 9067
imp 22201 22202
all 22203
all 22204
= 12961 798
imp 22206 89
all 22207
imp 22208 89
imp 1724 11675
imp 22210 89
imp 22211 89
all 22212
imp 22213 89
imp 1660 22214
imp 18745 22215
all 22216
= 4250 11685
imp 22218 89
all 22219
imp 22220 89
+ 11690 739
= 10000 22222
imp 22223 89
all 22224
imp 22225 89
imp 22226 89
imp 22221 22227
imp 22228 89
imp 22229 11732
imp 22230 89
imp 22231 89
imp 21873 22232
imp 22233 89
imp 22234 89
all 22235
imp 22236 89
imp 21873 11783
imp 22238 89
imp 22239 89
all 22240
imp 22241 89
imp 22242 89
imp 22237 22243
imp 22244 89
imp 22245 89
all 22246
imp 22247 89
imp 1663 22248
imp 21869 22249
all 22250
all 22251
imp 22252 89
imp 22217 22253
imp 22254 89
imp 22255 89
imp 21860 22256
imp 22257 89
imp 1724 2519
imp 22259 89
imp 22260 89
all 22261
imp 22262 89
imp 1660 22263
imp 18745 22264
all 22265
= 4250 2530
imp 22267 89
all 22268
imp 22269 89
+ 2536 739
= 2535 22271
imp 22272 89
all 22273
imp 22274 89
imp 22275 89
imp 22270 22276
imp 22277 89
imp 22278 2578
imp 22279 89
imp 22280 89
imp 21873 22281
imp 22282 89
imp 22283 89
all 22284
imp 22285 89
imp 21873 2629
imp 22287 89
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
imp 22286 22292
imp 22293 89
imp 22294 89
all 22295
imp 22296 89
imp 1663 22297
imp 21869 22298
all 22299
all 22300
imp 22301 89
imp 22266 22302
imp 22303 89
imp 22304 89
imp 21860 22305
imp 22306 89
imp 22258 22307
imp 22209 22308
imp 22205 22309
all 22310
* 849 1733
= 169 22312
imp 22313 89
all 22314
imp 22315 89
imp 14639 14174
imp 22316 22317
all 22318
all 22319
+ 519 1
= 22321 861
imp 22322 89
all 22323
imp 22324 89
imp 21761 14889
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 1660 22330
imp 1663 22331
all 22332
imp 21984 14949
imp 22334 89
imp 22335 89
all 22336
imp 22337 89
imp 21984 14997
imp 22339 89
imp 22340 89
all 22341
imp 22342 89
imp 22343 89
imp 22338 22344
imp 22345 89
imp 22346 89
all 22347
imp 22348 89
imp 1663 22349
imp 1720 22350
all 22351
all 22352
imp 22353 89
imp 22333 22354
imp 22355 89
imp 22356 89
imp 1662 22357
imp 22358 89
imp 21761 11138
imp 22360 89
imp 22361 89
all 22362
imp 22363 89
imp 1660 22364
imp 1663 22365
all 22366
imp 21984 11198
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 21984 11246
imp 22373 89
imp 22374 89
all 22375
imp 22376 89
imp 22377 89
imp 22372 22378
imp 22379 89
imp 22380 89
all 22381
imp 22382 89
imp 1663 22383
imp 1720 22384
all 22385
all 22386
imp 22387 89
imp 22367 22388
imp 22389 89
imp 22390 89
imp 1662 22391
imp 22392 89
imp 22359 22393
imp 22325 22394
imp 22320 22395
all 22396
all 22397
* 849 2050
= 169 22399
imp 22400 89
all 22401
imp 22402 89
* 168 9712
s 22404
= 7 22405
imp 22406 89
all 22407
imp 22408 89
* 1 22405
+ 22410 5
= 10000 22411
imp 22412 89
all 22413
imp 22414 89
imp 22415 89
imp 22409 22416
imp 22417 89
imp 22418 14612
imp 22403 22419
all 22420
all 22421
= 128 1098
imp 22423 89
all 22424
imp 22425 89
imp 15417 11804
imp 22426 22427
imp 22422 22428
all 22429
all 22430
all 22431
* 168 10000
s 22433
= 7 22434
imp 22435 89
all 22436
imp 22437 89
* 1 22434
+ 22439 5
= 10473 22440
imp 22441 89
all 22442
imp 22443 89
imp 22444 89
imp 22438 22445
imp 22446 89
imp 22447 14639
imp 854 22448
all 22449
all 22450
imp 15674 15018
imp 1391 22452
imp 22451 22453
all 22454
all 22455
all 22456
all 22457
* 168 10473
s 22459
= 7 22460
imp 22461 89
all 22462
imp 22463 89
* 1 22460
+ 22465 5
= 10736 22466
imp 22467 89
all 22468
imp 22469 89
imp 22470 89
imp 22464 22471
imp 22472 89
= 10000 741
imp 22474 89
all 22475
imp 22476 89
imp 22477 89
imp 738 22478
imp 22479 89
imp 22473 22480
imp 854 22481
all 22482
all 22483
= 10000 1853
imp 22485 89
all 22486
imp 22487 89
imp 22488 89
imp 1852 22489
imp 22490 89
= 10000 1865
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
imp 1864 22496
imp 22497 89
= 10000 1877
imp 22499 89
all 22500
imp 22501 89
imp 22502 89
imp 1876 22503
imp 22504 89
imp 22505 89
imp 22498 22506
imp 22507 89
imp 22508 89
imp 22491 22509
imp 22510 89
imp 22511 89
imp 1667 22512
imp 22513 89
imp 22514 89
all 22515
imp 22516 89
imp 1660 22517
imp 1663 22518
all 22519
= 10736 1904
imp 22521 89
all 22522
imp 22523 89
imp 22524 89
imp 1903 22525
imp 22526 89
= 10736 1550
imp 22528 89
all 22529
imp 22530 89
imp 22531 89
imp 1548 22532
imp 22533 89
= 10736 1565
imp 22535 89
all 22536
imp 22537 89
imp 22538 89
imp 1563 22539
imp 22540 89
imp 22541 89
imp 22534 22542
imp 22543 89
imp 22544 89
imp 22527 22545
imp 22546 89
imp 22547 89
imp 1724 22548
imp 22549 89
imp 22550 89
all 22551
imp 22552 89
= 10736 1535
imp 22554 89
all 22555
imp 22556 89
imp 22557 89
imp 1533 22558
imp 22559 89
= 10736 1924
imp 22561 89
all 22562
imp 22563 89
imp 22564 89
imp 1923 22565
imp 22566 89
= 10736 1936
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
imp 1935 22572
imp 22573 89
imp 22574 89
imp 22567 22575
imp 22576 89
imp 22577 89
imp 22560 22578
imp 22579 89
imp 22580 89
imp 1724 22581
imp 22582 89
imp 22583 89
all 22584
imp 22585 89
imp 22586 89
imp 22553 22587
imp 22588 89
imp 22589 89
all 22590
imp 22591 89
imp 1663 22592
imp 1720 22593
all 22594
all 22595
imp 22596 89
imp 22520 22597
imp 22598 89
imp 22599 89
imp 1662 22600
imp 22601 89
imp 16040 22602
imp 1391 22603
imp 22484 22604
all 22605
all 22606
all 22607
all 22608
all 22609
* 168 10736
s 22611
= 7 22612
imp 22613 89
all 22614
imp 22615 89
* 1 22612
+ 22617 5
= 15559 22618
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
imp 22616 22623
imp 22624 89
imp 22625 748
imp 854 22626
all 22627
all 22628
= 169 15554
imp 22630 89
all 22631
imp 22632 89
+ 15560 17
= 15559 22634
imp 22635 89
all 22636
imp 22637 89
imp 22638 89
imp 22633 22639
imp 22640 89
= 1680 15570
imp 22642 89
all 22643
imp 22644 89
+ 15575 51
= 15559 22646
imp 22647 89
all 22648
imp 22649 89
imp 22650 89
imp 22645 22651
imp 22652 89
= 665 15585
imp 22654 89
all 22655
imp 22656 89
+ 15590 112
= 15559 22658
imp 22659 89
all 22660
imp 22661 89
imp 22662 89
imp 22657 22663
imp 22664 89
imp 22665 89
imp 22653 22666
imp 22667 89
imp 22668 89
imp 22641 22669
imp 22670 89
imp 22671 89
imp 1667 22672
imp 22673 89
imp 22674 89
all 22675
imp 22676 89
imp 1660 22677
imp 1663 22678
all 22679
* 1397 15925
s 22681
= 1726 22682
imp 22683 89
all 22684
imp 22685 89
* 1 22682
+ 22687 519
= 16129 22688
imp 22689 89
all 22690
imp 22691 89
imp 22692 89
imp 22686 22693
imp 22694 89
* 1414 15925
s 22696
= 665 22697
imp 22698 89
all 22699
imp 22700 89
* 1 22697
+ 22702 112
= 16129 22703
imp 22704 89
all 22705
imp 22706 89
imp 22707 89
imp 22701 22708
imp 22709 89
* 1431 15925
s 22711
= 169 22712
imp 22713 89
all 22714
imp 22715 89
* 1 22712
+ 22717 17
= 16129 22718
imp 22719 89
all 22720
imp 22721 89
imp 22722 89
imp 22716 22723
imp 22724 89
imp 22725 89
imp 22710 22726
imp 22727 89
imp 22728 89
imp 22695 22729
imp 22730 89
imp 22731 89
imp 1724 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
= 562 22682
imp 22738 89
all 22739
imp 22740 89
+ 22687 127
= 16129 22742
imp 22743 89
all 22744
imp 22745 89
imp 22746 89
imp 22741 22747
imp 22748 89
= 169 22697
imp 22750 89
all 22751
imp 22752 89
+ 22702 17
= 16129 22754
imp 22755 89
all 22756
imp 22757 89
imp 22758 89
imp 22753 22759
imp 22760 89
= 1019 22712
imp 22762 89
all 22763
imp 22764 89
+ 22717 364
= 16129 22766
imp 22767 89
all 22768
imp 22769 89
imp 22770 89
imp 22765 22771
imp 22772 89
imp 22773 89
imp 22761 22774
imp 22775 89
imp 22776 89
imp 22749 22777
imp 22778 89
imp 22779 89
imp 1724 22780
imp 22781 89
imp 22782 89
all 22783
imp 22784 89
imp 22785 89
imp 22737 22786
imp 22787 89
imp 22788 89
all 22789
imp 22790 89
imp 1663 22791
imp 1720 22792
all 22793
all 22794
imp 22795 89
imp 22680 22796
imp 22797 89
imp 22798 89
imp 1662 22799
imp 22800 89
imp 22801 1971
imp 1391 22802
imp 22629 22803
all 22804
all 22805
all 22806
all 22807
all 22808
all 22809
= 15925 863
imp 22811 89
all 22812
imp 22813 89
imp 22814 89
imp 860 22815
imp 22816 89
imp 22817 748
imp 854 22818
all 22819
all 22820
= 15925 1672
imp 22822 89
all 22823
imp 22824 89
imp 22825 89
imp 1671 22826
imp 22827 89
= 15925 1685
imp 22829 89
all 22830
imp 22831 89
imp 22832 89
imp 1684 22833
imp 22834 89
= 15925 1697
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
imp 1696 22840
imp 22841 89
imp 22842 89
imp 22835 22843
imp 22844 89
imp 22845 89
imp 22828 22846
imp 22847 89
imp 22848 89
imp 1667 22849
imp 22850 89
imp 22851 89
all 22852
imp 22853 89
imp 1660 22854
imp 1663 22855
all 22856
v n24
= 22858 1735
imp 22859 89
all 22860
imp 22861 89
imp 22862 89
imp 1732 22863
imp 22864 89
= 22858 1750
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
imp 1748 22870
imp 22871 89
= 22858 1765
imp 22873 89
all 22874
imp 22875 89
imp 22876 89
imp 1763 22877
imp 22878 89
imp 22879 89
imp 22872 22880
imp 22881 89
imp 22882 89
imp 22865 22883
imp 22884 89
imp 22885 89
imp 1724 22886
imp 22887 89
imp 22888 89
all 22889
imp 22890 89
= 22858 1789
imp 22892 89
all 22893
imp 22894 89
imp 22895 89
imp 1788 22896
imp 22897 89
= 22858 1801
imp 22899 89
all 22900
imp 22901 89
imp 22902 89
imp 1800 22903
imp 22904 89
= 22858 1813
imp 22906 89
all 22907
imp 22908 89
imp 22909 89
imp 1812 22910
imp 22911 89
imp 22912 89
imp 22905 22913
imp 22914 89
imp 22915 89
imp 22898 22916
imp 22917 89
imp 22918 89
imp 1724 22919
imp 22920 89
imp 22921 89
all 22922
imp 22923 89
imp 22924 89
imp 22891 22925
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
imp 1663 22930
imp 1720 22931
all 22932
all 22933
imp 22934 89
imp 22857 22935
imp 22936 89
imp 22937 89
imp 1662 22938
imp 22939 89
imp 22940 1971
imp 1391 22941
imp 22821 22942
all 22943
all 22944
all 22945
all 22946
all 22947
all 22948
all 22949
spec 1982 861 3952
spec 22950 798 22951
spec 22810 739 22952
spec 22610 690 22953
spec 22458 519 22954
spec 22432 112 22955
spec 22398 17 22956
spec 22311 5 22957
spec 22196 1 22958
mp 22083 22959 3952
= 128 561
imp 22961 89
all 22962
imp 22963 89
= 4569 563
imp 22965 89
all 22966
imp 22967 89
= 4569 5
imp 22969 89
all 22970
imp 22971 89
imp 5267 22972
imp 22968 22973
= 12961 17
imp 22975 89
all 22976
imp 22977 89
= 12961 5
imp 22979 89
all 22980
imp 22981 89
imp 108 22982
imp 22978 22983
all 22984
spec 125 112 3952
spec 22985 222 22986
spec 22974 519 22987
spec 102 112 3952
mp 22964 22988 22989
mp 2782 22990 3952
mp 22075 22960 22991
= 1019 739
imp 22993 89
all 22994
imp 22995 89
* 13727 1098
s 22997
= 562 22998
imp 22999 89
all 23000
imp 23001 89
* 1 22998
+ 23003 127
= 1733 23004
imp 23005 89
all 23006
imp 23007 89
imp 23008 89
imp 23002 23009
imp 23010 89
* 13744 1098
s 23012
= 665 23013
imp 23014 89
all 23015
imp 23016 89
* 1 23013
+ 23018 112
= 1733 23019
imp 23020 89
all 23021
imp 23022 89
imp 23023 89
imp 23017 23024
imp 23025 89
* 13761 1098
s 23027
= 7 23028
imp 23029 89
all 23030
imp 23031 89
* 1 23028
+ 23033 5
= 1733 23034
imp 23035 89
all 23036
imp 23037 89
imp 23038 89
imp 23032 23039
imp 23040 89
imp 23041 89
imp 23026 23042
imp 23043 89
imp 23044 89
imp 23011 23045
imp 23046 89
imp 23047 22144
imp 22996 23048
= 1265 798
imp 23050 89
all 23051
imp 23052 89
* 1021 1733
s 23054
= 1019 23055
imp 23056 89
all 23057
imp 23058 89
* 1 23055
+ 23060 364
= 2050 23061
imp 23062 89
all 23063
imp 23064 89
imp 23065 89
imp 23059 23066
imp 23067 89
* 1038 1733
s 23069
= 169 23070
imp 23071 89
all 23072
imp 23073 89
* 1 23070
+ 23075 17
= 2050 23076
imp 23077 89
all 23078
imp 23079 89
imp 23080 89
imp 23074 23081
imp 23082 89
* 1055 1733
s 23084
= 7 23085
imp 23086 89
all 23087
imp 23088 89
* 1 23085
+ 23090 5
= 2050 23091
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
imp 23089 23096
imp 23097 89
imp 23098 89
imp 23083 23099
imp 23100 89
imp 23101 89
imp 23068 23102
imp 23103 89
imp 23104 22258
imp 23053 23105
all 23106
= 1726 861
imp 23108 89
all 23109
imp 23110 89
* 1266 2050
s 23112
= 665 23113
imp 23114 89
all 23115
imp 23116 89
* 1 23113
+ 23118 112
= 2528 23119
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
imp 23117 23124
imp 23125 89
* 1283 2050
s 23127
= 169 23128
imp 23129 89
all 23130
imp 23131 89
* 1 23128
+ 23133 17
= 2528 23134
imp 23135 89
all 23136
imp 23137 89
imp 23138 89
imp 23132 23139
imp 23140 89
* 1300 2050
s 23142
= 7 23143
imp 23144 89
all 23145
imp 23146 89
* 1 23143
+ 23148 5
= 2528 23149
imp 23150 89
all 23151
imp 23152 89
imp 23153 89
imp 23147 23154
imp 23155 89
imp 23156 89
imp 23141 23157
imp 23158 89
imp 23159 89
imp 23126 23160
imp 23161 89
imp 23162 22359
imp 23111 23163
all 23164
all 23165
= 562 1098
imp 23167 89
all 23168
imp 23169 89
imp 23170 15418
all 23171
all 23172
all 23173
spec 23174 112 3952
spec 23166 17 23175
spec 23107 5 23176
spec 23049 1 23177
mp 2782 23178 3952
* 13727 798
s 23180
= 562 23181
imp 23182 89
all 23183
imp 23184 89
* 1 23181
+ 23186 127
= 861 23187
imp 23188 89
all 23189
imp 23190 89
imp 23191 89
imp 23185 23192
imp 23193 89
* 13744 798
s 23195
= 665 23196
imp 23197 89
all 23198
imp 23199 89
* 1 23196
+ 23201 112
= 861 23202
imp 23203 89
all 23204
imp 23205 89
imp 23206 89
imp 23200 23207
imp 23208 89
* 13761 798
s 23210
= 7 23211
imp 23212 89
all 23213
imp 23214 89
* 1 23211
+ 23216 5
= 861 23217
imp 23218 89
all 23219
imp 23220 89
imp 23221 89
imp 23215 23222
imp 23223 89
imp 23224 89
imp 23209 23225
imp 23226 89
imp 23227 89
imp 23194 23228
imp 23229 89
imp 23230 23047
imp 22996 23231
imp 22091 23232
* 1021 861
s 23234
= 1019 23235
imp 23236 89
all 23237
imp 23238 89
* 1 23235
+ 23240 364
= 1098 23241
imp 23242 89
all 23243
imp 23244 89
imp 23245 89
imp 23239 23246
imp 23247 89
* 1038 861
s 23249
= 169 23250
imp 23251 89
all 23252
imp 23253 89
* 1 23250
+ 23255 17
= 1098 23256
imp 23257 89
all 23258
imp 23259 89
imp 23260 89
imp 23254 23261
imp 23262 89
* 1055 861
s 23264
= 7 23265
imp 23266 89
all 23267
imp 23268 89
* 1 23265
+ 23270 5
= 1098 23271
imp 23272 89
all 23273
imp 23274 89
imp 23275 89
imp 23269 23276
imp 23277 89
imp 23278 89
imp 23263 23279
imp 23280 89
imp 23281 89
imp 23248 23282
imp 23283 89
imp 23284 23104
imp 23053 23285
imp 22205 23286
all 23287
* 1266 1098
s 23289
= 665 23290
imp 23291 89
all 23292
imp 23293 89
* 1 23290
+ 23295 112
= 1733 23296
imp 23297 89
all 23298
imp 23299 89
imp 23300 89
imp 23294 23301
imp 23302 89
* 1283 1098
s 23304
= 169 23305
imp 23306 89
all 23307
imp 23308 89
* 1 23305
+ 23310 17
= 1733 23311
imp 23312 89
all 23313
imp 23314 89
imp 23315 89
imp 23309 23316
imp 23317 89
* 1300 1098
s 23319
= 7 23320
imp 23321 89
all 23322
imp 23323 89
* 1 23320
+ 23325 5
= 1733 23326
imp 23327 89
all 23328
imp 23329 89
imp 23330 89
imp 23324 23331
imp 23332 89
imp 23333 89
imp 23318 23334
imp 23335 89
imp 23336 89
imp 23303 23337
imp 23338 89
imp 23339 23162
imp 23111 23340
imp 22320 23341
all 23342
all 23343
imp 11632 15245
imp 23170 23345
imp 22422 23346
all 23347
all 23348
all 23349
imp 14694 15501
imp 878 23351
imp 22451 23352
all 23353
all 23354
all 23355
all 23356
= 2535 943
imp 23358 89
all 23359
imp 23360 89
imp 23361 89
imp 941 23362
imp 23363 89
= 2535 958
imp 23365 89
all 23366
imp 23367 89
imp 23368 89
imp 956 23369
imp 23370 89
= 2535 973
imp 23372 89
all 23373
imp 23374 89
imp 23375 89
imp 971 23376
imp 23377 89
imp 23378 89
imp 23371 23379
imp 23380 89
imp 23381 89
imp 23364 23382
imp 23383 89
imp 23384 15867
imp 878 23385
imp 22484 23386
all 23387
all 23388
all 23389
all 23390
all 23391
* 880 10000
s 23393
= 665 23394
imp 23395 89
all 23396
imp 23397 89
* 1 23394
+ 23399 112
= 10473 23400
imp 23401 89
all 23402
imp 23403 89
imp 23404 89
imp 23398 23405
imp 23406 89
* 897 10000
s 23408
= 169 23409
imp 23410 89
all 23411
imp 23412 89
* 1 23409
+ 23414 17
= 10473 23415
imp 23416 89
all 23417
imp 23418 89
imp 23419 89
imp 23413 23420
imp 23421 89
* 914 10000
s 23423
= 7 23424
imp 23425 89
all 23426
imp 23427 89
* 1 23424
+ 23429 5
= 10473 23430
imp 23431 89
all 23432
imp 23433 89
imp 23434 89
imp 23428 23435
imp 23436 89
imp 23437 89
imp 23422 23438
imp 23439 89
imp 23440 89
imp 23407 23441
imp 23442 89
imp 986 23443
imp 878 23444
imp 22629 23445
all 23446
all 23447
all 23448
all 23449
all 23450
all 23451
= 10736 888
imp 23453 89
all 23454
imp 23455 89
imp 23456 89
imp 886 23457
imp 23458 89
= 10736 905
imp 23460 89
all 23461
imp 23462 89
imp 23463 89
imp 903 23464
imp 23465 89
= 10736 922
imp 23467 89
all 23468
imp 23469 89
imp 23470 89
imp 920 23471
imp 23472 89
imp 23473 89
imp 23466 23474
imp 23475 89
imp 23476 89
imp 23459 23477
imp 23478 89
imp 986 23479
imp 878 23480
imp 22821 23481
all 23482
all 23483
all 23484
all 23485
all 23486
all 23487
all 23488
spec 1009 861 3952
spec 23489 798 23490
spec 23452 739 23491
spec 23392 690 23492
spec 23357 519 23493
spec 23350 112 23494
spec 23344 17 23495
spec 23288 5 23496
spec 23233 1 23497
mp 22083 23498 3952
mp 2782 23499 3952
mp 1179 23500 3952
mp 2476 23179 23501
mp 2650 22992 23502
intro 23503
imp 8488 89
imp 23505 5267
imp 22972 23506
spec 210 112 3952
spec 23507 519 23508
= 1019 6
imp 23510 89
all 23511
imp 23512 89
imp 23513 22972
spec 306 112 3952
spec 23514 519 23515
mp 2966 23516 3952
mp 22075 23509 23517
mp 22071 23518 3952
mp 2782 23504 23519
mp 2165 3952 23520
intro 23521
= 665 14392
imp 23523 89
all 23524
imp 23525 89
+ 14397 112
= 798 23527
imp 23528 89
all 23529
imp 23530 89
imp 23531 89
imp 23526 23532
imp 23533 89
imp 23534 14439
imp 23535 89
= 17 512
= 5 364
= 1 127
imp 23539 89
imp 23538 23540
imp 23541 89
imp 23542 89
imp 23537 23543
imp 23544 89
subst 3997 1 127 3952 4018
imp 18536 18745
= 5 0
= 3749 1759
imp 23549 89
all 23550
imp 23551 89
+ 1764 690
= 1733 23553
imp 23554 89
all 23555
imp 23556 89
imp 23557 89
imp 23552 23558
imp 23559 89
imp 23560 89
imp 3062 23561
imp 23562 89
imp 23563 89
imp 3050 23564
imp 23565 89
imp 23566 89
imp 19930 23567
imp 23568 89
imp 23569 89
all 23570
imp 23571 89
imp 23548 23572
imp 18569 23573
all 23574
= 17 193
= 4902 3121
imp 23577 89
all 23578
imp 23579 89
+ 3126 798
= 2528 23581
imp 23582 89
all 23583
imp 23584 89
imp 23585 89
imp 23580 23586
imp 23587 89
imp 23588 89
imp 3170 23589
imp 23590 89
imp 23591 89
imp 3158 23592
imp 23593 89
imp 23594 89
imp 21761 23595
imp 23596 89
imp 23597 89
all 23598
imp 23599 89
imp 23600 89
imp 22172 23601
imp 23602 89
imp 23603 89
all 23604
imp 23605 89
imp 23576 23606
imp 21757 23607
all 23608
all 23609
imp 23610 89
imp 23575 23611
imp 23612 89
imp 23613 89
imp 23547 23614
imp 23615 89
subst 4793 5 364 3952 4814
= 364 1264
imp 191 23618
= 519 0
imp 23620 23572
imp 194 23621
all 23622
= 17 6
= 690 193
= 1019 3091
imp 23626 89
all 23627
imp 23628 89
+ 3096 364
= 2528 23630
imp 23631 89
all 23632
imp 23633 89
imp 23634 89
imp 23629 23635
imp 23636 89
imp 23637 3138
imp 23638 89
imp 23639 89
imp 21761 23640
imp 23641 89
imp 23642 89
all 23643
imp 23644 89
imp 23645 23601
imp 23646 89
imp 23647 89
all 23648
imp 23649 89
imp 23625 23650
imp 23624 23651
all 23652
all 23653
imp 23654 89
imp 23623 23655
imp 23656 89
imp 23657 89
imp 23619 23658
imp 23659 89
= 1 112
refl 17
law 23662
subst 23661 17 512 3952 23663
imp 23620 23618
imp 423 23567
imp 23666 89
imp 23667 89
all 23668
imp 23669 89
imp 23620 23670
imp 23625 23671
all 23672
= 739 6
= 5452 3091
imp 23675 89
all 23676
imp 23677 89
+ 3096 1098
= 2528 23679
imp 23680 89
all 23681
imp 23682 89
imp 23683 89
imp 23678 23684
imp 23685 89
imp 23686 3138
imp 23687 89
imp 23688 89
imp 1395 23689
imp 23690 89
imp 23691 89
all 23692
imp 23693 89
imp 1395 23595
imp 23695 89
imp 23696 89
all 23697
imp 23698 89
imp 23699 89
imp 23694 23700
imp 23701 89
imp 23702 89
all 23703
imp 23704 89
imp 23625 23705
imp 23674 23706
all 23707
all 23708
imp 23709 89
imp 23673 23710
imp 23711 89
imp 23712 89
imp 23665 23713
imp 23714 89
refl 112
law 23716
subst 23539 112 519 3952 23717
subst 23715 519 112 23718 3952
subst 23660 512 17 23664 23719
subst 23616 364 5 23617 23720
subst 22193 127 1 23546 23721
intro 23722
mp 23539 3952 3952
intro 23724
intro 23725
mp 23541 3952 23726
intro 23727
dne 23728
mp 23539 23723 23729
intro 23730
mp 23538 3952 3952
intro 23732
intro 23733
mp 23541 3952 23734
intro 23735
dne 23736
mp 23538 23731 23737
intro 23738
mp 23542 3952 3952
intro 23740
intro 23741
mp 23544 3952 23742
intro 23743
dne 23744
mp 23542 23739 23745
intro 23746
mp 23537 3952 3952
intro 23748
intro 23749
mp 23544 3952 23750
intro 23751
dne 23752
mp 23537 23747 23753
intro 23754
= 1726 14392
imp 23756 89
all 23757
imp 23758 89
+ 14397 519
= 798 23760
imp 23761 89
all 23762
imp 23763 89
imp 23764 89
imp 23759 23765
imp 23766 89
= 1265 14407
imp 23768 89
all 23769
imp 23770 89
+ 14412 512
= 798 23772
imp 23773 89
all 23774
imp 23775 89
imp 23776 89
imp 23771 23777
imp 23778 89
= 1019 14422
imp 23780 89
all 23781
imp 23782 89
+ 14427 364
= 798 23784
imp 23785 89
all 23786
imp 23787 89
imp 23788 89
imp 23783 23789
imp 23790 89
imp 23791 89
imp 23779 23792
imp 23793 89
imp 23794 89
imp 23767 23795
imp 23796 89
= 562 14485
imp 23798 89
all 23799
imp 23800 89
+ 14490 127
= 861 23802
imp 23803 89
all 23804
imp 23805 89
imp 23806 89
imp 23801 23807
imp 23808 89
= 665 14500
imp 23810 89
all 23811
imp 23812 89
+ 14505 112
= 861 23814
imp 23815 89
all 23816
imp 23817 89
imp 23818 89
imp 23813 23819
imp 23820 89
= 169 14515
imp 23822 89
all 23823
imp 23824 89
+ 14520 17
= 861 23826
imp 23827 89
all 23828
imp 23829 89
imp 23830 89
imp 23825 23831
imp 23832 89
imp 23833 89
imp 23821 23834
imp 23835 89
imp 23836 89
imp 23809 23837
imp 23838 89
= 3749 14485
imp 23840 89
all 23841
imp 23842 89
+ 14490 690
= 861 23844
imp 23845 89
all 23846
imp 23847 89
imp 23848 89
imp 23843 23849
imp 23850 89
= 1726 14500
imp 23852 89
all 23853
imp 23854 89
+ 14505 519
= 861 23856
imp 23857 89
all 23858
imp 23859 89
imp 23860 89
imp 23855 23861
imp 23862 89
imp 23863 14529
imp 23864 89
imp 23865 89
imp 23851 23866
imp 23867 89
imp 23537 187
imp 23869 89
imp 23870 89
imp 22070 23871
imp 23872 89
imp 23868 23873
imp 23839 23874
* 12426 861
s 23876
= 1019 23877
imp 23878 89
all 23879
imp 23880 89
* 1 23877
+ 23882 364
= 1098 23883
imp 23884 89
all 23885
imp 23886 89
imp 23887 89
imp 23881 23888
imp 23889 89
* 12443 861
s 23891
= 562 23892
imp 23893 89
all 23894
imp 23895 89
* 1 23892
+ 23897 127
= 1098 23898
imp 23899 89
all 23900
imp 23901 89
imp 23902 89
imp 23896 23903
imp 23904 89
* 12460 861
s 23906
= 665 23907
imp 23908 89
all 23909
imp 23910 89
* 1 23907
+ 23912 112
= 1098 23913
imp 23914 89
all 23915
imp 23916 89
imp 23917 89
imp 23911 23918
imp 23919 89
imp 23920 89
imp 23905 23921
imp 23922 89
imp 23923 89
imp 23890 23924
imp 23925 89
= 4250 23877
imp 23927 89
all 23928
imp 23929 89
+ 23882 739
= 1098 23931
imp 23932 89
all 23933
imp 23934 89
imp 23935 89
imp 23930 23936
imp 23937 89
= 169 23892
imp 23939 89
all 23940
imp 23941 89
+ 23897 17
= 1098 23943
imp 23944 89
all 23945
imp 23946 89
imp 23947 89
imp 23942 23948
imp 23949 89
= 7 23907
imp 23951 89
all 23952
imp 23953 89
+ 23912 5
= 1098 23955
imp 23956 89
all 23957
imp 23958 89
imp 23959 89
imp 23954 23960
imp 23961 89
imp 23962 89
imp 23950 23963
imp 23964 89
imp 23965 89
imp 23938 23966
imp 23967 89
= 127 690
= 112 5
imp 7560 89
imp 23970 23971
imp 23972 89
imp 23973 89
imp 23969 23974
imp 23975 89
imp 23968 23976
imp 23926 23977
all 23978
* 12542 1098
s 23980
= 1265 23981
imp 23982 89
all 23983
imp 23984 89
* 1 23981
+ 23986 512
= 1733 23987
imp 23988 89
all 23989
imp 23990 89
imp 23991 89
imp 23985 23992
imp 23993 89
* 12559 1098
s 23995
= 1019 23996
imp 23997 89
all 23998
imp 23999 89
* 1 23996
+ 24001 364
= 1733 24002
imp 24003 89
all 24004
imp 24005 89
imp 24006 89
imp 24000 24007
imp 24008 89
* 12576 1098
s 24010
= 562 24011
imp 24012 89
all 24013
imp 24014 89
* 1 24011
+ 24016 127
= 1733 24017
imp 24018 89
all 24019
imp 24020 89
imp 24021 89
imp 24015 24022
imp 24023 89
imp 24024 89
imp 24009 24025
imp 24026 89
imp 24027 89
imp 23994 24028
imp 24029 89
= 665 23981
imp 24031 89
all 24032
imp 24033 89
+ 23986 112
= 1733 24035
imp 24036 89
all 24037
imp 24038 89
imp 24039 89
imp 24034 24040
imp 24041 89
= 169 23996
imp 24043 89
all 24044
imp 24045 89
+ 24001 17
= 1733 24047
imp 24048 89
all 24049
imp 24050 89
imp 24051 89
imp 24046 24052
imp 24053 89
= 7 24011
imp 24055 89
all 24056
imp 24057 89
+ 24016 5
= 1733 24059
imp 24060 89
all 24061
imp 24062 89
imp 24063 89
imp 24058 24064
imp 24065 89
imp 24066 89
imp 24054 24067
imp 24068 89
imp 24069 89
imp 24042 24070
imp 24071 89
imp 24072 1372
imp 24030 24073
all 24074
all 24075
s 22197
* 24077 1733
s 24078
= 1726 24079
imp 24080 89
all 24081
imp 24082 89
* 1 24079
+ 24084 519
= 2050 24085
imp 24086 89
all 24087
imp 24088 89
imp 24089 89
imp 24083 24090
imp 24091 89
+ 22197 51
s 24093
* 24094 1733
s 24095
= 1265 24096
imp 24097 89
all 24098
imp 24099 89
* 1 24096
+ 24101 512
= 2050 24102
imp 24103 89
all 24104
imp 24105 89
imp 24106 89
imp 24100 24107
imp 24108 89
+ 22197 848
s 24110
* 24111 1733
s 24112
= 562 24113
imp 24114 89
all 24115
imp 24116 89
* 1 24113
+ 24118 127
= 2050 24119
imp 24120 89
all 24121
imp 24122 89
imp 24123 89
imp 24117 24124
imp 24125 89
imp 24126 89
imp 24109 24127
imp 24128 89
imp 24129 89
imp 24092 24130
imp 24131 89
= 665 24079
imp 24133 89
all 24134
imp 24135 89
+ 24084 112
= 2050 24137
imp 24138 89
all 24139
imp 24140 89
imp 24141 89
imp 24136 24142
imp 24143 89
= 169 24096
imp 24145 89
all 24146
imp 24147 89
+ 24101 17
= 2050 24149
imp 24150 89
all 24151
imp 24152 89
imp 24153 89
imp 24148 24154
imp 24155 89
= 7 24113
imp 24157 89
all 24158
imp 24159 89
+ 24118 5
= 2050 24161
imp 24162 89
all 24163
imp 24164 89
imp 24165 89
imp 24160 24166
imp 24167 89
imp 24168 89
imp 24156 24169
imp 24170 89
imp 24171 89
imp 24144 24172
imp 24173 89
= 512 17
= 364 5
imp 24176 1367
imp 24177 89
imp 24178 89
imp 24175 24179
imp 24180 89
imp 24174 24181
imp 24132 24182
all 24183
all 24184
all 24185
s 22312
* 24187 2050
s 24188
= 3749 24189
imp 24190 89
all 24191
imp 24192 89
* 1 24189
+ 24194 690
= 2528 24195
imp 24196 89
all 24197
imp 24198 89
imp 24199 89
imp 24193 24200
imp 24201 89
+ 22312 51
s 24203
* 24204 2050
s 24205
= 1019 24206
imp 24207 89
all 24208
imp 24209 89
* 1 24206
+ 24211 364
= 2528 24212
imp 24213 89
all 24214
imp 24215 89
imp 24216 89
imp 24210 24217
imp 24218 89
+ 22312 848
s 24220
* 24221 2050
s 24222
= 562 24223
imp 24224 89
all 24225
imp 24226 89
* 1 24223
+ 24228 127
= 2528 24229
imp 24230 89
all 24231
imp 24232 89
imp 24233 89
imp 24227 24234
imp 24235 89
imp 24236 89
imp 24219 24237
imp 24238 89
imp 24239 89
imp 24202 24240
imp 24241 89
= 665 24189
imp 24243 89
all 24244
imp 24245 89
+ 24194 112
= 2528 24247
imp 24248 89
all 24249
imp 24250 89
imp 24251 89
imp 24246 24252
imp 24253 89
= 169 24206
imp 24255 89
all 24256
imp 24257 89
+ 24211 17
= 2528 24259
imp 24260 89
all 24261
imp 24262 89
imp 24263 89
imp 24258 24264
imp 24265 89
= 7 24223
imp 24267 89
all 24268
imp 24269 89
+ 24228 5
= 2528 24271
imp 24272 89
all 24273
imp 24274 89
imp 24275 89
imp 24270 24276
imp 24277 89
imp 24278 89
imp 24266 24279
imp 24280 89
imp 24281 89
imp 24254 24282
imp 24283 89
= 519 17
imp 24285 1370
imp 24286 89
imp 24284 24287
imp 24242 24288
all 24289
all 24290
all 24291
all 24292
s 22399
* 24294 2528
s 24295
= 1265 24296
imp 24297 89
all 24298
imp 24299 89
* 1 24296
+ 24301 512
= 2535 24302
imp 24303 89
all 24304
imp 24305 89
imp 24306 89
imp 24300 24307
imp 24308 89
+ 22399 51
s 24310
* 24311 2528
s 24312
= 1019 24313
imp 24314 89
all 24315
imp 24316 89
* 1 24313
+ 24318 364
= 2535 24319
imp 24320 89
all 24321
imp 24322 89
imp 24323 89
imp 24317 24324
imp 24325 89
+ 22399 848
s 24327
* 24328 2528
s 24329
= 562 24330
imp 24331 89
all 24332
imp 24333 89
* 1 24330
+ 24335 127
= 2535 24336
imp 24337 89
all 24338
imp 24339 89
imp 24340 89
imp 24334 24341
imp 24342 89
imp 24343 89
imp 24326 24344
imp 24345 89
imp 24346 89
imp 24309 24347
imp 24348 89
= 665 24296
imp 24350 89
all 24351
imp 24352 89
+ 24301 112
= 2535 24354
imp 24355 89
all 24356
imp 24357 89
imp 24358 89
imp 24353 24359
imp 24360 89
= 169 24313
imp 24362 89
all 24363
imp 24364 89
+ 24318 17
= 2535 24366
imp 24367 89
all 24368
imp 24369 89
imp 24370 89
imp 24365 24371
imp 24372 89
= 7 24330
imp 24374 89
all 24375
imp 24376 89
+ 24335 5
= 2535 24378
imp 24379 89
all 24380
imp 24381 89
imp 24382 89
imp 24377 24383
imp 24384 89
imp 24385 89
imp 24373 24386
imp 24387 89
imp 24388 89
imp 24361 24389
imp 24390 89
imp 24391 1372
imp 24349 24392
all 24393
all 24394
all 24395
all 24396
all 24397
* 1266 2535
s 24399
= 1265 24400
imp 24401 89
all 24402
imp 24403 89
* 1 24400
+ 24405 512
= 9712 24406
imp 24407 89
all 24408
imp 24409 89
imp 24410 89
imp 24404 24411
imp 24412 89
* 1283 2535
s 24414
= 1019 24415
imp 24416 89
all 24417
imp 24418 89
* 1 24415
+ 24420 364
= 9712 24421
imp 24422 89
all 24423
imp 24424 89
imp 24425 89
imp 24419 24426
imp 24427 89
* 1300 2535
s 24429
= 562 24430
imp 24431 89
all 24432
imp 24433 89
* 1 24430
+ 24435 127
= 9712 24436
imp 24437 89
all 24438
imp 24439 89
imp 24440 89
imp 24434 24441
imp 24442 89
imp 24443 89
imp 24428 24444
imp 24445 89
imp 24446 89
imp 24413 24447
imp 24448 89
= 665 24400
imp 24450 89
all 24451
imp 24452 89
+ 24405 112
= 9712 24454
imp 24455 89
all 24456
imp 24457 89
imp 24458 89
imp 24453 24459
imp 24460 89
= 169 24415
imp 24462 89
all 24463
imp 24464 89
+ 24420 17
= 9712 24466
imp 24467 89
all 24468
imp 24469 89
imp 24470 89
imp 24465 24471
imp 24472 89
= 7 24430
imp 24474 89
all 24475
imp 24476 89
+ 24435 5
= 9712 24478
imp 24479 89
all 24480
imp 24481 89
imp 24482 89
imp 24477 24483
imp 24484 89
imp 24485 89
imp 24473 24486
imp 24487 89
imp 24488 89
imp 24461 24489
imp 24490 89
imp 24491 1372
imp 24449 24492
all 24493
all 24494
all 24495
all 24496
all 24497
all 24498
= 10000 1274
imp 24500 89
all 24501
imp 24502 89
imp 24503 89
imp 1272 24504
imp 24505 89
= 10000 1291
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
imp 1289 24511
imp 24512 89
= 10000 1308
imp 24514 89
all 24515
imp 24516 89
imp 24517 89
imp 1306 24518
imp 24519 89
imp 24520 89
imp 24513 24521
imp 24522 89
imp 24523 89
imp 24506 24524
imp 24525 89
= 10000 1326
imp 24527 89
all 24528
imp 24529 89
imp 24530 89
imp 1325 24531
imp 24532 89
= 10000 1338
imp 24534 89
all 24535
imp 24536 89
imp 24537 89
imp 1337 24538
imp 24539 89
= 10000 1350
imp 24541 89
all 24542
imp 24543 89
imp 24544 89
imp 1349 24545
imp 24546 89
imp 24547 89
imp 24540 24548
imp 24549 89
imp 24550 89
imp 24533 24551
imp 24552 89
imp 24553 1372
imp 24526 24554
all 24555
all 24556
all 24557
all 24558
all 24559
all 24560
all 24561
spec 1382 739 3952
spec 24562 690 24563
spec 24499 519 24564
spec 24398 17 24565
spec 24293 5 24566
spec 24186 1 24567
spec 24076 512 24568
spec 23979 364 24569
spec 23875 127 24570
mp 23536 24571 3952
mp 23797 24572 3952
mp 23545 23755 24573
intro 24574
subst 1578 112 519 3952 3952
mp 23536 24575 24576
mp 2165 3952 24577
intro 24578
mp 22071 23522 24579
intro 24580
dne 24581
intro 24582
intro 24583
gen 24584
gen 24585
gen 24586
gen 24587
intro 24588
intro 24589
intro 24590
intro 24591
gen 24592
gen 24593
gen 24594
gen 24595
gen 24596
gen 24597
gen 24598
gen 24599
mp 2983 22069 24600
intro 24601
imp 2425 89
= 12961 127
imp 24604 89
all 24605
imp 5267 89
= 8 364
imp 24608 89
all 24609
imp 24610 89
imp 24607 24611
spec 776 112 3952
spec 24612 364 24613
mp 24603 24614 3952
imp 18536 21290
= 562 1559
imp 24617 89
all 24618
imp 24619 89
+ 1564 127
= 861 24621
imp 24622 89
all 24623
imp 24624 89
imp 24625 89
imp 24620 24626
imp 24627 89
imp 24628 89
imp 1692 24629
imp 24630 89
imp 24631 89
imp 1679 24632
imp 24633 89
imp 24634 89
imp 19930 24635
imp 24636 89
imp 24637 89
all 24638
imp 24639 89
imp 18536 24640
imp 18569 24641
all 24642
= 3749 1728
imp 24644 89
all 24645
imp 24646 89
+ 1734 690
= 1733 24648
imp 24649 89
all 24650
imp 24651 89
imp 24652 89
imp 24647 24653
imp 24654 89
imp 24655 1776
imp 24656 89
imp 24657 89
imp 21761 24658
imp 24659 89
imp 24660 89
all 24661
imp 24662 89
= 1265 1759
imp 24664 89
all 24665
imp 24666 89
+ 1764 512
= 1733 24668
imp 24669 89
all 24670
imp 24671 89
imp 24672 89
imp 24667 24673
imp 24674 89
imp 24675 89
imp 1808 24676
imp 24677 89
imp 24678 89
imp 1796 24679
imp 24680 89
imp 24681 89
imp 21761 24682
imp 24683 89
imp 24684 89
all 24685
imp 24686 89
imp 24687 89
imp 24663 24688
imp 24689 89
imp 24690 89
all 24691
imp 24692 89
imp 18569 24693
imp 21757 24694
all 24695
all 24696
imp 24697 89
imp 24643 24698
imp 24699 89
imp 24700 89
imp 24616 24701
imp 24702 89
imp 18736 21291
imp 2013 2311
imp 24705 89
imp 24706 89
imp 1998 24707
imp 24708 89
imp 24709 89
imp 423 24710
imp 24711 89
imp 24712 89
all 24713
imp 24714 89
imp 18736 24715
imp 18745 24716
all 24717
= 4250 2045
imp 24719 89
all 24720
imp 24721 89
+ 2051 739
= 2050 24723
imp 24724 89
all 24725
imp 24726 89
imp 24727 89
imp 24722 24728
imp 24729 89
imp 24730 2093
imp 24731 89
imp 24732 89
imp 1395 24733
imp 24734 89
imp 24735 89
all 24736
imp 24737 89
= 1726 2076
imp 24739 89
all 24740
imp 24741 89
+ 2081 519
= 2050 24743
imp 24744 89
all 24745
imp 24746 89
imp 24747 89
imp 24742 24748
imp 24749 89
imp 24750 89
imp 2125 24751
imp 24752 89
imp 24753 89
imp 2113 24754
imp 24755 89
imp 24756 89
imp 1395 24757
imp 24758 89
imp 24759 89
all 24760
imp 24761 89
imp 24762 89
imp 24738 24763
imp 24764 89
imp 24765 89
all 24766
imp 24767 89
imp 18745 24768
imp 21869 24769
all 24770
all 24771
imp 24772 89
imp 24718 24773
imp 24774 89
imp 24775 89
imp 24704 24776
imp 24777 89
= 562 1759
imp 24779 89
all 24780
imp 24781 89
+ 1764 127
= 1733 24783
imp 24784 89
all 24785
imp 24786 89
imp 24787 89
imp 24782 24788
imp 24789 89
imp 24790 89
imp 3062 24791
imp 24792 89
imp 24793 89
imp 3050 24794
imp 24795 89
imp 24796 89
imp 423 24797
imp 24798 89
imp 24799 89
all 24800
imp 24801 89
imp 18536 24802
imp 18569 24803
all 24804
imp 1395 22167
imp 24806 89
imp 24807 89
all 24808
imp 24809 89
= 1265 3121
imp 24811 89
all 24812
imp 24813 89
+ 3126 512
= 2528 24815
imp 24816 89
all 24817
imp 24818 89
imp 24819 89
imp 24814 24820
imp 24821 89
imp 24822 89
imp 3170 24823
imp 24824 89
imp 24825 89
imp 3158 24826
imp 24827 89
imp 24828 89
imp 1395 24829
imp 24830 89
imp 24831 89
all 24832
imp 24833 89
imp 24834 89
imp 24810 24835
imp 24836 89
imp 24837 89
all 24838
imp 24839 89
imp 18569 24840
imp 21757 24841
all 24842
all 24843
imp 24844 89
imp 24805 24845
imp 24846 89
imp 24847 89
imp 24616 24848
imp 24849 89
= 8 512
imp 24851 89
all 24852
imp 24853 89
+ 12310 17
s 24855
* 24856 798
s 24857
= 7 24858
imp 24859 89
all 24860
imp 24861 89
* 1 24858
+ 24863 5
= 861 24864
imp 24865 89
all 24866
imp 24867 89
imp 24868 89
imp 24862 24869
imp 24870 89
imp 9026 24871
imp 1015 24872
all 24873
all 24874
= 169 12310
imp 24876 89
all 24877
imp 24878 89
+ 12425 17
s 24880
* 24881 861
s 24882
= 7 24883
imp 24884 89
all 24885
imp 24886 89
* 1 24883
+ 24888 5
= 1098 24889
imp 24890 89
all 24891
imp 24892 89
imp 24893 89
imp 24887 24894
imp 24895 89
imp 9067 24896
imp 24879 24897
all 24898
all 24899
= 25 519
imp 24901 89
all 24902
imp 24903 89
imp 18736 4808
imp 6477 2519
imp 24906 89
imp 24907 89
all 24908
imp 24909 89
imp 18736 24910
imp 18745 24911
all 24912
imp 1667 22281
imp 24914 89
imp 24915 89
all 24916
imp 24917 89
imp 1667 2629
imp 24919 89
imp 24920 89
all 24921
imp 24922 89
imp 24923 89
imp 24918 24924
imp 24925 89
imp 24926 89
all 24927
imp 24928 89
imp 18745 24929
imp 21869 24930
all 24931
all 24932
imp 24933 89
imp 24913 24934
imp 24935 89
imp 24936 89
imp 24905 24937
imp 24938 89
+ 798 127
= 7 24940
imp 24941 89
all 24942
imp 24943 89
imp 24944 2035
imp 24945 89
imp 24946 89
all 24947
imp 24948 89
imp 18736 24949
imp 18745 24950
all 24951
+ 1098 512
= 7 24953
imp 24954 89
all 24955
imp 24956 89
imp 24957 24733
imp 24958 89
imp 24959 89
all 24960
imp 24961 89
imp 24957 2144
imp 24963 89
imp 24964 89
all 24965
imp 24966 89
imp 24967 89
imp 24962 24968
imp 24969 89
imp 24970 89
all 24971
imp 24972 89
imp 18745 24973
imp 21869 24974
all 24975
all 24976
imp 24977 89
imp 24952 24978
imp 24979 89
imp 24980 89
imp 24905 24981
imp 24982 89
imp 24939 24983
imp 24904 24984
imp 24900 24985
+ 12541 17
s 24987
* 24988 1098
s 24989
= 7 24990
imp 24991 89
all 24992
imp 24993 89
* 1 24990
+ 24995 5
= 1733 24996
imp 24997 89
all 24998
imp 24999 89
imp 25000 89
imp 24994 25001
imp 25002 89
imp 14174 25003
imp 22079 25004
all 25005
all 25006
= 113 690
imp 25008 89
all 25009
imp 25010 89
imp 21294 1661
imp 1395 11138
imp 25013 89
imp 25014 89
all 25015
imp 25016 89
imp 1660 25017
imp 21298 25018
all 25019
= 519 6
= 4902 11148
imp 25022 89
all 25023
imp 25024 89
+ 11153 798
= 9712 25026
imp 25027 89
all 25028
imp 25029 89
imp 25030 89
imp 25025 25031
imp 25032 89
imp 25033 11195
imp 25034 89
imp 25035 89
imp 19930 25036
imp 25037 89
imp 25038 89
all 25039
imp 25040 89
imp 19930 11246
imp 25042 89
imp 25043 89
all 25044
imp 25045 89
imp 25046 89
imp 25041 25047
imp 25048 89
imp 25049 89
all 25050
imp 25051 89
imp 1663 25052
imp 25021 25053
all 25054
all 25055
imp 25056 89
imp 25020 25057
imp 25058 89
imp 25059 89
imp 25012 25060
imp 25061 89
+ 861 364
= 7 25063
imp 25064 89
all 25065
imp 25066 89
imp 25067 3081
imp 25068 89
imp 25069 89
all 25070
imp 25071 89
imp 1660 25072
imp 21298 25073
all 25074
+ 1733 519
= 7 25076
imp 25077 89
all 25078
imp 25079 89
= 4902 3091
imp 25081 89
all 25082
imp 25083 89
+ 3096 798
= 2528 25085
imp 25086 89
all 25087
imp 25088 89
imp 25089 89
imp 25084 25090
imp 25091 89
imp 25092 3138
imp 25093 89
imp 25094 89
imp 25080 25095
imp 25096 89
imp 25097 89
all 25098
imp 25099 89
imp 25080 3189
imp 25101 89
imp 25102 89
all 25103
imp 25104 89
imp 25105 89
imp 25100 25106
imp 25107 89
imp 25108 89
all 25109
imp 25110 89
imp 1663 25111
imp 25021 25112
all 25113
all 25114
imp 25115 89
imp 25075 25116
imp 25117 89
imp 25118 89
imp 25012 25119
imp 25120 89
imp 25062 25121
imp 25011 25122
imp 25007 25123
all 25124
+ 22197 17
s 25126
* 25127 1733
s 25128
= 7 25129
imp 25130 89
all 25131
imp 25132 89
* 1 25129
+ 25134 5
= 2050 25135
imp 25136 89
all 25137
imp 25138 89
imp 25139 89
imp 25133 25140
imp 25141 89
imp 14612 25142
imp 22087 25143
all 25144
all 25145
= 128 739
imp 25147 89
all 25148
imp 25149 89
imp 24957 2519
imp 25151 89
imp 25152 89
all 25153
imp 25154 89
imp 1660 25155
imp 1663 25156
all 25157
+ 2050 690
= 7 25159
imp 25160 89
all 25161
imp 25162 89
imp 25163 2581
imp 25164 89
imp 25165 89
all 25166
imp 25167 89
imp 25163 2629
imp 25169 89
imp 25170 89
all 25171
imp 25172 89
imp 25173 89
imp 25168 25174
imp 25175 89
imp 25176 89
all 25177
imp 25178 89
imp 1663 25179
imp 1720 25180
all 25181
all 25182
imp 25183 89
imp 25158 25184
imp 25185 89
imp 25186 89
imp 1662 25187
imp 25188 89
imp 11804 25189
imp 25150 25190
imp 25146 25191
all 25192
all 25193
+ 22312 17
s 25195
* 25196 2050
s 25197
= 7 25198
imp 25199 89
all 25200
imp 25201 89
* 1 25198
+ 25203 5
= 2528 25204
imp 25205 89
all 25206
imp 25207 89
imp 25208 89
imp 25202 25209
imp 25210 89
imp 14639 25211
imp 22201 25212
all 25213
all 25214
= 128 798
imp 25216 89
all 25217
imp 25218 89
+ 1733 512
= 7 25220
imp 25221 89
all 25222
imp 25223 89
imp 25224 11138
imp 25225 89
imp 25226 89
all 25227
imp 25228 89
imp 1660 25229
imp 1663 25230
all 25231
+ 2528 690
= 7 25233
imp 25234 89
all 25235
imp 25236 89
imp 25237 11198
imp 25238 89
imp 25239 89
all 25240
imp 25241 89
imp 25237 11246
imp 25243 89
imp 25244 89
all 25245
imp 25246 89
imp 25247 89
imp 25242 25248
imp 25249 89
imp 25250 89
all 25251
imp 25252 89
imp 1663 25253
imp 1720 25254
all 25255
all 25256
imp 25257 89
imp 25232 25258
imp 25259 89
imp 25260 89
imp 1662 25261
imp 25262 89
imp 15018 25263
imp 25219 25264
imp 25215 25265
all 25266
all 25267
all 25268
+ 22399 17
s 25270
* 25271 2528
s 25272
= 7 25273
imp 25274 89
all 25275
imp 25276 89
* 1 25273
+ 25278 5
= 2535 25279
imp 25280 89
all 25281
imp 25282 89
imp 25283 89
imp 25277 25284
imp 25285 89
imp 22418 25286
imp 854 25287
all 25288
all 25289
+ 2050 512
= 7 25291
imp 25292 89
all 25293
imp 25294 89
imp 25295 11675
imp 25296 89
imp 25297 89
all 25298
imp 25299 89
imp 1660 25300
imp 1663 25301
all 25302
+ 2535 690
= 7 25304
imp 25305 89
all 25306
imp 25307 89
imp 25308 11735
imp 25309 89
imp 25310 89
all 25311
imp 25312 89
imp 25308 11783
imp 25314 89
imp 25315 89
all 25316
imp 25317 89
imp 25318 89
imp 25313 25319
imp 25320 89
imp 25321 89
all 25322
imp 25323 89
imp 1663 25324
imp 1720 25325
all 25326
all 25327
imp 25328 89
imp 25303 25329
imp 25330 89
imp 25331 89
imp 1662 25332
imp 25333 89
imp 15417 25334
imp 1391 25335
imp 25290 25336
all 25337
all 25338
all 25339
all 25340
* 1109 2535
s 25342
= 7 25343
imp 25344 89
all 25345
imp 25346 89
* 1 25343
+ 25348 5
= 9712 25349
imp 25350 89
all 25351
imp 25352 89
imp 25353 89
imp 25347 25354
imp 25355 89
imp 22447 25356
imp 854 25357
all 25358
all 25359
imp 2170 14889
imp 25361 89
imp 25362 89
all 25363
imp 25364 89
imp 1660 25365
imp 1663 25366
all 25367
imp 2226 14949
imp 25369 89
imp 25370 89
all 25371
imp 25372 89
imp 2226 14997
imp 25374 89
imp 25375 89
all 25376
imp 25377 89
imp 25378 89
imp 25373 25379
imp 25380 89
imp 25381 89
all 25382
imp 25383 89
imp 1663 25384
imp 1720 25385
all 25386
all 25387
imp 25388 89
imp 25368 25389
imp 25390 89
imp 25391 89
imp 1662 25392
imp 25393 89
imp 15674 25394
imp 1391 25395
imp 25360 25396
all 25397
all 25398
all 25399
all 25400
all 25401
= 10000 1117
imp 25403 89
all 25404
imp 25405 89
imp 25406 89
imp 1115 25407
imp 25408 89
imp 22473 25409
imp 854 25410
all 25411
all 25412
= 10000 2175
imp 25414 89
all 25415
imp 25416 89
imp 25417 89
imp 2174 25418
imp 25419 89
= 10000 2187
imp 25421 89
all 25422
imp 25423 89
imp 25424 89
imp 2186 25425
imp 25426 89
= 10000 2199
imp 25428 89
all 25429
imp 25430 89
imp 25431 89
imp 2198 25432
imp 25433 89
imp 25434 89
imp 25427 25435
imp 25436 89
imp 25437 89
imp 25420 25438
imp 25439 89
imp 25440 89
imp 2170 25441
imp 25442 89
imp 25443 89
all 25444
imp 25445 89
imp 1660 25446
imp 1663 25447
all 25448
= 10736 2231
imp 25450 89
all 25451
imp 25452 89
imp 25453 89
imp 2230 25454
imp 25455 89
= 10736 2243
imp 25457 89
all 25458
imp 25459 89
imp 25460 89
imp 2242 25461
imp 25462 89
= 10736 2255
imp 25464 89
all 25465
imp 25466 89
imp 25467 89
imp 2254 25468
imp 25469 89
imp 25470 89
imp 25463 25471
imp 25472 89
imp 25473 89
imp 25456 25474
imp 25475 89
imp 25476 89
imp 2226 25477
imp 25478 89
imp 25479 89
all 25480
imp 25481 89
= 10736 2279
imp 25483 89
all 25484
imp 25485 89
imp 25486 89
imp 2278 25487
imp 25488 89
= 10736 2291
imp 25490 89
all 25491
imp 25492 89
imp 25493 89
imp 2290 25494
imp 25495 89
= 10736 2303
imp 25497 89
all 25498
imp 25499 89
imp 25500 89
imp 2302 25501
imp 25502 89
imp 25503 89
imp 25496 25504
imp 25505 89
imp 25506 89
imp 25489 25507
imp 25508 89
imp 25509 89
imp 2226 25510
imp 25511 89
imp 25512 89
all 25513
imp 25514 89
imp 25515 89
imp 25482 25516
imp 25517 89
imp 25518 89
all 25519
imp 25520 89
imp 1663 25521
imp 1720 25522
all 25523
all 25524
imp 25525 89
imp 25449 25526
imp 25527 89
imp 25528 89
imp 1662 25529
imp 25530 89
imp 16040 25531
imp 1391 25532
imp 25413 25533
all 25534
all 25535
all 25536
all 25537
all 25538
all 25539
imp 22625 1124
imp 854 25541
all 25542
all 25543
imp 22801 2338
imp 1391 25545
imp 25544 25546
all 25547
all 25548
all 25549
all 25550
all 25551
all 25552
all 25553
= 15925 1100
imp 25555 89
all 25556
imp 25557 89
imp 25558 89
imp 1097 25559
imp 25560 89
imp 25561 1124
imp 854 25562
all 25563
all 25564
= 15925 1991
imp 25566 89
all 25567
imp 25568 89
imp 25569 89
imp 1989 25570
imp 25571 89
= 15925 2006
imp 25573 89
all 25574
imp 25575 89
imp 25576 89
imp 2004 25577
imp 25578 89
= 15925 2021
imp 25580 89
all 25581
imp 25582 89
imp 25583 89
imp 2019 25584
imp 25585 89
imp 25586 89
imp 25579 25587
imp 25588 89
imp 25589 89
imp 25572 25590
imp 25591 89
imp 25592 89
imp 1667 25593
imp 25594 89
imp 25595 89
all 25596
imp 25597 89
imp 1660 25598
imp 1663 25599
all 25600
= 22858 2052
imp 25602 89
all 25603
imp 25604 89
imp 25605 89
imp 2049 25606
imp 25607 89
= 22858 2067
imp 25609 89
all 25610
imp 25611 89
imp 25612 89
imp 2065 25613
imp 25614 89
= 22858 2082
imp 25616 89
all 25617
imp 25618 89
imp 25619 89
imp 2080 25620
imp 25621 89
imp 25622 89
imp 25615 25623
imp 25624 89
imp 25625 89
imp 25608 25626
imp 25627 89
imp 25628 89
imp 1724 25629
imp 25630 89
imp 25631 89
all 25632
imp 25633 89
= 22858 2106
imp 25635 89
all 25636
imp 25637 89
imp 25638 89
imp 2105 25639
imp 25640 89
= 22858 2118
imp 25642 89
all 25643
imp 25644 89
imp 25645 89
imp 2117 25646
imp 25647 89
= 22858 2130
imp 25649 89
all 25650
imp 25651 89
imp 25652 89
imp 2129 25653
imp 25654 89
imp 25655 89
imp 25648 25656
imp 25657 89
imp 25658 89
imp 25641 25659
imp 25660 89
imp 25661 89
imp 1724 25662
imp 25663 89
imp 25664 89
all 25665
imp 25666 89
imp 25667 89
imp 25634 25668
imp 25669 89
imp 25670 89
all 25671
imp 25672 89
imp 1663 25673
imp 1720 25674
all 25675
all 25676
imp 25677 89
imp 25601 25678
imp 25679 89
imp 25680 89
imp 1662 25681
imp 25682 89
imp 25683 2338
imp 1391 25684
imp 25565 25685
all 25686
all 25687
all 25688
all 25689
all 25690
all 25691
all 25692
all 25693
spec 2350 798 3952
spec 25694 739 25695
spec 25554 690 25696
spec 25540 519 25697
spec 25402 512 25698
spec 25341 364 25699
spec 25269 1 25700
spec 25194 112 25701
spec 25125 17 25702
spec 24986 5 25703
mp 24875 25704 3952
spec 5525 364 5527
mp 102 25706 5529
mp 1667 25707 3952
mp 24854 25705 25708
= 169 519
imp 25710 89
all 25711
imp 25712 89
* 19767 861
s 25714
= 1019 25715
imp 25716 89
all 25717
imp 25718 89
* 1 25715
+ 25720 364
= 1098 25721
imp 25722 89
all 25723
imp 25724 89
imp 25725 89
imp 25719 25726
imp 25727 89
* 19784 861
s 25729
= 562 25730
imp 25731 89
all 25732
imp 25733 89
* 1 25730
+ 25735 127
= 1098 25736
imp 25737 89
all 25738
imp 25739 89
imp 25740 89
imp 25734 25741
imp 25742 89
* 19801 861
s 25744
= 7 25745
imp 25746 89
all 25747
imp 25748 89
* 1 25745
+ 25750 5
= 1098 25751
imp 25752 89
all 25753
imp 25754 89
imp 25755 89
imp 25749 25756
imp 25757 89
imp 25758 89
imp 25743 25759
imp 25760 89
imp 25761 89
imp 25728 25762
imp 25763 89
imp 25764 24939
imp 25713 25765
* 13522 1098
s 25767
= 1265 25768
imp 25769 89
all 25770
imp 25771 89
* 1 25768
+ 25773 512
= 1733 25774
imp 25775 89
all 25776
imp 25777 89
imp 25778 89
imp 25772 25779
imp 25780 89
* 13539 1098
s 25782
= 169 25783
imp 25784 89
all 25785
imp 25786 89
* 1 25783
+ 25788 17
= 1733 25789
imp 25790 89
all 25791
imp 25792 89
imp 25793 89
imp 25787 25794
imp 25795 89
* 13556 1098
s 25797
= 7 25798
imp 25799 89
all 25800
imp 25801 89
* 1 25798
+ 25803 5
= 1733 25804
imp 25805 89
all 25806
imp 25807 89
imp 25808 89
imp 25802 25809
imp 25810 89
imp 25811 89
imp 25796 25812
imp 25813 89
imp 25814 89
imp 25781 25815
imp 25816 89
imp 25817 25062
imp 5450 25818
all 25819
= 562 798
imp 25821 89
all 25822
imp 25823 89
imp 25824 15019
all 25825
all 25826
all 25827
spec 25828 1 3952
spec 20191 112 25829
spec 25820 17 25830
spec 25766 5 25831
mp 1667 25832 3952
+ 519 5
* 849 25834
s 25835
* 25836 690
s 25837
= 562 25838
imp 25839 89
all 25840
imp 25841 89
* 1 25838
+ 25843 127
= 739 25844
imp 25845 89
all 25846
imp 25847 89
imp 25848 89
imp 25842 25849
imp 25850 89
+ 25835 51
s 25852
* 25853 690
s 25854
= 665 25855
imp 25856 89
all 25857
imp 25858 89
* 1 25855
+ 25860 112
= 739 25861
imp 25862 89
all 25863
imp 25864 89
imp 25865 89
imp 25859 25866
imp 25867 89
+ 25835 848
s 25869
* 25870 690
s 25871
= 169 25872
imp 25873 89
all 25874
imp 25875 89
* 1 25872
+ 25877 17
= 739 25878
imp 25879 89
all 25880
imp 25881 89
imp 25882 89
imp 25876 25883
imp 25884 89
imp 25885 89
imp 25868 25886
imp 25887 89
imp 25888 89
imp 25851 25889
imp 25890 89
* 849 13051
s 25892
* 25893 739
s 25894
= 1019 25895
imp 25896 89
all 25897
imp 25898 89
* 1 25895
+ 25900 364
= 798 25901
imp 25902 89
all 25903
imp 25904 89
imp 25905 89
imp 25899 25906
imp 25907 89
+ 25892 51
s 25909
* 25910 739
s 25911
= 562 25912
imp 25913 89
all 25914
imp 25915 89
* 1 25912
+ 25917 127
= 798 25918
imp 25919 89
all 25920
imp 25921 89
imp 25922 89
imp 25916 25923
imp 25924 89
+ 25892 848
s 25926
* 25927 739
s 25928
= 7 25929
imp 25930 89
all 25931
imp 25932 89
* 1 25929
+ 25934 5
= 798 25935
imp 25936 89
all 25937
imp 25938 89
imp 25939 89
imp 25933 25940
imp 25941 89
imp 25942 89
imp 25925 25943
imp 25944 89
imp 25945 89
imp 25908 25946
imp 25947 89
imp 25948 25764
imp 25713 25949
imp 24900 25950
+ 739 112
* 849 25952
s 25953
* 25954 798
s 25955
= 1265 25956
imp 25957 89
all 25958
imp 25959 89
* 1 25956
+ 25961 512
= 861 25962
imp 25963 89
all 25964
imp 25965 89
imp 25966 89
imp 25960 25967
imp 25968 89
+ 25953 51
s 25970
* 25971 798
s 25972
= 169 25973
imp 25974 89
all 25975
imp 25976 89
* 1 25973
+ 25978 17
= 861 25979
imp 25980 89
all 25981
imp 25982 89
imp 25983 89
imp 25977 25984
imp 25985 89
+ 25953 848
s 25987
* 25988 798
s 25989
= 7 25990
imp 25991 89
all 25992
imp 25993 89
* 1 25990
+ 25995 5
= 861 25996
imp 25997 89
all 25998
imp 25999 89
imp 26000 89
imp 25994 26001
imp 26002 89
imp 26003 89
imp 25986 26004
imp 26005 89
imp 26006 89
imp 25969 26007
imp 26008 89
imp 26009 25817
imp 5450 26010
imp 25007 26011
all 26012
* 849 24940
s 26014
* 26015 861
s 26016
= 665 26017
imp 26018 89
all 26019
imp 26020 89
* 1 26017
+ 26022 112
= 1098 26023
imp 26024 89
all 26025
imp 26026 89
imp 26027 89
imp 26021 26028
imp 26029 89
+ 26014 51
s 26031
* 26032 861
s 26033
= 169 26034
imp 26035 89
all 26036
imp 26037 89
* 1 26034
+ 26039 17
= 1098 26040
imp 26041 89
all 26042
imp 26043 89
imp 26044 89
imp 26038 26045
imp 26046 89
+ 26014 848
s 26048
* 26049 861
s 26050
= 7 26051
imp 26052 89
all 26053
imp 26054 89
* 1 26051
+ 26056 5
= 1098 26057
imp 26058 89
all 26059
imp 26060 89
imp 26061 89
imp 26055 26062
imp 26063 89
imp 26064 89
imp 26047 26065
imp 26066 89
imp 26067 89
imp 26030 26068
imp 26069 89
imp 26070 11632
imp 2987 26071
imp 25146 26072
all 26073
all 26074
+ 861 127
* 849 26076
s 26077
* 26078 1098
s 26079
= 665 26080
imp 26081 89
all 26082
imp 26083 89
* 1 26080
+ 26085 112
= 1733 26086
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
imp 26084 26091
imp 26092 89
+ 26077 51
s 26094
* 26095 1098
s 26096
= 169 26097
imp 26098 89
all 26099
imp 26100 89
* 1 26097
+ 26102 17
= 1733 26103
imp 26104 89
all 26105
imp 26106 89
imp 26107 89
imp 26101 26108
imp 26109 89
+ 26077 848
s 26111
* 26112 1098
s 26113
= 7 26114
imp 26115 89
all 26116
imp 26117 89
* 1 26114
+ 26119 5
= 1733 26120
imp 26121 89
all 26122
imp 26123 89
imp 26124 89
imp 26118 26125
imp 26126 89
imp 26127 89
imp 26110 26128
imp 26129 89
imp 26130 89
imp 26093 26131
imp 26132 89
imp 26133 14694
imp 25824 26134
imp 25215 26135
all 26136
all 26137
all 26138
+ 1098 127
* 849 26140
s 26141
* 26142 1733
s 26143
= 665 26144
imp 26145 89
all 26146
imp 26147 89
* 1 26144
+ 26149 112
= 2050 26150
imp 26151 89
all 26152
imp 26153 89
imp 26154 89
imp 26148 26155
imp 26156 89
+ 26141 51
s 26158
* 26159 1733
s 26160
= 169 26161
imp 26162 89
all 26163
imp 26164 89
* 1 26161
+ 26166 17
= 2050 26167
imp 26168 89
all 26169
imp 26170 89
imp 26171 89
imp 26165 26172
imp 26173 89
+ 26141 848
s 26175
* 26176 1733
s 26177
= 7 26178
imp 26179 89
all 26180
imp 26181 89
* 1 26178
+ 26183 5
= 2050 26184
imp 26185 89
all 26186
imp 26187 89
imp 26188 89
imp 26182 26189
imp 26190 89
imp 26191 89
imp 26174 26192
imp 26193 89
imp 26194 89
imp 26157 26195
imp 26196 89
imp 26197 15245
imp 878 26198
imp 25290 26199
all 26200
all 26201
all 26202
all 26203
* 1182 2050
s 26205
= 665 26206
imp 26207 89
all 26208
imp 26209 89
* 1 26206
+ 26211 112
= 2528 26212
imp 26213 89
all 26214
imp 26215 89
imp 26216 89
imp 26210 26217
imp 26218 89
* 1199 2050
s 26220
= 169 26221
imp 26222 89
all 26223
imp 26224 89
* 1 26221
+ 26226 17
= 2528 26227
imp 26228 89
all 26229
imp 26230 89
imp 26231 89
imp 26225 26232
imp 26233 89
* 1216 2050
s 26235
= 7 26236
imp 26237 89
all 26238
imp 26239 89
* 1 26236
+ 26241 5
= 2528 26242
imp 26243 89
all 26244
imp 26245 89
imp 26246 89
imp 26240 26247
imp 26248 89
imp 26249 89
imp 26234 26250
imp 26251 89
imp 26252 89
imp 26219 26253
imp 26254 89
imp 26255 15501
imp 878 26256
imp 25360 26257
all 26258
all 26259
all 26260
all 26261
all 26262
= 2535 1190
imp 26264 89
all 26265
imp 26266 89
imp 26267 89
imp 1188 26268
imp 26269 89
= 2535 1207
imp 26271 89
all 26272
imp 26273 89
imp 26274 89
imp 1205 26275
imp 26276 89
= 2535 1224
imp 26278 89
all 26279
imp 26280 89
imp 26281 89
imp 1222 26282
imp 26283 89
imp 26284 89
imp 26277 26285
imp 26286 89
imp 26287 89
imp 26270 26288
imp 26289 89
imp 26290 15867
imp 878 26291
imp 25413 26292
all 26293
all 26294
all 26295
all 26296
all 26297
all 26298
imp 1237 23443
imp 878 26300
imp 25544 26301
all 26302
all 26303
all 26304
all 26305
all 26306
all 26307
all 26308
= 10736 1136
imp 26310 89
all 26311
imp 26312 89
imp 26313 89
imp 1134 26314
imp 26315 89
= 10736 1151
imp 26317 89
all 26318
imp 26319 89
imp 26320 89
imp 1149 26321
imp 26322 89
= 10736 1166
imp 26324 89
all 26325
imp 26326 89
imp 26327 89
imp 1164 26328
imp 26329 89
imp 26330 89
imp 26323 26331
imp 26332 89
imp 26333 89
imp 26316 26334
imp 26335 89
imp 1237 26336
imp 878 26337
imp 25565 26338
all 26339
all 26340
all 26341
all 26342
all 26343
all 26344
all 26345
all 26346
spec 1262 798 3952
spec 26347 739 26348
spec 26309 690 26349
spec 26299 519 26350
spec 26263 512 26351
spec 26204 364 26352
spec 26139 1 26353
spec 26075 112 26354
spec 26013 17 26355
spec 25951 5 26356
mp 24875 26357 3952
mp 1667 26358 3952
= 1019 1399
imp 26360 89
all 26361
imp 26362 89
+ 1404 364
= 798 26364
imp 26365 89
all 26366
imp 26367 89
imp 26368 89
imp 26363 26369
imp 26370 89
= 562 1416
imp 26372 89
all 26373
imp 26374 89
+ 1421 127
= 798 26376
imp 26377 89
all 26378
imp 26379 89
imp 26380 89
imp 26375 26381
imp 26382 89
imp 26383 2207
imp 26384 89
imp 26385 89
imp 26371 26386
imp 26387 89
= 1 25834
refl 12961
law 26390
subst 26389 12961 127 3952 26391
subst 26388 127 12961 26392 3952
mp 25891 26359 26393
mp 1578 25833 26394
mp 24850 25709 26395
subst 24778 12961 127 3952 26396
intro 26397
+ 5 519
s 26399
+ 26400 1
+ 512 519
= 26401 26402
imp 26403 89
all 26404
imp 26405 89
s 18
+ 26407 1
= 26408 25834
imp 26409 89
all 26410
imp 26411 89
imp 26412 25713
spec 790 1 3952
spec 789 364 26414
spec 26413 512 26415
+ 17 690
s 26417
+ 26418 1
= 26419 5
imp 26420 89
all 26421
imp 26422 89
+ 364 512
+ 1 519
= 22321 26425
spec 15 512 3952
spec 26426 364 26427
+ 690 519
= 7 26429
imp 26430 89
all 26431
imp 26432 89
+ 1 512
= 364 1
spec 26426 1 26427
subst 26435 12961 26434 26436 26392
subst 26433 127 26434 26437 3952
subst 26423 2663 26424 26428 26438
mp 26406 26416 26439
mp 1667 26398 26440
mp 24703 3952 26441
intro 26442
gen 26443
mp 24606 24615 26444
intro 26445
dne 26446
mp 2752 3952 26447
intro 26448
= 128 512
imp 26450 89
all 26451
imp 26452 89
imp 9067 807
imp 1015 26454
all 26455
all 26456
imp 14174 870
imp 24879 26458
all 26459
all 26460
= 4569 519
imp 26462 89
all 26463
imp 26464 89
imp 19930 1711
imp 26466 89
imp 26467 89
all 26468
imp 26469 89
imp 18536 26470
imp 18569 26471
all 26472
imp 21761 1827
imp 26474 89
imp 26475 89
all 26476
imp 26477 89
imp 26478 89
imp 24663 26479
imp 26480 89
imp 26481 89
all 26482
imp 26483 89
imp 18569 26484
imp 21757 26485
all 26486
all 26487
imp 26488 89
imp 26473 26489
imp 26490 89
imp 26491 89
imp 21748 26492
imp 26493 89
imp 22144 26494
imp 26465 26495
imp 26461 26496
imp 14612 1107
imp 22079 26498
all 26499
all 26500
= 12961 690
imp 26502 89
all 26503
imp 26504 89
imp 1724 2035
imp 26506 89
imp 26507 89
all 26508
imp 26509 89
imp 1660 26510
imp 18745 26511
all 26512
imp 21873 24733
imp 26514 89
imp 26515 89
all 26516
imp 26517 89
imp 21873 2144
imp 26519 89
imp 26520 89
all 26521
imp 26522 89
imp 26523 89
imp 26518 26524
imp 26525 89
imp 26526 89
all 26527
imp 26528 89
imp 1663 26529
imp 21869 26530
all 26531
all 26532
imp 26533 89
imp 26513 26534
imp 26535 89
imp 26536 89
imp 21860 26537
imp 26538 89
imp 22258 26539
imp 26505 26540
imp 26501 26541
all 26542
imp 14639 9026
imp 22087 26544
all 26545
all 26546
= 22321 739
imp 26548 89
all 26549
imp 26550 89
imp 21761 3081
imp 26552 89
imp 26553 89
all 26554
imp 26555 89
imp 1660 26556
imp 1663 26557
all 26558
imp 21984 3141
imp 26560 89
imp 26561 89
all 26562
imp 26563 89
imp 21984 3189
imp 26565 89
imp 26566 89
all 26567
imp 26568 89
imp 26569 89
imp 26564 26570
imp 26571 89
imp 26572 89
all 26573
imp 26574 89
imp 1663 26575
imp 1720 26576
all 26577
all 26578
imp 26579 89
imp 26559 26580
imp 26581 89
imp 26582 89
imp 1662 26583
imp 26584 89
imp 22359 26585
imp 26551 26586
imp 26547 26587
all 26588
all 26589
imp 22418 9067
imp 22201 26591
all 26592
all 26593
imp 15417 2650
imp 25219 26595
imp 26594 26596
all 26597
all 26598
all 26599
imp 22447 14174
imp 854 26601
all 26602
all 26603
imp 15674 11267
imp 1391 26605
imp 26604 26606
all 26607
all 26608
all 26609
all 26610
= 2535 741
imp 26612 89
all 26613
imp 26614 89
imp 26615 89
imp 738 26616
imp 26617 89
imp 22473 26618
imp 854 26619
all 26620
all 26621
= 2535 1853
imp 26623 89
all 26624
imp 26625 89
imp 26626 89
imp 1852 26627
imp 26628 89
= 2535 1865
imp 26630 89
all 26631
imp 26632 89
imp 26633 89
imp 1864 26634
imp 26635 89
= 2535 1877
imp 26637 89
all 26638
imp 26639 89
imp 26640 89
imp 1876 26641
imp 26642 89
imp 26643 89
imp 26636 26644
imp 26645 89
imp 26646 89
imp 26629 26647
imp 26648 89
imp 26649 89
imp 1667 26650
imp 26651 89
imp 26652 89
all 26653
imp 26654 89
imp 1660 26655
imp 1663 26656
all 26657
= 10000 1904
imp 26659 89
all 26660
imp 26661 89
imp 26662 89
imp 1903 26663
imp 26664 89
= 10000 1550
imp 26666 89
all 26667
imp 26668 89
imp 26669 89
imp 1548 26670
imp 26671 89
= 10000 1565
imp 26673 89
all 26674
imp 26675 89
imp 26676 89
imp 1563 26677
imp 26678 89
imp 26679 89
imp 26672 26680
imp 26681 89
imp 26682 89
imp 26665 26683
imp 26684 89
imp 26685 89
imp 1724 26686
imp 26687 89
imp 26688 89
all 26689
imp 26690 89
= 10000 1535
imp 26692 89
all 26693
imp 26694 89
imp 26695 89
imp 1533 26696
imp 26697 89
= 10000 1924
imp 26699 89
all 26700
imp 26701 89
imp 26702 89
imp 1923 26703
imp 26704 89
= 10000 1936
imp 26706 89
all 26707
imp 26708 89
imp 26709 89
imp 1935 26710
imp 26711 89
imp 26712 89
imp 26705 26713
imp 26714 89
imp 26715 89
imp 26698 26716
imp 26717 89
imp 26718 89
imp 1724 26719
imp 26720 89
imp 26721 89
all 26722
imp 26723 89
imp 26724 89
imp 26691 26725
imp 26726 89
imp 26727 89
all 26728
imp 26729 89
imp 1663 26730
imp 1720 26731
all 26732
all 26733
imp 26734 89
imp 26658 26735
imp 26736 89
imp 26737 89
imp 1662 26738
imp 26739 89
imp 16040 26740
imp 1391 26741
imp 26622 26742
all 26743
all 26744
all 26745
all 26746
all 26747
spec 22810 519 22952
spec 26748 512 26749
spec 26611 364 26750
spec 26600 112 26751
spec 26590 17 26752
spec 26543 5 26753
spec 26497 1 26754
mp 26457 26755 3952
spec 22974 364 22987
mp 22964 26757 22989
mp 2425 26758 3952
mp 26453 26756 26759
= 1019 519
imp 26761 89
all 26762
imp 26763 89
imp 26764 23048
= 1265 690
imp 26766 89
all 26767
imp 26768 89
imp 26769 23105
all 26770
= 1726 739
imp 26772 89
all 26773
imp 26774 89
imp 26775 23163
all 26776
all 26777
imp 25824 15418
all 26779
all 26780
all 26781
spec 26782 112 3952
spec 26778 17 26783
spec 26771 5 26784
spec 26765 1 26785
mp 2425 26786 3952
* 13727 690
s 26788
= 562 26789
imp 26790 89
all 26791
imp 26792 89
* 1 26789
+ 26794 127
= 739 26795
imp 26796 89
all 26797
imp 26798 89
imp 26799 89
imp 26793 26800
imp 26801 89
* 13744 690
s 26803
= 665 26804
imp 26805 89
all 26806
imp 26807 89
* 1 26804
+ 26809 112
= 739 26810
imp 26811 89
all 26812
imp 26813 89
imp 26814 89
imp 26808 26815
imp 26816 89
* 13761 690
s 26818
= 7 26819
imp 26820 89
all 26821
imp 26822 89
* 1 26819
+ 26824 5
= 739 26825
imp 26826 89
all 26827
imp 26828 89
imp 26829 89
imp 26823 26830
imp 26831 89
imp 26832 89
imp 26817 26833
imp 26834 89
imp 26835 89
imp 26802 26836
imp 26837 89
imp 26838 23047
imp 26764 26839
imp 26461 26840
* 1021 739
s 26842
= 1019 26843
imp 26844 89
all 26845
imp 26846 89
* 1 26843
+ 26848 364
= 798 26849
imp 26850 89
all 26851
imp 26852 89
imp 26853 89
imp 26847 26854
imp 26855 89
* 1038 739
s 26857
= 169 26858
imp 26859 89
all 26860
imp 26861 89
* 1 26858
+ 26863 17
= 798 26864
imp 26865 89
all 26866
imp 26867 89
imp 26868 89
imp 26862 26869
imp 26870 89
* 1055 739
s 26872
= 7 26873
imp 26874 89
all 26875
imp 26876 89
* 1 26873
+ 26878 5
= 798 26879
imp 26880 89
all 26881
imp 26882 89
imp 26883 89
imp 26877 26884
imp 26885 89
imp 26886 89
imp 26871 26887
imp 26888 89
imp 26889 89
imp 26856 26890
imp 26891 89
imp 26892 23104
imp 26769 26893
imp 26501 26894
all 26895
* 1266 798
s 26897
= 665 26898
imp 26899 89
all 26900
imp 26901 89
* 1 26898
+ 26903 112
= 861 26904
imp 26905 89
all 26906
imp 26907 89
imp 26908 89
imp 26902 26909
imp 26910 89
* 1283 798
s 26912
= 169 26913
imp 26914 89
all 26915
imp 26916 89
* 1 26913
+ 26918 17
= 861 26919
imp 26920 89
all 26921
imp 26922 89
imp 26923 89
imp 26917 26924
imp 26925 89
* 1300 798
s 26927
= 7 26928
imp 26929 89
all 26930
imp 26931 89
* 1 26928
+ 26933 5
= 861 26934
imp 26935 89
all 26936
imp 26937 89
imp 26938 89
imp 26932 26939
imp 26940 89
imp 26941 89
imp 26926 26942
imp 26943 89
imp 26944 89
imp 26911 26945
imp 26946 89
imp 26947 23162
imp 26775 26948
imp 26547 26949
all 26950
all 26951
imp 2476 15245
imp 25824 26953
imp 26594 26954
all 26955
all 26956
all 26957
imp 11095 15501
imp 878 26959
imp 26604 26960
all 26961
all 26962
all 26963
all 26964
= 2050 943
imp 26966 89
all 26967
imp 26968 89
imp 26969 89
imp 941 26970
imp 26971 89
= 2050 958
imp 26973 89
all 26974
imp 26975 89
imp 26976 89
imp 956 26977
imp 26978 89
= 2050 973
imp 26980 89
all 26981
imp 26982 89
imp 26983 89
imp 971 26984
imp 26985 89
imp 26986 89
imp 26979 26987
imp 26988 89
imp 26989 89
imp 26972 26990
imp 26991 89
imp 26992 15867
imp 878 26993
imp 26622 26994
all 26995
all 26996
all 26997
all 26998
all 26999
spec 23452 519 23491
spec 27000 512 27001
spec 26965 364 27002
spec 26958 112 27003
spec 26952 17 27004
spec 26896 5 27005
spec 26841 1 27006
mp 26457 27007 3952
mp 2425 27008 3952
mp 2718 27009 3952
mp 2476 26787 27010
mp 2650 26760 27011
mp 2752 3952 27012
intro 27013
mp 24603 26449 27014
intro 27015
dne 27016
intro 27017
intro 27018
gen 27019
gen 27020
gen 27021
gen 27022
intro 27023
intro 27024
intro 27025
intro 27026
gen 27027
gen 27028
gen 27029
gen 27030
gen 27031
gen 27032
gen 27033
gen 27034
mp 2770 24602 27035
intro 27036
imp 1107 807
imp 1015 27038
all 27039
all 27040
= 4569 512
imp 27042 89
all 27043
imp 27044 89
imp 19930 2035
imp 27046 89
imp 27047 89
all 27048
imp 27049 89
imp 18536 27050
imp 18569 27051
all 27052
= 3749 2045
imp 27054 89
all 27055
imp 27056 89
+ 2051 690
= 2050 27058
imp 27059 89
all 27060
imp 27061 89
imp 27062 89
imp 27057 27063
imp 27064 89
imp 27065 2093
imp 27066 89
imp 27067 89
imp 21761 27068
imp 27069 89
imp 27070 89
all 27071
imp 27072 89
imp 21761 2144
imp 27074 89
imp 27075 89
all 27076
imp 27077 89
imp 27078 89
imp 27073 27079
imp 27080 89
imp 27081 89
all 27082
imp 27083 89
imp 18569 27084
imp 21757 27085
all 27086
all 27087
imp 27088 89
imp 27053 27089
imp 27090 89
imp 27091 89
imp 21748 27092
imp 27093 89
imp 19930 2213
imp 27095 89
imp 27096 89
all 27097
imp 27098 89
imp 18536 27099
imp 18569 27100
all 27101
= 3749 1985
imp 27103 89
all 27104
imp 27105 89
+ 1990 690
= 1098 27107
imp 27108 89
all 27109
imp 27110 89
imp 27111 89
imp 27106 27112
imp 27113 89
imp 27114 2266
imp 27115 89
imp 27116 89
imp 21761 27117
imp 27118 89
imp 27119 89
all 27120
imp 27121 89
imp 21761 2317
imp 27123 89
imp 27124 89
all 27125
imp 27126 89
imp 27127 89
imp 27122 27128
imp 27129 89
imp 27130 89
all 27131
imp 27132 89
imp 18569 27133
imp 21757 27134
all 27135
all 27136
imp 27137 89
imp 27102 27138
imp 27139 89
imp 27140 89
imp 21748 27141
imp 27142 89
imp 27094 27143
imp 27045 27144
imp 27041 27145
imp 9026 870
imp 24879 27147
all 27148
all 27149
= 12961 519
imp 27151 89
all 27152
imp 27153 89
imp 1724 3081
imp 27155 89
imp 27156 89
all 27157
imp 27158 89
imp 1660 27159
imp 18745 27160
all 27161
= 4250 3091
imp 27163 89
all 27164
imp 27165 89
+ 3096 739
= 2528 27167
imp 27168 89
all 27169
imp 27170 89
imp 27171 89
imp 27166 27172
imp 27173 89
imp 27174 3138
imp 27175 89
imp 27176 89
imp 21873 27177
imp 27178 89
imp 27179 89
all 27180
imp 27181 89
imp 21873 3189
imp 27183 89
imp 27184 89
all 27185
imp 27186 89
imp 27187 89
imp 27182 27188
imp 27189 89
imp 27190 89
all 27191
imp 27192 89
imp 1663 27193
imp 21869 27194
all 27195
all 27196
imp 27197 89
imp 27162 27198
imp 27199 89
imp 27200 89
imp 21860 27201
imp 27202 89
imp 1724 1711
imp 27204 89
imp 27205 89
all 27206
imp 27207 89
imp 1660 27208
imp 18745 27209
all 27210
= 4250 1728
imp 27212 89
all 27213
imp 27214 89
+ 1734 739
= 1733 27216
imp 27217 89
all 27218
imp 27219 89
imp 27220 89
imp 27215 27221
imp 27222 89
imp 27223 1776
imp 27224 89
imp 27225 89
imp 21873 27226
imp 27227 89
imp 27228 89
all 27229
imp 27230 89
imp 21873 1827
imp 27232 89
imp 27233 89
all 27234
imp 27235 89
imp 27236 89
imp 27231 27237
imp 27238 89
imp 27239 89
all 27240
imp 27241 89
imp 1663 27242
imp 21869 27243
all 27244
all 27245
imp 27246 89
imp 27211 27247
imp 27248 89
imp 27249 89
imp 21860 27250
imp 27251 89
imp 27203 27252
imp 27154 27253
imp 27150 27254
all 27255
= 22321 690
imp 27257 89
all 27258
imp 27259 89
imp 21761 2519
imp 27261 89
imp 27262 89
all 27263
imp 27264 89
imp 1660 27265
imp 1663 27266
all 27267
imp 21984 2581
imp 27269 89
imp 27270 89
all 27271
imp 27272 89
imp 21984 2629
imp 27274 89
imp 27275 89
all 27276
imp 27277 89
imp 27278 89
imp 27273 27279
imp 27280 89
imp 27281 89
all 27282
imp 27283 89
imp 1663 27284
imp 1720 27285
all 27286
all 27287
imp 27288 89
imp 27268 27289
imp 27290 89
imp 27291 89
imp 1662 27292
imp 27293 89
imp 21761 2035
imp 27295 89
imp 27296 89
all 27297
imp 27298 89
imp 1660 27299
imp 1663 27300
all 27301
imp 21984 2096
imp 27303 89
imp 27304 89
all 27305
imp 27306 89
imp 21984 2144
imp 27308 89
imp 27309 89
all 27310
imp 27311 89
imp 27312 89
imp 27307 27313
imp 27314 89
imp 27315 89
all 27316
imp 27317 89
imp 1663 27318
imp 1720 27319
all 27320
all 27321
imp 27322 89
imp 27302 27323
imp 27324 89
imp 27325 89
imp 1662 27326
imp 27327 89
imp 27294 27328
imp 27260 27329
imp 22083 27330
all 27331
all 27332
imp 11267 3210
imp 25150 27334
imp 22091 27335
all 27336
all 27337
all 27338
imp 854 22202
all 27340
all 27341
imp 11804 2650
imp 1391 27343
imp 27342 27344
all 27345
all 27346
all 27347
all 27348
= 2528 741
imp 27350 89
all 27351
imp 27352 89
imp 27353 89
imp 738 27354
imp 27355 89
imp 14639 27356
imp 854 27357
all 27358
all 27359
imp 15018 21624
imp 1391 27361
imp 27360 27362
all 27363
all 27364
all 27365
all 27366
all 27367
imp 22418 748
imp 854 27369
all 27370
all 27371
imp 15417 1971
imp 1391 27373
imp 27372 27374
all 27375
all 27376
all 27377
all 27378
all 27379
all 27380
= 10473 863
imp 27382 89
all 27383
imp 27384 89
imp 27385 89
imp 860 27386
imp 27387 89
imp 27388 748
imp 854 27389
all 27390
all 27391
= 10473 1672
imp 27393 89
all 27394
imp 27395 89
imp 27396 89
imp 1671 27397
imp 27398 89
= 10473 1685
imp 27400 89
all 27401
imp 27402 89
imp 27403 89
imp 1684 27404
imp 27405 89
= 10473 1697
imp 27407 89
all 27408
imp 27409 89
imp 27410 89
imp 1696 27411
imp 27412 89
imp 27413 89
imp 27406 27414
imp 27415 89
imp 27416 89
imp 27399 27417
imp 27418 89
imp 27419 89
imp 1667 27420
imp 27421 89
imp 27422 89
all 27423
imp 27424 89
imp 1660 27425
imp 1663 27426
all 27427
= 15559 1735
imp 27429 89
all 27430
imp 27431 89
imp 27432 89
imp 1732 27433
imp 27434 89
= 15559 1750
imp 27436 89
all 27437
imp 27438 89
imp 27439 89
imp 1748 27440
imp 27441 89
= 15559 1765
imp 27443 89
all 27444
imp 27445 89
imp 27446 89
imp 1763 27447
imp 27448 89
imp 27449 89
imp 27442 27450
imp 27451 89
imp 27452 89
imp 27435 27453
imp 27454 89
imp 27455 89
imp 1724 27456
imp 27457 89
imp 27458 89
all 27459
imp 27460 89
= 15559 1789
imp 27462 89
all 27463
imp 27464 89
imp 27465 89
imp 1788 27466
imp 27467 89
= 15559 1801
imp 27469 89
all 27470
imp 27471 89
imp 27472 89
imp 1800 27473
imp 27474 89
= 15559 1813
imp 27476 89
all 27477
imp 27478 89
imp 27479 89
imp 1812 27480
imp 27481 89
imp 27482 89
imp 27475 27483
imp 27484 89
imp 27485 89
imp 27468 27486
imp 27487 89
imp 27488 89
imp 1724 27489
imp 27490 89
imp 27491 89
all 27492
imp 27493 89
imp 27494 89
imp 27461 27495
imp 27496 89
imp 27497 89
all 27498
imp 27499 89
imp 1663 27500
imp 1720 27501
all 27502
all 27503
imp 27504 89
imp 27428 27505
imp 27506 89
imp 27507 89
imp 1662 27508
imp 27509 89
imp 27510 1971
imp 1391 27511
imp 27392 27512
all 27513
all 27514
all 27515
all 27516
all 27517
all 27518
all 27519
spec 1982 690 3952
spec 27520 519 27521
spec 27381 512 27522
spec 27368 364 27523
spec 27349 127 27524
spec 27339 112 27525
spec 27333 17 27526
spec 27256 5 27527
spec 27146 1 27528
mp 874 27529 3952
spec 22974 127 22987
mp 22964 27531 22989
mp 878 27532 3952
mp 1391 27530 27533
* 13727 739
s 27535
= 562 27536
imp 27537 89
all 27538
imp 27539 89
* 1 27536
+ 27541 127
= 798 27542
imp 27543 89
all 27544
imp 27545 89
imp 27546 89
imp 27540 27547
imp 27548 89
* 13744 739
s 27550
= 665 27551
imp 27552 89
all 27553
imp 27554 89
* 1 27551
+ 27556 112
= 798 27557
imp 27558 89
all 27559
imp 27560 89
imp 27561 89
imp 27555 27562
imp 27563 89
* 13761 739
s 27565
= 7 27566
imp 27567 89
all 27568
imp 27569 89
* 1 27566
+ 27571 5
= 798 27572
imp 27573 89
all 27574
imp 27575 89
imp 27576 89
imp 27570 27577
imp 27578 89
imp 27579 89
imp 27564 27580
imp 27581 89
imp 27582 89
imp 27549 27583
imp 27584 89
imp 27585 27094
imp 5335 27586
* 1021 798
s 27588
= 1019 27589
imp 27590 89
all 27591
imp 27592 89
* 1 27589
+ 27594 364
= 861 27595
imp 27596 89
all 27597
imp 27598 89
imp 27599 89
imp 27593 27600
imp 27601 89
* 1038 798
s 27603
= 169 27604
imp 27605 89
all 27606
imp 27607 89
* 1 27604
+ 27609 17
= 861 27610
imp 27611 89
all 27612
imp 27613 89
imp 27614 89
imp 27608 27615
imp 27616 89
* 1055 798
s 27618
= 7 27619
imp 27620 89
all 27621
imp 27622 89
* 1 27619
+ 27624 5
= 861 27625
imp 27626 89
all 27627
imp 27628 89
imp 27629 89
imp 27623 27630
imp 27631 89
imp 27632 89
imp 27617 27633
imp 27634 89
imp 27635 89
imp 27602 27636
imp 27637 89
imp 27638 27203
imp 5386 27639
all 27640
= 1726 690
imp 27642 89
all 27643
imp 27644 89
* 1266 861
s 27646
= 665 27647
imp 27648 89
all 27649
imp 27650 89
* 1 27647
+ 27652 112
= 1098 27653
imp 27654 89
all 27655
imp 27656 89
imp 27657 89
imp 27651 27658
imp 27659 89
* 1283 861
s 27661
= 169 27662
imp 27663 89
all 27664
imp 27665 89
* 1 27662
+ 27667 17
= 1098 27668
imp 27669 89
all 27670
imp 27671 89
imp 27672 89
imp 27666 27673
imp 27674 89
* 1300 861
s 27676
= 7 27677
imp 27678 89
all 27679
imp 27680 89
* 1 27677
+ 27682 5
= 1098 27683
imp 27684 89
all 27685
imp 27686 89
imp 27687 89
imp 27681 27688
imp 27689 89
imp 27690 89
imp 27675 27691
imp 27692 89
imp 27693 89
imp 27660 27694
imp 27695 89
imp 27696 27294
imp 27645 27697
all 27698
all 27699
spec 21017 112 3952
spec 27700 17 27701
spec 27641 5 27702
spec 27587 1 27703
mp 878 27704 3952
* 13727 519
s 27706
= 562 27707
imp 27708 89
all 27709
imp 27710 89
* 1 27707
+ 27712 127
= 690 27713
imp 27714 89
all 27715
imp 27716 89
imp 27717 89
imp 27711 27718
imp 27719 89
* 13744 519
s 27721
= 665 27722
imp 27723 89
all 27724
imp 27725 89
* 1 27722
+ 27727 112
= 690 27728
imp 27729 89
all 27730
imp 27731 89
imp 27732 89
imp 27726 27733
imp 27734 89
* 13761 519
s 27736
= 7 27737
imp 27738 89
all 27739
imp 27740 89
* 1 27737
+ 27742 5
= 690 27743
imp 27744 89
all 27745
imp 27746 89
imp 27747 89
imp 27741 27748
imp 27749 89
imp 27750 89
imp 27735 27751
imp 27752 89
imp 27753 89
imp 27720 27754
imp 27755 89
imp 27756 27585
imp 5335 27757
imp 27041 27758
* 1021 690
s 27760
= 1019 27761
imp 27762 89
all 27763
imp 27764 89
* 1 27761
+ 27766 364
= 739 27767
imp 27768 89
all 27769
imp 27770 89
imp 27771 89
imp 27765 27772
imp 27773 89
* 1038 690
s 27775
= 169 27776
imp 27777 89
all 27778
imp 27779 89
* 1 27776
+ 27781 17
= 739 27782
imp 27783 89
all 27784
imp 27785 89
imp 27786 89
imp 27780 27787
imp 27788 89
* 1055 690
s 27790
= 7 27791
imp 27792 89
all 27793
imp 27794 89
* 1 27791
+ 27796 5
= 739 27797
imp 27798 89
all 27799
imp 27800 89
imp 27801 89
imp 27795 27802
imp 27803 89
imp 27804 89
imp 27789 27805
imp 27806 89
imp 27807 89
imp 27774 27808
imp 27809 89
imp 27810 27638
imp 5386 27811
imp 27150 27812
all 27813
* 1266 739
s 27815
= 665 27816
imp 27817 89
all 27818
imp 27819 89
* 1 27816
+ 27821 112
= 798 27822
imp 27823 89
all 27824
imp 27825 89
imp 27826 89
imp 27820 27827
imp 27828 89
* 1283 739
s 27830
= 169 27831
imp 27832 89
all 27833
imp 27834 89
* 1 27831
+ 27836 17
= 798 27837
imp 27838 89
all 27839
imp 27840 89
imp 27841 89
imp 27835 27842
imp 27843 89
* 1300 739
s 27845
= 7 27846
imp 27847 89
all 27848
imp 27849 89
* 1 27846
+ 27851 5
= 798 27852
imp 27853 89
all 27854
imp 27855 89
imp 27856 89
imp 27850 27857
imp 27858 89
imp 27859 89
imp 27844 27860
imp 27861 89
imp 27862 89
imp 27829 27863
imp 27864 89
imp 27865 27696
imp 27645 27866
imp 22083 27867
all 27868
all 27869
imp 3038 11095
imp 2987 27871
imp 22091 27872
all 27873
all 27874
all 27875
imp 2476 11632
imp 878 27877
imp 27342 27878
all 27879
all 27880
all 27881
all 27882
imp 21506 14694
imp 878 27884
imp 27360 27885
all 27886
all 27887
all 27888
all 27889
all 27890
imp 986 15245
imp 878 27892
imp 27372 27893
all 27894
all 27895
all 27896
all 27897
all 27898
all 27899
= 9712 888
imp 27901 89
all 27902
imp 27903 89
imp 27904 89
imp 886 27905
imp 27906 89
= 9712 905
imp 27908 89
all 27909
imp 27910 89
imp 27911 89
imp 903 27912
imp 27913 89
= 9712 922
imp 27915 89
all 27916
imp 27917 89
imp 27918 89
imp 920 27919
imp 27920 89
imp 27921 89
imp 27914 27922
imp 27923 89
imp 27924 89
imp 27907 27925
imp 27926 89
imp 986 27927
imp 878 27928
imp 27392 27929
all 27930
all 27931
all 27932
all 27933
all 27934
all 27935
all 27936
spec 1009 690 3952
spec 27937 519 27938
spec 27900 512 27939
spec 27891 364 27940
spec 27883 127 27941
spec 27876 112 27942
spec 27870 17 27943
spec 27814 5 27944
spec 27759 1 27945
mp 874 27946 3952
mp 878 27947 3952
mp 986 27948 3952
mp 935 27705 27949
mp 1848 27534 27950
intro 27951
intro 27952
gen 27953
gen 27954
gen 27955
gen 27956
intro 27957
intro 27958
gen 27959
gen 27960
gen 27961
gen 27962
gen 27963
mp 2379 27037 27964
intro 27965
mp 1662 3952 3952
intro 27967
intro 27968
mp 2164 3952 27969
intro 27970
dne 27971
mp 1660 27972 3952
intro 27973
mp 1662 3952 27974
= 665 1728
imp 27976 89
all 27977
imp 27978 89
+ 1734 112
= 1733 27980
imp 27981 89
all 27982
imp 27983 89
imp 27984 89
imp 27979 27985
imp 27986 89
imp 3062 1773
imp 27988 89
imp 27989 89
imp 27987 27990
imp 27991 89
imp 27992 89
imp 19930 27993
imp 27994 89
imp 27995 89
all 27996
imp 27997 89
+ 739 519
= 7 27999
imp 28000 89
all 28001
imp 28002 89
= 665 1529
imp 28004 89
all 28005
imp 28006 89
+ 1534 112
= 861 28008
imp 28009 89
all 28010
imp 28011 89
imp 28012 89
imp 28007 28013
imp 28014 89
imp 1692 1573
imp 28016 89
imp 28017 89
imp 28015 28018
imp 28019 89
imp 28020 89
imp 28003 28021
imp 28022 89
imp 28023 89
all 28024
imp 28025 89
imp 27998 28026
imp 27154 28027
imp 24900 28028
imp 2113 2093
imp 28030 89
imp 28031 89
imp 1724 28032
imp 28033 89
imp 28034 89
all 28035
imp 28036 89
imp 2286 2266
imp 28038 89
imp 28039 89
imp 2226 28040
imp 28041 89
imp 28042 89
all 28043
imp 28044 89
imp 28037 28045
imp 27260 28046
imp 25007 28047
all 28048
= 12866 739
imp 28050 89
all 28051
imp 28052 89
imp 3158 3138
imp 28054 89
imp 28055 89
imp 21761 28056
imp 28057 89
imp 28058 89
all 28059
imp 28060 89
+ 861 739
= 7 28062
imp 28063 89
all 28064
imp 28065 89
imp 1796 1776
imp 28067 89
imp 28068 89
imp 28066 28069
imp 28070 89
imp 28071 89
all 28072
imp 28073 89
imp 28061 28074
imp 28053 28075
imp 25146 28076
all 28077
all 28078
imp 2598 2578
imp 28080 89
imp 28081 89
imp 1395 28082
imp 28083 89
imp 28084 89
all 28085
imp 28086 89
+ 1098 364
= 7 28088
imp 28089 89
all 28090
imp 28091 89
imp 28092 28032
imp 28093 89
imp 28094 89
all 28095
imp 28096 89
imp 28087 28097
imp 25219 28098
imp 25215 28099
all 28100
all 28101
all 28102
imp 11215 11195
imp 28104 89
imp 28105 89
imp 1395 28106
imp 28107 89
imp 28108 89
all 28109
imp 28110 89
+ 1733 364
= 7 28112
imp 28113 89
all 28114
imp 28115 89
imp 28116 28056
imp 28117 89
imp 28118 89
all 28119
imp 28120 89
imp 28111 28121
imp 1391 28122
imp 25290 28123
all 28124
all 28125
all 28126
all 28127
imp 11752 11732
imp 28129 89
imp 28130 89
imp 1395 28131
imp 28132 89
imp 28133 89
all 28134
imp 28135 89
imp 1589 28082
imp 28137 89
imp 28138 89
all 28139
imp 28140 89
imp 28136 28141
imp 1391 28142
imp 25360 28143
all 28144
all 28145
all 28146
all 28147
all 28148
imp 14966 14946
imp 28150 89
imp 28151 89
imp 1395 28152
imp 28153 89
imp 28154 89
all 28155
imp 28156 89
= 9712 1597
imp 28158 89
all 28159
imp 28160 89
imp 28161 89
imp 1595 28162
imp 28163 89
= 9712 1612
imp 28165 89
all 28166
imp 28167 89
imp 28168 89
imp 1610 28169
imp 28170 89
= 9712 1627
imp 28172 89
all 28173
imp 28174 89
imp 28175 89
imp 1625 28176
imp 28177 89
imp 28178 89
imp 28171 28179
imp 28180 89
imp 28181 89
imp 28164 28182
imp 28183 89
imp 28184 89
imp 1589 28185
imp 28186 89
imp 28187 89
all 28188
imp 28189 89
imp 28157 28190
imp 1391 28191
imp 25413 28192
all 28193
all 28194
all 28195
all 28196
all 28197
all 28198
imp 15365 15345
imp 28200 89
imp 28201 89
imp 1395 28202
imp 28203 89
imp 28204 89
all 28205
imp 28206 89
imp 28207 1646
imp 1391 28208
imp 25544 28209
all 28210
all 28211
all 28212
all 28213
all 28214
all 28215
all 28216
= 15559 1535
imp 28218 89
all 28219
imp 28220 89
imp 28221 89
imp 1533 28222
imp 28223 89
= 15559 1550
imp 28225 89
all 28226
imp 28227 89
imp 28228 89
imp 1548 28229
imp 28230 89
= 15559 1565
imp 28232 89
all 28233
imp 28234 89
imp 28235 89
imp 1563 28236
imp 28237 89
imp 28238 89
imp 28231 28239
imp 28240 89
imp 28241 89
imp 28224 28242
imp 28243 89
imp 28244 89
imp 1395 28245
imp 28246 89
imp 28247 89
all 28248
imp 28249 89
imp 28250 1646
imp 1391 28251
imp 25565 28252
all 28253
all 28254
all 28255
all 28256
all 28257
all 28258
all 28259
all 28260
spec 1658 798 3952
spec 28261 739 28262
spec 28217 690 28263
spec 28199 519 28264
spec 28149 512 28265
spec 28128 364 28266
spec 28103 127 28267
spec 28079 1 28268
spec 28049 51 28269
spec 28029 5 28270
mp 24875 28271 3952
mp 27045 28272 3952
imp 19930 24797
imp 28274 89
imp 28275 89
all 28276
imp 28277 89
imp 18536 28278
imp 18569 28279
all 28280
imp 21761 24829
imp 28282 89
imp 28283 89
all 28284
imp 28285 89
imp 28286 89
imp 22172 28287
imp 28288 89
imp 28289 89
all 28290
imp 28291 89
imp 18569 28292
imp 21757 28293
all 28294
all 28295
imp 28296 89
imp 28281 28297
imp 28298 89
imp 28299 89
imp 24616 28300
mp 28299 3952 3952
intro 28302
intro 28303
mp 28301 3952 28304
intro 28305
dne 28306
mp 28281 3952 3952
intro 28308
intro 28309
mp 28298 28307 28310
intro 28311
dne 28312
spec 28280 1 28313
mp 1663 28314 3952
mp 1660 28315 3952
mp 2040 28273 28316
intro 28317
intro 28318
gen 28319
mp 2221 3952 28320
= 364 168
imp 23637 24826
imp 28323 89
imp 28324 89
imp 21761 28325
imp 28326 89
imp 28327 89
all 28328
imp 28329 89
imp 28330 89
imp 22172 28331
imp 28332 89
imp 28333 89
all 28334
imp 28335 89
imp 18569 28336
imp 28322 28337
= 1726 2561
imp 28339 89
all 28340
imp 28341 89
+ 2566 519
= 2535 28343
imp 28344 89
all 28345
imp 28346 89
imp 28347 89
imp 28342 28348
imp 28349 89
imp 28350 89
imp 2610 28351
imp 28352 89
imp 28353 89
imp 2598 28354
imp 28355 89
imp 28356 89
imp 21873 28357
imp 28358 89
imp 28359 89
all 28360
imp 28361 89
imp 28362 89
imp 22286 28363
imp 28364 89
imp 28365 89
all 28366
imp 28367 89
imp 18745 28368
imp 21869 28369
all 28370
imp 2500 2138
imp 28372 89
imp 28373 89
imp 2488 28374
imp 28375 89
imp 28376 89
imp 1724 28377
imp 28378 89
imp 28379 89
all 28380
imp 28381 89
imp 18736 28382
imp 18745 28383
all 28384
all 28371
imp 28386 89
imp 28385 28387
imp 28388 89
imp 28389 89
imp 24704 28390
mp 28389 3952 3952
intro 28392
intro 28393
mp 28391 3952 28394
intro 28395
dne 28396
mp 28386 3952 3952
intro 28398
intro 28399
mp 28388 28397 28400
intro 28401
dne 28402
spec 28371 5 28403
spec 28338 1 28404
mp 1720 28405 3952
mp 1663 28406 3952
= 562 1744
imp 28408 89
all 28409
imp 28410 89
+ 1749 127
= 1733 28412
imp 28413 89
all 28414
imp 28415 89
imp 28416 89
imp 28411 28417
imp 28418 89
imp 28419 1773
imp 28420 89
imp 28421 89
imp 24655 28422
imp 28423 89
imp 28424 89
imp 28066 28425
imp 28426 89
imp 28427 89
all 28428
imp 28429 89
= 1019 1728
imp 28431 89
all 28432
imp 28433 89
+ 1734 364
= 1733 28435
imp 28436 89
all 28437
imp 28438 89
imp 28439 89
imp 28434 28440
imp 28441 89
imp 28442 24679
imp 28443 89
imp 28444 89
imp 28066 28445
imp 28446 89
imp 28447 89
all 28448
imp 28449 89
imp 28450 89
imp 28430 28451
imp 28452 89
imp 28453 89
all 28454
imp 28455 89
spec 28454 1 3952
= 562 3106
imp 28458 89
all 28459
imp 28460 89
+ 3111 127
= 2528 28462
imp 28463 89
all 28464
imp 28465 89
imp 28466 89
imp 28461 28467
imp 28468 89
imp 28469 3135
imp 28470 89
imp 28471 89
imp 22164 28472
imp 28473 89
imp 28474 89
imp 21761 28475
imp 28476 89
imp 28477 89
all 28478
imp 28479 89
imp 28480 28430
imp 28053 28481
imp 25146 28482
= 12878 798
imp 28484 89
all 28485
imp 28486 89
+ 1098 798
= 7 28488
imp 28489 89
all 28490
imp 28491 89
imp 28492 24733
imp 28493 89
imp 28494 89
all 28495
imp 28496 89
imp 22286 28497
imp 28487 28498
imp 25215 28499
all 28500
imp 22316 25287
all 28502
all 28503
+ 798 1
= 28505 861
imp 28506 89
all 28507
imp 28508 89
imp 21984 28106
imp 28510 89
imp 28511 89
all 28512
imp 28513 89
+ 1733 861
= 7 28515
imp 28516 89
all 28517
imp 28518 89
imp 28519 28056
imp 28520 89
imp 28521 89
all 28522
imp 28523 89
imp 28514 28524
imp 28509 28525
imp 28504 28526
all 28527
all 28528
* 849 2528
+ 28530 17
s 28531
* 28532 2535
s 28533
= 7 28534
imp 28535 89
all 28536
imp 28537 89
* 1 28534
+ 28539 5
= 9712 28540
imp 28541 89
all 28542
imp 28543 89
imp 28544 89
imp 28538 28545
imp 28546 89
imp 22447 28547
imp 22403 28548
all 28549
all 28550
+ 2050 364
= 7 28552
imp 28553 89
all 28554
imp 28555 89
imp 28556 28082
imp 28557 89
imp 28558 89
all 28559
imp 28560 89
imp 28136 28561
imp 22426 28562
imp 28551 28563
all 28564
all 28565
all 28566
* 849 2535
+ 28568 17
s 28569
* 28570 9712
s 28571
= 7 28572
imp 28573 89
all 28574
imp 28575 89
* 1 28572
+ 28577 5
= 10000 28578
imp 28579 89
all 28580
imp 28581 89
imp 28582 89
imp 28576 28583
imp 28584 89
imp 22473 28585
imp 854 28586
all 28587
all 28588
+ 2528 364
= 7 28590
imp 28591 89
all 28592
imp 28593 89
imp 28594 28106
imp 28595 89
imp 28596 89
all 28597
imp 28598 89
imp 28157 28599
imp 1391 28600
imp 28589 28601
all 28602
all 28603
all 28604
all 28605
* 1109 10000
s 28607
= 7 28608
imp 28609 89
all 28610
imp 28611 89
* 1 28608
+ 28613 5
= 10473 28614
imp 28615 89
all 28616
imp 28617 89
imp 28618 89
imp 28612 28619
imp 28620 89
imp 22625 28621
imp 854 28622
all 28623
all 28624
imp 1589 28131
imp 28626 89
imp 28627 89
all 28628
imp 28629 89
imp 28207 28630
imp 1391 28631
imp 28625 28632
all 28633
all 28634
all 28635
all 28636
all 28637
* 168 15559
s 28639
= 7 28640
imp 28641 89
all 28642
imp 28643 89
* 1 28640
+ 28645 5
= 15925 28646
imp 28647 89
all 28648
imp 28649 89
imp 28650 89
imp 28644 28651
imp 28652 89
= 10736 1117
imp 28654 89
all 28655
imp 28656 89
imp 28657 89
imp 1115 28658
imp 28659 89
imp 28653 28660
imp 854 28661
all 28662
all 28663
imp 15622 15602
imp 28665 89
imp 28666 89
imp 1395 28667
imp 28668 89
imp 28669 89
all 28670
imp 28671 89
= 10473 1597
imp 28673 89
all 28674
imp 28675 89
imp 28676 89
imp 1595 28677
imp 28678 89
= 10473 1612
imp 28680 89
all 28681
imp 28682 89
imp 28683 89
imp 1610 28684
imp 28685 89
= 10473 1627
imp 28687 89
all 28688
imp 28689 89
imp 28690 89
imp 1625 28691
imp 28692 89
imp 28693 89
imp 28686 28694
imp 28695 89
imp 28696 89
imp 28679 28697
imp 28698 89
imp 28699 89
imp 1589 28700
imp 28701 89
imp 28702 89
all 28703
imp 28704 89
imp 28672 28705
imp 1391 28706
imp 28664 28707
all 28708
all 28709
all 28710
all 28711
all 28712
all 28713
* 168 15925
s 28715
= 7 28716
imp 28717 89
all 28718
imp 28719 89
* 1 28716
+ 28721 5
= 16129 28722
imp 28723 89
all 28724
imp 28725 89
imp 28726 89
imp 28720 28727
imp 28728 89
imp 28729 1124
imp 854 28730
all 28731
all 28732
imp 15988 15968
imp 28734 89
imp 28735 89
imp 1395 28736
imp 28737 89
imp 28738 89
all 28739
imp 28740 89
imp 28741 1646
imp 1391 28742
imp 28733 28743
all 28744
all 28745
all 28746
all 28747
all 28748
all 28749
all 28750
= 22858 1100
imp 28752 89
all 28753
imp 28754 89
imp 28755 89
imp 1097 28756
imp 28757 89
imp 28758 1124
imp 854 28759
all 28760
all 28761
= 16129 1535
imp 28763 89
all 28764
imp 28765 89
imp 28766 89
imp 1533 28767
imp 28768 89
= 16129 1550
imp 28770 89
all 28771
imp 28772 89
imp 28773 89
imp 1548 28774
imp 28775 89
= 16129 1565
imp 28777 89
all 28778
imp 28779 89
imp 28780 89
imp 1563 28781
imp 28782 89
imp 28783 89
imp 28776 28784
imp 28785 89
imp 28786 89
imp 28769 28787
imp 28788 89
imp 28789 89
imp 1395 28790
imp 28791 89
imp 28792 89
all 28793
imp 28794 89
imp 28795 1646
imp 1391 28796
imp 28762 28797
all 28798
all 28799
all 28800
all 28801
all 28802
all 28803
all 28804
all 28805
spec 1658 1098 3952
spec 28806 861 28807
spec 28751 798 28808
spec 28714 739 28809
spec 28638 690 28810
spec 28606 519 28811
spec 28567 512 28812
spec 28529 364 28813
spec 28501 5 28814
spec 28483 1 28815
mp 25007 28816 3952
mp 27260 28817 3952
mp 2101 28818 3952
mp 2274 3952 28819
imp 28442 1776
imp 28821 89
imp 28822 89
imp 28066 28823
imp 28824 89
imp 28825 89
all 28826
imp 28827 89
imp 23645 28828
imp 28053 28829
imp 25146 28830
= 1265 2530
imp 28832 89
all 28833
imp 28834 89
+ 2536 512
= 2535 28836
imp 28837 89
all 28838
imp 28839 89
imp 28840 89
imp 28835 28841
imp 28842 89
imp 28843 2578
imp 28844 89
imp 28845 89
imp 21873 28846
imp 28847 89
imp 28848 89
all 28849
imp 28850 89
= 1265 2045
imp 28852 89
all 28853
imp 28854 89
+ 2051 512
= 2050 28856
imp 28857 89
all 28858
imp 28859 89
imp 28860 89
imp 28855 28861
imp 28862 89
imp 28863 2093
imp 28864 89
imp 28865 89
imp 28492 28866
imp 28867 89
imp 28868 89
all 28869
imp 28870 89
imp 28851 28871
imp 28487 28872
imp 25215 28873
all 28874
spec 28529 17 28813
spec 28875 1 28876
spec 28831 112 28877
mp 25007 28878 3952
mp 27260 28879 3952
mp 2149 28880 3952
mp 2322 28820 28881
intro 28882
mp 2325 28457 28883
intro 28884
intro 28885
mp 2149 3952 3952
intro 28887
intro 28888
mp 2151 3952 28889
intro 28890
dne 28891
mp 2149 28886 28892
intro 28893
mp 2101 3952 3952
intro 28895
intro 28896
mp 2151 3952 28897
intro 28898
dne 28899
mp 2101 28894 28900
intro 28901
mp 2152 28902 3952
mp 28456 3952 28903
intro 28904
gen 28905
mp 2154 28407 28906
intro 28907
dne 28908
intro 28909
intro 28910
gen 28911
gen 28912
mp 2332 28321 28913
intro 28914
mp 2335 27975 28915
intro 28916
intro 28917
intro 28918
intro 28919
gen 28920
gen 28921
gen 28922
gen 28923
gen 28924
gen 28925
gen 28926
gen 28927
gen 28928
gen 28929
mp 2351 27966 28930
intro 28931
mp 1847 3952 27969
intro 28933
dne 28934
mp 1660 28935 3952
intro 28936
mp 1662 3952 28937
= 665 1985
imp 28939 89
all 28940
imp 28941 89
+ 1990 112
= 1098 28943
imp 28944 89
all 28945
imp 28946 89
imp 28947 89
imp 28942 28948
imp 28949 89
imp 2013 2263
imp 28951 89
imp 28952 89
imp 28950 28953
imp 28954 89
imp 28955 89
imp 19930 28956
imp 28957 89
imp 28958 89
all 28959
imp 28960 89
= 665 1399
imp 28962 89
all 28963
imp 28964 89
+ 1404 112
= 798 28966
imp 28967 89
all 28968
imp 28969 89
imp 28970 89
imp 28965 28971
imp 28972 89
imp 2194 1447
imp 28974 89
imp 28975 89
imp 28973 28976
imp 28977 89
imp 28978 89
imp 19930 28979
imp 28980 89
imp 28981 89
all 28982
imp 28983 89
imp 28961 28984
imp 27154 28985
imp 27150 28986
imp 1724 28069
imp 28988 89
imp 28989 89
all 28990
imp 28991 89
imp 1724 1579
imp 28993 89
imp 28994 89
all 28995
imp 28996 89
imp 28992 28997
imp 27260 28998
imp 22083 28999
all 29000
imp 21761 28032
imp 29002 89
imp 29003 89
all 29004
imp 29005 89
imp 21761 28040
imp 29007 89
imp 29008 89
all 29009
imp 29010 89
imp 29006 29011
imp 28053 29012
imp 22091 29013
all 29014
all 29015
imp 1395 28056
imp 29017 89
imp 29018 89
all 29019
imp 29020 89
imp 1395 28069
imp 29022 89
imp 29023 89
all 29024
imp 29025 89
imp 29021 29026
imp 25219 29027
imp 22205 29028
all 29029
all 29030
all 29031
imp 854 22317
all 29033
all 29034
imp 1395 28032
imp 29036 89
imp 29037 89
all 29038
imp 29039 89
imp 28087 29040
imp 1391 29041
imp 29035 29042
all 29043
all 29044
all 29045
all 29046
imp 22418 26618
imp 854 29048
all 29049
all 29050
= 2528 1466
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
imp 1464 29056
imp 29057 89
= 2528 1481
imp 29059 89
all 29060
imp 29061 89
imp 29062 89
imp 1479 29063
imp 29064 89
= 2528 1496
imp 29066 89
all 29067
imp 29068 89
imp 29069 89
imp 1494 29070
imp 29071 89
imp 29072 89
imp 29065 29073
imp 29074 89
imp 29075 89
imp 29058 29076
imp 29077 89
imp 29078 89
imp 1395 29079
imp 29080 89
imp 29081 89
all 29082
imp 29083 89
imp 28111 29084
imp 1391 29085
imp 29051 29086
all 29087
all 29088
all 29089
all 29090
all 29091
imp 22447 748
imp 854 29093
all 29094
all 29095
imp 28136 1515
imp 1391 29097
imp 29096 29098
all 29099
all 29100
all 29101
all 29102
all 29103
all 29104
= 10736 863
imp 29106 89
all 29107
imp 29108 89
imp 29109 89
imp 860 29110
imp 29111 89
imp 29112 748
imp 854 29113
all 29114
all 29115
= 10473 1405
imp 29117 89
all 29118
imp 29119 89
imp 29120 89
imp 1403 29121
imp 29122 89
= 10473 1422
imp 29124 89
all 29125
imp 29126 89
imp 29127 89
imp 1420 29128
imp 29129 89
= 10473 1439
imp 29131 89
all 29132
imp 29133 89
imp 29134 89
imp 1437 29135
imp 29136 89
imp 29137 89
imp 29130 29138
imp 29139 89
imp 29140 89
imp 29123 29141
imp 29142 89
imp 29143 89
imp 1395 29144
imp 29145 89
imp 29146 89
all 29147
imp 29148 89
imp 29149 1515
imp 1391 29150
imp 29116 29151
all 29152
all 29153
all 29154
all 29155
all 29156
all 29157
all 29158
spec 1526 739 3952
spec 29159 690 29160
spec 29105 519 29161
spec 29092 512 29162
spec 29047 364 29163
spec 29032 127 29164
spec 29016 1 29165
spec 29001 51 29166
spec 28987 5 29167
mp 27041 29168 3952
mp 27045 29169 3952
= 562 2015
imp 29171 89
all 29172
imp 29173 89
+ 2020 127
= 1098 29175
imp 29176 89
all 29177
imp 29178 89
imp 29179 89
imp 29174 29180
imp 29181 89
imp 29182 89
imp 2013 29183
imp 29184 89
imp 29185 89
imp 1998 29186
imp 29187 89
imp 29188 89
imp 19930 29189
imp 29190 89
imp 29191 89
all 29192
imp 29193 89
imp 18536 29194
imp 18569 29195
all 29196
= 1265 2076
imp 29198 89
all 29199
imp 29200 89
+ 2081 512
= 2050 29202
imp 29203 89
all 29204
imp 29205 89
imp 29206 89
imp 29201 29207
imp 29208 89
imp 29209 89
imp 2125 29210
imp 29211 89
imp 29212 89
imp 2113 29213
imp 29214 89
imp 29215 89
imp 21761 29216
imp 29217 89
imp 29218 89
all 29219
imp 29220 89
imp 29221 89
imp 27073 29222
imp 29223 89
imp 29224 89
all 29225
imp 29226 89
imp 18569 29227
imp 21757 29228
all 29229
all 29230
imp 29231 89
imp 29197 29232
imp 29233 89
imp 29234 89
imp 24616 29235
mp 29234 3952 3952
intro 29237
intro 29238
mp 29236 3952 29239
intro 29240
dne 29241
mp 29197 3952 3952
intro 29243
intro 29244
mp 29233 29242 29245
intro 29246
dne 29247
spec 29196 1 29248
mp 1663 29249 3952
mp 1660 29250 3952
mp 1716 29170 29251
intro 29252
intro 29253
gen 29254
mp 1899 3952 29255
= 1019 2045
imp 29257 89
all 29258
imp 29259 89
+ 2051 364
= 2050 29261
imp 29262 89
all 29263
imp 29264 89
imp 29265 89
imp 29260 29266
imp 29267 89
imp 29268 29213
imp 29269 89
imp 29270 89
imp 21761 29271
imp 29272 89
imp 29273 89
all 29274
imp 29275 89
imp 29276 89
imp 27073 29277
imp 29278 89
imp 29279 89
all 29280
imp 29281 89
imp 18569 29282
imp 28322 29283
= 1726 3121
imp 29285 89
all 29286
imp 29287 89
+ 3126 519
= 2528 29289
imp 29290 89
all 29291
imp 29292 89
imp 29293 89
imp 29288 29294
imp 29295 89
imp 29296 89
imp 3170 29297
imp 29298 89
imp 29299 89
imp 3158 29300
imp 29301 89
imp 29302 89
imp 21873 29303
imp 29304 89
imp 29305 89
all 29306
imp 29307 89
imp 29308 89
imp 27182 29309
imp 29310 89
imp 29311 89
all 29312
imp 29313 89
imp 18745 29314
imp 21869 29315
all 29316
imp 3062 1821
imp 29318 89
imp 29319 89
imp 3050 29320
imp 29321 89
imp 29322 89
imp 1724 29323
imp 29324 89
imp 29325 89
all 29326
imp 29327 89
imp 18736 29328
imp 18745 29329
all 29330
all 29317
imp 29332 89
imp 29331 29333
imp 29334 89
imp 29335 89
imp 24704 29336
mp 29335 3952 3952
intro 29338
intro 29339
mp 29337 3952 29340
intro 29341
dne 29342
mp 29332 3952 3952
intro 29344
intro 29345
mp 29334 29343 29346
intro 29347
dne 29348
spec 29317 5 29349
spec 29284 1 29350
mp 1720 29351 3952
mp 1663 29352 3952
= 562 2000
imp 29354 89
all 29355
imp 29356 89
+ 2005 127
= 1098 29358
imp 29359 89
all 29360
imp 29361 89
imp 29362 89
imp 29357 29363
imp 29364 89
imp 29365 2263
imp 29366 89
imp 29367 89
imp 27114 29368
imp 29369 89
imp 29370 89
imp 21761 29371
imp 29372 89
imp 29373 89
all 29374
imp 29375 89
= 1019 1985
imp 29377 89
all 29378
imp 29379 89
+ 1990 364
= 1098 29381
imp 29382 89
all 29383
imp 29384 89
imp 29385 89
imp 29380 29386
imp 29387 89
= 1265 2015
imp 29389 89
all 29390
imp 29391 89
+ 2020 512
= 1098 29393
imp 29394 89
all 29395
imp 29396 89
imp 29397 89
imp 29392 29398
imp 29399 89
imp 29400 89
imp 2298 29401
imp 29402 89
imp 29403 89
imp 29388 29404
imp 29405 89
imp 29406 89
imp 21761 29407
imp 29408 89
imp 29409 89
all 29410
imp 29411 89
imp 29412 89
imp 29376 29413
imp 29414 89
imp 29415 89
all 29416
imp 29417 89
spec 29416 1 3952
= 562 2061
imp 29420 89
all 29421
imp 29422 89
+ 2066 127
= 2050 29424
imp 29425 89
all 29426
imp 29427 89
imp 29428 89
imp 29423 29429
imp 29430 89
imp 29431 2090
imp 29432 89
imp 29433 89
imp 27065 29434
imp 29435 89
imp 29436 89
imp 21761 29437
imp 29438 89
imp 29439 89
all 29440
imp 29441 89
imp 29442 29376
imp 28053 29443
imp 22091 29444
imp 27182 27231
imp 28487 29446
imp 22205 29447
all 29448
imp 21984 28082
imp 29450 89
imp 29451 89
all 29452
imp 29453 89
imp 21984 28032
imp 29455 89
imp 29456 89
all 29457
imp 29458 89
imp 29454 29459
imp 28509 29460
imp 22320 29461
all 29462
all 29463
imp 28111 29021
imp 22426 29465
imp 22422 29466
all 29467
all 29468
all 29469
imp 28136 28087
imp 1391 29471
imp 22451 29472
all 29473
all 29474
all 29475
all 29476
= 9712 1466
imp 29478 89
all 29479
imp 29480 89
imp 29481 89
imp 1464 29482
imp 29483 89
= 9712 1481
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
imp 1479 29489
imp 29490 89
= 9712 1496
imp 29492 89
all 29493
imp 29494 89
imp 29495 89
imp 1494 29496
imp 29497 89
imp 29498 89
imp 29491 29499
imp 29500 89
imp 29501 89
imp 29484 29502
imp 29503 89
imp 29504 89
imp 1395 29505
imp 29506 89
imp 29507 89
all 29508
imp 29509 89
imp 28157 29510
imp 1391 29511
imp 22484 29512
all 29513
all 29514
all 29515
all 29516
all 29517
imp 28207 1515
imp 1391 29519
imp 22629 29520
all 29521
all 29522
all 29523
all 29524
all 29525
all 29526
= 15559 1405
imp 29528 89
all 29529
imp 29530 89
imp 29531 89
imp 1403 29532
imp 29533 89
= 15559 1422
imp 29535 89
all 29536
imp 29537 89
imp 29538 89
imp 1420 29539
imp 29540 89
= 15559 1439
imp 29542 89
all 29543
imp 29544 89
imp 29545 89
imp 1437 29546
imp 29547 89
imp 29548 89
imp 29541 29549
imp 29550 89
imp 29551 89
imp 29534 29552
imp 29553 89
imp 29554 89
imp 1395 29555
imp 29556 89
imp 29557 89
all 29558
imp 29559 89
imp 29560 1515
imp 1391 29561
imp 22821 29562
all 29563
all 29564
all 29565
all 29566
all 29567
all 29568
all 29569
spec 1526 861 3952
spec 29570 798 29571
spec 29527 739 29572
spec 29518 690 29573
spec 29477 519 29574
spec 29470 512 29575
spec 29464 364 29576
spec 29449 5 29577
spec 29445 1 29578
mp 22083 29579 3952
mp 27260 29580 3952
mp 1784 29581 3952
mp 1919 3952 29582
imp 29268 2093
imp 29584 89
imp 29585 89
imp 21761 29586
imp 29587 89
imp 29588 89
all 29589
imp 29590 89
imp 29388 2266
imp 29592 89
imp 29593 89
imp 21761 29594
imp 29595 89
imp 29596 89
all 29597
imp 29598 89
imp 29591 29599
imp 28053 29600
imp 22091 29601
= 1265 3091
imp 29603 89
all 29604
imp 29605 89
+ 3096 512
= 2528 29607
imp 29608 89
all 29609
imp 29610 89
imp 29611 89
imp 29606 29612
imp 29613 89
imp 29614 3138
imp 29615 89
imp 29616 89
imp 21873 29617
imp 29618 89
imp 29619 89
all 29620
imp 29621 89
= 1265 1728
imp 29623 89
all 29624
imp 29625 89
+ 1734 512
= 1733 29627
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
imp 29626 29632
imp 29633 89
imp 29634 1776
imp 29635 89
imp 29636 89
imp 21873 29637
imp 29638 89
imp 29639 89
all 29640
imp 29641 89
imp 29622 29642
imp 28487 29643
imp 22205 29644
all 29645
spec 29464 17 29576
spec 29646 1 29647
spec 29602 112 29648
mp 22083 29649 3952
mp 27260 29650 3952
mp 1832 29651 3952
mp 1955 29583 29652
intro 29653
mp 1958 29419 29654
intro 29655
intro 29656
mp 1832 3952 3952
intro 29658
intro 29659
mp 1834 3952 29660
intro 29661
dne 29662
mp 1832 29657 29663
intro 29664
mp 1784 3952 3952
intro 29666
intro 29667
mp 1834 3952 29668
intro 29669
dne 29670
mp 1784 29665 29671
intro 29672
mp 1835 29673 3952
mp 29418 3952 29674
intro 29675
gen 29676
mp 1837 29353 29677
intro 29678
dne 29679
intro 29680
intro 29681
gen 29682
gen 29683
mp 1965 29256 29684
intro 29685
mp 1968 28938 29686
intro 29687
intro 29688
intro 29689
intro 29690
gen 29691
gen 29692
gen 29693
gen 29694
gen 29695
gen 29696
gen 29697
gen 29698
gen 29699
mp 1983 28932 29700
intro 29701
imp 26388 89
imp 2170 29703
imp 29704 89
imp 29705 89
all 29706
imp 29707 89
s 25834
+ 29709 1
= 29710 1585
imp 29711 89
all 29712
imp 29713 89
imp 25891 89
imp 29714 29715
imp 29716 89
spec 29706 12961 3952
= 13053 5
imp 29719 89
all 29720
imp 29721 89
+ 127 512
= 1 1585
spec 26426 127 26427
refl 1180
law 29726
subst 29724 1180 29723 29725 29727
+ 512 690
= 7 29729
imp 29730 89
all 29731
imp 29732 89
subst 26389 12961 26434 26436 26391
= 22321 519
imp 29735 89
all 29736
imp 29737 89
= 12866 5
imp 29739 89
all 29740
imp 29741 89
+ 512 5
= 26419 29743
imp 29744 89
all 29745
imp 29746 89
imp 29742 29747
imp 683 29748
= 665 519
imp 29750 89
all 29751
imp 29752 89
= 3716 25834
imp 29754 89
all 29755
imp 29756 89
imp 108 29757
imp 29753 29758
all 29759
spec 731 1 3952
spec 730 127 29761
spec 29760 512 29762
spec 29749 512 29763
mp 1395 29764 3952
spec 92 512 3952
mp 29738 29765 29766
subst 29733 26434 12961 29734 29767
subst 29722 29723 1180 29728 29768
mp 29714 3952 29769
imp 25764 25948
imp 25713 29771
imp 24900 29772
imp 25817 26009
imp 5450 29774
imp 25007 29775
all 29776
imp 11632 26070
imp 2987 29778
imp 25146 29779
all 29780
all 29781
imp 14694 26133
imp 25824 29783
imp 25215 29784
all 29785
all 29786
all 29787
imp 15245 26197
imp 878 29789
imp 25290 29790
all 29791
all 29792
all 29793
all 29794
imp 15501 26255
imp 878 29796
imp 25360 29797
all 29798
all 29799
all 29800
all 29801
all 29802
imp 15867 26290
imp 878 29804
imp 25413 29805
all 29806
all 29807
all 29808
all 29809
all 29810
all 29811
imp 23443 1237
imp 878 29813
imp 25544 29814
all 29815
all 29816
all 29817
all 29818
all 29819
all 29820
all 29821
imp 26336 1237
imp 878 29823
imp 25565 29824
all 29825
all 29826
all 29827
all 29828
all 29829
all 29830
all 29831
all 29832
spec 1249 798 3952
spec 29833 739 29834
spec 29822 690 29835
spec 29812 519 29836
spec 29803 512 29837
spec 29795 364 29838
spec 29788 1 29839
spec 29782 112 29840
spec 29777 17 29841
spec 29773 5 29842
mp 24875 29843 3952
imp 22982 186
imp 683 29845
spec 5107 127 5109
spec 29846 364 29847
mp 1395 29848 3952
mp 27045 29849 3952
mp 1667 29844 29850
mp 1578 29851 3952
mp 25891 29770 29852
intro 29853
mp 29717 29718 29854
intro 29855
intro 29856
mp 1578 3952 3952
intro 29858
intro 29859
mp 1580 3952 29860
intro 29861
dne 29862
mp 1578 29857 29863
intro 29864
mp 1395 3952 3952
intro 29866
intro 29867
mp 1580 3952 29868
intro 29869
dne 29870
mp 1395 29865 29871
intro 29872
mp 1581 29873 3952
mp 29708 3952 29874
intro 29875
gen 29876
mp 1583 3952 29877
intro 29878
dne 29879
intro 29880
intro 29881
intro 29882
gen 29883
gen 29884
gen 29885
gen 29886
gen 29887
gen 29888
gen 29889
gen 29890
gen 29891
gen 29892
mp 1659 29702 29893
intro 29894
= 1019 1591
imp 29896 89
all 29897
imp 29898 89
+ 1596 364
= 739 29900
imp 29901 89
all 29902
imp 29903 89
imp 29904 89
imp 29899 29905
imp 29906 89
= 562 1606
imp 29908 89
all 29909
imp 29910 89
+ 1611 127
= 739 29912
imp 29913 89
all 29914
imp 29915 89
imp 29916 89
imp 29911 29917
imp 29918 89
imp 29919 1885
imp 29920 89
imp 29921 89
imp 29907 29922
imp 29923 89
imp 29924 89
imp 1667 29925
imp 29926 89
imp 29927 89
all 29928
imp 29929 89
spec 29928 1 3952
* 19767 798
s 29932
= 1019 29933
imp 29934 89
all 29935
imp 29936 89
* 1 29933
+ 29938 364
= 861 29939
imp 29940 89
all 29941
imp 29942 89
imp 29943 89
imp 29937 29944
imp 29945 89
* 19784 798
s 29947
= 562 29948
imp 29949 89
all 29950
imp 29951 89
* 1 29948
+ 29953 127
= 861 29954
imp 29955 89
all 29956
imp 29957 89
imp 29958 89
imp 29952 29959
imp 29960 89
* 19801 798
s 29962
= 7 29963
imp 29964 89
all 29965
imp 29966 89
* 1 29963
+ 29968 5
= 861 29969
imp 29970 89
all 29971
imp 29972 89
imp 29973 89
imp 29967 29974
imp 29975 89
imp 29976 89
imp 29961 29977
imp 29978 89
imp 29979 89
imp 29946 29980
imp 29981 89
* 19767 690
s 29983
= 1019 29984
imp 29985 89
all 29986
imp 29987 89
* 1 29984
+ 29989 364
= 739 29990
imp 29991 89
all 29992
imp 29993 89
imp 29994 89
imp 29988 29995
imp 29996 89
* 19784 690
s 29998
= 562 29999
imp 30000 89
all 30001
imp 30002 89
* 1 29999
+ 30004 127
= 739 30005
imp 30006 89
all 30007
imp 30008 89
imp 30009 89
imp 30003 30010
imp 30011 89
* 19801 690
s 30013
= 7 30014
imp 30015 89
all 30016
imp 30017 89
* 1 30014
+ 30019 5
= 739 30020
imp 30021 89
all 30022
imp 30023 89
imp 30024 89
imp 30018 30025
imp 30026 89
imp 30027 89
imp 30012 30028
imp 30029 89
imp 30030 89
imp 29997 30031
imp 30032 89
imp 29982 30033
imp 25713 30034
imp 27150 30035
* 13522 861
s 30037
= 1265 30038
imp 30039 89
all 30040
imp 30041 89
* 1 30038
+ 30043 512
= 1098 30044
imp 30045 89
all 30046
imp 30047 89
imp 30048 89
imp 30042 30049
imp 30050 89
* 13539 861
s 30052
= 169 30053
imp 30054 89
all 30055
imp 30056 89
* 1 30053
+ 30058 17
= 1098 30059
imp 30060 89
all 30061
imp 30062 89
imp 30063 89
imp 30057 30064
imp 30065 89
* 13556 861
s 30067
= 7 30068
imp 30069 89
all 30070
imp 30071 89
* 1 30068
+ 30073 5
= 1098 30074
imp 30075 89
all 30076
imp 30077 89
imp 30078 89
imp 30072 30079
imp 30080 89
imp 30081 89
imp 30066 30082
imp 30083 89
imp 30084 89
imp 30051 30085
imp 30086 89
* 13522 739
s 30088
= 1265 30089
imp 30090 89
all 30091
imp 30092 89
* 1 30089
+ 30094 512
= 798 30095
imp 30096 89
all 30097
imp 30098 89
imp 30099 89
imp 30093 30100
imp 30101 89
* 13539 739
s 30103
= 169 30104
imp 30105 89
all 30106
imp 30107 89
* 1 30104
+ 30109 17
= 798 30110
imp 30111 89
all 30112
imp 30113 89
imp 30114 89
imp 30108 30115
imp 30116 89
* 13556 739
s 30118
= 7 30119
imp 30120 89
all 30121
imp 30122 89
* 1 30119
+ 30124 5
= 798 30125
imp 30126 89
all 30127
imp 30128 89
imp 30129 89
imp 30123 30130
imp 30131 89
imp 30132 89
imp 30117 30133
imp 30134 89
imp 30135 89
imp 30102 30136
imp 30137 89
imp 30087 30138
imp 5450 30139
imp 22083 30140
all 30141
imp 11095 3038
imp 2987 30143
imp 22091 30144
all 30145
all 30146
imp 11632 2476
imp 25824 30148
imp 22205 30149
all 30150
all 30151
all 30152
imp 14694 11095
imp 878 30154
imp 29035 30155
all 30156
all 30157
all 30158
all 30159
imp 15245 26992
imp 878 30161
imp 29051 30162
all 30163
all 30164
all 30165
all 30166
all 30167
imp 15501 986
imp 878 30169
imp 29096 30170
all 30171
all 30172
all 30173
all 30174
all 30175
all 30176
= 10000 888
imp 30178 89
all 30179
imp 30180 89
imp 30181 89
imp 886 30182
imp 30183 89
= 10000 905
imp 30185 89
all 30186
imp 30187 89
imp 30188 89
imp 903 30189
imp 30190 89
= 10000 922
imp 30192 89
all 30193
imp 30194 89
imp 30195 89
imp 920 30196
imp 30197 89
imp 30198 89
imp 30191 30199
imp 30200 89
imp 30201 89
imp 30184 30202
imp 30203 89
imp 30204 986
imp 878 30205
imp 29116 30206
all 30207
all 30208
all 30209
all 30210
all 30211
all 30212
all 30213
spec 997 739 3952
spec 30214 690 30215
spec 30177 519 30216
spec 30168 512 30217
spec 30160 364 30218
spec 30153 1 30219
spec 30147 112 30220
spec 30142 17 30221
spec 30036 5 30222
mp 27041 30223 3952
mp 1667 30224 29850
mp 1452 30225 3952
mp 1509 29866 30226
intro 30227
mp 1512 29931 30228
intro 30229
intro 30230
mp 1452 3952 3952
intro 30232
intro 30233
mp 1454 3952 30234
intro 30235
dne 30236
mp 1452 30231 30237
intro 30238
mp 1454 3952 29868
intro 30240
dne 30241
mp 1395 30239 30242
intro 30243
mp 1455 30244 3952
mp 29930 3952 30245
intro 30246
gen 30247
mp 1457 3952 30248
intro 30249
dne 30250
intro 30251
intro 30252
intro 30253
gen 30254
gen 30255
gen 30256
gen 30257
gen 30258
gen 30259
gen 30260
gen 30261
gen 30262
mp 1527 29895 30263
intro 30264
imp 318 7560
imp 121 30266
spec 214 5 3952
spec 30267 1 30268
= 665 6
imp 30270 89
all 30271
imp 30272 89
imp 30273 121
spec 306 5 3952
spec 30274 1 30275
imp 4028 4751
spec 110 6 3952
spec 30277 193 30278
mp 1384 30279 3952
mp 173 30276 30280
mp 108 30269 30281
spec 306 1 3952
spec 305 5 30283
= 193 6
imp 7561 186
spec 110 193 3952
spec 30286 6 30287
subst 4012 6 193 3952 4054
mp 30285 30288 30289
mp 20866 30284 30290
mp 204 30282 30291
intro 30292
gen 30293
gen 30294
mp 1387 30265 30295
intro 30296
= 7 14392
imp 30298 89
all 30299
imp 30300 89
+ 14397 5
= 798 30302
imp 30303 89
all 30304
imp 30305 89
imp 30306 89
imp 30301 30307
imp 30308 89
= 512 1
imp 30309 30310
imp 23767 30311
= 169 14485
imp 30313 89
all 30314
imp 30315 89
+ 14490 17
= 861 30317
imp 30318 89
all 30319
imp 30320 89
imp 30321 89
imp 30316 30322
imp 30323 89
= 7 14485
imp 30325 89
all 30326
imp 30327 89
+ 14490 5
= 861 30329
imp 30330 89
all 30331
imp 30332 89
imp 30333 89
imp 30328 30334
imp 30335 89
imp 30336 104
imp 30324 30337
all 30338
* 222 861
s 30340
= 169 30341
imp 30342 89
all 30343
imp 30344 89
* 1 30341
+ 30346 17
= 1098 30347
imp 30348 89
all 30349
imp 30350 89
imp 30351 89
imp 30345 30352
imp 30353 89
= 7 30341
imp 30355 89
all 30356
imp 30357 89
+ 30346 5
= 1098 30359
imp 30360 89
all 30361
imp 30362 89
imp 30363 89
imp 30358 30364
imp 30365 89
imp 30366 104
imp 30354 30367
all 30368
all 30369
= 1733 462
imp 30371 89
all 30372
imp 30373 89
imp 30374 89
imp 460 30375
imp 30376 89
= 1733 617
imp 30378 89
all 30379
imp 30380 89
imp 30381 89
imp 616 30382
imp 30383 89
imp 30384 104
imp 30377 30385
all 30386
all 30387
all 30388
spec 630 690 3952
spec 30389 519 30390
spec 30370 1020 30391
spec 30339 364 30392
spec 30312 17 30393
mp 1281 30394 3952
mp 1333 30395 3952
mp 1364 3952 30396
= 7 14407
imp 30398 89
all 30399
imp 30400 89
+ 14412 5
= 798 30402
imp 30403 89
all 30404
imp 30405 89
imp 30406 89
imp 30401 30407
imp 30408 89
imp 30409 26435
imp 23779 30410
= 7 14500
imp 30412 89
all 30413
imp 30414 89
+ 14505 5
= 861 30416
imp 30417 89
all 30418
imp 30419 89
imp 30420 89
imp 30415 30421
imp 30422 89
imp 30423 104
imp 14513 30424
all 30425
spec 30370 1037 30391
spec 30426 127 30427
spec 30411 5 30428
mp 1298 30429 3952
mp 1345 30430 3952
mp 1365 3952 30431
imp 14435 8488
imp 23791 30433
imp 14528 104
imp 23833 30435
all 30436
spec 30370 1054 30391
spec 30437 112 30438
spec 30434 1 30439
mp 1315 30440 3952
mp 1357 30441 3952
mp 1366 30432 30442
intro 30443
mp 1369 30397 30444
intro 30445
intro 30446
mp 1357 3952 3952
intro 30448
intro 30449
mp 1359 3952 30450
intro 30451
dne 30452
mp 1357 30447 30453
intro 30454
mp 1345 3952 3952
intro 30456
intro 30457
mp 1359 3952 30458
intro 30459
dne 30460
mp 1345 30455 30461
intro 30462
mp 1360 3952 3952
intro 30464
intro 30465
mp 1362 3952 30466
intro 30467
dne 30468
mp 1360 30463 30469
intro 30470
mp 1333 3952 3952
intro 30472
intro 30473
mp 1362 3952 30474
intro 30475
dne 30476
mp 1333 30471 30477
intro 30478
mp 1363 30479 3952
intro 30480
mp 1315 3952 3952
intro 30482
intro 30483
mp 1317 3952 30484
intro 30485
dne 30486
mp 1315 30481 30487
intro 30488
mp 1298 3952 3952
intro 30490
intro 30491
mp 1317 3952 30492
intro 30493
dne 30494
mp 1298 30489 30495
intro 30496
mp 1318 3952 3952
intro 30498
intro 30499
mp 1320 3952 30500
intro 30501
dne 30502
mp 1318 30497 30503
intro 30504
mp 1281 3952 3952
intro 30506
intro 30507
mp 1320 3952 30508
intro 30509
dne 30510
mp 1281 30505 30511
intro 30512
mp 1321 30513 3952
intro 30514
intro 30515
gen 30516
gen 30517
gen 30518
gen 30519
gen 30520
gen 30521
gen 30522
gen 30523
gen 30524
mp 1383 30297 30525
intro 30526
= 7 23181
imp 30528 89
all 30529
imp 30530 89
+ 23186 5
= 861 30532
imp 30533 89
all 30534
imp 30535 89
imp 30536 89
imp 30531 30537
imp 30538 89
imp 30539 89
all 30540
imp 1107 89
all 30542
imp 30543 89
= 1733 257
imp 30545 89
all 30546
imp 30547 89
imp 30548 89
imp 246 30549
imp 30550 89
imp 30551 89
all 30552
imp 30553 89
all 30554
spec 274 739 3952
spec 30555 690 30556
spec 30544 2352 30557
= 7 23235
imp 30559 89
all 30560
imp 30561 89
+ 23240 5
= 1098 30563
imp 30564 89
all 30565
imp 30566 89
imp 30567 89
imp 30562 30568
imp 30569 89
* 849 1585
s 30571
* 30572 690
s 30573
= 562 30574
imp 30575 89
all 30576
imp 30577 89
* 1 30574
+ 30579 127
= 739 30580
imp 30581 89
all 30582
imp 30583 89
imp 30584 89
imp 30578 30585
imp 30586 89
= 7 30574
imp 30588 89
all 30589
imp 30590 89
+ 30579 5
= 739 30592
imp 30593 89
all 30594
imp 30595 89
imp 30596 89
imp 30591 30597
imp 30598 89
* 849 2166
s 30600
* 30601 739
s 30602
= 169 30603
imp 30604 89
all 30605
imp 30606 89
* 1 30603
+ 30608 17
= 798 30609
imp 30610 89
all 30611
imp 30612 89
imp 30613 89
imp 30607 30614
imp 30615 89
= 7 30603
imp 30617 89
all 30618
imp 30619 89
+ 30608 5
= 798 30621
imp 30622 89
all 30623
imp 30624 89
imp 30625 89
imp 30620 30626
imp 30627 89
imp 30628 104
imp 30616 30629
* 849 27999
s 30631
* 30632 798
s 30633
= 169 30634
imp 30635 89
all 30636
imp 30637 89
* 1 30634
+ 30639 17
= 861 30640
imp 30641 89
all 30642
imp 30643 89
imp 30644 89
imp 30638 30645
imp 30646 89
= 7 30634
imp 30648 89
all 30649
imp 30650 89
+ 30639 5
= 861 30652
imp 30653 89
all 30654
imp 30655 89
imp 30656 89
imp 30651 30657
imp 30658 89
imp 30659 104
imp 30647 30660
all 30661
spec 30370 1181 30391
spec 30662 1 30663
spec 30630 112 30664
* 6 739
s 30666
= 169 30667
imp 30668 89
all 30669
imp 30670 89
* 1 30667
+ 30672 17
= 798 30673
imp 30674 89
all 30675
imp 30676 89
imp 30677 89
imp 30671 30678
imp 30679 89
+ 1020 879
+ 850 13726
= 30682 1
+ 512 512
+ 512 30684
+ 127 30685
+ 127 30686
+ 127 30687
= 1 30571
= 30571 1
* 7748 29723
+ 364 519
* 7748 30692
= 30693 1
+ 127 30684
+ 127 30695
+ 29723 30696
+ 519 519
+ 364 30698
+ 364 30699
+ 30692 30700
= 30701 1
+ 512 30696
+ 127 30703
+ 519 30700
+ 364 30705
= 30706 4569
= 30705 1
+ 512 30695
+ 127 30709
+ 519 30699
+ 364 30711
= 30712 4569
+ 519 4569
+ 364 22321
= 30714 30715
+ 690 8
+ 5 12866
= 30717 30718
all 30719
spec 34 512 3952
spec 30720 127 30721
spec 30716 30684 30722
refl 30710
law 30724
subst 30713 30709 30686 30723 30725
spec 30716 30695 30722
subst 30708 30710 30687 30726 30727
refl 30704
law 30729
subst 30707 30703 30687 30728 30730
+ 30692 1
= 30732 30715
+ 29743 1
= 30734 12960
all 30735
spec 23 127 3952
spec 30736 512 30737
spec 30733 30696 30738
subst 30702 30704 30688 30731 30739
* 51 29723
* 7458 29723
+ 30741 30742
* 51 30692
* 7458 30692
+ 30744 30745
= 30746 1
+ 29723 30742
+ 30692 30745
= 30749 30732
= 30745 1
+ 29723 29723
+ 30692 30692
= 30753 1
+ 512 29723
+ 127 30755
+ 519 30692
+ 364 30757
= 30758 4569
spec 30716 512 30722
refl 30756
law 30761
subst 30759 30755 30695 30760 30762
spec 30733 29723 30738
subst 30754 30756 30696 30763 30764
+ 30741 30741
+ 30744 30744
= 30767 1
+ 29723 30741
+ 30692 30744
= 30770 30732
= 30744 1
* 51 127
* 51 512
+ 30773 30774
* 51 364
* 51 519
+ 30776 30777
= 30778 1
+ 127 30774
+ 364 30777
= 30781 4569
spec 56 512 3952
refl 30780
law 30784
subst 30782 30774 512 30783 30785
+ 1 30777
= 30778 30787
spec 56 127 3952
refl 30775
law 30790
subst 30788 30773 127 30789 30791
subst 30779 30780 29723 30786 30792
* 51 4569
+ 30776 55
= 30794 30795
spec 8064 127 8065
spec 30796 512 30797
subst 30772 30775 29723 30793 30798
refl 30769
law 30800
subst 30771 30741 29723 30799 30801
+ 1 30744
= 30767 30803
refl 30766
law 30805
subst 30804 30741 29723 30799 30806
subst 30768 30769 30752 30802 30807
spec 8080 29723 8086
subst 30751 30766 30752 30808 30809
subst 30751 30752 30696 30765 30810
refl 30748
law 30812
subst 30750 30742 30696 30811 30813
+ 1 30745
= 30746 30815
refl 30743
law 30817
subst 30816 30741 29723 30799 30818
subst 30747 30748 30697 30814 30819
* 7748 1
+ 55 8078
= 30821 30822
spec 8084 7458 8085
spec 30823 29723 30824
subst 30694 30743 30697 30820 30825
subst 30694 30697 30688 30740 30826
* 7748 1180
* 7748 1585
= 30829 30821
refl 30828
law 30831
subst 30830 1180 29723 29725 30832
* 1 1585
= 30571 30834
refl 1181
law 30836
subst 30835 849 7748 7783 30837
subst 30690 30828 30691 30833 30838
subst 30690 30691 30688 30827 30839
subst 30689 1181 30688 30840 30837
+ 127 127
+ 127 30842
+ 30685 30843
+ 519 30698
+ 364 364
+ 364 30846
+ 30845 30847
= 30848 1
+ 127 30696
+ 512 30850
+ 364 30700
+ 519 30852
= 30853 1
spec 30716 30696 30722
subst 30854 30704 30688 30731 30855
+ 30684 30843
+ 512 30857
+ 30698 30847
+ 519 30859
= 30860 22321
= 30859 1
+ 127 29723
+ 127 30863
+ 512 30864
+ 364 30692
+ 364 30866
+ 519 30867
= 30868 1
+ 512 30863
+ 127 30870
+ 519 30866
+ 364 30872
= 30873 4569
= 30872 1
spec 30716 29723 30722
subst 30875 30756 30696 30763 30876
refl 30871
law 30878
subst 30874 30870 30696 30877 30879
spec 30716 30863 30722
subst 30869 30871 30850 30880 30881
+ 512 30843
+ 512 30883
+ 519 30847
+ 519 30885
= 30886 22321
= 30885 1
+ 512 30842
+ 127 30889
+ 519 30846
+ 364 30891
= 30892 4569
= 30891 1
+ 127 1180
+ 364 1585
= 30896 4569
refl 30895
law 30898
subst 30897 1180 29723 29725 30899
spec 30716 127 30722
subst 30894 30895 30863 30900 30901
refl 30890
law 30903
subst 30893 30889 30863 30902 30904
spec 30716 30842 30722
subst 30888 30890 30864 30905 30906
refl 30884
law 30908
subst 30887 30883 30864 30907 30909
+ 30698 1
+ 519 22321
= 30911 30912
+ 690 5
+ 30914 1
= 30915 30717
all 30916
spec 23 512 3952
spec 30917 512 30918
spec 30913 30843 30919
subst 30862 30884 30865 30910 30920
subst 30862 30865 30850 30882 30921
refl 30858
law 30923
subst 30861 30857 30850 30922 30924
+ 30845 1
+ 519 30911
= 30926 30927
spec 30917 30684 30918
spec 30928 30843 30929
subst 30849 30858 30851 30925 30930
subst 30849 30851 30688 30856 30931
+ 30685 879
+ 30845 13726
= 30934 30926
= 13726 1
* 7748 127
* 7748 364
= 30938 1
* 7458 127
+ 30773 30940
* 7458 364
+ 30776 30942
= 30943 1
+ 127 30940
+ 364 30942
= 30946 4569
= 30942 1
+ 30773 30773
+ 30776 30776
= 30950 1
+ 127 30773
+ 364 30776
= 30953 4569
refl 30952
law 30955
subst 30954 30773 127 30789 30956
+ 1 30776
= 30950 30958
refl 30949
law 30960
subst 30959 30773 127 30789 30961
subst 30951 30952 30842 30957 30962
spec 8080 127 8086
subst 30948 30949 30842 30963 30964
refl 30945
law 30966
subst 30947 30940 30842 30965 30967
+ 1 30942
= 30943 30969
refl 30941
law 30971
subst 30970 30773 127 30789 30972
subst 30944 30945 30843 30968 30973
spec 30823 127 30824
subst 30939 30941 30843 30974 30975
* 1 364
= 13726 30977
refl 879
law 30979
subst 30978 849 7748 7783 30980
subst 30936 30937 30843 30976 30981
refl 30933
law 30983
subst 30935 879 30843 30982 30984
+ 1 13726
= 30682 30986
= 850 1
* 7748 512
* 7748 519
= 30990 1
* 7458 512
+ 30774 30992
* 7458 519
+ 30777 30994
= 30995 1
+ 512 30992
+ 519 30994
= 30998 22321
= 30994 1
+ 30774 30774
+ 30777 30777
= 31002 1
+ 512 30774
+ 519 30777
= 31005 22321
refl 31004
law 31007
subst 31006 30774 512 30783 31008
= 31002 30787
refl 31001
law 31011
subst 31010 30774 512 30783 31012
subst 31003 31004 30684 31009 31013
spec 8080 512 8086
subst 31000 31001 30684 31014 31015
refl 30997
law 31017
subst 30999 30992 30684 31016 31018
+ 1 30994
= 30995 31020
refl 30993
law 31022
subst 31021 30774 512 30783 31023
subst 30996 30997 30685 31019 31024
spec 30823 512 30824
subst 30991 30993 30685 31025 31026
* 1 519
= 850 31028
refl 1020
law 31030
subst 31029 849 7748 7783 31031
subst 30988 30989 30685 31027 31032
refl 30681
law 31034
subst 30987 1020 30685 31033 31035
subst 30683 30933 30844 30985 31036
subst 30683 30844 30688 30932 31037
subst 30683 30688 1181 30841 31038
+ 13727 1
= 31040 1020
imp 31041 89
all 31042
imp 31043 89
+ 1021 1
= 31045 850
imp 31046 89
all 31047
imp 31048 89
+ 1011 1020
s 31050
* 31051 739
s 31052
= 7 31053
imp 31054 89
all 31055
imp 31056 89
* 1 31053
+ 31058 5
= 798 31059
imp 31060 89
all 31061
imp 31062 89
imp 31063 89
imp 31057 31064
imp 31065 89
imp 30570 31066
imp 31049 31067
spec 24874 879 3952
spec 31068 1 31069
+ 8919 1
= 31071 1020
imp 31072 89
all 31073
imp 31074 89
= 31040 8919
imp 31076 89
all 31077
imp 31078 89
= 31045 13582
imp 31080 89
all 31081
imp 31082 89
+ 13582 1
= 31084 5
imp 31085 89
all 31086
imp 31087 89
= 31045 5
imp 31089 89
all 31090
imp 31091 89
imp 31088 31092
imp 31083 31093
+ 1266 1
= 31095 17
imp 31096 89
all 31097
imp 31098 89
= 31095 5
imp 31100 89
all 31101
imp 31102 89
imp 108 31103
imp 31099 31104
all 31105
spec 125 880 3952
spec 31106 16451 31107
spec 31094 13726 31108
+ 880 848
= 31110 16451
spec 31077 848 3952
+ 13727 848
= 31113 1
+ 51 30843
+ 51 31115
+ 51 31116
= 1 8919
= 8919 1
* 7748 4507
* 7748 12852
= 31121 1
+ 51 30842
+ 51 31123
+ 4507 31124
+ 51 30846
+ 51 31126
+ 12852 31127
= 31128 1
+ 127 31124
+ 51 31130
+ 364 31127
+ 51 31132
= 31133 216
= 31132 1
+ 127 31123
+ 51 31136
+ 364 31126
+ 51 31138
= 31139 216
spec 12959 30842 12966
refl 31137
law 31142
subst 31140 31136 31115 31141 31143
spec 12959 31123 12966
subst 31135 31137 31116 31144 31145
refl 31131
law 31147
subst 31134 31130 31116 31146 31148
spec 12972 31124 12973
subst 31129 31131 31117 31149 31150
* 51 4507
* 7458 4507
+ 31152 31153
* 51 12852
* 7458 12852
+ 31155 31156
= 31157 1
+ 4507 31153
+ 12852 31156
= 31160 12971
= 31156 1
+ 4507 4507
+ 12852 12852
= 31164 1
+ 127 4507
+ 51 31166
+ 364 12852
+ 51 31168
= 31169 216
spec 12959 127 12966
refl 31167
law 31172
subst 31170 31166 31123 31171 31173
spec 12972 4507 12973
subst 31165 31167 31124 31174 31175
+ 31152 31152
+ 31155 31155
= 31178 1
+ 4507 31152
+ 12852 31155
= 31181 12971
= 31155 1
+ 8037 30773
+ 8037 30776
= 31185 1
+ 51 30773
+ 51 30776
= 31188 216
refl 31187
law 31190
subst 31189 30773 127 30789 31191
= 31185 30958
refl 31184
law 31194
subst 31193 8037 51 8052 31195
subst 31186 31187 4507 31192 31196
spec 8059 127 8066
subst 31183 31184 4507 31197 31198
refl 31180
law 31200
subst 31182 31152 4507 31199 31201
+ 1 31155
= 31178 31203
refl 31177
law 31205
subst 31204 31152 4507 31199 31206
subst 31179 31180 31163 31202 31207
spec 8080 4507 8086
subst 31162 31177 31163 31208 31209
subst 31162 31163 31124 31176 31210
refl 31159
law 31212
subst 31161 31153 31124 31211 31213
+ 1 31156
= 31157 31215
refl 31154
law 31217
subst 31216 31152 4507 31199 31218
subst 31158 31159 31125 31214 31219
spec 30823 4507 30824
subst 31122 31154 31125 31220 31221
subst 31122 31125 31117 31151 31222
* 7748 561
* 7748 563
= 31225 30821
refl 31224
law 31227
subst 31226 561 4507 12916 31228
* 1 563
= 8919 31230
refl 16451
law 31232
subst 31231 849 7748 7783 31233
subst 31119 31224 31120 31229 31234
subst 31119 31120 31117 31223 31235
subst 31118 16451 31117 31236 31233
+ 31115 7458
+ 51 30847
+ 31239 7458
= 31240 1
+ 30843 7458
+ 51 31242
+ 30847 7458
+ 51 31244
= 31245 216
= 31244 1
+ 30842 7458
+ 127 31248
+ 30846 7458
+ 364 31250
= 31251 4569
= 31250 1
+ 51 4507
+ 127 31254
+ 51 12852
+ 364 31256
= 31257 1
spec 12959 4507 12966
subst 31258 31167 31124 31174 31259
+ 127 7458
+ 127 31261
+ 364 7458
+ 364 31263
= 31264 4569
= 31263 1
+ 51 4451
+ 51 12899
= 31268 216
refl 31267
law 31270
subst 31269 4451 4507 12898 31271
spec 12959 51 12966
subst 31266 31267 31254 31272 31273
refl 31262
law 31275
subst 31265 31261 31254 31274 31276
+ 30846 1
+ 364 4569
= 31278 31279
spec 30736 127 30737
spec 31280 7458 31281
subst 31253 31262 31255 31277 31282
subst 31253 31255 31124 31260 31283
refl 31249
law 31285
subst 31252 31248 31124 31284 31286
+ 30847 1
+ 364 31278
= 31288 31289
spec 30736 30842 30737
spec 31290 7458 31291
subst 31247 31249 31130 31287 31292
subst 31247 31130 31116 31146 31293
refl 31243
law 31295
subst 31246 31242 31116 31294 31296
+ 31239 1
+ 51 31288
= 31298 31299
spec 4481 30843 4482
spec 31300 7458 31301
subst 31241 31243 31117 31297 31302
+ 31115 848
+ 31239 848
= 31305 31298
refl 31304
law 31307
subst 31306 848 7458 7478 31308
= 31113 7603
= 13727 1
+ 30843 51
+ 30847 51
= 31313 1
+ 30842 51
+ 127 31315
+ 30846 51
+ 364 31317
= 31318 4569
= 31317 1
+ 127 4451
+ 364 12899
= 31322 4569
refl 31321
law 31324
subst 31323 4451 4507 12898 31325
spec 31280 51 31281
subst 31320 31321 31166 31326 31327
subst 31320 31166 31123 31171 31328
refl 31316
law 31330
subst 31319 31315 31123 31329 31331
spec 31290 51 31291
subst 31314 31316 31136 31332 31333
subst 31314 31136 31115 31141 31334
s 30843
= 1 31313
+ 30843 0
s 31338
+ 30847 0
s 31340
= 31341 193
add0 30843
law 31343
refl 31339
law 31345
subst 31342 31338 30843 31344 31346
addS 30843 0
law 31348
subst 31314 31339 31336 31347 31349
refl 31312
law 31351
subst 31337 31312 31336 31350 31352
= 13727 193
refl 880
law 31355
subst 31354 879 30843 30982 31356
subst 31311 31336 31312 31353 31357
subst 31311 31312 31115 31335 31358
refl 31110
law 31360
subst 31310 880 31115 31359 31361
subst 31114 31304 31238 31309 31362
subst 31114 31238 31117 31303 31363
subst 31114 31117 16451 31237 31364
mp 31111 31112 31365
intro 31366
mp 31079 31109 31367
= 3904 849
imp 31369 89
all 31370
imp 31371 89
= 31084 1396
imp 31373 89
all 31374
imp 31375 89
imp 6456 31376
imp 31372 31377
+ 19766 1
= 31379 1396
imp 31380 89
all 31381
imp 31382 89
imp 108 31383
imp 31372 31384
all 31385
= 3904 112
imp 31387 89
all 31388
imp 31389 89
= 31379 148
imp 31391 89
all 31392
imp 31393 89
imp 108 31394
imp 31390 31395
all 31396
all 31397
spec 157 849 3952
spec 31398 849 31399
spec 31386 561 31400
spec 31378 364 31401
spec 92 849 3952
mp 31372 31402 31403
mp 5335 31404 3952
mp 31075 31368 31405
mp 31044 31070 31406
mp 30539 31407 3952
subst 30680 30681 1181 31039 31408
mp 30599 30665 31409
mp 30587 31410 3952
subst 30570 1 112 31411 3952
mp 23194 3952 31412
intro 31413
gen 31414
mp 30541 30558 31415
intro 31416
dne 31417
mp 1143 3952 31418
= 7 23196
imp 31420 89
all 31421
imp 31422 89
+ 23201 5
= 861 31424
imp 31425 89
all 31426
imp 31427 89
imp 31428 89
imp 31423 31429
imp 31430 89
imp 31431 89
all 31432
spec 30544 13538 30557
= 7 23250
imp 31435 89
all 31436
imp 31437 89
+ 23255 5
= 1098 31439
imp 31440 89
all 31441
imp 31442 89
imp 31443 89
imp 31438 31444
imp 31445 89
+ 30571 51
s 31447
* 31448 690
s 31449
= 665 31450
imp 31451 89
all 31452
imp 31453 89
* 1 31450
+ 31455 112
= 739 31456
imp 31457 89
all 31458
imp 31459 89
imp 31460 89
imp 31454 31461
imp 31462 89
= 7 31450
imp 31464 89
all 31465
imp 31466 89
+ 31455 5
= 739 31468
imp 31469 89
all 31470
imp 31471 89
imp 31472 89
imp 31467 31473
imp 31474 89
+ 30600 51
s 31476
* 31477 739
s 31478
= 169 31479
imp 31480 89
all 31481
imp 31482 89
* 1 31479
+ 31484 17
= 798 31485
imp 31486 89
all 31487
imp 31488 89
imp 31489 89
imp 31483 31490
imp 31491 89
= 7 31479
imp 31493 89
all 31494
imp 31495 89
+ 31484 5
= 798 31497
imp 31498 89
all 31499
imp 31500 89
imp 31501 89
imp 31496 31502
imp 31503 89
imp 31504 104
imp 31492 31505
+ 30631 51
s 31507
* 31508 798
s 31509
= 169 31510
imp 31511 89
all 31512
imp 31513 89
* 1 31510
+ 31515 17
= 861 31516
imp 31517 89
all 31518
imp 31519 89
imp 31520 89
imp 31514 31521
imp 31522 89
= 7 31510
imp 31524 89
all 31525
imp 31526 89
+ 31515 5
= 861 31528
imp 31529 89
all 31530
imp 31531 89
imp 31532 89
imp 31527 31533
imp 31534 89
imp 31535 104
imp 31523 31536
all 31537
spec 30370 1198 30391
spec 31538 1 31539
spec 31506 17 31540
+ 1020 896
+ 850 13743
= 31543 1
+ 51 30688
= 1 31447
= 31447 1
+ 30688 51
+ 364 30845
+ 364 31549
+ 364 31550
+ 31551 51
= 31552 1
+ 51 30687
+ 127 31554
spec 12959 30687 12966
+ 30687 51
+ 127 31557
+ 31550 51
+ 364 31559
= 31560 4569
= 31559 1
+ 51 30686
+ 127 31563
spec 12959 30686 12966
+ 30686 51
+ 127 31566
+ 31549 51
+ 364 31568
= 31569 4569
= 31568 1
+ 51 30685
+ 127 31572
spec 12959 30685 12966
+ 30685 51
+ 127 31575
+ 30845 51
+ 364 31577
= 31578 4569
= 31577 1
+ 51 30684
+ 512 31581
+ 519 216
+ 51 22321
= 31583 31584
spec 30720 51 30721
spec 31585 30684 31586
+ 30684 51
+ 512 31588
+ 30698 51
+ 519 31590
= 31591 22321
= 31590 1
+ 51 512
+ 512 31594
spec 31585 512 31586
+ 512 51
+ 512 31597
+ 519 12923
= 31599 22321
spec 26426 51 26427
refl 31598
law 31602
subst 31600 31597 31594 31601 31603
spec 30913 51 30919
subst 31593 31598 31595 31604 31605
subst 31593 31595 31581 31596 31606
refl 31589
law 31608
subst 31592 31588 31581 31607 31609
spec 30928 51 30929
subst 31580 31589 31582 31610 31611
subst 31580 31582 31572 31587 31612
refl 31576
law 31614
subst 31579 31575 31572 31613 31615
+ 31549 1
+ 364 30926
= 31617 31618
spec 30736 30685 30737
spec 31619 51 31620
subst 31571 31576 31573 31616 31621
subst 31571 31573 31563 31574 31622
refl 31567
law 31624
subst 31570 31566 31563 31623 31625
+ 31550 1
+ 364 31617
= 31627 31628
spec 30736 30686 30737
spec 31629 51 31630
subst 31562 31567 31564 31626 31631
subst 31562 31564 31554 31565 31632
refl 31558
law 31634
subst 31561 31557 31554 31633 31635
+ 31551 1
+ 364 31627
= 31637 31638
spec 30736 30687 30737
spec 31639 51 31640
subst 31553 31558 31555 31636 31641
subst 31553 31555 31545 31556 31642
+ 1 51
= 31447 31644
refl 1198
law 31646
subst 31645 1181 30688 30840 31647
subst 31547 31548 31545 31643 31648
subst 31546 1198 31545 31649 31647
+ 30685 31115
+ 30845 31239
= 31652 1
+ 51 30850
+ 512 31654
+ 51 30852
+ 519 31656
= 31657 1
+ 51 30851
+ 51 30853
= 31660 216
refl 31659
law 31662
subst 31661 30851 30688 30856 31663
spec 31585 30850 31586
subst 31658 31659 31545 31664 31665
+ 30684 31115
+ 512 31667
+ 30698 31239
+ 519 31669
= 31670 22321
= 31669 1
+ 51 30864
+ 512 31673
+ 51 30867
+ 519 31675
= 31676 1
+ 51 30865
+ 51 30868
= 31679 216
refl 31678
law 31681
subst 31680 30865 30850 30882 31682
spec 31585 30864 31586
subst 31677 31678 31654 31683 31684
+ 512 31115
+ 512 31686
+ 519 31239
+ 519 31688
= 31689 22321
= 31688 1
+ 51 30883
+ 51 30885
= 31693 216
refl 31692
law 31695
subst 31694 30883 30864 30907 31696
spec 31585 30843 31586
subst 31691 31692 31673 31697 31698
refl 31687
law 31700
subst 31690 31686 31673 31699 31701
spec 30913 31115 30919
subst 31672 31687 31674 31702 31703
subst 31672 31674 31654 31685 31704
refl 31668
law 31706
subst 31671 31667 31654 31705 31707
spec 30928 31115 30929
subst 31653 31668 31655 31708 31709
subst 31653 31655 31545 31666 31710
+ 30685 896
+ 30845 13743
= 31713 30926
= 13743 1
= 13743 31644
refl 896
law 31717
subst 31716 879 30843 30982 31718
subst 31715 31312 31115 31335 31719
refl 31712
law 31721
subst 31714 896 31115 31720 31722
+ 1 13743
= 31543 31724
refl 31542
law 31726
subst 31725 1020 30685 31033 31727
subst 31544 31712 31651 31723 31728
subst 31544 31651 31545 31711 31729
subst 31544 31545 1198 31650 31730
+ 13744 1
= 31732 1020
imp 31733 89
all 31734
imp 31735 89
+ 1038 1
= 31737 850
imp 31738 89
all 31739
imp 31740 89
+ 1011 1037
s 31742
* 31743 739
s 31744
= 7 31745
imp 31746 89
all 31747
imp 31748 89
* 1 31745
+ 31750 5
= 798 31751
imp 31752 89
all 31753
imp 31754 89
imp 31755 89
imp 31749 31756
imp 31757 89
imp 31446 31758
imp 31741 31759
spec 24874 896 3952
spec 31760 1 31761
= 31732 8919
imp 31763 89
all 31764
imp 31765 89
= 31737 13582
imp 31767 89
all 31768
imp 31769 89
= 31737 5
imp 31771 89
all 31772
imp 31773 89
imp 31088 31774
imp 31770 31775
+ 1283 1
= 31777 17
imp 31778 89
all 31779
imp 31780 89
= 31777 5
imp 31782 89
all 31783
imp 31784 89
imp 108 31785
imp 31781 31786
all 31787
spec 125 897 3952
spec 31788 16451 31789
spec 31776 13726 31790
+ 897 51
= 31792 16451
spec 31764 51 3952
+ 13744 51
= 31795 1
+ 31116 51
+ 51 31239
+ 31798 51
= 31799 1
+ 31115 51
+ 51 31801
+ 31239 51
+ 51 31803
= 31804 216
= 31803 1
+ 51 31312
+ 51 31313
= 31808 216
refl 31807
law 31810
subst 31809 31312 31115 31335 31811
spec 31300 51 31301
subst 31806 31807 31116 31812 31813
refl 31802
law 31815
subst 31805 31801 31116 31814 31816
+ 31798 1
+ 51 31298
= 31818 31819
spec 4481 31115 4482
spec 31820 51 31821
subst 31800 31802 31117 31817 31822
= 31795 31644
= 13744 1
s 31115
= 1 31803
+ 31115 0
s 31828
+ 31239 0
s 31830
= 31831 193
add0 31115
law 31833
refl 31829
law 31835
subst 31832 31828 31115 31834 31836
addS 31115 0
law 31838
subst 31806 31829 31826 31837 31839
refl 31801
law 31841
subst 31827 31801 31826 31840 31842
= 13744 193
refl 897
law 31845
subst 31844 896 31115 31720 31846
subst 31825 31826 31801 31843 31847
subst 31825 31801 31116 31814 31848
refl 31792
law 31850
subst 31824 897 31116 31849 31851
subst 31796 31797 31117 31823 31852
subst 31796 31117 16451 31237 31853
mp 31793 31794 31854
intro 31855
mp 31766 31791 31856
mp 31075 31857 31405
mp 31736 31762 31858
mp 31431 31859 3952
subst 30680 31542 1198 31731 31860
mp 31475 31541 31861
mp 31463 31862 3952
subst 31446 1 17 31863 3952
mp 23209 3952 31864
intro 31865
gen 31866
mp 31433 31434 31867
intro 31868
dne 31869
mp 1158 3952 31870
all 23225
spec 30544 13555 30557
= 169 23211
imp 31874 89
all 31875
imp 31876 89
+ 23216 17
= 861 31878
imp 31879 89
all 31880
imp 31881 89
imp 31882 89
imp 31877 31883
imp 31884 89
+ 30571 848
s 31886
* 31887 690
s 31888
= 169 31889
imp 31890 89
all 31891
imp 31892 89
* 1 31889
+ 31894 17
= 739 31895
imp 31896 89
all 31897
imp 31898 89
imp 31899 89
imp 31893 31900
imp 31901 89
= 7 31889
imp 31903 89
all 31904
imp 31905 89
+ 31894 5
= 739 31907
imp 31908 89
all 31909
imp 31910 89
imp 31911 89
imp 31906 31912
imp 31913 89
+ 30600 848
s 31915
* 31916 739
s 31917
= 169 31918
imp 31919 89
all 31920
imp 31921 89
* 1 31918
+ 31923 17
= 798 31924
imp 31925 89
all 31926
imp 31927 89
imp 31928 89
imp 31922 31929
imp 31930 89
= 7 31918
imp 31932 89
all 31933
imp 31934 89
+ 31923 5
= 798 31936
imp 31937 89
all 31938
imp 31939 89
imp 31940 89
imp 31935 31941
imp 31942 89
imp 31943 104
imp 31931 31944
+ 30631 848
s 31946
* 31947 798
s 31948
= 169 31949
imp 31950 89
all 31951
imp 31952 89
* 1 31949
+ 31954 17
= 861 31955
imp 31956 89
all 31957
imp 31958 89
imp 31959 89
imp 31953 31960
imp 31961 89
= 7 31949
imp 31963 89
all 31964
imp 31965 89
+ 31954 5
= 861 31967
imp 31968 89
all 31969
imp 31970 89
imp 31971 89
imp 31966 31972
imp 31973 89
imp 31974 104
imp 31962 31975
all 31976
spec 30370 1215 30391
spec 31977 1 31978
spec 31945 5 31979
+ 1020 913
+ 850 13760
= 31982 1
+ 51 31545
= 1 31886
= 31886 1
+ 30688 7458
+ 31551 7458
= 31988 1
+ 51 31554
+ 127 31990
+ 51 31550
+ 51 31992
+ 364 31993
= 31994 1
+ 51 31555
+ 364 31992
+ 51 31997
= 31998 216
refl 31996
law 32000
subst 31999 31555 31545 31556 32001
spec 12959 31554 12966
subst 31995 31996 31984 32002 32003
+ 30687 7458
+ 127 32005
+ 31550 7458
+ 364 32007
= 32008 4569
= 32007 1
+ 51 31563
+ 127 32011
+ 51 31549
+ 51 32013
+ 364 32014
= 32015 1
+ 51 31564
+ 364 32013
+ 51 32018
= 32019 216
refl 32017
law 32021
subst 32020 31564 31554 31565 32022
spec 12959 31563 12966
subst 32016 32017 31990 32023 32024
+ 30686 7458
+ 127 32026
+ 31549 7458
+ 364 32028
= 32029 4569
= 32028 1
+ 51 31572
+ 127 32032
+ 51 30845
+ 51 32034
+ 364 32035
= 32036 1
+ 51 31573
+ 364 32034
+ 51 32039
= 32040 216
refl 32038
law 32042
subst 32041 31573 31563 31574 32043
spec 12959 31572 12966
subst 32037 32038 32011 32044 32045
+ 30685 7458
+ 127 32047
+ 30845 7458
+ 364 32049
= 32050 4569
= 32049 1
+ 51 31581
+ 512 32053
+ 51 30698
+ 51 32055
+ 519 32056
= 32057 1
+ 51 31582
+ 519 32055
+ 51 32060
= 32061 216
refl 32059
law 32063
subst 32062 31582 31572 31587 32064
spec 31585 31581 31586
subst 32058 32059 32032 32065 32066
+ 30684 7458
+ 512 32068
+ 30698 7458
+ 519 32070
= 32071 22321
= 32070 1
+ 51 31594
+ 512 32074
+ 51 12849
+ 519 32076
= 32077 1
+ 51 31595
+ 519 12849
+ 51 32080
= 32081 216
refl 32079
law 32083
subst 32082 31595 31581 31596 32084
spec 31585 31594 31586
subst 32078 32079 32053 32085 32086
+ 512 7458
+ 512 32088
+ 519 7458
+ 519 32090
= 32091 22321
= 32090 1
+ 51 31597
+ 51 12923
= 32095 216
refl 32094
law 32097
subst 32096 31597 31594 31601 32098
spec 31585 51 31586
subst 32093 32094 32074 32099 32100
refl 32089
law 32102
subst 32092 32088 32074 32101 32103
spec 30913 7458 30919
subst 32073 32089 32075 32104 32105
subst 32073 32075 32053 32087 32106
refl 32069
law 32108
subst 32072 32068 32053 32107 32109
spec 30928 7458 30929
subst 32052 32069 32054 32110 32111
subst 32052 32054 32032 32067 32112
refl 32048
law 32114
subst 32051 32047 32032 32113 32115
spec 31619 7458 31620
subst 32031 32048 32033 32116 32117
subst 32031 32033 32011 32046 32118
refl 32027
law 32120
subst 32030 32026 32011 32119 32121
spec 31629 7458 31630
subst 32010 32027 32012 32122 32123
subst 32010 32012 31990 32025 32124
refl 32006
law 32126
subst 32009 32005 31990 32125 32127
spec 31639 7458 31640
subst 31989 32006 31991 32128 32129
subst 31989 31991 31984 32004 32130
+ 30688 848
+ 31551 848
= 32133 31637
refl 32132
law 32135
subst 32134 848 7458 7478 32136
= 31886 7603
refl 1215
law 32139
subst 32138 1181 30688 30840 32140
subst 31986 32132 31987 32137 32141
subst 31986 31987 31984 32131 32142
subst 31985 1215 31984 32143 32140
+ 30685 31116
+ 30845 31798
= 32146 1
+ 51 31654
+ 512 32148
+ 51 31656
+ 519 32150
= 32151 1
+ 51 31655
+ 51 31657
= 32154 216
refl 32153
law 32156
subst 32155 31655 31545 31666 32157
spec 31585 31654 31586
subst 32152 32153 31984 32158 32159
+ 30684 31116
+ 512 32161
+ 30698 31798
+ 519 32163
= 32164 22321
= 32163 1
+ 51 31673
+ 512 32167
+ 51 31675
+ 519 32169
= 32170 1
+ 51 31674
+ 51 31676
= 32173 216
refl 32172
law 32175
subst 32174 31674 31654 31685 32176
spec 31585 31673 31586
subst 32171 32172 32148 32177 32178
+ 512 31116
+ 512 32180
+ 519 31798
+ 519 32182
= 32183 22321
= 32182 1
+ 51 31686
+ 51 31688
= 32187 216
refl 32186
law 32189
subst 32188 31686 31673 31699 32190
spec 31585 31115 31586
subst 32185 32186 32167 32191 32192
refl 32181
law 32194
subst 32184 32180 32167 32193 32195
spec 30913 31116 30919
subst 32166 32181 32168 32196 32197
subst 32166 32168 32148 32179 32198
refl 32162
law 32200
subst 32165 32161 32148 32199 32201
spec 30928 31116 30929
subst 32147 32162 32149 32202 32203
subst 32147 32149 31984 32160 32204
+ 30685 913
+ 30845 13760
= 32207 30926
= 13760 1
+ 30843 848
+ 30847 848
= 32211 31288
refl 32210
law 32213
subst 32212 848 7458 7478 32214
= 13760 7603
refl 913
law 32217
subst 32216 879 30843 30982 32218
subst 32209 32210 31242 32215 32219
subst 32209 31242 31116 31294 32220
refl 32206
law 32222
subst 32208 913 31116 32221 32223
+ 1 13760
= 31982 32225
refl 31981
law 32227
subst 32226 1020 30685 31033 32228
subst 31983 32206 32145 32224 32229
subst 31983 32145 31984 32205 32230
subst 31983 31984 1215 32144 32231
+ 13761 1
= 32233 1020
imp 32234 89
all 32235
imp 32236 89
+ 1055 1
= 32238 850
imp 32239 89
all 32240
imp 32241 89
+ 1011 1054
s 32243
* 32244 739
s 32245
= 7 32246
imp 32247 89
all 32248
imp 32249 89
* 1 32246
+ 32251 5
= 798 32252
imp 32253 89
all 32254
imp 32255 89
imp 32256 89
imp 32250 32257
imp 32258 89
imp 23278 32259
imp 32242 32260
spec 24874 913 3952
spec 32261 1 32262
= 32233 8919
imp 32264 89
all 32265
imp 32266 89
= 32238 13582
imp 32268 89
all 32269
imp 32270 89
= 32238 5
imp 32272 89
all 32273
imp 32274 89
imp 31088 32275
imp 32271 32276
+ 1300 1
= 32278 17
imp 32279 89
all 32280
imp 32281 89
= 32278 5
imp 32283 89
all 32284
imp 32285 89
imp 108 32286
imp 32282 32287
all 32288
spec 125 914 3952
spec 32289 16451 32290
spec 32277 13726 32291
+ 914 0
= 32293 16451
spec 32265 0 3952
+ 13761 0
= 32296 1
+ 31117 0
add0 31117
law 32299
= 32296 4097
= 13761 1
s 31116
= 1 31799
+ 31116 0
s 32305
+ 31798 0
s 32307
= 32308 193
add0 31116
law 32310
refl 32306
law 32312
subst 32309 32305 31116 32311 32313
addS 31116 0
law 32315
subst 31800 32306 32303 32314 32316
refl 31797
law 32318
subst 32304 31797 32303 32317 32319
= 13761 193
refl 914
law 32322
subst 32321 913 31116 32221 32323
subst 32302 32303 31797 32320 32324
subst 32302 31797 31117 31823 32325
refl 32293
law 32327
subst 32301 914 31117 32326 32328
subst 32297 32298 31117 32300 32329
subst 32297 31117 16451 31237 32330
mp 32294 32295 32331
intro 32332
mp 32267 32292 32333
mp 31075 32334 31405
mp 32237 32263 32335
mp 23224 32336 3952
subst 30680 31981 1215 32232 32337
mp 31914 31980 32338
mp 31902 32339 3952
subst 23278 1 5 32340 3952
mp 31885 3952 32341
intro 32342
gen 32343
mp 31872 31873 32344
intro 32345
dne 32346
mp 1173 31871 32347
intro 32348
mp 1176 31419 32349
intro 32350
intro 32351
mp 1231 3952 3952
intro 32353
intro 32354
mp 1233 3952 32355
intro 32356
dne 32357
mp 1231 32352 32358
intro 32359
mp 1214 3952 3952
intro 32361
intro 32362
mp 1233 3952 32363
intro 32364
dne 32365
mp 1214 32360 32366
intro 32367
mp 1234 3952 3952
intro 32369
intro 32370
mp 1236 3952 32371
intro 32372
dne 32373
mp 1234 32368 32374
intro 32375
mp 1197 3952 3952
intro 32377
intro 32378
mp 1236 3952 32379
intro 32380
dne 32381
mp 1197 32376 32382
intro 32383
mp 1237 32384 3952
intro 32385
intro 32386
intro 32387
gen 32388
gen 32389
gen 32390
gen 32391
gen 32392
gen 32393
gen 32394
gen 32395
gen 32396
gen 32397
mp 1263 30527 32398
intro 32399
* 6 690
s 32401
= 562 32402
imp 32403 89
all 32404
imp 32405 89
* 1 32402
+ 32407 127
= 739 32408
imp 32409 89
all 32410
imp 32411 89
imp 32412 89
imp 32406 32413
imp 32414 89
+ 13726 2352
+ 364 112
* 849 32417
= 30681 1
+ 112 30847
+ 112 32420
+ 112 32421
= 1 1181
= 1181 1
+ 112 364
* 7748 32425
= 30691 1
+ 112 30846
+ 112 32428
+ 32425 32429
= 30697 1
+ 364 32429
+ 112 32432
= 30704 128
= 30703 1
+ 364 32428
+ 112 32436
= 30710 128
+ 512 128
+ 127 12961
= 32439 32440
+ 519 8
+ 5 22321
= 32442 32443
all 32444
spec 34 364 3952
spec 32445 112 32446
spec 32441 30846 32447
refl 32437
law 32449
subst 32438 32436 32420 32448 32450
spec 32441 32428 32447
subst 32435 32437 32421 32451 32452
refl 32433
law 32454
subst 32434 32432 32421 32453 32455
+ 29723 1
= 32457 32440
+ 475 1
= 32459 4568
all 32460
spec 23 112 3952
spec 32461 364 32462
spec 32458 32429 32463
subst 32431 32433 32422 32456 32464
* 51 32425
* 7458 32425
+ 32466 32467
= 30743 1
+ 32425 32467
= 30748 32457
= 30742 1
+ 32425 32425
= 30752 1
+ 364 32425
+ 112 32475
= 30756 128
spec 32441 364 32447
refl 32476
law 32479
subst 32477 32475 32428 32478 32480
spec 32458 32425 32463
subst 32474 32476 32429 32481 32482
+ 32466 32466
= 30766 1
+ 32425 32466
= 30769 32457
= 30741 1
+ 8040 30776
= 30775 1
+ 112 30776
= 30780 128
spec 56 364 3952
refl 32491
law 32494
subst 32492 30776 364 32493 32495
+ 1 30774
= 30775 32497
spec 56 112 3952
refl 32489
law 32500
subst 32498 8040 112 32499 32501
subst 32490 32491 32425 32496 32502
* 51 128
+ 30773 55
= 32504 32505
spec 8064 112 8065
spec 32506 364 32507
subst 32488 32489 32425 32503 32508
refl 32486
law 32510
subst 32487 32466 32425 32509 32511
+ 1 30741
= 30766 32513
refl 32484
law 32515
subst 32514 32466 32425 32509 32516
subst 32485 32486 32473 32512 32517
spec 8080 32425 8086
subst 32472 32484 32473 32518 32519
subst 32472 32473 32429 32483 32520
refl 32470
law 32522
subst 32471 32467 32429 32521 32523
+ 1 30742
= 30743 32525
refl 32468
law 32527
subst 32526 32466 32425 32509 32528
subst 32469 32470 32430 32524 32529
spec 30823 32425 30824
subst 32427 32468 32430 32530 32531
subst 32427 32430 32422 32465 32532
* 7748 32417
= 30828 30821
= 12961 26434
spec 15 364 3952
spec 32536 112 32537
refl 32534
law 32539
subst 32535 32417 32425 32538 32540
* 1 1180
= 1181 32542
refl 32418
law 32544
subst 32543 849 7748 7783 32545
subst 32424 32534 32426 32541 32546
subst 32424 32426 32422 32533 32547
subst 32423 32418 32422 32548 32545
+ 112 7933
+ 30847 32550
= 30844 1
+ 112 32429
+ 364 32553
= 30851 1
spec 32441 32429 32447
subst 32555 32433 32422 32456 32556
+ 30846 32550
+ 364 32558
= 30858 12961
= 30857 1
+ 112 32425
+ 112 32562
+ 364 32563
= 30865 1
+ 364 32562
+ 112 32566
= 30871 128
= 30870 1
spec 32441 32425 32447
subst 32569 32476 32429 32481 32570
refl 32567
law 32572
subst 32568 32566 32429 32571 32573
spec 32441 32562 32447
subst 32565 32567 32553 32574 32575
+ 364 32550
+ 364 32577
= 30884 12961
= 30883 1
+ 364 7933
+ 112 32581
= 30890 128
= 30889 1
+ 112 32417
= 30895 128
refl 32585
law 32587
subst 32586 32417 32425 32538 32588
spec 32441 112 32447
subst 32584 32585 32562 32589 32590
refl 32582
law 32592
subst 32583 32581 32562 32591 32593
spec 32441 7933 32447
subst 32580 32582 32563 32594 32595
refl 32578
law 32597
subst 32579 32577 32563 32596 32598
+ 30684 1
+ 512 12961
= 32600 32601
+ 25834 1
= 32603 32442
all 32604
spec 23 364 3952
spec 32605 364 32606
spec 32602 32550 32607
subst 32561 32578 32564 32599 32608
subst 32561 32564 32553 32576 32609
refl 32559
law 32611
subst 32560 32558 32553 32610 32612
+ 30685 1
+ 512 32600
= 32614 32615
spec 32605 30846 32606
spec 32616 32550 32617
subst 32552 32559 32554 32613 32618
subst 32552 32554 32422 32557 32619
+ 30847 2352
= 30933 32614
= 879 1
* 7748 112
= 30937 1
+ 8040 8176
= 30941 1
+ 112 8176
= 30945 128
= 30940 1
= 30949 1
= 30952 128
refl 8182
law 32633
subst 32632 8040 112 32499 32634
+ 1 30773
= 30949 32636
refl 8179
law 32638
subst 32637 8040 112 32499 32639
subst 32631 8182 7933 32635 32640
spec 8080 112 8086
subst 32630 8179 7933 32641 32642
refl 32628
law 32644
subst 32629 8176 7933 32643 32645
+ 1 30940
= 30941 32647
refl 32626
law 32649
subst 32648 8040 112 32499 32650
subst 32627 32628 32550 32646 32651
spec 30823 112 30824
subst 32625 32626 32550 32652 32653
* 1 127
= 879 32655
refl 2352
law 32657
subst 32656 849 7748 7783 32658
subst 32623 32624 32550 32654 32659
refl 32621
law 32661
subst 32622 2352 32550 32660 32662
+ 1 879
= 30681 32664
= 1020 1
= 30989 1
= 30993 1
= 30997 12961
= 30992 1
= 31001 1
= 31004 12961
refl 30953
law 32673
subst 32672 30776 364 32493 32674
= 31001 32497
refl 30950
law 32677
subst 32676 30776 364 32493 32678
subst 32671 30953 30846 32675 32679
spec 8080 364 8086
subst 32670 30950 30846 32680 32681
refl 30946
law 32683
subst 32669 30942 30846 32682 32684
+ 1 30992
= 30993 32686
refl 30943
law 32688
subst 32687 30776 364 32493 32689
subst 32668 30946 30847 32685 32690
spec 30823 364 30824
subst 32667 30943 30847 32691 32692
* 1 512
= 1020 32694
refl 13726
law 32696
subst 32695 849 7748 7783 32697
subst 32666 30938 30847 32693 32698
refl 32416
law 32700
subst 32665 13726 30847 32699 32701
subst 32419 32621 32551 32663 32702
subst 32419 32551 32422 32620 32703
subst 32419 32422 32418 32549 32704
+ 880 1
= 32706 13726
imp 32707 89
all 32708
imp 32709 89
s 30682
* 32711 690
s 32712
= 7 32713
imp 32714 89
all 32715
imp 32716 89
* 1 32713
+ 32718 5
= 739 32719
imp 32720 89
all 32721
imp 32722 89
imp 32723 89
imp 32717 32724
imp 32725 89
imp 30539 32726
imp 31044 32727
spec 1127 2352 3952
spec 32728 17 32729
+ 16451 1
= 32731 13726
imp 32732 89
all 32733
imp 32734 89
= 32706 16451
imp 32736 89
all 32737
imp 32738 89
= 31071 5
imp 32740 89
all 32741
imp 32742 89
= 31040 5
imp 32744 89
all 32745
imp 32746 89
imp 32743 32747
imp 31079 32748
= 31045 17
imp 32750 89
all 32751
imp 32752 89
imp 108 31092
imp 32753 32754
all 32755
spec 125 13522 3952
spec 32756 9011 32757
spec 32749 879 32758
+ 13522 848
= 32760 9011
spec 32737 848 3952
= 31110 1
+ 51 32550
+ 51 32764
+ 51 32765
= 1 16451
= 16451 1
* 7748 4438
= 31120 1
+ 4438 7935
= 31125 1
+ 112 7935
+ 51 32773
= 31131 216
= 31130 1
+ 112 7934
+ 51 32777
= 31137 216
spec 4567 7933 4574
refl 32778
law 32781
subst 32779 32777 32764 32780 32782
spec 4567 7934 4574
subst 32776 32778 32765 32783 32784
refl 32774
law 32786
subst 32775 32773 32765 32785 32787
spec 4520 7935 4521
subst 32772 32774 32766 32788 32789
+ 8030 8021
= 31154 1
+ 4438 8021
= 31159 4518
= 31153 1
= 31163 1
= 31167 216
spec 4567 112 4574
refl 7963
law 32799
subst 32797 7962 7934 32798 32800
spec 4520 4438 4521
subst 32796 7963 7935 32801 32802
= 31177 1
= 31180 4518
= 31152 1
= 31184 1
= 31187 216
refl 8044
law 32809
subst 32808 8040 112 32499 32810
= 31184 32636
refl 8041
law 32813
subst 32812 8037 51 8052 32814
subst 32807 8044 4438 32811 32815
spec 8059 112 8066
subst 32806 8041 4438 32816 32817
refl 8034
law 32819
subst 32805 8030 4438 32818 32820
+ 1 31152
= 31177 32822
refl 8031
law 32824
subst 32823 8030 4438 32818 32825
subst 32804 8034 8024 32821 32826
spec 8080 4438 8086
subst 32795 8031 8024 32827 32828
subst 32795 8024 7935 32803 32829
refl 32793
law 32831
subst 32794 8021 7935 32830 32832
+ 1 31153
= 31154 32834
refl 32791
law 32836
subst 32835 8030 4438 32818 32837
subst 32792 32793 32771 32833 32838
spec 30823 4438 30824
subst 32770 32791 32771 32839 32840
subst 32770 32771 32766 32790 32841
* 7748 222
= 31224 30821
refl 32843
law 32845
subst 32844 222 4438 4545 32846
* 1 561
= 16451 32848
refl 9011
law 32850
subst 32849 849 7748 7783 32851
subst 32768 32843 32769 32847 32852
subst 32768 32769 32766 32842 32853
subst 32767 9011 32766 32854 32851
+ 32764 7458
= 31238 1
+ 32550 7458
+ 51 32858
= 31243 216
= 31242 1
+ 112 8127
= 31249 128
= 31248 1
= 31255 1
spec 4567 4438 4574
subst 32865 7963 7935 32801 32866
= 31262 128
= 31261 1
= 31267 216
refl 7582
law 32871
subst 32870 4119 4438 4457 32872
spec 4567 51 4574
subst 32869 7582 7612 32873 32874
refl 8132
law 32876
subst 32868 7577 7612 32875 32877
+ 30842 1
+ 127 128
= 32879 32880
spec 32461 112 32462
spec 32881 7458 32882
subst 32864 8132 7956 32878 32883
subst 32864 7956 7935 32867 32884
refl 32862
law 32886
subst 32863 8127 7935 32885 32887
+ 30843 1
+ 127 32879
= 32889 32890
spec 32461 7933 32462
spec 32891 7458 32892
subst 32861 32862 32773 32888 32893
subst 32861 32773 32765 32785 32894
refl 32859
law 32896
subst 32860 32858 32765 32895 32897
+ 31115 1
+ 51 32889
= 32899 32900
spec 4481 32550 4482
spec 32901 7458 32902
subst 32857 32859 32766 32898 32903
+ 32764 848
= 31304 32899
refl 32905
law 32907
subst 32906 848 7458 7478 32908
= 31110 7603
= 880 1
+ 32550 51
= 31312 1
+ 7933 51
+ 112 32914
= 31316 128
= 31315 1
+ 112 4119
= 31321 128
refl 32918
law 32920
subst 32919 4119 4438 4457 32921
spec 32881 51 32882
subst 32917 32918 7962 32922 32923
subst 32917 7962 7934 32798 32924
refl 32915
law 32926
subst 32916 32914 7934 32925 32927
spec 32891 51 32892
subst 32913 32915 32777 32928 32929
subst 32913 32777 32764 32780 32930
s 32550
= 1 31312
+ 32550 0
s 32934
= 31339 193
add0 32550
law 32937
refl 32935
law 32939
subst 32936 32934 32550 32938 32940
addS 32550 0
law 32942
subst 32913 32935 32932 32941 32943
refl 32912
law 32945
subst 32933 32912 32932 32944 32946
= 880 193
refl 13522
law 32949
subst 32948 2352 32550 32660 32950
subst 32911 32932 32912 32947 32951
subst 32911 32912 32764 32931 32952
refl 32760
law 32954
subst 32910 13522 32764 32953 32955
subst 32763 32905 32856 32909 32956
subst 32763 32856 32766 32904 32957
subst 32763 32766 9011 32855 32958
mp 32761 32762 32959
intro 32960
mp 32739 32759 32961
= 31071 1396
imp 32963 89
all 32964
imp 32965 89
imp 5267 32966
imp 31372 32967
spec 31386 222 31400
spec 32968 127 32969
mp 31372 32970 31403
mp 878 32971 3952
mp 32735 32962 32972
mp 32710 32730 32973
mp 1143 32974 3952
subst 32415 32416 32418 32705 32975
mp 1197 3952 32976
= 665 32402
imp 32978 89
all 32979
imp 32980 89
+ 32407 112
= 739 32982
imp 32983 89
all 32984
imp 32985 89
imp 32986 89
imp 32981 32987
imp 32988 89
+ 13726 13538
+ 32418 51
= 31542 1
+ 51 32422
= 1 1198
= 1198 1
+ 32422 51
= 31548 1
+ 51 32421
+ 112 32998
spec 4567 32421 4574
+ 32421 51
+ 112 33001
= 31558 128
= 31557 1
+ 51 32420
+ 112 33005
spec 4567 32420 4574
+ 32420 51
+ 112 33008
= 31567 128
= 31566 1
+ 112 31239
spec 4567 30847 4574
+ 112 31313
= 31576 128
= 31575 1
+ 512 216
+ 51 12961
= 33017 33018
spec 32445 51 32446
spec 33019 30846 33020
= 31589 12961
= 31588 1
spec 33019 364 33020
= 31598 12961
spec 32536 51 32537
refl 31322
law 33027
subst 33025 12899 12852 33026 33028
spec 32602 51 32607
subst 33023 31322 31168 33029 33030
subst 33023 31168 31126 33024 33031
refl 31318
law 33033
subst 33022 31317 31126 33032 33034
spec 32616 51 32617
subst 33016 31318 31138 33035 33036
subst 33016 31138 31239 33021 33037
refl 33014
law 33039
subst 33015 31313 31239 33038 33040
+ 30686 1
+ 127 32614
= 33042 33043
spec 32461 30847 32462
spec 33044 51 33045
subst 33011 33014 33012 33041 33046
subst 33011 33012 33005 33013 33047
refl 33009
law 33049
subst 33010 33008 33005 33048 33050
+ 30687 1
+ 127 33042
= 33052 33053
spec 32461 32420 32462
spec 33054 51 33055
subst 33004 33009 33006 33051 33056
subst 33004 33006 32998 33007 33057
refl 33002
law 33059
subst 33003 33001 32998 33058 33060
+ 30688 1
+ 127 33052
= 33062 33063
spec 32461 32421 32462
spec 33064 51 33065
subst 32997 33002 32999 33061 33066
subst 32997 32999 32993 33000 33067
= 1198 31644
refl 32991
law 33070
subst 33069 32418 32422 32548 33071
subst 32995 32996 32993 33068 33072
subst 32994 32991 32993 33073 33071
+ 30847 32764
= 31651 1
+ 51 32553
+ 364 33077
= 31655 1
+ 51 32554
= 31659 216
refl 33080
law 33082
subst 33081 32554 32422 32557 33083
spec 33019 32553 33020
subst 33079 33080 32993 33084 33085
+ 30846 32764
+ 364 33087
= 31668 12961
= 31667 1
+ 51 32563
+ 364 33091
= 31674 1
+ 51 32564
= 31678 216
refl 33094
law 33096
subst 33095 32564 32553 32576 33097
spec 33019 32563 33020
subst 33093 33094 33077 33098 33099
+ 364 32764
+ 364 33101
= 31687 12961
= 31686 1
+ 51 32577
= 31692 216
refl 33105
law 33107
subst 33106 32577 32563 32596 33108
spec 33019 32550 33020
subst 33104 33105 33091 33109 33110
refl 33102
law 33112
subst 33103 33101 33091 33111 33113
spec 32602 32764 32607
subst 33090 33102 33092 33114 33115
subst 33090 33092 33077 33100 33116
refl 33088
law 33118
subst 33089 33087 33077 33117 33119
spec 32616 32764 32617
subst 33076 33088 33078 33120 33121
subst 33076 33078 32993 33086 33122
+ 30847 13538
= 31712 32614
= 896 1
= 896 31644
refl 13538
law 33128
subst 33127 2352 32550 32660 33129
subst 33126 32912 32764 32931 33130
refl 33124
law 33132
subst 33125 13538 32764 33131 33133
+ 1 896
= 31542 33135
refl 32990
law 33137
subst 33136 13726 30847 32699 33138
subst 32992 33124 33075 33134 33139
subst 32992 33075 32993 33123 33140
subst 32992 32993 32991 33074 33141
+ 897 1
= 33143 13726
imp 33144 89
all 33145
imp 33146 89
s 31543
* 33148 690
s 33149
= 7 33150
imp 33151 89
all 33152
imp 33153 89
* 1 33150
+ 33155 5
= 739 33156
imp 33157 89
all 33158
imp 33159 89
imp 33160 89
imp 33154 33161
imp 33162 89
imp 31431 33163
imp 31736 33164
spec 1127 13538 3952
spec 33165 5 33166
= 33143 16451
imp 33168 89
all 33169
imp 33170 89
= 31732 5
imp 33172 89
all 33173
imp 33174 89
imp 32743 33175
imp 31766 33176
= 31737 17
imp 33178 89
all 33179
imp 33180 89
imp 108 31774
imp 33181 33182
all 33183
spec 125 13539 3952
spec 33184 9011 33185
spec 33177 879 33186
+ 13539 51
= 33188 9011
spec 33169 51 3952
= 31792 1
+ 32765 51
= 31797 1
+ 32764 51
+ 51 33194
= 31802 216
= 31801 1
+ 51 32912
= 31807 216
refl 33198
law 33200
subst 33199 32912 32764 32931 33201
spec 32901 51 32902
subst 33197 33198 32765 33202 33203
refl 33195
law 33205
subst 33196 33194 32765 33204 33206
+ 31116 1
+ 51 32899
= 33208 33209
spec 4481 32764 4482
spec 33210 51 33211
subst 33193 33195 32766 33207 33212
= 31792 31644
= 897 1
s 32764
= 1 31801
+ 32764 0
s 33218
= 31829 193
add0 32764
law 33221
refl 33219
law 33223
subst 33220 33218 32764 33222 33224
addS 32764 0
law 33226
subst 33197 33219 33216 33225 33227
refl 33194
law 33229
subst 33217 33194 33216 33228 33230
= 897 193
refl 13539
law 33233
subst 33232 13538 32764 33131 33234
subst 33215 33216 33194 33231 33235
subst 33215 33194 32765 33204 33236
refl 33188
law 33238
subst 33214 13539 32765 33237 33239
subst 33191 33192 32766 33213 33240
subst 33191 32766 9011 32855 33241
mp 33189 33190 33242
intro 33243
mp 33171 33187 33244
mp 32735 33245 32972
mp 33147 33167 33246
mp 1158 33247 3952
subst 32989 32990 32991 33142 33248
mp 1214 3952 33249
= 169 32402
imp 33251 89
all 33252
imp 33253 89
+ 32407 17
= 739 33255
imp 33256 89
all 33257
imp 33258 89
imp 33259 89
imp 33254 33260
imp 33261 89
+ 13726 13555
+ 32418 848
= 31981 1
+ 51 32993
= 1 1215
= 1215 1
+ 32422 7458
= 31987 1
+ 51 32998
+ 112 33271
= 31991 1
+ 51 32999
= 31996 216
refl 33274
law 33276
subst 33275 32999 32993 33000 33277
spec 4567 32998 4574
subst 33273 33274 33266 33278 33279
+ 32421 7458
+ 112 33281
= 32006 128
= 32005 1
+ 51 33005
+ 112 33285
= 32012 1
+ 51 33006
= 32017 216
refl 33288
law 33290
subst 33289 33006 32998 33007 33291
spec 4567 33005 4574
subst 33287 33288 33271 33292 33293
+ 32420 7458
+ 112 33295
= 32027 128
= 32026 1
+ 112 31798
= 32033 1
+ 51 33012
= 32038 216
refl 33301
law 33303
subst 33302 33012 33005 33013 33304
spec 4567 31239 4574
subst 33300 33301 33285 33305 33306
+ 112 31244
= 32048 128
= 32047 1
= 32054 1
= 32059 216
refl 31139
law 33313
subst 33312 31138 31239 33021 33314
spec 33019 31126 33020
subst 33311 31139 31798 33315 33316
= 32069 12961
= 32068 1
= 32075 1
= 32079 216
refl 31169
law 33322
subst 33321 31168 31126 33024 33323
spec 33019 12852 33020
subst 33320 31169 31127 33324 33325
= 32089 12961
= 32088 1
= 32094 216
refl 31268
law 33330
subst 33329 12899 12852 33026 33331
spec 33019 51 33020
subst 33328 31268 31256 33332 33333
refl 31264
law 33335
subst 33327 31263 31256 33334 33336
spec 32602 7458 32607
subst 33319 31264 31257 33337 33338
subst 33319 31257 31127 33326 33339
refl 31251
law 33341
subst 33318 31250 31127 33340 33342
spec 32616 7458 32617
subst 33310 31251 31132 33343 33344
subst 33310 31132 31798 33317 33345
refl 33308
law 33347
subst 33309 31244 31798 33346 33348
spec 33044 7458 33045
subst 33298 33308 33299 33349 33350
subst 33298 33299 33285 33307 33351
refl 33296
law 33353
subst 33297 33295 33285 33352 33354
spec 33054 7458 33055
subst 33284 33296 33286 33355 33356
subst 33284 33286 33271 33294 33357
refl 33282
law 33359
subst 33283 33281 33271 33358 33360
spec 33064 7458 33065
subst 33270 33282 33272 33361 33362
subst 33270 33272 33266 33280 33363
+ 32422 848
= 32132 33062
refl 33365
law 33367
subst 33366 848 7458 7478 33368
= 1215 7603
refl 33264
law 33371
subst 33370 32418 32422 32548 33372
subst 33268 33365 33269 33369 33373
subst 33268 33269 33266 33364 33374
subst 33267 33264 33266 33375 33372
+ 30847 32765
= 32145 1
+ 51 33077
+ 364 33379
= 32149 1
+ 51 33078
= 32153 216
refl 33382
law 33384
subst 33383 33078 32993 33086 33385
spec 33019 33077 33020
subst 33381 33382 33266 33386 33387
+ 30846 32765
+ 364 33389
= 32162 12961
= 32161 1
+ 51 33091
+ 364 33393
= 32168 1
+ 51 33092
= 32172 216
refl 33396
law 33398
subst 33397 33092 33077 33100 33399
spec 33019 33091 33020
subst 33395 33396 33379 33400 33401
+ 364 32765
+ 364 33403
= 32181 12961
= 32180 1
+ 51 33101
= 32186 216
refl 33407
law 33409
subst 33408 33101 33091 33111 33410
spec 33019 32764 33020
subst 33406 33407 33393 33411 33412
refl 33404
law 33414
subst 33405 33403 33393 33413 33415
spec 32602 32765 32607
subst 33392 33404 33394 33416 33417
subst 33392 33394 33379 33402 33418
refl 33390
law 33420
subst 33391 33389 33379 33419 33421
spec 32616 32765 32617
subst 33378 33390 33380 33422 33423
subst 33378 33380 33266 33388 33424
+ 30847 13555
= 32206 32614
= 913 1
+ 32550 848
= 32210 32889
refl 33429
law 33431
subst 33430 848 7458 7478 33432
= 913 7603
refl 13555
law 33435
subst 33434 2352 32550 32660 33436
subst 33428 33429 32858 33433 33437
subst 33428 32858 32765 32895 33438
refl 33426
law 33440
subst 33427 13555 32765 33439 33441
+ 1 913
= 31981 33443
refl 33263
law 33445
subst 33444 13726 30847 32699 33446
subst 33265 33426 33377 33442 33447
subst 33265 33377 33266 33425 33448
subst 33265 33266 33264 33376 33449
+ 914 1
= 33451 13726
imp 33452 89
all 33453
imp 33454 89
s 31982
* 33456 690
s 33457
= 7 33458
imp 33459 89
all 33460
imp 33461 89
* 1 33458
+ 33463 5
= 739 33464
imp 33465 89
all 33466
imp 33467 89
imp 33468 89
imp 33462 33469
imp 33470 89
imp 23224 33471
imp 32237 33472
spec 1127 13555 3952
spec 33473 1 33474
= 33451 16451
imp 33476 89
all 33477
imp 33478 89
= 32233 5
imp 33480 89
all 33481
imp 33482 89
imp 32743 33483
imp 32267 33484
= 32238 17
imp 33486 89
all 33487
imp 33488 89
imp 108 32275
imp 33489 33490
all 33491
spec 125 13556 3952
spec 33492 9011 33493
spec 33485 879 33494
+ 13556 0
= 33496 9011
spec 33477 0 3952
= 32293 1
+ 32766 0
add0 32766
law 33501
= 32293 4097
= 914 1
s 32765
= 1 31797
+ 32765 0
s 33507
= 32306 193
add0 32765
law 33510
refl 33508
law 33512
subst 33509 33507 32765 33511 33513
addS 32765 0
law 33515
subst 33193 33508 33505 33514 33516
refl 33192
law 33518
subst 33506 33192 33505 33517 33519
= 914 193
refl 13556
law 33522
subst 33521 13555 32765 33439 33523
subst 33504 33505 33192 33520 33524
subst 33504 33192 32766 33213 33525
refl 33496
law 33527
subst 33503 13556 32766 33526 33528
subst 33499 33500 32766 33502 33529
subst 33499 32766 9011 32855 33530
mp 33497 33498 33531
intro 33532
mp 33479 33495 33533
mp 32735 33534 32972
mp 33455 33475 33535
mp 1173 33536 3952
subst 33262 33263 33264 33450 33537
mp 1231 33250 33538
intro 33539
mp 1234 32977 33540
intro 33541
intro 33542
mp 1173 3952 3952
intro 33544
intro 33545
mp 1175 3952 33546
intro 33547
dne 33548
mp 1173 33543 33549
intro 33550
mp 1158 3952 3952
intro 33552
intro 33553
mp 1175 3952 33554
intro 33555
dne 33556
mp 1158 33551 33557
intro 33558
mp 1176 3952 3952
intro 33560
intro 33561
mp 1178 3952 33562
intro 33563
dne 33564
mp 1176 33559 33565
intro 33566
mp 1143 3952 3952
intro 33568
intro 33569
mp 1178 3952 33570
intro 33571
dne 33572
mp 1143 33567 33573
intro 33574
mp 1179 33575 3952
intro 33576
intro 33577
intro 33578
gen 33579
gen 33580
gen 33581
gen 33582
gen 33583
gen 33584
gen 33585
gen 33586
gen 33587
gen 33588
mp 1250 32400 33589
intro 33590
imp 1018 89
imp 1036 33592
imp 33593 89
imp 33594 89
all 33595
imp 33596 89
imp 33597 89
all 33598
* 1266 5
s 33600
= 665 33601
imp 33602 89
all 33603
imp 33604 89
* 1 33601
+ 33606 112
= 17 33607
imp 33608 89
all 33609
imp 33610 89
imp 33611 89
imp 33605 33612
imp 33613 89
imp 24879 8958
all 33615
all 33616
imp 33617 89
imp 33614 33618
imp 33619 89
imp 33620 89
all 33621
imp 33622 89
imp 33623 89
all 33624
imp 33625 89
imp 8996 89
imp 679 33627
imp 33628 89
imp 33629 89
all 33630
imp 33631 89
imp 33632 89
all 33633
imp 33634 89
all 33635
= 1733 692
imp 33637 89
all 33638
imp 33639 89
imp 33640 89
imp 689 33641
imp 33642 89
imp 33643 264
imp 683 33644
all 33645
all 33646
imp 33647 89
imp 679 33648
imp 33649 89
imp 33650 89
all 33651
imp 33652 89
imp 33653 89
all 33654
imp 33655 89
all 33656
all 33657
spec 715 364 3952
spec 33658 127 33659
spec 33636 2352 33660
spec 33626 17 33661
= 1265 33601
imp 33663 89
all 33664
imp 33665 89
+ 33606 512
= 17 33667
imp 33668 89
all 33669
imp 33670 89
imp 33671 89
imp 33666 33672
imp 33673 89
* 1283 5
s 33675
= 1019 33676
imp 33677 89
all 33678
imp 33679 89
* 1 33676
+ 33681 364
= 17 33682
imp 33683 89
all 33684
imp 33685 89
imp 33686 89
imp 33680 33687
imp 33688 89
* 1300 5
s 33690
= 562 33691
imp 33692 89
all 33693
imp 33694 89
* 1 33691
+ 33696 127
= 17 33697
imp 33698 89
all 33699
imp 33700 89
imp 33701 89
imp 33695 33702
imp 33703 89
imp 33704 89
imp 33689 33705
imp 33706 89
imp 33707 89
imp 33674 33708
imp 33709 89
imp 33710 89
imp 33617 33711
imp 33712 89
imp 33713 89
all 33714
imp 33715 89
imp 33716 89
all 33717
imp 33718 89
imp 22079 8993
all 33720
all 33721
= 1726 12159
imp 33723 89
all 33724
imp 33725 89
+ 12164 519
= 17 33727
imp 33728 89
all 33729
imp 33730 89
imp 33731 89
imp 33726 33732
imp 33733 89
= 1265 12176
imp 33735 89
all 33736
imp 33737 89
+ 12181 512
= 17 33739
imp 33740 89
all 33741
imp 33742 89
imp 33743 89
imp 33738 33744
imp 33745 89
= 1019 12193
imp 33747 89
all 33748
imp 33749 89
+ 12198 364
= 17 33751
imp 33752 89
all 33753
imp 33754 89
imp 33755 89
imp 33750 33756
imp 33757 89
imp 33758 89
imp 33746 33759
imp 33760 89
imp 33761 89
imp 33734 33762
imp 33763 89
imp 33764 89
imp 33722 33765
imp 33766 89
imp 33767 89
all 33768
imp 33769 89
imp 33770 89
all 33771
imp 33772 89
= 169 12442
imp 33774 89
all 33775
imp 33776 89
imp 33777 9326
all 33778
all 33779
imp 33780 89
imp 33746 33781
imp 33782 89
imp 33783 89
all 33784
imp 33785 89
imp 33786 89
all 33787
* 12328 5
s 33789
= 665 33790
imp 33791 89
all 33792
imp 33793 89
* 1 33790
+ 33795 112
= 17 33796
imp 33797 89
all 33798
imp 33799 89
imp 33800 89
imp 33794 33801
imp 33802 89
= 169 12558
imp 33804 89
all 33805
imp 33806 89
imp 33807 9402
all 33808
all 33809
imp 33810 89
imp 33803 33811
imp 33812 89
imp 33813 89
all 33814
imp 33815 89
imp 33816 89
all 33817
imp 33818 89
imp 11040 264
imp 683 33820
all 33821
all 33822
imp 33823 89
imp 679 33824
imp 33825 89
imp 33826 89
all 33827
imp 33828 89
imp 33829 89
all 33830
imp 33831 89
all 33832
all 33833
spec 715 5 3952
spec 33834 1 33835
spec 713 13743 33836
spec 33819 112 33837
imp 22087 9027
all 33839
all 33840
* 12311 5
s 33842
= 3749 33843
imp 33844 89
all 33845
imp 33846 89
* 1 33843
+ 33848 690
= 17 33849
imp 33850 89
all 33851
imp 33852 89
imp 33853 89
imp 33847 33854
imp 33855 89
= 1726 33790
imp 33857 89
all 33858
imp 33859 89
+ 33795 519
= 17 33861
imp 33862 89
all 33863
imp 33864 89
imp 33865 89
imp 33860 33866
imp 33867 89
* 12345 5
s 33869
= 1265 33870
imp 33871 89
all 33872
imp 33873 89
* 1 33870
+ 33875 512
= 17 33876
imp 33877 89
all 33878
imp 33879 89
imp 33880 89
imp 33874 33881
imp 33882 89
imp 33883 89
imp 33868 33884
imp 33885 89
imp 33886 89
imp 33856 33887
imp 33888 89
imp 33889 89
imp 33841 33890
imp 33891 89
imp 33892 89
all 33893
imp 33894 89
imp 33895 89
all 33896
imp 33897 89
imp 22201 9068
all 33899
all 33900
* 12426 5
s 33902
= 4250 33903
imp 33904 89
all 33905
imp 33906 89
* 1 33903
+ 33908 739
= 17 33909
imp 33910 89
all 33911
imp 33912 89
imp 33913 89
imp 33907 33914
imp 33915 89
* 12443 5
s 33917
= 3749 33918
imp 33919 89
all 33920
imp 33921 89
* 1 33918
+ 33923 690
= 17 33924
imp 33925 89
all 33926
imp 33927 89
imp 33928 89
imp 33922 33929
imp 33930 89
* 12460 5
s 33932
= 1726 33933
imp 33934 89
all 33935
imp 33936 89
* 1 33933
+ 33938 519
= 17 33939
imp 33940 89
all 33941
imp 33942 89
imp 33943 89
imp 33937 33944
imp 33945 89
imp 33946 89
imp 33931 33947
imp 33948 89
imp 33949 89
imp 33916 33950
imp 33951 89
imp 33952 89
imp 33901 33953
imp 33954 89
imp 33955 89
all 33956
imp 33957 89
imp 33958 89
all 33959
imp 33960 89
= 169 24110
imp 33962 89
all 33963
imp 33964 89
imp 33965 9326
all 33966
all 33967
imp 33968 89
imp 33946 33969
imp 33970 89
imp 33971 89
all 33972
imp 33973 89
imp 33974 89
all 33975
* 12576 5
s 33977
= 665 33978
imp 33979 89
all 33980
imp 33981 89
* 1 33978
+ 33983 112
= 17 33984
imp 33985 89
all 33986
imp 33987 89
imp 33988 89
imp 33982 33989
imp 33990 89
= 169 24220
imp 33992 89
all 33993
imp 33994 89
imp 33995 9402
all 33996
all 33997
imp 33998 89
imp 33991 33999
imp 34000 89
imp 34001 89
all 34002
imp 34003 89
imp 34004 89
all 34005
imp 34006 89
spec 713 1299 33836
spec 34007 127 34008
imp 14174 264
imp 22316 34010
all 34011
all 34012
* 12542 5
s 34014
= 4902 34015
imp 34016 89
all 34017
imp 34018 89
* 1 34015
+ 34020 798
= 17 34021
imp 34022 89
all 34023
imp 34024 89
imp 34025 89
imp 34019 34026
imp 34027 89
* 12559 5
s 34029
= 4250 34030
imp 34031 89
all 34032
imp 34033 89
* 1 34030
+ 34035 739
= 17 34036
imp 34037 89
all 34038
imp 34039 89
imp 34040 89
imp 34034 34041
imp 34042 89
= 3749 33978
imp 34044 89
all 34045
imp 34046 89
+ 33983 690
= 17 34048
imp 34049 89
all 34050
imp 34051 89
imp 34052 89
imp 34047 34053
imp 34054 89
imp 34055 89
imp 34043 34056
imp 34057 89
imp 34058 89
imp 34028 34059
imp 34060 89
imp 34061 89
imp 34013 34062
imp 34063 89
imp 34064 89
all 34065
imp 34066 89
imp 34067 89
all 34068
imp 34069 89
imp 14612 264
imp 22403 34071
all 34072
all 34073
* 24077 5
s 34075
= 5387 34076
imp 34077 89
all 34078
imp 34079 89
* 1 34076
+ 34081 861
= 17 34082
imp 34083 89
all 34084
imp 34085 89
imp 34086 89
imp 34080 34087
imp 34088 89
* 24094 5
s 34090
= 4902 34091
imp 34092 89
all 34093
imp 34094 89
* 1 34091
+ 34096 798
= 17 34097
imp 34098 89
all 34099
imp 34100 89
imp 34101 89
imp 34095 34102
imp 34103 89
* 24111 5
s 34105
= 4250 34106
imp 34107 89
all 34108
imp 34109 89
* 1 34106
+ 34111 739
= 17 34112
imp 34113 89
all 34114
imp 34115 89
imp 34116 89
imp 34110 34117
imp 34118 89
imp 34119 89
imp 34104 34120
imp 34121 89
imp 34122 89
imp 34089 34123
imp 34124 89
imp 34125 89
imp 34074 34126
imp 34127 89
imp 34128 89
all 34129
imp 34130 89
imp 34131 89
all 34132
imp 34133 89
= 364 257
imp 34135 89
all 34136
imp 34137 89
imp 34138 89
imp 246 34139
imp 34140 89
imp 14174 34141
imp 22316 34142
all 34143
all 34144
= 112 34021
imp 34146 89
all 34147
imp 34148 89
imp 34149 89
imp 34019 34150
imp 34151 89
= 112 34036
imp 34153 89
all 34154
imp 34155 89
imp 34156 89
imp 34034 34157
imp 34158 89
= 112 34048
imp 34160 89
all 34161
imp 34162 89
imp 34163 89
imp 34047 34164
imp 34165 89
imp 34166 89
imp 34159 34167
imp 34168 89
imp 34169 89
imp 34152 34170
imp 34171 89
imp 34172 89
imp 34145 34173
imp 34174 89
imp 34175 89
all 34176
imp 34177 89
spec 34132 5 3952
spec 34176 1 3952
= 665 24220
imp 34181 89
all 34182
imp 34183 89
* 222 512
s 34185
= 7 34186
imp 34187 89
all 34188
imp 34189 89
* 1 34186
+ 34191 5
= 519 34192
imp 34193 89
all 34194
imp 34195 89
imp 34196 89
imp 34190 34197
imp 34198 89
imp 34199 624
imp 34184 34200
= 169 24327
imp 34202 89
all 34203
imp 34204 89
imp 34205 10612
all 34206
spec 34207 5 3952
spec 34201 1 34208
+ 22197 1
= 34210 24110
imp 34211 89
all 34212
imp 34213 89
= 665 22312
imp 34215 89
all 34216
imp 34217 89
+ 22312 1
= 34219 5
imp 34220 89
all 34221
imp 34222 89
imp 34223 4751
imp 34218 34224
all 5315
spec 125 6 3952
spec 34226 12541 34227
spec 34225 12575 34228
mp 22201 34229 3952
= 12575 12575
spec 34212 848 3952
refl 12575
law 34233
mp 34231 34232 34234
intro 34235
mp 34214 34230 34236
mp 33965 34209 34237
= 169 24093
imp 34239 89
all 34240
imp 34241 89
= 665 24203
imp 34243 89
all 34244
imp 34245 89
* 222 690
s 34247
= 7 34248
imp 34249 89
all 34250
imp 34251 89
* 1 34248
+ 34253 5
= 739 34254
imp 34255 89
all 34256
imp 34257 89
imp 34258 89
imp 34252 34259
imp 34260 89
imp 34261 34199
imp 34246 34262
= 169 24310
imp 34264 89
all 34265
imp 34266 89
imp 34267 2775
all 34268
spec 34269 5 3952
spec 34263 1 34270
= 34210 24093
imp 34272 89
all 34273
imp 34274 89
spec 34225 12558 34228
mp 22201 34276 3952
= 12558 12558
spec 34273 51 3952
refl 12558
law 34280
mp 34278 34279 34281
intro 34282
mp 34275 34277 34283
mp 34242 34271 34284
* 222 2050
s 34286
= 7 34287
imp 34288 89
all 34289
imp 34290 89
* 1 34287
+ 34292 5
= 2528 34293
imp 34294 89
all 34295
imp 34296 89
imp 34297 89
imp 34291 34298
imp 34299 89
imp 34300 34261
imp 34218 34301
imp 14612 807
imp 22403 34303
all 34304
spec 34305 5 3952
spec 34302 1 34306
mp 22201 34307 3952
mp 9067 34308 3952
mp 699 34285 34309
mp 2396 34238 34310
intro 34311
intro 34312
gen 34313
gen 34314
mp 33901 3952 34315
= 4250 12483
imp 34317 89
all 34318
imp 34319 89
+ 12488 739
= 127 34321
imp 34322 89
all 34323
imp 34324 89
imp 34325 89
imp 34320 34326
imp 34327 89
+ 12426 1
= 34329 12459
imp 34330 89
all 34331
imp 34332 89
+ 12542 1
= 34334 12575
imp 34335 89
all 34336
imp 34337 89
= 7 12599
imp 34339 89
all 34340
imp 34341 89
+ 12604 5
= 364 34343
imp 34344 89
all 34345
imp 34346 89
imp 34347 89
imp 34342 34348
imp 34349 89
* 12542 17
s 34351
= 7 34352
imp 34353 89
all 34354
imp 34355 89
* 1 34352
+ 34357 5
= 112 34358
imp 34359 89
all 34360
imp 34361 89
imp 34362 89
imp 34356 34363
imp 34364 89
imp 34350 34365
imp 34338 34366
spec 33967 12310 3952
spec 34367 690 34368
+ 12311 51
= 34370 12344
spec 34331 51 3952
+ 12426 51
= 34373 1
+ 739 739
+ 739 34375
+ 51 34376
+ 51 34377
= 1 12459
= 12459 1
+ 34376 7458
+ 798 798
+ 798 34382
+ 34383 7458
= 34384 1
+ 51 34375
+ 51 34386
+ 739 34387
+ 51 34382
+ 51 34389
+ 798 34390
= 34391 1
+ 739 34386
+ 51 34393
+ 798 34389
+ 51 34395
= 34396 216
+ 798 216
+ 51 28505
= 34398 34399
+ 861 8
+ 861 1
+ 5 34402
= 34401 34403
all 34404
spec 34 739 3952
spec 34405 51 34406
spec 34400 34375 34407
refl 34394
law 34409
subst 34397 34393 34377 34408 34410
spec 34400 34386 34407
subst 34392 34394 34378 34411 34412
+ 34375 7458
+ 739 34414
+ 34382 7458
+ 798 34416
= 34417 28505
= 34416 1
+ 51 739
+ 51 34420
+ 739 34421
+ 51 798
+ 51 34423
+ 798 34424
= 34425 1
+ 739 34420
+ 51 34427
+ 798 34423
+ 51 34429
= 34430 216
spec 34400 739 34407
refl 34428
law 34433
subst 34431 34427 34386 34432 34434
spec 34400 34420 34407
subst 34426 34428 34387 34435 34436
+ 739 7458
+ 739 34438
+ 798 7458
+ 798 34440
= 34441 28505
= 34440 1
+ 739 51
+ 51 34444
+ 798 51
+ 51 34446
= 34447 216
+ 1 798
= 28505 34449
spec 15 739 3952
spec 34450 51 34451
refl 34445
law 34453
subst 34448 34444 34420 34452 34454
spec 34400 51 34407
subst 34443 34445 34421 34455 34456
refl 34439
law 34458
subst 34442 34438 34421 34457 34459
+ 34382 1
+ 798 28505
= 34461 34462
+ 861 5
+ 34464 1
= 34465 34401
all 34466
spec 23 739 3952
spec 34467 739 34468
spec 34463 7458 34469
subst 34419 34439 34422 34460 34470
subst 34419 34422 34387 34437 34471
refl 34415
law 34473
subst 34418 34414 34387 34472 34474
+ 34383 1
+ 798 34461
= 34476 34477
spec 34467 34375 34468
spec 34478 7458 34479
subst 34385 34415 34388 34475 34480
subst 34385 34388 34378 34413 34481
+ 34376 848
+ 34383 848
= 34484 34476
refl 34483
law 34486
subst 34485 848 7458 7478 34487
= 12459 7603
= 12425 1
* 7748 739
* 7748 798
= 34492 1
* 51 739
* 7458 739
+ 34494 34495
* 51 798
* 7458 798
+ 34497 34498
= 34499 1
+ 739 34495
+ 798 34498
= 34502 28505
= 34498 1
+ 34494 34494
+ 34497 34497
= 34506 1
+ 739 34494
+ 798 34497
= 34509 28505
spec 56 739 3952
refl 34508
law 34512
subst 34510 34494 739 34511 34513
+ 1 34497
= 34506 34515
refl 34505
law 34517
subst 34516 34494 739 34511 34518
subst 34507 34508 34375 34514 34519
spec 8080 739 8086
subst 34504 34505 34375 34520 34521
refl 34501
law 34523
subst 34503 34495 34375 34522 34524
+ 1 34498
= 34499 34526
refl 34496
law 34528
subst 34527 34494 739 34511 34529
subst 34500 34501 34376 34525 34530
spec 30823 739 30824
subst 34493 34496 34376 34531 34532
* 1 798
= 12425 34534
refl 12310
law 34536
subst 34535 849 7748 7783 34537
subst 34490 34491 34376 34533 34538
refl 12344
law 34540
subst 34489 12310 34376 34539 34541
subst 34380 34483 34381 34488 34542
subst 34380 34381 34378 34482 34543
subst 34379 12344 34378 34544 34541
+ 34377 51
+ 51 34383
+ 34547 51
= 34548 1
+ 34376 51
+ 51 34550
+ 34383 51
+ 51 34552
= 34553 216
= 34552 1
+ 34375 51
+ 739 34556
+ 34382 51
+ 798 34558
= 34559 28505
= 34558 1
+ 739 34444
+ 798 34446
= 34563 28505
refl 34562
law 34565
subst 34564 34444 34420 34452 34566
spec 34463 51 34469
subst 34561 34562 34427 34567 34568
subst 34561 34427 34386 34432 34569
refl 34557
law 34571
subst 34560 34556 34386 34570 34572
spec 34478 51 34479
subst 34555 34557 34393 34573 34574
subst 34555 34393 34377 34408 34575
refl 34551
law 34577
subst 34554 34550 34377 34576 34578
+ 34547 1
+ 51 34476
= 34580 34581
spec 4481 34376 4482
spec 34582 51 34583
subst 34549 34551 34378 34579 34584
= 34373 31644
= 12426 1
s 34376
= 1 34552
+ 34376 0
s 34590
+ 34383 0
s 34592
= 34593 193
add0 34376
law 34595
refl 34591
law 34597
subst 34594 34590 34376 34596 34598
addS 34376 0
law 34600
subst 34555 34591 34588 34599 34601
refl 34550
law 34603
subst 34589 34550 34588 34602 34604
= 12426 193
refl 12311
law 34607
subst 34606 12310 34376 34539 34608
subst 34587 34588 34550 34605 34609
subst 34587 34550 34377 34576 34610
refl 34370
law 34612
subst 34586 12311 34377 34611 34613
subst 34374 34546 34378 34585 34614
subst 34374 34378 12344 34545 34615
mp 34371 34372 34616
intro 34617
mp 34333 34369 34618
= 4250 12428
imp 34620 89
all 34621
imp 34622 89
+ 12433 739
= 512 34624
imp 34625 89
all 34626
imp 34627 89
imp 34628 89
imp 34623 34629
imp 34630 89
= 34329 12442
imp 34632 89
all 34633
imp 34634 89
= 34334 12558
imp 34636 89
all 34637
imp 34638 89
= 7 12544
imp 34640 89
all 34641
imp 34642 89
+ 12549 5
= 519 34644
imp 34645 89
all 34646
imp 34647 89
imp 34648 89
imp 34643 34649
imp 34650 89
imp 34651 34350
imp 34639 34652
imp 34242 10612
all 34654
spec 34655 12310 3952
spec 34653 690 34656
= 12311 12327
= 34334 5
imp 34659 89
all 34660
imp 34661 89
imp 34587 34662
spec 110 12311 3952
spec 34663 12327 34664
= 1 12442
= 12442 1
= 12442 31644
refl 12327
law 34669
subst 34668 12310 34376 34539 34670
subst 34667 34550 34377 34576 34671
subst 34666 12327 34377 34672 34670
subst 34587 34377 12327 34673 34611
mp 34658 34665 34674
mp 34635 34657 34675
mp 34631 34676 3952
mp 34328 34619 34677
mp 33916 3952 34678
= 3749 12498
imp 34680 89
all 34681
imp 34682 89
+ 12503 690
= 127 34684
imp 34685 89
all 34686
imp 34687 89
imp 34688 89
imp 34683 34689
imp 34690 89
+ 12443 1
= 34692 12459
imp 34693 89
all 34694
imp 34695 89
+ 12559 1
= 34697 12575
imp 34698 89
all 34699
imp 34700 89
= 7 12614
imp 34702 89
all 34703
imp 34704 89
+ 12619 5
= 364 34706
imp 34707 89
all 34708
imp 34709 89
imp 34710 89
imp 34705 34711
imp 34712 89
* 12559 17
s 34714
= 7 34715
imp 34716 89
all 34717
imp 34718 89
* 1 34715
+ 34720 5
= 112 34721
imp 34722 89
all 34723
imp 34724 89
imp 34725 89
imp 34719 34726
imp 34727 89
imp 34713 34728
imp 34701 34729
spec 33967 12327 3952
spec 34730 519 34731
= 12328 12344
= 12443 1
= 34697 5
imp 34735 89
all 34736
imp 34737 89
imp 34734 34738
spec 110 12328 3952
spec 34739 12344 34740
s 34377
= 1 34548
+ 34377 0
s 34744
+ 34547 0
s 34746
= 34747 193
add0 34377
law 34749
refl 34745
law 34751
subst 34748 34744 34377 34750 34752
addS 34377 0
law 34754
subst 34549 34745 34742 34753 34755
refl 34546
law 34757
subst 34743 34546 34742 34756 34758
= 12443 193
refl 12328
law 34761
subst 34760 12327 34377 34672 34762
subst 34734 34742 34546 34759 34763
subst 34734 34546 34378 34585 34764
subst 34734 34378 12344 34545 34765
mp 34733 34741 34766
mp 34696 34732 34767
mp 34691 34768 3952
mp 33931 3952 34769
mp 33946 34770 3952
intro 34771
mp 33949 34679 34772
intro 34773
mp 33952 34316 34774
intro 34775
mp 33955 34180 34776
intro 34777
mp 34178 34179 34778
intro 34779
intro 34780
mp 33968 3952 3952
intro 34782
intro 34783
mp 33970 3952 34784
intro 34785
dne 34786
mp 33968 34781 34787
intro 34788
mp 33946 3952 3952
intro 34790
intro 34791
mp 33970 3952 34792
intro 34793
dne 34794
mp 33946 34789 34795
intro 34796
mp 33971 34797 3952
mp 34134 3952 34798
intro 34799
gen 34800
mp 33973 3952 34801
intro 34802
dne 34803
mp 34070 3952 34804
intro 34805
gen 34806
mp 33976 34009 34807
intro 34808
dne 34809
intro 34810
mp 33780 3952 3952
intro 34812
intro 34813
mp 33782 3952 34814
intro 34815
dne 34816
mp 33780 34811 34817
intro 34818
mp 33746 3952 3952
intro 34820
intro 34821
mp 33782 3952 34822
intro 34823
dne 34824
mp 33746 34819 34825
intro 34826
mp 33783 34827 3952
mp 33961 3952 34828
intro 34829
gen 34830
mp 33785 3952 34831
intro 34832
dne 34833
mp 33898 3952 34834
intro 34835
gen 34836
mp 33788 33838 34837
intro 34838
dne 34839
intro 34840
mp 1018 3952 3952
intro 34842
intro 34843
mp 33593 3952 34844
intro 34845
dne 34846
mp 1018 34841 34847
intro 34848
mp 1036 3952 3952
intro 34850
intro 34851
mp 33593 3952 34852
intro 34853
dne 34854
mp 1036 34849 34855
intro 34856
mp 33594 34857 3952
mp 33773 3952 34858
intro 34859
gen 34860
mp 33596 3952 34861
intro 34862
dne 34863
mp 33719 3952 34864
intro 34865
gen 34866
mp 33599 33662 34867
intro 34868
dne 34869
gen 34870
gen 34871
gen 34872
gen 34873
gen 34874
gen 34875
mp 1091 33591 34876
intro 34877
= 7 27707
imp 34879 89
all 34880
imp 34881 89
+ 27712 5
= 690 34883
imp 34884 89
all 34885
imp 34886 89
imp 34887 89
imp 34882 34888
imp 34889 89
= 7 27536
imp 34891 89
all 34892
imp 34893 89
+ 27541 5
= 798 34895
imp 34896 89
all 34897
imp 34898 89
imp 34899 89
imp 34894 34900
imp 34901 89
imp 34890 34902
imp 31044 34903
imp 27041 34904
imp 748 870
imp 854 34906
imp 27150 34907
all 34908
imp 511 22080
all 34910
all 34911
imp 807 1107
imp 756 34913
imp 34912 34914
all 34915
all 34916
= 1733 521
imp 34918 89
all 34919
imp 34920 89
imp 34921 89
imp 518 34922
imp 34923 89
imp 14174 34924
imp 511 34925
all 34926
all 34927
= 861 643
imp 34929 89
all 34930
imp 34931 89
imp 34932 89
imp 641 34933
imp 34934 89
imp 34935 9026
imp 756 34936
imp 34928 34937
all 34938
all 34939
all 34940
imp 14612 528
imp 511 34942
all 34943
all 34944
imp 763 9067
imp 756 34946
imp 34945 34947
all 34948
all 34949
all 34950
all 34951
= 9712 741
imp 34953 89
all 34954
imp 34955 89
imp 34956 89
imp 738 34957
imp 34958 89
imp 34959 528
imp 511 34960
all 34961
all 34962
= 2528 521
imp 34964 89
all 34965
imp 34966 89
imp 34967 89
imp 518 34968
imp 34969 89
imp 763 34970
imp 756 34971
imp 34963 34972
all 34973
all 34974
all 34975
all 34976
all 34977
spec 772 690 3952
spec 34978 519 34979
spec 34952 512 34980
spec 34941 364 34981
spec 34917 879 34982
spec 34909 2352 34983
spec 34905 17 34984
mp 874 34985 3952
mp 32710 34986 32973
mp 950 34987 3952
mp 895 3952 34988
= 7 27722
imp 34990 89
all 34991
imp 34992 89
+ 27727 5
= 690 34994
imp 34995 89
all 34996
imp 34997 89
imp 34998 89
imp 34993 34999
imp 35000 89
= 7 27551
imp 35002 89
all 35003
imp 35004 89
+ 27556 5
= 798 35006
imp 35007 89
all 35008
imp 35009 89
imp 35010 89
imp 35005 35011
imp 35012 89
imp 35001 35013
imp 31736 35014
imp 27041 35015
spec 34909 13538 34983
spec 35016 5 35017
mp 874 35018 3952
mp 33147 35019 33246
mp 965 35020 3952
mp 912 3952 35021
imp 27750 27579
imp 32237 35023
imp 27041 35024
spec 34909 13555 34983
spec 35025 1 35026
mp 874 35027 3952
mp 33455 35028 33535
mp 980 35029 3952
mp 929 35022 35030
intro 35031
mp 932 34989 35032
intro 35033
intro 35034
mp 980 3952 3952
intro 35036
intro 35037
mp 982 3952 35038
intro 35039
dne 35040
mp 980 35035 35041
intro 35042
mp 965 3952 3952
intro 35044
intro 35045
mp 982 3952 35046
intro 35047
dne 35048
mp 965 35043 35049
intro 35050
mp 983 3952 3952
intro 35052
intro 35053
mp 985 3952 35054
intro 35055
dne 35056
mp 983 35051 35057
intro 35058
mp 950 3952 3952
intro 35060
intro 35061
mp 985 3952 35062
intro 35063
dne 35064
mp 950 35059 35065
intro 35066
mp 986 35067 3952
intro 35068
intro 35069
intro 35070
gen 35071
gen 35072
gen 35073
gen 35074
gen 35075
gen 35076
gen 35077
gen 35078
gen 35079
mp 1010 34878 35080
intro 35081
imp 34902 34890
imp 31044 35083
spec 873 2352 3952
spec 35084 17 35085
mp 32710 35086 32973
mp 895 35087 3952
mp 950 3952 35088
imp 35013 35001
imp 31736 35090
spec 873 13538 3952
spec 35091 5 35092
mp 33147 35093 33246
mp 912 35094 3952
mp 965 3952 35095
imp 27579 27750
imp 32237 35097
spec 873 13555 3952
spec 35098 1 35099
mp 33455 35100 33535
mp 929 35101 3952
mp 980 35096 35102
intro 35103
mp 983 35089 35104
intro 35105
intro 35106
mp 929 3952 3952
intro 35108
intro 35109
mp 931 3952 35110
intro 35111
dne 35112
mp 929 35107 35113
intro 35114
mp 912 3952 3952
intro 35116
intro 35117
mp 931 3952 35118
intro 35119
dne 35120
mp 912 35115 35121
intro 35122
mp 932 3952 3952
intro 35124
intro 35125
mp 934 3952 35126
intro 35127
dne 35128
mp 932 35123 35129
intro 35130
mp 895 3952 3952
intro 35132
intro 35133
mp 934 3952 35134
intro 35135
dne 35136
mp 895 35131 35137
intro 35138
mp 935 35139 3952
intro 35140
intro 35141
intro 35142
gen 35143
gen 35144
gen 35145
gen 35146
gen 35147
gen 35148
gen 35149
gen 35150
gen 35151
mp 998 35082 35152
intro 35153
= 169 563
imp 35155 89
all 35156
imp 35157 89
imp 35158 829
all 35159
all 35160
imp 35161 89
imp 811 35162
imp 35163 89
imp 35164 89
all 35165
imp 35166 89
imp 35167 89
all 35168
imp 35169 89
imp 841 35170
all 35171
imp 511 9557
all 35173
all 35174
= 169 0
imp 35176 89
all 35177
imp 35178 89
* 4311 112
s 35180
= 7 35181
imp 35182 89
all 35183
imp 35184 89
* 1 35181
+ 35186 5
= 127 35187
imp 35188 89
all 35189
imp 35190 89
imp 35191 89
imp 35185 35192
imp 35193 89
imp 528 35194
imp 35179 35195
all 35196
all 35197
imp 35198 89
imp 35175 35199
imp 35200 89
imp 35201 89
all 35202
imp 35203 89
imp 35204 89
all 35205
imp 35206 89
ind 841
= 690 257
imp 35209 89
all 35210
imp 35211 89
imp 35212 89
imp 246 35213
imp 35214 89
imp 699 35215
imp 20402 35216
all 35217
all 35218
* 721 112
s 35220
= 7 35221
imp 35222 89
all 35223
imp 35224 89
* 1 35221
+ 35226 5
= 690 35227
imp 35228 89
all 35229
imp 35230 89
imp 35231 89
imp 35225 35232
imp 35233 89
imp 2396 35234
imp 35179 35235
all 35236
all 35237
imp 35238 89
imp 35219 35239
imp 35240 89
imp 35241 89
all 35242
imp 35243 89
spec 35205 127 3952
imp 528 528
imp 756 35246
all 35247
all 35248
* 3715 512
s 35250
= 7 35251
imp 35252 89
all 35253
imp 35254 89
* 1 35251
+ 35256 5
= 519 35257
imp 35258 89
all 35259
imp 35260 89
imp 35261 89
imp 35255 35262
imp 35263 89
imp 763 35264
imp 35179 35265
all 35266
all 35267
imp 35268 89
imp 35249 35269
imp 35270 89
spec 35242 112 3952
intro 3952
intro 35273
gen 35274
gen 35275
mp 35249 3952 35276
= 169 17
imp 35278 89
all 35279
imp 35280 89
spec 181 5 3952
= 2 17
imp 35283 89
all 35284
imp 35285 89
imp 97 4751
imp 5223 35287
spec 34226 0 34227
spec 35288 5 35289
mp 35179 35290 3952
spec 97 5 3952
mp 35286 35291 35292
mp 35281 35282 35293
intro 35294
dne 35295
intro 35296
intro 35297
gen 35298
gen 35299
mp 35268 35277 35300
intro 35301
mp 35271 35272 35302
intro 35303
mp 35244 35245 35304
intro 35305
mp 35207 35208 35306
imp 25713 8958
all 35308
all 35309
= 169 1264
imp 35311 89
all 35312
imp 35313 89
* 5147 112
s 35315
= 7 35316
imp 35317 89
all 35318
imp 35319 89
* 1 35316
+ 35321 5
= 127 35322
imp 35323 89
all 35324
imp 35325 89
imp 35326 89
imp 35320 35327
imp 35328 89
imp 748 35329
imp 35314 35330
all 35331
all 35332
imp 35333 89
imp 35310 35334
imp 35335 89
imp 35336 89
all 35337
imp 35338 89
imp 35339 89
all 35340
imp 35341 89
= 169 690
imp 35343 89
all 35344
imp 35345 89
imp 35346 8993
all 35347
all 35348
= 169 1725
imp 35350 89
all 35351
imp 35352 89
* 13052 112
s 35354
= 7 35355
imp 35356 89
all 35357
imp 35358 89
* 1 35355
+ 35360 5
= 127 35361
imp 35362 89
all 35363
imp 35364 89
imp 35365 89
imp 35359 35366
imp 35367 89
imp 807 35368
imp 35353 35369
all 35370
all 35371
imp 35372 89
imp 35349 35373
imp 35374 89
imp 35375 89
all 35376
imp 35377 89
imp 35378 89
all 35379
imp 35380 89
* 561 512
s 35382
= 7 35383
imp 35384 89
all 35385
imp 35386 89
* 1 35383
+ 35388 5
= 519 35389
imp 35390 89
all 35391
imp 35392 89
imp 35393 89
imp 35387 35394
imp 35395 89
imp 35396 89
all 35397
imp 699 89
all 35399
imp 35400 89
= 739 257
imp 35402 89
all 35403
imp 35404 89
imp 35405 89
imp 246 35406
imp 35407 89
imp 35408 89
all 35409
imp 35410 89
all 35411
spec 274 364 3952
spec 35412 127 35413
spec 35401 17 35414
= 169 739
imp 35416 89
all 35417
imp 35418 89
imp 35419 9027
all 35420
all 35421
= 169 2962
imp 35423 89
all 35424
imp 35425 89
+ 739 17
s 35427
* 35428 112
s 35429
= 7 35430
imp 35431 89
all 35432
imp 35433 89
* 1 35430
+ 35435 5
= 127 35436
imp 35437 89
all 35438
imp 35439 89
imp 35440 89
imp 35434 35441
imp 35442 89
imp 870 35443
imp 35426 35444
all 35445
all 35446
imp 35447 89
imp 35422 35448
imp 35449 89
imp 35450 89
all 35451
imp 35452 89
imp 35453 89
all 35454
imp 35455 89
+ 519 512
s 35457
* 35458 5
s 35459
= 665 35460
imp 35461 89
all 35462
imp 35463 89
* 1 35460
+ 35465 112
= 17 35466
imp 35467 89
all 35468
imp 35469 89
imp 35470 89
imp 35464 35471
imp 35472 89
+ 739 690
= 169 35474
imp 35475 89
all 35476
imp 35477 89
imp 35478 9402
all 35479
all 35480
imp 35481 89
imp 35473 35482
imp 35483 89
imp 35484 89
all 35485
imp 35486 89
imp 35487 89
all 35488
s 26429
* 35490 5
s 35491
= 665 35492
imp 35493 89
all 35494
imp 35495 89
* 1 35492
+ 35497 112
= 17 35498
imp 35499 89
all 35500
imp 35501 89
imp 35502 89
imp 35496 35503
imp 35504 89
+ 798 739
= 169 35506
imp 35507 89
all 35508
imp 35509 89
imp 35510 700
all 35511
all 35512
imp 35513 89
imp 35505 35514
imp 35515 89
imp 35516 89
all 35517
imp 35518 89
imp 35519 89
all 35520
imp 35521 89
imp 683 9557
all 35523
all 35524
imp 35525 89
imp 679 35526
imp 35527 89
imp 35528 89
all 35529
imp 35530 89
imp 35531 89
all 35532
imp 35533 89
all 35534
imp 9037 264
imp 683 35536
all 35537
all 35538
imp 35539 89
imp 679 35540
imp 35541 89
imp 35542 89
all 35543
imp 35544 89
imp 35545 89
all 35546
imp 35547 89
all 35548
all 35549
spec 715 17 3952
spec 35550 5 35551
spec 35535 4511 35552
spec 35522 1 35553
= 169 798
imp 35555 89
all 35556
imp 35557 89
imp 35558 9068
all 35559
all 35560
= 169 4221
imp 35562 89
all 35563
imp 35564 89
+ 798 17
s 35566
* 35567 112
s 35568
= 7 35569
imp 35570 89
all 35571
imp 35572 89
* 1 35569
+ 35574 5
= 127 35575
imp 35576 89
all 35577
imp 35578 89
imp 35579 89
imp 35573 35580
imp 35581 89
imp 1107 35582
imp 35565 35583
all 35584
all 35585
imp 35586 89
imp 35561 35587
imp 35588 89
imp 35589 89
all 35590
imp 35591 89
imp 35592 89
all 35593
imp 35594 89
= 169 861
imp 35596 89
all 35597
imp 35598 89
imp 35599 34010
all 35600
all 35601
= 169 4873
imp 35603 89
all 35604
imp 35605 89
+ 861 17
s 35607
* 35608 112
s 35609
= 7 35610
imp 35611 89
all 35612
imp 35613 89
* 1 35610
+ 35615 5
= 127 35616
imp 35617 89
all 35618
imp 35619 89
imp 35620 89
imp 35614 35621
imp 35622 89
imp 9026 35623
imp 35606 35624
all 35625
all 35626
imp 35627 89
imp 35602 35628
imp 35629 89
imp 35630 89
all 35631
imp 35632 89
imp 35633 89
all 35634
imp 35635 89
imp 9067 34141
imp 35558 35637
all 35638
all 35639
= 364 35575
imp 35641 89
all 35642
imp 35643 89
imp 35644 89
imp 35573 35645
imp 35646 89
imp 1107 35647
imp 35565 35648
all 35649
all 35650
imp 35651 89
imp 35640 35652
imp 35653 89
imp 35654 89
all 35655
imp 35656 89
spec 35634 5 3952
spec 35655 1 3952
= 665 35506
imp 35660 89
all 35661
imp 35662 89
* 222 519
s 35664
= 7 35665
imp 35666 89
all 35667
imp 35668 89
* 1 35665
+ 35670 5
= 690 35671
imp 35672 89
all 35673
imp 35674 89
imp 35675 89
imp 35669 35676
imp 35677 89
imp 35678 624
imp 35663 35679
+ 861 798
= 169 35681
imp 35682 89
all 35683
imp 35684 89
imp 35685 17027
all 35686
spec 35687 5 3952
spec 35680 1 35688
= 12878 35474
imp 35690 89
all 35691
imp 35692 89
= 665 798
imp 35694 89
all 35695
imp 35696 89
= 28505 5
imp 35698 89
all 35699
imp 35700 89
imp 35701 4751
imp 35697 35702
spec 34226 690 34227
spec 35703 26429 35704
mp 35419 35705 3952
= 26429 26429
spec 35691 519 3952
refl 26429
law 35709
mp 35707 35708 35710
intro 35711
mp 35693 35706 35712
mp 35478 35689 35713
* 222 1733
s 35715
= 7 35716
imp 35717 89
all 35718
imp 35719 89
* 1 35716
+ 35721 5
= 2050 35722
imp 35723 89
all 35724
imp 35725 89
imp 35726 89
imp 35720 35727
imp 35728 89
imp 35729 35678
imp 35697 35730
imp 35599 14587
all 35732
spec 35733 5 3952
spec 35731 1 35734
mp 35419 35735 3952
mp 9026 35736 3952
mp 528 35714 35737
intro 35738
intro 35739
gen 35740
gen 35741
mp 35422 3952 35742
= 5 519
imp 35744 89
* 35428 512
s 35746
= 7 35747
imp 35748 89
all 35749
imp 35750 89
* 1 35747
+ 35752 5
= 519 35753
imp 35754 89
all 35755
imp 35756 89
imp 35757 89
imp 35751 35758
imp 35759 89
+ 35428 1
= 35761 35474
imp 35762 89
all 35763
imp 35764 89
+ 798 112
s 35766
+ 35767 1
= 35768 35506
imp 35769 89
all 35770
imp 35771 89
* 35767 519
s 35773
= 7 35774
imp 35775 89
all 35776
imp 35777 89
* 1 35774
+ 35779 5
= 690 35780
imp 35781 89
all 35782
imp 35783 89
imp 35784 89
imp 35778 35785
imp 35786 89
* 35767 127
s 35788
= 7 35789
imp 35790 89
all 35791
imp 35792 89
* 1 35789
+ 35794 5
= 364 35795
imp 35796 89
all 35797
imp 35798 89
imp 35799 89
imp 35793 35800
imp 35801 89
imp 35787 35802
imp 35772 35803
spec 35687 30914 3952
spec 35804 1 35805
= 35768 5
imp 35807 89
all 35808
imp 35809 89
+ 519 690
= 1 35474
+ 1 739
= 12878 35813
spec 15 690 3952
spec 35814 519 35815
subst 35812 26429 35811 35816 35710
+ 739 798
= 7 35818
imp 35819 89
all 35820
imp 35821 89
+ 5 690
= 1 35427
spec 35814 5 35815
refl 30914
law 35826
subst 35824 30914 35823 35825 35827
= 12878 739
imp 35829 89
all 35830
imp 35831 89
= 665 739
imp 35833 89
all 35834
imp 35835 89
+ 112 798
s 35837
+ 35838 1
+ 739 5
= 35839 35840
imp 35841 89
all 35842
imp 35843 89
imp 35701 35844
imp 35836 35845
+ 798 5
= 722 35847
imp 35848 89
all 35849
imp 35850 89
imp 108 35851
imp 25824 35852
all 35853
= 1019 112
imp 35855 89
all 35856
imp 35857 89
= 4316 135
imp 35859 89
all 35860
imp 35861 89
imp 108 35862
imp 35858 35863
all 35864
all 35865
spec 731 5 3952
spec 35866 519 35867
spec 35854 690 35868
spec 35846 690 35869
mp 35346 35870 3952
spec 92 690 3952
mp 35832 35871 35872
subst 35822 35823 30914 35828 35873
subst 35810 35811 26429 35817 35874
mp 35765 35806 35875
imp 30366 35787
imp 35836 35877
* 35608 690
s 35879
= 7 35880
imp 35881 89
all 35882
imp 35883 89
* 1 35880
+ 35885 5
= 739 35886
imp 35887 89
all 35888
imp 35889 89
imp 35890 89
imp 35884 35891
imp 35892 89
imp 9026 35893
imp 35558 35894
all 35895
spec 35896 5 3952
spec 35878 1 35897
mp 35346 35898 3952
mp 870 35899 3952
mp 35760 35876 35900
intro 35901
= 25 690
imp 35903 89
all 35904
imp 35905 89
imp 23971 4751
imp 121 35907
spec 210 5 3952
spec 35908 519 35909
spec 30274 519 30275
mp 35426 35911 3952
mp 35906 35910 35912
mp 35745 35913 3952
mp 35346 35902 35914
mp 35443 3952 35915
intro 35916
s 35847
* 35918 127
s 35919
= 169 35920
imp 35921 89
all 35922
imp 35923 89
* 1 35920
+ 35925 17
= 364 35926
imp 35927 89
all 35928
imp 35929 89
imp 35930 89
imp 35924 35931
imp 35932 89
subst 4793 5 519 3952 4814
s 35506
* 35935 127
s 35936
= 7 35937
imp 35938 89
all 35939
imp 35940 89
* 1 35937
+ 35942 5
= 364 35943
imp 35944 89
all 35945
imp 35946 89
imp 35947 89
imp 35941 35948
imp 35949 89
* 2962 798
s 35951
= 7 35952
imp 35953 89
all 35954
imp 35955 89
* 1 35952
+ 35957 5
= 861 35958
imp 35959 89
all 35960
imp 35961 89
imp 35962 89
imp 35956 35963
imp 35964 89
= 1019 35952
imp 35966 89
all 35967
imp 35968 89
+ 35957 364
= 861 35970
imp 35971 89
all 35972
imp 35973 89
imp 35974 89
imp 35969 35975
imp 35976 89
* 4221 861
s 35978
= 1265 35979
imp 35980 89
all 35981
imp 35982 89
* 1 35979
+ 35984 512
= 1098 35985
imp 35986 89
all 35987
imp 35988 89
imp 35989 89
imp 35983 35990
imp 35991 89
= 7 35979
imp 35993 89
all 35994
imp 35995 89
+ 35984 5
= 1098 35997
imp 35998 89
all 35999
imp 36000 89
imp 36001 89
imp 35996 36002
imp 36003 89
imp 36004 26435
imp 35992 36005
* 4873 1098
s 36007
= 169 36008
imp 36009 89
all 36010
imp 36011 89
* 1 36008
+ 36013 17
= 1733 36014
imp 36015 89
all 36016
imp 36017 89
imp 36018 89
imp 36012 36019
imp 36020 89
= 7 36008
imp 36022 89
all 36023
imp 36024 89
+ 36013 5
= 1733 36026
imp 36027 89
all 36028
imp 36029 89
imp 36030 89
imp 36025 36031
imp 36032 89
imp 36033 104
imp 36021 36034
all 36035
= 169 35716
imp 36037 89
all 36038
imp 36039 89
+ 35721 17
= 2050 36041
imp 36042 89
all 36043
imp 36044 89
imp 36045 89
imp 36040 36046
imp 36047 89
imp 35729 104
imp 36048 36049
all 36050
all 36051
= 2528 462
imp 36053 89
all 36054
imp 36055 89
imp 36056 89
imp 460 36057
imp 36058 89
= 2528 617
imp 36060 89
all 36061
imp 36062 89
imp 36063 89
imp 616 36064
imp 36065 89
imp 36066 104
imp 36059 36067
all 36068
all 36069
all 36070
spec 630 798 3952
spec 36071 739 36072
spec 36052 519 36073
spec 36036 127 36074
spec 36006 1 36075
mp 35977 36076 3952
* 6 861
s 36078
= 169 36079
imp 36080 89
all 36081
imp 36082 89
* 1 36079
+ 36084 17
= 1098 36085
imp 36086 89
all 36087
imp 36088 89
imp 36089 89
imp 36083 36090
imp 36091 89
subst 36092 5 519 3952 3952
mp 35965 36077 36093
subst 35950 127 1 36094 3952
subst 35933 519 5 35934 36095
mp 35443 3952 36096
intro 36097
mp 35745 35917 36098
intro 36099
dne 36100
intro 36101
intro 36102
gen 36103
gen 36104
mp 35447 35743 36105
intro 36106
mp 35450 35659 36107
intro 36108
mp 35657 35658 36109
intro 36110
intro 36111
mp 35481 3952 3952
intro 36113
intro 36114
mp 35483 3952 36115
intro 36116
dne 36117
mp 35481 36112 36118
intro 36119
mp 35473 3952 3952
intro 36121
intro 36122
mp 35483 3952 36123
intro 36124
dne 36125
mp 35473 36120 36126
intro 36127
mp 35484 36128 3952
mp 35636 3952 36129
intro 36130
gen 36131
mp 35486 3952 36132
intro 36133
dne 36134
mp 35595 3952 36135
intro 36136
gen 36137
mp 35489 35554 36138
intro 36139
dne 36140
mp 35456 3952 36141
intro 36142
gen 36143
mp 35398 35415 36144
intro 36145
dne 36146
intro 36147
mp 832 3952 3952
intro 36149
intro 36150
mp 834 3952 36151
intro 36152
dne 36153
mp 832 36148 36154
intro 36155
mp 811 3952 3952
intro 36157
intro 36158
mp 834 3952 36159
intro 36160
dne 36161
mp 811 36156 36162
intro 36163
mp 835 36164 3952
mp 35381 3952 36165
intro 36166
gen 36167
mp 837 3952 36168
intro 36169
dne 36170
mp 35342 3952 36171
intro 36172
gen 36173
mp 840 3952 36174
intro 36175
dne 36176
intro 36177
gen 36178
mp 35172 35307 36179
gen 36180
gen 36181
gen 36182
gen 36183
gen 36184
mp 847 35154 36185
intro 36186
+ 222 5
+ 36188 1
= 36189 18
imp 36190 89
all 36191
imp 36192 89
+ 561 5
+ 36194 1
= 36195 135
imp 36196 89
all 36197
imp 36198 89
imp 36199 720
+ 563 5
+ 36201 1
= 36202 18
imp 36203 89
all 36204
imp 36205 89
imp 36206 5263
all 36207
spec 166 168 3952
spec 36208 5 36209
spec 36200 1 36210
= 36189 778
imp 36212 89
all 36213
imp 36214 89
+ 561 17
+ 36216 1
= 36217 721
imp 36218 89
all 36219
imp 36220 89
= 36217 5
imp 36222 89
all 36223
imp 36224 89
imp 4130 36225
imp 36221 36226
+ 563 112
+ 36228 1
= 36229 17
imp 36230 89
all 36231
imp 36232 89
= 36229 5
imp 36234 89
all 36235
imp 36236 89
imp 108 36237
imp 36233 36238
all 36239
s 25
spec 125 169 3952
spec 36240 36241 36242
spec 36227 8 36243
= 169 36241
= 36188 1
imp 36246 36225
spec 110 169 3952
spec 36247 36241 36248
= 665 4341
spec 11 17 3952
spec 36250 1 36251
mp 36245 36249 36252
mp 36215 36244 36253
mp 783 36254 3952
mp 36193 36211 36255
intro 36256
gen 36257
gen 36258
gen 36259
mp 791 36187 36260
intro 36261
imp 204 89
spec 559 1 3952
spec 558 5 36264
mp 36263 36265 3952
mp 186 3952 36266
intro 36267
dne 36268
intro 36269
gen 36270
gen 36271
mp 777 36262 36272
intro 36273
imp 35678 89
all 36275
imp 748 89
all 36277
imp 36278 89
= 798 257
imp 36280 89
all 36281
imp 36282 89
imp 36283 89
imp 246 36284
imp 36285 89
imp 36286 89
all 36287
imp 36288 89
all 36289
spec 274 512 3952
spec 36290 364 36291
spec 36279 5 36292
= 169 35665
imp 36294 89
all 36295
imp 36296 89
+ 35670 17
= 690 36298
imp 36299 89
all 36300
imp 36301 89
imp 36302 89
imp 36297 36303
imp 36304 89
* 561 690
s 36306
= 7 36307
imp 36308 89
all 36309
imp 36310 89
* 1 36307
+ 36312 5
= 739 36313
imp 36314 89
all 36315
imp 36316 89
imp 36317 89
imp 36311 36318
imp 36319 89
= 169 384
imp 36321 89
all 36322
imp 36323 89
* 1 384
+ 36325 17
= 512 36326
imp 36327 89
all 36328
imp 36329 89
imp 36330 89
imp 36324 36331
imp 36332 89
= 7 384
imp 36334 89
all 36335
imp 36336 89
+ 36325 5
= 512 36338
imp 36339 89
all 36340
imp 36341 89
imp 36342 89
imp 36337 36343
imp 36344 89
= 169 35383
imp 36346 89
all 36347
imp 36348 89
+ 35388 17
= 519 36350
imp 36351 89
all 36352
imp 36353 89
imp 36354 89
imp 36349 36355
imp 36356 89
imp 35396 104
imp 36357 36358
* 563 519
s 36360
= 169 36361
imp 36362 89
all 36363
imp 36364 89
* 1 36361
+ 36366 17
= 690 36367
imp 36368 89
all 36369
imp 36370 89
imp 36371 89
imp 36365 36372
imp 36373 89
= 7 36361
imp 36375 89
all 36376
imp 36377 89
+ 36366 5
= 690 36379
imp 36380 89
all 36381
imp 36382 89
imp 36383 89
imp 36378 36384
imp 36385 89
imp 36386 104
imp 36374 36387
all 36388
= 169 34248
imp 36390 89
all 36391
imp 36392 89
+ 34253 17
= 739 36394
imp 36395 89
all 36396
imp 36397 89
imp 36398 89
imp 36393 36399
imp 36400 89
imp 34261 104
imp 36401 36402
all 36403
all 36404
= 798 462
imp 36406 89
all 36407
imp 36408 89
imp 36409 89
imp 460 36410
imp 36411 89
= 798 617
imp 36413 89
all 36414
imp 36415 89
imp 36416 89
imp 616 36417
imp 36418 89
imp 36419 104
imp 36412 36420
all 36421
all 36422
all 36423
spec 630 364 3952
spec 36424 127 36425
spec 36405 17 36426
spec 36389 1 36427
spec 36359 5 36428
imp 36320 35396
imp 878 36430
imp 683 2775
all 36432
spec 36433 17 3952
spec 36431 1 36434
mp 3748 36435 3952
mp 35678 36436 3952
mp 36345 36429 36437
mp 36333 36438 3952
subst 36320 1 5 36439 3952
mp 36305 3952 36440
intro 36441
gen 36442
mp 36276 36293 36443
intro 36444
dne 36445
intro 36446
intro 36447
intro 36448
gen 36449
gen 36450
gen 36451
gen 36452
gen 36453
gen 36454
gen 36455
mp 773 36274 36456
intro 36457
= 36217 135
imp 36459 89
all 36460
imp 36461 89
= 722 36216
imp 36463 89
all 36464
imp 36465 89
s 32417
+ 36467 1
= 36468 36228
imp 36469 89
all 36470
imp 36471 89
= 36468 5
imp 36473 89
all 36474
imp 36475 89
imp 36237 36476
imp 36472 36477
s 1180
+ 36479 1
= 36480 17
imp 36481 89
all 36482
imp 36483 89
= 36480 5
imp 36485 89
all 36486
imp 36487 89
imp 108 36488
imp 36484 36489
all 36490
spec 125 778 3952
spec 36491 36188 36492
spec 36478 25 36493
= 778 36188
= 721 1
imp 36496 36476
spec 110 778 3952
spec 36497 36188 36498
= 1 36216
= 562 5108
spec 11 112 3952
spec 36501 5 36502
refl 36188
law 36504
subst 36500 36188 778 36503 36505
mp 36495 36499 36506
mp 36466 36494 36507
= 36229 4296
imp 36509 89
all 36510
imp 36511 89
imp 121 36512
imp 6448 36513
= 1265 364
imp 36515 89
all 36516
imp 36517 89
+ 1264 17
+ 36519 1
= 36520 475
imp 36521 89
all 36522
imp 36523 89
imp 108 36524
imp 36518 36525
all 36526
= 1726 112
imp 36528 89
all 36529
imp 36530 89
+ 1725 17
+ 36532 1
= 36533 135
imp 36534 89
all 36535
imp 36536 89
imp 108 36537
imp 36531 36538
all 36539
all 36540
spec 144 222 3952
spec 36541 17 36542
spec 36527 5 36543
spec 36514 1 36544
mp 720 36545 3952
mp 108 36546 3952
mp 36462 36508 36547
intro 36548
intro 36549
gen 36550
gen 36551
gen 36552
gen 36553
mp 732 36458 36554
intro 36555
imp 363 322
imp 283 36557
all 36558
+ 4310 1
= 36560 5
imp 36561 89
all 36562
imp 36563 89
imp 36564 89
imp 36559 36565
imp 36566 89
imp 36567 89
imp 283 36568
imp 36569 89
imp 36570 89
all 36571
+ 512 112
+ 36573 1
= 36574 5
imp 36575 89
all 36576
imp 36577 89
imp 36578 89
imp 325 36579
imp 36580 89
imp 36581 89
imp 283 36582
imp 36583 89
imp 36584 89
all 36585
imp 36586 89
spec 335 113 3952
spec 36587 5 36588
* 563 5
s 36590
= 562 36591
imp 36592 89
all 36593
imp 36594 89
* 1 36591
+ 36596 127
= 17 36597
imp 36598 89
all 36599
imp 36600 89
imp 36601 89
imp 36595 36602
imp 36603 89
imp 25713 9557
all 36605
all 36606
imp 36607 89
imp 36604 36608
imp 36609 89
imp 36610 89
all 36611
imp 36612 89
imp 36613 89
all 36614
imp 36615 89
imp 699 650
imp 683 36617
all 36618
all 36619
imp 36620 89
all 36621
imp 24611 322
imp 283 36623
all 36624
imp 748 650
imp 25713 36626
all 36627
all 36628
imp 36629 89
all 36630
imp 36631 89
imp 22982 36632
imp 36625 36633
imp 283 36634
= 22321 5
imp 36636 89
all 36637
imp 36638 89
imp 807 650
imp 511 36640
all 36641
all 36642
imp 36643 89
all 36644
imp 36645 89
imp 36639 36646
imp 325 36647
imp 283 36648
all 36649
= 861 521
imp 36651 89
all 36652
imp 36653 89
imp 36654 89
imp 518 36655
imp 36656 89
imp 36657 650
imp 511 36658
all 36659
all 36660
imp 36661 89
all 36662
imp 36663 89
imp 29742 36664
imp 325 36665
imp 283 36666
all 36667
all 36668
spec 663 127 3952
spec 36669 112 36670
spec 36650 17 36671
spec 36635 1 36672
mp 283 36673 3952
mp 36559 36674 3952
= 4569 4310
imp 36676 89
all 36677
imp 36678 89
= 12961 36573
imp 36680 89
all 36681
imp 36682 89
imp 36578 22982
imp 36683 36684
= 22321 17
imp 36686 89
all 36687
imp 36688 89
imp 108 36639
imp 36689 36690
all 36691
spec 125 127 3952
spec 36692 4296 36693
spec 36685 1 36694
= 4296 4296
spec 36677 5 3952
refl 4296
law 36698
mp 36696 36697 36699
intro 36700
mp 36679 36695 36701
mp 36564 36702 3952
mp 22972 36675 36703
* 1264 5
s 36705
= 1019 36706
imp 36707 89
all 36708
imp 36709 89
* 1 36706
+ 36711 364
= 17 36712
imp 36713 89
all 36714
imp 36715 89
imp 36716 89
imp 36710 36717
imp 36718 89
imp 35346 808
all 36720
all 36721
imp 36722 89
imp 36719 36723
imp 36724 89
imp 36725 89
all 36726
imp 36727 89
imp 36728 89
all 36729
imp 36730 89
* 563 112
s 36732
= 562 36733
imp 36734 89
all 36735
imp 36736 89
* 1 36733
+ 36738 127
= 5 36739
imp 36740 89
all 36741
imp 36742 89
imp 36743 89
imp 36737 36744
imp 36745 89
= 127 2389
imp 36747 89
all 36748
imp 36749 89
imp 36750 89
imp 2387 36751
imp 36752 89
= 112 2389
imp 36754 89
all 36755
imp 36756 89
imp 36757 89
imp 2387 36758
imp 36759 89
imp 36753 36760
imp 25713 36761
all 36762
all 36763
imp 36764 89
imp 36746 36765
imp 36766 89
imp 36767 89
all 36768
imp 24611 416
imp 283 36770
all 36771
imp 24854 497
imp 283 36773
all 36774
* 1264 127
s 36776
= 169 36777
imp 36778 89
all 36779
imp 36780 89
* 1 36777
+ 36782 17
= 5 36783
imp 36784 89
all 36785
imp 36786 89
imp 36787 89
imp 36781 36788
imp 36789 89
= 364 521
imp 36791 89
all 36792
imp 36793 89
imp 36794 89
imp 518 36795
imp 36796 89
imp 36797 535
imp 35346 36798
all 36799
all 36800
imp 36801 89
imp 36790 36802
imp 36803 89
imp 36804 89
all 36805
imp 36806 89
imp 318 36807
imp 36775 36808
imp 493 36809
imp 318 368
imp 283 36811
all 36812
= 5 36326
imp 36814 89
all 36815
imp 36816 89
imp 36817 89
imp 36324 36818
imp 36819 89
= 512 692
imp 36821 89
all 36822
imp 36823 89
imp 36824 89
imp 689 36825
imp 36826 89
= 112 692
imp 36828 89
all 36829
imp 36830 89
imp 36831 89
imp 689 36832
imp 36833 89
imp 36827 36834
imp 511 36835
all 36836
all 36837
imp 36838 89
imp 36820 36839
imp 36840 89
imp 36841 89
all 36842
imp 36843 89
imp 363 36844
imp 36813 36845
imp 359 36846
all 36847
spec 551 1 3952
spec 550 5 36849
spec 36848 112 36850
spec 36810 17 36851
mp 279 36852 3952
mp 36772 36853 3952
= 36574 17
imp 36855 89
all 36856
imp 36857 89
= 113 36573
imp 36859 89
all 36860
imp 36861 89
= 128 12861
imp 36863 89
all 36864
imp 36865 89
+ 12861 1
= 36867 5
imp 36868 89
all 36869
imp 36870 89
imp 36871 635
imp 36866 36872
= 4569 17
imp 36874 89
all 36875
imp 36876 89
imp 108 22972
imp 36877 36878
all 36879
spec 125 17 3952
spec 36880 4310 36881
spec 36873 5 36882
+ 17 364
= 36884 4310
spec 36860 364 3952
spec 4586 364 4587
mp 36885 36886 36887
intro 36888
mp 36862 36883 36889
mp 36858 36890 3952
mp 117 36854 36891
* 1725 5
s 36893
= 1265 36894
imp 36895 89
all 36896
imp 36897 89
* 1 36894
+ 36899 512
= 17 36900
imp 36901 89
all 36902
imp 36903 89
imp 36904 89
imp 36898 36905
imp 36906 89
imp 35419 8958
all 36908
all 36909
imp 36910 89
imp 36907 36911
imp 36912 89
imp 36913 89
all 36914
imp 36915 89
imp 36916 89
all 36917
imp 36918 89
spec 36917 1 3952
imp 748 36760
imp 25713 36921
all 36922
all 36923
imp 36924 89
imp 36746 36925
imp 36926 89
spec 36726 17 3952
mp 36746 3952 3952
= 364 34192
imp 36930 89
all 36931
imp 36932 89
imp 36933 89
imp 34190 36934
imp 36935 89
= 127 34192
imp 36937 89
all 36938
imp 36939 89
imp 36940 89
imp 34190 36941
imp 36942 89
imp 36936 36943
imp 5450 36944
= 364 692
imp 36946 89
all 36947
imp 36948 89
imp 36949 89
imp 689 36950
imp 36951 89
imp 36827 36952
imp 35419 36953
all 36954
spec 36955 5 3952
spec 36945 1 36956
mp 25713 36957 3952
* 222 739
s 36959
= 7 36960
imp 36961 89
all 36962
imp 36963 89
* 1 36960
+ 36965 5
= 798 36966
imp 36967 89
all 36968
imp 36969 89
imp 36970 89
imp 36964 36971
imp 36972 89
imp 36973 36936
imp 5450 36974
imp 870 36827
imp 35419 36976
all 36977
spec 36978 5 3952
spec 36975 1 36979
mp 25713 36980 3952
mp 748 36981 3952
mp 36753 36958 36982
intro 36983
intro 36984
gen 36985
gen 36986
mp 36924 36929 36987
intro 36988
mp 36927 36928 36989
intro 36990
mp 36728 36920 36991
intro 36992
intro 36993
mp 36764 3952 3952
intro 36995
intro 36996
mp 36766 3952 36997
intro 36998
dne 36999
mp 36764 36994 37000
intro 37001
intro 36929
intro 37003
mp 36766 3952 37004
intro 37005
dne 37006
mp 36746 37002 37007
intro 37008
mp 36767 37009 3952
mp 36919 3952 37010
intro 37011
gen 37012
mp 36769 36892 37013
intro 37014
dne 37015
mp 36731 3952 37016
intro 37017
gen 37018
mp 36622 36704 37019
intro 37020
dne 37021
intro 37022
mp 36564 3952 3952
intro 37024
intro 37025
mp 36566 3952 37026
intro 37027
dne 37028
mp 36564 37023 37029
intro 37030
mp 36559 3952 3952
intro 37032
intro 37033
mp 36566 3952 37034
intro 37035
dne 37036
mp 36559 37031 37037
intro 37038
mp 36567 3952 3952
intro 37040
intro 37041
mp 36569 3952 37042
intro 37043
dne 37044
mp 36567 37039 37045
intro 37046
mp 283 3952 3952
intro 37048
intro 37049
mp 36569 3952 37050
intro 37051
dne 37052
mp 283 37047 37053
intro 37054
mp 36570 37055 3952
mp 36616 3952 37056
intro 37057
gen 37058
mp 36572 36589 37059
intro 37060
dne 37061
gen 37062
gen 37063
gen 37064
gen 37065
mp 716 36556 37066
intro 37067
imp 699 36760
imp 20402 37069
all 37070
all 37071
imp 37072 89
all 37073
imp 37074 89
imp 318 37075
all 37076
= 25 17
imp 37078 89
all 37079
imp 37080 89
spec 37076 5 3952
spec 92 5 3952
mp 37081 37082 37083
intro 37084
imp 20032 37069
all 37086
all 37087
imp 37088 89
all 37089
imp 37090 89
imp 423 37091
imp 37076 37092
all 37093
imp 35179 651
all 37095
all 37096
imp 37097 89
all 37098
imp 37099 89
imp 35286 37100
ind 37076
= 0 257
imp 37103 89
all 37104
imp 37105 89
imp 37106 89
imp 246 37107
imp 37108 89
imp 2396 37109
imp 35179 37110
all 37111
all 37112
spec 37098 0 3952
mp 37113 37114 35300
intro 37115
intro 37116
mp 37101 37102 37117
mp 318 3952 3952
imp 748 535
imp 35158 37120
all 37121
all 37122
imp 37123 89
all 37124
imp 37125 89
imp 34199 89
all 37127
spec 35401 5 35414
imp 807 36834
imp 35314 37130
all 37131
all 37132
imp 37133 89
all 37134
imp 37135 89
* 561 364
s 37137
= 169 37138
imp 37139 89
all 37140
imp 37141 89
* 1 37138
+ 37143 17
= 5 37144
imp 37145 89
all 37146
imp 37147 89
imp 37148 89
imp 37142 37149
imp 37150 89
imp 36952 36834
imp 683 37152
all 37153
all 37154
imp 37155 89
imp 37151 37156
imp 37157 89
imp 37158 89
all 37159
= 216 364
imp 37161 89
all 37162
imp 37163 89
= 59 512
imp 37165 89
all 37166
imp 37167 89
imp 24611 37168
imp 283 37169
all 37170
* 563 512
s 37172
= 169 37173
imp 37174 89
all 37175
imp 37176 89
* 1 37173
+ 37178 17
= 5 37179
imp 37180 89
all 37181
imp 37182 89
imp 37183 89
imp 37177 37184
imp 37185 89
= 512 741
imp 37187 89
all 37188
imp 37189 89
imp 37190 89
imp 738 37191
imp 37192 89
= 112 741
imp 37194 89
all 37195
imp 37196 89
imp 37197 89
imp 738 37198
imp 37199 89
imp 37193 37200
imp 25713 37201
all 37202
all 37203
imp 37204 89
imp 37186 37205
imp 37206 89
imp 37207 89
all 37208
imp 37209 89
imp 24611 37210
imp 37171 37211
imp 37164 37212
= 216 512
imp 37214 89
all 37215
imp 37216 89
= 59 519
imp 37218 89
all 37219
imp 37220 89
imp 318 37221
imp 283 37222
all 37223
= 5 36298
imp 37225 89
all 37226
imp 37227 89
imp 37228 89
imp 36297 37229
imp 37230 89
= 519 800
imp 37232 89
all 37233
imp 37234 89
imp 37235 89
imp 797 37236
imp 37237 89
= 112 800
imp 37239 89
all 37240
imp 37241 89
imp 37242 89
imp 797 37243
imp 37244 89
imp 37238 37245
imp 511 37246
all 37247
all 37248
imp 37249 89
imp 37231 37250
imp 37251 89
imp 37252 89
all 37253
imp 37254 89
imp 24854 37255
imp 37224 37256
imp 37217 37257
all 37258
= 690 521
imp 37260 89
all 37261
imp 37262 89
imp 37263 89
imp 518 37264
imp 37265 89
imp 37266 535
imp 511 37267
all 37268
all 37269
imp 37270 89
imp 507 37271
imp 37272 89
imp 37273 89
all 37274
imp 37275 89
imp 318 37276
imp 500 37277
imp 493 37278
all 37279
all 37280
spec 551 5 3952
spec 37281 112 37282
spec 37259 17 37283
spec 37213 1 37284
mp 359 37285 3952
= 8 519
imp 37287 89
all 37288
imp 37289 89
imp 37290 37168
imp 283 37291
spec 37292 1 3952
mp 283 37293 3952
= 25 364
imp 37295 89
all 37296
imp 37297 89
imp 22972 108
imp 37298 37299
spec 124 112 5526
spec 37300 364 37301
mp 363 37302 3952
mp 26453 37303 3952
mp 24854 37294 37304
intro 37305
intro 37306
gen 37307
mp 371 37286 37308
= 22321 127
imp 37310 89
all 37311
imp 37312 89
imp 29742 108
imp 35906 37314
spec 124 512 5526
spec 37315 112 37316
* 561 519
s 37318
= 7 37319
imp 37320 89
all 37321
imp 37322 89
* 1 37319
+ 37324 5
= 690 37325
imp 37326 89
all 37327
imp 37328 89
imp 37329 89
imp 37323 37330
imp 37331 89
= 8 690
imp 37333 89
all 37334
imp 37335 89
imp 37332 37336
= 8 739
imp 37338 89
all 37339
imp 37340 89
imp 748 37341
all 37342
= 8 798
imp 37344 89
all 37345
imp 37346 89
imp 36286 37347
all 37348
all 37349
spec 556 512 3952
spec 37350 364 37351
spec 37343 17 37352
spec 37337 1 37353
mp 34199 37354 3952
mp 37290 37317 37355
mp 37313 37356 3952
mp 363 37309 37357
imp 870 37200
imp 35353 37359
all 37360
all 37361
imp 37362 89
all 37363
imp 37364 89
spec 37363 1 3952
imp 23538 89
= 512 34254
imp 37368 89
all 37369
imp 37370 89
imp 37371 89
imp 34252 37372
imp 37373 89
= 127 34254
imp 37375 89
all 37376
imp 37377 89
imp 37378 89
imp 34252 37379
imp 37380 89
imp 37374 37381
imp 29753 37382
= 364 800
imp 37384 89
all 37385
imp 37386 89
imp 37387 89
imp 797 37388
imp 37389 89
imp 37238 37390
imp 35346 37391
all 37392
spec 37393 5 3952
spec 37383 1 37394
mp 683 37395 3952
* 222 798
s 37397
= 7 37398
imp 37399 89
all 37400
imp 37401 89
* 1 37398
+ 37403 5
= 861 37404
imp 37405 89
all 37406
imp 37407 89
imp 37408 89
imp 37402 37409
imp 37410 89
imp 37411 37374
imp 29753 37412
imp 1107 37238
imp 35346 37414
all 37415
spec 37416 5 3952
spec 37413 1 37417
mp 683 37418 3952
mp 807 37419 3952
mp 36952 37396 37420
intro 37421
= 25 512
imp 37423 89
all 37424
imp 37425 89
spec 35908 364 35909
spec 30274 364 30275
mp 35314 37428 3952
mp 37426 37427 37429
mp 37367 37430 3952
mp 683 37422 37431
mp 36834 3952 37432
intro 37433
= 127 33255
imp 37435 89
all 37436
imp 37437 89
imp 37438 89
imp 33254 37439
imp 37440 89
* 1264 739
s 37442
= 7 37443
imp 37444 89
all 37445
imp 37446 89
* 1 37443
+ 37448 5
= 798 37449
imp 37450 89
all 37451
imp 37452 89
imp 37453 89
imp 37447 37454
imp 37455 89
* 1725 690
s 37457
= 7 37458
imp 37459 89
all 37460
imp 37461 89
* 1 37458
+ 37463 5
= 127 37464
imp 37465 89
all 37466
imp 37467 89
imp 37468 89
imp 37462 37469
imp 37470 89
= 562 37443
imp 37472 89
all 37473
imp 37474 89
+ 37448 127
= 798 37476
imp 37477 89
all 37478
imp 37479 89
imp 37480 89
imp 37475 37481
imp 37482 89
* 1725 798
s 37484
= 1019 37485
imp 37486 89
all 37487
imp 37488 89
* 1 37485
+ 37490 364
= 861 37491
imp 37492 89
all 37493
imp 37494 89
imp 37495 89
imp 37489 37496
imp 37497 89
= 7 37485
imp 37499 89
all 37500
imp 37501 89
+ 37490 5
= 861 37503
imp 37504 89
all 37505
imp 37506 89
imp 37507 89
imp 37502 37508
imp 37509 89
imp 37510 8488
imp 37498 37511
* 2962 861
s 37513
= 169 37514
imp 37515 89
all 37516
imp 37517 89
* 1 37514
+ 37519 17
= 1098 37520
imp 37521 89
all 37522
imp 37523 89
imp 37524 89
imp 37518 37525
imp 37526 89
= 7 37514
imp 37528 89
all 37529
imp 37530 89
+ 37519 5
= 1098 37532
imp 37533 89
all 37534
imp 37535 89
imp 37536 89
imp 37531 37537
imp 37538 89
imp 37539 104
imp 37527 37540
all 37541
* 222 1098
s 37543
= 169 37544
imp 37545 89
all 37546
imp 37547 89
* 1 37544
+ 37549 17
= 1733 37550
imp 37551 89
all 37552
imp 37553 89
imp 37554 89
imp 37548 37555
imp 37556 89
= 7 37544
imp 37558 89
all 37559
imp 37560 89
+ 37549 5
= 1733 37562
imp 37563 89
all 37564
imp 37565 89
imp 37566 89
imp 37561 37567
imp 37568 89
imp 37569 104
imp 37557 37570
all 37571
all 37572
= 2050 462
imp 37574 89
all 37575
imp 37576 89
imp 37577 89
imp 460 37578
imp 37579 89
= 2050 617
imp 37581 89
all 37582
imp 37583 89
imp 37584 89
imp 616 37585
imp 37586 89
imp 37587 104
imp 37580 37588
all 37589
all 37590
all 37591
spec 630 739 3952
spec 37592 690 37593
spec 37573 364 37594
spec 37542 112 37595
spec 37512 1 37596
mp 37483 37597 3952
mp 37456 37598 3952
subst 37471 112 1 37599 3952
intro 37600
* 6 798
s 37602
= 169 37603
imp 37604 89
all 37605
imp 37606 89
* 1 37603
+ 37608 17
= 861 37609
imp 37610 89
all 37611
imp 37612 89
imp 37613 89
imp 37607 37614
imp 37615 89
= 1 512
refl 364
law 37618
subst 37617 364 5 23617 37619
subst 37616 5 364 37620 3952
mp 37456 37601 37621
subst 37441 364 5 23617 37622
mp 36834 3952 37623
intro 37624
mp 37367 37434 37625
intro 37626
dne 37627
intro 37628
intro 37629
gen 37630
gen 37631
mp 37133 37366 37632
intro 37633
intro 37634
mp 37155 3952 3952
intro 37636
intro 37637
mp 37157 3952 37638
intro 37639
dne 37640
mp 37155 37635 37641
intro 37642
mp 37151 3952 3952
intro 37644
intro 37645
mp 37157 3952 37646
intro 37647
dne 37648
mp 37151 37643 37649
intro 37650
mp 37158 37651 3952
mp 37365 3952 37652
intro 37653
gen 37654
mp 37160 37358 37655
intro 37656
dne 37657
mp 37136 3952 37658
intro 37659
gen 37660
mp 37128 37129 37661
intro 37662
dne 37663
mp 37126 3952 37664
intro 37665
gen 37666
mp 37074 37119 37667
intro 37668
dne 37669
intro 37670
spec 5525 17 5527
mp 102 37672 5529
mp 423 37673 3952
mp 318 37671 37674
intro 37675
intro 37676
gen 37677
mp 37094 37118 37678
mp 37077 37085 37679
intro 37680
intro 37681
intro 37682
gen 37683
gen 37684
gen 37685
gen 37686
mp 664 37068 37687
intro 37688
+ 470 5
= 37690 364
imp 37691 89
all 37692
imp 37693 89
imp 37694 89
imp 616 37695
imp 37696 89
+ 470 17
= 37698 364
imp 37699 89
all 37700
imp 37701 89
imp 37702 89
imp 460 37703
imp 37704 89
= 665 37138
imp 37706 89
all 37707
imp 37708 89
* 37138 1
+ 37710 112
= 37711 512
imp 37712 89
all 37713
imp 37714 89
imp 37715 89
imp 37709 37716
imp 37717 89
= 7 37138
imp 37719 89
all 37720
imp 37721 89
+ 37710 5
= 37723 512
imp 37724 89
all 37725
imp 37726 89
imp 37727 89
imp 37722 37728
imp 37729 89
imp 37730 7560
imp 37718 37731
* 37173 1
+ 37733 17
= 37734 519
imp 37735 89
all 37736
imp 37737 89
imp 37738 89
imp 37177 37739
imp 37740 89
= 7 37173
imp 37742 89
all 37743
imp 37744 89
+ 37733 5
= 37746 519
imp 37747 89
all 37748
imp 37749 89
imp 37750 89
imp 37745 37751
imp 37752 89
imp 37753 104
imp 37741 37754
all 37755
= 587 690
imp 37757 89
all 37758
imp 37759 89
imp 37760 89
imp 586 37761
imp 37762 89
= 228 690
imp 37764 89
all 37765
imp 37766 89
imp 37767 89
imp 226 37768
imp 37769 89
imp 37770 104
imp 37763 37771
all 37772
all 37773
spec 606 127 3952
spec 37774 241 37775
spec 37756 5 37776
spec 37732 1 37777
+ 37143 5
= 512 37779
imp 37780 89
all 37781
imp 37782 89
imp 37783 89
imp 37722 37784
imp 37785 89
imp 37786 37730
* 514 1
+ 37788 5
= 37789 519
imp 37790 89
all 37791
imp 37792 89
imp 37793 89
imp 518 37794
imp 37795 89
imp 528 37796
all 37797
= 248 690
imp 37799 89
all 37800
imp 37801 89
imp 37802 89
imp 246 37803
imp 37804 89
imp 35215 37805
all 37806
all 37807
spec 611 127 3952
spec 37808 112 37809
spec 37798 17 37810
spec 37787 5 37811
mp 469 37812 3952
mp 37705 37778 37813
spec 37787 1 37811
mp 624 37815 3952
mp 37697 37814 37816
intro 37817
intro 37818
gen 37819
gen 37820
gen 37821
gen 37822
gen 37823
mp 631 37689 37824
intro 37825
mp 246 3952 3952
intro 37827
intro 37828
mp 263 3952 37829
intro 37830
dne 37831
mp 246 3952 37832
mp 261 3952 3952
intro 37834
intro 37835
mp 263 3952 37836
intro 37837
dne 37838
spec 37700 1 3952
* 428 5
+ 37841 17
= 37842 1
= 1 364
refl 127
law 37845
subst 37844 127 257 3952 37846
= 37842 42
= 470 461
spec 66 242 3952
spec 37849 1 37850
refl 248
law 37852
subst 37848 247 256 37851 37853
subst 37843 257 127 37847 37854
mp 249 37840 37855
intro 37856
mp 37702 3952 37857
intro 37858
gen 37859
mp 260 37839 37860
intro 37861
dne 37862
mp 252 37833 37863
intro 37864
intro 37865
gen 37866
gen 37867
gen 37868
gen 37869
mp 612 37826 37870
intro 37871
imp 573 89
all 37873
+ 568 17
= 569 37875
= 4454 4524
= 127 112
imp 37877 37878
= 5121 13
imp 37880 24176
all 37881
spec 46 112 3952
spec 37882 17 37883
spec 37879 568 37884
* 563 17
+ 37886 127
= 37887 1
* 563 1
+ 37889 112
+ 37886 112
= 37890 37891
+ 36590 112
= 37893 512
+ 37889 127
= 37895 512
imp 37896 204
imp 37894 37897
imp 20177 37898
= 1019 1725
imp 37900 89
all 37901
imp 37902 89
+ 36705 127
= 37904 519
* 1264 1
+ 37906 364
= 37907 519
imp 37908 204
imp 37905 37909
imp 37903 37910
all 37911
= 1265 2962
imp 37913 89
all 37914
imp 37915 89
+ 36893 364
= 37917 690
* 1725 1
+ 37919 17
= 37920 690
imp 37921 204
imp 37918 37922
imp 37916 37923
all 37924
all 37925
* 2962 5
+ 37927 112
= 37928 739
* 2962 1
+ 37930 17
= 37931 739
imp 37932 204
imp 37929 37933
imp 17034 37934
all 37935
all 37936
all 37937
= 569 798
= 572 798
imp 37940 204
imp 37939 37941
imp 567 37942
all 37943
all 37944
all 37945
all 37946
spec 581 364 3952
spec 37947 127 37948
spec 37938 17 37949
spec 37926 112 37950
spec 37912 1 37951
spec 37899 5 37952
mp 20104 37953 3952
mp 573 37954 3952
mp 570 37955 3952
mp 108 30269 37956
= 1019 1264
imp 37958 89
all 37959
imp 37960 89
= 37887 512
= 37890 512
imp 37963 318
imp 37962 37964
imp 37961 37965
= 1265 1725
imp 37967 89
all 37968
imp 37969 89
+ 36705 364
= 37971 519
+ 37906 127
= 37973 519
imp 37974 204
imp 37972 37975
imp 37970 37976
all 37977
= 1726 2962
imp 37979 89
all 37980
imp 37981 89
+ 36893 512
= 37983 690
imp 37984 37922
imp 37982 37985
all 37986
all 37987
spec 37938 112 37949
spec 37988 17 37989
spec 37978 5 37990
spec 37966 1 37991
mp 567 37992 3952
mp 570 37993 3952
mp 573 37994 3952
mp 204 37957 37995
subst 4793 5 1 37996 4814
subst 3997 1 5 37997 4018
refl 37875
law 37999
subst 37892 5 1 37998 38000
= 1 37893
refl 572
law 38003
subst 38002 572 364 3952 38004
subst 30310 572 37875 38001 38005
subst 37888 364 37875 38006 3952
mp 37876 37885 38007
mp 8442 3952 38008
intro 38009
gen 38010
mp 37874 3952 38011
intro 38012
dne 38013
mp 37 3952 38014
intro 38015
gen 38016
mp 590 3952 38017
intro 38018
dne 38019
intro 38020
mp 598 3952 3952
intro 38022
intro 38023
mp 600 3952 38024
intro 38025
dne 38026
mp 598 38021 38027
intro 38028
mp 226 3952 3952
intro 38030
intro 38031
mp 600 3952 38032
intro 38033
dne 38034
mp 226 38029 38035
intro 38036
mp 601 38037 3952
intro 38038
mp 591 3952 3952
intro 38040
intro 38041
mp 593 3952 38042
intro 38043
dne 38044
mp 591 38039 38045
intro 38046
mp 586 3952 3952
intro 38048
intro 38049
mp 593 3952 38050
intro 38051
dne 38052
mp 586 38047 38053
intro 38054
mp 594 38055 3952
intro 38056
intro 38057
gen 38058
gen 38059
gen 38060
gen 38061
mp 607 37872 38062
intro 38063
s 37887
+ 38065 1
= 38066 37887
imp 38067 89
all 38068
imp 38069 89
spec 181 569 3952
+ 37893 1
= 38072 37887
imp 38073 89
all 38074
imp 38075 89
= 38066 37893
imp 38077 89
all 38078
imp 38079 89
* 1264 112
+ 38081 364
s 38082
+ 38083 1
* 1264 17
+ 38085 127
= 38084 38086
imp 38087 89
all 38088
imp 38089 89
+ 38086 1
= 38091 5
imp 38092 89
all 38093
imp 38094 89
= 38084 5
imp 38096 89
all 38097
imp 38098 89
imp 38095 38099
imp 38090 38100
* 1725 127
+ 38102 512
s 38103
+ 38104 1
= 38105 17
imp 38106 89
all 38107
imp 38108 89
= 38105 5
imp 38110 89
all 38111
imp 38112 89
imp 108 38113
imp 38109 38114
all 38115
s 569
spec 125 38117 3952
spec 38116 572 38118
spec 38101 569 38119
+ 37886 563
+ 38121 1
= 38122 37893
imp 38123 89
all 38124
imp 38125 89
= 38066 38121
imp 38127 89
all 38128
imp 38129 89
+ 38081 1264
= 38084 38131
imp 38132 89
all 38133
imp 38134 89
+ 38131 1
= 38136 5
imp 38137 89
all 38138
imp 38139 89
imp 38140 38099
imp 38135 38141
+ 568 561
spec 38116 38143 38118
spec 38142 572 38144
+ 37886 561
+ 38146 1
= 38147 38121
imp 38148 89
all 38149
imp 38150 89
= 38066 38146
imp 38152 89
all 38153
imp 38154 89
+ 38081 563
= 38084 38156
imp 38157 89
all 38158
imp 38159 89
+ 38156 1
= 38161 5
imp 38162 89
all 38163
imp 38164 89
imp 38165 38099
imp 38160 38166
+ 568 222
spec 38116 38168 38118
spec 38167 38143 38169
= 38117 38168
= 38065 1
imp 38172 38099
spec 110 38117 3952
spec 38173 38168 38174
= 1 38146
addS 568 112
law 38177
refl 38168
law 38179
subst 38176 38168 38117 38178 38180
mp 38171 38175 38181
mp 38155 38170 38182
+ 37886 1
= 38184 37886
imp 38185 89
all 38186
imp 38187 89
+ 38081 1
= 38189 38081
imp 38190 89
all 38191
imp 38192 89
+ 38081 5
= 38161 38194
imp 38195 89
all 38196
imp 38197 89
imp 5267 38198
imp 38193 38199
+ 38102 1
= 38201 38102
imp 38202 89
all 38203
imp 38204 89
+ 38102 17
+ 38206 1
+ 38102 5
= 38207 38208
imp 38209 89
all 38210
imp 38211 89
imp 108 38212
imp 38205 38213
all 38214
* 2962 364
+ 38216 1
= 38217 112
imp 38218 89
all 38219
imp 38220 89
+ 38216 17
+ 38222 1
= 38223 135
imp 38224 89
all 38225
imp 38226 89
imp 108 38227
imp 38221 38228
all 38229
all 38230
spec 144 568 3952
spec 38231 568 38232
spec 38215 222 38233
spec 38200 561 38234
spec 92 568 3952
mp 38188 38235 38236
mp 567 38237 3952
mp 38151 38183 38238
mp 38130 38145 38239
+ 36590 1
= 38241 37893
imp 38242 89
all 38243
imp 38244 89
= 38122 36590
imp 38246 89
all 38247
imp 38248 89
= 38136 38085
imp 38250 89
all 38251
imp 38252 89
+ 38085 1
= 38254 5
imp 38255 89
all 38256
imp 38257 89
imp 38258 38140
imp 38253 38259
+ 38102 1725
+ 38261 1
= 38262 17
imp 38263 89
all 38264
imp 38265 89
= 38262 5
imp 38267 89
all 38268
imp 38269 89
imp 108 38270
imp 38266 38271
all 38272
spec 125 38143 3952
spec 38273 571 38274
spec 38260 572 38275
* 563 168
+ 38277 1
= 38278 36590
imp 38279 89
all 38280
imp 38281 89
= 38122 38277
imp 38283 89
all 38284
imp 38285 89
* 1264 222
= 38136 38287
imp 38288 89
all 38289
imp 38290 89
+ 38287 1
= 38292 5
imp 38293 89
all 38294
imp 38295 89
imp 38296 38140
imp 38291 38297
* 561 6
spec 38273 38299 38274
spec 38298 571 38300
= 38143 38299
= 38121 1
imp 38303 38140
spec 110 38143 3952
spec 38304 38299 38305
= 1 38277
mulS 561 5
law 38308
refl 38299
law 38310
subst 38307 38299 38143 38309 38311
mp 38302 38306 38312
mp 38286 38301 38313
= 38292 36705
imp 38315 89
all 38316
imp 38317 89
imp 4751 38318
imp 13024 38319
* 1725 17
+ 38321 1
= 38322 36893
imp 38323 89
all 38324
imp 38325 89
imp 108 38326
imp 13038 38327
all 38328
* 2962 17
+ 38330 1
= 38331 148
imp 38332 89
all 38333
imp 38334 89
imp 108 38335
imp 13050 38336
all 38337
all 38338
spec 157 561 3952
spec 38339 561 38340
spec 38329 6 38341
spec 38320 1 38342
mp 13020 38343 13066
mp 186 38344 3952
mp 38282 38314 38345
mp 38249 38276 38346
= 572 572
spec 38243 17 3952
mp 38348 38349 38004
intro 38350
mp 38245 38347 38351
mp 38126 38240 38352
mp 38080 38120 38353
= 572 569
= 37893 1
imp 38356 38095
spec 110 572 3952
spec 38357 569 38358
= 1 37887
refl 569
law 38361
subst 38360 569 364 3952 38362
subst 38356 364 569 38363 3952
mp 38355 38359 38364
mp 38076 38354 38365
mp 38070 38071 38366
intro 38367
mp 186 38368 36266
intro 38369
dne 38370
intro 38371
intro 38372
intro 38373
gen 38374
gen 38375
gen 38376
gen 38377
gen 38378
gen 38379
mp 582 38064 38380
intro 38381
imp 3997 89
spec 210 1 3952
spec 209 5 38384
imp 326 318
spec 206 5 3952
spec 38386 1 38387
mp 200 38388 3952
mp 204 38385 38389
imp 7560 121
spec 110 5 3952
spec 38391 1 38392
subst 3997 1 5 3952 4018
mp 104 38393 38394
mp 108 3952 38395
intro 38396
mp 38383 38390 38397
intro 38398
gen 38399
gen 38400
mp 560 38382 38401
intro 38402
+ 5 256
= 38404 127
spec 37296 256 3952
* 5 428
+ 17 38407
= 38408 1
spec 4030 256 4031
subst 38409 257 127 37847 38410
mp 38405 38406 38411
intro 38412
mp 37298 3952 38413
intro 38414
gen 38415
mp 260 37839 38416
intro 38417
dne 38418
intro 38419
gen 38420
gen 38421
gen 38422
gen 38423
mp 557 38403 38424
intro 38425
* 6 364
s 38427
* 38428 1
* 37138 17
s 38430
= 38429 38431
imp 38432 89
all 38433
imp 38434 89
imp 6477 38435
all 38436
imp 38437 89
all 38438
imp 204 368
imp 283 38440
all 38441
* 6 512
s 38443
* 38444 1
* 34186 17
s 38446
= 38445 38447
imp 38448 89
all 38449
imp 38450 89
imp 423 38451
all 38452
imp 38453 89
all 38454
imp 38455 89
imp 38442 38456
imp 359 38457
spec 442 17 3952
spec 38458 5 38459
mp 493 38460 3952
mp 500 38461 3952
+ 37143 112
= 5 38463
imp 38464 89
all 38465
imp 38466 89
imp 38467 89
imp 37709 38468
imp 38469 89
imp 699 36834
imp 683 38471
all 38472
all 38473
imp 38474 89
imp 38470 38475
imp 38476 89
imp 38477 89
all 38478
imp 38479 89
s 37841
* 427 364
+ 38482 17
* 38481 38483
+ 364 38484
= 38485 462
imp 38486 89
all 38487
imp 38488 89
imp 38489 89
imp 460 38490
imp 38491 89
* 37173 112
s 38493
* 37172 519
+ 38495 127
* 38494 38496
+ 519 38497
= 38498 521
imp 38499 89
all 38500
imp 38501 89
imp 38502 89
imp 518 38503
imp 38504 89
imp 528 38505
imp 511 38506
all 38507
all 38508
imp 38509 89
imp 38492 38510
imp 38511 89
s 247
* 241 127
+ 38514 5
* 38513 38515
+ 127 38516
spec 38478 38517 3952
= 25 427
imp 38519 89
all 38520
imp 38521 89
imp 121 30273
spec 175 5 3952
spec 38523 241 38524
= 128 427
imp 38526 89
all 38527
imp 38528 89
= 25 127
imp 38530 89
all 38531
imp 38532 89
= 113 364
imp 38534 89
all 38535
imp 38536 89
imp 22972 121
imp 38537 38538
= 128 17
imp 38540 89
all 38541
imp 38542 89
imp 108 635
imp 38543 38544
all 38545
spec 125 5 3952
spec 38546 112 38547
spec 38539 241 38548
mp 38533 38549 3952
+ 30773 1
= 38551 427
imp 38552 89
all 38553
imp 38554 89
= 128 30773
imp 38556 89
all 38557
imp 38558 89
= 4569 30776
imp 38560 89
all 38561
imp 38562 89
+ 30776 1
= 38564 5
imp 38565 89
all 38566
imp 38567 89
imp 38568 22972
imp 38563 38569
spec 22985 8040 22986
spec 38570 241 38571
= 112 8040
imp 8488 22972
spec 110 112 3952
spec 38574 8040 38575
= 1 30773
refl 8040
law 38578
subst 38577 8040 112 32499 38579
mp 38573 38576 38580
mp 38559 38572 38581
= 128 127
imp 38583 89
all 38584
imp 38585 89
= 216 222
imp 38587 89
all 38588
imp 38589 89
= 216 561
imp 38591 89
all 38592
imp 38593 89
= 38564 568
imp 38595 89
all 38596
imp 38597 89
imp 22972 38598
imp 38594 38599
= 216 563
imp 38601 89
all 38602
imp 38603 89
+ 8038 1
= 38605 36590
imp 38606 89
all 38607
imp 38608 89
imp 108 38609
imp 38604 38610
all 38611
= 38605 148
imp 38613 89
all 38614
imp 38615 89
imp 108 38616
imp 493 38617
all 38618
all 38619
spec 157 51 3952
spec 38620 168 38621
spec 38612 112 38622
spec 38600 112 38623
spec 220 17 3952
mp 38590 38624 38625
spec 92 112 3952
mp 38586 38626 38627
mp 38555 38582 38628
mp 38529 38550 38629
mp 38522 38525 38630
mp 460 3952 38631
* 1 38515
+ 38633 127
* 38634 242
+ 38635 5
= 38517 38636
spec 38487 38634 3952
s 470
* 38639 38483
+ 364 38640
* 1 38483
+ 38642 364
* 38643 428
+ 38644 17
= 38641 38645
s 37710
* 37137 512
+ 38648 5
* 38647 38649
+ 512 38650
* 1 38649
+ 38652 512
* 38653 37138
+ 38654 5
= 38651 38655
all 38656
s 37733
* 37172 17
+ 38659 5
* 38658 38660
+ 17 38661
* 1 38660
+ 38663 17
* 38664 37173
+ 38665 5
= 38662 38666
all 38667
all 38668
spec 455 241 3952
spec 38669 127 38670
spec 38657 5 38671
spec 38646 1 38672
mp 38637 38638 38673
intro 38674
mp 38489 38632 38675
intro 38676
mp 38492 3952 38677
= 37788 38497
imp 38679 89
all 38680
imp 38681 89
* 35665 1
= 38683 5
imp 38684 89
all 38685
imp 38686 89
= 30914 36298
imp 38688 89
all 38689
imp 38690 89
imp 38691 89
imp 36297 38692
imp 38693 89
imp 38687 38694
imp 36305 38695
+ 38648 112
* 38431 38697
= 169 36307
imp 38699 89
all 38700
imp 38701 89
+ 36312 17
= 739 38703
imp 38704 89
all 38705
imp 38706 89
imp 38707 89
imp 38702 38708
imp 38709 89
* 36307 1
= 38711 5
imp 38712 89
all 38713
imp 38714 89
= 35840 38703
imp 38716 89
all 38717
imp 38718 89
imp 38719 89
imp 38702 38720
imp 38721 89
imp 38715 38722
imp 38710 38723
all 38724
= 169 36960
imp 38726 89
all 38727
imp 38728 89
+ 36965 17
= 798 38730
imp 38731 89
all 38732
imp 38733 89
imp 38734 89
imp 38729 38735
imp 38736 89
* 36960 1
= 38738 5
imp 38739 89
all 38740
imp 38741 89
= 35847 38730
imp 38743 89
all 38744
imp 38745 89
imp 38746 89
imp 38729 38747
imp 38748 89
imp 38742 38749
imp 38737 38750
all 38751
all 38752
= 861 462
imp 38754 89
all 38755
imp 38756 89
imp 38757 89
imp 460 38758
imp 38759 89
= 34464 462
imp 38761 89
all 38762
imp 38763 89
imp 38764 89
imp 460 38765
imp 38766 89
imp 474 38767
imp 38760 38768
all 38769
all 38770
all 38771
spec 488 512 3952
spec 38772 364 38773
spec 38753 5 38774
spec 38725 1 38775
spec 38696 38698 38776
mp 528 38777 3952
= 37788 38494
imp 38779 89
all 38780
imp 38781 89
* 1264 519
s 38783
* 38784 127
s 38785
= 38683 38786
imp 38787 89
all 38788
imp 38789 89
* 38786 5
= 38683 38791
imp 38792 89
all 38793
imp 38794 89
imp 38790 38795
= 38711 17
imp 38797 89
all 38798
imp 38799 89
= 38711 69
imp 38801 89
all 38802
imp 38803 89
imp 38800 38804
all 38805
spec 303 38428 3952
spec 38806 38431 38807
spec 38796 38697 38808
* 6 519
s 38810
* 38811 1
= 38812 38786
imp 38813 89
all 38814
imp 38815 89
imp 1667 38816
spec 38817 5 3952
mp 511 38818 3952
mp 38782 38809 38819
mp 38682 38778 38820
intro 38821
intro 38822
gen 38823
gen 38824
mp 38509 38678 38825
intro 38826
mp 38512 38518 38827
intro 38828
mp 38480 3952 38829
intro 38830
gen 38831
mp 38439 38462 38832
intro 38833
dne 38834
intro 38835
intro 38836
intro 38837
gen 38838
gen 38839
gen 38840
gen 38841
mp 552 38426 38842
intro 38843
mp 460 3952 3952
intro 38845
intro 38846
mp 468 3952 38847
intro 38848
dne 38849
mp 460 3952 38850
mp 466 3952 3952
intro 38852
intro 38853
mp 468 3952 38854
intro 38855
dne 38856
= 812 38463
imp 38858 89
all 38859
imp 38860 89
= 37710 17
imp 38862 89
all 38863
+ 519 112
+ 37178 127
= 38865 38866
imp 38867 89
all 38868
imp 38869 89
* 8 37138
+ 38871 112
= 812 38872
spec 38868 8 3952
* 18 37173
+ 38875 127
= 4524 38876
* 5 37138
+ 38878 112
= 1 519
refl 512
law 38881
subst 38880 512 38879 3952 38882
* 17 37173
+ 38884 127
+ 38885 1
= 38886 38876
* 37173 5
= 1 38888
refl 37710
law 38890
subst 38889 37710 17 3952 38891
subst 23661 17 37710 38892 23663
+ 38885 38888
= 38894 1
* 127 364
* 1 38896
* 5 38896
* 5 364
+ 38899 112
+ 38898 38900
+ 5 38901
+ 30977 38902
+ 38897 38903
+ 1 38904
= 1 38876
= 38876 1
+ 38898 38899
+ 5 38908
+ 30977 38909
+ 38897 38910
+ 1 38911
+ 38912 112
* 364 512
* 5 38914
* 5 512
* 17 38914
* 17 512
+ 38917 38918
+ 17 38919
+ 38916 38920
+ 38915 38921
+ 5 38922
+ 38923 127
= 38924 1
+ 38911 112
+ 1 38926
+ 38922 127
+ 5 38928
= 38929 8
= 38928 1
+ 38910 112
+ 38897 38932
+ 38921 127
+ 38915 38934
+ 38915 1
= 38935 38936
= 38934 1
+ 38909 112
+ 30977 38939
+ 38920 127
+ 38916 38941
+ 38916 1
= 38942 38943
= 38941 1
+ 38908 112
+ 5 38946
+ 38919 127
+ 17 38948
= 38949 25
+ 38919 1
+ 38918 1
+ 38917 38952
= 38951 38953
* 512 519
* 112 38955
+ 38956 5
+ 38957 1
+ 38956 8
= 38958 38959
all 38960
spec 23 38898 3952
spec 38961 38899 38962
spec 38954 112 38963
refl 38947
law 38965
subst 38950 38946 38901 38964 38966
+ 38920 1
+ 17 38951
= 38968 38969
+ 112 8
= 159 38971
all 38972
spec 23 5 3952
spec 38973 38908 38974
spec 38970 112 38975
subst 38945 38947 38902 38967 38976
refl 38940
law 38978
subst 38944 38939 38902 38977 38979
+ 38921 1
+ 38916 38968
= 38981 38982
* 17 519
+ 38984 5
+ 38985 1
+ 38984 8
= 38986 38987
all 38988
spec 23 30977 3952
spec 38989 38909 38990
spec 38983 112 38991
subst 38938 38940 38903 38980 38992
refl 38933
law 38994
subst 38937 38932 38903 38993 38995
+ 38922 1
+ 38915 38981
= 38997 38998
* 17 38955
+ 39000 5
+ 39001 1
+ 39000 8
= 39002 39003
all 39004
spec 23 38897 3952
spec 39005 38910 39006
spec 38999 112 39007
subst 38931 38933 38904 38996 39008
refl 38927
law 39010
subst 38930 38926 38904 39009 39011
+ 38923 1
+ 5 38997
= 39013 39014
spec 23 1 3952
spec 22 38911 39016
spec 39015 112 39017
subst 38925 38927 38905 39012 39018
= 38876 4454
= 38875 1
+ 38896 364
+ 51 39022
* 13 39023
+ 5 17
+ 38914 512
+ 51 39026
* 39025 39027
= 39028 1
+ 38897 30977
+ 1 39030
+ 39031 38909
+ 38915 38916
+ 5 39033
+ 39034 38920
= 39035 1
+ 39030 38909
+ 1 39037
+ 39033 38920
+ 5 39039
= 39040 8
+ 39033 1
+ 38915 38943
= 39042 39043
spec 39005 30977 39006
spec 39044 38909 39045
refl 39038
law 39047
subst 39041 39037 38911 39046 39048
+ 39034 1
+ 5 39042
= 39050 39051
spec 22 39030 39016
spec 39052 38909 39053
subst 39036 39038 38912 39049 39054
* 1 39023
* 5 39023
+ 39056 39057
* 5 39027
* 17 39027
+ 39059 39060
= 39061 1
+ 39031 39057
+ 39034 39060
= 39064 39050
= 39060 1
* 5 51
* 5 39022
+ 39067 39068
* 17 51
* 17 39026
+ 39070 39071
= 39072 1
+ 5 39068
+ 17 39071
= 39075 25
+ 38914 1
* 17 39077
+ 38917 70
= 39078 39079
* 112 8
+ 148 292
= 39081 39082
all 39083
spec 74 5 3952
spec 39084 38896 39085
spec 39080 364 39086
refl 39074
law 39088
subst 39076 39068 38908 39087 39089
+ 1 39071
= 39072 39091
spec 53 5 3952
refl 39069
law 39094
subst 39092 39067 5 39093 39095
subst 39073 39074 38909 39090 39096
* 17 216
+ 39070 70
= 39098 39099
spec 39084 51 39085
spec 39100 39022 39101
subst 39066 39069 38909 39097 39102
refl 39063
law 39104
subst 39065 39057 38909 39103 39105
+ 1 39060
= 39061 39107
= 39059 1
* 1 39022
+ 52 39110
* 5 39026
+ 39067 39112
= 39113 1
+ 1 39110
+ 5 39112
= 39116 8
* 5 39077
+ 38915 59
= 39118 39119
spec 74 1 3952
spec 73 38896 39121
spec 39120 364 39122
refl 39115
law 39124
subst 39117 39110 39030 39123 39125
+ 1 39112
= 39113 39127
spec 53 1 3952
refl 39111
law 39130
subst 39128 52 1 39129 39131
subst 39114 39115 39031 39126 39132
* 5 216
+ 39067 59
= 39134 39135
spec 73 51 39121
spec 39136 39022 39137
subst 39109 39111 39031 39133 39138
refl 39058
law 39140
subst 39108 39056 39031 39139 39141
subst 39062 39063 39032 39106 39142
* 39025 1
+ 59 70
= 39144 39145
spec 80 1 3952
spec 79 5 39147
spec 39146 39023 39148
subst 39029 39058 39032 39143 39149
subst 39029 39032 38912 39055 39150
* 13 37138
* 39025 37173
= 39153 39144
= 37173 1
+ 39022 51
+ 39026 51
= 39157 1
+ 38896 12852
+ 38914 216
+ 51 39077
= 39160 39161
+ 38955 8
+ 38955 1
+ 5 39164
= 39163 39165
all 39166
spec 34 38896 3952
spec 39167 51 39168
spec 39162 364 39169
+ 38896 12899
+ 38914 31597
= 39172 39077
refl 39171
law 39174
subst 39173 12899 12852 33026 39175
+ 39026 1
+ 38914 12961
= 39177 39178
+ 38955 5
+ 39180 1
= 39181 39163
all 39182
spec 23 38896 3952
spec 39183 364 39184
spec 39179 51 39185
subst 39158 39171 39159 39176 39186
subst 39158 39159 39023 39170 39187
s 39022
= 1 39157
+ 39022 0
s 39191
+ 39026 0
s 39193
= 39194 193
add0 39022
law 39196
refl 39192
law 39198
subst 39195 39191 39022 39197 39199
addS 39022 0
law 39201
subst 39158 39192 39189 39200 39202
refl 39156
law 39204
subst 39190 39156 39189 39203 39205
= 37173 193
= 37172 1
* 4507 364
* 12852 512
= 39210 1
+ 364 38896
spec 32536 38896 32537
+ 30776 38896
+ 30774 38914
+ 1 38914
= 39215 39216
refl 39214
law 39218
subst 39217 30776 364 32493 39219
* 12852 1
* 364 1
+ 55 39222
= 39221 39223
spec 8084 127 8085
spec 39224 364 39225
subst 39211 39214 39212 39220 39226
subst 39211 39212 39022 39213 39227
= 37172 32694
refl 37137
law 39230
subst 39229 561 4507 12916 39231
subst 39208 39209 39022 39228 39232
refl 37138
law 39234
subst 39207 37137 39022 39233 39235
subst 39155 39189 39156 39206 39236
subst 39155 39156 39023 39188 39237
refl 39152
law 39239
subst 39154 37138 39023 39238 39240
= 38875 37178
spec 4030 1 4031
refl 38871
law 39244
subst 39242 8 13 39243 39245
subst 39021 39152 39024 39241 39246
subst 39021 39024 38912 39151 39247
refl 38872
law 39249
subst 39020 38871 38912 39248 39250
subst 38907 38913 38905 39019 39251
subst 38906 38872 38905 39252 39250
+ 38902 39031
+ 38918 127
+ 38917 39255
+ 17 39256
+ 39257 39034
= 39258 1
+ 30977 38901
+ 38897 39260
+ 1 39261
+ 5 39262
+ 38916 39256
+ 38915 39264
+ 5 39265
+ 17 39266
= 39267 1
+ 5 39261
+ 1 39269
+ 17 39265
+ 5 39271
= 39272 8
= 39271 1
+ 5 39260
+ 38897 39275
+ 17 39264
+ 38915 39277
= 39278 38936
+ 17 38943
+ 38916 25
= 39280 39281
+ 5 113
= 38971 39283
all 39284
spec 34 5 3952
spec 39285 30977 39286
spec 39282 38901 39287
refl 39276
law 39289
subst 39279 39275 38903 39288 39290
+ 17 38936
+ 38915 25
= 39292 39293
spec 39285 38897 39286
spec 39294 39260 39295
subst 39274 39276 38904 39291 39296
refl 39270
law 39298
subst 39273 39269 38904 39297 39299
spec 39285 1 39286
spec 32 39261 39301
subst 39268 39270 38905 39300 39302
+ 38901 39031
+ 5 39304
+ 39256 39034
+ 17 39306
= 39307 25
= 39306 1
+ 30977 38900
+ 38897 39310
+ 1 39311
+ 38898 39312
+ 38916 39255
+ 38915 39314
+ 5 39315
+ 38917 39316
= 39317 1
+ 38898 39311
+ 1 39319
+ 38917 39315
+ 5 39321
= 39322 8
= 39321 1
+ 38898 39310
+ 38897 39325
+ 38917 39314
+ 38915 39327
= 39328 38936
+ 38917 38943
+ 38917 1
+ 38916 39331
= 39330 39332
+ 38956 1
+ 5 39334
= 38959 39335
all 39336
spec 34 38898 3952
spec 39337 30977 39338
spec 39333 38900 39339
refl 39326
law 39341
subst 39329 39325 39260 39340 39342
+ 38917 38936
+ 38915 39331
= 39344 39345
spec 39337 38897 39338
spec 39346 39310 39347
subst 39324 39326 39261 39343 39348
refl 39320
law 39350
subst 39323 39319 39261 39349 39351
+ 38917 8
+ 5 39331
= 39353 39354
spec 39337 1 39338
spec 39355 39311 39356
subst 39318 39320 39262 39352 39357
+ 38900 39031
+ 38898 39359
+ 39255 39034
+ 38917 39361
= 39362 39331
= 39361 1
+ 30977 112
+ 38897 39365
+ 1 39366
+ 38899 39367
+ 38916 127
+ 38915 39369
+ 5 39370
+ 38918 39371
= 39372 1
+ 38899 39366
+ 1 39374
+ 38918 39370
+ 5 39376
= 39377 8
= 39376 1
+ 38899 39365
+ 38897 39380
+ 38918 39369
+ 38915 39382
= 39383 38936
+ 38918 38943
+ 38916 38952
= 39385 39386
* 112 519
+ 39388 8
+ 39388 1
+ 5 39390
= 39389 39391
all 39392
spec 34 38899 3952
spec 39393 30977 39394
spec 39387 112 39395
refl 39381
law 39397
subst 39384 39380 39310 39396 39398
+ 38918 38936
+ 38915 38952
= 39400 39401
spec 39393 38897 39394
spec 39402 39365 39403
subst 39379 39381 39311 39399 39404
refl 39375
law 39406
subst 39378 39374 39311 39405 39407
+ 38918 8
+ 5 38952
= 39409 39410
spec 39393 1 39394
spec 39411 39366 39412
subst 39373 39375 39312 39408 39413
+ 112 39031
+ 38899 39415
+ 127 39034
+ 38918 39417
= 39418 38952
= 39417 1
+ 112 39030
+ 1 39421
+ 127 39033
+ 5 39423
= 39424 8
= 39423 1
+ 112 30977
+ 38897 39427
+ 127 38916
+ 38915 39429
= 39430 38936
spec 4455 30977 4456
refl 39428
law 39433
subst 39431 39427 39365 39432 39434
+ 127 38936
+ 38915 128
= 39436 39437
spec 4572 38897 4573
spec 39438 30977 39439
subst 39426 39428 39366 39435 39440
refl 39422
law 39442
subst 39425 39421 39366 39441 39443
spec 4572 1 4573
spec 4445 39030 39445
subst 39420 39422 39367 39444 39446
refl 39416
law 39448
subst 39419 39415 39367 39447 39449
+ 39255 1
+ 38918 128
= 39451 39452
+ 39388 5
+ 39454 1
= 39455 39389
all 39456
spec 23 38899 3952
spec 39457 112 39458
spec 39453 39031 39459
subst 39364 39416 39368 39450 39460
subst 39364 39368 39312 39414 39461
refl 39360
law 39463
subst 39363 39359 39312 39462 39464
+ 39256 1
+ 38917 39451
= 39466 39467
spec 38961 38900 38962
spec 39468 39031 39469
subst 39309 39360 39313 39465 39470
subst 39309 39313 39262 39358 39471
refl 39305
law 39473
subst 39308 39304 39262 39472 39474
+ 39257 1
+ 17 39466
= 39476 39477
spec 38973 38901 38974
spec 39478 39031 39479
subst 39259 39305 39263 39475 39480
subst 39259 39263 38905 39303 39481
+ 38902 37710
+ 39257 38888
= 39484 39476
= 38888 1
* 39023 1
* 39027 5
= 39488 1
* 39022 1
+ 55 39490
* 39026 5
+ 8061 39492
= 39493 1
+ 1 39490
+ 5 39492
= 39496 8
= 39492 1
* 38896 1
+ 39499 39222
* 38914 5
* 512 5
+ 39501 39502
= 39503 1
+ 38897 39222
+ 38915 39502
= 39506 38936
* 512 1
= 39508 32694
spec 66 364 3952
spec 39509 1 39510
refl 39505
law 39512
subst 39507 39222 30977 39511 39513
+ 1 39502
= 39503 39515
= 39501 1
* 127 30977
* 364 38916
= 39519 1
* 32655 364
* 38899 1
* 5 39222
= 39522 39523
spec 86 1 3952
spec 85 127 39525
spec 39524 364 39526
* 127 1
* 39528 364
* 364 5
* 39530 512
= 39531 32694
= 39222 30977
spec 66 127 3952
spec 39533 1 39534
refl 39529
law 39536
subst 39532 39528 32655 39535 39537
= 1 39531
* 39530 1
* 364 59
= 39540 39541
* 39502 1
* 512 59
= 39543 39544
all 39545
spec 86 127 3952
spec 39546 1 39547
spec 39542 364 39548
subst 39539 39529 39518 39549 39537
subst 39520 39529 39521 39538 39550
subst 39520 39521 38897 39527 39551
* 127 39222
* 364 39502
= 39554 39222
refl 39553
law 39556
subst 39555 39222 30977 39511 39557
* 38914 1
* 364 39508
= 39559 39560
spec 39546 364 39547
spec 39561 1 39562
subst 39517 39553 39518 39558 39563
subst 39517 39518 38897 39552 39564
refl 39500
law 39566
subst 39516 39499 38897 39565 39567
subst 39504 39505 39030 39514 39568
* 39026 1
+ 39559 39508
= 39570 39571
* 39180 1
* 38955 1
+ 39574 59
= 39573 39575
all 39576
spec 80 38896 3952
spec 39577 364 39578
spec 39572 1 39579
subst 39498 39500 39030 39569 39580
refl 39495
law 39582
subst 39497 39490 39030 39581 39583
+ 1 39492
= 39493 39585
spec 56 1 3952
refl 39491
law 39588
subst 39586 55 1 39587 39589
subst 39494 39495 39031 39584 39590
* 39027 1
+ 55 39570
= 39592 39593
spec 8084 39022 8085
spec 39594 1 39595
subst 39489 39491 39031 39591 39596
= 38888 64
subst 39598 37138 39023 39238 38891
subst 39486 39487 39031 39597 39599
refl 39483
law 39601
subst 39485 37710 39031 39600 39602
+ 1 38888
= 38894 39604
= 38885 1
= 38885 4454
= 38884 1
= 38884 70
refl 38878
law 39610
subst 39609 37138 39023 39238 39611
subst 39608 39057 38909 39103 39612
refl 38879
law 39614
subst 39607 38878 38909 39613 39615
subst 39606 38939 38902 38977 39616
+ 38879 37710
refl 39618
law 39619
subst 39605 38879 38902 39617 39620
subst 38895 39483 39254 39603 39621
subst 38895 39254 38905 39482 39622
subst 38895 38905 38872 39253 39623
subst 38887 37710 17 38893 39624
subst 38877 38879 512 38883 39625
mp 38873 38874 39626
intro 39627
mp 38870 3952 39628
intro 39629
gen 39630
mp 38864 3952 39631
intro 39632
dne 39633
mp 38861 3952 39634
intro 39635
gen 39636
mp 465 38857 39637
intro 39638
dne 39639
mp 479 38851 39640
intro 39641
intro 39642
intro 39643
gen 39644
gen 39645
gen 39646
gen 39647
gen 39648
mp 489 38844 39649
intro 39650
* 127 112
+ 39652 17
* 666 39653
+ 112 39654
= 39655 1
* 5 112
* 1 39657
* 17 112
* 1 39659
* 112 112
* 17 39661
* 1 39662
+ 17 39659
+ 5 39664
+ 39663 39665
+ 39660 39666
+ 39658 39667
+ 64 39668
* 5 39653
+ 39670 112
* 39671 561
+ 39672 17
= 1 39673
= 39673 1
+ 39663 39664
+ 39660 39676
+ 39658 39677
+ 64 39678
+ 39679 5
* 5 17
* 17 127
* 5 39682
* 112 127
* 5 39684
* 127 127
* 112 39686
* 5 39687
+ 112 39684
+ 39688 39689
+ 39685 39690
+ 39683 39691
+ 39681 39692
+ 39693 17
= 39694 1
+ 39678 5
+ 64 39696
+ 39692 17
+ 39681 39698
+ 39681 1
= 39699 39700
= 39698 1
+ 39677 5
+ 39658 39703
+ 39691 17
+ 39683 39705
+ 39683 1
= 39706 39707
= 39705 1
+ 39676 5
+ 39660 39710
+ 39690 17
+ 39685 39712
+ 39685 1
= 39713 39714
= 39712 1
+ 39664 5
+ 39663 39717
+ 39689 17
+ 39688 39719
+ 39688 1
= 39720 39721
= 39719 1
+ 5 39659
+ 17 39724
+ 112 25
+ 17 113
= 39726 39727
spec 4446 5 4447
spec 39728 39659 39729
+ 39659 5
+ 17 39731
+ 39684 17
+ 112 39733
= 39734 113
+ 39684 1
+ 1 39684
= 39736 39737
spec 15 39659 3952
spec 39738 5 39739
refl 39732
law 39741
subst 39735 39731 39724 39740 39742
+ 39689 1
+ 112 39736
= 39744 39745
spec 4466 39659 4467
spec 39746 5 39747
subst 39723 39732 39725 39743 39748
subst 39723 39725 39665 39730 39749
refl 39718
law 39751
subst 39722 39717 39665 39750 39752
+ 39690 1
+ 39688 39744
= 39754 39755
* 364 364
* 127 39757
* 17 39758
+ 39759 5
+ 39760 1
+ 39759 8
= 39761 39762
all 39763
spec 23 39663 3952
spec 39764 39664 39765
spec 39756 5 39766
subst 39716 39718 39666 39753 39767
refl 39711
law 39769
subst 39715 39710 39666 39768 39770
+ 39691 1
+ 39685 39754
= 39772 39773
* 17 38896
+ 39775 5
+ 39776 1
+ 39775 8
= 39777 39778
all 39779
spec 23 39660 3952
spec 39780 39676 39781
spec 39774 5 39782
subst 39709 39711 39667 39771 39783
refl 39704
law 39785
subst 39708 39703 39667 39784 39786
+ 39692 1
+ 39683 39772
= 39788 39789
* 112 364
* 17 39791
+ 39792 5
+ 39793 1
+ 39792 8
= 39794 39795
all 39796
spec 23 39658 3952
spec 39797 39677 39798
spec 39790 5 39799
subst 39702 39704 39668 39787 39800
refl 39697
law 39802
subst 39701 39696 39668 39801 39803
+ 39693 1
+ 39681 39788
= 39805 39806
+ 39731 1
+ 39659 8
= 39808 39809
all 39810
spec 23 64 3952
spec 39811 39678 39812
spec 39807 5 39813
subst 39695 39697 39669 39804 39814
= 39673 42
= 39672 1
+ 39660 17
+ 64 39818
* 39819 4438
+ 39685 112
+ 39681 39821
* 39822 4507
= 39823 1
+ 64 39658
+ 39825 39677
+ 39681 39683
+ 39827 1
+ 39681 39707
= 39828 39829
spec 39811 39658 39812
spec 39830 39677 39831
* 64 4438
* 39818 4438
+ 39833 39834
* 39681 4507
* 39821 4507
+ 39836 39837
= 39838 1
+ 39825 39834
+ 39827 39837
= 39841 39828
= 39837 1
+ 39660 39663
+ 39844 39664
+ 39685 39688
+ 39846 1
+ 39685 39721
= 39847 39848
spec 39780 39663 39781
spec 39849 39664 39850
* 39660 4438
* 17 4438
+ 39852 39853
* 39685 4507
* 112 4507
+ 39855 39856
= 39857 1
+ 39844 39853
+ 39846 39856
= 39860 39847
= 39856 1
+ 39070 39659
* 112 51
+ 39864 39684
= 39865 39737
spec 53 17 3952
refl 39863
law 39868
subst 39866 39070 17 39867 39869
* 112 216
+ 39864 292
= 39871 39872
* 127 8
* 127 5
+ 39875 39528
= 39874 39876
all 39877
spec 74 17 3952
spec 39878 51 39879
spec 39873 112 39880
subst 39862 39863 39664 39870 39881
refl 39859
law 39883
subst 39861 39853 39664 39882 39884
+ 1 39856
= 39857 39886
= 39855 1
* 39660 51
* 39660 112
+ 39889 39890
* 39685 51
* 39685 127
+ 39892 39893
= 39894 1
+ 39660 39890
+ 39685 39893
= 39897 39714
= 39893 1
* 39659 112
* 1 39900
* 39684 127
* 5 39902
= 39903 59
* 39684 1
* 112 39528
= 39905 39906
* 39875 1
* 127 59
= 39908 39909
all 39910
spec 86 17 3952
spec 39911 112 39912
spec 39907 112 39913
refl 39901
law 39915
subst 39904 39900 39662 39914 39916
* 39685 1
* 5 39905
= 39918 39919
spec 85 39659 39525
spec 39920 112 39921
subst 39899 39901 39663 39917 39922
refl 39896
law 39924
subst 39898 39890 39663 39923 39925
+ 1 39893
= 39894 39927
spec 53 39660 3952
refl 39891
law 39930
subst 39928 39889 39660 39929 39931
subst 39895 39896 39844 39926 39932
* 39685 216
+ 39892 39918
= 39934 39935
* 39775 8
* 39775 5
* 39775 1
+ 39938 39939
= 39937 39940
all 39941
spec 74 39660 3952
spec 39942 51 39943
spec 39936 112 39944
subst 39888 39891 39844 39933 39945
refl 39854
law 39947
subst 39887 39852 39844 39946 39948
subst 39858 39859 39845 39885 39949
* 39821 1
+ 39918 292
= 39951 39952
* 39776 1
+ 39939 59
= 39954 39955
all 39956
spec 80 39660 3952
spec 39957 17 39958
spec 39953 4438 39959
subst 39843 39854 39845 39950 39960
subst 39843 39845 39677 39851 39961
refl 39840
law 39963
subst 39842 39834 39677 39962 39964
+ 1 39837
= 39838 39966
= 39836 1
* 64 51
* 64 112
+ 39969 39970
* 39681 51
* 39681 127
+ 39972 39973
= 39974 1
+ 64 39970
+ 39681 39973
= 39977 39700
* 39681 1
* 5 70
= 39979 39980
spec 85 5 39525
spec 39981 112 39982
refl 39976
law 39984
subst 39978 39970 39658 39983 39985
+ 1 39973
= 39974 39987
spec 53 64 3952
refl 39971
law 39990
subst 39988 39969 64 39989 39991
subst 39975 39976 39825 39986 39992
* 39681 216
+ 39972 39979
= 39994 39995
* 39659 8
* 39659 5
* 39659 1
+ 39998 39999
= 39997 40000
all 40001
spec 74 64 3952
spec 40002 51 40003
spec 39996 112 40004
subst 39968 39971 39825 39993 40005
refl 39835
law 40007
subst 39967 39833 39825 40006 40008
subst 39839 39840 39826 39965 40009
* 39822 1
+ 39979 39951
= 40011 40012
* 39731 1
+ 39999 59
= 40014 40015
all 40016
spec 80 64 3952
spec 40017 39818 40018
spec 40013 4438 40019
subst 39824 39835 39826 40010 40020
subst 39824 39826 39679 39832 40021
* 39819 222
* 39822 561
= 40024 40011
refl 40023
law 40026
subst 40025 222 4438 4545 40027
= 39672 32848
= 39671 1
+ 64 39660
+ 40031 17
+ 39681 39685
+ 40033 1
+ 39681 39714
= 40034 40035
spec 39811 39660 39812
spec 40036 17 40037
= 39671 4524
= 39670 1
* 1 39724
* 5 25
+ 39681 59
= 40042 40043
spec 73 5 39121
spec 40044 39659 40045
= 39670 59
= 39653 1
= 39653 42
= 39528 32655
spec 66 112 3952
spec 40050 17 40051
refl 445
law 40053
subst 40049 348 39659 40052 40054
subst 40048 39731 39724 39740 40055
refl 448
law 40057
subst 40047 445 39724 40056 40058
subst 40040 40041 40031 40046 40059
refl 449
law 40061
subst 40039 448 40031 40060 40062
subst 40030 40032 39819 40038 40063
refl 450
law 40065
subst 40029 449 39819 40064 40066
subst 39817 40023 39820 40028 40067
subst 39817 39820 39679 40022 40068
refl 451
law 40070
subst 39816 450 39679 40069 40071
subst 39675 39680 39669 39815 40072
subst 39674 451 39669 40073 40071
+ 39663 39724
+ 39660 40075
+ 39658 40076
+ 64 40077
+ 17 40078
+ 17 39684
+ 39688 40080
+ 39685 40081
+ 39683 40082
+ 39681 40083
+ 112 40084
= 40085 1
+ 17 40077
+ 64 40087
+ 112 40083
+ 39681 40089
= 40090 39700
= 40089 1
+ 17 40076
+ 39658 40093
+ 112 40082
+ 39683 40095
= 40096 39707
= 40095 1
+ 17 40075
+ 39660 40099
+ 112 40081
+ 39685 40101
= 40102 39714
= 40101 1
+ 39663 39725
+ 112 40080
+ 39688 40106
= 40107 39721
refl 40105
law 40109
subst 40108 39725 39665 39730 40110
+ 112 39721
+ 39688 113
= 40112 40113
spec 4446 39663 4447
spec 40114 39724 40115
subst 40104 40105 39666 40111 40116
refl 40100
law 40118
subst 40103 40099 39666 40117 40119
+ 112 39714
+ 39685 113
= 40121 40122
spec 4446 39660 4447
spec 40123 40075 40124
subst 40098 40100 39667 40120 40125
refl 40094
law 40127
subst 40097 40093 39667 40126 40128
+ 112 39707
+ 39683 113
= 40130 40131
spec 4446 39658 4447
spec 40132 40076 40133
subst 40092 40094 39668 40129 40134
refl 40088
law 40136
subst 40091 40087 39668 40135 40137
+ 112 39700
+ 39681 113
= 40139 40140
spec 4446 64 4447
spec 40141 40077 40142
subst 40086 40088 39669 40138 40143
= 39655 113
= 39654 1
+ 1 8194
+ 51 40147
* 40148 39724
* 5 127
+ 5 40150
+ 51 40151
* 40152 40080
= 40153 1
+ 39658 39844
+ 64 40155
+ 39724 40156
+ 39683 39846
+ 39681 40158
+ 40080 40159
= 40160 1
+ 39663 39659
+ 39660 40162
+ 39658 40163
+ 64 40164
+ 5 40165
+ 39688 39684
+ 39685 40167
+ 39683 40168
+ 39681 40169
+ 17 40170
= 40171 1
+ 5 40164
+ 64 40173
+ 17 40169
+ 39681 40175
= 40176 39700
= 40175 1
+ 5 40163
+ 39658 40179
+ 17 40168
+ 39683 40181
= 40182 39707
= 40181 1
+ 5 40162
+ 39660 40185
+ 17 40167
+ 39685 40187
= 40188 39714
+ 17 39721
+ 39688 25
= 40190 40191
spec 39285 39663 39286
spec 40192 39659 40193
refl 40186
law 40195
subst 40189 40185 40075 40194 40196
+ 17 39714
+ 39685 25
= 40198 40199
spec 39285 39660 39286
spec 40200 40162 40201
subst 40184 40186 40076 40197 40202
refl 40180
law 40204
subst 40183 40179 40076 40203 40205
+ 17 39707
+ 39683 25
= 40207 40208
spec 39285 39658 39286
spec 40209 40163 40210
subst 40178 40180 40077 40206 40211
refl 40174
law 40213
subst 40177 40173 40077 40212 40214
+ 17 39700
+ 39681 25
= 40216 40217
spec 39285 64 39286
spec 40218 40164 40219
subst 40172 40174 40078 40215 40220
+ 39659 40156
+ 5 40222
+ 39684 40159
+ 17 40224
= 40225 25
= 40224 1
+ 39659 40155
+ 64 40228
+ 39684 40158
+ 39681 40230
= 40231 39700
= 40230 1
+ 39659 39844
+ 39658 40234
+ 39684 39846
+ 39683 40236
= 40237 39707
= 40236 1
+ 39659 39663
+ 39660 40240
+ 39684 39688
+ 39685 40242
= 40243 39714
spec 39738 39663 39739
refl 40241
law 40246
subst 40244 40240 40162 40245 40247
+ 39684 39714
+ 39685 39736
= 40249 40250
+ 38896 8
+ 38896 1
+ 5 40253
= 40252 40254
all 40255
spec 34 39659 3952
spec 40256 39660 40257
spec 40251 39663 40258
subst 40239 40241 40163 40248 40259
refl 40235
law 40261
subst 40238 40234 40163 40260 40262
+ 39684 39707
+ 39683 39736
= 40264 40265
spec 40256 39658 40257
spec 40266 39844 40267
subst 40233 40235 40164 40263 40268
refl 40229
law 40270
subst 40232 40228 40164 40269 40271
+ 39684 39700
+ 39681 39736
= 40273 40274
spec 40256 64 40257
spec 40275 40155 40276
subst 40227 40229 40165 40272 40277
refl 40223
law 40279
subst 40226 40222 40165 40278 40280
+ 40080 1
+ 17 39736
= 40282 40283
spec 38973 39659 38974
spec 40284 40156 40285
subst 40161 40223 40166 40281 40286
subst 40161 40166 40078 40221 40287
* 51 39724
* 40147 39724
+ 40289 40290
* 51 40080
* 40151 40080
+ 40292 40293
= 40294 1
+ 39724 40290
+ 40080 40293
= 40297 40282
= 40293 1
+ 39658 39663
+ 40031 40300
+ 39683 39688
+ 40033 40302
= 40303 1
+ 39660 40300
+ 64 40305
+ 39685 40302
+ 39681 40307
= 40308 39700
+ 39685 39707
+ 39683 39714
= 40310 40311
+ 39775 1
+ 5 40313
= 39778 40314
all 40315
spec 34 39660 3952
spec 40316 39658 40317
spec 40312 39663 40318
refl 40306
law 40320
subst 40309 40305 40155 40319 40321
spec 40036 40300 40037
subst 40304 40306 40156 40322 40323
* 8194 39724
+ 40041 40325
* 5 40080
* 40150 40080
+ 40327 40328
= 40329 1
+ 40031 40325
+ 40033 40328
= 40332 40034
= 40328 1
* 8194 5
* 8194 39659
+ 40335 40336
* 40150 17
* 40150 39684
+ 40338 40339
= 40340 1
+ 39658 40336
+ 39683 40339
= 40343 39707
= 40339 1
* 112 39659
* 1 40346
* 127 39684
* 5 40348
= 40349 59
= 40348 1
* 348 112
* 39652 127
= 40353 32655
refl 40352
law 40355
subst 40354 348 39659 40052 40356
= 1 40353
* 39652 1
* 127 292
= 40359 40360
all 39542
spec 86 112 3952
spec 40362 17 40363
spec 40361 112 40364
subst 40358 40352 40346 40365 40356
subst 40351 40352 39900 40357 40366
subst 40351 39900 39662 39914 40367
refl 40347
law 40369
subst 40350 40346 39662 40368 40370
* 40150 1
* 5 39528
= 40372 40373
spec 85 112 39525
spec 40374 39659 40375
subst 40345 40347 39663 40371 40376
refl 40342
law 40378
subst 40344 40336 39663 40377 40379
+ 1 40339
= 40340 40381
= 40338 1
* 1 148
* 5 146
= 40385 59
spec 40050 5 40051
refl 40384
law 40388
subst 40386 148 39657 40387 40389
spec 40374 5 40375
subst 40383 40384 39658 40390 40391
refl 40337
law 40393
subst 40382 40335 39658 40392 40394
subst 40341 40342 40300 40380 40395
* 40150 25
+ 40338 40372
= 40397 40398
* 17 364
* 40400 8
* 40400 5
* 40400 1
+ 40402 40403
= 40401 40404
all 40405
spec 74 8194 3952
spec 40406 5 40407
spec 40399 39659 40408
subst 40334 40337 40300 40396 40409
refl 40331
law 40411
subst 40333 40325 40300 40410 40412
+ 1 40328
= 40329 40414
refl 40326
law 40416
subst 40415 40041 40031 40046 40417
subst 40330 40331 40301 40413 40418
* 40151 1
+ 59 40372
= 40420 40421
spec 79 8194 39147
spec 40422 39724 40423
subst 40299 40326 40301 40419 40424
subst 40299 40301 40156 40324 40425
refl 40296
law 40427
subst 40298 40290 40156 40426 40428
+ 1 40293
= 40294 40430
= 40292 1
* 51 39659
+ 8061 40433
* 51 39684
+ 8038 40435
= 40436 1
+ 5 40433
+ 17 40435
= 40439 25
spec 56 39659 3952
refl 40438
law 40442
subst 40440 40433 39659 40441 40443
+ 1 40435
= 40436 40445
spec 56 5 3952
refl 40434
law 40448
subst 40446 8061 5 40447 40449
subst 40437 40438 39724 40444 40450
* 51 25
+ 8038 55
= 40452 40453
spec 8064 5 8065
spec 40454 39659 40455
subst 40432 40434 39724 40451 40456
refl 40291
law 40458
subst 40431 40289 39724 40457 40459
subst 40295 40296 40157 40429 40460
* 40152 1
+ 55 40420
= 40462 40463
spec 8084 40147 8085
spec 40464 39724 40465
subst 40154 40291 40157 40461 40466
subst 40154 40157 40078 40288 40467
* 40148 445
* 40152 39653
= 40470 40462
refl 40469
law 40472
subst 40471 445 39724 40056 40473
* 1 39653
= 39654 40475
= 666 1
+ 40147 51
+ 40151 51
= 40479 1
+ 51 8194
+ 1 40481
+ 5 216
= 40483 4479
spec 34 1 3952
spec 33 51 40485
spec 40484 8194 40486
+ 8194 51
+ 1 40488
+ 40150 51
+ 5 40490
= 40491 8
+ 40150 1
+ 1 40150
= 40493 40494
spec 15 8194 3952
spec 40495 51 40496
refl 40489
law 40498
subst 40492 40488 40481 40497 40499
+ 40151 1
+ 5 40493
= 40501 40502
spec 22 8194 39016
spec 40503 51 40504
subst 40480 40489 40482 40500 40505
subst 40480 40482 40148 40487 40506
s 40147
= 1 40479
+ 40147 0
s 40510
+ 40151 0
s 40512
= 40513 193
add0 40147
law 40515
refl 40511
law 40517
subst 40514 40510 40147 40516 40518
addS 40147 0
law 40520
subst 40480 40511 40508 40519 40521
refl 40478
law 40523
subst 40509 40478 40508 40522 40524
= 666 193
= 568 1
* 4438 1
* 4507 5
= 40529 1
+ 55 292
+ 8061 39875
= 40532 1
+ 1 292
+ 5 39875
= 40535 8
spec 40050 1 40051
refl 40534
law 40538
subst 40536 292 8194 40537 40539
+ 1 39875
= 40532 40541
refl 40531
law 40543
subst 40542 55 1 39587 40544
subst 40533 40534 40147 40540 40545
* 4507 1
+ 55 39528
= 40547 40548
spec 8084 112 8085
spec 40549 1 40550
subst 40530 40531 40147 40546 40551
= 568 64
refl 227
law 40554
subst 40553 222 4438 4545 40555
subst 40527 40528 40147 40552 40556
refl 444
law 40558
subst 40526 227 40147 40557 40559
subst 40477 40508 40478 40525 40560
subst 40477 40478 40148 40507 40561
refl 446
law 40563
subst 40476 444 40148 40562 40564
subst 40146 40469 40149 40474 40565
subst 40146 40149 40078 40468 40566
refl 447
law 40568
subst 40145 446 40078 40567 40569
subst 39656 40079 39669 40144 40570
subst 39656 39669 451 40074 40571
gen 40572
gen 40573
gen 40574
gen 40575
mp 456 39651 40576
intro 40577
imp 423 38435
all 40579
imp 40580 89
all 40581
imp 40582 89
imp 204 40583
all 40584
spec 40584 1 3952
spec 92 1 3952
mp 92 40586 40587
intro 40588
imp 226 38435
all 40590
imp 40591 89
all 40592
imp 40593 89
imp 379 40594
imp 40584 40595
all 40596
imp 18540 434
all 40598
imp 40599 89
all 40600
imp 40601 89
imp 97 40602
ind 40584
* 6 112
s 40605
* 40606 1
* 242 0
s 40608
= 40607 40609
imp 40610 89
all 40611
imp 40612 89
imp 18540 40613
all 40614
spec 40600 0 3952
spec 181 1 3952
imp 97 186
imp 35179 40618
spec 5107 0 5109
spec 40619 1 40620
mp 18540 40621 3952
spec 97 1 3952
mp 97 40622 40623
mp 180 40617 40624
intro 40625
dne 40626
intro 40627
gen 40628
mp 40615 40616 40629
intro 40630
intro 40631
mp 40603 40604 40632
mp 379 5530 3952
mp 204 3952 40634
* 37173 17
s 40636
= 38445 40637
imp 40638 89
all 40639
imp 40640 89
imp 16733 40641
all 40642
imp 40643 89
all 40644
imp 40645 89
* 384 5
= 40647 38647
imp 40648 89
all 40649
imp 40650 89
imp 40651 89
all 40652
= 113 112
imp 40654 89
all 40655
imp 40656 89
* 514 5
= 40658 38658
imp 40659 89
all 40660
imp 40661 89
imp 40662 89
all 40663
imp 40664 89
imp 6477 40665
imp 38586 40666
imp 37171 40667
imp 37164 40668
imp 24854 37221
imp 283 40670
all 40671
* 685 5
s 38683
= 40673 40674
imp 40675 89
all 40676
imp 40677 89
imp 40678 89
all 40679
imp 40680 89
imp 379 40681
imp 37298 40682
imp 40672 40683
imp 37217 40684
all 40685
= 216 519
imp 40687 89
all 40688
imp 40689 89
= 59 690
imp 40691 89
all 40692
imp 40693 89
imp 363 40694
imp 283 40695
all 40696
* 734 5
* 34248 1
s 40699
= 40698 40700
imp 40701 89
all 40702
imp 40703 89
imp 40704 89
all 40705
imp 40706 89
imp 379 40707
imp 375 40708
imp 40697 40709
imp 40690 40710
all 40711
all 40712
spec 400 112 3952
spec 40713 17 40714
spec 40686 17 40715
spec 40669 5 40716
mp 359 40717 3952
mp 371 40718 3952
spec 92 17 3952
mp 40657 40719 40720
mp 756 40721 3952
* 38784 17
s 40723
= 38812 40724
imp 40725 89
all 40726
imp 40727 89
imp 16753 40728
all 40729
imp 40730 89
all 40731
imp 40732 89
* 32402 1
* 37458 17
s 40735
= 40734 40736
imp 40737 89
all 40738
imp 40739 89
imp 16959 40740
all 40741
imp 40742 89
all 40743
imp 40744 89
* 127 40724
+ 40746 17
* 38784 40747
s 40748
= 38812 40749
imp 40750 89
all 40751
imp 40752 89
imp 16753 40753
all 40754
* 17 38647
+ 40756 1
spec 40743 40757 3952
* 734 1
= 40759 5
imp 40760 89
all 40761
imp 40762 89
s 38888
* 38494 40764
* 112 40764
+ 40766 5
* 37173 40767
s 40768
= 1 40749
* 38784 1
s 40771
* 127 40772
+ 40773 1
* 38784 40774
s 40775
* 38786 40772
= 40776 40777
* 37458 1
s 40779
* 5 40780
+ 40781 1
* 37458 40782
s 40783
* 37458 5
s 40785
* 40786 40780
= 40784 40787
all 40788
spec 411 37173 3952
spec 40789 112 40790
spec 40778 5 40791
refl 40769
law 40793
subst 40770 40769 40765 40792 40794
* 38786 40724
= 38812 40796
imp 40797 89
all 40798
imp 40799 89
* 37458 364
s 40801
= 40759 40802
imp 40803 89
all 40804
imp 40805 89
* 40802 5
= 40759 40807
imp 40808 89
all 40809
imp 40810 89
imp 40806 40811
= 38738 17
imp 40813 89
all 40814
imp 40815 89
= 38738 69
imp 40817 89
all 40818
imp 40819 89
imp 40816 40820
all 40821
* 193 512
s 40823
spec 303 40824 3952
spec 40822 38494 40825
spec 40812 40764 40826
= 40734 40802
imp 40828 89
all 40829
imp 40830 89
imp 1667 40831
spec 40832 1 3952
spec 209 127 38384
spec 305 127 30283
mp 16753 40835 3952
mp 24611 40834 40836
mp 23540 40837 3952
mp 1395 40833 40838
mp 38816 40827 40839
mp 40800 3952 40840
intro 40841
* 37458 112
s 40843
* 40802 40844
= 40734 40845
imp 40846 89
all 40847
imp 40848 89
* 1264 690
s 40850
* 40851 1
= 40852 5
imp 40853 89
all 40854
imp 40855 89
* 40764 38494
= 1 40796
* 38786 1
* 1 38786
= 40859 40860
spec 66 38494 3952
spec 40861 40764 40862
refl 40765
law 40864
subst 40858 40765 40857 40863 40865
* 36361 1
= 40867 40724
imp 40868 89
all 40869
imp 40870 89
= 40852 40844
imp 40872 89
all 40873
imp 40874 89
* 40844 5
= 40852 40876
imp 40877 89
all 40878
imp 40879 89
imp 40875 40880
* 1725 739
s 40882
* 40883 1
= 40884 17
imp 40885 89
all 40886
imp 40887 89
= 40884 69
imp 40889 89
all 40890
imp 40891 89
imp 40888 40892
all 40893
spec 303 35383 3952
spec 40894 40764 40895
spec 40881 38494 40896
* 35383 17
= 40898 40764
spec 40869 17 3952
mp 40899 40900 3952
intro 40901
mp 40871 40897 40902
subst 40856 40857 40765 40866 40903
subst 40849 127 1 23546 40904
mp 40800 3952 40905
intro 40906
mp 23540 40842 40907
intro 40908
dne 40909
subst 40763 40765 40769 40795 40910
intro 40911
gen 40912
mp 40755 40758 40913
intro 40914
mp 40745 3952 40915
intro 40916
gen 40917
mp 40650 3952 40918
intro 40919
dne 40920
mp 40733 3952 40921
intro 40922
gen 40923
mp 40653 40722 40924
intro 40925
dne 40926
mp 40646 3952 40927
intro 40928
gen 40929
mp 40582 40635 40930
intro 40931
dne 40932
intro 40933
intro 40934
gen 40935
mp 40597 40633 40936
mp 40585 40589 40937
intro 40938
intro 40939
gen 40940
gen 40941
mp 443 40578 40942
intro 40943
s 148
* 17 40945
+ 40946 5
* 112 40947
s 40948
= 40949 1
* 17 17
* 5 40951
* 1 40952
* 1 17
+ 40954 39681
+ 40953 40955
+ 51 40956
s 348
* 40958 40945
= 1 40959
= 40959 1
+ 51 39681
+ 51 40954
* 40962 40963
+ 51 39659
+ 51 39657
* 40965 40966
= 40967 1
+ 40953 39681
+ 40963 40969
* 5 39662
+ 40971 39659
+ 40966 40972
= 40973 1
+ 40954 40969
+ 51 40975
+ 39657 40972
+ 51 40977
= 40978 216
+ 40971 1
+ 39657 40980
+ 39657 1
+ 40971 40982
= 40981 40983
+ 39682 8
+ 39682 1
+ 5 40986
= 40985 40987
all 40988
spec 34 40954 3952
spec 40989 40953 40990
spec 40984 39681 40991
refl 40976
law 40993
subst 40979 40975 40956 40992 40994
+ 40966 1
+ 51 40982
= 40996 40997
spec 4481 40954 4482
spec 40998 40969 40999
subst 40974 40976 40957 40995 41000
* 51 40963
* 39681 40963
+ 41002 41003
* 51 40966
* 39659 40966
+ 41005 41006
= 41007 1
+ 40963 41003
+ 40966 41006
= 41010 40996
= 41006 1
+ 39681 40953
+ 39659 1
+ 1 39659
= 41014 41015
spec 15 39681 3952
spec 41016 40953 41017
* 39681 40954
+ 39972 41019
* 39659 51
* 39659 39657
+ 41021 41022
= 41023 1
+ 39681 41019
+ 39659 41022
= 41026 41014
= 41022 1
* 1 40951
* 5 41029
* 5 39661
* 17 41031
= 41032 1
* 64 40951
spec 39981 40951 39982
* 59 40951
* 69 39661
* 1 39661
= 41037 41038
= 70 40954
spec 66 5 3952
spec 41040 1 41041
refl 41036
law 41043
subst 41039 59 64 41042 41044
= 1 41037
* 148 1
* 112 59
= 41047 41048
all 41049
spec 86 5 3952
spec 41050 1 41051
spec 84 40951 41052
subst 41046 41036 41030 41053 41044
subst 41033 41036 41034 41045 41054
subst 41033 41034 40953 41035 41055
* 17 40954
* 5 41057
* 112 39657
* 17 41059
= 41060 70
= 41059 1
* 40954 17
* 39657 1
* 5 292
= 41064 41065
spec 85 17 39525
spec 41066 17 41067
* 70 17
* 148 112
= 41070 8194
= 292 8194
spec 66 17 3952
spec 41072 1 41073
refl 41069
law 41075
subst 41071 70 40954 41074 41076
= 1 41070
spec 39911 1 39912
spec 41049 17 41079
subst 41078 41069 41057 41080 41076
subst 41062 41069 41063 41077 41081
subst 41062 41063 41029 41068 41082
refl 41058
law 41084
subst 41061 41057 41029 41083 41085
* 17 292
= 39999 41087
spec 41050 17 41051
spec 41088 40954 41089
subst 41028 41058 41030 41086 41090
subst 41028 41030 40953 41056 41091
refl 41025
law 41093
subst 41027 41019 40953 41092 41094
+ 1 41022
= 41023 41096
spec 53 39681 3952
refl 41020
law 41099
subst 41097 39972 39681 41098 41100
subst 41024 41025 41013 41095 41101
* 39659 216
+ 41021 39999
= 41103 41104
* 39684 8
* 39684 5
+ 41107 39905
= 41106 41108
all 41109
spec 74 39681 3952
spec 41110 51 41111
spec 41105 40954 41112
subst 41012 41020 41013 41102 41113
subst 41012 41013 40969 41018 41114
refl 41009
law 41116
subst 41011 41003 40969 41115 41117
+ 1 41006
= 41007 41119
= 41005 1
* 51 40954
+ 8037 41122
* 51 39657
+ 8037 41124
= 41125 1
+ 51 41122
+ 51 41124
= 41128 216
spec 56 40954 3952
refl 41127
law 41131
subst 41129 41122 40954 41130 41132
+ 1 41124
= 41125 41134
refl 41123
law 41136
subst 41135 8037 51 8052 41137
subst 41126 41127 40963 41133 41138
spec 8059 40954 8066
subst 41121 41123 40963 41139 41140
refl 41004
law 41142
subst 41120 41002 40963 41141 41143
subst 41008 41009 40970 41118 41144
* 40965 1
+ 55 39999
= 41146 41147
spec 8084 39681 8085
spec 41148 40963 41149
subst 40968 41004 40970 41145 41150
subst 40968 40970 40957 41001 41151
* 40962 402
* 40965 40945
= 41154 41146
= 40945 1
+ 40954 51
+ 1 39657
= 40982 41158
spec 15 40954 3952
spec 41159 51 41160
s 40954
+ 39657 51
= 1 41163
= 41163 1
+ 40954 0
s 41166
+ 39657 0
s 41168
= 41169 193
add0 40954
law 41171
refl 41167
law 41173
subst 41170 41166 40954 41172 41174
addS 40954 0
law 41176
subst 41165 41167 41162 41175 41177
refl 41157
law 41179
subst 41164 41157 41162 41178 41180
= 40945 193
refl 402
law 41183
subst 41182 70 40954 41074 41184
subst 41156 41162 41157 41181 41185
subst 41156 41157 40963 41161 41186
refl 41153
law 41188
subst 41155 402 40963 41187 41189
* 1 40945
= 40959 41191
= 40958 1
+ 39681 51
spec 41016 51 41017
s 39681
+ 39659 51
= 1 41197
= 41197 1
+ 39681 0
s 41200
+ 39659 0
s 41202
= 41203 193
add0 39681
law 41205
refl 41201
law 41207
subst 41204 41200 39681 41206 41208
addS 39681 0
law 41210
subst 41199 41201 41196 41209 41211
refl 41194
law 41213
subst 41198 41194 41196 41212 41214
= 40958 193
spec 41072 5 41073
refl 407
law 41218
subst 41216 69 39681 41217 41219
subst 41193 41196 41194 41215 41220
subst 41193 41194 40962 41195 41221
refl 408
law 41223
subst 41192 407 40962 41222 41224
subst 40961 41153 40964 41190 41225
subst 40961 40964 40957 41152 41226
subst 40960 408 40957 41227 41224
+ 40956 51
+ 39657 39659
+ 40971 41230
+ 41231 51
= 41232 1
+ 51 40955
+ 40953 41234
+ 40971 216
+ 51 40980
= 41236 41237
* 17 39687
+ 41239 8
+ 41239 1
+ 5 41241
= 41240 41242
all 41243
spec 34 40953 3952
spec 41244 51 41245
spec 41238 40955 41246
+ 40955 51
+ 40953 41248
+ 41230 51
+ 40971 41250
= 41251 40980
= 41250 1
+ 40954 40962
+ 39657 216
= 41255 40997
spec 40989 51 40990
spec 41256 39681 41257
+ 40954 41194
+ 39657 41197
= 41260 40982
refl 41259
law 41262
subst 41261 41194 40962 41195 41263
+ 41230 1
+ 39657 41014
= 41265 41266
+ 39682 5
+ 41268 1
= 41269 40985
all 41270
spec 23 40954 3952
spec 41271 39681 41272
spec 41267 51 41273
subst 41253 41259 41254 41264 41274
subst 41253 41254 41234 41258 41275
refl 41249
law 41277
subst 41252 41248 41234 41276 41278
+ 41231 1
+ 40971 41265
= 41280 41281
+ 41239 5
+ 41283 1
= 41284 41240
all 41285
spec 23 40953 3952
spec 41286 40955 41287
spec 41282 51 41288
subst 41233 41249 41235 41279 41289
subst 41233 41235 40957 41247 41290
s 40956
= 1 41232
+ 40956 0
s 41294
+ 41231 0
s 41296
= 41297 193
add0 40956
law 41299
refl 41295
law 41301
subst 41298 41294 40956 41300 41302
addS 40956 0
law 41304
subst 41233 41295 41292 41303 41305
refl 41229
law 41307
subst 41293 41229 41292 41306 41308
= 40949 193
= 40948 1
* 1 39681
+ 41312 5
+ 1 41313
* 17 41314
* 5 39659
+ 41316 17
+ 5 41317
* 112 41318
= 41319 1
* 17 41313
+ 70 41321
* 112 41317
+ 148 41323
= 41324 1
+ 40954 41321
+ 39657 41323
= 41327 40982
= 41323 1
* 17 41312
+ 41330 69
* 112 41316
+ 41332 348
= 41333 1
+ 40953 69
+ 40971 348
= 41336 40980
refl 41335
law 41338
subst 41337 69 39681 41217 41339
+ 1 348
= 41333 41341
= 41332 1
* 17 39681
* 1 41344
* 5 40346
= 41346 59
= 40346 1
* 39681 17
spec 41088 17 41089
* 69 17
= 40352 8194
refl 41351
law 41353
subst 41352 69 39681 41217 41354
= 1 40352
* 348 1
* 112 70
= 41357 41358
spec 39911 5 39912
spec 41359 17 41360
subst 41356 41351 41344 41361 41354
subst 41348 41351 41349 41355 41362
subst 41348 41349 40952 41350 41363
refl 41345
law 41365
subst 41347 41344 40952 41364 41366
* 40954 39681
spec 41066 39681 41067
* 70 39681
* 148 39659
= 41371 39660
refl 41370
law 41373
subst 41372 70 40954 41074 41374
= 1 41371
spec 41049 39681 41079
subst 41376 41370 41330 41377 41374
subst 41343 41370 41368 41375 41378
subst 41343 41368 41345 41369 41379
subst 41343 41345 40953 41367 41380
refl 41331
law 41382
subst 41342 41330 40953 41381 41383
subst 41334 41335 40969 41340 41384
+ 41316 1
* 112 41386
+ 41332 292
= 41387 41388
spec 39878 41312 39879
spec 41389 5 41390
subst 41329 41331 40969 41385 41391
refl 41326
law 41393
subst 41328 41321 40969 41392 41394
+ 1 41323
= 41324 41396
refl 41322
law 41398
subst 41397 70 40954 41074 41399
subst 41325 41326 40975 41395 41400
spec 39878 1 39879
spec 39083 41313 41402
subst 41320 41322 40975 41401 41403
subst 41320 40975 40956 40992 41404
= 40948 292
= 40947 1
+ 41313 1
+ 41317 5
= 41409 1
+ 41312 13
+ 41316 8
+ 5 41386
= 41412 41413
* 17 39684
+ 41415 8
+ 41415 1
+ 5 41417
= 41416 41418
all 41419
spec 34 41312 3952
spec 41420 1 41421
spec 41414 5 41422
+ 41312 8
+ 41316 18
= 41425 41386
refl 41424
law 41427
subst 41426 8 13 39243 41428
+ 41317 1
+ 41316 25
= 41430 41431
+ 41415 5
+ 41433 1
= 41434 41416
all 41435
spec 23 41312 3952
spec 41436 5 41437
spec 41432 1 41438
subst 41410 41424 41411 41429 41439
subst 41410 41411 41314 41423 41440
= 40947 13
= 40946 1
* 5 40963
* 17 40966
= 41445 1
+ 5 41312
spec 4030 41312 4031
* 5 40954
+ 39067 41449
* 17 39657
+ 39070 41451
= 41452 1
+ 5 41449
+ 17 41451
= 41455 25
= 41451 1
* 64 17
spec 39981 17 39982
* 59 17
* 69 112
= 41461 8194
refl 41460
law 41463
subst 41462 59 64 41042 41464
= 1 41461
spec 84 17 41052
subst 41466 41460 41449 41467 41464
subst 41457 41460 41458 41465 41468
subst 41457 41458 41312 41459 41469
refl 41454
law 41471
subst 41456 41449 41312 41470 41472
+ 1 41451
= 41452 41474
refl 41450
law 41476
subst 41475 39067 5 39093 41477
subst 41453 41454 41447 41473 41478
spec 39100 40954 39101
subst 41446 41450 41447 41479 41480
subst 41446 41447 41313 41448 41481
= 40946 70
refl 403
law 41484
subst 41483 402 40963 41187 41485
subst 41443 41444 41313 41482 41486
refl 404
law 41488
subst 41442 403 41313 41487 41489
subst 41407 41408 41314 41441 41490
refl 405
law 41492
subst 41406 404 41314 41491 41493
subst 41311 41315 40956 41405 41494
refl 406
law 41496
subst 41310 405 40956 41495 41497
subst 40950 41292 41229 41309 41498
subst 40950 41229 40957 41291 41499
subst 40950 40957 408 41228 41500
gen 41501
gen 41502
gen 41503
mp 412 40944 41504
intro 41505
* 34186 5
* 35383 1
s 41508
= 41507 41509
imp 41510 89
all 41511
imp 41512 89
imp 41513 89
all 41514
imp 41515 89
= 58 364
imp 41517 89
all 41518
spec 37170 193 3952
mp 220 41520 17549
spec 20404 112 20405
+ 193 5
= 41523 17
spec 421 5 3952
+ 6 17
= 41526 1
+ 51 13
+ 168 5
= 1 41529
= 41529 1
+ 4556 5
= 41532 1
+ 51 18
= 41534 216
refl 4479
law 41536
subst 41535 8 13 39243 41537
+ 4556 1
+ 51 25
= 41539 41540
spec 4481 5 4482
spec 41541 1 41542
subst 41533 4479 41528 41538 41543
= 41529 13
refl 7
law 41546
subst 41545 6 4027 4052 41547
subst 41531 4478 41528 41544 41548
subst 41530 7 41528 41549 41547
+ 216 5
spec 4481 1 4482
spec 4480 5 41552
= 41526 42
spec 15 1 3952
spec 14 51 41555
= 1 4029
= 4029 1
s 4097
= 4037 193
add0 1
law 41561
refl 41559
law 41563
subst 41560 4097 1 41562 41564
addS 1 0
law 41566
subst 41558 41559 193 41565 41567
refl 31644
law 41569
subst 41557 31644 193 41568 41570
subst 7561 31644 216 41556 41571
refl 41523
law 41573
subst 41554 193 216 41572 41574
subst 41527 41551 41528 41553 41575
subst 41527 41528 7 41550 41576
subst 41527 7 17 3952 41577
mp 41524 41525 41578
intro 41579
mp 423 41522 41580
mp 5690 41581 3952
mp 6477 41521 41582
* 37319 5
s 40867
= 41584 41585
imp 41586 89
all 41587
imp 41588 89
imp 41589 89
all 41590
imp 41591 89
* 34186 1
* 34185 34185
* 34185 41594
s 41595
= 41593 41596
imp 41597 89
all 41598
= 216 34185
imp 41600 89
all 41601
imp 41602 89
spec 346 380 3952
= 216 568
imp 41605 89
all 41606
imp 41607 89
imp 283 41608
imp 38594 41609
spec 290 168 3952
spec 41610 364 41611
mp 38590 41612 38625
mp 37217 41613 3952
mp 41603 41604 41614
* 563 690
s 41616
* 41617 5
s 40852
= 41618 41619
imp 41620 89
all 41621
imp 41622 89
imp 41623 89
all 41624
imp 41625 89
* 561 17
* 561 37318
* 41627 41628
+ 41629 5
* 37319 41630
= 41631 41585
imp 41632 89
all 41633
imp 41634 89
* 222 5
* 222 34185
* 41636 41637
+ 41638 1
spec 41624 41639 3952
* 34186 41639
* 35383 41638
s 41642
= 41641 41643
spec 41633 41638 3952
= 41631 1
* 34186 41638
+ 41647 41593
* 37319 41629
+ 41649 41584
= 41650 1
+ 41647 41596
* 37318 37318
* 37318 41653
s 41654
+ 41649 41655
= 41656 1
* 513 41638
s 41658
+ 41647 41659
* 35664 41629
s 41661
+ 41649 41662
= 41663 1
+ 34186 513
* 41665 41638
s 41666
+ 37319 35664
* 41668 41629
s 41669
* 1 41629
s 41671
= 41670 41672
= 1 36361
= 36361 1
* 4070 512
s 41676
* 4289 519
s 41678
= 41679 1
+ 34185 513
s 41681
= 1 41668
+ 37319 1
+ 37318 1
s 41685
= 41684 41686
spec 11 34185 3952
spec 41687 513 41688
refl 41665
law 41690
subst 41683 41665 41682 41689 41691
= 41679 193
* 4289 1
+ 571 227
= 41694 41695
* 36201 1
+ 37889 59
= 41697 41698
all 41699
spec 80 222 3952
spec 41700 168 41701
spec 41696 512 41702
refl 41677
law 41704
subst 41693 41676 41681 41703 41705
subst 41680 41682 41665 41692 41706
s 31028
= 36361 41708
= 1 4289
addS 222 17
law 41711
subst 41710 4070 3968 41712 4610
= 1 4391
subst 41714 3967 127 3952 4547
subst 19615 127 3967 41715 20003
subst 12897 3968 4070 41713 41716
refl 35383
law 41718
subst 41709 561 4070 41717 41719
subst 41675 41677 41665 41707 41720
subst 41674 35383 41665 41721 41719
refl 41667
law 41723
subst 41673 41665 35383 41722 41724
+ 41647 41658
s 41726
+ 41649 41661
s 41728
= 41729 193
= 1 41669
* 41668 1
* 37319 1
* 35664 1
+ 41733 41734
= 41732 41735
+ 41617 5
* 41737 1
* 41617 1
+ 41739 59
= 41738 41740
all 41741
spec 80 34186 3952
spec 41742 513 41743
spec 41736 41638 41744
refl 41666
law 41746
subst 41731 41666 41726 41745 41747
refl 41727
law 41749
subst 41730 41726 41666 41748 41750
addS 41647 41658
law 41752
subst 41664 41727 41667 41751 41753
subst 41664 41667 41643 41725 41754
+ 41649 193
= 41656 41756
= 1 41661
= 41661 1
* 168 41636
* 512 41637
* 41760 41761
* 519 41628
* 1 41763
= 41764 41654
* 222 41627
= 1 41766
= 41766 1
* 168 5
* 222 41769
* 222 17
* 561 41771
= 41772 571
refl 41770
law 41774
subst 41773 41769 512 3952 41775
+ 41316 39657
+ 39681 41777
+ 5 41778
= 1 41772
= 41772 1
+ 5 39681
* 4438 41782
* 4507 39664
= 41784 1
+ 41782 41777
+ 39664 1
+ 17 41014
= 41787 41788
spec 38973 39681 38974
spec 41789 41777 41790
* 51 41782
* 112 41782
+ 41792 41793
* 51 39664
* 127 39664
+ 41795 41796
= 41797 1
+ 41782 41793
+ 39664 41796
= 41800 41787
= 41796 1
+ 39657 41316
+ 1 39682
= 40986 41804
spec 15 39657 3952
spec 41805 41316 41806
* 112 39681
+ 148 41808
* 127 39659
+ 146 41810
= 41811 1
+ 39657 41808
+ 39682 41810
= 41814 40986
= 41810 1
* 5 348
* 17 39652
= 41818 70
refl 41817
law 41820
subst 41819 348 39659 40052 41821
* 39657 17
* 39682 1
* 17 39528
= 41824 41825
spec 41050 112 41051
spec 41826 17 41827
* 148 17
* 146 112
= 41830 8194
refl 41829
law 41832
subst 41831 148 39657 40387 41833
= 1 41830
* 146 1
* 127 70
= 41836 41837
spec 40362 5 40363
spec 41838 17 41839
subst 41835 41829 41808 41840 41833
subst 41816 41829 41823 41834 41841
subst 41816 41823 41817 41828 41842
subst 41816 41817 41316 41822 41843
refl 41813
law 41845
subst 41815 41808 41316 41844 41846
+ 1 41810
= 41811 41848
refl 41809
law 41850
subst 41849 148 39657 40387 41851
subst 41812 41813 41803 41847 41852
* 127 25
+ 146 39528
= 41854 41855
* 364 8
+ 39530 39222
= 41857 41858
all 41859
spec 74 112 3952
spec 41860 5 41861
spec 41856 39681 41862
subst 41802 41809 41803 41853 41863
subst 41802 41803 41777 41807 41864
refl 41799
law 41866
subst 41801 41793 41777 41865 41867
+ 1 41796
= 41797 41869
= 41795 1
* 51 39681
+ 8061 41872
+ 8038 40433
= 41874 1
+ 5 41872
+ 17 40433
= 41877 25
spec 56 39681 3952
refl 41876
law 41880
subst 41878 41872 39681 41879 41881
+ 1 40433
= 41874 41883
refl 41873
law 41885
subst 41884 8061 5 40447 41886
subst 41875 41876 41782 41882 41887
spec 40454 39681 40455
subst 41871 41873 41782 41888 41889
refl 41794
law 41891
subst 41870 41792 41782 41890 41892
subst 41798 41799 41786 41868 41893
spec 40549 41782 40550
subst 41785 41794 41786 41894 41895
subst 41785 41786 41779 41791 41896
* 4438 41769
* 4507 41771
= 41899 40547
= 41771 1
* 4556 5
* 4438 17
= 41903 1
+ 8061 69
+ 8038 348
= 41906 1
+ 5 69
+ 17 348
= 41909 25
refl 41908
law 41911
subst 41910 69 39681 41217 41912
= 41906 41341
refl 41905
law 41915
subst 41914 8061 5 40447 41916
subst 41907 41908 41782 41913 41917
= 40528 40531
spec 8084 17 8085
spec 41919 5 41920
subst 41904 41905 41782 41918 41921
= 41771 40954
refl 41769
law 41924
subst 41923 168 4556 4603 41925
subst 41901 41902 41782 41922 41926
refl 41898
law 41928
subst 41900 41769 41782 41927 41929
* 1 41771
= 41772 41931
subst 41932 222 4438 4545 41775
subst 41781 41898 41783 41930 41933
subst 41781 41783 41779 41897 41934
subst 41780 41770 41779 41935 41775
+ 5 39657
* 4556 41937
+ 17 39682
* 4438 41939
= 41940 1
+ 39681 41316
+ 41937 41942
+ 39659 41415
+ 41939 41944
= 41945 1
+ 39657 41942
+ 5 41947
+ 39682 41944
+ 17 41949
= 41950 25
= 41949 1
+ 39681 41803
+ 39682 41415
+ 39659 41954
= 41955 41014
refl 41953
law 41957
subst 41956 41803 41777 41807 41958
+ 39682 41014
+ 39659 40986
= 41960 41961
+ 39791 8
+ 39791 1
+ 5 41964
= 41963 41965
all 41966
spec 34 39657 3952
spec 41967 39681 41968
spec 41962 41316 41969
subst 41952 41953 41778 41959 41970
refl 41948
law 41972
subst 41951 41947 41778 41971 41973
+ 41939 1
+ 17 40986
= 41975 41976
spec 38973 39657 38974
spec 41977 41942 41978
subst 41946 41948 41779 41974 41979
* 51 41937
* 17 41937
+ 41981 41982
* 51 41939
* 112 41939
+ 41984 41985
= 41986 1
+ 41937 41982
+ 41939 41985
= 41989 41975
= 41985 1
+ 69 41451
* 112 39682
+ 348 41993
= 41994 1
+ 39681 41451
+ 39659 41993
= 41997 41014
= 41993 1
* 39681 112
spec 41088 112 41089
* 348 127
= 42002 32655
refl 41461
law 42004
subst 42003 69 39681 41217 42005
= 1 42002
spec 41359 112 41360
subst 42007 41461 41451 42008 42005
subst 41999 41461 42000 42006 42009
subst 41999 42000 41316 42001 42010
refl 41996
law 42012
subst 41998 41451 41316 42011 42013
+ 1 41993
= 41994 42015
refl 41992
law 42017
subst 42016 69 39681 41217 42018
subst 41995 41996 41942 42014 42019
* 112 25
+ 348 292
= 42021 42022
spec 39878 5 39879
spec 42023 39657 42024
subst 41991 41992 41942 42020 42025
refl 41988
law 42027
subst 41990 41982 41942 42026 42028
+ 1 41985
= 41986 42030
= 41984 1
+ 8061 41124
* 51 39682
+ 8038 42034
= 42035 1
+ 5 41124
+ 17 42034
= 42038 25
spec 56 39657 3952
refl 42037
law 42041
subst 42039 41124 39657 42040 42042
+ 1 42034
= 42035 42044
refl 42033
law 42046
subst 42045 8061 5 40447 42047
subst 42036 42037 41937 42043 42048
spec 40454 39657 40455
subst 42032 42033 41937 42049 42050
refl 41983
law 42052
subst 42031 41981 41937 42051 42053
subst 41987 41988 41943 42029 42054
spec 41919 41937 41920
subst 41941 41983 41943 42055 42056
subst 41941 41943 41779 41980 42057
* 4556 41636
* 4438 41627
= 42060 40528
= 41627 1
* 4438 5
* 4507 17
= 42064 1
+ 8061 148
+ 8038 146
= 42067 1
+ 5 148
+ 17 146
= 42070 25
refl 42069
law 42072
subst 42071 148 39657 40387 42073
+ 1 146
= 42067 42075
refl 42066
law 42077
subst 42076 8061 5 40447 42078
subst 42068 42069 41937 42074 42079
spec 40549 5 40550
subst 42065 42066 41937 42080 42081
= 41627 40954
refl 41636
law 42084
subst 42083 222 4438 4545 42085
subst 42062 42063 41937 42082 42086
refl 42059
law 42088
subst 42061 41636 41937 42087 42089
* 1 41627
= 41766 42091
refl 41760
law 42093
subst 42092 168 4556 4603 42094
subst 41768 42059 41938 42090 42095
subst 41768 41938 41779 42058 42096
subst 41768 41779 41770 41936 42097
subst 41768 41770 34185 41776 42098
subst 41767 41760 34185 42099 42094
* 37318 1
= 42101 41654
= 1 41763
= 41763 1
* 512 222
* 42105 34185
* 519 561
* 42107 37318
* 1 37318
= 42108 42109
* 519 1
= 42111 31028
spec 66 512 3952
spec 42112 222 42113
refl 42106
law 42115
subst 42110 42105 34185 42114 42116
= 1 42108
* 42107 1
* 519 571
= 42119 42120
* 690 5
* 42122 1
* 690 59
= 42123 42124
all 42125
spec 86 512 3952
spec 42126 222 42127
spec 42121 34185 42128
subst 42118 42106 41761 42129 42116
subst 42104 42106 41594 42117 42130
refl 41761
law 42132
subst 42103 41761 41594 42131 42133
refl 41595
law 42135
subst 42102 41594 41761 42134 42136
subst 41765 34185 41760 42100 42137
* 41627 1
* 35664 42139
* 41766 42111
= 42140 42141
* 36306 59
* 690 1
* 568 42144
= 42143 42145
all 42146
* 37886 59
* 36590 70
= 42148 42149
all 42150
all 42151
spec 354 168 3952
spec 42152 512 42153
spec 42147 41636 42154
spec 42142 41637 42155
subst 41759 41762 41595 42138 42156
refl 41658
law 42158
subst 41758 41658 41595 42157 42159
refl 41652
law 42161
subst 41757 41595 41658 42160 42162
subst 41657 41660 41643 41755 42163
+ 41649 1
= 41650 42165
refl 41648
law 42167
subst 42166 41593 41596 3952 42168
subst 41651 41652 41643 42164 42169
+ 41629 1
* 37319 42171
+ 41649 41733
= 42172 42173
* 41617 8
+ 41618 41739
= 42175 42176
all 42177
spec 74 34186 3952
spec 42178 41638 42179
spec 42174 1 42180
subst 41646 41648 41643 42170 42181
mp 41644 41645 42182
intro 42183
mp 41635 41640 42184
intro 42185
mp 41626 3952 42186
intro 42187
gen 42188
mp 41599 41615 42189
intro 42190
dne 42191
mp 41592 3952 42192
intro 42193
gen 42194
mp 41519 41583 42195
intro 42196
dne 42197
mp 41516 3952 42198
intro 42199
gen 42200
mp 378 3952 42201
intro 42202
dne 42203
intro 42204
intro 42205
intro 42206
intro 42207
gen 42208
gen 42209
gen 42210
gen 42211
mp 401 41506 42212
intro 42213
* 39652 69
= 42215 1
* 112 83
* 112 69
* 127 42218
= 42219 1
* 112 39980
* 146 148
= 1 42222
spec 41838 70 41839
refl 350
law 42225
subst 42223 350 42221 42224 42226
= 42219 39528
= 42218 1
* 17 148
= 1 42230
= 42230 1
= 42230 70
refl 39980
law 42234
subst 42233 70 40954 41074 42235
subst 42232 41449 41312 41470 42236
subst 42231 39980 41312 42237 42235
* 17 64
= 41808 1
* 1 69
= 41817 59
refl 42241
law 42243
subst 42242 69 39681 41217 42244
* 40954 5
spec 41066 5 41067
* 70 5
= 41829 40954
refl 42248
law 42250
subst 42249 70 40954 41074 42251
= 1 41829
spec 41049 5 41079
subst 42253 42248 42239 42254 42251
subst 42240 42248 42246 42252 42255
subst 42240 42246 42241 42247 42256
subst 42240 42241 41312 42245 42257
= 42218 292
refl 83
law 42260
subst 42259 59 64 41042 42261
subst 42229 42239 41312 42258 42262
subst 42229 41312 39980 42238 42263
refl 42217
law 42265
subst 42228 83 39980 42264 42266
subst 42220 42221 350 42227 42267
spec 40361 59 40364
subst 42216 42217 350 42268 42269
gen 42270
gen 42271
gen 42272
gen 42273
mp 355 42214 42274
intro 42275
spec 337 1 3952
mp 283 42277 3952
* 168 1
* 17 40951
s 42280
= 42279 42281
imp 42282 89
all 42283
imp 42284 89
s 59
* 6 42286
= 42287 341
spec 42283 42286 3952
s 64
* 193 42290
* 1 1
* 1 42292
s 42293
= 42291 42294
subst 4793 5 193 3952 4814
s 6
* 6 5
s 42298
* 42297 42299
= 42300 1
+ 42292 42293
+ 42292 42302
+ 42292 42303
+ 1 42304
+ 1 42305
+ 1 42306
+ 51 42307
+ 51 42308
* 193 193
* 193 42310
s 42311
* 6 6
* 6 42313
s 42314
= 1 42315
= 42315 1
+ 42308 51
+ 339 340
+ 339 42319
+ 339 42320
+ 5 42321
+ 5 42322
+ 5 42323
+ 51 42324
+ 42325 51
= 42326 1
+ 42307 51
+ 51 42328
+ 42324 51
+ 51 42330
= 42331 216
= 42330 1
+ 51 42306
+ 1 42334
spec 40484 42306 40486
+ 42306 51
+ 1 42337
+ 42323 51
+ 5 42339
= 42340 8
= 42339 1
+ 51 42305
+ 1 42343
spec 40484 42305 40486
+ 42305 51
+ 1 42346
+ 42322 51
+ 5 42348
= 42349 8
= 42348 1
+ 51 42304
+ 1 42352
spec 40484 42304 40486
+ 42304 51
+ 1 42355
+ 42321 51
+ 5 42357
= 42358 8
= 42357 1
+ 51 42303
+ 42292 42361
+ 339 216
+ 339 1
+ 51 42364
= 42363 42365
+ 40951 8
+ 40951 1
+ 5 42368
= 42367 42369
all 42370
spec 34 42292 3952
spec 42371 51 42372
spec 42366 42303 42373
+ 42303 51
+ 42292 42375
+ 42320 51
+ 339 42377
= 42378 42364
= 42377 1
+ 51 42302
+ 42292 42381
spec 42366 42302 42373
+ 42302 51
+ 42292 42384
+ 42319 51
+ 339 42386
= 42387 42364
= 42386 1
+ 51 42293
+ 42292 42390
spec 42366 42293 42373
+ 42293 51
+ 42292 42393
+ 340 51
+ 339 42395
= 42396 42364
+ 340 1
+ 1 340
= 42398 42399
spec 15 42293 3952
spec 42400 51 42401
refl 42394
law 42403
subst 42397 42393 42390 42402 42404
+ 42319 1
+ 339 42398
= 42406 42407
+ 40951 5
+ 42409 1
= 42410 42367
all 42411
spec 23 42292 3952
spec 42412 42293 42413
spec 42408 51 42414
subst 42389 42394 42391 42405 42415
subst 42389 42391 42381 42392 42416
refl 42385
law 42418
subst 42388 42384 42381 42417 42419
+ 42320 1
+ 339 42406
= 42421 42422
spec 42412 42302 42413
spec 42423 51 42424
subst 42380 42385 42382 42420 42425
subst 42380 42382 42361 42383 42426
refl 42376
law 42428
subst 42379 42375 42361 42427 42429
+ 42321 1
+ 339 42421
= 42431 42432
spec 42412 42303 42413
spec 42433 51 42434
subst 42360 42376 42362 42430 42435
subst 42360 42362 42352 42374 42436
refl 42356
law 42438
subst 42359 42355 42352 42437 42439
+ 42322 1
+ 5 42431
= 42441 42442
spec 22 42304 39016
spec 42443 51 42444
subst 42351 42356 42353 42440 42445
subst 42351 42353 42343 42354 42446
refl 42347
law 42448
subst 42350 42346 42343 42447 42449
+ 42323 1
+ 5 42441
= 42451 42452
spec 22 42305 39016
spec 42453 51 42454
subst 42342 42347 42344 42450 42455
subst 42342 42344 42334 42345 42456
refl 42338
law 42458
subst 42341 42337 42334 42457 42459
+ 42324 1
+ 5 42451
= 42461 42462
spec 22 42306 39016
spec 42463 51 42464
subst 42333 42338 42335 42460 42465
subst 42333 42335 42308 42336 42466
refl 42329
law 42468
subst 42332 42328 42308 42467 42469
+ 42325 1
+ 51 42461
= 42471 42472
spec 4481 42307 4482
spec 42473 51 42474
subst 42327 42329 42309 42470 42475
s 42308
= 1 42326
+ 42308 0
s 42479
+ 42325 0
s 42481
= 42482 193
add0 42308
law 42484
refl 42480
law 42486
subst 42483 42479 42308 42485 42487
addS 42308 0
law 42489
subst 42327 42480 42477 42488 42490
refl 42318
law 42492
subst 42478 42318 42477 42491 42493
= 42315 193
= 42314 1
+ 1 42292
+ 1 42497
+ 51 42498
* 216 42499
+ 5 339
+ 5 42501
+ 51 42502
* 4027 42503
= 42504 1
+ 1 42303
+ 42499 42506
+ 5 42320
+ 42503 42508
= 42509 1
+ 42498 42506
+ 51 42511
+ 42502 42508
+ 51 42513
= 42514 216
= 42513 1
+ 42497 42506
+ 1 42517
+ 42501 42508
+ 5 42519
= 42520 8
= 42519 1
+ 42292 42506
+ 1 42523
+ 339 42508
+ 5 42525
= 42526 8
+ 339 8
+ 5 42364
= 42528 42529
spec 42371 1 42372
spec 42530 42303 42531
refl 42524
law 42533
subst 42527 42523 42305 42532 42534
+ 42501 1
= 42536 42529
spec 22 42292 39016
spec 42537 42506 42538
subst 42522 42524 42306 42535 42539
refl 42518
law 42541
subst 42521 42517 42306 42540 42542
+ 42502 1
+ 5 42536
= 42544 42545
spec 22 42497 39016
spec 42546 42506 42547
subst 42516 42518 42307 42543 42548
refl 42512
law 42550
subst 42515 42511 42307 42549 42551
+ 42503 1
+ 51 42544
= 42553 42554
spec 4481 42498 4482
spec 42555 42506 42556
subst 42510 42512 42308 42552 42557
* 51 42499
* 1 42499
+ 42559 42560
* 51 42503
* 5 42503
+ 42562 42563
= 42564 1
+ 42499 42560
+ 42503 42563
= 42567 42553
= 42563 1
* 1 42498
+ 52 42570
* 5 42502
+ 39067 42572
= 42573 1
+ 1 42570
+ 5 42572
= 42576 8
= 42572 1
* 1 42497
+ 42292 42579
* 5 42501
+ 339 42581
= 42582 42364
* 5 8
+ 339 59
= 42584 42585
spec 73 1 39121
spec 42586 42292 42587
refl 42580
law 42589
subst 42583 42579 42302 42588 42590
spec 42586 42497 42587
subst 42578 42580 42303 42591 42592
refl 42575
law 42594
subst 42577 42570 42303 42593 42595
+ 1 42572
= 42573 42597
refl 42571
law 42599
subst 42598 52 1 39129 42600
subst 42574 42575 42506 42596 42601
spec 39136 42498 39137
subst 42569 42571 42506 42602 42603
refl 42566
law 42605
subst 42568 42560 42506 42604 42606
+ 1 42563
= 42564 42608
= 42562 1
* 51 42498
+ 8037 42611
* 51 42502
+ 8037 42613
= 42614 1
+ 51 42611
+ 51 42613
= 42617 216
= 42613 1
* 51 42497
+ 55 42620
* 51 42501
+ 8061 42622
= 42623 1
+ 1 42620
+ 5 42622
= 42626 8
= 42622 1
* 51 42292
+ 55 42629
* 51 339
+ 8061 42631
= 42632 1
+ 1 42629
+ 5 42631
= 42635 8
spec 56 42292 3952
refl 42634
law 42638
subst 42636 42629 42292 42637 42639
+ 1 42631
= 42632 42641
refl 42630
law 42643
subst 42642 55 1 39587 42644
subst 42633 42634 42497 42640 42645
spec 8064 1 8065
spec 8063 42292 42647
subst 42628 42630 42497 42646 42648
refl 42625
law 42650
subst 42627 42620 42497 42649 42651
+ 1 42622
= 42623 42653
refl 42621
law 42655
subst 42654 55 1 39587 42656
subst 42624 42625 42498 42652 42657
spec 8063 42497 42647
subst 42619 42621 42498 42658 42659
refl 42616
law 42661
subst 42618 42611 42498 42660 42662
+ 1 42613
= 42614 42664
refl 42612
law 42666
subst 42665 8037 51 8052 42667
subst 42615 42616 42499 42663 42668
spec 8059 42498 8066
subst 42610 42612 42499 42669 42670
refl 42561
law 42672
subst 42609 42559 42499 42671 42673
subst 42565 42566 42507 42607 42674
spec 8084 1 8085
spec 8083 42499 42676
subst 42505 42561 42507 42675 42677
subst 42505 42507 42308 42558 42678
* 216 42310
* 4027 42313
= 42681 8081
= 42313 1
* 216 216
* 4027 4027
= 42685 1
+ 216 42497
spec 4480 42497 41552
* 1 216
+ 8057 42689
* 51 4027
* 5 4027
+ 42691 42692
= 42693 1
+ 216 42689
+ 4027 42692
= 42696 4478
= 42692 1
+ 52 42292
+ 39067 339
+ 1 339
= 42700 42701
refl 42699
law 42703
subst 42702 52 1 39129 42704
spec 39136 1 39137
subst 42698 42699 42497 42705 42706
refl 42695
law 42708
subst 42697 42689 42497 42707 42709
+ 1 42692
= 42693 42711
= 42691 1
+ 8037 8061
= 42714 1
+ 51 55
+ 51 8061
= 42717 216
refl 42716
law 42719
subst 42718 55 1 39587 42720
+ 1 8061
= 42714 42722
refl 8058
law 42724
subst 42723 8037 51 8052 42725
subst 42715 42716 216 42721 42726
spec 8059 1 8066
subst 42713 8058 216 42727 42728
refl 42690
law 42730
subst 42712 8057 216 42729 42731
subst 42694 42695 42687 42710 42732
spec 8083 216 42676
subst 42686 42690 42687 42733 42734
subst 42686 42687 42499 42688 42735
* 216 193
* 4027 6
= 42738 8081
refl 42737
law 42740
subst 42739 193 216 41572 42741
* 1 6
= 42313 42743
refl 42310
law 42745
subst 42744 193 216 41572 42746
subst 42683 42737 42684 42742 42747
subst 42683 42684 42499 42736 42748
refl 42680
law 42750
subst 42682 42310 42499 42749 42751
* 1 42313
= 42314 42753
refl 42311
law 42755
subst 42754 193 216 41572 42756
subst 42496 42680 42500 42752 42757
subst 42496 42500 42308 42679 42758
refl 42312
law 42760
subst 42495 42311 42308 42759 42761
subst 42317 42477 42318 42494 42762
subst 42317 42318 42309 42476 42763
subst 42316 42312 42309 42764 42761
+ 51 42497
* 7757 42766
+ 51 4027
+ 51 42501
* 42768 42769
= 42770 1
+ 1 42506
+ 51 42772
+ 42766 42773
+ 5 42508
+ 51 42775
+ 42769 42776
= 42777 1
+ 42497 42773
+ 51 42779
+ 42501 42776
+ 51 42781
= 42782 216
= 42781 1
+ 42292 42773
+ 1 42785
+ 339 42776
+ 5 42787
= 42788 8
= 42787 1
+ 42292 42772
+ 51 42791
+ 339 42775
+ 51 42793
= 42794 216
= 42793 1
spec 42530 42506 42531
subst 42796 42524 42306 42535 42797
refl 42792
law 42799
subst 42795 42791 42306 42798 42800
spec 42366 42772 42373
subst 42790 42792 42334 42801 42802
refl 42786
law 42804
subst 42789 42785 42334 42803 42805
spec 42537 42773 42538
subst 42784 42786 42335 42806 42807
subst 42784 42335 42308 42336 42808
refl 42780
law 42810
subst 42783 42779 42308 42809 42811
+ 42769 1
+ 51 42536
= 42813 42814
spec 4481 42497 4482
spec 42815 42773 42816
subst 42778 42780 42309 42812 42817
* 51 42766
* 216 42766
+ 42819 42820
* 51 42769
* 4027 42769
+ 42822 42823
= 42824 1
+ 42766 42820
+ 42769 42823
= 42827 42813
= 42823 1
+ 1 42302
+ 42766 42830
+ 5 42319
+ 42769 42832
= 42833 1
+ 42497 42830
+ 51 42835
+ 42501 42832
+ 51 42837
= 42838 216
= 42837 1
+ 42292 42830
+ 1 42841
+ 339 42832
+ 5 42843
= 42844 8
spec 42530 42302 42531
refl 42842
law 42847
subst 42845 42841 42506 42846 42848
spec 42537 42830 42538
subst 42840 42842 42772 42849 42850
refl 42836
law 42852
subst 42839 42835 42772 42851 42853
spec 42815 42830 42816
subst 42834 42836 42773 42854 42855
* 1 42766
+ 42819 42857
* 5 42769
+ 42822 42859
= 42860 1
+ 42766 42857
+ 42769 42859
= 42863 42813
= 42859 1
+ 52 42579
+ 39067 42581
= 42867 1
+ 1 42579
+ 5 42581
= 42870 8
refl 42869
law 42872
subst 42871 42579 42302 42588 42873
+ 1 42581
= 42867 42875
refl 42866
law 42877
subst 42876 52 1 39129 42878
subst 42868 42869 42830 42874 42879
spec 39136 42497 39137
subst 42865 42866 42830 42880 42881
refl 42862
law 42883
subst 42864 42857 42830 42882 42884
+ 1 42859
= 42860 42886
= 42822 1
+ 8037 42620
+ 8037 42622
= 42890 1
+ 51 42620
+ 51 42622
= 42893 216
refl 42892
law 42895
subst 42894 42620 42497 42649 42896
= 42890 42653
refl 42889
law 42899
subst 42898 8037 51 8052 42900
subst 42891 42892 42766 42897 42901
spec 8059 42497 8066
subst 42888 42889 42766 42902 42903
refl 42858
law 42905
subst 42887 42819 42766 42904 42906
subst 42861 42862 42831 42885 42907
spec 8083 42766 42676
subst 42829 42858 42831 42908 42909
subst 42829 42831 42773 42856 42910
refl 42826
law 42912
subst 42828 42820 42773 42911 42913
+ 1 42823
= 42824 42915
refl 42821
law 42917
subst 42916 42819 42766 42904 42918
subst 42825 42826 42774 42914 42919
* 42768 1
+ 55 8081
= 42921 42922
spec 8084 216 8085
spec 42923 42766 42924
subst 42771 42821 42774 42920 42925
subst 42771 42774 42309 42818 42926
* 193 1
s 42928
* 7757 42929
* 42768 42299
= 42931 42921
= 42299 1
+ 42497 51
+ 42501 51
= 42935 1
+ 51 42292
+ 1 42937
spec 40484 42292 40486
+ 42292 51
+ 1 42940
+ 339 51
+ 5 42942
= 42943 8
= 42364 42701
spec 15 42292 3952
spec 42945 51 42946
refl 42941
law 42948
subst 42944 42940 42937 42947 42949
spec 42537 51 42538
subst 42936 42941 42938 42950 42951
subst 42936 42938 42766 42939 42952
s 42497
= 1 42935
+ 42497 0
s 42956
+ 42501 0
s 42958
= 42959 193
add0 42497
law 42961
refl 42957
law 42963
subst 42960 42956 42497 42962 42964
addS 42497 0
law 42966
subst 42936 42957 42954 42965 42967
refl 42934
law 42969
subst 42955 42934 42954 42968 42970
= 42299 193
= 42298 1
* 216 1
* 4027 5
= 42975 1
+ 55 42292
+ 8061 339
= 42978 42701
refl 42977
law 42980
subst 42979 55 1 39587 42981
spec 8083 1 42676
subst 42976 42977 42497 42982 42983
= 42298 64
refl 42928
law 42986
subst 42985 193 216 41572 42987
subst 42973 42974 42497 42984 42988
refl 42929
law 42990
subst 42972 42928 42497 42989 42991
subst 42933 42954 42934 42971 42992
subst 42933 42934 42766 42953 42993
refl 42930
law 42995
subst 42932 42929 42766 42994 42996
* 1 42299
= 42300 42998
s 193
= 42297 1
+ 216 51
+ 4027 51
= 43003 1
+ 51 31644
+ 51 4029
= 43006 216
refl 43005
law 43008
subst 43007 31644 216 41556 43009
spec 4480 51 41552
subst 43004 43005 7757 43010 43011
s 216
= 1 43003
+ 216 0
s 43015
s 4094
= 43017 193
add0 216
law 43019
refl 43016
law 43021
subst 43018 43015 216 43020 43022
addS 216 0
law 43024
subst 43004 43016 43013 43023 43025
refl 43002
law 43027
subst 43014 43002 43013 43026 43028
= 42297 193
refl 43000
law 43031
subst 43030 193 216 41572 43032
subst 43001 43013 43002 43029 43033
subst 43001 43002 7757 43012 43034
* 43000 42929
refl 43036
law 43037
subst 42999 43000 7757 43035 43038
subst 42301 42930 42767 42997 43039
subst 42301 42767 42309 42927 43040
subst 42301 42309 42312 42765 43041
subst 42295 193 5 42296 43042
mp 42288 42289 43043
intro 43044
mp 42285 3952 43045
intro 43046
gen 43047
mp 196 42278 43048
intro 43049
dne 43050
intro 43051
gen 43052
mp 347 42276 43053
intro 43054
spec 198 1 3952
spec 12017 1 12018
mp 283 43057 3952
subst 3997 1 0 3952 4018
mp 12015 43058 43059
intro 43060
mp 192 43056 43061
intro 43062
gen 43063
mp 338 43055 43064
intro 43065
= 8 222
imp 43067 89
all 43068
imp 43069 89
imp 43070 322
imp 283 43071
all 43072
imp 43073 326
imp 43074 89
imp 43075 89
imp 283 43076
imp 43077 89
imp 43078 89
all 43079
imp 43080 89
imp 334 43081
all 43082
= 8 0
imp 43084 89
all 43085
imp 43086 89
imp 43087 322
imp 283 43088
all 43089
imp 43090 200
imp 43091 89
imp 43092 89
imp 283 43093
imp 43094 89
imp 43095 89
all 43096
imp 43097 89
ind 334
= 59 168
imp 43100 89
all 43101
imp 43102 89
imp 43087 43103
imp 283 43104
all 43105
imp 102 89
imp 43106 43107
imp 43108 89
imp 43109 89
imp 220 43110
imp 43111 89
spec 43096 193 3952
mp 220 3952 17549
= 216 0
imp 43115 89
all 43116
imp 43117 89
spec 181 0 3952
imp 108 283
imp 279 43120
all 43121
spec 125 51 3952
spec 43122 1 43123
spec 43121 0 43124
mp 283 43125 3952
mp 43087 43126 3952
mp 43118 43119 43127
intro 43128
dne 43129
intro 43130
intro 43131
gen 43132
mp 43106 3952 43133
mp 102 43134 5529
intro 43135
mp 43109 43114 43136
intro 43137
mp 43112 43113 43138
intro 43139
mp 43098 43099 43140
= 8 561
imp 43142 89
all 43143
imp 43144 89
imp 43145 322
imp 283 43146
all 43147
imp 635 89
imp 43148 43149
imp 43150 89
imp 43151 89
imp 283 43152
imp 43153 89
imp 43154 89
all 43155
imp 43156 89
* 5 168
= 216 43158
imp 43159 89
all 43160
imp 43161 89
* 17 222
= 59 43163
imp 43164 89
all 43165
imp 43166 89
imp 43070 43167
imp 283 43168
all 43169
= 113 43158
imp 43171 89
all 43172
imp 43173 89
imp 43174 89
imp 43170 43175
imp 43176 89
imp 43177 89
imp 43162 43178
imp 43179 89
spec 43155 42743 3952
spec 290 1 3952
spec 289 6 43182
mp 283 43183 3952
mp 19228 43184 19230
mp 43162 3952 43185
imp 4012 89
= 70 112
imp 43188 89
all 43189
imp 43190 89
= 70 148
imp 43192 89
all 43193
imp 43194 89
imp 43191 43195
spec 303 1 3952
spec 302 5 43197
spec 43196 168 43198
imp 363 416
imp 283 43200
spec 43201 1 3952
mp 283 43202 3952
spec 305 17 30283
spec 209 168 38384
mp 43070 43205 3952
mp 43187 43206 3952
mp 226 43204 43207
mp 318 43203 43208
mp 322 43199 43209
mp 43167 3952 43210
intro 43211
= 64 43158
spec 43165 5 3952
= 40954 43163
subst 3997 1 168 3952 4018
= 227 8096
spec 66 168 3952
spec 43217 5 43218
subst 43215 168 1 43216 43219
mp 43213 43214 43220
intro 43221
mp 43167 3952 43222
intro 43223
mp 43187 43212 43224
intro 43225
dne 43226
intro 43227
intro 43228
gen 43229
mp 43170 3952 43230
= 8 43158
imp 43232 89
all 43233
imp 43234 89
spec 36880 1 36881
spec 38545 42743 43236
mp 121 43237 3952
spec 313 1 3952
spec 312 6 43239
mp 19228 43240 19230
mp 43235 43238 43241
mp 43174 43231 43242
intro 43243
mp 43177 43186 43244
intro 43245
mp 43180 43181 43246
intro 43247
intro 43248
mp 121 3952 3952
intro 43250
intro 43251
mp 327 3952 43252
intro 43253
dne 43254
mp 121 43249 43255
intro 43256
mp 325 3952 3952
intro 43258
intro 43259
mp 327 3952 43260
intro 43261
dne 43262
mp 325 43257 43263
intro 43264
mp 328 3952 3952
intro 43266
intro 43267
mp 330 3952 43268
intro 43269
dne 43270
mp 328 43265 43271
intro 43272
mp 330 3952 37050
intro 43274
dne 43275
mp 283 43273 43276
intro 43277
mp 331 43278 3952
mp 43157 3952 43279
intro 43280
gen 43281
mp 333 3952 43282
intro 43283
dne 43284
intro 43285
gen 43286
mp 43083 43141 43287
gen 43288
mp 336 43066 43289
intro 43290
+ 39070 1
= 43292 69
imp 43293 89
all 43294
imp 43295 89
= 25 39070
imp 43297 89
all 43298
imp 43299 89
= 113 39864
imp 43301 89
all 43302
imp 43303 89
+ 39864 1
= 43305 5
imp 43306 89
all 43307
imp 43308 89
imp 43309 121
imp 43304 43310
spec 38546 39067 38547
spec 43311 59 43312
= 5 39067
spec 38391 39067 38392
= 1 39070
refl 39067
law 43317
subst 43316 39067 5 39093 43318
mp 43314 43315 43319
mp 43300 43313 43320
= 43305 148
imp 43322 89
all 43323
imp 43324 89
imp 283 43325
imp 40657 43326
= 147 39875
imp 43328 89
all 43329
imp 43330 89
imp 108 43331
imp 38586 43332
all 43333
= 4569 112
imp 43335 89
all 43336
imp 43337 89
* 364 17
+ 43339 1
= 43340 148
imp 43341 89
all 43342
imp 43343 89
imp 108 43344
imp 43338 43345
all 43346
all 43347
spec 157 5 3952
spec 43348 5 43349
spec 43334 51 43350
spec 43327 1 43351
mp 37081 43352 37083
mp 283 43353 3952
mp 43296 43321 43354
intro 43355
gen 43356
gen 43357
mp 314 43291 43358
intro 43359
+ 4033 1
= 43361 4029
imp 43362 89
all 43363
imp 43364 89
= 4464 18
imp 43366 89
all 43367
imp 43368 89
imp 43369 38543
all 43370
spec 166 5 3952
spec 43371 1 43372
spec 164 51 43373
= 169 4029
imp 43375 89
all 43376
imp 43377 89
= 43361 168
imp 43379 89
all 43380
imp 43381 89
+ 4119 1
= 43383 222
imp 43384 89
all 43385
imp 43386 89
= 43383 5
imp 43388 89
all 43389
imp 43390 89
imp 4751 43391
imp 43387 43392
+ 4451 1
= 43394 17
imp 43395 89
all 43396
imp 43397 89
= 43394 5
imp 43399 89
all 43400
imp 43401 89
imp 108 43402
imp 43398 43403
all 43404
spec 125 4029 3952
spec 43405 6 43406
spec 43393 31644 43407
= 4029 6
imp 4035 43391
spec 110 4029 3952
spec 43410 6 43411
subst 4035 4027 6 4055 4032
mp 43409 43412 43413
mp 43382 43408 43414
= 7 4029
imp 43416 89
all 43417
imp 43418 89
= 665 168
imp 43420 89
all 43421
imp 43422 89
imp 186 4751
imp 43423 43424
spec 34226 193 34227
spec 43425 31644 43426
mp 173 43427 3952
= 193 31644
spec 30286 31644 30287
subst 41557 31644 216 41556 41570
subst 7561 216 31644 43431 41572
mp 43429 43430 43432
mp 43419 43428 43433
mp 43378 43415 43434
mp 43365 43374 43435
intro 43436
gen 43437
gen 43438
mp 307 43360 43439
intro 43440
= 39528 348
imp 43442 89
all 43443
imp 43444 89
* 112 64
= 43446 69
spec 43443 64 3952
* 127 39681
= 43449 1
* 292 5
* 39875 17
= 43452 40954
refl 43451
law 43454
subst 43453 292 17 3952 43455
= 1 43452
spec 40362 1 40363
spec 39910 5 43458
subst 43457 43451 43446 43459 43455
subst 43450 43451 69 43456 43460
mp 43447 43448 43461
intro 43462
mp 43445 3952 43463
intro 43464
gen 43465
mp 295 3952 43466
intro 43467
dne 43468
intro 43469
gen 43470
gen 43471
gen 43472
mp 304 43441 43473
intro 43474
+ 8037 1
= 43476 69
imp 43477 89
all 43478
imp 43479 89
= 216 8037
imp 43481 89
all 43482
imp 43483 89
= 43476 5
imp 43485 89
all 43486
imp 43487 89
imp 43488 283
imp 43484 43489
spec 43122 8037 43123
spec 43490 59 43491
= 51 8037
= 51 1
imp 43494 283
spec 110 51 3952
spec 43495 8037 43496
= 1 8037
refl 8037
law 43499
subst 43498 8037 51 8052 43500
mp 43493 43497 43501
mp 43484 43492 43502
= 43476 148
imp 43504 89
all 43505
imp 43506 89
imp 283 43507
imp 493 43508
= 38605 39875
imp 43510 89
all 43511
imp 43512 89
imp 108 43513
imp 359 43514
all 43515
spec 38620 5 38621
spec 43516 51 43517
spec 43509 1 43518
mp 279 43519 3952
mp 283 43520 3952
mp 43480 43503 43521
intro 43522
intro 43523
gen 43524
gen 43525
mp 291 43475 43526
intro 43527
imp 255 89
all 43529
= 37690 17
imp 43531 89
all 43532
imp 43533 89
imp 43534 89
imp 616 43535
imp 43536 89
imp 43537 89
all 43538
imp 43539 89
* 193 5
spec 239 43541 3952
spec 43540 17 43542
imp 624 89
all 43544
imp 43545 89
spec 43544 1 3952
imp 37697 624
* 381 1
+ 43549 5
= 43550 512
imp 43551 89
all 43552
imp 43553 89
imp 43554 89
imp 2387 43555
imp 43556 89
imp 43557 2396
all 43558
= 248 519
imp 43560 89
all 43561
imp 43562 89
imp 43563 89
imp 246 43564
imp 43565 89
= 519 257
imp 43567 89
all 43568
imp 43569 89
imp 43570 89
imp 246 43571
imp 43572 89
imp 43566 43573
all 43574
all 43575
spec 268 112 3952
spec 43576 17 43577
spec 43559 5 43578
spec 43548 1 43579
mp 255 43580 3952
mp 264 43547 43581
intro 43582
mp 43546 3952 43583
intro 43584
gen 43585
mp 43530 43543 43586
intro 43587
dne 43588
gen 43589
gen 43590
gen 43591
mp 275 43528 43592
intro 43593
mp 254 3952 37829
intro 43595
dne 43596
mp 246 3952 43597
mp 252 3952 3952
intro 43599
intro 43600
mp 254 3952 43601
intro 43602
dne 43603
spec 464 1 3952
= 1 37842
subst 43606 248 127 3952 37853
subst 26435 248 257 37854 43607
mp 258 43605 43608
intro 43609
mp 466 3952 43610
intro 43611
gen 43612
mp 251 43604 43613
intro 43614
dne 43615
mp 261 43598 43616
intro 43617
intro 43618
gen 43619
gen 43620
gen 43621
gen 43622
mp 269 43594 43623
intro 43624
= 228 168
imp 43626 89
all 43627
imp 43628 89
imp 43629 89
imp 226 43630
imp 43631 89
imp 43632 89
all 43633
imp 43634 89
imp 238 43635
all 43636
+ 42279 5
= 43638 0
imp 43639 89
all 43640
imp 43641 89
imp 43642 89
imp 20866 43643
imp 43644 89
imp 43645 89
all 43646
imp 43647 89
ind 238
+ 58 0
= 43650 0
imp 43651 89
all 43652
imp 43653 89
imp 43654 89
imp 220 43655
imp 43656 89
spec 43646 0 3952
* 193 0
+ 43659 0
= 43660 0
spec 43652 0 3952
* 6 0
+ 43663 0
= 43664 1
mul0 193
law 43666
add0 43659
law 43668
subst 43665 43659 0 43667 43669
mp 43661 43662 43670
intro 43671
mp 43654 43114 43672
intro 43673
mp 43657 43658 43674
intro 43675
mp 43648 43649 43676
+ 571 5
= 43678 222
imp 43679 89
all 43680
imp 43681 89
imp 43682 89
imp 16733 43683
imp 43684 89
imp 43685 89
all 43686
imp 43687 89
mp 232 3952 3952
intro 43689
intro 43690
mp 234 3952 43691
intro 43692
dne 43693
+ 37889 5
= 43695 561
imp 43696 89
all 43697
imp 43698 89
imp 43699 89
imp 16753 43700
imp 43701 89
imp 43702 89
all 43703
imp 43704 89
= 6 222
imp 43706 89
+ 4752 1
= 43708 561
imp 43709 89
all 43710
imp 43711 89
+ 571 168
= 43713 222
imp 43714 89
all 43715
imp 43716 89
imp 43717 89
imp 43712 43718
imp 43719 89
spec 43703 6 3952
imp 4028 89
= 18105 5
imp 43723 89
all 43724
imp 43725 89
imp 43722 43726
imp 4751 43727
spec 210 6 3952
spec 43728 222 43729
mp 20032 43730 3952
mp 43707 43731 3952
mp 43712 3952 43732
+ 227 6
= 43734 168
spec 43715 1 3952
+ 568 168
= 43737 1
s 228
s 37875
= 43740 193
refl 43739
law 43742
subst 43741 228 17 3952 43743
addS 227 5
law 43745
subst 43738 43739 168 43744 43746
mp 43735 43736 43747
intro 43748
mp 43717 43733 43749
intro 43750
mp 43720 43721 43751
intro 43752
mp 43705 3952 43753
intro 43754
+ 571 0
= 43756 222
imp 43757 89
all 43758
imp 43759 89
imp 43760 89
imp 38594 43761
imp 43762 89
spec 43703 0 3952
spec 220 112 3952
mp 38594 3952 43765
* 222 193
+ 43767 0
= 43768 168
spec 43758 193 3952
+ 38299 0
= 43771 1
+ 227 222
= 38143 1
+ 64 1
+ 64 168
= 43775 43776
= 1 561
subst 4012 6 222 3952 4054
refl 222
law 43780
subst 43778 222 6 43779 43781
+ 58 6
refl 43783
law 43784
subst 43777 6 222 43782 43785
subst 43774 43734 168 43747 43786
mulS 222 1
law 43788
add0 43767
law 43790
subst 43772 43767 43773 43789 43791
subst 43772 43773 168 43787 43792
mp 43769 43770 43793
intro 43794
mp 43760 43766 43795
intro 43796
mp 43763 43764 43797
intro 43798
mp 43705 3952 43799
intro 43800
mp 43707 43755 43801
intro 43802
dne 43803
mp 43705 3952 43804
intro 43805
gen 43806
mp 231 43694 43807
intro 43808
dne 43809
intro 43810
mp 234 3952 38032
intro 43812
dne 43813
mp 226 43811 43814
mp 43688 3952 43815
intro 43816
gen 43817
mp 237 3952 43818
intro 43819
dne 43820
intro 43821
gen 43822
mp 43637 43677 43823
gen 43824
mp 240 43625 43825
intro 43826
imp 97 220
spec 175 0 3952
spec 43828 1 43829
mp 97 43830 40623
gen 43831
mp 221 43827 43832
intro 43833
spec 34226 1 34227
spec 5106 5 43835
spec 35908 1 35909
mp 108 43837 3952
mp 187 43838 3952
mp 186 43836 43839
mp 204 43840 3952
mp 35281 35282 43841
intro 43842
dne 43843
intro 43844
intro 43845
gen 43846
gen 43847
mp 215 43834 43848
intro 43849
mp 192 43056 3952
spec 718 1 3952
= 36194 1
= 1 133
refl 135
law 43855
subst 43854 135 17 3952 43856
subst 23661 17 135 43857 23663
= 36194 128
+ 51 4524
+ 112 193
+ 127 6
= 1 43862
= 43862 1
+ 127 4027
= 43865 1
+ 51 4296
= 43867 216
refl 4441
law 43869
subst 43868 113 4524 4625 43870
spec 4567 1 4574
subst 43866 4441 43860 43871 43872
= 43862 128
refl 43861
law 43875
subst 43874 193 216 41572 43876
subst 43864 4440 43860 43873 43877
subst 43863 43861 43860 43878 43876
+ 4507 5
= 43880 1
spec 4520 1 4521
subst 43881 4441 43860 43871 43882
= 36194 13
refl 665
law 43885
subst 43884 222 4438 4545 43886
subst 43853 7592 43860 43883 43887
subst 43853 43860 43861 43879 43888
subst 43859 193 5 42296 43889
subst 43853 135 17 43858 43890
mp 784 43852 43891
intro 43892
mp 720 3952 43893
intro 43894
gen 43895
mp 196 43851 43896
intro 43897
dne 43898
mp 787 3952 43899
intro 43900
= 112 113
= 1 4529
refl 4038
law 43904
subst 43903 4038 17 4593 43905
subst 43902 0 1 43059 43906
subst 1366 25 5 3952 43907
mp 37 3952 43908
intro 43909
dne 43910
mp 787 3952 43911
intro 43912
mp 192 43901 43913
intro 43914
dne 43915
mp 787 3952 43916
intro 43917
gen 43918
mp 107 3952 43919
intro 43920
dne 43921
intro 43922
intro 43923
gen 43924
gen 43925
mp 211 43850 43926
intro 43927
= 8 168
imp 43929 89
all 43930
imp 43931 89
imp 774 43932
all 43933
imp 206 43934
all 43935
imp 97 89
imp 43937 43087
all 43938
ind 206
mp 97 3952 40623
intro 43941
dne 43942
intro 43943
gen 43944
mp 43939 43940 43945
= 25 222
imp 43947 89
all 43948
imp 43949 89
spec 174 17 5116
imp 43149 363
spec 43952 1 3952
imp 635 5698
spec 175 17 3952
spec 43954 1 43955
mp 121 43956 3952
subst 5257 193 5 42296 43957
mp 787 3952 43958
intro 43959
mp 326 43953 43960
mp 318 43951 43961
subst 43145 193 5 42296 43962
mp 43950 3952 43963
intro 43964
gen 43965
mp 196 43851 43966
intro 43967
dne 43968
mp 43932 3952 43969
intro 43970
spec 97 6 3952
subst 43070 0 1 43059 43972
mp 43932 3952 43973
intro 43974
mp 192 43971 43975
intro 43976
dne 43977
intro 43978
gen 43979
intro 43980
gen 43981
mp 43936 43946 43982
mp 207 43928 43983
intro 43984
= 193 0
imp 43986 89
imp 1384 89
all 43988
imp 43989 89
imp 43987 43990
imp 198 43991
all 43992
imp 16749 89
imp 16782 89
all 43995
imp 43996 89
imp 43994 43997
ind 198
mp 16749 3952 20844
intro 44000
dne 44001
intro 44002
mp 43998 43999 44003
= 193 193
spec 43988 1 3952
mp 44005 44006 7668
intro 44007
intro 44008
intro 44009
gen 44010
mp 43993 44004 44011
mp 199 43985 44012
intro 44013
mp 186 43836 3952
spec 110 1 3952
spec 109 5 44016
mp 3997 44017 8561
mp 204 44015 44018
mp 35281 35282 44019
intro 44020
intro 44021
gen 44022
gen 44023
mp 190 44014 44024
intro 44025
nz 1
law 44027
+ 5 193
= 44029 4036
+ 1 6
= 44031 4097
= 6 0
imp 44032 44033
+ 1 168
= 44035 13
= 168 5
imp 44036 44037
all 44038
spec 46 193 3952
spec 44039 0 44040
spec 44034 5 44041
+ 17 6
= 44043 1
= 1 4038
refl 4036
law 44046
subst 44045 4036 5 4042 44047
subst 41531 5 4036 44048 3952
+ 17 4027
= 44050 1
+ 17 216
= 44052 41540
spec 39285 51 39286
spec 44053 1 44054
subst 44051 4479 41528 41538 44055
= 44043 25
refl 44029
law 44058
subst 44057 193 216 41572 44059
subst 44044 40483 41528 44056 44060
subst 44044 41528 7 41550 44061
subst 44044 7 4036 44049 44062
mp 44030 44042 44063
mp 43986 44028 44064
mp 89 3952 44065
intro 44066
gen 44067
mp 179 3952 44068
intro 44069
dne 44070
intro 44071
gen 44072
mp 182 44026 44073
intro 44074
spec 43421 1 3952
= 36188 193
= 1 135
refl 25
law 44079
subst 44078 25 5 3952 44080
subst 4793 5 25 44081 4814
+ 51 42
= 1 778
= 778 1
+ 42 51
+ 5 112
+ 44087 51
= 44088 1
+ 1 4556
spec 40484 17 40486
+ 1 4033
+ 5 4119
= 44093 8
refl 44092
law 44095
subst 44094 4033 4556 4588 44096
+ 44087 1
= 44098 39283
spec 22 17 39016
spec 44099 51 44100
subst 44089 44092 44090 44097 44101
subst 44089 44090 44083 44091 44102
s 42
= 1 44088
+ 42 0
s 44106
+ 44087 0
s 44108
= 44109 193
add0 42
law 44111
refl 44107
law 44113
subst 44110 44106 42 44112 44114
addS 42 0
law 44116
subst 44089 44107 44104 44115 44117
refl 44086
law 44119
subst 44105 44086 44104 44118 44120
= 778 193
spec 4586 1 4587
refl 36241
law 44124
subst 44122 25 42 44123 44125
subst 44085 44104 44086 44121 44126
subst 44085 44086 44083 44103 44127
subst 44084 36241 44083 44128 44125
+ 4438 5
= 44130 1
+ 51 135
= 44132 216
refl 41540
law 44134
subst 44133 25 42 44123 44135
spec 7593 1 7594
subst 44131 41540 44083 44136 44137
= 36188 13
refl 169
law 44140
subst 44139 168 4556 4603 44141
subst 36246 41539 44083 44138 44142
subst 36246 44083 36241 44129 44143
subst 44077 25 5 44082 44144
mp 170 44076 44145
intro 44146
mp 43423 3952 44147
intro 44148
gen 44149
mp 107 3952 44150
intro 44151
dne 44152
intro 44153
gen 44154
gen 44155
mp 176 44075 44156
intro 44157
spec 130 1 3952
+ 113 5
= 44160 18
= 4464 113
= 4296 112
imp 44162 44163
= 36560 8
= 4310 5
imp 44165 44166
all 44167
spec 40 113 3952
spec 44168 17 44169
spec 44164 5 44170
+ 4296 17
= 44172 1
+ 1 44087
+ 133 5
= 1 44175
= 44175 1
+ 17 127
+ 44178 5
= 44179 1
+ 5 4524
spec 32 112 39301
+ 17 4296
= 44183 25
refl 39283
law 44185
subst 44184 113 4524 4625 44186
+ 44178 1
+ 17 128
= 44188 44189
spec 38973 112 38974
spec 44190 1 44191
subst 44180 39283 44181 44187 44192
subst 44180 44181 44174 44182 44193
= 44175 13
spec 4455 5 4456
refl 159
law 44197
subst 44195 135 44087 44196 44198
subst 44177 44098 44174 44194 44199
subst 44176 159 44174 44200 44198
+ 4524 5
+ 5 127
+ 44203 17
= 44204 1
+ 1 135
+ 5 133
= 44207 8
refl 44206
law 44209
subst 44208 135 44087 44196 44210
+ 44203 1
= 44212 4444
spec 22 112 39016
spec 44213 5 44214
subst 44205 44206 44174 44211 44215
= 44172 42
refl 44160
law 44218
subst 44217 113 4524 4625 44219
subst 44173 44202 44174 44216 44220
subst 44173 44174 159 44201 44221
subst 44173 159 18 3952 44222
mp 44161 44171 44223
mp 114 44159 44224
intro 44225
mp 132 3952 44226
intro 44227
gen 44228
mp 162 3952 44229
intro 44230
dne 44231
intro 44232
gen 44233
gen 44234
gen 44235
mp 167 44158 44236
intro 44237
* 364 112
+ 44239 1
= 44240 146
imp 44241 89
all 44242
imp 44243 89
* 512 127
+ 44245 1
= 44246 44239
imp 44247 89
all 44248
imp 44249 89
+ 39657 39528
+ 44239 44251
= 44252 146
spec 44248 44251 3952
+ 39682 64
+ 44245 44255
= 44256 8194
= 1 812
refl 475
law 44259
subst 44258 475 127 3952 44260
subst 37844 127 475 44261 37846
* 812 5
+ 39682 44263
+ 44245 44264
* 812 1
= 44265 44266
subst 4624 113 17 3952 4627
subst 23661 17 113 44268 23663
= 44265 1
+ 39657 39791
+ 30977 44271
+ 64 44272
* 475 113
* 812 4296
= 1 44275
= 44275 1
+ 5 364
* 44278 4524
+ 17 512
* 44280 44203
= 44281 1
+ 64 39657
+ 30977 39791
+ 44283 44284
+ 39681 39682
* 127 512
+ 38916 44287
+ 44286 44288
= 44289 1
+ 39657 44284
+ 64 44291
+ 39682 44288
+ 39681 44293
= 44294 39700
+ 39682 38943
+ 38916 40986
= 44296 44297
spec 41967 30977 41968
spec 44298 39791 44299
refl 44292
law 44301
subst 44295 44291 44272 44300 44302
+ 44286 1
+ 39681 40986
= 44304 44305
spec 39811 39657 39812
spec 44306 44284 44307
subst 44290 44292 44273 44303 44308
* 5 4524
* 364 4524
+ 44310 44311
* 17 44203
* 512 44203
+ 44313 44314
= 44315 1
+ 44283 44311
+ 44286 44314
= 44318 44304
= 44314 1
+ 39222 44239
+ 39502 44245
= 44322 1
+ 30977 44239
+ 38916 44245
= 44325 38943
spec 39509 112 39510
refl 44324
law 44328
subst 44326 44239 39791 44327 44329
+ 1 44245
= 44322 44331
refl 44321
law 44333
subst 44332 39222 30977 39511 44334
subst 44323 44324 44284 44330 44335
* 512 8
+ 39502 39508
= 44337 44338
* 519 8
* 519 5
+ 44341 42111
= 44340 44342
all 44343
spec 74 364 3952
spec 44344 1 44345
spec 44339 112 44346
subst 44320 44321 44284 44336 44347
refl 44317
law 44349
subst 44319 44311 44284 44348 44350
+ 1 44314
= 44315 44352
= 44313 1
+ 59 39657
+ 69 39682
= 44356 41804
refl 44355
law 44358
subst 44357 59 64 41042 44359
spec 39084 1 39085
spec 72 112 44361
subst 44354 44355 44283 44360 44362
refl 44312
law 44364
subst 44353 44310 44283 44363 44365
subst 44316 44317 44285 44351 44366
* 44280 1
+ 70 39508
= 44368 44369
* 135 1
+ 292 59
= 44371 44372
all 44373
spec 80 5 3952
spec 44374 364 44375
spec 44370 4524 44376
subst 44282 44312 44285 44367 44377
subst 44282 44285 44273 44309 44378
* 44278 113
* 44280 4296
= 44381 44368
refl 44380
law 44383
subst 44382 113 4524 4625 44384
* 1 4296
= 44275 44386
spec 32536 5 32537
refl 44274
law 44389
subst 44387 475 44278 44388 44390
subst 44277 44380 44279 44385 44391
subst 44277 44279 44273 44379 44392
subst 44276 44274 44273 44393 44390
+ 30977 39657
+ 64 44395
+ 39791 44396
+ 38916 39682
+ 39681 44398
+ 44287 44399
= 44400 1
+ 39791 44395
+ 64 44402
+ 44287 44398
+ 39681 44404
= 44405 39700
= 44404 1
+ 39791 39657
+ 30977 44408
+ 44287 39682
+ 38916 44410
= 44411 38943
+ 44287 1
+ 1 44287
= 44413 44414
spec 15 39791 3952
spec 44415 39657 44416
refl 44409
law 44418
subst 44412 44408 44271 44417 44419
+ 44287 38943
+ 38916 44413
= 44421 44422
* 364 519
+ 44424 8
+ 44424 1
+ 5 44426
= 44425 44427
all 44428
spec 34 39791 3952
spec 44429 30977 44430
spec 44423 39657 44431
subst 44407 44409 44272 44420 44432
refl 44403
law 44434
subst 44406 44402 44272 44433 44435
+ 44287 39700
+ 39681 44413
= 44437 44438
spec 44429 64 44430
spec 44439 44395 44440
subst 44401 44403 44273 44436 44441
* 475 1
+ 39657 44443
+ 39791 44444
+ 44287 44264
= 44446 44413
= 44264 1
+ 64 30977
+ 39657 44449
+ 39681 38916
+ 39682 44451
= 44452 1
+ 39657 30977
+ 64 44454
+ 39682 38916
+ 39681 44456
= 44457 39700
spec 41805 30977 41806
refl 44455
law 44460
subst 44458 44454 44395 44459 44461
+ 39682 39700
= 44463 44305
spec 41967 64 41968
spec 44464 30977 44465
subst 44453 44455 44396 44462 44466
= 44264 40986
= 44263 1
* 44278 1
* 44280 5
= 44471 1
+ 59 39222
+ 69 39502
= 44474 1
+ 64 39222
+ 39681 39502
= 44477 39700
refl 44476
law 44479
subst 44478 39222 30977 39511 44480
= 44474 39515
refl 44473
law 44483
subst 44482 59 64 41042 44484
subst 44475 44476 44449 44481 44485
spec 44370 1 44376
subst 44472 44473 44449 44486 44487
= 44263 64
refl 44443
law 44490
subst 44489 475 44278 44388 44491
subst 44469 44470 44449 44488 44492
refl 44444
law 44494
subst 44468 44443 44449 44493 44495
subst 44448 44450 44396 44467 44496
refl 44445
law 44498
subst 44447 44444 44396 44497 44499
+ 1 44264
= 44265 44501
+ 44239 44444
refl 44503
law 44504
subst 44502 44239 39791 44327 44505
subst 44270 44445 44397 44500 44506
subst 44270 44397 44273 44442 44507
subst 44270 44273 44274 44394 44508
subst 44267 113 17 44269 44509
subst 44257 475 127 44262 44510
mp 44253 44254 44511
intro 44512
mp 44250 3952 44513
intro 44514
gen 44515
mp 116 3952 44516
intro 44517
dne 44518
mp 44244 3952 44519
intro 44520
gen 44521
mp 131 3952 44522
intro 44523
dne 44524
intro 44525
intro 44526
gen 44527
gen 44528
gen 44529
gen 44530
mp 158 44238 44531
intro 44532
+ 32417 1
= 44534 133
imp 44535 89
all 44536
imp 44537 89
+ 1180 1
= 44539 32417
imp 44540 89
all 44541
imp 44542 89
+ 32417 8
= 44544 133
spec 44541 8 3952
+ 1180 18
= 44547 4524
+ 812 1
= 44547 44549
= 44547 1
+ 5 32425
+ 1 44552
+ 475 113
+ 812 4296
= 1 44555
= 44555 1
+ 44278 4524
+ 44280 44203
= 44559 1
+ 1 32425
+ 5 44561
spec 32 32425 39301
+ 364 4524
+ 5 44564
+ 512 44203
+ 17 44566
= 44567 25
= 44566 1
+ 1 32417
+ 5 1180
= 44571 8
refl 44570
law 44573
subst 44572 32417 32425 32538 44574
spec 32445 1 32446
spec 12963 112 44576
subst 44569 44570 44561 44575 44577
refl 44565
law 44579
subst 44568 44564 44561 44578 44580
+ 44280 1
+ 17 12961
= 44582 44583
spec 38973 364 38974
spec 44584 4524 44585
subst 44560 44565 44562 44581 44586
subst 44560 44562 44553 44563 44587
+ 44278 113
+ 44280 4296
= 44590 44582
refl 44589
law 44592
subst 44591 113 4524 4625 44593
+ 1 4296
= 44555 44595
refl 44554
law 44597
subst 44596 475 44278 44388 44598
subst 44557 44589 44558 44594 44599
subst 44557 44558 44553 44588 44600
subst 44556 44554 44553 44601 44598
+ 32425 13
+ 29723 39025
= 44604 1
+ 1 44278
+ 112 44606
+ 5 44280
+ 127 44608
= 44609 1
+ 112 44278
+ 1 44611
+ 127 44280
+ 5 44613
= 44614 8
+ 127 25
= 44616 44189
spec 4572 5 4573
spec 44617 364 44618
refl 44612
law 44620
subst 44615 44611 44552 44619 44621
spec 4445 44278 39445
subst 44610 44612 44553 44622 44623
+ 364 13
+ 112 44625
+ 512 39025
+ 127 44627
= 44628 128
= 44627 1
+ 1 475
+ 5 812
= 44632 8
refl 44631
law 44634
subst 44633 475 44278 44388 44635
spec 12963 5 44576
subst 44630 44631 44606 44636 44637
refl 44626
law 44639
subst 44629 44625 44606 44638 44640
spec 32458 13 32463
subst 44605 44626 44607 44641 44642
subst 44605 44607 44553 44624 44643
+ 32425 8
+ 29723 18
= 44646 32457
refl 44645
law 44648
subst 44647 8 13 39243 44649
+ 1 18
= 44547 44651
refl 44544
law 44653
subst 44652 32417 32425 32538 44654
subst 44551 44645 44603 44650 44655
subst 44551 44603 44553 44644 44656
subst 44551 44553 44554 44602 44657
subst 44550 113 17 44269 44658
subst 44548 475 127 44262 44659
mp 44545 44546 44660
intro 44661
mp 44543 3952 44662
intro 44663
gen 44664
mp 116 3952 44665
intro 44666
dne 44667
mp 44538 3952 44668
intro 44669
gen 44670
mp 131 3952 44671
intro 44672
dne 44673
intro 44674
intro 44675
gen 44676
gen 44677
gen 44678
gen 44679
mp 145 44533 44680
intro 44681
= 4443 17
spec 43336 8 3952
+ 364 18
= 44685 1
= 44685 13
= 1 4310
subst 44688 4296 112 3952 36699
subst 23539 112 4296 44689 23717
+ 1 44203
+ 4310 5
= 1 44692
= 44692 1
+ 36884 5
= 44695 1
+ 5 4454
spec 32 127 39301
+ 17 475
= 44699 25
refl 4444
law 44701
subst 44700 128 4454 5124 44702
+ 36884 1
+ 17 4569
= 44704 44705
spec 38973 127 38974
spec 44706 1 44707
subst 44696 4444 44697 44703 44708
subst 44696 44697 44691 44698 44709
= 44692 13
spec 5122 5 5123
refl 4464
law 44713
subst 44711 4296 44203 44712 44714
subst 44694 44212 44691 44710 44715
subst 44693 4464 44691 44716 44714
+ 127 13
+ 364 39025
= 44719 1
+ 5 4310
= 44721 8
refl 44595
law 44723
subst 44722 4296 44203 44712 44724
spec 12964 1 12965
spec 4571 5 44726
subst 44720 44595 44691 44725 44727
= 44685 4569
refl 4443
law 44730
subst 44729 8 13 39243 44731
subst 44686 44718 44691 44728 44732
subst 44686 44691 4464 44717 44733
subst 44687 4296 112 44690 44734
subst 44686 113 17 44269 44735
mp 44683 44684 44736
intro 44737
mp 43338 3952 44738
intro 44739
gen 44740
mp 116 3952 44741
intro 44742
dne 44743
mp 38543 3952 44744
intro 44745
gen 44746
mp 116 3952 44747
intro 44748
dne 44749
intro 44750
intro 44751
gen 44752
gen 44753
gen 44754
mp 126 44682 44755
intro 44756
= 4036 1
spec 106 0 3952
= 4038 1
subst 44760 5 1 3952 4042
mp 44758 44759 44761
intro 44762
intro 44763
gen 44764
gen 44765
mp 111 44757 44766
intro 44767
= 31644 193
spec 100 51 3952
subst 1661 193 216 41572 7668
subst 41558 216 193 44771 41556
mp 44769 44770 44772
intro 44773
gen 44774
mp 103 44768 44775
intro 44776
spec 95 1 3952
spec 3 1 3952
mp 3 44778 44779
intro 44780
gen 44781
mp 98 44777 44782
intro 44783
= 4097 1
spec 90 0 3952
mp 44785 44786 41562
intro 44787
gen 44788
mp 93 44784 44789
intro 44790
* 69 193
* 5 193
* 17 44793
= 44792 44794
imp 84 44795
all 44796
* 59 0
* 5 7793
= 44798 44799
ind 84
* 69 0
= 44802 1
* 5 0
* 17 0
= 44805 70
= 1 44804
mul0 1
law 44808
refl 7793
law 44810
subst 44807 7793 0 44809 44811
refl 44804
law 44813
subst 44806 0 7793 44812 44814
= 1 44805
mul0 5
law 44817
subst 44816 44804 0 44818 44814
subst 12015 44804 44799 44815 44819
mul0 59
law 44821
subst 44803 0 44799 44820 44822
mp 44800 44801 44823
* 348 6
= 44825 1
+ 82 69
* 348 5
+ 44828 348
= 44829 1
+ 83 69
+ 42218 348
= 44832 1
+ 59 5
* 17 44834
+ 69 17
* 112 44836
= 44837 292
* 17 6
= 1 44839
mulS 5 1
law 44841
refl 44793
law 44843
subst 44840 44793 44834 44842 44844
refl 44835
law 44846
subst 44838 44834 44793 44845 44847
= 1 44837
+ 69 1
* 112 44850
+ 42218 292
= 44851 44852
spec 39878 59 39879
spec 44853 5 44854
subst 44849 44835 44831 44855 44847
subst 44833 44835 44794 44848 44856
= 44829 41341
refl 44827
law 44859
subst 44858 82 83 3952 44860
subst 44830 44831 44794 44857 44861
mulS 69 1
law 44863
subst 44826 44827 44794 44862 44864
intro 44865
gen 44866
mp 44797 44824 44867
gen 44868
gen 44869
mp 87 44791 44870
intro 44871
* 3714 5
= 44873 1
* 1 18
* 5 3714
= 44876 1
+ 40954 64
+ 39657 39681
= 44879 1
+ 70 64
+ 148 39681
+ 148 1
= 44882 44883
spec 66 1 3952
spec 65 5 44885
refl 44881
law 44887
subst 44884 64 59 44886 44888
+ 1 39681
= 44879 44890
spec 65 17 44885
refl 44878
law 44893
subst 44891 40954 70 44892 44894
subst 44880 44881 77 44889 44895
* 5 113
+ 39657 59
= 44897 44898
spec 73 17 39121
spec 44899 5 44900
subst 44877 44878 77 44896 44901
* 3714 1
* 1 3714
= 44903 44904
spec 66 18 3952
spec 44905 1 44906
subst 44874 44875 77 44902 44907
gen 44908
gen 44909
gen 44910
mp 81 44872 44911
intro 44912
* 17 44029
* 17 193
+ 69 44915
= 44914 44916
imp 72 44917
all 44918
* 5 4097
+ 59 44804
= 44920 44921
ind 72
* 17 4036
= 44924 1
= 69 1
+ 59 0
+ 69 0
= 44928 44850
refl 44927
law 44930
subst 44929 0 44804 44819 44931
= 1 44928
add0 59
law 44934
subst 44933 44927 59 44935 44931
subst 44926 44927 44921 44932 44936
= 44924 70
refl 44920
law 44939
subst 44938 4097 1 41562 44940
subst 44925 59 44921 44937 44941
mp 44922 44923 44942
* 112 44043
= 44944 1
* 17 9
* 112 26407
= 44947 1
+ 68 17
* 112 18
+ 44950 112
= 44951 1
+ 71 17
+ 348 148
+ 44954 112
= 44955 1
+ 70 17
+ 69 44957
+ 148 112
+ 348 44959
+ 348 1
= 44960 44961
* 112 6
= 1 44963
mulS 17 1
law 44965
refl 44915
law 44967
subst 44964 44915 44957 44966 44968
refl 44958
law 44970
subst 44962 44957 44915 44969 44971
+ 44954 1
+ 348 44883
= 44973 44974
+ 39652 5
+ 44976 1
+ 39652 8
= 44977 44978
all 44979
spec 23 69 3952
spec 44980 70 44981
spec 44975 17 44982
subst 44956 44958 44916 44972 44983
= 44951 4524
refl 44949
law 44986
subst 44985 68 71 3952 44987
subst 44952 44953 44916 44984 44988
mulS 17 8
law 44990
subst 44948 44949 44916 44989 44991
= 44944 292
addS 5 1
law 44994
refl 44914
law 44996
subst 44993 44029 9 44995 44997
subst 44945 44946 44916 44992 44998
intro 44999
gen 45000
mp 44919 44943 45001
gen 45002
gen 45003
mp 75 44913 45004
intro 45005
= 44793 43541
imp 65 45007
all 45008
= 7793 48
ind 65
= 44804 1
* 0 5
= 1 45013
spec 49 1 3952
refl 48
law 45016
subst 45014 48 0 45015 45017
subst 45012 0 48 45018 44809
mp 45010 45011 45019
= 44839 1
= 44836 1
+ 64 5
* 6 17
= 1 45024
spec 62 1 3952
spec 61 5 45026
refl 43541
law 45028
subst 45025 43541 45023 45027 45029
= 44836 42
refl 44834
law 45032
subst 45031 59 64 3952 45033
subst 45022 45023 43541 45030 45034
subst 45021 44834 43541 45035 44842
intro 45036
gen 45037
mp 45009 45020 45038
gen 45039
mp 67 45006 45040
intro 45041
* 6 193
+ 44793 193
= 45043 45044
imp 61 45045
all 45046
+ 7793 0
= 43659 45048
ind 61
= 43663 1
+ 44804 0
= 1 45052
add0 7793
law 45054
refl 45048
law 45056
subst 45053 45048 7793 45055 45057
subst 12015 7793 45048 45058 44812
subst 45051 0 45048 45059 43667
mp 45049 45050 45060
* 168 6
= 45062 1
+ 41769 168
= 45064 1
+ 60 6
+ 69 5
+ 45067 168
= 45068 1
+ 60 5
s 45070
+ 45067 17
s 45072
= 45073 1
+ 44834 1
s 45075
+ 44836 5
s 45077
= 45078 1
+ 44834 193
+ 44836 6
= 45081 44031
refl 45080
law 45083
subst 45082 44834 44793 44845 45084
= 1 45081
addS 44834 1
law 45087
subst 45086 45080 45076 45088 45084
subst 45079 45080 45044 45085 45089
= 45073 193
+ 45067 1
+ 44850 5
= 45092 45093
+ 445 1
+ 44961 5
= 45095 45096
all 45097
spec 29 59 3952
spec 45098 1 45099
spec 45094 5 45100
refl 45071
law 45102
subst 45091 45070 45075 45101 45103
subst 45074 45076 45044 45090 45104
addS 60 5
law 45106
subst 45069 45071 45044 45105 45107
= 45064 44035
subst 45109 58 60 3952 43785
subst 45065 45066 45044 45108 45110
mulS 6 1
law 45112
subst 45063 43783 45044 45111 45113
intro 45114
gen 45115
mp 45047 45061 45116
gen 45117
mp 63 45042 45118
intro 45119
* 51 193
= 45121 193
imp 56 45122
all 45123
* 51 0
= 45125 0
ind 56
mul0 51
law 45128
mp 45126 45127 45129
* 51 6
= 45131 1
+ 55 51
+ 8061 51
= 45134 1
+ 55 0
s 45136
+ 8061 0
s 45138
= 45139 1
s 55
s 8061
= 45142 193
refl 45141
law 45144
subst 45143 55 1 3952 45145
= 45139 193
add0 55
law 45148
refl 45137
law 45150
subst 45147 45136 55 45149 45151
subst 45140 45141 193 45146 45152
addS 55 0
law 45154
subst 45135 45137 193 45153 45155
mulS 51 1
law 45157
subst 45132 45133 193 45156 45158
intro 45159
gen 45160
mp 45124 45130 45161
mp 57 45120 45162
intro 45163
= 39067 1
+ 7793 1
+ 44804 5
= 45167 1
= 45167 13
refl 45166
law 45170
subst 45169 7793 0 44809 45171
subst 45168 2 1 44779 45172
mulS 1 0
law 45174
subst 45165 45166 1 45173 45175
gen 45176
mp 54 45164 45177
intro 45178
* 0 193
= 45180 0
imp 49 45181
all 45182
* 0 0
= 45184 0
ind 49
mul0 0
law 45187
mp 45185 45186 45188
* 0 6
= 45190 1
+ 48 0
+ 45013 0
= 45193 1
add0 48
law 45195
subst 45194 48 0 3952 45196
mulS 0 1
law 45198
subst 45191 45192 0 45197 45199
intro 45200
gen 45201
mp 45183 45189 45202
mp 50 45179 45203
intro 45204
= 113 25
imp 45206 8442
= 128 8
imp 45208 1365
all 45209
spec 40 17 3952
spec 45210 5 45211
spec 45207 1 45212
= 135 1
= 44087 1
spec 14 5 41555
subst 45215 13 8 45216 3952
subst 45214 42 8 45217 44123
mp 36 45213 45218
intro 45219
gen 45220
gen 45221
gen 45222
mp 47 45205 45223
intro 45224
+ 17 193
= 45226 44029
imp 45227 37
imp 38 45228
all 45229
= 4036 4097
imp 45231 104
ind 38
subst 44760 4097 1 41562 3952
subst 7560 4036 1 45234 44048
intro 45235
mp 45232 45233 45236
= 36241 9
inj 25 8
law 45239
+ 112 6
= 45241 1
subst 45242 44029 9 44995 3952
= 1 45241
addS 17 1
law 45245
refl 45226
law 45247
subst 45244 45226 36241 45246 45248
subst 44085 45226 9 45243 45249
mp 45238 45240 45250
mp 36 3952 45251
intro 45252
intro 45253
gen 45254
mp 45230 45237 45255
gen 45256
gen 45257
mp 41 45225 45258
intro 45259
+ 112 18
= 45261 1
+ 3714 5
= 45263 1
+ 39025 1
+ 4422 1
= 45266 39727
spec 38973 17 38974
spec 45267 1 45268
= 45263 13
spec 4586 5 4587
refl 19
law 45272
subst 45270 18 39025 45271 45273
subst 45264 45265 31 45269 45274
= 1 45263
+ 3714 1
= 45277 39726
spec 4466 5 4467
spec 45278 1 45279
subst 45276 19 20 45280 45273
subst 45262 19 31 45275 45281
gen 45282
gen 45283
gen 45284
mp 35 45260 45285
intro 45286
+ 17 13
+ 135 17
= 1 45289
spec 4466 1 4467
spec 38972 5 45291
refl 26
law 45293
subst 45290 26 45288 45292 45294
= 45261 113
refl 20
law 45297
subst 45296 8 13 39243 45298
subst 45262 45288 26 45295 45299
subst 45264 20 26 45300 45280
gen 45301
gen 45302
gen 45303
mp 30 45287 45304
intro 45305
+ 18 193
+ 17 44029
= 45307 45308
imp 21 45309
all 45310
+ 8 0
+ 5 4097
= 45312 45313
ind 21
+ 18 0
= 45316 1
= 18 25
= 1 4036
refl 4097
law 45320
subst 45319 4097 1 41562 45321
refl 8
law 45323
subst 45318 1 4097 45322 45324
add0 8
law 45326
subst 45317 8 45313 45325 45327
mp 45314 45315 45328
+ 3714 6
= 45330 1
s 19
s 45263
= 45333 1
s 20
s 45261
= 45336 1
+ 17 9
+ 112 26407
= 45339 113
= 1 44043
subst 45341 44029 9 44995 44059
refl 45338
law 45343
subst 45340 9 44029 45342 45344
= 1 45339
addS 17 8
law 45347
subst 45346 45338 45335 45348 45344
subst 45337 45338 45308 45345 45349
= 45333 193
refl 45332
law 45352
subst 45351 19 20 3952 45353
subst 45334 45335 45308 45350 45354
addS 18 1
law 45356
subst 45331 45332 45308 45355 45357
intro 45358
gen 45359
mp 45311 45329 45360
gen 45361
gen 45362
mp 24 45306 45363
intro 45364
= 44029 41523
imp 14 45366
all 45367
= 4097 2
ind 14
= 1 4020
refl 2
law 45372
subst 45371 2 1 44779 45373
subst 44758 1 2 45374 41562
mp 45369 45370 45375
= 26407 1
s 13
= 1 41526
spec 11 1 3952
spec 10 5 45380
subst 45379 41523 45378 45381 41574
= 26407 193
refl 9
law 45384
subst 45383 8 13 3952 45385
subst 45377 45378 41523 45382 45386
subst 44044 9 41523 45387 44995
intro 45388
gen 45389
mp 45368 45376 45390
gen 45391
mp 16 45365 45392
intro 45393
+ 6 193
s 44029
= 45395 45396
imp 10 45397
all 45398
+ 193 0
= 45400 41559
ind 10
= 4091 1
subst 1384 1 4097 45322 7668
add0 193
law 45405
subst 45403 193 41559 45404 45406
mp 45401 45402 45407
+ 168 6
= 45409 1
s 7
s 41529
= 45412 1
s 9
s 26407
= 45415 193
refl 45414
law 45417
subst 45416 9 44029 45342 45418
= 45412 193
refl 45411
law 45421
subst 45420 7 9 3952 45422
subst 45413 45414 45396 45419 45423
addS 6 1
law 45425
subst 45410 45411 45396 45424 45426
intro 45427
gen 45428
mp 45399 45408 45429
gen 45430
mp 12 45394 45431
intro 45432
+ 0 193
= 45434 193
imp 3 45435
all 45436
+ 0 0
= 45438 0
ind 3
add0 0
law 45441
mp 45439 45440 45442
+ 0 6
= 45444 1
s 2
= 4021 193
refl 45446
law 45448
subst 45447 2 1 3952 45449
addS 0 1
law 45451
subst 45445 45446 193 45450 45452
intro 45453
gen 45454
mp 45437 45443 45455
mp 4 45433 45456"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 4
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 5
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 9
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 1
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 1
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 7
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 4
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 2
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 4
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 3
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 1
theorem result19 : part19.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part19.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 9 result6
    (link Peanis.Theory.pa target part6.rest 1 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 7 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 4 result15
    (link Peanis.Theory.pa target part15.rest 2 result16
    (link Peanis.Theory.pa target part16.rest 4 result17
    (link Peanis.Theory.pa target part17.rest 3 result18
    (link Peanis.Theory.pa target part18.rest 1 result19 bodyOk))))))))))))))))))))
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
