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
s 0
v n0
+ 1 2
v n6
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n9
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n10
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n3
* 1 30
s 31
= 12 32
imp 33 6
all 34
imp 35 6
v n4
* 2 32
+ 38 10
= 37 39
imp 40 6
all 41
imp 42 6
imp 43 6
imp 36 44
imp 45 6
imp 29 46
imp 9 47
all 48
all 49
v n5
= 3 51
imp 52 6
all 53
imp 54 6
v n7
* 1 56
s 57
= 12 58
imp 59 6
all 60
imp 61 6
v n8
* 2 58
+ 64 10
= 63 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 62 70
imp 71 6
+ 4 0
s 73
* 74 30
s 75
= 12 76
imp 77 6
all 78
imp 79 6
* 2 76
+ 81 10
= 37 82
imp 83 6
all 84
imp 85 6
imp 86 6
imp 80 87
imp 88 6
imp 72 89
imp 55 90
all 91
all 92
imp 93 6
imp 50 94
imp 95 6
imp 96 6
all 97
imp 98 6
imp 99 6
all 100
imp 101 6
all 102
all 103
all 104
all 105
all 106
all 107"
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
v n9
* 168 733
s 734
= 7 735
imp 736 89
all 737
imp 738 89
v n10
* 1 735
+ 741 5
= 740 742
imp 743 89
all 744
imp 745 89
imp 746 89
imp 739 747
imp 748 89
imp 749 264
imp 683 750
all 751
all 752
+ 512 17
s 754
* 755 112
s 756
= 7 757
imp 758 89
all 759
imp 760 89
* 1 757
+ 762 5
= 127 763
imp 764 89
all 765
imp 766 89
imp 767 89
imp 761 768
imp 769 89
imp 699 770
imp 511 771
all 772
all 773
imp 774 89
imp 753 775
imp 776 89
imp 777 89
all 778
imp 779 89
imp 780 89
all 781
imp 782 89
= 169 563
imp 784 89
all 785
imp 786 89
imp 787 771
all 788
all 789
imp 790 89
imp 753 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
imp 783 799
all 800
* 168 690
s 802
= 7 803
imp 804 89
all 805
imp 806 89
* 1 803
+ 808 5
= 733 809
imp 810 89
all 811
imp 812 89
imp 813 89
imp 807 814
imp 815 89
imp 816 264
imp 511 817
all 818
all 819
= 169 0
imp 821 89
all 822
imp 823 89
+ 364 17
s 825
* 826 112
s 827
= 7 828
imp 829 89
all 830
imp 831 89
* 1 828
+ 833 5
= 127 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 832 839
imp 840 89
imp 528 841
imp 824 842
all 843
all 844
imp 845 89
imp 820 846
imp 847 89
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
ind 783
= 169 127
imp 856 89
all 857
imp 858 89
= 690 257
imp 860 89
all 861
imp 862 89
imp 863 89
imp 246 864
imp 865 89
imp 699 866
imp 859 867
all 868
all 869
= 7 381
imp 871 89
all 872
imp 873 89
* 1 381
+ 875 5
= 512 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 874 881
imp 882 89
* 721 112
s 884
= 7 885
imp 886 89
all 887
imp 888 89
* 1 885
+ 890 5
= 690 891
imp 892 89
all 893
imp 894 89
imp 895 89
imp 889 896
imp 897 89
imp 883 898
imp 824 899
all 900
all 901
imp 902 89
imp 870 903
imp 904 89
imp 905 89
all 906
imp 907 89
hyp
spec 852 127 909
= 169 112
imp 911 89
all 912
imp 913 89
imp 528 528
imp 914 915
all 916
all 917
= 364 643
imp 919 89
all 920
imp 921 89
imp 922 89
imp 641 923
imp 924 89
+ 112 17
s 926
* 927 512
s 928
= 7 929
imp 930 89
all 931
imp 932 89
* 1 929
+ 934 5
= 519 935
imp 936 89
all 937
imp 938 89
imp 939 89
imp 933 940
imp 941 89
imp 925 942
imp 824 943
all 944
all 945
imp 946 89
imp 918 947
imp 948 89
spec 906 112 909
intro 909
intro 951
gen 952
gen 953
mp 918 909 954
= 169 17
imp 956 89
all 957
imp 958 89
spec 181 5 909
= 2 17
imp 961 89
all 962
imp 963 89
= 665 0
imp 965 89
all 966
imp 967 89
= 665 5
imp 969 89
all 970
imp 971 89
imp 97 972
imp 968 973
= 562 17
imp 975 89
all 976
imp 977 89
= 562 5
imp 979 89
all 980
imp 981 89
imp 108 982
imp 978 983
all 984
spec 125 6 909
spec 985 0 986
spec 974 5 987
mp 824 988 909
spec 97 5 909
mp 964 989 990
mp 959 960 991
intro 992
dne 993
intro 994
intro 995
gen 996
gen 997
mp 946 955 998
intro 999
mp 949 950 1000
intro 1001
mp 908 910 1002
intro 1003
mp 854 855 1004
= 169 519
imp 1006 89
all 1007
imp 1008 89
* 168 740
s 1010
= 7 1011
imp 1012 89
all 1013
imp 1014 89
v n11
* 1 1011
+ 1017 5
= 1016 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1015 1023
imp 1024 89
imp 1025 264
imp 1009 1026
all 1027
all 1028
s 512
= 169 1030
imp 1031 89
all 1032
imp 1033 89
+ 519 17
s 1035
* 1036 112
s 1037
= 7 1038
imp 1039 89
all 1040
imp 1041 89
* 1 1038
+ 1043 5
= 127 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
imp 1042 1049
imp 1050 89
imp 816 1051
imp 1034 1052
all 1053
all 1054
imp 1055 89
imp 1029 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
= 169 690
imp 1065 89
all 1066
imp 1067 89
* 168 1016
s 1069
= 7 1070
imp 1071 89
all 1072
imp 1073 89
v n12
* 1 1070
+ 1076 5
= 1075 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1074 1082
imp 1083 89
imp 1084 264
imp 1068 1085
all 1086
all 1087
s 519
= 169 1089
imp 1090 89
all 1091
imp 1092 89
+ 690 17
s 1094
* 1095 112
s 1096
= 7 1097
imp 1098 89
all 1099
imp 1100 89
* 1 1097
+ 1102 5
= 127 1103
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
imp 1101 1108
imp 1109 89
imp 749 1110
imp 1093 1111
all 1112
all 1113
imp 1114 89
imp 1088 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
* 561 512
s 1124
= 7 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 5
= 519 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
all 1139
imp 699 89
all 1141
imp 1142 89
= 733 257
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 246 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
all 1153
spec 274 364 909
spec 1154 127 1155
spec 1143 17 1156
= 169 733
imp 1158 89
all 1159
imp 1160 89
* 168 1075
s 1162
= 7 1163
imp 1164 89
all 1165
imp 1166 89
v n13
* 1 1163
+ 1169 5
= 1168 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1167 1175
imp 1176 89
imp 1177 264
imp 1161 1178
all 1179
all 1180
s 690
= 169 1182
imp 1183 89
all 1184
imp 1185 89
+ 733 17
s 1187
* 1188 112
s 1189
= 7 1190
imp 1191 89
all 1192
imp 1193 89
* 1 1190
+ 1195 5
= 127 1196
imp 1197 89
all 1198
imp 1199 89
imp 1200 89
imp 1194 1201
imp 1202 89
imp 1025 1203
imp 1186 1204
all 1205
all 1206
imp 1207 89
imp 1181 1208
imp 1209 89
imp 1210 89
all 1211
imp 1212 89
imp 1213 89
all 1214
imp 1215 89
+ 519 512
s 1217
* 1218 5
s 1219
= 665 1220
imp 1221 89
all 1222
imp 1223 89
* 1 1220
+ 1225 112
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1224 1231
imp 1232 89
+ 733 690
= 169 1234
imp 1235 89
all 1236
imp 1237 89
imp 528 264
imp 1238 1239
all 1240
all 1241
imp 1242 89
imp 1233 1243
imp 1244 89
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
+ 690 519
s 1251
* 1252 5
s 1253
= 665 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 112
= 17 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
+ 740 733
= 169 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 700
all 1273
all 1274
imp 1275 89
imp 1267 1276
imp 1277 89
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 683 817
all 1285
all 1286
imp 1287 89
imp 679 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1293 89
all 1294
imp 1295 89
all 1296
+ 127 112
= 740 692
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 689 1303
imp 1304 89
imp 1305 264
imp 683 1306
all 1307
all 1308
imp 1309 89
imp 679 1310
imp 1311 89
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
all 1316
imp 1317 89
all 1318
all 1319
spec 715 17 909
spec 1320 5 1321
spec 1297 1298 1322
spec 1284 1 1323
= 169 740
imp 1325 89
all 1326
imp 1327 89
* 168 1168
s 1329
= 7 1330
imp 1331 89
all 1332
imp 1333 89
v n14
* 1 1330
+ 1336 5
= 1335 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1334 1342
imp 1343 89
imp 1344 264
imp 1328 1345
all 1346
all 1347
s 733
= 169 1349
imp 1350 89
all 1351
imp 1352 89
+ 740 17
s 1354
* 1355 112
s 1356
= 7 1357
imp 1358 89
all 1359
imp 1360 89
* 1 1357
+ 1362 5
= 127 1363
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
imp 1361 1368
imp 1369 89
imp 1084 1370
imp 1353 1371
all 1372
all 1373
imp 1374 89
imp 1348 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
= 169 1016
imp 1384 89
all 1385
imp 1386 89
* 168 1335
s 1388
= 7 1389
imp 1390 89
all 1391
imp 1392 89
v n15
* 1 1389
+ 1395 5
= 1394 1396
imp 1397 89
all 1398
imp 1399 89
imp 1400 89
imp 1393 1401
imp 1402 89
imp 1403 264
imp 1387 1404
all 1405
all 1406
s 740
= 169 1408
imp 1409 89
all 1410
imp 1411 89
+ 1016 17
s 1413
* 1414 112
s 1415
= 7 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 5
= 127 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1177 1429
imp 1412 1430
all 1431
all 1432
imp 1433 89
imp 1407 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
= 364 257
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 246 1447
imp 1448 89
imp 1344 1449
imp 1328 1450
all 1451
all 1452
= 364 1363
imp 1454 89
all 1455
imp 1456 89
imp 1457 89
imp 1361 1458
imp 1459 89
imp 1084 1460
imp 1353 1461
all 1462
all 1463
imp 1464 89
imp 1453 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
spec 1440 5 909
spec 1468 1 909
= 665 1268
imp 1473 89
all 1474
imp 1475 89
* 222 519
s 1477
= 7 1478
imp 1479 89
all 1480
imp 1481 89
* 1 1478
+ 1483 5
= 690 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1482 1489
imp 1490 89
imp 1491 624
imp 1476 1492
+ 1016 740
= 169 1494
imp 1495 89
all 1496
imp 1497 89
imp 816 883
imp 1498 1499
all 1500
spec 1501 5 909
spec 1493 1 1502
+ 733 1
= 1504 1234
imp 1505 89
all 1506
imp 1507 89
= 665 740
imp 1509 89
all 1510
imp 1511 89
+ 740 1
= 1513 5
imp 1514 89
all 1515
imp 1516 89
imp 1517 972
imp 1512 1518
spec 985 690 986
spec 1519 1251 1520
mp 1161 1521 909
= 1251 1251
spec 1506 519 909
refl 1251
law 1525
mp 1523 1524 1526
intro 1527
mp 1508 1522 1528
mp 1238 1503 1529
* 222 1168
s 1531
= 7 1532
imp 1533 89
all 1534
imp 1535 89
* 1 1532
+ 1537 5
= 1335 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
imp 1545 1491
imp 1512 1546
imp 1403 816
imp 1387 1548
all 1549
spec 1550 5 909
spec 1547 1 1551
mp 1161 1552 909
mp 1177 1553 909
mp 528 1530 1554
intro 1555
intro 1556
gen 1557
gen 1558
mp 1181 909 1559
= 5 519
imp 1561 89
* 1188 512
s 1563
= 7 1564
imp 1565 89
all 1566
imp 1567 89
* 1 1564
+ 1569 5
= 519 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
imp 1568 1575
imp 1576 89
+ 1188 1
= 1578 1234
imp 1579 89
all 1580
imp 1581 89
+ 740 112
s 1583
+ 1584 1
= 1585 1268
imp 1586 89
all 1587
imp 1588 89
* 1584 519
s 1590
= 7 1591
imp 1592 89
all 1593
imp 1594 89
* 1 1591
+ 1596 5
= 690 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
imp 1595 1602
imp 1603 89
* 1584 127
s 1605
= 7 1606
imp 1607 89
all 1608
imp 1609 89
* 1 1606
+ 1611 5
= 364 1612
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
imp 1610 1617
imp 1618 89
imp 1604 1619
imp 1589 1620
+ 690 5
spec 1501 1622 909
spec 1621 1 1623
= 1585 5
imp 1625 89
all 1626
imp 1627 89
+ 519 690
= 1 1234
+ 1 733
= 1504 1631
spec 15 690 909
spec 1632 519 1633
subst 1630 1251 1629 1634 1526
+ 733 740
= 7 1636
imp 1637 89
all 1638
imp 1639 89
+ 5 690
= 1 1187
spec 1632 5 1633
refl 1622
law 1644
subst 1642 1622 1641 1643 1645
= 1504 733
imp 1647 89
all 1648
imp 1649 89
= 665 733
imp 1651 89
all 1652
imp 1653 89
+ 112 740
s 1655
+ 1656 1
+ 733 5
= 1657 1658
imp 1659 89
all 1660
imp 1661 89
imp 1517 1662
imp 1654 1663
= 562 740
imp 1665 89
all 1666
imp 1667 89
+ 740 5
= 722 1669
imp 1670 89
all 1671
imp 1672 89
imp 108 1673
imp 1668 1674
all 1675
+ 563 1
= 1677 112
imp 1678 89
all 1679
imp 1680 89
+ 826 1
= 1682 135
imp 1683 89
all 1684
imp 1685 89
imp 108 1686
imp 1681 1687
all 1688
all 1689
spec 731 5 909
spec 1690 519 1691
spec 1676 690 1692
spec 1664 690 1693
mp 1068 1694 909
spec 92 690 909
mp 1650 1695 1696
subst 1640 1641 1622 1646 1697
subst 1628 1629 1251 1635 1698
mp 1582 1624 1699
* 222 1016
s 1701
= 7 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 5
= 1075 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
imp 1715 1604
imp 1654 1716
* 1414 690
s 1718
= 7 1719
imp 1720 89
all 1721
imp 1722 89
* 1 1719
+ 1724 5
= 733 1725
imp 1726 89
all 1727
imp 1728 89
imp 1729 89
imp 1723 1730
imp 1731 89
imp 1177 1732
imp 1328 1733
all 1734
spec 1735 5 909
spec 1717 1 1736
mp 1068 1737 909
mp 1025 1738 909
mp 1577 1700 1739
intro 1740
= 25 690
imp 1742 89
all 1743
imp 1744 89
= 17 1
imp 1746 89
imp 1747 972
imp 121 1748
spec 210 5 909
spec 1749 519 1750
= 665 6
imp 1752 89
all 1753
imp 1754 89
imp 1755 121
spec 306 5 909
spec 1756 519 1757
mp 1186 1758 909
mp 1745 1751 1759
mp 1562 1760 909
mp 1068 1741 1761
mp 1203 909 1762
intro 1763
s 1669
* 1765 127
s 1766
= 169 1767
imp 1768 89
all 1769
imp 1770 89
* 1 1767
+ 1772 17
= 364 1773
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
imp 1771 1778
imp 1779 89
= 1 17
refl 5
law 1782
subst 1781 5 519 909 1783
s 1268
* 1785 127
s 1786
= 7 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 5
= 364 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
* 1182 740
s 1801
= 7 1802
imp 1803 89
all 1804
imp 1805 89
* 1 1802
+ 1807 5
= 1016 1808
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1806 1813
imp 1814 89
= 1677 1802
imp 1816 89
all 1817
imp 1818 89
+ 1807 364
= 1016 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1819 1825
imp 1826 89
+ 1030 1
* 1349 1016
s 1829
= 1828 1830
imp 1831 89
all 1832
imp 1833 89
* 1 1830
+ 1835 512
= 1075 1836
imp 1837 89
all 1838
imp 1839 89
imp 1840 89
imp 1834 1841
imp 1842 89
= 7 1830
imp 1844 89
all 1845
imp 1846 89
+ 1835 5
= 1075 1848
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
imp 1847 1853
imp 1854 89
= 364 1
imp 1855 1856
imp 1843 1857
* 1408 1075
s 1859
= 169 1860
imp 1861 89
all 1862
imp 1863 89
* 1 1860
+ 1865 17
= 1168 1866
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
imp 1864 1871
imp 1872 89
= 7 1860
imp 1874 89
all 1875
imp 1876 89
+ 1865 5
= 1168 1878
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
imp 1877 1883
imp 1884 89
imp 1885 104
imp 1873 1886
all 1887
= 169 1532
imp 1889 89
all 1890
imp 1891 89
+ 1537 17
= 1335 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 1545 104
imp 1900 1901
all 1902
all 1903
= 1394 462
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 460 1909
imp 1910 89
= 1394 617
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 616 1916
imp 1917 89
imp 1918 104
imp 1911 1919
all 1920
all 1921
all 1922
spec 630 740 909
spec 1923 733 1924
spec 1904 519 1925
spec 1888 127 1926
spec 1858 1 1927
mp 1827 1928 909
* 6 1016
s 1930
= 169 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 17
= 1075 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
subst 1944 5 519 909 909
mp 1815 1929 1945
subst 1800 127 1 1946 909
subst 1780 519 5 1784 1947
mp 1203 909 1948
intro 1949
mp 1562 1764 1950
intro 1951
dne 1952
intro 1953
intro 1954
gen 1955
gen 1956
mp 1207 1560 1957
intro 1958
mp 1210 1472 1959
intro 1960
mp 1470 1471 1961
intro 1962
intro 1963
mp 1242 909 909
intro 1965
intro 1966
mp 1244 909 1967
intro 1968
dne 1969
mp 1242 1964 1970
intro 1971
mp 1233 909 909
intro 1973
intro 1974
mp 1244 909 1975
intro 1976
dne 1977
mp 1233 1972 1978
intro 1979
mp 1245 1980 909
mp 1442 909 1981
intro 1982
gen 1983
mp 1247 909 1984
intro 1985
dne 1986
mp 1383 909 1987
intro 1988
gen 1989
mp 1250 1324 1990
intro 1991
dne 1992
mp 1216 909 1993
intro 1994
gen 1995
mp 1140 1157 1996
intro 1997
dne 1998
intro 1999
mp 774 909 909
intro 2001
intro 2002
mp 776 909 2003
intro 2004
dne 2005
mp 774 2000 2006
intro 2007
mp 753 909 909
intro 2009
intro 2010
mp 776 909 2011
intro 2012
dne 2013
mp 753 2008 2014
intro 2015
mp 777 2016 909
mp 1123 909 2017
intro 2018
gen 2019
mp 779 909 2020
intro 2021
dne 2022
mp 1064 909 2023
intro 2024
gen 2025
mp 782 909 2026
intro 2027
dne 2028
intro 2029
gen 2030
mp 801 1005 2031
gen 2032
gen 2033
gen 2034
gen 2035
gen 2036
intro 2037
+ 561 17
+ 2039 1
= 2040 135
imp 2041 89
all 2042
imp 2043 89
= 722 2039
imp 2045 89
all 2046
imp 2047 89
+ 364 112
s 2049
+ 2050 1
+ 563 112
= 2051 2052
imp 2053 89
all 2054
imp 2055 89
+ 2052 1
= 2057 5
imp 2058 89
all 2059
imp 2060 89
= 2051 5
imp 2062 89
all 2063
imp 2064 89
imp 2061 2065
imp 2056 2066
+ 512 127
s 2068
+ 2069 1
= 2070 17
imp 2071 89
all 2072
imp 2073 89
= 2070 5
imp 2075 89
all 2076
imp 2077 89
imp 108 2078
imp 2074 2079
all 2080
+ 222 5
s 135
spec 125 2083 909
spec 2081 2082 2084
spec 2067 25 2085
= 2083 2082
= 721 1
imp 2088 2065
spec 110 2083 909
spec 2089 2082 2090
= 1 2039
s 128
= 562 2093
spec 11 112 909
spec 2094 5 2095
refl 2082
law 2097
subst 2092 2082 2083 2096 2098
mp 2087 2091 2099
mp 2048 2086 2100
= 1677 127
imp 2102 89
all 2103
imp 2104 89
+ 127 5
= 2057 2106
imp 2107 89
all 2108
imp 2109 89
imp 121 2110
imp 2105 2111
= 1828 364
imp 2113 89
all 2114
imp 2115 89
+ 1030 17
+ 2117 1
= 2118 475
imp 2119 89
all 2120
imp 2121 89
imp 108 2122
imp 2116 2123
all 2124
+ 1089 1
= 2126 112
imp 2127 89
all 2128
imp 2129 89
+ 1089 17
+ 2131 1
= 2132 135
imp 2133 89
all 2134
imp 2135 89
imp 108 2136
imp 2130 2137
all 2138
all 2139
spec 144 222 909
spec 2140 17 2141
spec 2125 5 2142
spec 2112 1 2143
mp 720 2144 909
mp 108 2145 909
mp 2044 2101 2146
intro 2147
intro 2148
gen 2149
gen 2150
gen 2151
gen 2152
mp 732 2038 2153
intro 2154
imp 363 322
imp 283 2156
all 2157
+ 825 1
= 2159 5
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 89
imp 283 2167
imp 2168 89
imp 2169 89
all 2170
+ 512 112
+ 2172 1
= 2173 5
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
imp 325 2178
imp 2179 89
imp 2180 89
imp 283 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
spec 335 113 909
spec 2186 5 2187
* 563 5
s 2189
= 562 2190
imp 2191 89
all 2192
imp 2193 89
* 1 2190
+ 2195 127
= 17 2196
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
imp 2194 2201
imp 2202 89
imp 1009 817
all 2204
all 2205
imp 2206 89
imp 2203 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
imp 699 650
imp 683 2216
all 2217
all 2218
imp 2219 89
all 2220
+ 364 1
= 2222 5
imp 2223 89
all 2224
imp 2225 89
= 8 364
imp 2227 89
all 2228
imp 2229 89
imp 2230 322
imp 283 2231
all 2232
+ 512 1
= 2234 5
imp 2235 89
all 2236
imp 2237 89
imp 816 650
imp 1009 2239
all 2240
all 2241
imp 2242 89
all 2243
imp 2244 89
imp 2238 2245
imp 2233 2246
imp 283 2247
+ 519 1
= 2249 5
imp 2250 89
all 2251
imp 2252 89
imp 749 650
imp 511 2254
all 2255
all 2256
imp 2257 89
all 2258
imp 2259 89
imp 2253 2260
imp 325 2261
imp 283 2262
all 2263
+ 690 1
= 2265 5
imp 2266 89
all 2267
imp 2268 89
= 1016 521
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 518 2274
imp 2275 89
imp 2276 650
imp 511 2277
all 2278
all 2279
imp 2280 89
all 2281
imp 2282 89
imp 2269 2283
imp 325 2284
imp 283 2285
all 2286
all 2287
spec 663 127 909
spec 2288 112 2289
spec 2264 17 2290
spec 2248 1 2291
mp 283 2292 909
mp 2158 2293 909
= 2222 825
imp 2295 89
all 2296
imp 2297 89
= 2234 2172
imp 2299 89
all 2300
imp 2301 89
imp 2177 2238
imp 2302 2303
= 2249 17
imp 2305 89
all 2306
imp 2307 89
imp 108 2253
imp 2308 2309
all 2310
spec 125 127 909
spec 2311 2106 2312
spec 2304 1 2313
= 2106 2106
spec 2296 5 909
refl 2106
law 2317
mp 2315 2316 2318
intro 2319
mp 2298 2314 2320
mp 2163 2321 909
mp 2226 2294 2322
* 1030 5
s 2324
= 1677 2325
imp 2326 89
all 2327
imp 2328 89
* 1 2325
+ 2330 364
= 17 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2329 2336
imp 2337 89
imp 1068 750
all 2339
all 2340
imp 2341 89
imp 2338 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
* 563 112
s 2351
= 562 2352
imp 2353 89
all 2354
imp 2355 89
* 1 2352
+ 2357 127
= 5 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2356 2363
imp 2364 89
= 127 876
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 874 2370
imp 2371 89
= 112 876
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 874 2377
imp 2378 89
imp 2372 2379
imp 1009 2380
all 2381
all 2382
imp 2383 89
imp 2365 2384
imp 2385 89
imp 2386 89
all 2387
imp 2230 416
imp 283 2389
all 2390
= 8 512
imp 2392 89
all 2393
imp 2394 89
imp 2395 497
imp 283 2396
all 2397
* 1030 127
s 2399
= 169 2400
imp 2401 89
all 2402
imp 2403 89
* 1 2400
+ 2405 17
= 5 2406
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
imp 2404 2411
imp 2412 89
= 364 521
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 518 2418
imp 2419 89
imp 2420 535
imp 1068 2421
all 2422
all 2423
imp 2424 89
imp 2413 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 318 2430
imp 2398 2431
imp 493 2432
imp 318 368
imp 283 2434
all 2435
= 169 384
imp 2437 89
all 2438
imp 2439 89
* 1 384
+ 2441 17
= 5 2442
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 2440 2447
imp 2448 89
= 512 692
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 689 2454
imp 2455 89
= 112 692
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 689 2461
imp 2462 89
imp 2456 2463
imp 511 2464
all 2465
all 2466
imp 2467 89
imp 2449 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 363 2473
imp 2436 2474
imp 359 2475
all 2476
spec 551 1 909
spec 550 5 2478
spec 2477 112 2479
spec 2433 17 2480
mp 279 2481 909
mp 2391 2482 909
= 2173 17
imp 2484 89
all 2485
imp 2486 89
= 113 2172
imp 2488 89
all 2489
imp 2490 89
+ 519 127
= 128 2492
imp 2493 89
all 2494
imp 2495 89
+ 2492 1
= 2497 5
imp 2498 89
all 2499
imp 2500 89
imp 2501 635
imp 2496 2502
= 2222 17
imp 2504 89
all 2505
imp 2506 89
imp 108 2226
imp 2507 2508
all 2509
spec 125 17 909
spec 2510 825 2511
spec 2503 5 2512
+ 17 364
= 2514 825
spec 2489 364 909
+ 1 112
= 113 2517
spec 15 17 909
spec 2518 364 2519
mp 2515 2516 2520
intro 2521
mp 2491 2513 2522
mp 2487 2523 909
mp 117 2483 2524
* 1089 5
s 2526
= 1828 2527
imp 2528 89
all 2529
imp 2530 89
* 1 2527
+ 2532 512
= 17 2533
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
imp 2531 2538
imp 2539 89
imp 1161 1026
all 2541
all 2542
imp 2543 89
imp 2540 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
spec 2550 1 909
imp 816 2379
imp 1009 2554
all 2555
all 2556
imp 2557 89
imp 2365 2558
imp 2559 89
spec 2345 17 909
mp 2365 909 909
= 665 690
imp 2563 89
all 2564
imp 2565 89
* 222 512
s 2567
= 7 2568
imp 2569 89
all 2570
imp 2571 89
* 1 2568
+ 2573 5
= 364 2574
imp 2575 89
all 2576
imp 2577 89
imp 2578 89
imp 2572 2579
imp 2580 89
= 127 2574
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
imp 2572 2586
imp 2587 89
imp 2581 2588
imp 2566 2589
= 364 692
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 689 2595
imp 2596 89
imp 2456 2597
imp 1161 2598
all 2599
spec 2600 5 909
spec 2590 1 2601
mp 1009 2602 909
* 222 733
s 2604
= 7 2605
imp 2606 89
all 2607
imp 2608 89
* 1 2605
+ 2610 5
= 740 2611
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
imp 2609 2616
imp 2617 89
imp 2618 2581
imp 2566 2619
imp 1025 2456
imp 1161 2621
all 2622
spec 2623 5 909
spec 2620 1 2624
mp 1009 2625 909
mp 816 2626 909
mp 2372 2603 2627
intro 2628
intro 2629
gen 2630
gen 2631
mp 2557 2562 2632
intro 2633
mp 2560 2561 2634
intro 2635
mp 2347 2553 2636
intro 2637
intro 2638
mp 2383 909 909
intro 2640
intro 2641
mp 2385 909 2642
intro 2643
dne 2644
mp 2383 2639 2645
intro 2646
intro 2562
intro 2648
mp 2385 909 2649
intro 2650
dne 2651
mp 2365 2647 2652
intro 2653
mp 2386 2654 909
mp 2552 909 2655
intro 2656
gen 2657
mp 2388 2525 2658
intro 2659
dne 2660
mp 2350 909 2661
intro 2662
gen 2663
mp 2221 2323 2664
intro 2665
dne 2666
intro 2667
mp 2163 909 909
intro 2669
intro 2670
mp 2165 909 2671
intro 2672
dne 2673
mp 2163 2668 2674
intro 2675
mp 2158 909 909
intro 2677
intro 2678
mp 2165 909 2679
intro 2680
dne 2681
mp 2158 2676 2682
intro 2683
mp 2166 909 909
intro 2685
intro 2686
mp 2168 909 2687
intro 2688
dne 2689
mp 2166 2684 2690
intro 2691
mp 283 909 909
intro 2693
intro 2694
mp 2168 909 2695
intro 2696
dne 2697
mp 283 2692 2698
intro 2699
mp 2169 2700 909
mp 2215 909 2701
intro 2702
gen 2703
mp 2171 2188 2704
intro 2705
dne 2706
gen 2707
gen 2708
gen 2709
gen 2710
mp 716 2155 2711
intro 2712
imp 699 2379
imp 859 2714
all 2715
all 2716
imp 2717 89
all 2718
imp 2719 89
imp 318 2720
all 2721
= 25 17
imp 2723 89
all 2724
imp 2725 89
spec 2721 5 909
spec 92 5 909
mp 2726 2727 2728
intro 2729
= 169 561
imp 2731 89
all 2732
imp 2733 89
imp 2734 2714
all 2735
all 2736
imp 2737 89
all 2738
imp 2739 89
imp 423 2740
imp 2721 2741
all 2742
imp 824 651
all 2744
all 2745
imp 2746 89
all 2747
imp 2748 89
imp 964 2749
ind 2721
= 0 257
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
imp 246 2756
imp 2757 89
imp 883 2758
imp 824 2759
all 2760
all 2761
spec 2747 0 909
mp 2762 2763 998
intro 2764
intro 2765
mp 2750 2751 2766
mp 318 909 909
imp 816 535
imp 787 2769
all 2770
all 2771
imp 2772 89
all 2773
imp 2774 89
= 519 2574
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
imp 2572 2780
imp 2781 89
imp 2782 89
all 2783
spec 1143 5 1156
imp 749 2463
imp 1034 2786
all 2787
all 2788
imp 2789 89
all 2790
imp 2791 89
* 561 364
s 2793
= 169 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 17
= 5 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
imp 2597 2463
imp 683 2808
all 2809
all 2810
imp 2811 89
imp 2807 2812
imp 2813 89
imp 2814 89
all 2815
= 216 364
imp 2817 89
all 2818
imp 2819 89
= 59 512
imp 2821 89
all 2822
imp 2823 89
imp 2230 2824
imp 283 2825
all 2826
* 563 512
s 2828
= 169 2829
imp 2830 89
all 2831
imp 2832 89
* 1 2829
+ 2834 17
= 5 2835
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
imp 2833 2840
imp 2841 89
= 512 809
imp 2843 89
all 2844
imp 2845 89
imp 2846 89
imp 807 2847
imp 2848 89
= 112 809
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
imp 807 2854
imp 2855 89
imp 2849 2856
imp 1009 2857
all 2858
all 2859
imp 2860 89
imp 2842 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2230 2866
imp 2827 2867
imp 2820 2868
= 216 512
imp 2870 89
all 2871
imp 2872 89
= 59 519
imp 2874 89
all 2875
imp 2876 89
imp 318 2877
imp 283 2878
all 2879
= 169 1478
imp 2881 89
all 2882
imp 2883 89
+ 1483 17
= 5 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2884 2890
imp 2891 89
= 519 742
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
imp 739 2897
imp 2898 89
= 112 742
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
imp 739 2904
imp 2905 89
imp 2899 2906
imp 511 2907
all 2908
all 2909
imp 2910 89
imp 2892 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2395 2916
imp 2880 2917
imp 2873 2918
all 2919
= 690 521
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
imp 518 2925
imp 2926 89
imp 2927 535
imp 511 2928
all 2929
all 2930
imp 2931 89
imp 507 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 318 2937
imp 500 2938
imp 493 2939
all 2940
all 2941
spec 551 5 909
spec 2942 112 2943
spec 2920 17 2944
spec 2869 1 2945
mp 359 2946 909
= 8 519
imp 2948 89
all 2949
imp 2950 89
imp 2951 2824
imp 283 2952
spec 2953 1 909
mp 283 2954 909
= 128 512
imp 2956 89
all 2957
imp 2958 89
= 25 364
imp 2960 89
all 2961
imp 2962 89
imp 2226 108
imp 2963 2964
spec 125 1 909
spec 124 112 2966
spec 2965 364 2967
mp 363 2968 909
mp 2959 2969 909
mp 2395 2955 2970
intro 2971
intro 2972
gen 2973
mp 371 2947 2974
= 2249 127
imp 2976 89
all 2977
imp 2978 89
imp 2269 108
imp 1745 2980
spec 124 512 2966
spec 2981 112 2982
* 561 519
s 2984
= 7 2985
imp 2986 89
all 2987
imp 2988 89
* 1 2985
+ 2990 5
= 690 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2989 2996
imp 2997 89
= 8 690
imp 2999 89
all 3000
imp 3001 89
imp 2998 3002
= 8 733
imp 3004 89
all 3005
imp 3006 89
imp 816 3007
all 3008
= 740 257
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 246 3014
imp 3015 89
= 8 740
imp 3017 89
all 3018
imp 3019 89
imp 3016 3020
all 3021
all 3022
spec 556 512 909
spec 3023 364 3024
spec 3009 17 3025
spec 3003 1 3026
mp 2782 3027 909
mp 2951 2983 3028
mp 2979 3029 909
mp 363 2975 3030
imp 1025 2856
imp 1093 3032
all 3033
all 3034
imp 3035 89
all 3036
imp 3037 89
spec 3036 1 909
= 5 364
imp 3040 89
= 665 519
imp 3042 89
all 3043
imp 3044 89
* 222 690
s 3046
= 7 3047
imp 3048 89
all 3049
imp 3050 89
* 1 3047
+ 3052 5
= 512 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3051 3058
imp 3059 89
= 127 3053
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3051 3065
imp 3066 89
imp 3060 3067
imp 3045 3068
= 364 742
imp 3070 89
all 3071
imp 3072 89
imp 3073 89
imp 739 3074
imp 3075 89
imp 2899 3076
imp 1068 3077
all 3078
spec 3079 5 909
spec 3069 1 3080
mp 683 3081 909
* 222 740
s 3083
= 7 3084
imp 3085 89
all 3086
imp 3087 89
* 1 3084
+ 3089 5
= 1016 3090
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
imp 3088 3095
imp 3096 89
imp 3097 3060
imp 3045 3098
imp 1084 2899
imp 1068 3100
all 3101
spec 3102 5 909
spec 3099 1 3103
mp 683 3104 909
mp 749 3105 909
mp 2597 3082 3106
intro 3107
= 25 512
imp 3109 89
all 3110
imp 3111 89
spec 1749 364 1750
spec 1756 364 1757
mp 1034 3114 909
mp 3112 3113 3115
mp 3041 3116 909
mp 683 3108 3117
mp 2463 909 3118
intro 3119
* 6 690
s 3121
= 169 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 17
= 127 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
subst 1781 5 364 909 1783
* 1030 733
s 3137
= 7 3138
imp 3139 89
all 3140
imp 3141 89
* 1 3138
+ 3143 5
= 740 3144
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
imp 3142 3149
imp 3150 89
* 1089 690
s 3152
= 7 3153
imp 3154 89
all 3155
imp 3156 89
* 1 3153
+ 3158 5
= 127 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3157 3164
imp 3165 89
= 562 3138
imp 3167 89
all 3168
imp 3169 89
+ 3143 127
= 740 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3170 3176
imp 3177 89
* 1089 740
s 3179
= 1677 3180
imp 3181 89
all 3182
imp 3183 89
* 1 3180
+ 3185 364
= 1016 3186
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 3184 3191
imp 3192 89
= 7 3180
imp 3194 89
all 3195
imp 3196 89
+ 3185 5
= 1016 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3197 3203
imp 3204 89
= 127 1
imp 3205 3206
imp 3193 3207
* 1182 1016
s 3209
= 169 3210
imp 3211 89
all 3212
imp 3213 89
* 1 3210
+ 3215 17
= 1075 3216
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
imp 3214 3221
imp 3222 89
= 7 3210
imp 3224 89
all 3225
imp 3226 89
+ 3215 5
= 1075 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3227 3233
imp 3234 89
imp 3235 104
imp 3223 3236
all 3237
* 222 1075
s 3239
= 169 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 17
= 1168 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
= 7 3240
imp 3254 89
all 3255
imp 3256 89
+ 3245 5
= 1168 3258
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
imp 3257 3263
imp 3264 89
imp 3265 104
imp 3253 3266
all 3267
all 3268
= 1335 462
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
imp 460 3274
imp 3275 89
= 1335 617
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 616 3281
imp 3282 89
imp 3283 104
imp 3276 3284
all 3285
all 3286
all 3287
spec 630 733 909
spec 3288 690 3289
spec 3269 364 3290
spec 3238 112 3291
spec 3208 1 3292
mp 3178 3293 909
mp 3151 3294 909
subst 3166 112 1 3295 909
intro 3296
* 6 740
s 3298
= 169 3299
imp 3300 89
all 3301
imp 3302 89
* 1 3299
+ 3304 17
= 1016 3305
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
imp 3303 3310
imp 3311 89
= 1 512
refl 364
law 3314
subst 3313 364 5 3136 3315
subst 3312 5 364 3316 909
mp 3151 3297 3317
subst 3135 364 5 3136 3318
mp 2463 909 3319
intro 3320
mp 3041 3120 3321
intro 3322
dne 3323
intro 3324
intro 3325
gen 3326
gen 3327
mp 2789 3039 3328
intro 3329
intro 3330
mp 2811 909 909
intro 3332
intro 3333
mp 2813 909 3334
intro 3335
dne 3336
mp 2811 3331 3337
intro 3338
mp 2807 909 909
intro 3340
intro 3341
mp 2813 909 3342
intro 3343
dne 3344
mp 2807 3339 3345
intro 3346
mp 2814 3347 909
mp 3038 909 3348
intro 3349
gen 3350
mp 2816 3031 3351
intro 3352
dne 3353
mp 2792 909 3354
intro 3355
gen 3356
mp 2784 2785 3357
intro 3358
dne 3359
mp 2775 909 3360
intro 3361
gen 3362
mp 2719 2768 3363
intro 3364
dne 3365
intro 3366
= 25 168
imp 3368 89
all 3369
imp 3370 89
imp 186 108
imp 3371 3372
spec 124 193 2966
spec 3373 17 3374
spec 102 1 909
mp 102 3375 3376
mp 423 3377 909
mp 318 3367 3378
intro 3379
intro 3380
gen 3381
mp 2743 2767 3382
mp 2722 2730 3383
intro 3384
intro 3385
intro 3386
gen 3387
gen 3388
gen 3389
gen 3390
mp 664 2713 3391
intro 3392
+ 470 5
= 3394 364
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 616 3399
imp 3400 89
+ 470 17
= 3402 364
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
imp 460 3407
imp 3408 89
= 665 2794
imp 3410 89
all 3411
imp 3412 89
* 2794 1
+ 3414 112
= 3415 512
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
imp 3413 3420
imp 3421 89
= 7 2794
imp 3423 89
all 3424
imp 3425 89
+ 3414 5
= 3427 512
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3426 3432
imp 3433 89
imp 3434 1746
imp 3422 3435
* 2829 1
+ 3437 17
= 3438 519
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 2833 3443
imp 3444 89
= 7 2829
imp 3446 89
all 3447
imp 3448 89
+ 3437 5
= 3450 519
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 104
imp 3445 3458
all 3459
= 587 690
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
imp 586 3465
imp 3466 89
= 228 690
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 226 3472
imp 3473 89
imp 3474 104
imp 3467 3475
all 3476
all 3477
spec 606 127 909
spec 3478 241 3479
spec 3460 5 3480
spec 3436 1 3481
+ 2799 5
= 512 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3426 3488
imp 3489 89
imp 3490 3434
* 514 1
+ 3492 5
= 3493 519
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
imp 518 3498
imp 3499 89
imp 528 3500
all 3501
= 248 690
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
imp 246 3507
imp 3508 89
imp 866 3509
all 3510
all 3511
spec 611 127 909
spec 3512 112 3513
spec 3502 17 3514
spec 3491 5 3515
mp 469 3516 909
mp 3409 3482 3517
spec 3491 1 3515
mp 624 3519 909
mp 3401 3518 3520
intro 3521
intro 3522
gen 3523
gen 3524
gen 3525
gen 3526
gen 3527
mp 631 3393 3528
intro 3529
mp 246 909 909
intro 3531
intro 3532
mp 263 909 3533
intro 3534
dne 3535
mp 246 909 3536
mp 261 909 909
intro 3538
intro 3539
mp 263 909 3540
intro 3541
dne 3542
spec 3404 1 909
* 428 5
+ 3545 17
= 3546 1
= 1 364
refl 127
law 3549
subst 3548 127 257 909 3550
= 3546 42
= 470 461
spec 66 242 909
spec 3553 1 3554
refl 248
law 3556
subst 3552 247 256 3555 3557
subst 3547 257 127 3551 3558
mp 249 3544 3559
intro 3560
mp 3406 909 3561
intro 3562
gen 3563
mp 260 3543 3564
intro 3565
dne 3566
mp 252 3537 3567
intro 3568
intro 3569
gen 3570
gen 3571
gen 3572
gen 3573
mp 612 3530 3574
intro 3575
imp 573 89
all 3577
= 112 17
+ 568 17
= 569 3580
+ 1 127
= 3582 2517
= 127 112
imp 3583 3584
+ 1 364
= 3586 13
= 364 5
imp 3587 3588
all 3589
spec 46 112 909
spec 3590 17 3591
spec 3585 568 3592
* 563 17
+ 3594 127
= 3595 1
= 512 1
* 563 1
+ 3598 112
+ 3594 112
= 3599 3600
= 1 5
imp 318 1746
imp 121 3603
spec 214 5 909
spec 3604 1 3605
= 665 563
imp 3607 89
all 3608
imp 3609 89
= 562 1030
imp 3611 89
all 3612
imp 3613 89
+ 2189 112
= 3615 512
+ 3598 127
= 3617 512
imp 3618 204
imp 3616 3619
imp 3614 3620
= 1677 1089
imp 3622 89
all 3623
imp 3624 89
+ 2324 127
= 3626 519
* 1030 1
+ 3628 364
= 3629 519
imp 3630 204
imp 3627 3631
imp 3625 3632
all 3633
= 1828 1182
imp 3635 89
all 3636
imp 3637 89
+ 2526 364
= 3639 690
* 1089 1
+ 3641 17
= 3642 690
imp 3643 204
imp 3640 3644
imp 3638 3645
all 3646
all 3647
= 562 1349
imp 3649 89
all 3650
imp 3651 89
* 1182 5
+ 3653 112
= 3654 733
* 1182 1
+ 3656 17
= 3657 733
imp 3658 204
imp 3655 3659
imp 3652 3660
all 3661
all 3662
all 3663
= 569 740
= 572 740
imp 3666 204
imp 3665 3667
imp 567 3668
all 3669
all 3670
all 3671
all 3672
spec 581 364 909
spec 3673 127 3674
spec 3664 17 3675
spec 3648 112 3676
spec 3634 1 3677
spec 3621 5 3678
mp 3610 3679 909
mp 573 3680 909
mp 570 3681 909
mp 108 3606 3682
= 1677 1030
imp 3684 89
all 3685
imp 3686 89
= 3595 512
= 3599 512
imp 3689 318
imp 3688 3690
imp 3687 3691
= 1828 1089
imp 3693 89
all 3694
imp 3695 89
+ 2324 364
= 3697 519
+ 3628 127
= 3699 519
imp 3700 204
imp 3698 3701
imp 3696 3702
all 3703
= 2126 1182
imp 3705 89
all 3706
imp 3707 89
+ 2526 512
= 3709 690
imp 3710 3644
imp 3708 3711
all 3712
all 3713
spec 3664 112 3675
spec 3714 17 3715
spec 3704 5 3716
spec 3692 1 3717
mp 567 3718 909
mp 570 3719 909
mp 573 3720 909
mp 204 3683 3721
subst 1781 5 1 3722 1783
refl 1
law 3724
subst 3602 1 5 3723 3725
refl 3580
law 3727
subst 3601 5 1 3726 3728
= 1 3615
refl 572
law 3731
subst 3730 572 364 909 3732
subst 3597 572 3580 3729 3733
subst 3596 364 3580 3734 909
mp 3581 3593 3735
mp 3579 909 3736
intro 3737
gen 3738
mp 3578 909 3739
intro 3740
dne 3741
mp 37 909 3742
intro 3743
gen 3744
mp 590 909 3745
intro 3746
dne 3747
intro 3748
mp 598 909 909
intro 3750
intro 3751
mp 600 909 3752
intro 3753
dne 3754
mp 598 3749 3755
intro 3756
mp 226 909 909
intro 3758
intro 3759
mp 600 909 3760
intro 3761
dne 3762
mp 226 3757 3763
intro 3764
mp 601 3765 909
intro 3766
mp 591 909 909
intro 3768
intro 3769
mp 593 909 3770
intro 3771
dne 3772
mp 591 3767 3773
intro 3774
mp 586 909 909
intro 3776
intro 3777
mp 593 909 3778
intro 3779
dne 3780
mp 586 3775 3781
intro 3782
mp 594 3783 909
intro 3784
intro 3785
gen 3786
gen 3787
gen 3788
gen 3789
mp 607 3576 3790
intro 3791
s 3595
+ 3793 1
= 3794 3595
imp 3795 89
all 3796
imp 3797 89
spec 181 569 909
+ 3615 1
= 3800 3595
imp 3801 89
all 3802
imp 3803 89
= 3794 3615
imp 3805 89
all 3806
imp 3807 89
* 1030 112
+ 3809 364
s 3810
+ 3811 1
* 1030 17
+ 3813 127
= 3812 3814
imp 3815 89
all 3816
imp 3817 89
+ 3814 1
= 3819 5
imp 3820 89
all 3821
imp 3822 89
= 3812 5
imp 3824 89
all 3825
imp 3826 89
imp 3823 3827
imp 3818 3828
* 1089 127
+ 3830 512
s 3831
+ 3832 1
= 3833 17
imp 3834 89
all 3835
imp 3836 89
= 3833 5
imp 3838 89
all 3839
imp 3840 89
imp 108 3841
imp 3837 3842
all 3843
s 569
spec 125 3845 909
spec 3844 572 3846
spec 3829 569 3847
+ 3594 563
+ 3849 1
= 3850 3615
imp 3851 89
all 3852
imp 3853 89
= 3794 3849
imp 3855 89
all 3856
imp 3857 89
+ 3809 1030
= 3812 3859
imp 3860 89
all 3861
imp 3862 89
+ 3859 1
= 3864 5
imp 3865 89
all 3866
imp 3867 89
imp 3868 3827
imp 3863 3869
+ 568 561
spec 3844 3871 3846
spec 3870 572 3872
+ 3594 561
+ 3874 1
= 3875 3849
imp 3876 89
all 3877
imp 3878 89
= 3794 3874
imp 3880 89
all 3881
imp 3882 89
+ 3809 563
= 3812 3884
imp 3885 89
all 3886
imp 3887 89
+ 3884 1
= 3889 5
imp 3890 89
all 3891
imp 3892 89
imp 3893 3827
imp 3888 3894
+ 568 222
spec 3844 3896 3846
spec 3895 3871 3897
= 3845 3896
= 3793 1
imp 3900 3827
spec 110 3845 909
spec 3901 3896 3902
= 1 3874
addS 568 112
law 3905
refl 3896
law 3907
subst 3904 3896 3845 3906 3908
mp 3899 3903 3909
mp 3883 3898 3910
+ 3594 1
= 3912 3594
imp 3913 89
all 3914
imp 3915 89
+ 3809 1
= 3917 3809
imp 3918 89
all 3919
imp 3920 89
= 1677 5
imp 3922 89
all 3923
imp 3924 89
+ 3809 5
= 3889 3926
imp 3927 89
all 3928
imp 3929 89
imp 3925 3930
imp 3921 3931
+ 3830 1
= 3933 3830
imp 3934 89
all 3935
imp 3936 89
+ 3830 17
+ 3938 1
+ 3830 5
= 3939 3940
imp 3941 89
all 3942
imp 3943 89
imp 108 3944
imp 3937 3945
all 3946
* 1182 364
+ 3948 1
= 3949 112
imp 3950 89
all 3951
imp 3952 89
+ 3948 17
+ 3954 1
= 3955 135
imp 3956 89
all 3957
imp 3958 89
imp 108 3959
imp 3953 3960
all 3961
all 3962
spec 144 568 909
spec 3963 568 3964
spec 3947 222 3965
spec 3932 561 3966
spec 92 568 909
mp 3916 3967 3968
mp 567 3969 909
mp 3879 3911 3970
mp 3858 3873 3971
+ 2189 1
= 3973 3615
imp 3974 89
all 3975
imp 3976 89
= 3850 2189
imp 3978 89
all 3979
imp 3980 89
= 3864 3813
imp 3982 89
all 3983
imp 3984 89
+ 3813 1
= 3986 5
imp 3987 89
all 3988
imp 3989 89
imp 3990 3868
imp 3985 3991
+ 3830 1089
+ 3993 1
= 3994 17
imp 3995 89
all 3996
imp 3997 89
= 3994 5
imp 3999 89
all 4000
imp 4001 89
imp 108 4002
imp 3998 4003
all 4004
spec 125 3871 909
spec 4005 571 4006
spec 3992 572 4007
* 563 168
+ 4009 1
= 4010 2189
imp 4011 89
all 4012
imp 4013 89
= 3850 4009
imp 4015 89
all 4016
imp 4017 89
* 1030 222
= 3864 4019
imp 4020 89
all 4021
imp 4022 89
+ 4019 1
= 4024 5
imp 4025 89
all 4026
imp 4027 89
imp 4028 3868
imp 4023 4029
* 561 6
spec 4005 4031 4006
spec 4030 571 4032
= 3871 4031
= 3849 1
imp 4035 3868
spec 110 3871 909
spec 4036 4031 4037
= 1 4009
mulS 561 5
law 4040
refl 4031
law 4042
subst 4039 4031 3871 4041 4043
mp 4034 4038 4044
mp 4018 4033 4045
= 1677 563
imp 4047 89
all 4048
imp 4049 89
= 1828 1030
imp 4051 89
all 4052
imp 4053 89
= 4024 2324
imp 4055 89
all 4056
imp 4057 89
imp 972 4058
imp 4054 4059
= 2126 1089
imp 4061 89
all 4062
imp 4063 89
* 1089 17
+ 4065 1
= 4066 2526
imp 4067 89
all 4068
imp 4069 89
imp 108 4070
imp 4064 4071
all 4072
+ 1182 1
= 4074 112
imp 4075 89
all 4076
imp 4077 89
* 1182 17
+ 4079 1
= 4080 148
imp 4081 89
all 4082
imp 4083 89
imp 108 4084
imp 4078 4085
all 4086
all 4087
spec 157 561 909
spec 4088 561 4089
spec 4073 6 4090
spec 4060 1 4091
spec 92 561 909
mp 4050 4092 4093
mp 186 4094 909
mp 4014 4046 4095
mp 3981 4008 4096
= 572 572
spec 3975 17 909
mp 4098 4099 3732
intro 4100
mp 3977 4097 4101
mp 3854 3972 4102
mp 3808 3848 4103
= 572 569
= 3615 1
imp 4106 3823
spec 110 572 909
spec 4107 569 4108
= 1 3595
refl 569
law 4111
subst 4110 569 364 909 4112
subst 4106 364 569 4113 909
mp 4105 4109 4114
mp 3804 4104 4115
mp 3798 3799 4116
intro 4117
imp 204 89
spec 559 1 909
spec 558 5 4120
mp 4119 4121 909
mp 186 4118 4122
intro 4123
dne 4124
intro 4125
intro 4126
intro 4127
gen 4128
gen 4129
gen 4130
gen 4131
gen 4132
gen 4133
mp 582 3792 4134
intro 4135
imp 3602 89
spec 210 1 909
spec 209 5 4138
imp 326 318
spec 206 5 909
spec 4140 1 4141
mp 200 4142 909
mp 204 4139 4143
imp 1746 121
spec 110 5 909
spec 4145 1 4146
subst 3602 1 5 909 3725
mp 104 4147 4148
mp 108 909 4149
intro 4150
mp 4137 4144 4151
intro 4152
gen 4153
gen 4154
mp 560 4136 4155
intro 4156
+ 5 256
= 4158 127
spec 2961 256 909
* 5 428
+ 17 4161
= 4162 1
= 25 42
spec 15 5 909
spec 4164 256 4165
subst 4163 257 127 3551 4166
mp 4159 4160 4167
intro 4168
mp 2963 909 4169
intro 4170
gen 4171
mp 260 3543 4172
intro 4173
dne 4174
intro 4175
gen 4176
gen 4177
gen 4178
gen 4179
mp 557 4157 4180
intro 4181
= 7 127
imp 4183 89
all 4184
imp 4185 89
* 6 364
s 4187
* 4188 1
* 2794 17
s 4190
= 4189 4191
imp 4192 89
all 4193
imp 4194 89
imp 4186 4195
all 4196
imp 4197 89
all 4198
imp 204 368
imp 283 4200
all 4201
* 6 512
s 4203
* 4204 1
* 2568 17
s 4206
= 4205 4207
imp 4208 89
all 4209
imp 4210 89
imp 423 4211
all 4212
imp 4213 89
all 4214
imp 4215 89
imp 4202 4216
imp 359 4217
spec 442 17 909
spec 4218 5 4219
mp 493 4220 909
mp 500 4221 909
+ 2799 112
= 5 4223
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
imp 3413 4228
imp 4229 89
imp 699 2463
imp 683 4231
all 4232
all 4233
imp 4234 89
imp 4230 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
s 3545
* 427 364
+ 4242 17
* 4241 4243
+ 364 4244
= 4245 462
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
imp 460 4250
imp 4251 89
* 2829 112
s 4253
* 2828 519
+ 4255 127
* 4254 4256
+ 519 4257
= 4258 521
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
imp 518 4263
imp 4264 89
imp 528 4265
imp 511 4266
all 4267
all 4268
imp 4269 89
imp 4252 4270
imp 4271 89
s 247
* 241 127
+ 4274 5
* 4273 4275
+ 127 4276
spec 4238 4277 909
= 25 427
imp 4279 89
all 4280
imp 4281 89
imp 121 1755
spec 175 5 909
spec 4283 241 4284
= 128 427
imp 4286 89
all 4287
imp 4288 89
= 25 127
imp 4290 89
all 4291
imp 4292 89
= 113 364
imp 4294 89
all 4295
imp 4296 89
imp 2226 121
imp 4297 4298
= 128 17
imp 4300 89
all 4301
imp 4302 89
imp 108 635
imp 4303 4304
all 4305
spec 125 5 909
spec 4306 112 4307
spec 4299 241 4308
mp 4293 4309 909
* 51 127
+ 4311 1
= 4312 427
imp 4313 89
all 4314
imp 4315 89
= 128 4311
imp 4317 89
all 4318
imp 4319 89
* 51 364
= 2222 4321
imp 4322 89
all 4323
imp 4324 89
+ 4321 1
= 4326 5
imp 4327 89
all 4328
imp 4329 89
imp 4330 2226
imp 4325 4331
= 2234 17
imp 4333 89
all 4334
imp 4335 89
imp 108 2238
imp 4336 4337
all 4338
* 51 112
spec 125 112 909
spec 4339 4340 4341
spec 4332 241 4342
= 112 4340
imp 3206 2226
spec 110 112 909
spec 4345 4340 4346
= 1 4311
spec 56 112 909
refl 4340
law 4350
subst 4348 4340 112 4349 4351
mp 4344 4347 4352
mp 4320 4343 4353
= 128 127
imp 4355 89
all 4356
imp 4357 89
= 216 222
imp 4359 89
all 4360
imp 4361 89
= 216 561
imp 4363 89
all 4364
imp 4365 89
= 4326 568
imp 4367 89
all 4368
imp 4369 89
imp 2226 4370
imp 4366 4371
= 216 563
imp 4373 89
all 4374
imp 4375 89
* 51 17
+ 4377 1
= 4378 2189
imp 4379 89
all 4380
imp 4381 89
imp 108 4382
imp 4376 4383
all 4384
= 4378 148
imp 4386 89
all 4387
imp 4388 89
imp 108 4389
imp 493 4390
all 4391
all 4392
spec 157 51 909
spec 4393 168 4394
spec 4385 112 4395
spec 4372 112 4396
spec 220 17 909
mp 4362 4397 4398
spec 92 112 909
mp 4358 4399 4400
mp 4316 4354 4401
mp 4289 4310 4402
mp 4282 4285 4403
mp 460 909 4404
* 1 4275
+ 4406 127
* 4407 242
+ 4408 5
= 4277 4409
spec 4247 4407 909
s 470
* 4412 4243
+ 364 4413
* 1 4243
+ 4415 364
* 4416 428
+ 4417 17
= 4414 4418
s 3414
* 2793 512
+ 4421 5
* 4420 4422
+ 512 4423
* 1 4422
+ 4425 512
* 4426 2794
+ 4427 5
= 4424 4428
all 4429
s 3437
* 2828 17
+ 4432 5
* 4431 4433
+ 17 4434
* 1 4433
+ 4436 17
* 4437 2829
+ 4438 5
= 4435 4439
all 4440
all 4441
spec 455 241 909
spec 4442 127 4443
spec 4430 5 4444
spec 4419 1 4445
mp 4410 4411 4446
intro 4447
mp 4249 4405 4448
intro 4449
mp 4252 909 4450
= 3492 4257
imp 4452 89
all 4453
imp 4454 89
= 690 2885
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
imp 2884 4460
imp 4461 89
* 1478 1
= 4463 5
imp 4464 89
all 4465
imp 4466 89
= 1622 2885
imp 4468 89
all 4469
imp 4470 89
imp 4471 89
imp 2884 4472
imp 4473 89
imp 4467 4474
imp 4462 4475
+ 4421 112
* 4191 4477
* 561 690
s 4479
= 169 4480
imp 4481 89
all 4482
imp 4483 89
* 1 4480
+ 4485 17
= 733 4486
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4484 4491
imp 4492 89
* 4480 1
= 4494 5
imp 4495 89
all 4496
imp 4497 89
= 1658 4486
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 4484 4503
imp 4504 89
imp 4498 4505
imp 4493 4506
all 4507
= 169 2605
imp 4509 89
all 4510
imp 4511 89
+ 2610 17
= 740 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
* 2605 1
= 4521 5
imp 4522 89
all 4523
imp 4524 89
= 1669 4513
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4512 4530
imp 4531 89
imp 4525 4532
imp 4520 4533
all 4534
all 4535
= 1016 462
imp 4537 89
all 4538
imp 4539 89
imp 4540 89
imp 460 4541
imp 4542 89
+ 1016 5
= 4544 462
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
imp 460 4549
imp 4550 89
imp 474 4551
imp 4543 4552
all 4553
all 4554
all 4555
spec 488 512 909
spec 4556 364 4557
spec 4536 5 4558
spec 4508 1 4559
spec 4476 4478 4560
mp 528 4561 909
= 3492 4254
imp 4563 89
all 4564
imp 4565 89
* 1030 519
s 4567
* 4568 127
s 4569
= 4463 4570
imp 4571 89
all 4572
imp 4573 89
* 4570 5
= 4463 4575
imp 4576 89
all 4577
imp 4578 89
imp 4574 4579
= 4494 17
imp 4581 89
all 4582
imp 4583 89
= 4494 69
imp 4585 89
all 4586
imp 4587 89
imp 4584 4588
all 4589
spec 303 4188 909
spec 4590 4191 4591
spec 4580 4477 4592
= 7 512
imp 4594 89
all 4595
imp 4596 89
* 6 519
s 4598
* 4599 1
= 4600 4570
imp 4601 89
all 4602
imp 4603 89
imp 4597 4604
spec 4605 5 909
mp 511 4606 909
mp 4566 4593 4607
mp 4455 4562 4608
intro 4609
intro 4610
gen 4611
gen 4612
mp 4269 4451 4613
intro 4614
mp 4272 4278 4615
intro 4616
mp 4240 909 4617
intro 4618
gen 4619
mp 4199 4222 4620
intro 4621
dne 4622
intro 4623
intro 4624
intro 4625
gen 4626
gen 4627
gen 4628
gen 4629
mp 552 4182 4630
intro 4631
mp 460 909 909
intro 4633
intro 4634
mp 468 909 4635
intro 4636
dne 4637
mp 460 909 4638
mp 466 909 909
intro 4640
intro 4641
mp 468 909 4642
intro 4643
dne 4644
= 754 4223
imp 4646 89
all 4647
imp 4648 89
= 3414 17
imp 4650 89
all 4651
+ 519 112
+ 2834 127
= 4653 4654
imp 4655 89
all 4656
imp 4657 89
* 8 2794
+ 4659 112
= 754 4660
spec 4656 8 909
* 18 2829
+ 4663 127
= 2517 4664
* 5 2794
+ 4666 112
= 1 519
refl 512
law 4669
subst 4668 512 4667 909 4670
* 17 2829
+ 4672 127
+ 4673 1
= 4674 4664
= 1 112
* 2829 5
= 1 4677
refl 3414
law 4679
subst 4678 3414 17 909 4680
refl 17
law 4682
subst 4676 17 3414 4681 4683
+ 4673 4677
= 4685 1
* 127 364
* 1 4687
* 1 364
* 5 4687
* 5 364
+ 4691 112
+ 4690 4692
+ 5 4693
+ 4689 4694
+ 4688 4695
+ 1 4696
= 1 4664
= 4664 1
+ 4690 4691
+ 5 4700
+ 4689 4701
+ 4688 4702
+ 1 4703
+ 4704 112
* 364 512
* 5 4706
* 5 512
* 17 4706
* 17 512
+ 4709 4710
+ 17 4711
+ 4708 4712
+ 4707 4713
+ 5 4714
+ 4715 127
= 4716 1
+ 4703 112
+ 1 4718
+ 4714 127
+ 5 4720
= 4721 8
= 4720 1
+ 4702 112
+ 4688 4724
+ 4713 127
+ 4707 4726
+ 4707 1
= 4727 4728
= 4726 1
+ 4701 112
+ 4689 4731
+ 4712 127
+ 4708 4733
+ 4708 1
= 4734 4735
= 4733 1
+ 4700 112
+ 5 4738
+ 4711 127
+ 17 4740
= 4741 25
+ 4711 1
+ 4710 1
+ 4709 4744
= 4743 4745
* 512 519
* 112 4747
+ 4748 5
+ 4749 1
+ 4748 8
= 4750 4751
all 4752
spec 23 4690 909
spec 4753 4691 4754
spec 4746 112 4755
refl 4739
law 4757
subst 4742 4738 4693 4756 4758
+ 4712 1
+ 17 4743
= 4760 4761
+ 112 8
= 159 4763
all 4764
spec 23 5 909
spec 4765 4700 4766
spec 4762 112 4767
subst 4737 4739 4694 4759 4768
refl 4732
law 4770
subst 4736 4731 4694 4769 4771
+ 4713 1
+ 4708 4760
= 4773 4774
* 17 519
+ 4776 5
+ 4777 1
+ 4776 8
= 4778 4779
all 4780
spec 23 4689 909
spec 4781 4701 4782
spec 4775 112 4783
subst 4730 4732 4695 4772 4784
refl 4725
law 4786
subst 4729 4724 4695 4785 4787
+ 4714 1
+ 4707 4773
= 4789 4790
* 17 4747
+ 4792 5
+ 4793 1
+ 4792 8
= 4794 4795
all 4796
spec 23 4688 909
spec 4797 4702 4798
spec 4791 112 4799
subst 4723 4725 4696 4788 4800
refl 4719
law 4802
subst 4722 4718 4696 4801 4803
+ 4715 1
+ 5 4789
= 4805 4806
spec 23 1 909
spec 22 4703 4808
spec 4807 112 4809
subst 4717 4719 4697 4804 4810
= 4664 3582
= 4663 1
+ 4687 364
+ 51 4814
* 13 4815
+ 5 17
+ 4706 512
+ 51 4818
* 4817 4819
= 4820 1
+ 4688 4689
+ 1 4822
+ 4823 4701
+ 4707 4708
+ 5 4825
+ 4826 4712
= 4827 1
+ 4822 4701
+ 1 4829
+ 4825 4712
+ 5 4831
= 4832 8
+ 4825 1
+ 4707 4735
= 4834 4835
spec 4797 4689 4798
spec 4836 4701 4837
refl 4830
law 4839
subst 4833 4829 4703 4838 4840
+ 4826 1
+ 5 4834
= 4842 4843
spec 22 4822 4808
spec 4844 4701 4845
subst 4828 4830 4704 4841 4846
* 1 4815
* 5 4815
+ 4848 4849
* 5 4819
* 17 4819
+ 4851 4852
= 4853 1
+ 4823 4849
+ 4826 4852
= 4856 4842
= 4852 1
* 5 51
* 5 4814
+ 4859 4860
* 17 51
* 17 4818
+ 4862 4863
= 4864 1
+ 5 4860
+ 17 4863
= 4867 25
+ 4706 1
* 17 4869
+ 4709 70
= 4870 4871
* 112 8
+ 148 292
= 4873 4874
all 4875
spec 74 5 909
spec 4876 4687 4877
spec 4872 364 4878
refl 4866
law 4880
subst 4868 4860 4700 4879 4881
+ 1 4863
= 4864 4883
spec 53 5 909
refl 4861
law 4886
subst 4884 4859 5 4885 4887
subst 4865 4866 4701 4882 4888
* 17 216
+ 4862 70
= 4890 4891
spec 4876 51 4877
spec 4892 4814 4893
subst 4858 4861 4701 4889 4894
refl 4855
law 4896
subst 4857 4849 4701 4895 4897
+ 1 4852
= 4853 4899
= 4851 1
* 1 4814
+ 52 4902
* 5 4818
+ 4859 4904
= 4905 1
+ 1 4902
+ 5 4904
= 4908 8
* 5 4869
+ 4707 59
= 4910 4911
spec 74 1 909
spec 73 4687 4913
spec 4912 364 4914
refl 4907
law 4916
subst 4909 4902 4822 4915 4917
+ 1 4904
= 4905 4919
spec 53 1 909
refl 4903
law 4922
subst 4920 52 1 4921 4923
subst 4906 4907 4823 4918 4924
* 5 216
+ 4859 59
= 4926 4927
spec 73 51 4913
spec 4928 4814 4929
subst 4901 4903 4823 4925 4930
refl 4850
law 4932
subst 4900 4848 4823 4931 4933
subst 4854 4855 4824 4898 4934
* 4817 1
+ 59 70
= 4936 4937
spec 80 1 909
spec 79 5 4939
spec 4938 4815 4940
subst 4821 4850 4824 4935 4941
subst 4821 4824 4704 4847 4942
* 13 2794
* 4817 2829
= 4945 4936
= 2829 1
+ 4814 51
+ 4818 51
= 4949 1
+ 51 364
+ 4687 4951
+ 4706 216
+ 51 4869
= 4953 4954
+ 4747 8
+ 4747 1
+ 5 4957
= 4956 4958
all 4959
spec 34 4687 909
spec 4960 51 4961
spec 4955 364 4962
+ 364 51
+ 4687 4964
+ 512 51
+ 4706 4966
= 4967 4869
+ 1 512
= 2234 4969
spec 15 364 909
spec 4970 51 4971
refl 4965
law 4973
subst 4968 4964 4951 4972 4974
+ 4818 1
+ 4706 2234
= 4976 4977
+ 4747 5
+ 4979 1
= 4980 4956
all 4981
spec 23 4687 909
spec 4982 364 4983
spec 4978 51 4984
subst 4950 4965 4952 4975 4985
subst 4950 4952 4815 4963 4986
s 4814
= 1 4949
+ 4814 0
s 4990
+ 4818 0
s 4992
= 4993 193
add0 4814
law 4995
refl 4991
law 4997
subst 4994 4990 4814 4996 4998
addS 4814 0
law 5000
subst 4950 4991 4988 4999 5001
refl 4948
law 5003
subst 4989 4948 4988 5002 5004
= 2829 193
= 2828 1
+ 51 127
* 5008 364
* 4951 512
= 5010 1
+ 364 4687
spec 4970 4687 4971
+ 4321 4687
* 51 512
+ 5015 4706
+ 1 4706
= 5016 5017
spec 56 364 909
refl 5014
law 5020
subst 5018 4321 364 5019 5021
* 4951 1
* 364 1
+ 55 5024
= 5023 5025
+ 51 5
* 5027 1
+ 55 59
= 5028 5029
all 5030
spec 80 51 909
spec 5031 127 5032
spec 5026 364 5033
subst 5011 5014 5012 5022 5034
subst 5011 5012 4814 5013 5035
* 1 512
= 2828 5037
= 563 1
+ 127 51
= 2222 3586
spec 15 127 909
spec 5041 51 5042
= 1 4964
= 4964 1
+ 127 0
s 5046
+ 364 0
s 5048
= 5049 193
add0 127
law 5051
refl 5047
law 5053
subst 5050 5046 127 5052 5054
addS 127 0
law 5056
subst 5045 5047 561 5055 5057
refl 5040
law 5059
subst 5044 5040 561 5058 5060
subst 5039 5040 5008 5043 5061
refl 2793
law 5063
subst 5038 561 5008 5062 5064
subst 5007 5009 4814 5036 5065
refl 2794
law 5067
subst 5006 2793 4814 5066 5068
subst 4947 4988 4948 5005 5069
subst 4947 4948 4815 4987 5070
refl 4944
law 5072
subst 4946 2794 4815 5071 5073
= 4663 2834
spec 4164 1 4165
refl 4659
law 5077
subst 5075 8 13 5076 5078
subst 4813 4944 4816 5074 5079
subst 4813 4816 4704 4943 5080
refl 4660
law 5082
subst 4812 4659 4704 5081 5083
subst 4699 4705 4697 4811 5084
subst 4698 4660 4697 5085 5083
+ 4694 4823
+ 4710 127
+ 4709 5088
+ 17 5089
+ 5090 4826
= 5091 1
+ 4689 4693
+ 4688 5093
+ 1 5094
+ 5 5095
+ 4708 5089
+ 4707 5097
+ 5 5098
+ 17 5099
= 5100 1
+ 5 5094
+ 1 5102
+ 17 5098
+ 5 5104
= 5105 8
= 5104 1
+ 5 5093
+ 4688 5108
+ 17 5097
+ 4707 5110
= 5111 4728
+ 17 4735
+ 4708 25
= 5113 5114
+ 5 113
= 4763 5116
all 5117
spec 34 5 909
spec 5118 4689 5119
spec 5115 4693 5120
refl 5109
law 5122
subst 5112 5108 4695 5121 5123
+ 17 4728
+ 4707 25
= 5125 5126
spec 5118 4688 5119
spec 5127 5093 5128
subst 5107 5109 4696 5124 5129
refl 5103
law 5131
subst 5106 5102 4696 5130 5132
spec 5118 1 5119
spec 32 5094 5134
subst 5101 5103 4697 5133 5135
+ 4693 4823
+ 5 5137
+ 5089 4826
+ 17 5139
= 5140 25
= 5139 1
+ 4689 4692
+ 4688 5143
+ 1 5144
+ 4690 5145
+ 4708 5088
+ 4707 5147
+ 5 5148
+ 4709 5149
= 5150 1
+ 4690 5144
+ 1 5152
+ 4709 5148
+ 5 5154
= 5155 8
= 5154 1
+ 4690 5143
+ 4688 5158
+ 4709 5147
+ 4707 5160
= 5161 4728
+ 4709 4735
+ 4709 1
+ 4708 5164
= 5163 5165
+ 4748 1
+ 5 5167
= 4751 5168
all 5169
spec 34 4690 909
spec 5170 4689 5171
spec 5166 4692 5172
refl 5159
law 5174
subst 5162 5158 5093 5173 5175
+ 4709 4728
+ 4707 5164
= 5177 5178
spec 5170 4688 5171
spec 5179 5143 5180
subst 5157 5159 5094 5176 5181
refl 5153
law 5183
subst 5156 5152 5094 5182 5184
+ 4709 8
+ 5 5164
= 5186 5187
spec 5170 1 5171
spec 5188 5144 5189
subst 5151 5153 5095 5185 5190
+ 4692 4823
+ 4690 5192
+ 5088 4826
+ 4709 5194
= 5195 5164
= 5194 1
+ 4689 112
+ 4688 5198
+ 1 5199
+ 4691 5200
+ 4708 127
+ 4707 5202
+ 5 5203
+ 4710 5204
= 5205 1
+ 4691 5199
+ 1 5207
+ 4710 5203
+ 5 5209
= 5210 8
= 5209 1
+ 4691 5198
+ 4688 5213
+ 4710 5202
+ 4707 5215
= 5216 4728
+ 4710 4735
+ 4708 4744
= 5218 5219
* 112 519
+ 5221 8
+ 5221 1
+ 5 5223
= 5222 5224
all 5225
spec 34 4691 909
spec 5226 4689 5227
spec 5220 112 5228
refl 5214
law 5230
subst 5217 5213 5143 5229 5231
+ 4710 4728
+ 4707 4744
= 5233 5234
spec 5226 4688 5227
spec 5235 5198 5236
subst 5212 5214 5144 5232 5237
refl 5208
law 5239
subst 5211 5207 5144 5238 5240
+ 4710 8
+ 5 4744
= 5242 5243
spec 5226 1 5227
spec 5244 5199 5245
subst 5206 5208 5145 5241 5246
+ 112 4823
+ 4691 5248
+ 127 4826
+ 4710 5250
= 5251 4744
= 5250 1
+ 112 4822
+ 1 5254
+ 127 4825
+ 5 5256
= 5257 8
= 5256 1
+ 112 4689
+ 4688 5260
+ 127 4708
+ 4707 5262
= 5263 4728
= 128 3582
spec 15 112 909
spec 5265 4689 5266
refl 5261
law 5268
subst 5264 5260 5198 5267 5269
+ 127 4728
+ 4707 128
= 5271 5272
+ 364 8
+ 5 2222
= 5274 5275
all 5276
spec 34 112 909
spec 5277 4688 5278
spec 5273 4689 5279
subst 5259 5261 5199 5270 5280
refl 5255
law 5282
subst 5258 5254 5199 5281 5283
+ 127 8
+ 5 128
= 5285 5286
spec 5277 1 5278
spec 5287 4822 5288
subst 5253 5255 5200 5284 5289
refl 5249
law 5291
subst 5252 5248 5200 5290 5292
+ 5088 1
+ 4710 128
= 5294 5295
+ 5221 5
+ 5297 1
= 5298 5222
all 5299
spec 23 4691 909
spec 5300 112 5301
spec 5296 4823 5302
subst 5197 5249 5201 5293 5303
subst 5197 5201 5145 5247 5304
refl 5193
law 5306
subst 5196 5192 5145 5305 5307
+ 5089 1
+ 4709 5294
= 5309 5310
spec 4753 4692 4754
spec 5311 4823 5312
subst 5142 5193 5146 5308 5313
subst 5142 5146 5095 5191 5314
refl 5138
law 5316
subst 5141 5137 5095 5315 5317
+ 5090 1
+ 17 5309
= 5319 5320
spec 4765 4693 4766
spec 5321 4823 5322
subst 5092 5138 5096 5318 5323
subst 5092 5096 4697 5136 5324
+ 4694 3414
+ 5090 4677
= 5327 5319
= 4677 1
* 4815 1
* 4819 5
= 5331 1
* 4814 1
+ 55 5333
* 51 5
* 4818 5
+ 5335 5336
= 5337 1
+ 1 5333
+ 5 5336
= 5340 8
= 5336 1
* 4687 1
+ 5343 5024
* 4706 5
* 512 5
+ 5345 5346
= 5347 1
+ 4688 5024
+ 4707 5346
= 5350 4728
* 512 1
= 5352 5037
spec 66 364 909
spec 5353 1 5354
refl 5349
law 5356
subst 5351 5024 4689 5355 5357
+ 1 5346
= 5347 5359
= 5345 1
* 127 4689
* 364 4708
= 5363 1
* 1 127
* 5365 364
* 4691 1
* 5 5024
= 5367 5368
spec 86 1 909
spec 85 127 5370
spec 5369 364 5371
* 127 1
* 5373 364
* 364 5
* 5375 512
= 5376 5037
= 5024 4689
spec 66 127 909
spec 5378 1 5379
refl 5374
law 5381
subst 5377 5373 5365 5380 5382
= 1 5376
* 5375 1
* 364 59
= 5385 5386
* 5346 1
* 512 59
= 5388 5389
all 5390
spec 86 127 909
spec 5391 1 5392
spec 5387 364 5393
subst 5384 5374 5362 5394 5382
subst 5364 5374 5366 5383 5395
subst 5364 5366 4688 5372 5396
* 127 5024
* 364 5346
= 5399 5024
refl 5398
law 5401
subst 5400 5024 4689 5355 5402
* 4706 1
* 364 5352
= 5404 5405
spec 5391 364 5392
spec 5406 1 5407
subst 5361 5398 5362 5403 5408
subst 5361 5362 4688 5397 5409
refl 5344
law 5411
subst 5360 5343 4688 5410 5412
subst 5348 5349 4822 5358 5413
* 4818 1
+ 5404 5352
= 5415 5416
* 4979 1
* 4747 1
+ 5419 59
= 5418 5420
all 5421
spec 80 4687 909
spec 5422 364 5423
spec 5417 1 5424
subst 5342 5344 4822 5414 5425
refl 5339
law 5427
subst 5341 5333 4822 5426 5428
+ 1 5336
= 5337 5430
spec 56 1 909
refl 5334
law 5433
subst 5431 55 1 5432 5434
subst 5338 5339 4823 5429 5435
* 4819 1
+ 55 5415
= 5437 5438
spec 5031 4814 5032
spec 5439 1 5440
subst 5332 5334 4823 5436 5441
= 4677 64
subst 5443 2794 4815 5071 4680
subst 5329 5330 4823 5442 5444
refl 5326
law 5446
subst 5328 3414 4823 5445 5447
+ 1 4677
= 4685 5449
= 4673 1
= 4673 3582
= 4672 1
= 4672 70
refl 4666
law 5455
subst 5454 2794 4815 5071 5456
subst 5453 4849 4701 4895 5457
refl 4667
law 5459
subst 5452 4666 4701 5458 5460
subst 5451 4731 4694 4769 5461
+ 4667 3414
refl 5463
law 5464
subst 5450 4667 4694 5462 5465
subst 4686 5326 5087 5448 5466
subst 4686 5087 4697 5325 5467
subst 4686 4697 4660 5086 5468
subst 4675 3414 17 4684 5469
subst 4665 4667 512 4671 5470
mp 4661 4662 5471
intro 5472
mp 4658 909 5473
intro 5474
gen 5475
mp 4652 909 5476
intro 5477
dne 5478
mp 4649 909 5479
intro 5480
gen 5481
mp 465 4645 5482
intro 5483
dne 5484
mp 479 4639 5485
intro 5486
intro 5487
intro 5488
gen 5489
gen 5490
gen 5491
gen 5492
gen 5493
mp 489 4632 5494
intro 5495
* 127 112
+ 5497 17
* 666 5498
+ 112 5499
= 5500 1
* 5 112
* 1 5502
* 17 112
* 1 5504
* 112 112
* 17 5506
* 1 5507
+ 17 5504
+ 5 5509
+ 5508 5510
+ 5505 5511
+ 5503 5512
+ 64 5513
* 5 5498
+ 5515 112
* 5516 561
+ 5517 17
= 1 5518
= 5518 1
+ 5508 5509
+ 5505 5521
+ 5503 5522
+ 64 5523
+ 5524 5
* 5 17
* 17 127
* 5 5527
* 112 127
* 5 5529
* 127 127
* 112 5531
* 5 5532
+ 112 5529
+ 5533 5534
+ 5530 5535
+ 5528 5536
+ 5526 5537
+ 5538 17
= 5539 1
+ 5523 5
+ 64 5541
+ 5537 17
+ 5526 5543
+ 5526 1
= 5544 5545
= 5543 1
+ 5522 5
+ 5503 5548
+ 5536 17
+ 5528 5550
+ 5528 1
= 5551 5552
= 5550 1
+ 5521 5
+ 5505 5555
+ 5535 17
+ 5530 5557
+ 5530 1
= 5558 5559
= 5557 1
+ 5509 5
+ 5508 5562
+ 5534 17
+ 5533 5564
+ 5533 1
= 5565 5566
= 5564 1
+ 5 5504
+ 17 5569
+ 112 25
+ 17 113
= 5571 5572
all 5287
spec 34 17 909
spec 5574 5 5575
spec 5573 5504 5576
+ 5504 5
+ 17 5578
+ 5529 17
+ 112 5580
= 5581 113
+ 5529 1
+ 1 5529
= 5583 5584
spec 15 5504 909
spec 5585 5 5586
refl 5579
law 5588
subst 5582 5578 5569 5587 5589
+ 5534 1
+ 112 5583
= 5591 5592
+ 2106 1
= 5594 5285
all 5595
spec 23 17 909
spec 5596 5504 5597
spec 5593 5 5598
subst 5568 5579 5570 5590 5599
subst 5568 5570 5510 5577 5600
refl 5563
law 5602
subst 5567 5562 5510 5601 5603
+ 5535 1
+ 5533 5591
= 5605 5606
* 364 364
* 127 5608
* 17 5609
+ 5610 5
+ 5611 1
+ 5610 8
= 5612 5613
all 5614
spec 23 5508 909
spec 5615 5509 5616
spec 5607 5 5617
subst 5561 5563 5511 5604 5618
refl 5556
law 5620
subst 5560 5555 5511 5619 5621
+ 5536 1
+ 5530 5605
= 5623 5624
* 17 4687
+ 5626 5
+ 5627 1
+ 5626 8
= 5628 5629
all 5630
spec 23 5505 909
spec 5631 5521 5632
spec 5625 5 5633
subst 5554 5556 5512 5622 5634
refl 5549
law 5636
subst 5553 5548 5512 5635 5637
+ 5537 1
+ 5528 5623
= 5639 5640
* 112 364
* 17 5642
+ 5643 5
+ 5644 1
+ 5643 8
= 5645 5646
all 5647
spec 23 5503 909
spec 5648 5522 5649
spec 5641 5 5650
subst 5547 5549 5513 5638 5651
refl 5542
law 5653
subst 5546 5541 5513 5652 5654
+ 5538 1
+ 5526 5639
= 5656 5657
+ 5578 1
+ 5504 8
= 5659 5660
all 5661
spec 23 64 909
spec 5662 5523 5663
spec 5658 5 5664
subst 5540 5542 5514 5655 5665
= 5518 42
= 5517 1
+ 5505 17
+ 64 5669
+ 51 112
* 5670 5671
+ 5530 112
+ 5526 5673
* 5674 5008
= 5675 1
+ 64 5503
+ 5677 5522
+ 5526 5528
+ 5679 1
+ 5526 5552
= 5680 5681
spec 5662 5503 5663
spec 5682 5522 5683
* 64 5671
* 5669 5671
+ 5685 5686
* 5526 5008
* 5673 5008
+ 5688 5689
= 5690 1
+ 5677 5686
+ 5679 5689
= 5693 5680
= 5689 1
+ 5505 5508
+ 5696 5509
+ 5530 5533
+ 5698 1
+ 5530 5566
= 5699 5700
spec 5631 5508 5632
spec 5701 5509 5702
* 5505 5671
* 17 5671
+ 5704 5705
* 5530 5008
* 112 5008
+ 5707 5708
= 5709 1
+ 5696 5705
+ 5698 5708
= 5712 5699
= 5708 1
+ 4862 5504
* 112 51
+ 5716 5529
= 5717 5584
spec 53 17 909
refl 5715
law 5720
subst 5718 4862 17 5719 5721
* 112 216
+ 5716 292
= 5723 5724
* 127 8
* 127 5
+ 5727 5373
= 5726 5728
all 5729
spec 74 17 909
spec 5730 51 5731
spec 5725 112 5732
subst 5714 5715 5509 5722 5733
refl 5711
law 5735
subst 5713 5705 5509 5734 5736
+ 1 5708
= 5709 5738
= 5707 1
* 5505 51
* 5505 112
+ 5741 5742
* 5530 51
* 5530 127
+ 5744 5745
= 5746 1
+ 5505 5742
+ 5530 5745
= 5749 5559
= 5745 1
* 5504 112
* 1 5752
* 5529 127
* 5 5754
= 5755 59
* 5529 1
* 112 5373
= 5757 5758
* 5727 1
* 127 59
= 5760 5761
all 5762
spec 86 17 909
spec 5763 112 5764
spec 5759 112 5765
refl 5753
law 5767
subst 5756 5752 5507 5766 5768
* 5530 1
* 5 5757
= 5770 5771
spec 85 5504 5370
spec 5772 112 5773
subst 5751 5753 5508 5769 5774
refl 5748
law 5776
subst 5750 5742 5508 5775 5777
+ 1 5745
= 5746 5779
spec 53 5505 909
refl 5743
law 5782
subst 5780 5741 5505 5781 5783
subst 5747 5748 5696 5778 5784
* 5530 216
+ 5744 5770
= 5786 5787
* 5626 8
* 5626 5
* 5626 1
+ 5790 5791
= 5789 5792
all 5793
spec 74 5505 909
spec 5794 51 5795
spec 5788 112 5796
subst 5740 5743 5696 5785 5797
refl 5706
law 5799
subst 5739 5704 5696 5798 5800
subst 5710 5711 5697 5737 5801
* 5673 1
+ 5770 292
= 5803 5804
* 5627 1
+ 5791 59
= 5806 5807
all 5808
spec 80 5505 909
spec 5809 17 5810
spec 5805 5671 5811
subst 5695 5706 5697 5802 5812
subst 5695 5697 5522 5703 5813
refl 5692
law 5815
subst 5694 5686 5522 5814 5816
+ 1 5689
= 5690 5818
= 5688 1
* 64 51
* 64 112
+ 5821 5822
* 5526 51
* 5526 127
+ 5824 5825
= 5826 1
+ 64 5822
+ 5526 5825
= 5829 5545
* 5526 1
* 5 70
= 5831 5832
spec 85 5 5370
spec 5833 112 5834
refl 5828
law 5836
subst 5830 5822 5503 5835 5837
+ 1 5825
= 5826 5839
spec 53 64 909
refl 5823
law 5842
subst 5840 5821 64 5841 5843
subst 5827 5828 5677 5838 5844
* 5526 216
+ 5824 5831
= 5846 5847
* 5504 8
* 5504 5
* 5504 1
+ 5850 5851
= 5849 5852
all 5853
spec 74 64 909
spec 5854 51 5855
spec 5848 112 5856
subst 5820 5823 5677 5845 5857
refl 5687
law 5859
subst 5819 5685 5677 5858 5860
subst 5691 5692 5678 5817 5861
* 5674 1
+ 5831 5803
= 5863 5864
* 5578 1
+ 5851 59
= 5866 5867
all 5868
spec 80 64 909
spec 5869 5669 5870
spec 5865 5671 5871
subst 5676 5687 5678 5862 5872
subst 5676 5678 5524 5684 5873
* 5670 222
* 5674 561
= 5876 5863
= 561 1
+ 112 51
spec 5265 51 5266
= 1 5040
= 5040 1
+ 112 0
s 5883
= 5047 193
add0 112
law 5886
refl 5884
law 5888
subst 5885 5883 112 5887 5889
addS 112 0
law 5891
subst 5882 5884 222 5890 5892
refl 5879
law 5894
subst 5881 5879 222 5893 5895
subst 5878 5879 5671 5880 5896
refl 5875
law 5898
subst 5877 222 5671 5897 5899
* 1 561
= 5517 5901
= 5516 1
+ 64 5505
+ 5904 17
+ 5526 5530
+ 5906 1
+ 5526 5559
= 5907 5908
spec 5662 5505 5663
spec 5909 17 5910
= 5516 2517
= 5515 1
* 1 5569
* 5 25
+ 5526 59
= 5915 5916
spec 73 5 4913
spec 5917 5504 5918
= 5515 59
= 5498 1
= 5498 42
= 5373 5365
spec 66 112 909
spec 5923 17 5924
refl 445
law 5926
subst 5922 348 5504 5925 5927
subst 5921 5578 5569 5587 5928
refl 448
law 5930
subst 5920 445 5569 5929 5931
subst 5913 5914 5904 5919 5932
refl 449
law 5934
subst 5912 448 5904 5933 5935
subst 5903 5905 5670 5911 5936
refl 450
law 5938
subst 5902 449 5670 5937 5939
subst 5668 5875 5672 5900 5940
subst 5668 5672 5524 5874 5941
refl 451
law 5943
subst 5667 450 5524 5942 5944
subst 5520 5525 5514 5666 5945
subst 5519 451 5514 5946 5944
+ 5508 5569
+ 5505 5948
+ 5503 5949
+ 64 5950
+ 17 5951
+ 17 5529
+ 5533 5953
+ 5530 5954
+ 5528 5955
+ 5526 5956
+ 112 5957
= 5958 1
+ 17 5950
+ 64 5960
+ 112 5956
+ 5526 5962
= 5963 5545
= 5962 1
+ 17 5949
+ 5503 5966
+ 112 5955
+ 5528 5968
= 5969 5552
= 5968 1
+ 17 5948
+ 5505 5972
+ 112 5954
+ 5530 5974
= 5975 5559
= 5974 1
+ 5508 5570
+ 112 5953
+ 5533 5979
= 5980 5566
refl 5978
law 5982
subst 5981 5570 5510 5577 5983
+ 112 5566
+ 5533 113
= 5985 5986
spec 5574 5508 5575
spec 5987 5569 5988
subst 5977 5978 5511 5984 5989
refl 5973
law 5991
subst 5976 5972 5511 5990 5992
+ 112 5559
+ 5530 113
= 5994 5995
spec 5574 5505 5575
spec 5996 5948 5997
subst 5971 5973 5512 5993 5998
refl 5967
law 6000
subst 5970 5966 5512 5999 6001
+ 112 5552
+ 5528 113
= 6003 6004
spec 5574 5503 5575
spec 6005 5949 6006
subst 5965 5967 5513 6002 6007
refl 5961
law 6009
subst 5964 5960 5513 6008 6010
+ 112 5545
+ 5526 113
= 6012 6013
spec 5574 64 5575
spec 6014 5950 6015
subst 5959 5961 5514 6011 6016
= 5500 113
= 5499 1
* 1 112
+ 1 6020
+ 51 6021
* 6022 5569
* 5 127
+ 5 6024
+ 51 6025
* 6026 5953
= 6027 1
+ 5503 5696
+ 64 6029
+ 5569 6030
+ 5528 5698
+ 5526 6032
+ 5953 6033
= 6034 1
+ 5508 5504
+ 5505 6036
+ 5503 6037
+ 64 6038
+ 5 6039
+ 5533 5529
+ 5530 6041
+ 5528 6042
+ 5526 6043
+ 17 6044
= 6045 1
+ 5 6038
+ 64 6047
+ 17 6043
+ 5526 6049
= 6050 5545
= 6049 1
+ 5 6037
+ 5503 6053
+ 17 6042
+ 5528 6055
= 6056 5552
= 6055 1
+ 5 6036
+ 5505 6059
+ 17 6041
+ 5530 6061
= 6062 5559
+ 17 5566
+ 5533 25
= 6064 6065
spec 5118 5508 5119
spec 6066 5504 6067
refl 6060
law 6069
subst 6063 6059 5948 6068 6070
+ 17 5559
+ 5530 25
= 6072 6073
spec 5118 5505 5119
spec 6074 6036 6075
subst 6058 6060 5949 6071 6076
refl 6054
law 6078
subst 6057 6053 5949 6077 6079
+ 17 5552
+ 5528 25
= 6081 6082
spec 5118 5503 5119
spec 6083 6037 6084
subst 6052 6054 5950 6080 6085
refl 6048
law 6087
subst 6051 6047 5950 6086 6088
+ 17 5545
+ 5526 25
= 6090 6091
spec 5118 64 5119
spec 6092 6038 6093
subst 6046 6048 5951 6089 6094
+ 5504 6030
+ 5 6096
+ 5529 6033
+ 17 6098
= 6099 25
= 6098 1
+ 5504 6029
+ 64 6102
+ 5529 6032
+ 5526 6104
= 6105 5545
= 6104 1
+ 5504 5696
+ 5503 6108
+ 5529 5698
+ 5528 6110
= 6111 5552
= 6110 1
+ 5504 5508
+ 5505 6114
+ 5529 5533
+ 5530 6116
= 6117 5559
spec 5585 5508 5586
refl 6115
law 6120
subst 6118 6114 6036 6119 6121
+ 5529 5559
+ 5530 5583
= 6123 6124
+ 4687 8
+ 4687 1
+ 5 6127
= 6126 6128
all 6129
spec 34 5504 909
spec 6130 5505 6131
spec 6125 5508 6132
subst 6113 6115 6037 6122 6133
refl 6109
law 6135
subst 6112 6108 6037 6134 6136
+ 5529 5552
+ 5528 5583
= 6138 6139
spec 6130 5503 6131
spec 6140 5696 6141
subst 6107 6109 6038 6137 6142
refl 6103
law 6144
subst 6106 6102 6038 6143 6145
+ 5529 5545
+ 5526 5583
= 6147 6148
spec 6130 64 6131
spec 6149 6029 6150
subst 6101 6103 6039 6146 6151
refl 6097
law 6153
subst 6100 6096 6039 6152 6154
+ 5953 1
+ 17 5583
= 6156 6157
spec 4765 5504 4766
spec 6158 6030 6159
subst 6035 6097 6040 6155 6160
subst 6035 6040 5951 6095 6161
* 51 5569
* 6021 5569
+ 6163 6164
* 51 5953
* 6025 5953
+ 6166 6167
= 6168 1
+ 5569 6164
+ 5953 6167
= 6171 6156
= 6167 1
+ 5503 5508
+ 5904 6174
+ 5528 5533
+ 5906 6176
= 6177 1
+ 5505 6174
+ 64 6179
+ 5530 6176
+ 5526 6181
= 6182 5545
+ 5530 5552
+ 5528 5559
= 6184 6185
+ 5626 1
+ 5 6187
= 5629 6188
all 6189
spec 34 5505 909
spec 6190 5503 6191
spec 6186 5508 6192
refl 6180
law 6194
subst 6183 6179 6029 6193 6195
spec 5909 6174 5910
subst 6178 6180 6030 6196 6197
* 6020 5569
+ 5914 6199
* 5 5953
* 6024 5953
+ 6201 6202
= 6203 1
+ 5904 6199
+ 5906 6202
= 6206 5907
= 6202 1
* 6020 5
* 6020 5504
+ 6209 6210
* 6024 17
* 6024 5529
+ 6212 6213
= 6214 1
+ 5503 6210
+ 5528 6213
= 6217 5552
= 6213 1
* 112 5504
* 1 6220
* 127 5529
* 5 6222
= 6223 59
= 6222 1
* 348 112
* 5497 127
= 6227 5365
refl 6226
law 6229
subst 6228 348 5504 5925 6230
= 1 6227
* 5497 1
* 127 292
= 6233 6234
all 5387
spec 86 112 909
spec 6236 17 6237
spec 6235 112 6238
subst 6232 6226 6220 6239 6230
subst 6225 6226 5752 6231 6240
subst 6225 5752 5507 5766 6241
refl 6221
law 6243
subst 6224 6220 5507 6242 6244
* 6024 1
* 5 5373
= 6246 6247
spec 85 112 5370
spec 6248 5504 6249
subst 6219 6221 5508 6245 6250
refl 6216
law 6252
subst 6218 6210 5508 6251 6253
+ 1 6213
= 6214 6255
= 6212 1
* 1 148
* 5 146
= 6259 59
spec 5923 5 5924
refl 6258
law 6262
subst 6260 148 5502 6261 6263
spec 6248 5 6249
subst 6257 6258 5503 6264 6265
refl 6211
law 6267
subst 6256 6209 5503 6266 6268
subst 6215 6216 6174 6254 6269
* 6024 25
+ 6212 6246
= 6271 6272
* 17 364
* 6274 8
* 6274 5
* 6274 1
+ 6276 6277
= 6275 6278
all 6279
spec 74 6020 909
spec 6280 5 6281
spec 6273 5504 6282
subst 6208 6211 6174 6270 6283
refl 6205
law 6285
subst 6207 6199 6174 6284 6286
+ 1 6202
= 6203 6288
refl 6200
law 6290
subst 6289 5914 5904 5919 6291
subst 6204 6205 6175 6287 6292
* 6025 1
+ 59 6246
= 6294 6295
spec 79 6020 4939
spec 6296 5569 6297
subst 6173 6200 6175 6293 6298
subst 6173 6175 6030 6198 6299
refl 6170
law 6301
subst 6172 6164 6030 6300 6302
+ 1 6167
= 6168 6304
= 6166 1
* 51 5504
+ 5335 6307
* 51 5529
+ 4377 6309
= 6310 1
+ 5 6307
+ 17 6309
= 6313 25
spec 56 5504 909
refl 6312
law 6316
subst 6314 6307 5504 6315 6317
+ 1 6309
= 6310 6319
spec 56 5 909
refl 6308
law 6322
subst 6320 5335 5 6321 6323
subst 6311 6312 5569 6318 6324
* 51 25
+ 4377 55
= 6326 6327
* 51 8
+ 5335 55
= 6329 6330
all 6331
spec 74 51 909
spec 6332 5 6333
spec 6328 5504 6334
subst 6306 6308 5569 6325 6335
refl 6165
law 6337
subst 6305 6163 5569 6336 6338
subst 6169 6170 6031 6303 6339
* 6026 1
+ 55 6294
= 6341 6342
spec 5031 6021 5032
spec 6343 5569 6344
subst 6028 6165 6031 6340 6345
subst 6028 6031 5951 6162 6346
* 6022 445
* 6026 5498
= 6349 6341
refl 6348
law 6351
subst 6350 445 5569 5929 6352
* 1 5498
= 5499 6354
= 666 1
+ 6021 51
+ 6025 51
= 6358 1
+ 51 6020
+ 1 6360
+ 5 216
+ 51 8
= 6362 6363
spec 34 1 909
spec 33 51 6365
spec 6364 6020 6366
+ 6020 51
+ 1 6368
+ 6024 51
+ 5 6370
= 6371 8
+ 6024 1
+ 1 6024
= 6373 6374
spec 15 6020 909
spec 6375 51 6376
refl 6369
law 6378
subst 6372 6368 6360 6377 6379
+ 6025 1
+ 5 6373
= 6381 6382
spec 22 6020 4808
spec 6383 51 6384
subst 6359 6369 6361 6380 6385
subst 6359 6361 6022 6367 6386
s 6021
= 1 6358
+ 6021 0
s 6390
+ 6025 0
s 6392
= 6393 193
add0 6021
law 6395
refl 6391
law 6397
subst 6394 6390 6021 6396 6398
addS 6021 0
law 6400
subst 6359 6391 6388 6399 6401
refl 6357
law 6403
subst 6389 6357 6388 6402 6404
= 666 193
= 568 1
* 5671 1
* 5008 5
= 6409 1
+ 55 292
+ 5335 5727
= 6412 1
+ 1 292
+ 5 5727
= 6415 8
spec 5923 1 5924
refl 6414
law 6418
subst 6416 292 6020 6417 6419
+ 1 5727
= 6412 6421
refl 6411
law 6423
subst 6422 55 1 5432 6424
subst 6413 6414 6021 6420 6425
* 5008 1
+ 55 5373
= 6427 6428
spec 5031 112 5032
spec 6429 1 6430
subst 6410 6411 6021 6426 6431
= 568 64
refl 227
law 6434
subst 6433 222 5671 5897 6435
subst 6407 6408 6021 6432 6436
refl 444
law 6438
subst 6406 227 6021 6437 6439
subst 6356 6388 6357 6405 6440
subst 6356 6357 6022 6387 6441
refl 446
law 6443
subst 6355 444 6022 6442 6444
subst 6019 6348 6023 6353 6445
subst 6019 6023 5951 6347 6446
refl 447
law 6448
subst 6018 446 5951 6447 6449
subst 5501 5952 5514 6017 6450
subst 5501 5514 451 5947 6451
gen 6452
gen 6453
gen 6454
gen 6455
mp 456 5496 6456
intro 6457
imp 423 4195
all 6459
imp 6460 89
all 6461
imp 6462 89
imp 204 6463
all 6464
spec 6464 1 909
spec 92 1 909
mp 92 6466 6467
intro 6468
imp 226 4195
all 6470
imp 6471 89
all 6472
imp 6473 89
imp 379 6474
imp 6464 6475
all 6476
= 7 0
imp 6478 89
all 6479
imp 6480 89
imp 6481 434
all 6482
imp 6483 89
all 6484
imp 6485 89
imp 97 6486
ind 6464
* 6 112
s 6489
* 6490 1
* 242 0
s 6492
= 6491 6493
imp 6494 89
all 6495
imp 6496 89
imp 6481 6497
all 6498
spec 6484 0 909
spec 181 1 909
imp 97 186
imp 824 6502
= 665 17
imp 6504 89
all 6505
imp 6506 89
imp 108 972
imp 6507 6508
all 6509
spec 125 193 909
spec 6510 0 6511
spec 6503 1 6512
mp 6481 6513 909
spec 97 1 909
mp 97 6514 6515
mp 180 6501 6516
intro 6517
dne 6518
intro 6519
gen 6520
mp 6499 6500 6521
intro 6522
intro 6523
mp 6487 6488 6524
spec 3373 5 3374
mp 102 6526 3376
mp 379 6527 909
mp 204 909 6528
= 7 561
imp 6530 89
all 6531
imp 6532 89
* 2829 17
s 6534
= 4205 6535
imp 6536 89
all 6537
imp 6538 89
imp 6533 6539
all 6540
imp 6541 89
all 6542
imp 6543 89
* 384 5
= 6545 4420
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
all 6550
= 113 112
imp 6552 89
all 6553
imp 6554 89
* 514 5
= 6556 4431
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 4186 6563
imp 4358 6564
imp 2827 6565
imp 2820 6566
imp 2395 2877
imp 283 6568
all 6569
* 685 5
s 4463
= 6571 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 379 6579
imp 2963 6580
imp 6570 6581
imp 2873 6582
all 6583
= 216 519
imp 6585 89
all 6586
imp 6587 89
= 59 690
imp 6589 89
all 6590
imp 6591 89
imp 363 6592
imp 283 6593
all 6594
* 803 5
* 3047 1
s 6597
= 6596 6598
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 379 6605
imp 375 6606
imp 6595 6607
imp 6588 6608
all 6609
all 6610
spec 400 112 909
spec 6611 17 6612
spec 6584 17 6613
spec 6567 5 6614
mp 359 6615 909
mp 371 6616 909
spec 92 17 909
mp 6555 6617 6618
mp 914 6619 909
= 7 563
imp 6621 89
all 6622
imp 6623 89
* 4568 17
s 6625
= 4600 6626
imp 6627 89
all 6628
imp 6629 89
imp 6624 6630
all 6631
imp 6632 89
all 6633
imp 6634 89
= 7 1030
imp 6636 89
all 6637
imp 6638 89
* 3122 1
* 3153 17
s 6641
= 6640 6642
imp 6643 89
all 6644
imp 6645 89
imp 6639 6646
all 6647
imp 6648 89
all 6649
imp 6650 89
* 127 6626
+ 6652 17
* 4568 6653
s 6654
= 4600 6655
imp 6656 89
all 6657
imp 6658 89
imp 6624 6659
all 6660
* 17 4420
+ 6662 1
spec 6649 6663 909
* 803 1
= 6665 5
imp 6666 89
all 6667
imp 6668 89
s 4677
* 4254 6670
* 112 6670
+ 6672 5
* 2829 6673
s 6674
= 1 6655
* 4568 1
s 6677
* 127 6678
+ 6679 1
* 4568 6680
s 6681
* 4570 6678
= 6682 6683
* 3153 1
s 6685
* 5 6686
+ 6687 1
* 3153 6688
s 6689
* 3153 5
s 6691
* 6692 6686
= 6690 6693
all 6694
spec 411 2829 909
spec 6695 112 6696
spec 6684 5 6697
refl 6675
law 6699
subst 6676 6675 6671 6698 6700
= 1 127
imp 6702 89
* 4570 6626
= 4600 6704
imp 6705 89
all 6706
imp 6707 89
* 3153 364
s 6709
= 6665 6710
imp 6711 89
all 6712
imp 6713 89
* 6710 5
= 6665 6715
imp 6716 89
all 6717
imp 6718 89
imp 6714 6719
= 4521 17
imp 6721 89
all 6722
imp 6723 89
= 4521 69
imp 6725 89
all 6726
imp 6727 89
imp 6724 6728
all 6729
* 193 512
s 6731
spec 303 6732 909
spec 6730 4254 6733
spec 6720 6670 6734
= 7 364
imp 6736 89
all 6737
imp 6738 89
= 6640 6710
imp 6740 89
all 6741
imp 6742 89
imp 4597 6743
spec 6744 1 909
spec 209 127 4138
spec 306 1 909
spec 305 127 6747
mp 6624 6748 909
mp 2230 6746 6749
mp 6703 6750 909
mp 6739 6745 6751
mp 4604 6735 6752
mp 6708 909 6753
intro 6754
* 3153 112
s 6756
* 6710 6757
= 6640 6758
imp 6759 89
all 6760
imp 6761 89
subst 3602 1 127 909 3725
* 1030 690
s 6764
* 6765 1
= 6766 5
imp 6767 89
all 6768
imp 6769 89
* 6670 4254
= 1 6704
* 4570 1
* 1 4570
= 6773 6774
spec 66 4254 909
spec 6775 6670 6776
refl 6671
law 6778
subst 6772 6671 6771 6777 6779
* 563 519
s 6781
* 6782 1
= 6783 6626
imp 6784 89
all 6785
imp 6786 89
= 6766 6757
imp 6788 89
all 6789
imp 6790 89
* 6757 5
= 6766 6792
imp 6793 89
all 6794
imp 6795 89
imp 6791 6796
* 1089 733
s 6798
* 6799 1
= 6800 17
imp 6801 89
all 6802
imp 6803 89
= 6800 69
imp 6805 89
all 6806
imp 6807 89
imp 6804 6808
all 6809
spec 303 1125 909
spec 6810 6670 6811
spec 6797 4254 6812
* 1125 17
= 6814 6670
spec 6785 17 909
mp 6815 6816 909
intro 6817
mp 6787 6813 6818
subst 6770 6771 6671 6780 6819
subst 6762 127 1 6763 6820
mp 6708 909 6821
intro 6822
mp 6703 6755 6823
intro 6824
dne 6825
subst 6669 6671 6675 6701 6826
intro 6827
gen 6828
mp 6661 6664 6829
intro 6830
mp 6651 909 6831
intro 6832
gen 6833
mp 6548 909 6834
intro 6835
dne 6836
mp 6635 909 6837
intro 6838
gen 6839
mp 6551 6620 6840
intro 6841
dne 6842
mp 6544 909 6843
intro 6844
gen 6845
mp 6462 6529 6846
intro 6847
dne 6848
intro 6849
intro 6850
gen 6851
mp 6477 6525 6852
mp 6465 6469 6853
intro 6854
intro 6855
gen 6856
gen 6857
mp 443 6458 6858
intro 6859
s 148
* 17 6861
+ 6862 5
* 112 6863
s 6864
= 6865 1
* 17 17
* 5 6867
* 1 6868
* 1 17
+ 6870 5526
+ 6869 6871
+ 51 6872
s 348
* 6874 6861
= 1 6875
= 6875 1
+ 51 5526
+ 51 6870
* 6878 6879
+ 51 5504
+ 51 5502
* 6881 6882
= 6883 1
+ 6869 5526
+ 6879 6885
* 5 5507
+ 6887 5504
+ 6882 6888
= 6889 1
+ 6870 6885
+ 51 6891
+ 5502 6888
+ 51 6893
= 6894 216
+ 6887 1
+ 5502 6896
+ 5502 1
+ 6887 6898
= 6897 6899
+ 5527 8
+ 5527 1
+ 5 6902
= 6901 6903
all 6904
spec 34 6870 909
spec 6905 6869 6906
spec 6900 5526 6907
refl 6892
law 6909
subst 6895 6891 6872 6908 6910
+ 6882 1
+ 51 6898
= 6912 6913
+ 5027 1
= 6915 6363
all 6916
spec 23 51 909
spec 6917 6870 6918
spec 6914 6885 6919
subst 6890 6892 6873 6911 6920
* 51 6879
* 5526 6879
+ 6922 6923
* 51 6882
* 5504 6882
+ 6925 6926
= 6927 1
+ 6879 6923
+ 6882 6926
= 6930 6912
= 6926 1
+ 5526 6869
+ 5504 1
+ 1 5504
= 6934 6935
spec 15 5526 909
spec 6936 6869 6937
* 5526 6870
+ 5824 6939
* 5504 51
* 5504 5502
+ 6941 6942
= 6943 1
+ 5526 6939
+ 5504 6942
= 6946 6934
= 6942 1
* 1 6867
* 5 6949
* 5 5506
* 17 6951
= 6952 1
* 64 6867
spec 5833 6867 5834
* 59 6867
* 69 5506
* 1 5506
= 6957 6958
= 70 6870
spec 66 5 909
spec 6960 1 6961
refl 6956
law 6963
subst 6959 59 64 6962 6964
= 1 6957
* 148 1
* 112 59
= 6967 6968
all 6969
spec 86 5 909
spec 6970 1 6971
spec 84 6867 6972
subst 6966 6956 6950 6973 6964
subst 6953 6956 6954 6965 6974
subst 6953 6954 6869 6955 6975
* 17 6870
* 5 6977
* 112 5502
* 17 6979
= 6980 70
= 6979 1
* 6870 17
* 5502 1
* 5 292
= 6984 6985
spec 85 17 5370
spec 6986 17 6987
* 70 17
* 148 112
= 6990 6020
= 292 6020
spec 66 17 909
spec 6992 1 6993
refl 6989
law 6995
subst 6991 70 6870 6994 6996
= 1 6990
spec 5763 1 5764
spec 6969 17 6999
subst 6998 6989 6977 7000 6996
subst 6982 6989 6983 6997 7001
subst 6982 6983 6949 6988 7002
refl 6978
law 7004
subst 6981 6977 6949 7003 7005
* 17 292
= 5851 7007
spec 6970 17 6971
spec 7008 6870 7009
subst 6948 6978 6950 7006 7010
subst 6948 6950 6869 6976 7011
refl 6945
law 7013
subst 6947 6939 6869 7012 7014
+ 1 6942
= 6943 7016
spec 53 5526 909
refl 6940
law 7019
subst 7017 5824 5526 7018 7020
subst 6944 6945 6933 7015 7021
* 5504 216
+ 6941 5851
= 7023 7024
* 5529 8
* 5529 5
+ 7027 5757
= 7026 7028
all 7029
spec 74 5526 909
spec 7030 51 7031
spec 7025 6870 7032
subst 6932 6940 6933 7022 7033
subst 6932 6933 6885 6938 7034
refl 6929
law 7036
subst 6931 6923 6885 7035 7037
+ 1 6926
= 6927 7039
= 6925 1
* 51 51
* 51 6870
+ 7042 7043
* 51 5502
+ 7042 7045
= 7046 1
+ 51 7043
+ 51 7045
= 7049 216
spec 56 6870 909
refl 7048
law 7052
subst 7050 7043 6870 7051 7053
+ 1 7045
= 7046 7055
spec 56 51 909
refl 7044
law 7058
subst 7056 7042 51 7057 7059
subst 7047 7048 6879 7054 7060
* 51 216
+ 7042 55
= 7062 7063
spec 6332 51 6333
spec 7064 6870 7065
subst 7041 7044 6879 7061 7066
refl 6924
law 7068
subst 7040 6922 6879 7067 7069
subst 6928 6929 6886 7038 7070
* 6881 1
+ 55 5851
= 7072 7073
spec 5031 5526 5032
spec 7074 6879 7075
subst 6884 6924 6886 7071 7076
subst 6884 6886 6873 6921 7077
* 6878 402
* 6881 6861
= 7080 7072
= 6861 1
+ 6870 51
+ 1 5502
= 6898 7084
spec 15 6870 909
spec 7085 51 7086
s 6870
+ 5502 51
= 1 7089
= 7089 1
+ 6870 0
s 7092
+ 5502 0
s 7094
= 7095 193
add0 6870
law 7097
refl 7093
law 7099
subst 7096 7092 6870 7098 7100
addS 6870 0
law 7102
subst 7091 7093 7088 7101 7103
refl 7083
law 7105
subst 7090 7083 7088 7104 7106
= 6861 193
refl 402
law 7109
subst 7108 70 6870 6994 7110
subst 7082 7088 7083 7107 7111
subst 7082 7083 6879 7087 7112
refl 7079
law 7114
subst 7081 402 6879 7113 7115
* 1 6861
= 6875 7117
= 6874 1
+ 5526 51
spec 6936 51 6937
s 5526
+ 5504 51
= 1 7123
= 7123 1
+ 5526 0
s 7126
+ 5504 0
s 7128
= 7129 193
add0 5526
law 7131
refl 7127
law 7133
subst 7130 7126 5526 7132 7134
addS 5526 0
law 7136
subst 7125 7127 7122 7135 7137
refl 7120
law 7139
subst 7124 7120 7122 7138 7140
= 6874 193
spec 6992 5 6993
refl 407
law 7144
subst 7142 69 5526 7143 7145
subst 7119 7122 7120 7141 7146
subst 7119 7120 6878 7121 7147
refl 408
law 7149
subst 7118 407 6878 7148 7150
subst 6877 7079 6880 7116 7151
subst 6877 6880 6873 7078 7152
subst 6876 408 6873 7153 7150
+ 6872 51
+ 5502 5504
+ 6887 7156
+ 7157 51
= 7158 1
+ 51 6871
+ 6869 7160
+ 6887 216
+ 51 6896
= 7162 7163
* 17 5532
+ 7165 8
+ 7165 1
+ 5 7167
= 7166 7168
all 7169
spec 34 6869 909
spec 7170 51 7171
spec 7164 6871 7172
+ 6871 51
+ 6869 7174
+ 7156 51
+ 6887 7176
= 7177 6896
= 7176 1
+ 6870 6878
+ 5502 216
= 7181 6913
spec 6905 51 6906
spec 7182 5526 7183
+ 6870 7120
+ 5502 7123
= 7186 6898
refl 7185
law 7188
subst 7187 7120 6878 7121 7189
+ 7156 1
+ 5502 6934
= 7191 7192
+ 5527 5
+ 7194 1
= 7195 6901
all 7196
spec 23 6870 909
spec 7197 5526 7198
spec 7193 51 7199
subst 7179 7185 7180 7190 7200
subst 7179 7180 7160 7184 7201
refl 7175
law 7203
subst 7178 7174 7160 7202 7204
+ 7157 1
+ 6887 7191
= 7206 7207
+ 7165 5
+ 7209 1
= 7210 7166
all 7211
spec 23 6869 909
spec 7212 6871 7213
spec 7208 51 7214
subst 7159 7175 7161 7205 7215
subst 7159 7161 6873 7173 7216
s 6872
= 1 7158
+ 6872 0
s 7220
+ 7157 0
s 7222
= 7223 193
add0 6872
law 7225
refl 7221
law 7227
subst 7224 7220 6872 7226 7228
addS 6872 0
law 7230
subst 7159 7221 7218 7229 7231
refl 7155
law 7233
subst 7219 7155 7218 7232 7234
= 6865 193
= 6864 1
* 1 5526
+ 7238 5
+ 1 7239
* 17 7240
* 5 5504
+ 7242 17
+ 5 7243
* 112 7244
= 7245 1
* 17 7239
+ 70 7247
* 112 7243
+ 148 7249
= 7250 1
+ 6870 7247
+ 5502 7249
= 7253 6898
= 7249 1
* 17 7238
+ 7256 69
* 112 7242
+ 7258 348
= 7259 1
+ 6869 69
+ 6887 348
= 7262 6896
refl 7261
law 7264
subst 7263 69 5526 7143 7265
+ 1 348
= 7259 7267
= 7258 1
* 17 5526
* 1 7270
* 5 6220
= 7272 59
= 6220 1
* 5526 17
spec 7008 17 7009
* 69 17
= 6226 6020
refl 7277
law 7279
subst 7278 69 5526 7143 7280
= 1 6226
* 348 1
* 112 70
= 7283 7284
spec 5763 5 5764
spec 7285 17 7286
subst 7282 7277 7270 7287 7280
subst 7274 7277 7275 7281 7288
subst 7274 7275 6868 7276 7289
refl 7271
law 7291
subst 7273 7270 6868 7290 7292
* 6870 5526
spec 6986 5526 6987
* 70 5526
* 148 5504
= 7297 5505
refl 7296
law 7299
subst 7298 70 6870 6994 7300
= 1 7297
spec 6969 5526 6999
subst 7302 7296 7256 7303 7300
subst 7269 7296 7294 7301 7304
subst 7269 7294 7271 7295 7305
subst 7269 7271 6869 7293 7306
refl 7257
law 7308
subst 7268 7256 6869 7307 7309
subst 7260 7261 6885 7266 7310
+ 7242 1
* 112 7312
+ 7258 292
= 7313 7314
spec 5730 7238 5731
spec 7315 5 7316
subst 7255 7257 6885 7311 7317
refl 7252
law 7319
subst 7254 7247 6885 7318 7320
+ 1 7249
= 7250 7322
refl 7248
law 7324
subst 7323 70 6870 6994 7325
subst 7251 7252 6891 7321 7326
spec 5730 1 5731
spec 4875 7239 7328
subst 7246 7248 6891 7327 7329
subst 7246 6891 6872 6908 7330
= 6864 292
= 6863 1
+ 7239 1
+ 7243 5
= 7335 1
+ 7238 13
+ 7242 8
+ 5 7312
= 7338 7339
* 17 5529
+ 7341 8
+ 7341 1
+ 5 7343
= 7342 7344
all 7345
spec 34 7238 909
spec 7346 1 7347
spec 7340 5 7348
+ 7238 8
+ 7242 18
= 7351 7312
refl 7350
law 7353
subst 7352 8 13 5076 7354
+ 7243 1
+ 7242 25
= 7356 7357
+ 7341 5
+ 7359 1
= 7360 7342
all 7361
spec 23 7238 909
spec 7362 5 7363
spec 7358 1 7364
subst 7336 7350 7337 7355 7365
subst 7336 7337 7240 7349 7366
= 6863 13
= 6862 1
* 5 6879
* 17 6882
= 7371 1
+ 5 7238
spec 4164 7238 4165
* 5 6870
+ 4859 7375
* 17 5502
+ 4862 7377
= 7378 1
+ 5 7375
+ 17 7377
= 7381 25
= 7377 1
* 64 17
spec 5833 17 5834
* 59 17
* 69 112
= 7387 6020
refl 7386
law 7389
subst 7388 59 64 6962 7390
= 1 7387
spec 84 17 6972
subst 7392 7386 7375 7393 7390
subst 7383 7386 7384 7391 7394
subst 7383 7384 7238 7385 7395
refl 7380
law 7397
subst 7382 7375 7238 7396 7398
+ 1 7377
= 7378 7400
refl 7376
law 7402
subst 7401 4859 5 4885 7403
subst 7379 7380 7373 7399 7404
spec 4892 6870 4893
subst 7372 7376 7373 7405 7406
subst 7372 7373 7239 7374 7407
= 6862 70
refl 403
law 7410
subst 7409 402 6879 7113 7411
subst 7369 7370 7239 7408 7412
refl 404
law 7414
subst 7368 403 7239 7413 7415
subst 7333 7334 7240 7367 7416
refl 405
law 7418
subst 7332 404 7240 7417 7419
subst 7237 7241 6872 7331 7420
refl 406
law 7422
subst 7236 405 6872 7421 7423
subst 6866 7218 7155 7235 7424
subst 6866 7155 6873 7217 7425
subst 6866 6873 408 7154 7426
gen 7427
gen 7428
gen 7429
mp 412 6860 7430
intro 7431
* 2568 5
* 1125 1
s 7434
= 7433 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
all 7440
imp 7441 89
= 58 364
imp 7443 89
all 7444
spec 2826 193 909
spec 220 1 909
mp 220 7446 7447
= 113 127
imp 7449 89
all 7450
imp 7451 89
imp 635 186
imp 859 7453
spec 6510 17 6511
spec 7454 112 7455
+ 193 5
= 7457 17
spec 421 5 909
+ 6 17
= 7460 1
+ 51 13
+ 168 5
= 1 7463
= 7463 1
+ 51 17
+ 7466 5
= 7467 1
+ 51 18
= 7469 216
refl 6363
law 7471
subst 7470 8 13 5076 7472
+ 7466 1
+ 51 25
= 7474 7475
spec 6917 5 6918
spec 7476 1 7477
subst 7468 6363 7462 7473 7478
= 7463 13
= 168 1
+ 5 51
spec 4164 51 4165
+ 17 51
= 1 7484
= 7484 1
+ 5 0
s 7487
+ 17 0
s 7489
= 7490 193
add0 5
law 7492
refl 7488
law 7494
subst 7491 7487 5 7493 7495
addS 5 0
law 7497
subst 7486 7488 6 7496 7498
refl 7482
law 7500
subst 7485 7482 6 7499 7501
subst 7481 7482 5027 7483 7502
refl 7
law 7504
subst 7480 6 5027 7503 7505
subst 7465 6915 7462 7479 7506
subst 7464 7 7462 7507 7505
+ 216 5
spec 6917 1 6918
spec 6916 5 7510
= 7460 42
= 6 1
+ 1 51
spec 15 1 909
spec 14 51 7515
= 1 7482
= 7482 1
+ 1 0
s 7519
= 7488 193
add0 1
law 7522
refl 7520
law 7524
subst 7521 7519 1 7523 7525
addS 1 0
law 7527
subst 7518 7520 193 7526 7528
refl 7514
law 7530
subst 7517 7514 193 7529 7531
subst 7513 7514 216 7516 7532
refl 7457
law 7534
subst 7512 193 216 7533 7535
subst 7461 7509 7462 7511 7536
subst 7461 7462 7 7508 7537
subst 7461 7 17 909 7538
mp 7458 7459 7539
intro 7540
mp 423 7456 7541
mp 7452 7542 909
mp 4186 7448 7543
* 2985 5
s 6783
= 7545 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
* 2568 1
* 2567 2567
* 2567 7555
s 7556
= 7554 7557
imp 7558 89
all 7559
= 216 2567
imp 7561 89
all 7562
imp 7563 89
spec 346 380 909
= 216 568
imp 7566 89
all 7567
imp 7568 89
imp 283 7569
imp 4366 7570
spec 290 168 909
spec 7571 364 7572
mp 4362 7573 4398
mp 2873 7574 909
mp 7564 7565 7575
* 563 690
s 7577
* 7578 5
s 6766
= 7579 7580
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
* 561 17
* 561 2984
* 7588 7589
+ 7590 5
* 2985 7591
= 7592 7546
imp 7593 89
all 7594
imp 7595 89
* 222 5
* 222 2567
* 7597 7598
+ 7599 1
spec 7585 7600 909
* 2568 7600
* 1125 7599
s 7603
= 7602 7604
spec 7594 7599 909
= 7592 1
* 2568 7599
+ 7608 7554
* 2985 7590
+ 7610 7545
= 7611 1
+ 7608 7557
* 2984 2984
* 2984 7614
s 7615
+ 7610 7616
= 7617 1
* 513 7599
s 7619
+ 7608 7620
* 1477 7590
s 7622
+ 7610 7623
= 7624 1
+ 2568 513
* 7626 7599
s 7627
+ 2985 1477
* 7629 7590
s 7630
* 1 7590
s 7632
= 7631 7633
= 1 6782
= 6782 1
+ 222 168
* 7637 512
s 7638
+ 561 222
* 7640 519
s 7641
= 7642 1
+ 2567 513
s 7644
= 1 7629
+ 2985 1
+ 2984 1
s 7648
= 7647 7649
spec 11 2567 909
spec 7650 513 7651
refl 7626
law 7653
subst 7646 7626 7645 7652 7654
= 7642 193
* 7640 1
+ 571 227
= 7657 7658
+ 563 5
* 7660 1
+ 3598 59
= 7661 7662
all 7663
spec 80 222 909
spec 7664 168 7665
spec 7659 512 7666
refl 7639
law 7668
subst 7656 7638 7644 7667 7669
subst 7643 7645 7626 7655 7670
* 1 519
s 7672
= 6782 7673
+ 222 17
s 7675
= 1 7640
addS 222 17
law 7678
refl 7637
law 7680
subst 7677 7637 7676 7679 7681
= 563 193
+ 561 112
= 1 7684
refl 7675
law 7686
subst 7685 7675 127 909 7687
refl 561
law 7689
subst 7683 127 7675 7688 7690
subst 5039 7676 7637 7682 7691
refl 1125
law 7693
subst 7674 561 7637 7692 7694
subst 7636 7639 7626 7671 7695
subst 7635 1125 7626 7696 7694
refl 7628
law 7698
subst 7634 7626 1125 7697 7699
+ 7608 7619
s 7701
+ 7610 7622
s 7703
= 7704 193
= 1 7630
* 7629 1
* 2985 1
* 1477 1
+ 7708 7709
= 7707 7710
+ 7578 5
* 7712 1
* 7578 1
+ 7714 59
= 7713 7715
all 7716
spec 80 2568 909
spec 7717 513 7718
spec 7711 7599 7719
refl 7627
law 7721
subst 7706 7627 7701 7720 7722
refl 7702
law 7724
subst 7705 7701 7627 7723 7725
addS 7608 7619
law 7727
subst 7625 7702 7628 7726 7728
subst 7625 7628 7604 7700 7729
+ 7610 193
= 7617 7731
= 1 7622
= 7622 1
* 168 7597
* 512 7598
* 7735 7736
* 519 7589
* 1 7738
= 7739 7615
* 222 7588
= 1 7741
= 7741 1
* 168 5
* 222 7744
* 222 17
* 561 7746
= 7747 571
refl 7745
law 7749
subst 7748 7744 512 909 7750
+ 7242 5502
+ 5526 7752
+ 5 7753
= 1 7747
= 7747 1
+ 5 5526
* 5671 7757
* 5008 5509
= 7759 1
+ 7757 7752
+ 5509 1
+ 17 6934
= 7762 7763
spec 4765 5526 4766
spec 7764 7752 7765
* 51 7757
* 112 7757
+ 7767 7768
* 51 5509
* 127 5509
+ 7770 7771
= 7772 1
+ 7757 7768
+ 5509 7771
= 7775 7762
= 7771 1
+ 5502 7242
+ 1 5527
= 6902 7779
spec 15 5502 909
spec 7780 7242 7781
* 112 5526
+ 148 7783
* 127 5504
+ 146 7785
= 7786 1
+ 5502 7783
+ 5527 7785
= 7789 6902
= 7785 1
* 5 348
* 17 5497
= 7793 70
refl 7792
law 7795
subst 7794 348 5504 5925 7796
* 5502 17
* 5527 1
* 17 5373
= 7799 7800
spec 6970 112 6971
spec 7801 17 7802
* 148 17
* 146 112
= 7805 6020
refl 7804
law 7807
subst 7806 148 5502 6261 7808
= 1 7805
* 146 1
* 127 70
= 7811 7812
spec 6236 5 6237
spec 7813 17 7814
subst 7810 7804 7783 7815 7808
subst 7791 7804 7798 7809 7816
subst 7791 7798 7792 7803 7817
subst 7791 7792 7242 7797 7818
refl 7788
law 7820
subst 7790 7783 7242 7819 7821
+ 1 7785
= 7786 7823
refl 7784
law 7825
subst 7824 148 5502 6261 7826
subst 7787 7788 7778 7822 7827
* 127 25
+ 146 5373
= 7829 7830
* 364 8
+ 5375 5024
= 7832 7833
all 7834
spec 74 112 909
spec 7835 5 7836
spec 7831 5526 7837
subst 7777 7784 7778 7828 7838
subst 7777 7778 7752 7782 7839
refl 7774
law 7841
subst 7776 7768 7752 7840 7842
+ 1 7771
= 7772 7844
= 7770 1
* 51 5526
+ 5335 7847
+ 4377 6307
= 7849 1
+ 5 7847
+ 17 6307
= 7852 25
spec 56 5526 909
refl 7851
law 7855
subst 7853 7847 5526 7854 7856
+ 1 6307
= 7849 7858
refl 7848
law 7860
subst 7859 5335 5 6321 7861
subst 7850 7851 7757 7857 7862
spec 6328 5526 6334
subst 7846 7848 7757 7863 7864
refl 7769
law 7866
subst 7845 7767 7757 7865 7867
subst 7773 7774 7761 7843 7868
spec 6429 7757 6430
subst 7760 7769 7761 7869 7870
subst 7760 7761 7754 7766 7871
* 5671 7744
* 5008 7746
= 7874 6427
= 7746 1
* 7466 5
* 5671 17
= 7878 1
+ 5335 69
+ 4377 348
= 7881 1
+ 5 69
+ 17 348
= 7884 25
refl 7883
law 7886
subst 7885 69 5526 7143 7887
= 7881 7267
refl 7880
law 7890
subst 7889 5335 5 6321 7891
subst 7882 7883 7757 7888 7892
= 6408 6411
spec 5031 17 5032
spec 7894 5 7895
subst 7879 7880 7757 7893 7896
= 7746 6870
= 222 1
spec 2518 51 2519
= 1 5879
= 5879 1
= 5884 193
add0 17
law 7904
refl 7490
law 7906
subst 7903 7489 17 7905 7907
addS 17 0
law 7909
subst 7902 7490 168 7908 7910
refl 7484
law 7912
subst 7901 7484 168 7911 7913
subst 7899 7484 7466 7900 7914
refl 7744
law 7916
subst 7898 168 7466 7915 7917
subst 7876 7877 7757 7897 7918
refl 7873
law 7920
subst 7875 7744 7757 7919 7921
* 1 7746
= 7747 7923
subst 7924 222 5671 5897 7750
subst 7756 7873 7758 7922 7925
subst 7756 7758 7754 7872 7926
subst 7755 7745 7754 7927 7750
+ 5 5502
* 7466 7929
+ 17 5527
* 5671 7931
= 7932 1
+ 5526 7242
+ 7929 7934
+ 5504 7341
+ 7931 7936
= 7937 1
+ 5502 7934
+ 5 7939
+ 5527 7936
+ 17 7941
= 7942 25
= 7941 1
+ 5526 7778
+ 5527 7341
+ 5504 7946
= 7947 6934
refl 7945
law 7949
subst 7948 7778 7752 7782 7950
+ 5527 6934
+ 5504 6902
= 7952 7953
+ 5642 8
+ 5642 1
+ 5 7956
= 7955 7957
all 7958
spec 34 5502 909
spec 7959 5526 7960
spec 7954 7242 7961
subst 7944 7945 7753 7951 7962
refl 7940
law 7964
subst 7943 7939 7753 7963 7965
+ 7931 1
+ 17 6902
= 7967 7968
spec 4765 5502 4766
spec 7969 7934 7970
subst 7938 7940 7754 7966 7971
* 51 7929
* 17 7929
+ 7973 7974
* 51 7931
* 112 7931
+ 7976 7977
= 7978 1
+ 7929 7974
+ 7931 7977
= 7981 7967
= 7977 1
+ 69 7377
* 112 5527
+ 348 7985
= 7986 1
+ 5526 7377
+ 5504 7985
= 7989 6934
= 7985 1
* 5526 112
spec 7008 112 7009
* 348 127
= 7994 5365
refl 7387
law 7996
subst 7995 69 5526 7143 7997
= 1 7994
spec 7285 112 7286
subst 7999 7387 7377 8000 7997
subst 7991 7387 7992 7998 8001
subst 7991 7992 7242 7993 8002
refl 7988
law 8004
subst 7990 7377 7242 8003 8005
+ 1 7985
= 7986 8007
refl 7984
law 8009
subst 8008 69 5526 7143 8010
subst 7987 7988 7934 8006 8011
* 112 25
+ 348 292
= 8013 8014
spec 5730 5 5731
spec 8015 5502 8016
subst 7983 7984 7934 8012 8017
refl 7980
law 8019
subst 7982 7974 7934 8018 8020
+ 1 7977
= 7978 8022
= 7976 1
+ 5335 7045
* 51 5527
+ 4377 8026
= 8027 1
+ 5 7045
+ 17 8026
= 8030 25
spec 56 5502 909
refl 8029
law 8033
subst 8031 7045 5502 8032 8034
+ 1 8026
= 8027 8036
refl 8025
law 8038
subst 8037 5335 5 6321 8039
subst 8028 8029 7929 8035 8040
spec 6328 5502 6334
subst 8024 8025 7929 8041 8042
refl 7975
law 8044
subst 8023 7973 7929 8043 8045
subst 7979 7980 7935 8021 8046
spec 7894 7929 7895
subst 7933 7975 7935 8047 8048
subst 7933 7935 7754 7972 8049
* 7466 7597
* 5671 7588
= 8052 6408
= 7588 1
* 5671 5
* 5008 17
= 8056 1
+ 5335 148
+ 4377 146
= 8059 1
+ 5 148
+ 17 146
= 8062 25
refl 8061
law 8064
subst 8063 148 5502 6261 8065
+ 1 146
= 8059 8067
refl 8058
law 8069
subst 8068 5335 5 6321 8070
subst 8060 8061 7929 8066 8071
spec 6429 5 6430
subst 8057 8058 7929 8072 8073
= 7588 6870
refl 7597
law 8076
subst 8075 222 5671 5897 8077
subst 8054 8055 7929 8074 8078
refl 8051
law 8080
subst 8053 7597 7929 8079 8081
* 1 7588
= 7741 8083
refl 7735
law 8085
subst 8084 168 7466 7915 8086
subst 7743 8051 7930 8082 8087
subst 7743 7930 7754 8050 8088
subst 7743 7754 7745 7928 8089
subst 7743 7745 2567 7751 8090
subst 7742 7735 2567 8091 8086
* 2984 1
= 8093 7615
= 1 7738
= 7738 1
* 512 222
* 8097 2567
* 519 561
* 8099 2984
* 1 2984
= 8100 8101
* 519 1
= 8103 7672
spec 66 512 909
spec 8104 222 8105
refl 8098
law 8107
subst 8102 8097 2567 8106 8108
= 1 8100
* 8099 1
* 519 571
= 8111 8112
* 690 5
* 8114 1
* 690 59
= 8115 8116
all 8117
spec 86 512 909
spec 8118 222 8119
spec 8113 2567 8120
subst 8110 8098 7736 8121 8108
subst 8096 8098 7555 8109 8122
refl 7736
law 8124
subst 8095 7736 7555 8123 8125
refl 7556
law 8127
subst 8094 7555 7736 8126 8128
subst 7740 2567 7735 8092 8129
* 7588 1
* 1477 8131
* 7741 8103
= 8132 8133
* 4479 59
* 690 1
* 568 8136
= 8135 8137
all 8138
* 3594 59
* 2189 70
= 8140 8141
all 8142
all 8143
spec 354 168 909
spec 8144 512 8145
spec 8139 7597 8146
spec 8134 7598 8147
subst 7734 7737 7556 8130 8148
refl 7619
law 8150
subst 7733 7619 7556 8149 8151
refl 7613
law 8153
subst 7732 7556 7619 8152 8154
subst 7618 7621 7604 7730 8155
+ 7610 1
= 7611 8157
refl 7609
law 8159
subst 8158 7554 7557 909 8160
subst 7612 7613 7604 8156 8161
+ 7590 1
* 2985 8163
+ 7610 7708
= 8164 8165
* 7578 8
+ 7579 7714
= 8167 8168
all 8169
spec 74 2568 909
spec 8170 7599 8171
spec 8166 1 8172
subst 7607 7609 7604 8162 8173
mp 7605 7606 8174
intro 8175
mp 7596 7601 8176
intro 8177
mp 7587 909 8178
intro 8179
gen 8180
mp 7560 7576 8181
intro 8182
dne 8183
mp 7553 909 8184
intro 8185
gen 8186
mp 7445 7544 8187
intro 8188
dne 8189
mp 7442 909 8190
intro 8191
gen 8192
mp 378 909 8193
intro 8194
dne 8195
intro 8196
intro 8197
intro 8198
intro 8199
gen 8200
gen 8201
gen 8202
gen 8203
mp 401 7432 8204
intro 8205
* 5497 69
= 8207 1
* 112 83
* 112 69
* 127 8210
= 8211 1
* 112 5832
* 146 148
= 1 8214
spec 7813 70 7814
refl 350
law 8217
subst 8215 350 8213 8216 8218
= 8211 5373
= 8210 1
* 17 148
= 1 8222
= 8222 1
= 8222 70
refl 5832
law 8226
subst 8225 70 6870 6994 8227
subst 8224 7375 7238 7396 8228
subst 8223 5832 7238 8229 8227
* 17 64
= 7783 1
* 1 69
= 7792 59
refl 8233
law 8235
subst 8234 69 5526 7143 8236
* 6870 5
spec 6986 5 6987
* 70 5
= 7804 6870
refl 8240
law 8242
subst 8241 70 6870 6994 8243
= 1 7804
spec 6969 5 6999
subst 8245 8240 8231 8246 8243
subst 8232 8240 8238 8244 8247
subst 8232 8238 8233 8239 8248
subst 8232 8233 7238 8237 8249
= 8210 292
refl 83
law 8252
subst 8251 59 64 6962 8253
subst 8221 8231 7238 8250 8254
subst 8221 7238 5832 8230 8255
refl 8209
law 8257
subst 8220 83 5832 8256 8258
subst 8212 8213 350 8219 8259
spec 6235 59 6238
subst 8208 8209 350 8260 8261
gen 8262
gen 8263
gen 8264
gen 8265
mp 355 8206 8266
intro 8267
spec 337 1 909
mp 283 8269 909
* 168 1
* 17 6867
s 8272
= 8271 8273
imp 8274 89
all 8275
imp 8276 89
s 59
* 6 8278
= 8279 341
spec 8275 8278 909
s 64
* 193 8282
* 1 1
* 1 8284
s 8285
= 8283 8286
subst 1781 5 193 909 1783
s 6
* 6 5
s 8290
* 8289 8291
= 8292 1
+ 8284 8285
+ 8284 8294
+ 8284 8295
+ 1 8296
+ 1 8297
+ 1 8298
+ 51 8299
+ 51 8300
* 193 193
* 193 8302
s 8303
* 6 6
* 6 8305
s 8306
= 1 8307
= 8307 1
+ 8300 51
+ 339 340
+ 339 8311
+ 339 8312
+ 5 8313
+ 5 8314
+ 5 8315
+ 51 8316
+ 8317 51
= 8318 1
+ 8299 51
+ 51 8320
+ 8316 51
+ 51 8322
= 8323 216
= 8322 1
+ 51 8298
+ 1 8326
spec 6364 8298 6366
+ 8298 51
+ 1 8329
+ 8315 51
+ 5 8331
= 8332 8
= 8331 1
+ 51 8297
+ 1 8335
spec 6364 8297 6366
+ 8297 51
+ 1 8338
+ 8314 51
+ 5 8340
= 8341 8
= 8340 1
+ 51 8296
+ 1 8344
spec 6364 8296 6366
+ 8296 51
+ 1 8347
+ 8313 51
+ 5 8349
= 8350 8
= 8349 1
+ 51 8295
+ 8284 8353
+ 339 216
+ 339 1
+ 51 8356
= 8355 8357
+ 6867 8
+ 6867 1
+ 5 8360
= 8359 8361
all 8362
spec 34 8284 909
spec 8363 51 8364
spec 8358 8295 8365
+ 8295 51
+ 8284 8367
+ 8312 51
+ 339 8369
= 8370 8356
= 8369 1
+ 51 8294
+ 8284 8373
spec 8358 8294 8365
+ 8294 51
+ 8284 8376
+ 8311 51
+ 339 8378
= 8379 8356
= 8378 1
+ 51 8285
+ 8284 8382
spec 8358 8285 8365
+ 8285 51
+ 8284 8385
+ 340 51
+ 339 8387
= 8388 8356
+ 340 1
+ 1 340
= 8390 8391
spec 15 8285 909
spec 8392 51 8393
refl 8386
law 8395
subst 8389 8385 8382 8394 8396
+ 8311 1
+ 339 8390
= 8398 8399
+ 6867 5
+ 8401 1
= 8402 8359
all 8403
spec 23 8284 909
spec 8404 8285 8405
spec 8400 51 8406
subst 8381 8386 8383 8397 8407
subst 8381 8383 8373 8384 8408
refl 8377
law 8410
subst 8380 8376 8373 8409 8411
+ 8312 1
+ 339 8398
= 8413 8414
spec 8404 8294 8405
spec 8415 51 8416
subst 8372 8377 8374 8412 8417
subst 8372 8374 8353 8375 8418
refl 8368
law 8420
subst 8371 8367 8353 8419 8421
+ 8313 1
+ 339 8413
= 8423 8424
spec 8404 8295 8405
spec 8425 51 8426
subst 8352 8368 8354 8422 8427
subst 8352 8354 8344 8366 8428
refl 8348
law 8430
subst 8351 8347 8344 8429 8431
+ 8314 1
+ 5 8423
= 8433 8434
spec 22 8296 4808
spec 8435 51 8436
subst 8343 8348 8345 8432 8437
subst 8343 8345 8335 8346 8438
refl 8339
law 8440
subst 8342 8338 8335 8439 8441
+ 8315 1
+ 5 8433
= 8443 8444
spec 22 8297 4808
spec 8445 51 8446
subst 8334 8339 8336 8442 8447
subst 8334 8336 8326 8337 8448
refl 8330
law 8450
subst 8333 8329 8326 8449 8451
+ 8316 1
+ 5 8443
= 8453 8454
spec 22 8298 4808
spec 8455 51 8456
subst 8325 8330 8327 8452 8457
subst 8325 8327 8300 8328 8458
refl 8321
law 8460
subst 8324 8320 8300 8459 8461
+ 8317 1
+ 51 8453
= 8463 8464
spec 6917 8299 6918
spec 8465 51 8466
subst 8319 8321 8301 8462 8467
s 8300
= 1 8318
+ 8300 0
s 8471
+ 8317 0
s 8473
= 8474 193
add0 8300
law 8476
refl 8472
law 8478
subst 8475 8471 8300 8477 8479
addS 8300 0
law 8481
subst 8319 8472 8469 8480 8482
refl 8310
law 8484
subst 8470 8310 8469 8483 8485
= 8307 193
= 8306 1
+ 1 8284
+ 1 8489
+ 51 8490
* 216 8491
+ 5 339
+ 5 8493
+ 51 8494
* 5027 8495
= 8496 1
+ 1 8295
+ 8491 8498
+ 5 8312
+ 8495 8500
= 8501 1
+ 8490 8498
+ 51 8503
+ 8494 8500
+ 51 8505
= 8506 216
= 8505 1
+ 8489 8498
+ 1 8509
+ 8493 8500
+ 5 8511
= 8512 8
= 8511 1
+ 8284 8498
+ 1 8515
+ 339 8500
+ 5 8517
= 8518 8
+ 339 8
+ 5 8356
= 8520 8521
spec 8363 1 8364
spec 8522 8295 8523
refl 8516
law 8525
subst 8519 8515 8297 8524 8526
+ 8493 1
= 8528 8521
spec 22 8284 4808
spec 8529 8498 8530
subst 8514 8516 8298 8527 8531
refl 8510
law 8533
subst 8513 8509 8298 8532 8534
+ 8494 1
+ 5 8528
= 8536 8537
spec 22 8489 4808
spec 8538 8498 8539
subst 8508 8510 8299 8535 8540
refl 8504
law 8542
subst 8507 8503 8299 8541 8543
+ 8495 1
+ 51 8536
= 8545 8546
spec 6917 8490 6918
spec 8547 8498 8548
subst 8502 8504 8300 8544 8549
* 51 8491
* 1 8491
+ 8551 8552
* 51 8495
* 5 8495
+ 8554 8555
= 8556 1
+ 8491 8552
+ 8495 8555
= 8559 8545
= 8555 1
* 1 8490
+ 52 8562
* 5 8494
+ 4859 8564
= 8565 1
+ 1 8562
+ 5 8564
= 8568 8
= 8564 1
* 1 8489
+ 8284 8571
* 5 8493
+ 339 8573
= 8574 8356
* 5 8
+ 339 59
= 8576 8577
spec 73 1 4913
spec 8578 8284 8579
refl 8572
law 8581
subst 8575 8571 8294 8580 8582
spec 8578 8489 8579
subst 8570 8572 8295 8583 8584
refl 8567
law 8586
subst 8569 8562 8295 8585 8587
+ 1 8564
= 8565 8589
refl 8563
law 8591
subst 8590 52 1 4921 8592
subst 8566 8567 8498 8588 8593
spec 4928 8490 4929
subst 8561 8563 8498 8594 8595
refl 8558
law 8597
subst 8560 8552 8498 8596 8598
+ 1 8555
= 8556 8600
= 8554 1
* 51 8490
+ 7042 8603
* 51 8494
+ 7042 8605
= 8606 1
+ 51 8603
+ 51 8605
= 8609 216
= 8605 1
* 51 8489
+ 55 8612
* 51 8493
+ 5335 8614
= 8615 1
+ 1 8612
+ 5 8614
= 8618 8
= 8614 1
* 51 8284
+ 55 8621
* 51 339
+ 5335 8623
= 8624 1
+ 1 8621
+ 5 8623
= 8627 8
spec 56 8284 909
refl 8626
law 8630
subst 8628 8621 8284 8629 8631
+ 1 8623
= 8624 8633
refl 8622
law 8635
subst 8634 55 1 5432 8636
subst 8625 8626 8489 8632 8637
spec 6332 1 6333
spec 6331 8284 8639
subst 8620 8622 8489 8638 8640
refl 8617
law 8642
subst 8619 8612 8489 8641 8643
+ 1 8614
= 8615 8645
refl 8613
law 8647
subst 8646 55 1 5432 8648
subst 8616 8617 8490 8644 8649
spec 6331 8489 8639
subst 8611 8613 8490 8650 8651
refl 8608
law 8653
subst 8610 8603 8490 8652 8654
+ 1 8605
= 8606 8656
refl 8604
law 8658
subst 8657 7042 51 7057 8659
subst 8607 8608 8491 8655 8660
spec 7064 8490 7065
subst 8602 8604 8491 8661 8662
refl 8553
law 8664
subst 8601 8551 8491 8663 8665
subst 8557 8558 8499 8599 8666
spec 5031 1 5032
spec 5030 8491 8668
subst 8497 8553 8499 8667 8669
subst 8497 8499 8300 8550 8670
* 216 8302
* 5027 8305
= 8673 5028
= 8305 1
* 216 216
* 5027 5027
= 8677 1
+ 216 8489
spec 6916 8489 7510
* 1 216
+ 7062 8681
* 51 5027
* 5 5027
+ 8683 8684
= 8685 1
+ 216 8681
+ 5027 8684
= 8688 6915
= 8684 1
+ 52 8284
+ 4859 339
+ 1 339
= 8692 8693
refl 8691
law 8695
subst 8694 52 1 4921 8696
spec 4928 1 4929
subst 8690 8691 8489 8697 8698
refl 8687
law 8700
subst 8689 8681 8489 8699 8701
+ 1 8684
= 8685 8703
= 8683 1
+ 7042 5335
= 8706 1
+ 51 55
+ 51 5335
= 8709 216
refl 8708
law 8711
subst 8710 55 1 5432 8712
+ 1 5335
= 8706 8714
refl 7063
law 8716
subst 8715 7042 51 7057 8717
subst 8707 8708 216 8713 8718
spec 7064 1 7065
subst 8705 7063 216 8719 8720
refl 8682
law 8722
subst 8704 7062 216 8721 8723
subst 8686 8687 8679 8702 8724
spec 5030 216 8668
subst 8678 8682 8679 8725 8726
subst 8678 8679 8491 8680 8727
* 216 193
* 5027 6
= 8730 5028
refl 8729
law 8732
subst 8731 193 216 7533 8733
* 1 6
= 8305 8735
refl 8302
law 8737
subst 8736 193 216 7533 8738
subst 8675 8729 8676 8734 8739
subst 8675 8676 8491 8728 8740
refl 8672
law 8742
subst 8674 8302 8491 8741 8743
* 1 8305
= 8306 8745
refl 8303
law 8747
subst 8746 193 216 7533 8748
subst 8488 8672 8492 8744 8749
subst 8488 8492 8300 8671 8750
refl 8304
law 8752
subst 8487 8303 8300 8751 8753
subst 8309 8469 8310 8486 8754
subst 8309 8310 8301 8468 8755
subst 8308 8304 8301 8756 8753
+ 51 216
+ 51 8489
* 8758 8759
+ 51 5027
+ 51 8493
* 8761 8762
= 8763 1
+ 1 8498
+ 51 8765
+ 8759 8766
+ 5 8500
+ 51 8768
+ 8762 8769
= 8770 1
+ 8489 8766
+ 51 8772
+ 8493 8769
+ 51 8774
= 8775 216
= 8774 1
+ 8284 8766
+ 1 8778
+ 339 8769
+ 5 8780
= 8781 8
= 8780 1
+ 8284 8765
+ 51 8784
+ 339 8768
+ 51 8786
= 8787 216
= 8786 1
spec 8522 8498 8523
subst 8789 8516 8298 8527 8790
refl 8785
law 8792
subst 8788 8784 8298 8791 8793
spec 8358 8765 8365
subst 8783 8785 8326 8794 8795
refl 8779
law 8797
subst 8782 8778 8326 8796 8798
spec 8529 8766 8530
subst 8777 8779 8327 8799 8800
subst 8777 8327 8300 8328 8801
refl 8773
law 8803
subst 8776 8772 8300 8802 8804
+ 8762 1
+ 51 8528
= 8806 8807
spec 6917 8489 6918
spec 8808 8766 8809
subst 8771 8773 8301 8805 8810
* 51 8759
* 216 8759
+ 8812 8813
* 51 8762
* 5027 8762
+ 8815 8816
= 8817 1
+ 8759 8813
+ 8762 8816
= 8820 8806
= 8816 1
+ 1 8294
+ 8759 8823
+ 5 8311
+ 8762 8825
= 8826 1
+ 8489 8823
+ 51 8828
+ 8493 8825
+ 51 8830
= 8831 216
= 8830 1
+ 8284 8823
+ 1 8834
+ 339 8825
+ 5 8836
= 8837 8
spec 8522 8294 8523
refl 8835
law 8840
subst 8838 8834 8498 8839 8841
spec 8529 8823 8530
subst 8833 8835 8765 8842 8843
refl 8829
law 8845
subst 8832 8828 8765 8844 8846
spec 8808 8823 8809
subst 8827 8829 8766 8847 8848
* 1 8759
+ 8812 8850
* 5 8762
+ 8815 8852
= 8853 1
+ 8759 8850
+ 8762 8852
= 8856 8806
= 8852 1
+ 52 8571
+ 4859 8573
= 8860 1
+ 1 8571
+ 5 8573
= 8863 8
refl 8862
law 8865
subst 8864 8571 8294 8580 8866
+ 1 8573
= 8860 8868
refl 8859
law 8870
subst 8869 52 1 4921 8871
subst 8861 8862 8823 8867 8872
spec 4928 8489 4929
subst 8858 8859 8823 8873 8874
refl 8855
law 8876
subst 8857 8850 8823 8875 8877
+ 1 8852
= 8853 8879
= 8815 1
+ 7042 8612
+ 7042 8614
= 8883 1
+ 51 8612
+ 51 8614
= 8886 216
refl 8885
law 8888
subst 8887 8612 8489 8641 8889
= 8883 8645
refl 8882
law 8892
subst 8891 7042 51 7057 8893
subst 8884 8885 8759 8890 8894
spec 7064 8489 7065
subst 8881 8882 8759 8895 8896
refl 8851
law 8898
subst 8880 8812 8759 8897 8899
subst 8854 8855 8824 8878 8900
spec 5030 8759 8668
subst 8822 8851 8824 8901 8902
subst 8822 8824 8766 8849 8903
refl 8819
law 8905
subst 8821 8813 8766 8904 8906
+ 1 8816
= 8817 8908
refl 8814
law 8910
subst 8909 8812 8759 8897 8911
subst 8818 8819 8767 8907 8912
* 8761 1
+ 55 5028
= 8914 8915
spec 5031 216 5032
spec 8916 8759 8917
subst 8764 8814 8767 8913 8918
subst 8764 8767 8301 8811 8919
* 193 1
s 8921
* 8758 8922
* 8761 8291
= 8924 8914
= 8291 1
+ 8489 51
+ 8493 51
= 8928 1
+ 51 8284
+ 1 8930
spec 6364 8284 6366
+ 8284 51
+ 1 8933
+ 339 51
+ 5 8935
= 8936 8
= 8356 8693
spec 15 8284 909
spec 8938 51 8939
refl 8934
law 8941
subst 8937 8933 8930 8940 8942
spec 8529 51 8530
subst 8929 8934 8931 8943 8944
subst 8929 8931 8759 8932 8945
s 8489
= 1 8928
+ 8489 0
s 8949
+ 8493 0
s 8951
= 8952 193
add0 8489
law 8954
refl 8950
law 8956
subst 8953 8949 8489 8955 8957
addS 8489 0
law 8959
subst 8929 8950 8947 8958 8960
refl 8927
law 8962
subst 8948 8927 8947 8961 8963
= 8291 193
= 8290 1
* 216 1
* 5027 5
= 8968 1
+ 55 8284
+ 5335 339
= 8971 8693
refl 8970
law 8973
subst 8972 55 1 5432 8974
spec 5030 1 8668
subst 8969 8970 8489 8975 8976
= 8290 64
refl 8921
law 8979
subst 8978 193 216 7533 8980
subst 8966 8967 8489 8977 8981
refl 8922
law 8983
subst 8965 8921 8489 8982 8984
subst 8926 8947 8927 8964 8985
subst 8926 8927 8759 8946 8986
refl 8923
law 8988
subst 8925 8922 8759 8987 8989
* 1 8291
= 8292 8991
s 193
= 8289 1
+ 216 51
+ 5027 51
= 8996 1
+ 51 7514
+ 51 7482
= 8999 216
refl 8998
law 9001
subst 9000 7514 216 7516 9002
spec 6916 51 7510
subst 8997 8998 8758 9003 9004
s 216
= 1 8996
+ 216 0
s 9008
+ 5027 0
s 9010
= 9011 193
add0 216
law 9013
refl 9009
law 9015
subst 9012 9008 216 9014 9016
addS 216 0
law 9018
subst 8997 9009 9006 9017 9019
refl 8995
law 9021
subst 9007 8995 9006 9020 9022
= 8289 193
refl 8993
law 9025
subst 9024 193 216 7533 9026
subst 8994 9006 8995 9023 9027
subst 8994 8995 8758 9005 9028
* 8993 8922
refl 9030
law 9031
subst 8992 8993 8758 9029 9032
subst 8293 8923 8760 8990 9033
subst 8293 8760 8301 8920 9034
subst 8293 8301 8304 8757 9035
subst 8287 193 5 8288 9036
mp 8280 8281 9037
intro 9038
mp 8277 909 9039
intro 9040
gen 9041
mp 196 8270 9042
intro 9043
dne 9044
intro 9045
gen 9046
mp 347 8268 9047
intro 9048
spec 198 1 909
= 0 1
imp 9051 89
imp 283 9052
spec 189 0 909
spec 9053 1 9054
mp 283 9055 909
subst 3602 1 0 909 3725
mp 9051 9056 9057
intro 9058
mp 192 9050 9059
intro 9060
gen 9061
mp 338 9049 9062
intro 9063
= 8 222
imp 9065 89
all 9066
imp 9067 89
imp 9068 322
imp 283 9069
all 9070
imp 9071 326
imp 9072 89
imp 9073 89
imp 283 9074
imp 9075 89
imp 9076 89
all 9077
imp 9078 89
imp 334 9079
all 9080
= 8 0
imp 9082 89
all 9083
imp 9084 89
imp 9085 322
imp 283 9086
all 9087
imp 9088 200
imp 9089 89
imp 9090 89
imp 283 9091
imp 9092 89
imp 9093 89
all 9094
imp 9095 89
ind 334
= 59 168
imp 9098 89
all 9099
imp 9100 89
imp 9085 9101
imp 283 9102
all 9103
imp 102 89
imp 9104 9105
imp 9106 89
imp 9107 89
imp 220 9108
imp 9109 89
spec 9094 193 909
mp 220 909 7447
= 216 0
imp 9113 89
all 9114
imp 9115 89
spec 181 0 909
imp 108 283
imp 279 9118
all 9119
spec 125 51 909
spec 9120 1 9121
spec 9119 0 9122
mp 283 9123 909
mp 9085 9124 909
mp 9116 9117 9125
intro 9126
dne 9127
intro 9128
intro 9129
gen 9130
mp 9104 909 9131
mp 102 9132 3376
intro 9133
mp 9107 9112 9134
intro 9135
mp 9110 9111 9136
intro 9137
mp 9096 9097 9138
= 8 561
imp 9140 89
all 9141
imp 9142 89
imp 9143 322
imp 283 9144
all 9145
imp 635 89
imp 9146 9147
imp 9148 89
imp 9149 89
imp 283 9150
imp 9151 89
imp 9152 89
all 9153
imp 9154 89
* 5 168
= 216 9156
imp 9157 89
all 9158
imp 9159 89
* 17 222
= 59 9161
imp 9162 89
all 9163
imp 9164 89
imp 9068 9165
imp 283 9166
all 9167
= 113 9156
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9168 9173
imp 9174 89
imp 9175 89
imp 9160 9176
imp 9177 89
spec 9153 8735 909
= 216 168
imp 9180 89
all 9181
imp 9182 89
spec 290 1 909
spec 289 6 9184
mp 283 9185 909
spec 220 5 909
mp 9183 9186 9187
mp 9160 909 9188
= 1 168
imp 9190 89
= 70 112
imp 9192 89
all 9193
imp 9194 89
= 70 148
imp 9196 89
all 9197
imp 9198 89
imp 9195 9199
spec 303 1 909
spec 302 5 9201
spec 9200 168 9202
imp 363 416
imp 283 9204
spec 9205 1 909
mp 283 9206 909
spec 305 17 6747
spec 209 168 4138
mp 9068 9209 909
mp 9191 9210 909
mp 226 9208 9211
mp 318 9207 9212
mp 322 9203 9213
mp 9165 909 9214
intro 9215
= 64 9156
spec 9163 5 909
= 6870 9161
subst 3602 1 168 909 3725
* 1 222
= 227 9221
spec 66 168 909
spec 9222 5 9223
subst 9219 168 1 9220 9224
mp 9217 9218 9225
intro 9226
mp 9165 909 9227
intro 9228
mp 9191 9216 9229
intro 9230
dne 9231
intro 9232
intro 9233
gen 9234
mp 9168 909 9235
= 8 9156
imp 9237 89
all 9238
imp 9239 89
spec 2510 1 2511
spec 4305 8735 9241
mp 121 9242 909
spec 313 1 909
spec 312 6 9244
mp 9183 9245 9187
mp 9240 9243 9246
mp 9172 9236 9247
intro 9248
mp 9175 9189 9249
intro 9250
mp 9178 9179 9251
intro 9252
intro 9253
mp 121 909 909
intro 9255
intro 9256
mp 327 909 9257
intro 9258
dne 9259
mp 121 9254 9260
intro 9261
mp 325 909 909
intro 9263
intro 9264
mp 327 909 9265
intro 9266
dne 9267
mp 325 9262 9268
intro 9269
mp 328 909 909
intro 9271
intro 9272
mp 330 909 9273
intro 9274
dne 9275
mp 328 9270 9276
intro 9277
mp 330 909 2695
intro 9279
dne 9280
mp 283 9278 9281
intro 9282
mp 331 9283 909
mp 9155 909 9284
intro 9285
gen 9286
mp 333 909 9287
intro 9288
dne 9289
intro 9290
gen 9291
mp 9081 9139 9292
gen 9293
mp 336 9064 9294
intro 9295
+ 4862 1
= 9297 69
imp 9298 89
all 9299
imp 9300 89
= 25 4862
imp 9302 89
all 9303
imp 9304 89
= 113 5716
imp 9306 89
all 9307
imp 9308 89
+ 5716 1
= 9310 5
imp 9311 89
all 9312
imp 9313 89
imp 9314 121
imp 9309 9315
spec 4306 4859 4307
spec 9316 59 9317
= 5 4859
spec 4145 4859 4146
= 1 4862
refl 4859
law 9322
subst 9321 4859 5 4885 9323
mp 9319 9320 9324
mp 9305 9318 9325
= 9310 148
imp 9327 89
all 9328
imp 9329 89
imp 283 9330
imp 6555 9331
= 147 5727
imp 9333 89
all 9334
imp 9335 89
imp 108 9336
imp 4358 9337
all 9338
= 2222 112
imp 9340 89
all 9341
imp 9342 89
* 364 17
+ 9344 1
= 9345 148
imp 9346 89
all 9347
imp 9348 89
imp 108 9349
imp 9343 9350
all 9351
all 9352
spec 157 5 909
spec 9353 5 9354
spec 9339 51 9355
spec 9332 1 9356
mp 2726 9357 2728
mp 283 9358 909
mp 9301 9326 9359
intro 9360
gen 9361
gen 9362
mp 314 9296 9363
intro 9364
+ 7484 1
= 9366 7482
imp 9367 89
all 9368
imp 9369 89
= 5594 18
imp 9371 89
all 9372
imp 9373 89
imp 9374 4303
all 9375
spec 166 5 909
spec 9376 1 9377
spec 164 51 9378
= 169 7482
imp 9380 89
all 9381
imp 9382 89
= 9366 168
imp 9384 89
all 9385
imp 9386 89
+ 5879 1
= 9388 222
imp 9389 89
all 9390
imp 9391 89
= 9388 5
imp 9393 89
all 9394
imp 9395 89
imp 972 9396
imp 9392 9397
+ 5040 1
= 9399 17
imp 9400 89
all 9401
imp 9402 89
= 9399 5
imp 9404 89
all 9405
imp 9406 89
imp 108 9407
imp 9403 9408
all 9409
spec 125 7482 909
spec 9410 6 9411
spec 9398 7514 9412
= 7482 6
imp 7486 9396
spec 110 7482 909
spec 9415 6 9416
refl 6
law 9418
subst 9190 6 5027 7503 9419
subst 7486 5027 6 9420 7483
mp 9414 9417 9421
mp 9387 9413 9422
= 7 7482
imp 9424 89
all 9425
imp 9426 89
= 665 168
imp 9428 89
all 9429
imp 9430 89
imp 186 972
imp 9431 9432
spec 985 193 986
spec 9433 7514 9434
mp 173 9435 909
= 193 7514
imp 7513 186
spec 110 193 909
spec 9438 7514 9439
subst 7517 7514 216 7516 7531
subst 7513 216 7514 9441 7533
mp 9437 9440 9442
mp 9427 9436 9443
mp 9383 9423 9444
mp 9370 9379 9445
intro 9446
gen 9447
gen 9448
mp 307 9365 9449
intro 9450
= 5373 348
imp 9452 89
all 9453
imp 9454 89
* 112 64
= 9456 69
spec 9453 64 909
* 127 5526
= 9459 1
* 292 5
* 5727 17
= 9462 6870
refl 9461
law 9464
subst 9463 292 17 909 9465
= 1 9462
spec 6236 1 6237
spec 5762 5 9468
subst 9467 9461 9456 9469 9465
subst 9460 9461 69 9466 9470
mp 9457 9458 9471
intro 9472
mp 9455 909 9473
intro 9474
gen 9475
mp 295 909 9476
intro 9477
dne 9478
intro 9479
gen 9480
gen 9481
gen 9482
mp 304 9451 9483
intro 9484
+ 7042 1
= 9486 69
imp 9487 89
all 9488
imp 9489 89
= 216 7042
imp 9491 89
all 9492
imp 9493 89
= 9486 5
imp 9495 89
all 9496
imp 9497 89
imp 9498 283
imp 9494 9499
spec 9120 7042 9121
spec 9500 59 9501
= 51 7042
= 51 1
imp 9504 283
spec 110 51 909
spec 9505 7042 9506
= 1 7042
refl 7042
law 9509
subst 9508 7042 51 7057 9510
mp 9503 9507 9511
mp 9494 9502 9512
= 9486 148
imp 9514 89
all 9515
imp 9516 89
imp 283 9517
imp 493 9518
= 4378 5727
imp 9520 89
all 9521
imp 9522 89
imp 108 9523
imp 359 9524
all 9525
spec 4393 5 4394
spec 9526 51 9527
spec 9519 1 9528
mp 279 9529 909
mp 283 9530 909
mp 9490 9513 9531
intro 9532
intro 9533
gen 9534
gen 9535
mp 291 9485 9536
intro 9537
imp 255 89
all 9539
= 3394 17
imp 9541 89
all 9542
imp 9543 89
imp 9544 89
imp 616 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
* 193 5
spec 239 9551 909
spec 9550 17 9552
imp 624 89
all 9554
imp 9555 89
spec 9554 1 909
imp 3401 624
* 381 1
+ 9559 5
= 9560 512
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 874 9565
imp 9566 89
imp 9567 883
all 9568
= 248 519
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
imp 246 9574
imp 9575 89
= 519 257
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 246 9581
imp 9582 89
imp 9576 9583
all 9584
all 9585
spec 268 112 909
spec 9586 17 9587
spec 9569 5 9588
spec 9558 1 9589
mp 255 9590 909
mp 264 9557 9591
intro 9592
mp 9556 909 9593
intro 9594
gen 9595
mp 9540 9553 9596
intro 9597
dne 9598
gen 9599
gen 9600
gen 9601
mp 275 9538 9602
intro 9603
mp 254 909 3533
intro 9605
dne 9606
mp 246 909 9607
mp 252 909 909
intro 9609
intro 9610
mp 254 909 9611
intro 9612
dne 9613
spec 464 1 909
= 1 3546
subst 9616 248 127 909 3557
subst 1856 248 257 3558 9617
mp 258 9615 9618
intro 9619
mp 466 909 9620
intro 9621
gen 9622
mp 251 9614 9623
intro 9624
dne 9625
mp 261 9608 9626
intro 9627
intro 9628
gen 9629
gen 9630
gen 9631
gen 9632
mp 269 9604 9633
intro 9634
= 228 168
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 226 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 238 9645
all 9646
= 7 168
imp 9648 89
all 9649
imp 9650 89
+ 8271 5
= 9652 0
imp 9653 89
all 9654
imp 9655 89
imp 9656 89
imp 9651 9657
imp 9658 89
imp 9659 89
all 9660
imp 9661 89
ind 238
+ 58 0
= 9664 0
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
imp 220 9669
imp 9670 89
spec 9660 0 909
* 193 0
+ 9673 0
= 9674 0
spec 9666 0 909
* 6 0
+ 9677 0
= 9678 1
mul0 193
law 9680
add0 9673
law 9682
subst 9679 9673 0 9681 9683
mp 9675 9676 9684
intro 9685
mp 9668 9112 9686
intro 9687
mp 9671 9672 9688
intro 9689
mp 9662 9663 9690
+ 571 5
= 9692 222
imp 9693 89
all 9694
imp 9695 89
imp 9696 89
imp 6533 9697
imp 9698 89
imp 9699 89
all 9700
imp 9701 89
mp 232 909 909
intro 9703
intro 9704
mp 234 909 9705
intro 9706
dne 9707
+ 3598 5
= 9709 561
imp 9710 89
all 9711
imp 9712 89
imp 9713 89
imp 6624 9714
imp 9715 89
imp 9716 89
all 9717
imp 9718 89
= 6 222
imp 9720 89
s 168
+ 9722 1
= 9723 561
imp 9724 89
all 9725
imp 9726 89
+ 571 168
= 9728 222
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 9727 9733
imp 9734 89
spec 9717 6 909
imp 7481 89
s 222
+ 9738 1
= 9739 5
imp 9740 89
all 9741
imp 9742 89
imp 9737 9743
imp 972 9744
spec 210 6 909
spec 9745 222 9746
mp 2734 9747 909
mp 9721 9748 909
mp 9727 909 9749
+ 227 6
= 9751 168
spec 9730 1 909
+ 568 168
= 9754 1
s 228
s 3580
= 9757 193
refl 9756
law 9759
subst 9758 228 17 909 9760
addS 227 5
law 9762
subst 9755 9756 168 9761 9763
mp 9752 9753 9764
intro 9765
mp 9732 9750 9766
intro 9767
mp 9735 9736 9768
intro 9769
mp 9719 909 9770
intro 9771
+ 571 0
= 9773 222
imp 9774 89
all 9775
imp 9776 89
imp 9777 89
imp 4366 9778
imp 9779 89
spec 9717 0 909
spec 220 112 909
mp 4366 909 9782
* 222 193
+ 9784 0
= 9785 168
spec 9775 193 909
+ 4031 0
= 9788 1
+ 227 222
= 3871 1
+ 64 1
+ 64 168
= 9792 9793
= 1 561
subst 9190 6 222 909 9419
refl 222
law 9797
subst 9795 222 6 9796 9798
+ 58 6
refl 9800
law 9801
subst 9794 6 222 9799 9802
subst 9791 9751 168 9764 9803
mulS 222 1
law 9805
add0 9784
law 9807
subst 9789 9784 9790 9806 9808
subst 9789 9790 168 9804 9809
mp 9786 9787 9810
intro 9811
mp 9777 9783 9812
intro 9813
mp 9780 9781 9814
intro 9815
mp 9719 909 9816
intro 9817
mp 9721 9772 9818
intro 9819
dne 9820
mp 9719 909 9821
intro 9822
gen 9823
mp 231 9708 9824
intro 9825
dne 9826
intro 9827
mp 234 909 3760
intro 9829
dne 9830
mp 226 9828 9831
mp 9702 909 9832
intro 9833
gen 9834
mp 237 909 9835
intro 9836
dne 9837
intro 9838
gen 9839
mp 9647 9691 9840
gen 9841
mp 240 9635 9842
intro 9843
imp 97 220
spec 175 0 909
spec 9845 1 9846
mp 97 9847 6515
gen 9848
mp 221 9844 9849
intro 9850
spec 985 1 986
spec 6509 5 9852
spec 1749 1 1750
mp 108 9854 909
mp 187 9855 909
mp 186 9853 9856
mp 204 9857 909
mp 959 960 9858
intro 9859
dne 9860
intro 9861
intro 9862
gen 9863
gen 9864
mp 215 9851 9865
intro 9866
mp 192 9050 909
spec 718 1 909
+ 561 5
= 9870 1
= 1 133
refl 135
law 9873
subst 9872 135 17 909 9874
subst 4676 17 135 9875 4683
= 9870 128
+ 51 2517
+ 112 193
+ 127 6
= 1 9880
= 9880 1
+ 112 216
+ 127 5027
= 9884 1
+ 51 113
+ 51 2106
= 9887 216
spec 5265 1 5266
refl 9886
law 9890
subst 9888 113 2517 9889 9891
+ 127 216
+ 51 128
= 9893 9894
spec 5277 51 5278
spec 9895 1 9896
subst 9885 9886 9878 9892 9897
= 9880 128
refl 9879
law 9900
subst 9899 193 216 7533 9901
subst 9882 9883 9878 9898 9902
subst 9881 9879 9878 9903 9901
+ 5671 1
+ 5008 5
= 9906 1
+ 5008 1
= 9908 9894
spec 6917 112 6918
spec 9909 1 9910
subst 9907 9886 9878 9892 9911
= 9870 13
refl 665
law 9914
subst 9913 222 5671 5897 9915
subst 9871 9905 9878 9912 9916
subst 9871 9878 9879 9904 9917
subst 9877 193 5 8288 9918
subst 9871 135 17 9876 9919
mp 6504 9869 9920
intro 9921
mp 720 909 9922
intro 9923
gen 9924
mp 196 9868 9925
intro 9926
dne 9927
mp 6507 909 9928
intro 9929
= 112 1
= 112 113
= 1 5883
refl 7489
law 9934
subst 9933 7489 17 7905 9935
subst 9932 0 1 9057 9936
subst 9931 25 5 909 9937
mp 37 909 9938
intro 9939
dne 9940
mp 6507 909 9941
intro 9942
mp 192 9930 9943
intro 9944
dne 9945
mp 6507 909 9946
intro 9947
gen 9948
mp 107 909 9949
intro 9950
dne 9951
intro 9952
intro 9953
gen 9954
gen 9955
mp 211 9867 9956
intro 9957
imp 186 89
= 8 168
imp 9960 89
all 9961
imp 9962 89
imp 9959 9963
all 9964
imp 206 9965
all 9966
imp 97 89
imp 9968 9085
all 9969
ind 206
mp 97 909 6515
intro 9972
dne 9973
intro 9974
gen 9975
mp 9970 9971 9976
= 25 222
imp 9978 89
all 9979
imp 9980 89
spec 175 1 909
spec 174 17 9982
imp 9147 363
spec 9984 1 909
= 562 6
imp 9986 89
all 9987
imp 9988 89
imp 635 9989
spec 175 17 909
spec 9990 1 9991
mp 121 9992 909
subst 982 193 5 8288 9993
mp 6507 909 9994
intro 9995
mp 326 9985 9996
mp 318 9983 9997
subst 9143 193 5 8288 9998
mp 9981 909 9999
intro 10000
gen 10001
mp 196 9868 10002
intro 10003
dne 10004
mp 9963 909 10005
intro 10006
spec 97 6 909
subst 9068 0 1 9057 10008
mp 9963 909 10009
intro 10010
mp 192 10007 10011
intro 10012
dne 10013
intro 10014
gen 10015
intro 10016
gen 10017
mp 9967 9977 10018
mp 207 9958 10019
intro 10020
= 193 0
imp 10022 89
= 6 193
imp 10024 89
all 10025
imp 10026 89
imp 10023 10027
imp 198 10028
all 10029
= 0 0
imp 10031 89
= 0 193
imp 10033 89
all 10034
imp 10035 89
imp 10032 10036
ind 198
refl 0
law 10039
mp 10031 909 10040
intro 10041
dne 10042
intro 10043
mp 10037 10038 10044
= 193 193
spec 10025 1 909
refl 193
law 10048
mp 10046 10047 10049
intro 10050
intro 10051
intro 10052
gen 10053
mp 10030 10045 10054
mp 199 10021 10055
intro 10056
mp 186 9853 909
spec 110 1 909
spec 109 5 10059
subst 1781 5 1 909 1783
mp 3602 10060 10061
mp 204 10058 10062
mp 959 960 10063
intro 10064
intro 10065
gen 10066
gen 10067
mp 190 10057 10068
intro 10069
nz 1
law 10071
+ 5 193
= 10073 7487
+ 1 6
= 10075 7519
= 6 0
imp 10076 10077
+ 1 168
= 10079 13
= 168 5
imp 10080 10081
all 10082
spec 46 193 909
spec 10083 0 10084
spec 10078 5 10085
+ 17 6
= 10087 1
= 1 7489
refl 7487
law 10090
subst 10089 7487 5 7493 10091
subst 7465 5 7487 10092 909
+ 17 5027
= 10094 1
+ 17 216
= 10096 7475
spec 5118 51 5119
spec 10097 1 10098
subst 10095 6363 7462 7473 10099
= 10087 25
refl 10073
law 10102
subst 10101 193 216 7533 10103
subst 10088 6362 7462 10100 10104
subst 10088 7462 7 7508 10105
subst 10088 7 7487 10093 10106
mp 10074 10086 10107
mp 10022 10072 10108
mp 89 909 10109
intro 10110
gen 10111
mp 179 909 10112
intro 10113
dne 10114
intro 10115
gen 10116
mp 182 10070 10117
intro 10118
spec 9429 1 909
= 2082 193
= 1 135
refl 25
law 10123
subst 10122 25 5 909 10124
subst 1781 5 25 10125 1783
= 2082 1
+ 51 42
s 25
= 1 2083
= 2083 1
+ 42 51
+ 5 112
+ 10133 51
= 10134 1
+ 1 7466
spec 6364 17 6366
+ 1 7484
+ 5 5879
= 10139 8
refl 10138
law 10141
subst 10140 7484 7466 7900 10142
+ 10133 1
= 10144 5116
spec 22 17 4808
spec 10145 51 10146
subst 10135 10138 10136 10143 10147
subst 10135 10136 10128 10137 10148
s 42
= 1 10134
+ 42 0
s 10152
+ 10133 0
s 10154
= 10155 193
add0 42
law 10157
refl 10153
law 10159
subst 10156 10152 42 10158 10160
addS 42 0
law 10162
subst 10135 10153 10150 10161 10163
refl 10132
law 10165
subst 10151 10132 10150 10164 10166
= 2083 193
spec 2518 1 2519
refl 10129
law 10170
subst 10168 25 42 10169 10171
subst 10131 10150 10132 10167 10172
subst 10131 10132 10128 10149 10173
subst 10130 10129 10128 10174 10171
+ 5671 5
= 10176 1
+ 51 135
= 10178 216
refl 7475
law 10180
subst 10179 25 42 10169 10181
= 9905 9886
spec 6917 17 6918
spec 10183 1 10184
subst 10177 7475 10128 10182 10185
= 2082 13
refl 169
law 10188
subst 10187 168 7466 7915 10189
subst 10127 7474 10128 10186 10190
subst 10127 10128 10129 10175 10191
subst 10121 25 5 10126 10192
mp 170 10120 10193
intro 10194
mp 9431 909 10195
intro 10196
gen 10197
mp 107 909 10198
intro 10199
dne 10200
intro 10201
gen 10202
gen 10203
mp 176 10119 10204
intro 10205
spec 130 1 909
+ 113 5
= 10208 18
= 5594 113
= 2106 112
imp 10210 10211
= 2159 8
= 825 5
imp 10213 10214
all 10215
spec 40 113 909
spec 10216 17 10217
spec 10212 5 10218
+ 2106 17
= 10220 1
+ 1 10133
+ 133 5
= 1 10223
= 10223 1
+ 17 127
+ 10226 5
= 10227 1
+ 5 2517
spec 32 112 5134
+ 17 2106
= 10231 25
refl 5116
law 10233
subst 10232 113 2517 9889 10234
+ 10226 1
+ 17 128
= 10236 10237
spec 4765 112 4766
spec 10238 1 10239
subst 10228 5116 10229 10235 10240
subst 10228 10229 10222 10230 10241
= 10223 13
spec 5265 5 5266
refl 159
law 10245
subst 10243 135 10133 10244 10246
subst 10225 10144 10222 10242 10247
subst 10224 159 10222 10248 10246
+ 2517 5
+ 5 127
+ 10251 17
= 10252 1
+ 1 135
+ 5 133
= 10255 8
refl 10254
law 10257
subst 10256 135 10133 10244 10258
+ 10251 1
= 10260 5286
spec 22 112 4808
spec 10261 5 10262
subst 10253 10254 10222 10259 10263
= 10220 42
refl 10208
law 10266
subst 10265 113 2517 9889 10267
subst 10221 10250 10222 10264 10268
subst 10221 10222 159 10249 10269
subst 10221 159 18 909 10270
mp 10209 10219 10271
mp 114 10207 10272
intro 10273
mp 132 909 10274
intro 10275
gen 10276
mp 162 909 10277
intro 10278
dne 10279
intro 10280
gen 10281
gen 10282
gen 10283
mp 167 10206 10284
intro 10285
* 364 112
+ 10287 1
= 10288 146
imp 10289 89
all 10290
imp 10291 89
* 512 127
+ 10293 1
= 10294 10287
imp 10295 89
all 10296
imp 10297 89
+ 5502 5373
+ 10287 10299
= 10300 146
spec 10296 10299 909
+ 5527 64
+ 10293 10303
= 10304 6020
= 1 754
refl 475
law 10307
subst 10306 475 127 909 10308
subst 3548 127 475 10309 3550
* 754 5
+ 5527 10311
+ 10293 10312
* 754 1
= 10313 10314
= 1 2106
refl 113
law 10317
subst 10316 113 17 909 10318
subst 4676 17 113 10319 4683
= 10313 1
+ 5502 5642
+ 4689 10322
+ 64 10323
* 475 113
* 754 2106
= 1 10326
= 10326 1
+ 5 364
* 10329 2517
+ 17 512
* 10331 10251
= 10332 1
+ 64 5502
+ 4689 5642
+ 10334 10335
+ 5526 5527
* 127 512
+ 4708 10338
+ 10337 10339
= 10340 1
+ 5502 10335
+ 64 10342
+ 5527 10339
+ 5526 10344
= 10345 5545
+ 5527 4735
+ 4708 6902
= 10347 10348
spec 7959 4689 7960
spec 10349 5642 10350
refl 10343
law 10352
subst 10346 10342 10323 10351 10353
+ 10337 1
+ 5526 6902
= 10355 10356
spec 5662 5502 5663
spec 10357 10335 10358
subst 10341 10343 10324 10354 10359
* 5 2517
* 364 2517
+ 10361 10362
* 17 10251
* 512 10251
+ 10364 10365
= 10366 1
+ 10334 10362
+ 10337 10365
= 10369 10355
= 10365 1
+ 5024 10287
+ 5346 10293
= 10373 1
+ 4689 10287
+ 4708 10293
= 10376 4735
spec 5353 112 5354
refl 10375
law 10379
subst 10377 10287 5642 10378 10380
+ 1 10293
= 10373 10382
refl 10372
law 10384
subst 10383 5024 4689 5355 10385
subst 10374 10375 10335 10381 10386
* 512 8
+ 5346 5352
= 10388 10389
* 519 8
* 519 5
+ 10392 8103
= 10391 10393
all 10394
spec 74 364 909
spec 10395 1 10396
spec 10390 112 10397
subst 10371 10372 10335 10387 10398
refl 10368
law 10400
subst 10370 10362 10335 10399 10401
+ 1 10365
= 10366 10403
= 10364 1
+ 59 5502
+ 69 5527
= 10407 7779
refl 10406
law 10409
subst 10408 59 64 6962 10410
spec 4876 1 4877
spec 72 112 10412
subst 10405 10406 10334 10411 10413
refl 10363
law 10415
subst 10404 10361 10334 10414 10416
subst 10367 10368 10336 10402 10417
* 10331 1
+ 70 5352
= 10419 10420
* 135 1
+ 292 59
= 10422 10423
all 10424
spec 80 5 909
spec 10425 364 10426
spec 10421 2517 10427
subst 10333 10363 10336 10418 10428
subst 10333 10336 10324 10360 10429
* 10329 113
* 10331 2106
= 10432 10419
refl 10431
law 10434
subst 10433 113 2517 9889 10435
* 1 2106
= 10326 10437
spec 4970 5 4971
refl 10325
law 10440
subst 10438 475 10329 10439 10441
subst 10328 10431 10330 10436 10442
subst 10328 10330 10324 10430 10443
subst 10327 10325 10324 10444 10441
+ 4689 5502
+ 64 10446
+ 5642 10447
+ 4708 5527
+ 5526 10449
+ 10338 10450
= 10451 1
+ 5642 10446
+ 64 10453
+ 10338 10449
+ 5526 10455
= 10456 5545
= 10455 1
+ 5642 5502
+ 4689 10459
+ 10338 5527
+ 4708 10461
= 10462 4735
+ 10338 1
+ 1 10338
= 10464 10465
spec 15 5642 909
spec 10466 5502 10467
refl 10460
law 10469
subst 10463 10459 10322 10468 10470
+ 10338 4735
+ 4708 10464
= 10472 10473
* 364 519
+ 10475 8
+ 10475 1
+ 5 10477
= 10476 10478
all 10479
spec 34 5642 909
spec 10480 4689 10481
spec 10474 5502 10482
subst 10458 10460 10323 10471 10483
refl 10454
law 10485
subst 10457 10453 10323 10484 10486
+ 10338 5545
+ 5526 10464
= 10488 10489
spec 10480 64 10481
spec 10490 10446 10491
subst 10452 10454 10324 10487 10492
* 475 1
+ 5502 10494
+ 5642 10495
+ 10338 10312
= 10497 10464
= 10312 1
+ 64 4689
+ 5502 10500
+ 5526 4708
+ 5527 10502
= 10503 1
+ 5502 4689
+ 64 10505
+ 5527 4708
+ 5526 10507
= 10508 5545
spec 7780 4689 7781
refl 10506
law 10511
subst 10509 10505 10446 10510 10512
+ 5527 5545
= 10514 10356
spec 7959 64 7960
spec 10515 4689 10516
subst 10504 10506 10447 10513 10517
= 10312 6902
= 10311 1
* 10329 1
* 10331 5
= 10522 1
+ 59 5024
+ 69 5346
= 10525 1
+ 64 5024
+ 5526 5346
= 10528 5545
refl 10527
law 10530
subst 10529 5024 4689 5355 10531
= 10525 5359
refl 10524
law 10534
subst 10533 59 64 6962 10535
subst 10526 10527 10500 10532 10536
spec 10421 1 10427
subst 10523 10524 10500 10537 10538
= 10311 64
refl 10494
law 10541
subst 10540 475 10329 10439 10542
subst 10520 10521 10500 10539 10543
refl 10495
law 10545
subst 10519 10494 10500 10544 10546
subst 10499 10501 10447 10518 10547
refl 10496
law 10549
subst 10498 10495 10447 10548 10550
+ 1 10312
= 10313 10552
+ 10287 10495
refl 10554
law 10555
subst 10553 10287 5642 10378 10556
subst 10321 10496 10448 10551 10557
subst 10321 10448 10324 10493 10558
subst 10321 10324 10325 10445 10559
subst 10315 113 17 10320 10560
subst 10305 475 127 10310 10561
mp 10301 10302 10562
intro 10563
mp 10298 909 10564
intro 10565
gen 10566
mp 116 909 10567
intro 10568
dne 10569
mp 10292 909 10570
intro 10571
gen 10572
mp 131 909 10573
intro 10574
dne 10575
intro 10576
intro 10577
gen 10578
gen 10579
gen 10580
gen 10581
mp 158 10286 10582
intro 10583
+ 2049 1
= 10585 133
imp 10586 89
all 10587
imp 10588 89
+ 2068 1
= 10590 2049
imp 10591 89
all 10592
imp 10593 89
+ 2049 8
= 10595 133
spec 10592 8 909
+ 2068 18
= 10598 2517
+ 754 1
= 10598 10600
= 10598 1
+ 112 364
+ 5 10603
+ 1 10604
+ 475 113
+ 754 2106
= 1 10607
= 10607 1
+ 10329 2517
+ 10331 10251
= 10611 1
+ 1 10603
+ 5 10613
spec 32 10603 5134
+ 364 2517
+ 5 10616
+ 512 10251
+ 17 10618
= 10619 25
= 10618 1
+ 1 2049
+ 5 2068
= 10623 8
spec 4970 112 4971
refl 10622
law 10626
subst 10624 2049 10603 10625 10627
+ 512 8
+ 5 2234
= 10629 10630
+ 519 8
+ 5 2249
= 10632 10633
all 10634
spec 34 364 909
spec 10635 1 10636
spec 10631 112 10637
subst 10621 10622 10613 10628 10638
refl 10617
law 10640
subst 10620 10616 10613 10639 10641
+ 10331 1
+ 17 2234
= 10643 10644
spec 4765 364 4766
spec 10645 2517 10646
subst 10612 10617 10614 10642 10647
subst 10612 10614 10605 10615 10648
+ 10329 113
+ 10331 2106
= 10651 10643
refl 10650
law 10653
subst 10652 113 2517 9889 10654
+ 1 2106
= 10607 10656
refl 10606
law 10658
subst 10657 475 10329 10439 10659
subst 10609 10650 10610 10655 10660
subst 10609 10610 10605 10649 10661
subst 10608 10606 10605 10662 10659
+ 10603 13
+ 127 512
+ 10665 4817
= 10666 1
+ 1 10329
+ 112 10668
+ 5 10331
+ 127 10670
= 10671 1
+ 112 10329
+ 1 10673
+ 127 10331
+ 5 10675
= 10676 8
+ 127 25
= 10678 10237
spec 5277 5 5278
spec 10679 364 10680
refl 10674
law 10682
subst 10677 10673 10604 10681 10683
spec 5287 10329 5288
subst 10672 10674 10605 10684 10685
+ 364 13
+ 112 10687
+ 512 4817
+ 127 10689
= 10690 128
= 10689 1
+ 1 475
+ 5 754
= 10694 8
refl 10693
law 10696
subst 10695 475 10329 10439 10697
spec 10631 5 10637
subst 10692 10693 10668 10698 10699
refl 10688
law 10701
subst 10691 10687 10668 10700 10702
+ 10665 1
+ 127 2234
= 10704 10705
+ 475 1
= 10707 5274
all 10708
spec 23 112 909
spec 10709 364 10710
spec 10706 13 10711
subst 10667 10688 10669 10703 10712
subst 10667 10669 10605 10686 10713
+ 10603 8
+ 10665 18
= 10716 10704
refl 10715
law 10718
subst 10717 8 13 5076 10719
+ 1 18
= 10598 10721
refl 10595
law 10723
subst 10722 2049 10603 10625 10724
subst 10602 10715 10664 10720 10725
subst 10602 10664 10605 10714 10726
subst 10602 10605 10606 10663 10727
subst 10601 113 17 10320 10728
subst 10599 475 127 10310 10729
mp 10596 10597 10730
intro 10731
mp 10594 909 10732
intro 10733
gen 10734
mp 116 909 10735
intro 10736
dne 10737
mp 10589 909 10738
intro 10739
gen 10740
mp 131 909 10741
intro 10742
dne 10743
intro 10744
intro 10745
gen 10746
gen 10747
gen 10748
gen 10749
mp 145 10584 10750
intro 10751
= 5285 17
spec 9341 8 909
+ 364 18
= 10755 1
= 10755 13
= 1 825
subst 10758 2106 112 909 2318
refl 112
law 10760
subst 6702 112 2106 10759 10761
+ 1 10251
+ 825 5
= 1 10764
= 10764 1
+ 2514 5
= 10767 1
+ 5 3582
spec 32 127 5134
+ 17 475
= 10771 25
spec 5041 1 5042
refl 5286
law 10774
subst 10772 128 3582 10773 10775
+ 2514 1
+ 17 2222
= 10777 10778
spec 4765 127 4766
spec 10779 1 10780
subst 10768 5286 10769 10776 10781
subst 10768 10769 10763 10770 10782
= 10764 13
spec 5041 5 5042
refl 5594
law 10786
subst 10784 2106 10251 10785 10787
subst 10766 10260 10763 10783 10788
subst 10765 5594 10763 10789 10787
+ 127 13
+ 364 4817
= 10792 1
+ 5 825
= 10794 8
refl 10656
law 10796
subst 10795 2106 10251 10785 10797
all 10631
spec 34 127 909
spec 10799 1 10800
spec 5276 5 10801
subst 10793 10656 10763 10798 10802
= 10755 2222
refl 5285
law 10805
subst 10804 8 13 5076 10806
subst 10756 10791 10763 10803 10807
subst 10756 10763 5594 10790 10808
subst 10757 2106 112 10762 10809
subst 10756 113 17 10320 10810
mp 10753 10754 10811
intro 10812
mp 9343 909 10813
intro 10814
gen 10815
mp 116 909 10816
intro 10817
dne 10818
mp 4303 909 10819
intro 10820
gen 10821
mp 116 909 10822
intro 10823
dne 10824
intro 10825
intro 10826
gen 10827
gen 10828
gen 10829
mp 126 10752 10830
intro 10831
= 7487 1
spec 106 0 909
= 7489 1
subst 10835 5 1 909 7493
mp 10833 10834 10836
intro 10837
intro 10838
gen 10839
gen 10840
mp 111 10832 10841
intro 10842
= 7514 193
spec 100 51 909
= 1 6
subst 10846 193 216 7533 10049
subst 7518 216 193 10847 7516
mp 10844 10845 10848
intro 10849
gen 10850
mp 103 10843 10851
intro 10852
spec 95 1 909
spec 3 1 909
mp 3 10854 10855
intro 10856
gen 10857
mp 98 10853 10858
intro 10859
= 7519 1
spec 90 0 909
mp 10861 10862 7523
intro 10863
gen 10864
mp 93 10860 10865
intro 10866
* 69 193
* 5 193
* 17 10869
= 10868 10870
imp 84 10871
all 10872
* 59 0
* 1 0
* 5 10875
= 10874 10876
ind 84
* 69 0
= 10879 1
* 5 0
* 17 0
= 10882 70
= 1 10881
mul0 1
law 10885
refl 10875
law 10887
subst 10884 10875 0 10886 10888
refl 10881
law 10890
subst 10883 0 10875 10889 10891
= 1 10882
mul0 5
law 10894
subst 10893 10881 0 10895 10891
subst 9051 10881 10876 10892 10896
mul0 59
law 10898
subst 10880 0 10876 10897 10899
mp 10877 10878 10900
* 348 6
= 10902 1
+ 82 69
* 348 5
+ 10905 348
= 10906 1
+ 83 69
+ 8210 348
= 10909 1
+ 59 5
* 17 10911
+ 69 17
* 112 10913
= 10914 292
* 17 6
= 1 10916
mulS 5 1
law 10918
refl 10869
law 10920
subst 10917 10869 10911 10919 10921
refl 10912
law 10923
subst 10915 10911 10869 10922 10924
= 1 10914
+ 69 1
* 112 10927
+ 8210 292
= 10928 10929
spec 5730 59 5731
spec 10930 5 10931
subst 10926 10912 10908 10932 10924
subst 10910 10912 10870 10925 10933
= 10906 7267
refl 10904
law 10936
subst 10935 82 83 909 10937
subst 10907 10908 10870 10934 10938
mulS 69 1
law 10940
subst 10903 10904 10870 10939 10941
intro 10942
gen 10943
mp 10873 10901 10944
gen 10945
gen 10946
mp 87 10867 10947
intro 10948
* 926 5
= 10950 1
* 1 18
* 5 926
= 10953 1
+ 6870 64
+ 5502 5526
= 10956 1
+ 70 64
+ 148 5526
+ 148 1
= 10959 10960
spec 66 1 909
spec 65 5 10962
refl 10958
law 10964
subst 10961 64 59 10963 10965
+ 1 5526
= 10956 10967
spec 65 17 10962
refl 10955
law 10970
subst 10968 6870 70 10969 10971
subst 10957 10958 77 10966 10972
* 5 113
+ 5502 59
= 10974 10975
spec 73 17 4913
spec 10976 5 10977
subst 10954 10955 77 10973 10978
* 926 1
* 1 926
= 10980 10981
spec 66 18 909
spec 10982 1 10983
subst 10951 10952 77 10979 10984
gen 10985
gen 10986
gen 10987
mp 81 10949 10988
intro 10989
* 17 10073
* 17 193
+ 69 10992
= 10991 10993
imp 72 10994
all 10995
* 5 7519
+ 59 10881
= 10997 10998
ind 72
* 17 7487
= 11001 1
= 69 1
+ 59 0
+ 69 0
= 11005 10927
refl 11004
law 11007
subst 11006 0 10881 10896 11008
= 1 11005
add0 59
law 11011
subst 11010 11004 59 11012 11008
subst 11003 11004 10998 11009 11013
= 11001 70
refl 10997
law 11016
subst 11015 7519 1 7523 11017
subst 11002 59 10998 11014 11018
mp 10999 11000 11019
* 112 10087
= 11021 1
* 17 9
s 18
* 112 11024
= 11025 1
+ 68 17
* 112 18
+ 11028 112
= 11029 1
+ 71 17
+ 348 148
+ 11032 112
= 11033 1
+ 70 17
+ 69 11035
+ 148 112
+ 348 11037
+ 348 1
= 11038 11039
* 112 6
= 1 11041
mulS 17 1
law 11043
refl 10992
law 11045
subst 11042 10992 11035 11044 11046
refl 11036
law 11048
subst 11040 11035 10992 11047 11049
+ 11032 1
+ 348 10960
= 11051 11052
+ 5497 5
+ 11054 1
+ 5497 8
= 11055 11056
all 11057
spec 23 69 909
spec 11058 70 11059
spec 11053 17 11060
subst 11034 11036 10993 11050 11061
= 11029 2517
refl 11027
law 11064
subst 11063 68 71 909 11065
subst 11030 11031 10993 11062 11066
mulS 17 8
law 11068
subst 11026 11027 10993 11067 11069
= 11021 292
addS 5 1
law 11072
refl 10991
law 11074
subst 11071 10073 9 11073 11075
subst 11022 11023 10993 11070 11076
intro 11077
gen 11078
mp 10996 11020 11079
gen 11080
gen 11081
mp 75 10990 11082
intro 11083
= 10869 9551
imp 65 11085
all 11086
= 10875 48
ind 65
= 10881 1
* 0 5
= 1 11091
spec 49 1 909
refl 48
law 11094
subst 11092 48 0 11093 11095
subst 11090 0 48 11096 10886
mp 11088 11089 11097
= 10916 1
= 10913 1
+ 64 5
* 6 17
= 1 11102
spec 62 1 909
spec 61 5 11104
refl 9551
law 11106
subst 11103 9551 11101 11105 11107
= 10913 42
refl 10911
law 11110
subst 11109 59 64 909 11111
subst 11100 11101 9551 11108 11112
subst 11099 10911 9551 11113 10919
intro 11114
gen 11115
mp 11087 11098 11116
gen 11117
mp 67 11084 11118
intro 11119
* 6 193
+ 10869 193
= 11121 11122
imp 61 11123
all 11124
+ 10875 0
= 9673 11126
ind 61
= 9677 1
+ 10881 0
= 1 11130
add0 10875
law 11132
refl 11126
law 11134
subst 11131 11126 10875 11133 11135
subst 9051 10875 11126 11136 10889
subst 11129 0 11126 11137 9681
mp 11127 11128 11138
* 168 6
= 11140 1
+ 7744 168
= 11142 1
+ 60 6
+ 69 5
+ 11145 168
= 11146 1
+ 60 5
s 11148
+ 11145 17
s 11150
= 11151 1
+ 10911 1
s 11153
+ 10913 5
s 11155
= 11156 1
+ 10911 193
+ 10913 6
= 11159 10075
refl 11158
law 11161
subst 11160 10911 10869 10922 11162
= 1 11159
addS 10911 1
law 11165
subst 11164 11158 11154 11166 11162
subst 11157 11158 11122 11163 11167
= 11151 193
+ 11145 1
+ 10927 5
= 11170 11171
+ 445 1
+ 11039 5
= 11173 11174
all 11175
spec 29 59 909
spec 11176 1 11177
spec 11172 5 11178
refl 11149
law 11180
subst 11169 11148 11153 11179 11181
subst 11152 11154 11122 11168 11182
addS 60 5
law 11184
subst 11147 11149 11122 11183 11185
= 11142 10079
subst 11187 58 60 909 9802
subst 11143 11144 11122 11186 11188
mulS 6 1
law 11190
subst 11141 9800 11122 11189 11191
intro 11192
gen 11193
mp 11125 11139 11194
gen 11195
mp 63 11120 11196
intro 11197
* 51 193
= 11199 193
imp 56 11200
all 11201
* 51 0
= 11203 0
ind 56
mul0 51
law 11206
mp 11204 11205 11207
* 51 6
= 11209 1
+ 55 51
+ 5335 51
= 11212 1
+ 55 0
s 11214
+ 5335 0
s 11216
= 11217 1
s 55
s 5335
= 11220 193
refl 11219
law 11222
subst 11221 55 1 909 11223
= 11217 193
add0 55
law 11226
refl 11215
law 11228
subst 11225 11214 55 11227 11229
subst 11218 11219 193 11224 11230
addS 55 0
law 11232
subst 11213 11215 193 11231 11233
mulS 51 1
law 11235
subst 11210 11211 193 11234 11236
intro 11237
gen 11238
mp 11202 11208 11239
mp 57 11198 11240
intro 11241
= 4859 1
+ 10875 1
+ 10881 5
= 11245 1
= 11245 13
refl 11244
law 11248
subst 11247 10875 0 10886 11249
subst 11246 2 1 10855 11250
mulS 1 0
law 11252
subst 11243 11244 1 11251 11253
gen 11254
mp 54 11242 11255
intro 11256
* 0 193
= 11258 0
imp 49 11259
all 11260
* 0 0
= 11262 0
ind 49
mul0 0
law 11265
mp 11263 11264 11266
* 0 6
= 11268 1
+ 48 0
+ 11091 0
= 11271 1
add0 48
law 11273
subst 11272 48 0 909 11274
mulS 0 1
law 11276
subst 11269 11270 0 11275 11277
intro 11278
gen 11279
mp 11261 11267 11280
mp 50 11257 11281
intro 11282
= 113 25
imp 11284 3579
= 128 8
= 127 5
imp 11286 11287
all 11288
spec 40 17 909
spec 11289 5 11290
spec 11285 1 11291
= 135 1
= 10133 1
spec 14 5 7515
subst 11294 13 8 11295 909
subst 11293 42 8 11296 10169
mp 36 11292 11297
intro 11298
gen 11299
gen 11300
gen 11301
mp 47 11283 11302
intro 11303
+ 17 193
= 11305 10073
imp 11306 37
imp 38 11307
all 11308
= 7487 7519
imp 11310 104
ind 38
subst 10835 7519 1 7523 909
subst 1746 7487 1 11313 10092
intro 11314
mp 11311 11312 11315
= 10129 9
inj 25 8
law 11318
+ 112 6
= 11320 1
subst 11321 10073 9 11073 909
= 1 11320
addS 17 1
law 11324
refl 11305
law 11326
subst 11323 11305 10129 11325 11327
subst 10131 11305 9 11322 11328
mp 11317 11319 11329
mp 36 909 11330
intro 11331
intro 11332
gen 11333
mp 11309 11316 11334
gen 11335
gen 11336
mp 41 11304 11337
intro 11338
+ 112 18
= 11340 1
+ 926 5
= 11342 1
+ 4817 1
+ 17 112
+ 11345 1
= 11346 5572
spec 4765 17 4766
spec 11347 1 11348
= 11342 13
spec 2518 5 2519
refl 19
law 11352
subst 11350 18 4817 11351 11353
subst 11343 11344 31 11349 11354
= 1 11342
+ 926 1
= 11357 5571
spec 5596 5 5597
spec 11358 1 11359
subst 11356 19 20 11360 11353
subst 11341 19 31 11355 11361
gen 11362
gen 11363
gen 11364
mp 35 11339 11365
intro 11366
+ 17 13
+ 135 17
= 1 11369
spec 5596 1 5597
spec 4764 5 11371
refl 26
law 11373
subst 11370 26 11368 11372 11374
= 11340 113
refl 20
law 11377
subst 11376 8 13 5076 11378
subst 11341 11368 26 11375 11379
subst 11343 20 26 11380 11360
gen 11381
gen 11382
gen 11383
mp 30 11367 11384
intro 11385
+ 18 193
+ 17 10073
= 11387 11388
imp 21 11389
all 11390
+ 8 0
+ 5 7519
= 11392 11393
ind 21
+ 18 0
= 11396 1
= 18 25
= 1 7487
refl 7519
law 11400
subst 11399 7519 1 7523 11401
refl 8
law 11403
subst 11398 1 7519 11402 11404
add0 8
law 11406
subst 11397 8 11393 11405 11407
mp 11394 11395 11408
+ 926 6
= 11410 1
s 19
s 11342
= 11413 1
s 20
s 11340
= 11416 1
+ 17 9
+ 112 11024
= 11419 113
= 1 10087
subst 11421 10073 9 11073 10103
refl 11418
law 11423
subst 11420 9 10073 11422 11424
= 1 11419
addS 17 8
law 11427
subst 11426 11418 11415 11428 11424
subst 11417 11418 11388 11425 11429
= 11413 193
refl 11412
law 11432
subst 11431 19 20 909 11433
subst 11414 11415 11388 11430 11434
addS 18 1
law 11436
subst 11411 11412 11388 11435 11437
intro 11438
gen 11439
mp 11391 11409 11440
gen 11441
gen 11442
mp 24 11386 11443
intro 11444
= 10073 7457
imp 14 11446
all 11447
= 7519 2
ind 14
+ 0 5
= 1 11451
refl 2
law 11453
subst 11452 2 1 10855 11454
subst 10833 1 2 11455 7523
mp 11449 11450 11456
= 11024 1
s 13
= 1 7460
spec 11 1 909
spec 10 5 11461
subst 11460 7457 11459 11462 7535
= 11024 193
refl 9
law 11465
subst 11464 8 13 909 11466
subst 11458 11459 7457 11463 11467
subst 10088 9 7457 11468 11073
intro 11469
gen 11470
mp 11448 11457 11471
gen 11472
mp 16 11445 11473
intro 11474
+ 6 193
s 10073
= 11476 11477
imp 10 11478
all 11479
+ 193 0
= 11481 7520
ind 10
+ 6 0
= 11484 1
subst 10024 1 7519 11402 10049
add0 193
law 11487
subst 11485 193 7520 11486 11488
mp 11482 11483 11489
+ 168 6
= 11491 1
s 7
s 7463
= 11494 1
s 9
s 11024
= 11497 193
refl 11496
law 11499
subst 11498 9 10073 11422 11500
= 11494 193
refl 11493
law 11503
subst 11502 7 9 909 11504
subst 11495 11496 11477 11501 11505
addS 6 1
law 11507
subst 11492 11493 11477 11506 11508
intro 11509
gen 11510
mp 11480 11490 11511
gen 11512
mp 12 11475 11513
intro 11514
+ 0 193
= 11516 193
imp 3 11517
all 11518
+ 0 0
= 11520 0
ind 3
add0 0
law 11523
mp 11521 11522 11524
+ 0 6
= 11526 1
s 2
s 11451
= 11529 193
refl 11528
law 11531
subst 11530 2 1 909 11532
addS 0 1
law 11534
subst 11527 11528 193 11533 11535
intro 11536
gen 11537
mp 11519 11525 11538
mp 4 11515 11539"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 6
theorem result6 : part6.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part6.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 6 result6 bodyOk)))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∀ n6 : Nat, (((∀ n7 : Nat, ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False))))) → ((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n5) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3))) → False)) → False) → (((∀ n10 : Nat, ((n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (n4 + n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (n4 + n8)) * n7))) + n9)) → False)) → False) → False)) → False))))) → False)) → False) → False)) → False) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n8) * n1))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))))))) ∧ (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n5)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n3)))) ∧ (∃ n10 : Nat, (n2 = ((n10 * (Nat.succ ((Nat.succ n8) * n3))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ (n4 + n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (n4 + n8)) * n7))) + n9))))))))))))))))) :=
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
