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
+ 15 2
* 93 37
s 299
= 298 300
imp 301 7
all 302
imp 303 7
* 2 300
+ 305 14
= 11 306
imp 307 7
all 308
imp 309 7
imp 310 7
imp 304 311
imp 312 7
* 113 37
s 314
= 3 315
imp 316 7
all 317
imp 318 7
* 2 315
+ 320 0
= 11 321
imp 322 7
all 323
imp 324 7
imp 325 7
imp 319 326
imp 327 7
s 1
+ 329 2
* 130 37
s 331
= 330 332
imp 333 7
all 334
imp 335 7
* 2 332
+ 337 1
= 11 338
imp 339 7
all 340
imp 341 7
imp 342 7
imp 336 343
imp 344 7
imp 345 7
imp 328 346
imp 347 7
imp 348 7
imp 313 349
imp 350 7
imp 351 7
imp 297 352
imp 353 7
imp 354 7
all 355
imp 356 7
imp 357 7
all 358
imp 359 7
imp 360 7
all 361
imp 362 7
all 363
= 251 300
imp 365 7
all 366
imp 367 7
+ 305 4
= 11 369
imp 370 7
all 371
imp 372 7
imp 373 7
imp 368 374
imp 375 7
= 111 315
imp 377 7
all 378
imp 379 7
+ 320 15
= 11 381
imp 382 7
all 383
imp 384 7
imp 385 7
imp 380 386
imp 387 7
= 3 332
imp 389 7
all 390
imp 391 7
+ 337 0
= 11 393
imp 394 7
all 395
imp 396 7
imp 397 7
imp 392 398
imp 399 7
imp 400 7
imp 388 401
imp 402 7
imp 403 7
imp 376 404
imp 405 7
imp 406 7
imp 297 407
imp 408 7
imp 409 7
all 410
imp 411 7
imp 412 7
all 413
imp 414 7
imp 415 7
all 416
imp 417 7
s 5
+ 419 2
= 420 300
imp 421 7
all 422
imp 423 7
+ 305 5
= 11 425
imp 426 7
all 427
imp 428 7
imp 429 7
imp 424 430
imp 431 7
= 298 315
imp 433 7
all 434
imp 435 7
+ 320 14
= 11 437
imp 438 7
all 439
imp 440 7
imp 441 7
imp 436 442
imp 443 7
imp 444 401
imp 445 7
imp 446 7
imp 432 447
imp 448 7
imp 449 7
imp 297 450
imp 451 7
imp 452 7
all 453
imp 454 7
imp 455 7
all 456
imp 457 7
imp 458 7
all 459
imp 460 7
imp 418 461
all 462
all 463
s 166
+ 465 2
= 466 300
imp 467 7
all 468
imp 469 7
+ 305 166
= 11 471
imp 472 7
all 473
imp 474 7
imp 475 7
imp 470 476
imp 477 7
s 20
+ 479 2
= 480 315
imp 481 7
all 482
imp 483 7
+ 320 20
= 11 485
imp 486 7
all 487
imp 488 7
imp 489 7
imp 484 490
imp 491 7
= 251 332
imp 493 7
all 494
imp 495 7
+ 337 4
= 11 497
imp 498 7
all 499
imp 500 7
imp 501 7
imp 496 502
imp 503 7
imp 504 7
imp 492 505
imp 506 7
imp 507 7
imp 478 508
imp 509 7
imp 510 7
imp 297 511
imp 512 7
imp 513 7
all 514
imp 515 7
imp 516 7
all 517
imp 518 7
imp 519 7
all 520
imp 521 7
= 167 300
imp 523 7
all 524
imp 525 7
+ 305 27
= 11 527
imp 528 7
all 529
imp 530 7
imp 531 7
imp 526 532
imp 533 7
= 251 315
imp 535 7
all 536
imp 537 7
+ 320 4
= 11 539
imp 540 7
all 541
imp 542 7
imp 543 7
imp 538 544
imp 545 7
imp 546 401
imp 547 7
imp 548 7
imp 534 549
imp 550 7
imp 551 7
imp 297 552
imp 553 7
imp 554 7
all 555
imp 556 7
imp 557 7
all 558
imp 559 7
imp 560 7
all 561
imp 562 7
s 479
+ 564 2
= 565 315
imp 566 7
all 567
imp 568 7
+ 320 479
= 11 570
imp 571 7
all 572
imp 573 7
imp 574 7
imp 569 575
imp 576 7
imp 577 401
imp 578 7
imp 579 7
imp 478 580
imp 581 7
imp 582 7
imp 297 583
imp 584 7
imp 585 7
all 586
imp 587 7
imp 588 7
all 589
imp 590 7
imp 591 7
all 592
imp 593 7
imp 563 594
imp 522 595
all 596
all 597
all 598
all 599
imp 313 549
imp 601 7
imp 602 7
imp 297 603
imp 604 7
imp 605 7
all 606
imp 607 7
imp 608 7
all 609
imp 610 7
imp 611 7
all 612
imp 613 7
imp 614 84
all 615
all 616
imp 461 418
all 618
all 619
= 565 300
imp 621 7
all 622
imp 623 7
+ 305 479
= 11 625
imp 626 7
all 627
imp 628 7
imp 629 7
imp 624 630
imp 631 7
= 420 315
imp 633 7
all 634
imp 635 7
+ 320 5
= 11 637
imp 638 7
all 639
imp 640 7
imp 641 7
imp 636 642
imp 643 7
imp 644 401
imp 645 7
imp 646 7
imp 632 647
imp 648 7
imp 649 7
imp 297 650
imp 651 7
imp 652 7
all 653
imp 654 7
imp 655 7
all 656
imp 657 7
imp 658 7
all 659
imp 660 7
imp 492 401
imp 662 7
imp 663 7
imp 478 664
imp 665 7
imp 666 7
imp 297 667
imp 668 7
imp 669 7
all 670
imp 671 7
imp 672 7
all 673
imp 674 7
imp 675 7
all 676
imp 677 7
imp 328 505
imp 679 7
imp 680 7
imp 534 681
imp 682 7
imp 683 7
imp 297 684
imp 685 7
imp 686 7
all 687
imp 688 7
imp 689 7
all 690
imp 691 7
imp 692 7
all 693
imp 694 7
imp 695 7
imp 678 696
imp 697 7
imp 698 7
all 699
imp 700 7
imp 661 701
all 702
all 703
all 704
= 480 300
imp 706 7
all 707
imp 708 7
+ 305 20
= 11 710
imp 711 7
all 712
imp 713 7
imp 714 7
imp 709 715
imp 716 7
imp 717 549
imp 718 7
imp 719 7
imp 297 720
imp 721 7
imp 722 7
all 723
imp 724 7
imp 725 7
all 726
imp 727 7
imp 728 7
all 729
imp 730 7
imp 731 7
all 732
imp 733 7
all 734
all 735
imp 534 508
imp 737 7
imp 738 7
imp 297 739
imp 740 7
imp 741 7
all 742
imp 743 7
imp 744 7
all 745
imp 746 7
imp 747 7
all 748
imp 749 7
imp 534 664
imp 751 7
imp 752 7
imp 297 753
imp 754 7
imp 755 7
all 756
imp 757 7
imp 758 7
all 759
imp 760 7
imp 761 7
all 762
imp 763 7
= 57 2
imp 764 765
imp 750 766
all 767
all 768
all 769
all 770
imp 771 7
imp 736 772
imp 773 7
imp 774 7
imp 705 775
imp 776 7
imp 777 7
imp 620 778
imp 779 7
imp 780 7
imp 617 781
imp 782 7
imp 783 7
imp 600 784
imp 785 7
imp 786 7
imp 464 787
imp 788 7
imp 789 7
imp 364 790
imp 791 7
+ 27 2
= 793 4
imp 794 7
all 795
imp 796 7
+ 20 2
= 798 4
imp 799 7
all 800
imp 801 7
s 101
+ 803 2
= 804 300
imp 805 7
all 806
imp 807 7
+ 305 101
= 11 809
imp 810 7
all 811
imp 812 7
imp 813 7
imp 808 814
imp 815 7
= 167 315
imp 817 7
all 818
imp 819 7
+ 320 27
= 11 821
imp 822 7
all 823
imp 824 7
imp 825 7
imp 820 826
imp 827 7
= 480 332
imp 829 7
all 830
imp 831 7
+ 337 20
= 11 833
imp 834 7
all 835
imp 836 7
imp 837 7
imp 832 838
imp 839 7
imp 840 7
imp 828 841
imp 842 7
imp 843 7
imp 816 844
imp 845 7
imp 846 7
imp 297 847
imp 848 7
imp 849 7
all 850
imp 851 7
imp 852 7
all 853
imp 854 7
imp 855 7
all 856
imp 857 7
s 168
+ 859 2
= 860 300
imp 861 7
all 862
imp 863 7
+ 305 168
= 11 865
imp 866 7
all 867
imp 868 7
imp 869 7
imp 864 870
imp 871 7
imp 872 508
imp 873 7
imp 874 7
imp 297 875
imp 876 7
imp 877 7
all 878
imp 879 7
imp 880 7
all 881
imp 882 7
imp 883 7
all 884
imp 885 7
+ 94 16
s 887
+ 888 2
= 889 300
imp 890 7
all 891
imp 892 7
+ 305 887
= 11 894
imp 895 7
all 896
imp 897 7
imp 898 7
imp 893 899
imp 900 7
imp 828 401
imp 902 7
imp 903 7
imp 901 904
imp 905 7
imp 906 7
imp 297 907
imp 908 7
imp 909 7
all 910
imp 911 7
imp 912 7
all 913
imp 914 7
imp 915 7
all 916
imp 917 7
= 39 57
imp 919 7
all 920
imp 921 7
imp 918 922
imp 886 923
imp 858 924
imp 802 925
imp 797 926
all 927
all 928
all 929
all 930
all 931
all 932
all 933
+ 27 17
s 935
+ 936 2
= 937 300
imp 938 7
all 939
imp 940 7
+ 305 935
= 11 942
imp 943 7
all 944
imp 945 7
imp 946 7
imp 941 947
imp 948 7
imp 949 664
imp 950 7
imp 951 7
imp 297 952
imp 953 7
imp 954 7
all 955
imp 956 7
imp 957 7
all 958
imp 959 7
imp 960 7
all 961
imp 962 7
* 38 38
+ 964 2
= 965 57
imp 966 7
all 967
imp 968 7
imp 963 969
imp 750 970
all 971
all 972
all 973
all 974
* 479 479
s 976
+ 977 2
= 978 315
imp 979 7
all 980
imp 981 7
+ 320 976
= 11 983
imp 984 7
all 985
imp 986 7
imp 987 7
imp 982 988
imp 989 7
imp 990 505
imp 991 7
imp 992 7
imp 534 993
imp 994 7
imp 995 7
imp 297 996
imp 997 7
imp 998 7
all 999
imp 1000 7
imp 1001 7
all 1002
imp 1003 7
imp 1004 7
all 1005
imp 1006 7
s 17
+ 27 1008
s 1009
+ 1010 2
= 1011 300
imp 1012 7
all 1013
imp 1014 7
+ 305 1009
= 11 1016
imp 1017 7
all 1018
imp 1019 7
imp 1020 7
imp 1015 1021
imp 1022 7
imp 1023 664
imp 1024 7
imp 1025 7
imp 297 1026
imp 1027 7
imp 1028 7
all 1029
imp 1030 7
imp 1031 7
all 1032
imp 1033 7
imp 1034 7
all 1035
imp 1036 7
imp 1037 922
imp 1007 1038
all 1039
all 1040
all 1041
all 1042
= 798 0
imp 1044 7
all 1045
imp 1046 7
+ 4 2
= 1048 0
imp 1049 7
all 1050
imp 1051 7
= 480 4
imp 1053 7
all 1054
imp 1055 7
* 0 0
+ 1057 4
= 37 1058
imp 1056 1059
= 1048 20
imp 1061 7
all 1062
imp 1063 7
* 4 4
+ 1065 4
+ 1066 0
= 37 1067
imp 1064 1068
imp 1069 7
imp 1060 1070
imp 1071 7
+ 168 1008
s 1073
+ 1074 2
= 1075 300
imp 1076 7
all 1077
imp 1078 7
+ 305 1073
= 11 1080
imp 1081 7
all 1082
imp 1083 7
imp 1084 7
imp 1079 1085
imp 1086 7
imp 1087 904
imp 1088 7
imp 1089 7
imp 297 1090
imp 1091 7
imp 1092 7
all 1093
imp 1094 7
imp 1095 7
all 1096
imp 1097 7
imp 1098 7
all 1099
imp 1100 7
imp 1101 922
imp 886 1102
imp 1072 1103
imp 1052 1104
imp 1047 1105
all 1106
all 1107
all 1108
all 1109
all 1110
all 1111
all 1112
imp 1113 7
imp 1043 1114
imp 1115 7
imp 1116 7
imp 975 1117
imp 1118 7
imp 1119 7
imp 934 1120
imp 1121 7
imp 1122 7
imp 792 1123
imp 1124 7"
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
s 51
+ 792 1
* 51 5
s 794
= 793 795
imp 796 89
all 797
imp 798 89
* 1 795
+ 800 51
= 17 801
imp 802 89
all 803
imp 804 89
imp 805 89
imp 799 806
imp 807 89
= 169 0
imp 809 89
all 810
imp 811 89
* 5 512
s 813
+ 814 1
s 168
* 816 112
s 817
= 815 818
imp 819 89
all 820
imp 821 89
* 1 818
+ 823 813
= 127 824
imp 825 89
all 826
imp 827 89
imp 828 89
imp 822 829
imp 830 89
imp 264 831
imp 812 832
all 833
all 834
= 665 795
imp 836 89
all 837
imp 838 89
+ 800 112
= 17 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 839 845
imp 846 89
imp 847 89
imp 835 848
imp 849 89
imp 850 89
imp 808 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
= 1 51
imp 859 860
all 861
all 862
s 512
= 169 864
imp 865 89
all 866
imp 867 89
* 5 519
s 869
+ 870 1
= 871 818
imp 872 89
all 873
imp 874 89
+ 823 869
= 127 876
imp 877 89
all 878
imp 879 89
imp 880 89
imp 875 881
imp 882 89
imp 264 883
imp 868 884
all 885
all 886
s 561
* 888 5
s 889
= 665 890
imp 891 89
all 892
imp 893 89
* 1 890
+ 895 112
= 17 896
imp 897 89
all 898
imp 899 89
imp 900 89
imp 894 901
imp 902 89
imp 903 89
imp 887 904
imp 905 89
imp 906 89
imp 808 907
imp 908 89
imp 909 89
all 910
imp 911 89
imp 912 89
all 913
imp 914 89
= 169 519
imp 916 89
all 917
imp 918 89
* 5 690
s 920
+ 921 1
= 922 818
imp 923 89
all 924
imp 925 89
+ 823 920
= 127 927
imp 928 89
all 929
imp 930 89
imp 931 89
imp 926 932
imp 933 89
imp 264 934
imp 919 935
all 936
all 937
* 563 5
s 939
= 665 940
imp 941 89
all 942
imp 943 89
* 1 940
+ 945 112
= 17 946
imp 947 89
all 948
imp 949 89
imp 950 89
imp 944 951
imp 952 89
imp 953 89
imp 938 954
imp 955 89
imp 956 89
imp 808 957
imp 958 89
imp 959 89
all 960
imp 961 89
imp 962 89
all 963
imp 964 89
* 1 112
= 5 966
imp 967 89
imp 965 968
imp 969 89
imp 970 89
all 971
imp 972 89
imp 915 973
all 974
all 975
all 976
= 562 940
imp 978 89
all 979
imp 980 89
+ 945 127
= 17 982
imp 983 89
all 984
imp 985 89
imp 986 89
imp 981 987
imp 988 89
imp 989 89
imp 938 990
imp 991 89
imp 992 89
imp 808 993
imp 994 89
imp 995 89
all 996
imp 997 89
imp 998 89
all 999
imp 1000 89
imp 965 104
imp 1001 1002
all 1003
all 1004
all 1005
all 1006
imp 683 884
all 1008
all 1009
imp 679 89
imp 1010 1011
imp 1012 89
imp 1013 89
imp 808 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
* 112 364
s 1023
+ 1024 1
= 1025 890
imp 1026 89
all 1027
imp 1028 89
+ 895 1023
= 17 1030
imp 1031 89
all 1032
imp 1033 89
imp 1034 89
imp 1029 1035
imp 1036 89
imp 1037 89
imp 887 1038
imp 1039 89
imp 1040 89
imp 808 1041
imp 1042 89
imp 1043 89
all 1044
imp 1045 89
imp 1046 89
all 1047
imp 1048 89
imp 1022 1049
all 1050
all 1051
all 1052
* 5 364
s 1054
+ 1055 1
= 1056 818
imp 1057 89
all 1058
imp 1059 89
+ 823 1054
= 127 1061
imp 1062 89
all 1063
imp 1064 89
imp 1065 89
imp 1060 1066
imp 1067 89
imp 264 1068
imp 812 1069
all 1070
all 1071
imp 808 89
imp 1072 1073
imp 1074 89
imp 1075 89
imp 808 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
all 1084
imp 1022 89
all 1086
imp 1087 89
all 1088
all 1089
s 519
= 169 1091
imp 1092 89
all 1093
imp 1094 89
imp 1095 935
all 1096
all 1097
s 563
* 1099 5
s 1100
= 665 1101
imp 1102 89
all 1103
imp 1104 89
* 1 1101
+ 1106 112
= 17 1107
imp 1108 89
all 1109
imp 1110 89
imp 1111 89
imp 1105 1112
imp 1113 89
imp 1114 89
imp 1098 1115
imp 1116 89
imp 1117 89
imp 808 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1123 89
all 1124
imp 1125 89
* 5 112
= 1 1127
imp 1126 1128
imp 1001 1129
all 1130
all 1131
all 1132
all 1133
s 146
+ 1135 1
= 1136 148
imp 1137 89
all 1138
imp 1139 89
imp 108 1140
imp 279 1141
imp 720 1142
all 1143
all 1144
all 1145
all 1146
* 168 739
s 1148
= 7 1149
imp 1150 89
all 1151
imp 1152 89
v n10
* 1 1149
+ 1155 5
= 1154 1156
imp 1157 89
all 1158
imp 1159 89
imp 1160 89
imp 1153 1161
imp 1162 89
imp 1163 264
imp 683 1164
all 1165
all 1166
+ 512 17
s 1168
* 1169 112
s 1170
= 7 1171
imp 1172 89
all 1173
imp 1174 89
* 1 1171
+ 1176 5
= 127 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
imp 1175 1182
imp 1183 89
imp 699 1184
imp 511 1185
all 1186
all 1187
imp 1188 89
imp 1167 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
all 1197
all 1198
all 1199
all 1200
all 1201
all 1202
s 792
* 1204 519
= 169 1205
imp 1206 89
all 1207
imp 1208 89
* 168 1154
s 1210
= 7 1211
imp 1212 89
all 1213
imp 1214 89
v n11
* 1 1211
+ 1217 5
= 1216 1218
imp 1219 89
all 1220
imp 1221 89
imp 1222 89
imp 1215 1223
imp 1224 89
imp 1225 748
imp 1209 1226
all 1227
all 1228
= 562 364
imp 1230 89
all 1231
imp 1232 89
* 1204 127
s 1234
* 1235 690
s 1236
= 665 1237
imp 1238 89
all 1239
imp 1240 89
* 1 1237
+ 1242 112
= 739 1243
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
imp 1241 1248
imp 1249 89
+ 1234 51
s 1251
* 1252 690
s 1253
= 169 1254
imp 1255 89
all 1256
imp 1257 89
* 1 1254
+ 1259 17
= 739 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
imp 1258 1265
imp 1266 89
+ 1234 792
s 1268
* 1269 690
s 1270
= 7 1271
imp 1272 89
all 1273
imp 1274 89
* 1 1271
+ 1276 5
= 739 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 89
imp 1275 1282
imp 1283 89
imp 1284 89
imp 1267 1285
imp 1286 89
imp 1287 89
imp 1250 1288
imp 1289 89
* 1235 512
s 1291
= 665 1292
imp 1293 89
all 1294
imp 1295 89
* 1 1292
+ 1297 112
= 519 1298
imp 1299 89
all 1300
imp 1301 89
imp 1302 89
imp 1296 1303
imp 1304 89
* 1252 512
s 1306
= 169 1307
imp 1308 89
all 1309
imp 1310 89
* 1 1307
+ 1312 17
= 519 1313
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
imp 1311 1318
imp 1319 89
* 1269 512
s 1321
= 7 1322
imp 1323 89
all 1324
imp 1325 89
* 1 1322
+ 1327 5
= 519 1328
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1326 1333
imp 1334 89
imp 1335 89
imp 1320 1336
imp 1337 89
imp 1338 89
imp 1305 1339
imp 1340 89
imp 1290 1341
imp 1233 1342
imp 1229 1343
all 1344
all 1345
all 1346
all 1347
all 1348
all 1349
all 1350
all 1351
all 1352
imp 1341 1290
imp 1233 1354
imp 1229 1355
all 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
all 1363
all 1364
* 1204 690
= 169 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 1164
all 1371
all 1372
+ 563 1
* 1204 512
s 1375
* 1376 5
s 1377
= 1374 1378
imp 1379 89
all 1380
imp 1381 89
* 1 1378
+ 1383 364
= 17 1384
imp 1385 89
all 1386
imp 1387 89
imp 1388 89
imp 1382 1389
imp 1390 89
+ 1375 51
s 1392
* 1393 5
s 1394
= 562 1395
imp 1396 89
all 1397
imp 1398 89
* 1 1395
+ 1400 127
= 17 1401
imp 1402 89
all 1403
imp 1404 89
imp 1405 89
imp 1399 1406
imp 1407 89
+ 1375 792
s 1409
* 1410 5
s 1411
= 665 1412
imp 1413 89
all 1414
imp 1415 89
* 1 1412
+ 1417 112
= 17 1418
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1416 1423
imp 1424 89
imp 1425 89
imp 1408 1426
imp 1427 89
imp 1428 89
imp 1391 1429
imp 1430 89
imp 1431 89
imp 1373 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
all 1440
all 1441
all 1442
all 1443
all 1444
all 1445
* 168 1216
s 1447
= 7 1448
imp 1449 89
all 1450
imp 1451 89
v n12
* 1 1448
+ 1454 5
= 1453 1455
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
imp 1452 1460
imp 1461 89
+ 1366 17
s 1463
* 1464 739
s 1465
= 7 1466
imp 1467 89
all 1468
imp 1469 89
* 1 1466
+ 1471 5
= 1154 1472
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
imp 1470 1477
imp 1478 89
imp 1462 1479
imp 1209 1480
all 1481
all 1482
* 1235 739
s 1484
= 665 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 112
= 1154 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
* 1252 739
s 1499
= 169 1500
imp 1501 89
all 1502
imp 1503 89
* 1 1500
+ 1505 17
= 1154 1506
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
imp 1504 1511
imp 1512 89
* 1269 739
s 1514
= 7 1515
imp 1516 89
all 1517
imp 1518 89
* 1 1515
+ 1520 5
= 1154 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1519 1526
imp 1527 89
imp 1528 89
imp 1513 1529
imp 1530 89
imp 1531 89
imp 1498 1532
imp 1533 89
+ 512 127
* 1204 1535
s 1536
* 1537 519
s 1538
= 665 1539
imp 1540 89
all 1541
imp 1542 89
* 1 1539
+ 1544 112
= 690 1545
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
imp 1543 1550
imp 1551 89
+ 1536 51
s 1553
* 1554 519
s 1555
= 169 1556
imp 1557 89
all 1558
imp 1559 89
* 1 1556
+ 1561 17
= 690 1562
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
imp 1560 1567
imp 1568 89
+ 1536 792
s 1570
* 1571 519
s 1572
= 7 1573
imp 1574 89
all 1575
imp 1576 89
* 1 1573
+ 1578 5
= 690 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1577 1584
imp 1585 89
imp 1586 89
imp 1569 1587
imp 1588 89
imp 1589 89
imp 1552 1590
imp 1591 89
imp 1534 1592
imp 1233 1593
imp 1483 1594
all 1595
all 1596
all 1597
all 1598
all 1599
all 1600
all 1601
all 1602
all 1603
all 1604
imp 1592 1534
imp 1233 1606
imp 1483 1607
all 1608
all 1609
all 1610
all 1611
all 1612
all 1613
all 1614
all 1615
all 1616
all 1617
+ 864 1
s 1205
* 1620 690
s 1621
= 1619 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 512
= 739 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
+ 1205 51
s 1636
* 1637 690
s 1638
= 1374 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 364
= 739 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
+ 1205 792
s 1653
* 1654 690
s 1655
= 562 1656
imp 1657 89
all 1658
imp 1659 89
* 1 1656
+ 1661 127
= 739 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1660 1667
imp 1668 89
imp 1669 89
imp 1652 1670
imp 1671 89
imp 1672 89
imp 1635 1673
imp 1674 89
= 665 1622
imp 1676 89
all 1677
imp 1678 89
+ 1627 112
= 739 1680
imp 1681 89
all 1682
imp 1683 89
imp 1684 89
imp 1679 1685
imp 1686 89
= 169 1639
imp 1688 89
all 1689
imp 1690 89
+ 1644 17
= 739 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1691 1697
imp 1698 89
= 7 1656
imp 1700 89
all 1701
imp 1702 89
+ 1661 5
= 739 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1703 1709
imp 1710 89
imp 1711 89
imp 1699 1712
imp 1713 89
imp 1714 89
imp 1687 1715
imp 1716 89
= 364 17
= 127 5
= 112 1
imp 1720 89
imp 1719 1721
imp 1722 89
imp 1723 89
imp 1718 1724
imp 1725 89
imp 1717 1726
imp 1675 1727
all 1728
all 1729
all 1730
all 1731
all 1732
all 1733
all 1734
all 1735
all 1736
= 6 193
imp 1738 104
all 1739
all 1740
= 128 364
imp 1742 89
all 1743
imp 1744 89
= 7 364
imp 1746 89
all 1747
imp 1748 89
* 1204 5
s 1750
* 1751 739
s 1752
= 562 1753
imp 1754 89
all 1755
imp 1756 89
* 1 1753
+ 1758 127
= 1154 1759
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
imp 1757 1764
imp 1765 89
+ 1750 51
s 1767
* 1768 739
s 1769
= 665 1770
imp 1771 89
all 1772
imp 1773 89
* 1 1770
+ 1775 112
= 1154 1776
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
imp 1774 1781
imp 1782 89
+ 1750 792
s 1784
* 1785 739
s 1786
= 169 1787
imp 1788 89
all 1789
imp 1790 89
* 1 1787
+ 1792 17
= 1154 1793
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1791 1798
imp 1799 89
imp 1800 89
imp 1783 1801
imp 1802 89
imp 1803 89
imp 1766 1804
imp 1805 89
imp 1806 89
imp 1749 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
* 1751 519
s 1813
= 562 1814
imp 1815 89
all 1816
imp 1817 89
* 1 1814
+ 1819 127
= 690 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
* 1768 519
s 1828
= 665 1829
imp 1830 89
all 1831
imp 1832 89
* 1 1829
+ 1834 112
= 690 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1833 1840
imp 1841 89
* 1785 519
s 1843
= 169 1844
imp 1845 89
all 1846
imp 1847 89
* 1 1844
+ 1849 17
= 690 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1848 1855
imp 1856 89
imp 1857 89
imp 1842 1858
imp 1859 89
imp 1860 89
imp 1827 1861
imp 1862 89
imp 1863 89
imp 1749 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1812 1869
imp 1745 1870
imp 1229 1871
all 1872
all 1873
all 1874
all 1875
all 1876
all 1877
all 1878
all 1879
all 1880
* 1751 1154
s 1882
= 562 1883
imp 1884 89
all 1885
imp 1886 89
* 1 1883
+ 1888 127
= 1216 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
imp 1887 1894
imp 1895 89
* 1768 1154
s 1897
= 665 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 112
= 1216 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
* 1785 1154
s 1912
= 169 1913
imp 1914 89
all 1915
imp 1916 89
* 1 1913
+ 1918 17
= 1216 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
imp 1917 1924
imp 1925 89
imp 1926 89
imp 1911 1927
imp 1928 89
imp 1929 89
imp 1896 1930
imp 1931 89
imp 1932 89
imp 1749 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
+ 519 364
= 7 1939
imp 1940 89
all 1941
imp 1942 89
* 1751 690
s 1944
= 562 1945
imp 1946 89
all 1947
imp 1948 89
* 1 1945
+ 1950 127
= 739 1951
imp 1952 89
all 1953
imp 1954 89
imp 1955 89
imp 1949 1956
imp 1957 89
* 1768 690
s 1959
= 665 1960
imp 1961 89
all 1962
imp 1963 89
* 1 1960
+ 1965 112
= 739 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
imp 1964 1971
imp 1972 89
* 1785 690
s 1974
= 169 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 17
= 739 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
imp 1988 89
imp 1973 1989
imp 1990 89
imp 1991 89
imp 1958 1992
imp 1993 89
imp 1994 89
imp 1943 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 1938 2000
imp 1745 2001
imp 1483 2002
all 2003
all 2004
all 2005
all 2006
all 2007
all 2008
all 2009
all 2010
all 2011
all 2012
= 17 0
= 1 6
imp 2014 2015
= 112 193
= 7 512
imp 2018 89
all 2019
imp 2020 89
= 169 1883
imp 2022 89
all 2023
imp 2024 89
+ 1888 17
= 1216 2026
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
imp 2025 2031
imp 2032 89
= 793 1898
imp 2034 89
all 2035
imp 2036 89
+ 1903 51
= 1216 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
= 665 1913
imp 2046 89
all 2047
imp 2048 89
+ 1918 112
= 1216 2050
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
imp 2049 2055
imp 2056 89
imp 2057 89
imp 2045 2058
imp 2059 89
imp 2060 89
imp 2033 2061
imp 2062 89
imp 2063 89
imp 2021 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2014 2069
imp 2017 2070
all 2071
= 127 6
= 7 690
imp 2074 89
all 2075
imp 2076 89
+ 1091 1
* 1751 1453
s 2079
= 2078 2080
imp 2081 89
all 2082
imp 2083 89
v n13
* 1 2080
+ 2086 519
= 2085 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2084 2092
imp 2093 89
* 1768 1453
s 2095
= 665 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 112
= 2085 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
* 1785 1453
s 2110
= 169 2111
imp 2112 89
all 2113
imp 2114 89
* 1 2111
+ 2116 17
= 2085 2117
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
imp 2115 2122
imp 2123 89
imp 2124 89
imp 2109 2125
imp 2126 89
imp 2127 89
imp 2094 2128
imp 2129 89
imp 2130 89
imp 2077 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
= 562 2080
imp 2137 89
all 2138
imp 2139 89
+ 2086 127
= 2085 2141
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
imp 2140 2146
imp 2147 89
= 169 2096
imp 2149 89
all 2150
imp 2151 89
+ 2101 17
= 2085 2153
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2152 2158
imp 2159 89
= 1374 2111
imp 2161 89
all 2162
imp 2163 89
+ 2116 364
= 2085 2165
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
imp 2164 2170
imp 2171 89
imp 2172 89
imp 2160 2173
imp 2174 89
imp 2175 89
imp 2148 2176
imp 2177 89
imp 2178 89
imp 2077 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2136 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2017 2190
imp 2073 2191
all 2192
all 2193
imp 2194 89
imp 2072 2195
imp 2196 89
imp 2197 89
imp 2016 2198
imp 2199 89
= 169 1945
imp 2201 89
all 2202
imp 2203 89
+ 1950 17
= 739 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2204 2210
imp 2211 89
= 793 1960
imp 2213 89
all 2214
imp 2215 89
+ 1965 51
= 739 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2216 2222
imp 2223 89
= 665 1975
imp 2225 89
all 2226
imp 2227 89
+ 1980 112
= 739 2229
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 2228 2234
imp 2235 89
imp 2236 89
imp 2224 2237
imp 2238 89
imp 2239 89
imp 2212 2240
imp 2241 89
imp 2242 89
imp 2021 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2014 2248
imp 2017 2249
all 2250
= 2078 1883
imp 2252 89
all 2253
imp 2254 89
+ 1888 519
= 1216 2256
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
imp 2255 2261
imp 2262 89
imp 2263 1930
imp 2264 89
imp 2265 89
imp 2077 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
= 169 1898
imp 2272 89
all 2273
imp 2274 89
+ 1903 17
= 1216 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 89
imp 2275 2281
imp 2282 89
= 1374 1913
imp 2284 89
all 2285
imp 2286 89
+ 1918 364
= 1216 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2287 2293
imp 2294 89
imp 2295 89
imp 2283 2296
imp 2297 89
imp 2298 89
imp 1896 2299
imp 2300 89
imp 2301 89
imp 2077 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2271 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2017 2313
imp 2073 2314
all 2315
all 2316
imp 2317 89
imp 2251 2318
imp 2319 89
imp 2320 89
imp 2016 2321
imp 2322 89
imp 2200 2323
imp 1745 2324
imp 1229 2325
all 2326
all 2327
all 2328
all 2329
all 2330
all 2331
all 2332
all 2333
all 2334
* 1751 1216
s 2336
= 169 2337
imp 2338 89
all 2339
imp 2340 89
* 1 2337
+ 2342 17
= 1453 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2341 2348
imp 2349 89
* 1768 1216
s 2351
= 793 2352
imp 2353 89
all 2354
imp 2355 89
* 1 2352
+ 2357 51
= 1453 2358
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
imp 2356 2363
imp 2364 89
* 1785 1216
s 2366
= 665 2367
imp 2368 89
all 2369
imp 2370 89
* 1 2367
+ 2372 112
= 1453 2373
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
imp 2371 2378
imp 2379 89
imp 2380 89
imp 2365 2381
imp 2382 89
imp 2383 89
imp 2350 2384
imp 2385 89
imp 2386 89
imp 2021 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2014 2392
imp 2017 2393
all 2394
* 1751 2085
s 2396
= 2078 2397
imp 2398 89
all 2399
imp 2400 89
v n14
* 1 2397
+ 2403 519
= 2402 2404
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
imp 2401 2409
imp 2410 89
* 1768 2085
s 2412
= 665 2413
imp 2414 89
all 2415
imp 2416 89
* 1 2413
+ 2418 112
= 2402 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2417 2424
imp 2425 89
* 1785 2085
s 2427
= 169 2428
imp 2429 89
all 2430
imp 2431 89
* 1 2428
+ 2433 17
= 2402 2434
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
imp 2432 2439
imp 2440 89
imp 2441 89
imp 2426 2442
imp 2443 89
imp 2444 89
imp 2411 2445
imp 2446 89
imp 2447 89
imp 2077 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
= 562 2397
imp 2454 89
all 2455
imp 2456 89
+ 2403 127
= 2402 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
= 169 2413
imp 2466 89
all 2467
imp 2468 89
+ 2418 17
= 2402 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
= 1374 2428
imp 2478 89
all 2479
imp 2480 89
+ 2433 364
= 2402 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
imp 2481 2487
imp 2488 89
imp 2489 89
imp 2477 2490
imp 2491 89
imp 2492 89
imp 2465 2493
imp 2494 89
imp 2495 89
imp 2077 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2453 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2017 2507
imp 2073 2508
all 2509
all 2510
imp 2511 89
imp 2395 2512
imp 2513 89
imp 2514 89
imp 2016 2515
imp 2516 89
+ 690 512
= 7 2518
imp 2519 89
all 2520
imp 2521 89
= 169 1753
imp 2523 89
all 2524
imp 2525 89
+ 1758 17
= 1154 2527
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
imp 2526 2532
imp 2533 89
= 793 1770
imp 2535 89
all 2536
imp 2537 89
+ 1775 51
= 1154 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2538 2544
imp 2545 89
= 665 1787
imp 2547 89
all 2548
imp 2549 89
+ 1792 112
= 1154 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2550 2556
imp 2557 89
imp 2558 89
imp 2546 2559
imp 2560 89
imp 2561 89
imp 2534 2562
imp 2563 89
imp 2564 89
imp 2522 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2014 2570
imp 2017 2571
all 2572
+ 1154 690
= 7 2574
imp 2575 89
all 2576
imp 2577 89
= 2078 2337
imp 2579 89
all 2580
imp 2581 89
+ 2342 519
= 1453 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
= 665 2352
imp 2591 89
all 2592
imp 2593 89
+ 2357 112
= 1453 2595
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
imp 2594 2600
imp 2601 89
= 169 2367
imp 2603 89
all 2604
imp 2605 89
+ 2372 17
= 1453 2607
imp 2608 89
all 2609
imp 2610 89
imp 2611 89
imp 2606 2612
imp 2613 89
imp 2614 89
imp 2602 2615
imp 2616 89
imp 2617 89
imp 2590 2618
imp 2619 89
imp 2620 89
imp 2578 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
= 562 2337
imp 2627 89
all 2628
imp 2629 89
+ 2342 127
= 1453 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
= 169 2352
imp 2639 89
all 2640
imp 2641 89
+ 2357 17
= 1453 2643
imp 2644 89
all 2645
imp 2646 89
imp 2647 89
imp 2642 2648
imp 2649 89
= 1374 2367
imp 2651 89
all 2652
imp 2653 89
+ 2372 364
= 1453 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
imp 2654 2660
imp 2661 89
imp 2662 89
imp 2650 2663
imp 2664 89
imp 2665 89
imp 2638 2666
imp 2667 89
imp 2668 89
imp 2578 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
imp 2626 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2017 2680
imp 2073 2681
all 2682
all 2683
imp 2684 89
imp 2573 2685
imp 2686 89
imp 2687 89
imp 2016 2688
imp 2689 89
imp 2517 2690
imp 1745 2691
imp 1483 2692
all 2693
all 2694
all 2695
all 2696
all 2697
all 2698
all 2699
all 2700
all 2701
all 2702
* 1204 112
= 169 2704
imp 2705 89
all 2706
imp 2707 89
imp 528 763
imp 2708 2709
all 2710
all 2711
imp 1290 2200
imp 1233 2713
all 2714
all 2715
all 2716
all 2717
imp 1341 2323
imp 1233 2719
all 2720
all 2721
all 2722
all 2723
imp 2718 2724
imp 2712 2725
all 2726
all 2727
all 2728
all 2729
all 2730
= 169 1234
imp 2732 89
all 2733
imp 2734 89
= 7 381
imp 2736 89
all 2737
imp 2738 89
* 1 381
+ 2740 5
= 512 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
imp 2739 2746
imp 2747 89
imp 1163 2748
imp 2735 2749
all 2750
all 2751
+ 1234 17
s 2753
* 2754 364
s 2755
= 7 2756
imp 2757 89
all 2758
imp 2759 89
* 1 2756
+ 2761 5
= 512 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
imp 2760 2767
imp 2768 89
imp 699 2769
imp 2708 2770
all 2771
all 2772
= 562 512
imp 2774 89
all 2775
imp 2776 89
* 1235 1216
s 2778
= 665 2779
imp 2780 89
all 2781
imp 2782 89
* 1 2779
+ 2784 112
= 1453 2785
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
imp 2783 2790
imp 2791 89
* 1252 1216
s 2793
= 169 2794
imp 2795 89
all 2796
imp 2797 89
* 1 2794
+ 2799 17
= 1453 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2798 2805
imp 2806 89
* 1269 1216
s 2808
= 7 2809
imp 2810 89
all 2811
imp 2812 89
* 1 2809
+ 2814 5
= 1453 2815
imp 2816 89
all 2817
imp 2818 89
imp 2819 89
imp 2813 2820
imp 2821 89
imp 2822 89
imp 2807 2823
imp 2824 89
imp 2825 89
imp 2792 2826
imp 2827 89
= 169 2397
imp 2829 89
all 2830
imp 2831 89
+ 2403 17
= 2402 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
= 793 2413
imp 2841 89
all 2842
imp 2843 89
+ 2418 51
= 2402 2845
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
imp 2844 2850
imp 2851 89
= 665 2428
imp 2853 89
all 2854
imp 2855 89
+ 2433 112
= 2402 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2856 2862
imp 2863 89
imp 2864 89
imp 2852 2865
imp 2866 89
imp 2867 89
imp 2840 2868
imp 2869 89
imp 2870 89
imp 2021 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2014 2876
imp 2017 2877
all 2878
v n15
* 1751 2880
s 2881
= 2078 2882
imp 2883 89
all 2884
imp 2885 89
v n16
* 1 2882
+ 2888 519
= 2887 2889
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
imp 2886 2894
imp 2895 89
* 1768 2880
s 2897
= 665 2898
imp 2899 89
all 2900
imp 2901 89
* 1 2898
+ 2903 112
= 2887 2904
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
imp 2902 2909
imp 2910 89
* 1785 2880
s 2912
= 169 2913
imp 2914 89
all 2915
imp 2916 89
* 1 2913
+ 2918 17
= 2887 2919
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
imp 2917 2924
imp 2925 89
imp 2926 89
imp 2911 2927
imp 2928 89
imp 2929 89
imp 2896 2930
imp 2931 89
imp 2932 89
imp 2077 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
= 562 2882
imp 2939 89
all 2940
imp 2941 89
+ 2888 127
= 2887 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
= 169 2898
imp 2951 89
all 2952
imp 2953 89
+ 2903 17
= 2887 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
= 1374 2913
imp 2963 89
all 2964
imp 2965 89
+ 2918 364
= 2887 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
imp 2974 89
imp 2962 2975
imp 2976 89
imp 2977 89
imp 2950 2978
imp 2979 89
imp 2980 89
imp 2077 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
imp 2938 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2017 2992
imp 2073 2993
all 2994
all 2995
imp 2996 89
imp 2879 2997
imp 2998 89
imp 2999 89
imp 2016 3000
imp 3001 89
imp 2828 3002
imp 2777 3003
all 3004
all 3005
all 3006
all 3007
imp 1534 2517
imp 1233 3009
all 3010
all 3011
all 3012
all 3013
+ 512 364
= 562 3015
imp 3016 89
all 3017
imp 3018 89
* 1235 519
s 3020
= 665 3021
imp 3022 89
all 3023
imp 3024 89
* 1 3021
+ 3026 112
= 690 3027
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
imp 3025 3032
imp 3033 89
* 1252 519
s 3035
= 169 3036
imp 3037 89
all 3038
imp 3039 89
* 1 3036
+ 3041 17
= 690 3042
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
imp 3040 3047
imp 3048 89
* 1269 519
s 3050
= 7 3051
imp 3052 89
all 3053
imp 3054 89
* 1 3051
+ 3056 5
= 690 3057
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
imp 3055 3062
imp 3063 89
imp 3064 89
imp 3049 3065
imp 3066 89
imp 3067 89
imp 3034 3068
imp 3069 89
imp 2021 2565
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 2014 3075
imp 2017 3076
all 3077
imp 2077 2621
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 2077 2669
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2017 3094
imp 2073 3095
all 3096
all 3097
imp 3098 89
imp 3078 3099
imp 3100 89
imp 3101 89
imp 2016 3102
imp 3103 89
imp 3070 3104
imp 3019 3105
all 3106
all 3107
all 3108
all 3109
imp 3014 3110
imp 3008 3111
imp 2773 3112
imp 2752 3113
all 3114
all 3115
all 3116
all 3117
all 3118
all 3119
all 3120
all 3121
= 169 1375
imp 3123 89
all 3124
imp 3125 89
imp 1163 699
imp 3126 3127
all 3128
all 3129
= 562 690
imp 3131 89
all 3132
imp 3133 89
imp 3134 3003
all 3135
all 3136
all 3137
all 3138
* 1235 364
s 3140
= 665 3141
imp 3142 89
all 3143
imp 3144 89
* 1 3141
+ 3146 112
= 512 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
imp 3145 3152
imp 3153 89
* 1252 364
s 3155
= 169 3156
imp 3157 89
all 3158
imp 3159 89
* 1 3156
+ 3161 17
= 512 3162
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
imp 3160 3167
imp 3168 89
* 1269 364
s 3170
= 7 3171
imp 3172 89
all 3173
imp 3174 89
* 1 3171
+ 3176 5
= 512 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3175 3182
imp 3183 89
imp 3184 89
imp 3169 3185
imp 3186 89
imp 3187 89
imp 3154 3188
imp 3189 89
= 169 1814
imp 3191 89
all 3192
imp 3193 89
+ 1819 17
= 690 3195
imp 3196 89
all 3197
imp 3198 89
imp 3199 89
imp 3194 3200
imp 3201 89
= 793 1829
imp 3203 89
all 3204
imp 3205 89
+ 1834 51
= 690 3207
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
imp 3206 3212
imp 3213 89
= 665 1844
imp 3215 89
all 3216
imp 3217 89
+ 1849 112
= 690 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 89
imp 3218 3224
imp 3225 89
imp 3226 89
imp 3214 3227
imp 3228 89
imp 3229 89
imp 3202 3230
imp 3231 89
imp 3232 89
imp 2021 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 2014 3238
imp 2017 3239
all 3240
= 2078 1753
imp 3242 89
all 3243
imp 3244 89
+ 1758 519
= 1154 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 1804
imp 3254 89
imp 3255 89
imp 2077 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
= 169 1770
imp 3262 89
all 3263
imp 3264 89
+ 1775 17
= 1154 3266
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
imp 3265 3271
imp 3272 89
= 1374 1787
imp 3274 89
all 3275
imp 3276 89
+ 1792 364
= 1154 3278
imp 3279 89
all 3280
imp 3281 89
imp 3282 89
imp 3277 3283
imp 3284 89
imp 3285 89
imp 3273 3286
imp 3287 89
imp 3288 89
imp 1766 3289
imp 3290 89
imp 3291 89
imp 2077 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3261 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
imp 2017 3303
imp 2073 3304
all 3305
all 3306
imp 3307 89
imp 3241 3308
imp 3309 89
imp 3310 89
imp 2016 3311
imp 3312 89
s 690
= 562 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 3009
all 3319
all 3320
all 3321
all 3322
imp 3313 3323
imp 3190 3324
imp 3139 3325
imp 3130 3326
all 3327
all 3328
all 3329
all 3330
all 3331
all 3332
all 3333
all 3334
= 562 739
imp 3336 89
all 3337
imp 3338 89
* 1235 1154
s 3340
= 665 3341
imp 3342 89
all 3343
imp 3344 89
* 1 3341
+ 3346 112
= 1216 3347
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
imp 3345 3352
imp 3353 89
* 1252 1154
s 3355
= 169 3356
imp 3357 89
all 3358
imp 3359 89
* 1 3356
+ 3361 17
= 1216 3362
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
imp 3360 3367
imp 3368 89
* 1269 1154
s 3370
= 7 3371
imp 3372 89
all 3373
imp 3374 89
* 1 3371
+ 3376 5
= 1216 3377
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
imp 3375 3382
imp 3383 89
imp 3384 89
imp 3369 3385
imp 3386 89
imp 3387 89
imp 3354 3388
imp 3389 89
= 169 2080
imp 3391 89
all 3392
imp 3393 89
+ 2086 17
= 2085 3395
imp 3396 89
all 3397
imp 3398 89
imp 3399 89
imp 3394 3400
imp 3401 89
= 793 2096
imp 3403 89
all 3404
imp 3405 89
+ 2101 51
= 2085 3407
imp 3408 89
all 3409
imp 3410 89
imp 3411 89
imp 3406 3412
imp 3413 89
= 665 2111
imp 3415 89
all 3416
imp 3417 89
+ 2116 112
= 2085 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 3426 89
imp 3414 3427
imp 3428 89
imp 3429 89
imp 3402 3430
imp 3431 89
imp 3432 89
imp 2021 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 2014 3438
imp 2017 3439
all 3440
* 1751 2402
s 3442
= 2078 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 519
= 2880 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
* 1768 2402
s 3457
= 665 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 112
= 2880 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
* 1785 2402
s 3472
= 169 3473
imp 3474 89
all 3475
imp 3476 89
* 1 3473
+ 3478 17
= 2880 3479
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
imp 3477 3484
imp 3485 89
imp 3486 89
imp 3471 3487
imp 3488 89
imp 3489 89
imp 3456 3490
imp 3491 89
imp 3492 89
imp 2077 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
= 562 3443
imp 3499 89
all 3500
imp 3501 89
+ 3448 127
= 2880 3503
imp 3504 89
all 3505
imp 3506 89
imp 3507 89
imp 3502 3508
imp 3509 89
= 169 3458
imp 3511 89
all 3512
imp 3513 89
+ 3463 17
= 2880 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3514 3520
imp 3521 89
= 1374 3473
imp 3523 89
all 3524
imp 3525 89
+ 3478 364
= 2880 3527
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
imp 3526 3532
imp 3533 89
imp 3534 89
imp 3522 3535
imp 3536 89
imp 3537 89
imp 3510 3538
imp 3539 89
imp 3540 89
imp 2077 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
imp 3498 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 2017 3552
imp 2073 3553
all 3554
all 3555
imp 3556 89
imp 3441 3557
imp 3558 89
imp 3559 89
imp 2016 3560
imp 3561 89
imp 3390 3562
imp 3339 3563
all 3564
all 3565
all 3566
all 3567
imp 567 2719
all 3569
all 3570
all 3571
all 3572
* 1751 17
s 3574
= 1619 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 512
= 112 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
* 1768 17
s 3589
= 1374 3590
imp 3591 89
all 3592
imp 3593 89
* 1 3590
+ 3595 364
= 112 3596
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
imp 3594 3601
imp 3602 89
* 1785 17
s 3604
= 562 3605
imp 3606 89
all 3607
imp 3608 89
* 1 3605
+ 3610 127
= 112 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3609 3616
imp 3617 89
imp 3618 89
imp 3603 3619
imp 3620 89
imp 3621 89
imp 3588 3622
imp 3623 89
imp 3624 89
imp 3573 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 1341 3636
imp 1233 3637
imp 3568 3638
all 3639
all 3640
all 3641
all 3642
all 3643
all 3644
all 3645
= 216 3575
imp 3647 89
all 3648
imp 3649 89
+ 3580 0
= 112 3651
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
imp 3650 3656
imp 3657 89
imp 3658 3622
imp 3659 89
imp 3660 89
imp 3573 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
all 3670
imp 3671 89
imp 3672 2015
all 3673
all 3674
+ 1099 1
= 3676 3575
imp 3677 89
all 3678
imp 3679 89
+ 3580 563
= 112 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
= 216 3590
imp 3689 89
all 3690
imp 3691 89
+ 3595 0
= 112 3693
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
imp 3692 3698
imp 3699 89
imp 3700 3619
imp 3701 89
imp 3702 89
imp 3688 3703
imp 3704 89
imp 3705 89
imp 3573 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
= 1374 3575
imp 3718 89
all 3719
imp 3720 89
+ 3580 364
= 112 3722
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
imp 3721 3727
imp 3728 89
= 793 3590
imp 3730 89
all 3731
imp 3732 89
+ 3595 51
= 112 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3733 3739
imp 3740 89
imp 3741 3619
imp 3742 89
imp 3743 89
imp 3729 3744
imp 3745 89
imp 3746 89
imp 3573 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3717 3758
all 3759
all 3760
s 864
+ 3762 1
= 3763 3575
imp 3764 89
all 3765
imp 3766 89
+ 3580 864
= 112 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
imp 3767 3773
imp 3774 89
= 3676 3590
imp 3776 89
all 3777
imp 3778 89
+ 3595 563
= 112 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3779 3785
imp 3786 89
imp 3787 3619
imp 3788 89
imp 3789 89
imp 3775 3790
imp 3791 89
imp 3792 89
imp 3573 3793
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
s 1091
+ 3805 1
= 3806 3575
imp 3807 89
all 3808
imp 3809 89
+ 3580 1091
= 112 3811
imp 3812 89
all 3813
imp 3814 89
imp 3815 89
imp 3810 3816
imp 3817 89
= 1619 3590
imp 3819 89
all 3820
imp 3821 89
+ 3595 512
= 112 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 3619
imp 3831 89
imp 3832 89
imp 3818 3833
imp 3834 89
imp 3835 89
imp 3573 3836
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
= 2078 3575
imp 3848 89
all 3849
imp 3850 89
+ 3580 519
= 112 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
= 562 3590
imp 3860 89
all 3861
imp 3862 89
+ 3595 127
= 112 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
= 1374 3605
imp 3872 89
all 3873
imp 3874 89
+ 3610 364
= 112 3876
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
imp 3875 3881
imp 3882 89
imp 3883 89
imp 3871 3884
imp 3885 89
imp 3886 89
imp 3859 3887
imp 3888 89
imp 3889 89
imp 3573 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
imp 3847 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3804 3907
all 3908
all 3909
all 3910
= 562 0
imp 3912 89
all 3913
imp 3914 89
imp 3190 3313
imp 3915 3916
all 3917
all 3918
all 3919
all 3920
all 3921
all 3922
+ 888 1
= 3924 3605
imp 3925 89
all 3926
imp 3927 89
+ 3610 561
= 112 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
imp 3928 3934
imp 3935 89
imp 3936 89
imp 3871 3937
imp 3938 89
imp 3939 89
imp 3658 3940
imp 3941 89
imp 3942 89
imp 3573 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
all 3954
imp 3758 3717
all 3956
all 3957
imp 3830 3884
imp 3959 89
imp 3960 89
imp 3818 3961
imp 3962 89
imp 3963 89
imp 3573 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
all 3973
imp 3974 89
imp 3859 3622
imp 3976 89
imp 3977 89
imp 3573 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
= 3763 3590
imp 3990 89
all 3991
imp 3992 89
+ 3595 864
= 112 3994
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
imp 3993 3999
imp 4000 89
imp 4001 3619
imp 4002 89
imp 4003 89
imp 3818 4004
imp 4005 89
imp 4006 89
imp 3573 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 3989 4018
imp 3975 4019
all 4020
all 4021
all 4022
all 4023
imp 3636 89
all 4025
imp 4026 89
all 4027
all 4028
imp 3859 3961
imp 4030 89
imp 4031 89
imp 3573 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
imp 3859 3833
imp 4044 89
imp 4045 89
imp 3573 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 104
imp 4043 4058
all 4059
all 4060
all 4061
all 4062
+ 112 17
s 4064
+ 4065 1
= 4066 5
imp 4067 89
all 4068
imp 4069 89
imp 3636 4070
all 4071
all 4072
all 4073
imp 3859 4004
imp 4075 89
imp 4076 89
imp 3573 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 186
imp 4043 4089
all 4090
all 4091
all 4092
all 4093
= 665 127
imp 4095 89
all 4096
imp 4097 89
+ 3314 1
= 4099 3575
imp 4100 89
all 4101
imp 4102 89
+ 3580 690
= 112 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4103 4109
imp 4110 89
imp 4111 3961
imp 4112 89
imp 4113 89
imp 3573 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
= 2078 3590
imp 4126 89
all 4127
imp 4128 89
+ 3595 519
= 112 4130
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
imp 4129 4135
imp 4136 89
imp 4137 3619
imp 4138 89
imp 4139 89
imp 4111 4140
imp 4141 89
imp 4142 89
imp 3573 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 186
imp 4125 4155
imp 4098 4156
all 4157
all 4158
all 4159
all 4160
all 4161
imp 3847 186
imp 4043 4163
all 4164
all 4165
all 4166
all 4167
= 4099 3590
imp 4169 89
all 4170
imp 4171 89
+ 3595 690
= 112 4173
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
imp 4172 4178
imp 4179 89
imp 4180 3884
imp 4181 89
imp 4182 89
imp 3588 4183
imp 4184 89
imp 4185 89
imp 3573 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4180 3619
imp 4198 89
imp 4199 89
imp 3859 4200
imp 4201 89
imp 4202 89
imp 3573 4203
imp 4204 89
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 186
imp 4197 4215
imp 4098 4216
all 4217
all 4218
all 4219
all 4220
all 4221
= 793 3575
imp 4223 89
all 4224
imp 4225 89
+ 3580 51
= 112 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
imp 4226 4232
imp 4233 89
imp 4234 3622
imp 4235 89
imp 4236 89
imp 3573 4237
imp 4238 89
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
+ 5 792
= 1 4249
imp 4248 4250
all 4251
all 4252
+ 1204 1
= 4254 3575
imp 4255 89
all 4256
imp 4257 89
+ 3580 792
= 112 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4258 4264
imp 4265 89
imp 4266 3622
imp 4267 89
imp 4268 89
imp 3573 4269
imp 4270 89
imp 4271 89
all 4272
imp 4273 89
imp 4274 89
all 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
* 792 5
+ 4281 1204
= 1 4282
imp 4280 4283
all 4284
all 4285
s 1204
+ 4287 1
= 4288 3575
imp 4289 89
all 4290
imp 4291 89
+ 3580 1204
= 112 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
imp 4292 4298
imp 4299 89
imp 4300 3961
imp 4301 89
imp 4302 89
imp 3573 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
+ 519 1204
= 169 4315
imp 4316 89
all 4317
imp 4318 89
* 5 792
s 4320
+ 4321 1
= 4322 818
imp 4323 89
all 4324
imp 4325 89
+ 823 4320
= 127 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 264 4334
imp 4319 4335
all 4336
all 4337
+ 364 1204
s 4339
* 4340 5
s 4341
= 665 4342
imp 4343 89
all 4344
imp 4345 89
* 1 4342
+ 4347 112
= 17 4348
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
imp 4346 4353
imp 4354 89
imp 4355 89
imp 4338 4356
imp 4357 89
imp 4358 89
imp 808 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
imp 4364 89
all 4365
imp 4366 89
+ 5 1204
= 4368 1
imp 4367 4369
imp 4314 4370
all 4371
all 4372
all 4373
imp 4137 3884
imp 4375 89
imp 4376 89
imp 4111 4377
imp 4378 89
imp 4379 89
imp 3573 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4111 3833
imp 4392 89
imp 4393 89
imp 3573 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 108
imp 4391 4406
imp 132 4407
all 4408
all 4409
all 4410
all 4411
all 4412
imp 3859 4183
imp 4414 89
imp 4415 89
imp 3573 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 3588 4200
imp 4428 89
imp 4429 89
imp 3573 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 108
imp 4427 4442
imp 132 4443
all 4444
all 4445
all 4446
all 4447
all 4448
imp 4001 3884
imp 4450 89
imp 4451 89
imp 3859 4452
imp 4453 89
imp 4454 89
imp 3573 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 3847 108
imp 4466 4467
all 4468
all 4469
all 4470
all 4471
+ 519 1
= 4473 364
imp 4474 89
all 4475
imp 4476 89
+ 512 1
= 4478 364
imp 4479 89
all 4480
imp 4481 89
s 739
+ 4483 1
= 4484 3575
imp 4485 89
all 4486
imp 4487 89
+ 3580 739
= 112 4489
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
imp 4488 4494
imp 4495 89
= 1619 3605
imp 4497 89
all 4498
imp 4499 89
+ 3610 512
= 112 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4500 4506
imp 4507 89
imp 4508 89
imp 4137 4509
imp 4510 89
imp 4511 89
imp 4496 4512
imp 4513 89
imp 4514 89
imp 3573 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
s 1154
+ 4527 1
= 4528 3575
imp 4529 89
all 4530
imp 4531 89
+ 3580 1154
= 112 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4532 4538
imp 4539 89
imp 4540 3961
imp 4541 89
imp 4542 89
imp 3573 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
+ 690 792
s 4555
+ 4556 1
= 4557 3575
imp 4558 89
all 4559
imp 4560 89
+ 3580 4555
= 112 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4561 4567
imp 4568 89
imp 4569 4140
imp 4570 89
imp 4571 89
imp 3573 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 186
imp 4554 4584
imp 4526 4585
imp 4482 4586
imp 4477 4587
all 4588
all 4589
all 4590
all 4591
all 4592
all 4593
all 4594
+ 512 1204
= 169 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 4335
all 4601
all 4602
+ 127 1204
s 4604
* 4605 5
s 4606
= 665 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 112
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
imp 4620 89
imp 4603 4621
imp 4622 89
imp 4623 89
imp 808 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
+ 17 792
* 4633 4633
+ 4634 1204
+ 4635 1
= 4636 5
imp 4637 89
all 4638
imp 4639 89
imp 4632 4640
all 4641
all 4642
s 4315
+ 4644 1
= 4645 3575
imp 4646 89
all 4647
imp 4648 89
+ 3580 4315
= 112 4650
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
imp 4649 4655
imp 4656 89
imp 4657 3833
imp 4658 89
imp 4659 89
imp 3573 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
* 168 168
+ 4672 1
= 4673 5
imp 4674 89
all 4675
imp 4676 89
imp 4671 4677
imp 4043 4678
all 4679
all 4680
all 4681
all 4682
* 864 864
s 4684
+ 4685 1
= 4686 3590
imp 4687 89
all 4688
imp 4689 89
+ 3595 4684
= 112 4691
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
imp 4690 4696
imp 4697 89
imp 4698 3884
imp 4699 89
imp 4700 89
imp 3859 4701
imp 4702 89
imp 4703 89
imp 3573 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
+ 519 4287
s 4716
+ 4717 1
= 4718 3575
imp 4719 89
all 4720
imp 4721 89
+ 3580 4716
= 112 4723
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 4722 4728
imp 4729 89
imp 4730 3833
imp 4731 89
imp 4732 89
imp 3573 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 186
imp 4715 4745
all 4746
all 4747
all 4748
all 4749
= 128 17
imp 4751 89
all 4752
imp 4753 89
* 17 17
+ 4755 112
= 1 4756
imp 720 4757
= 113 127
imp 4759 89
all 4760
imp 4761 89
* 112 112
+ 4763 112
+ 4764 17
= 1 4765
imp 4762 4766
imp 4767 89
imp 4758 4768
imp 4769 89
= 7 4672
imp 4771 89
all 4772
imp 4773 89
imp 4770 4774
imp 117 4775
imp 4754 4776
all 4777
all 4778
all 4779
all 4780
= 4478 127
imp 4782 89
all 4783
imp 4784 89
+ 364 1
= 4786 127
imp 4787 89
all 4788
imp 4789 89
= 1619 364
imp 4791 89
all 4792
imp 4793 89
* 127 127
+ 4795 364
= 17 4796
imp 4794 4797
= 4786 512
imp 4799 89
all 4800
imp 4801 89
* 364 364
+ 4803 364
+ 4804 127
= 17 4805
imp 4802 4806
imp 4807 89
imp 4798 4808
imp 4809 89
+ 1154 4287
s 4811
+ 4812 1
= 4813 3575
imp 4814 89
all 4815
imp 4816 89
+ 3580 4811
= 112 4818
imp 4819 89
all 4820
imp 4821 89
imp 4822 89
imp 4817 4823
imp 4824 89
imp 4825 4140
imp 4826 89
imp 4827 89
imp 3573 4828
imp 4829 89
imp 4830 89
all 4831
imp 4832 89
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4839 186
imp 4554 4840
imp 4810 4841
imp 4790 4842
imp 4785 4843
all 4844
all 4845
all 4846
all 4847
all 4848
all 4849
all 4850
imp 4851 89
imp 4750 4852
imp 4853 89
imp 4854 89
imp 4683 4855
imp 4856 89
imp 4857 89
imp 4595 4858
imp 4859 89
imp 4063 89
imp 4029 4861
imp 4862 89
imp 4863 89
imp 3911 4864
imp 4865 89
imp 4866 89
imp 3761 4867
imp 4868 89
imp 4869 89
imp 3675 4870
imp 4871 89
imp 4872 89
imp 4024 4873
imp 4874 89
imp 4875 89
imp 3958 4876
imp 4877 89
imp 4878 89
imp 3955 4879
imp 4880 89
hyp
* 1204 0
= 169 4883
imp 4884 89
all 4885
imp 4886 89
* 168 0
s 4888
= 7 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 5
= 0 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 264
imp 4887 4903
all 4904
all 4905
s 4883
* 4907 5
s 4908
= 216 4909
imp 4910 89
all 4911
imp 4912 89
* 1 4909
+ 4914 0
= 17 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4913 4920
imp 4921 89
+ 4883 51
s 4923
* 4924 5
s 4925
= 665 4926
imp 4927 89
all 4928
imp 4929 89
* 1 4926
+ 4931 112
= 17 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4930 4937
imp 4938 89
s 222
+ 4940 1
+ 4883 792
s 4942
* 4943 5
s 4944
= 4941 4945
imp 4946 89
all 4947
imp 4948 89
* 1 4945
+ 4950 222
= 17 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4949 4956
imp 4957 89
imp 4958 89
imp 4939 4959
imp 4960 89
imp 4961 89
imp 4922 4962
imp 4963 89
imp 4964 89
imp 4906 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
= 562 4926
imp 4973 89
all 4974
imp 4975 89
+ 4931 127
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
= 665 4945
imp 4985 89
all 4986
imp 4987 89
+ 4950 112
= 17 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4988 4994
imp 4995 89
imp 4996 89
imp 4984 4997
imp 4998 89
imp 4999 89
imp 4922 5000
imp 5001 89
imp 5002 89
imp 4906 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
all 5011
= 1374 4909
imp 5013 89
all 5014
imp 5015 89
+ 4914 364
= 17 5017
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
imp 5016 5022
imp 5023 89
imp 5024 5000
imp 5025 89
imp 5026 89
imp 4906 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
all 5035
all 5036
imp 1370 4903
all 5038
all 5039
imp 5040 1432
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
all 5048
all 5049
all 5050
= 0 1156
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
imp 1153 5056
imp 5057 89
imp 5058 264
imp 1370 5059
all 5060
all 5061
imp 5062 1432
imp 5063 89
imp 5064 89
all 5065
imp 5066 89
imp 5067 89
all 5068
imp 5069 89
all 5070
all 5071
all 5072
all 5073
spec 1445 0 4882
spec 5074 0 5075
spec 5051 0 5076
spec 5037 0 5077
spec 5012 1 5078
spec 5011 193 5079
= 3676 3605
imp 5081 89
all 5082
imp 5083 89
+ 3610 563
= 112 5085
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 5084 5090
imp 5091 89
imp 5092 89
imp 3603 5093
imp 5094 89
imp 5095 89
imp 3658 5096
imp 5097 89
imp 5098 89
imp 3573 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
= 3763 3605
imp 5111 89
all 5112
imp 5113 89
+ 3610 864
= 112 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 5122 89
imp 3830 5123
imp 5124 89
imp 5125 89
imp 3658 5126
imp 5127 89
imp 5128 89
imp 3573 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
* 1235 0
s 5141
= 665 5142
imp 5143 89
all 5144
imp 5145 89
* 1 5142
+ 5147 112
= 0 5148
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 5146 5153
imp 5154 89
* 1252 0
s 5156
= 169 5157
imp 5158 89
all 5159
imp 5160 89
* 1 5157
+ 5162 17
= 0 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5161 5168
imp 5169 89
* 1269 0
s 5171
= 7 5172
imp 5173 89
all 5174
imp 5175 89
* 1 5172
+ 5177 5
= 0 5178
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
imp 5176 5183
imp 5184 89
imp 5185 89
imp 5170 5186
imp 5187 89
imp 5188 89
imp 5155 5189
imp 5190 89
* 1751 0
s 5192
= 169 5193
imp 5194 89
all 5195
imp 5196 89
* 1 5193
+ 5198 17
= 0 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5197 5204
imp 5205 89
* 1768 0
s 5207
= 793 5208
imp 5209 89
all 5210
imp 5211 89
* 1 5208
+ 5213 51
= 0 5214
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
imp 5212 5219
imp 5220 89
* 1785 0
s 5222
= 665 5223
imp 5224 89
all 5225
imp 5226 89
* 1 5223
+ 5228 112
= 0 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5227 5234
imp 5235 89
imp 5236 89
imp 5221 5237
imp 5238 89
imp 5239 89
imp 5206 5240
imp 5241 89
imp 5242 89
imp 2021 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
imp 2014 5248
imp 2017 5249
all 5250
= 2078 5193
imp 5252 89
all 5253
imp 5254 89
+ 5198 519
= 0 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
= 665 5208
imp 5264 89
all 5265
imp 5266 89
+ 5213 112
= 0 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5267 5273
imp 5274 89
= 169 5223
imp 5276 89
all 5277
imp 5278 89
+ 5228 17
= 0 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 5275 5288
imp 5289 89
imp 5290 89
imp 5263 5291
imp 5292 89
imp 5293 89
imp 2077 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
= 562 5193
imp 5300 89
all 5301
imp 5302 89
+ 5198 127
= 0 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
= 169 5208
imp 5312 89
all 5313
imp 5314 89
+ 5213 17
= 0 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
= 1374 5223
imp 5324 89
all 5325
imp 5326 89
+ 5228 364
= 0 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 5323 5336
imp 5337 89
imp 5338 89
imp 5311 5339
imp 5340 89
imp 5341 89
imp 2077 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
imp 5299 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
imp 2017 5353
imp 2073 5354
all 5355
all 5356
imp 5357 89
imp 5251 5358
imp 5359 89
imp 5360 89
imp 2016 5361
imp 5362 89
imp 5191 5363
imp 3915 5364
all 5365
all 5366
all 5367
all 5368
= 0 0
= 168 168
imp 5370 5371
= 0 193
= 112 0
= 7 0
imp 5375 89
all 5376
imp 5377 89
* 1751 112
s 5379
= 169 5380
imp 5381 89
all 5382
imp 5383 89
* 1 5380
+ 5385 17
= 127 5386
imp 5387 89
all 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
* 1768 112
s 5394
= 793 5395
imp 5396 89
all 5397
imp 5398 89
* 1 5395
+ 5400 51
= 127 5401
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
imp 5399 5406
imp 5407 89
* 1785 112
s 5409
= 3676 5410
imp 5411 89
all 5412
imp 5413 89
* 1 5410
+ 5415 563
= 127 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5414 5421
imp 5422 89
imp 5423 89
imp 5408 5424
imp 5425 89
imp 5426 89
imp 5393 5427
imp 5428 89
imp 5429 89
imp 5378 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
imp 5374 5435
imp 5373 5436
all 5437
= 0 6
= 127 193
* 1751 364
s 5441
= 216 5442
imp 5443 89
all 5444
imp 5445 89
* 1 5442
+ 5447 0
= 512 5448
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
imp 5446 5453
imp 5454 89
* 1768 364
s 5456
= 665 5457
imp 5458 89
all 5459
imp 5460 89
* 1 5457
+ 5462 112
= 512 5463
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 5461 5468
imp 5469 89
* 1785 364
s 5471
= 169 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 17
= 512 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
imp 5485 89
imp 5470 5486
imp 5487 89
imp 5488 89
imp 5455 5489
imp 5490 89
imp 5491 89
imp 5378 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
= 562 5442
imp 5498 89
all 5499
imp 5500 89
+ 5447 127
= 512 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
= 169 5457
imp 5510 89
all 5511
imp 5512 89
+ 5462 17
= 512 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
= 3806 5472
imp 5522 89
all 5523
imp 5524 89
+ 5477 1091
= 512 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5525 5531
imp 5532 89
imp 5533 89
imp 5521 5534
imp 5535 89
imp 5536 89
imp 5509 5537
imp 5538 89
imp 5539 89
imp 5378 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5497 5546
imp 5547 89
imp 5548 89
all 5549
imp 5550 89
imp 5440 5551
imp 5439 5552
all 5553
all 5554
imp 5555 89
imp 5438 5556
imp 5557 89
imp 5558 89
imp 5372 5559
imp 5560 89
= 690 1298
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 1296 5566
imp 5567 89
= 690 1313
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
imp 1311 5573
imp 5574 89
= 690 1328
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 1326 5580
imp 5581 89
imp 5582 89
imp 5575 5583
imp 5584 89
imp 5585 89
imp 5568 5586
imp 5587 89
= 1154 2205
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 2204 5593
imp 5594 89
= 1154 2217
imp 5596 89
all 5597
imp 5598 89
imp 5599 89
imp 2216 5600
imp 5601 89
= 1154 2229
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 2228 5607
imp 5608 89
imp 5609 89
imp 5602 5610
imp 5611 89
imp 5612 89
imp 5595 5613
imp 5614 89
imp 5615 89
imp 2021 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 2014 5621
imp 2017 5622
all 5623
= 1453 2256
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 2255 5629
imp 5630 89
= 1453 1904
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
imp 1902 5636
imp 5637 89
= 1453 1919
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 1917 5643
imp 5644 89
imp 5645 89
imp 5638 5646
imp 5647 89
imp 5648 89
imp 5631 5649
imp 5650 89
imp 5651 89
imp 2077 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
= 1453 1889
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 1887 5662
imp 5663 89
= 1453 2276
imp 5665 89
all 5666
imp 5667 89
imp 5668 89
imp 2275 5669
imp 5670 89
= 1453 2288
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 2287 5676
imp 5677 89
imp 5678 89
imp 5671 5679
imp 5680 89
imp 5681 89
imp 5664 5682
imp 5683 89
imp 5684 89
imp 2077 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 5657 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 2017 5696
imp 2073 5697
all 5698
all 5699
imp 5700 89
imp 5624 5701
imp 5702 89
imp 5703 89
imp 2016 5704
imp 5705 89
imp 5588 5706
imp 567 5707
all 5708
all 5709
all 5710
all 5711
= 127 3651
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 3650 5717
imp 5718 89
= 127 3596
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 3594 5724
imp 5725 89
= 127 5085
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5084 5731
imp 5732 89
imp 5733 89
imp 5726 5734
imp 5735 89
imp 5736 89
imp 5719 5737
imp 5738 89
imp 5739 89
imp 5712 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5745 89
all 5746
imp 5747 89
spec 5138 5 4882
spec 5746 1 4882
= 562 51
imp 5751 89
all 5752
imp 5753 89
imp 5754 3916
all 5755
all 5756
all 5757
all 5758
imp 5759 4965
imp 5760 89
spec 3946 0 4882
imp 4902 763
imp 4887 5763
all 5764
all 5765
* 4907 17
s 5767
= 216 5768
imp 5769 89
all 5770
imp 5771 89
* 1 5768
+ 5773 0
= 112 5774
imp 5775 89
all 5776
imp 5777 89
imp 5778 89
imp 5772 5779
imp 5780 89
* 4924 17
s 5782
= 562 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 127
= 112 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
* 4943 17
s 5797
= 7 5798
imp 5799 89
all 5800
imp 5801 89
* 1 5798
+ 5803 5
= 112 5804
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
imp 5802 5809
imp 5810 89
imp 5811 89
imp 5796 5812
imp 5813 89
imp 5814 89
imp 5781 5815
imp 5816 89
= 1 222
imp 5370 5818
= 127 0
* 1751 127
s 5821
= 169 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 17
= 364 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
* 1768 127
s 5836
= 793 5837
imp 5838 89
all 5839
imp 5840 89
* 1 5837
+ 5842 51
= 364 5843
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
imp 5841 5848
imp 5849 89
* 1785 127
s 5851
= 665 5852
imp 5853 89
all 5854
imp 5855 89
* 1 5852
+ 5857 112
= 364 5858
imp 5859 89
all 5860
imp 5861 89
imp 5862 89
imp 5856 5863
imp 5864 89
imp 5865 89
imp 5850 5866
imp 5867 89
imp 5868 89
imp 5835 5869
imp 5870 89
imp 5871 89
imp 5378 5872
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5820 5877
imp 5373 5878
all 5879
= 364 193
* 1751 512
s 5882
= 216 5883
imp 5884 89
all 5885
imp 5886 89
* 1 5883
+ 5888 0
= 519 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5887 5894
imp 5895 89
* 1768 512
s 5897
= 665 5898
imp 5899 89
all 5900
imp 5901 89
* 1 5898
+ 5903 112
= 519 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5902 5909
imp 5910 89
* 1785 512
s 5912
= 169 5913
imp 5914 89
all 5915
imp 5916 89
* 1 5913
+ 5918 17
= 519 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5917 5924
imp 5925 89
imp 5926 89
imp 5911 5927
imp 5928 89
imp 5929 89
imp 5896 5930
imp 5931 89
imp 5932 89
imp 5378 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
= 562 5883
imp 5939 89
all 5940
imp 5941 89
+ 5888 127
= 519 5943
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
imp 5942 5948
imp 5949 89
= 169 5898
imp 5951 89
all 5952
imp 5953 89
+ 5903 17
= 519 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5954 5960
imp 5961 89
= 1374 5913
imp 5963 89
all 5964
imp 5965 89
+ 5918 364
= 519 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
imp 5974 89
imp 5962 5975
imp 5976 89
imp 5977 89
imp 5950 5978
imp 5979 89
imp 5980 89
imp 5378 5981
imp 5982 89
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5938 5987
imp 5988 89
imp 5989 89
all 5990
imp 5991 89
imp 5881 5992
imp 5439 5993
all 5994
all 5995
imp 5996 89
imp 5880 5997
imp 5998 89
imp 5999 89
imp 5819 6000
imp 6001 89
imp 5754 2719
all 6003
all 6004
all 6005
all 6006
imp 6002 6007
imp 5817 6008
imp 5369 6009
imp 5766 6010
imp 4902 2748
imp 4887 6012
all 6013
all 6014
* 4907 112
s 6016
= 216 6017
imp 6018 89
all 6019
imp 6020 89
* 1 6017
+ 6022 0
= 127 6023
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 6021 6028
imp 6029 89
* 4924 112
s 6031
= 169 6032
imp 6033 89
all 6034
imp 6035 89
* 1 6032
+ 6037 17
= 127 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6036 6043
imp 6044 89
* 4943 112
s 6046
= 7 6047
imp 6048 89
all 6049
imp 6050 89
* 1 6047
+ 6052 5
= 127 6053
imp 6054 89
all 6055
imp 6056 89
imp 6057 89
imp 6051 6058
imp 6059 89
imp 6060 89
imp 6045 6061
imp 6062 89
imp 6063 89
imp 6030 6064
imp 6065 89
imp 5370 2015
= 169 5442
imp 6068 89
all 6069
imp 6070 89
+ 5447 17
= 512 6072
imp 6073 89
all 6074
imp 6075 89
imp 6076 89
imp 6071 6077
imp 6078 89
= 793 5457
imp 6080 89
all 6081
imp 6082 89
+ 5462 51
= 512 6084
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
imp 6083 6089
imp 6090 89
= 665 5472
imp 6092 89
all 6093
imp 6094 89
+ 5477 112
= 512 6096
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
imp 6095 6101
imp 6102 89
imp 6103 89
imp 6091 6104
imp 6105 89
imp 6106 89
imp 6079 6107
imp 6108 89
imp 6109 89
imp 5378 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 2014 6115
imp 5373 6116
all 6117
= 216 1814
imp 6119 89
all 6120
imp 6121 89
+ 1819 0
= 690 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6122 6128
imp 6129 89
imp 6130 1861
imp 6131 89
imp 6132 89
imp 5378 6133
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
= 169 1829
imp 6139 89
all 6140
imp 6141 89
+ 1834 17
= 690 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
= 1374 1844
imp 6151 89
all 6152
imp 6153 89
+ 1849 364
= 690 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6154 6160
imp 6161 89
imp 6162 89
imp 6150 6163
imp 6164 89
imp 6165 89
imp 1827 6166
imp 6167 89
imp 6168 89
imp 5378 6169
imp 6170 89
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6138 6175
imp 6176 89
imp 6177 89
all 6178
imp 6179 89
imp 2017 6180
imp 5439 6181
all 6182
all 6183
imp 6184 89
imp 6118 6185
imp 6186 89
imp 6187 89
imp 6067 6188
imp 6189 89
imp 5754 3105
all 6191
all 6192
all 6193
all 6194
imp 6190 6195
imp 6066 6196
imp 5369 6197
imp 6015 6198
all 6199
imp 4902 528
imp 4887 6201
all 6202
all 6203
* 4907 127
s 6205
= 665 6206
imp 6207 89
all 6208
imp 6209 89
* 1 6206
+ 6211 112
= 364 6212
imp 6213 89
all 6214
imp 6215 89
imp 6216 89
imp 6210 6217
imp 6218 89
* 4924 127
s 6220
= 169 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 17
= 364 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
* 4943 127
s 6235
= 7 6236
imp 6237 89
all 6238
imp 6239 89
* 1 6236
+ 6241 5
= 364 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6240 6247
imp 6248 89
imp 6249 89
imp 6234 6250
imp 6251 89
imp 6252 89
imp 6219 6253
imp 6254 89
= 169 5883
imp 6256 89
all 6257
imp 6258 89
+ 5888 17
= 519 6260
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
imp 6259 6265
imp 6266 89
= 793 5898
imp 6268 89
all 6269
imp 6270 89
+ 5903 51
= 519 6272
imp 6273 89
all 6274
imp 6275 89
imp 6276 89
imp 6271 6277
imp 6278 89
= 665 5913
imp 6280 89
all 6281
imp 6282 89
+ 5918 112
= 519 6284
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 6283 6289
imp 6290 89
imp 6291 89
imp 6279 6292
imp 6293 89
imp 6294 89
imp 6267 6295
imp 6296 89
imp 6297 89
imp 5378 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 2014 6303
imp 2017 6304
all 6305
= 2078 1945
imp 6307 89
all 6308
imp 6309 89
+ 1950 519
= 739 6311
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
imp 6310 6316
imp 6317 89
imp 6318 1992
imp 6319 89
imp 6320 89
imp 5378 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
= 169 1960
imp 6327 89
all 6328
imp 6329 89
+ 1965 17
= 739 6331
imp 6332 89
all 6333
imp 6334 89
imp 6335 89
imp 6330 6336
imp 6337 89
= 1374 1975
imp 6339 89
all 6340
imp 6341 89
+ 1980 364
= 739 6343
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
imp 6342 6348
imp 6349 89
imp 6350 89
imp 6338 6351
imp 6352 89
imp 6353 89
imp 1958 6354
imp 6355 89
imp 6356 89
imp 5378 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 89
imp 6326 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 2017 6368
imp 2073 6369
all 6370
all 6371
imp 6372 89
imp 6306 6373
imp 6374 89
imp 6375 89
imp 2016 6376
imp 6377 89
imp 5754 2713
all 6379
all 6380
all 6381
all 6382
imp 6378 6383
imp 6255 6384
imp 5369 6385
imp 6204 6386
all 6387
all 6388
imp 4902 699
imp 3126 6390
all 6391
all 6392
imp 3134 5364
all 6394
all 6395
all 6396
all 6397
imp 6398 3325
imp 6393 6399
all 6400
all 6401
all 6402
= 739 692
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 689 6408
imp 6409 89
imp 4902 6410
imp 3126 6411
all 6412
all 6413
= 519 3147
imp 6415 89
all 6416
imp 6417 89
imp 6418 89
imp 3145 6419
imp 6420 89
= 519 3162
imp 6422 89
all 6423
imp 6424 89
imp 6425 89
imp 3160 6426
imp 6427 89
= 519 3177
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 3175 6433
imp 6434 89
imp 6435 89
imp 6428 6436
imp 6437 89
imp 6438 89
imp 6421 6439
imp 6440 89
= 739 3195
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 3194 6446
imp 6447 89
= 739 3207
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 3206 6453
imp 6454 89
= 739 3219
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
imp 3218 6460
imp 6461 89
imp 6462 89
imp 6455 6463
imp 6464 89
imp 6465 89
imp 6448 6466
imp 6467 89
imp 6468 89
imp 2021 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 2014 6474
imp 2017 6475
all 6476
= 1216 3246
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
imp 3245 6482
imp 6483 89
= 1216 1776
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 1774 6489
imp 6490 89
= 1216 1793
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 1791 6496
imp 6497 89
imp 6498 89
imp 6491 6499
imp 6500 89
imp 6501 89
imp 6484 6502
imp 6503 89
imp 6504 89
imp 2077 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
= 1216 1759
imp 6511 89
all 6512
imp 6513 89
imp 6514 89
imp 1757 6515
imp 6516 89
= 1216 3266
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 3265 6522
imp 6523 89
= 1216 3278
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 3277 6529
imp 6530 89
imp 6531 89
imp 6524 6532
imp 6533 89
imp 6534 89
imp 6517 6535
imp 6536 89
imp 6537 89
imp 2077 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 6510 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 2017 6549
imp 2073 6550
all 6551
all 6552
imp 6553 89
imp 6477 6554
imp 6555 89
imp 6556 89
imp 2016 6557
imp 6558 89
= 1216 1491
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 1489 6564
imp 6565 89
= 1216 1506
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 1504 6571
imp 6572 89
= 1216 1521
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
imp 1519 6578
imp 6579 89
imp 6580 89
imp 6573 6581
imp 6582 89
imp 6583 89
imp 6566 6584
imp 6585 89
= 2085 2343
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 2341 6591
imp 6592 89
= 2085 2358
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 2356 6598
imp 6599 89
= 2085 2373
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 2371 6605
imp 6606 89
imp 6607 89
imp 6600 6608
imp 6609 89
imp 6610 89
imp 6593 6611
imp 6612 89
imp 6613 89
imp 2021 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 2014 6619
imp 2017 6620
all 6621
= 2880 2404
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 2401 6627
imp 6628 89
= 2880 2419
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
imp 2417 6634
imp 6635 89
= 2880 2434
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 2432 6641
imp 6642 89
imp 6643 89
imp 6636 6644
imp 6645 89
imp 6646 89
imp 6629 6647
imp 6648 89
imp 6649 89
imp 2077 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
= 2880 2458
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
imp 2457 6660
imp 6661 89
= 2880 2470
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 2469 6667
imp 6668 89
= 2880 2482
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 2481 6674
imp 6675 89
imp 6676 89
imp 6669 6677
imp 6678 89
imp 6679 89
imp 6662 6680
imp 6681 89
imp 6682 89
imp 2077 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6655 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 2017 6694
imp 2073 6695
all 6696
all 6697
imp 6698 89
imp 6622 6699
imp 6700 89
imp 6701 89
imp 2016 6702
imp 6703 89
imp 6586 6704
imp 3318 6705
all 6706
all 6707
all 6708
all 6709
imp 6559 6710
imp 6441 6711
imp 6398 6712
imp 6414 6713
all 6714
all 6715
all 6716
all 6717
all 6403
all 6719
imp 5058 699
imp 3126 6721
all 6722
all 6723
= 0 2785
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
imp 2783 6729
imp 6730 89
= 0 2800
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 2798 6736
imp 6737 89
= 0 2815
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 2813 6743
imp 6744 89
imp 6745 89
imp 6738 6746
imp 6747 89
imp 6748 89
imp 6731 6749
imp 6750 89
= 0 2833
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 2832 6756
imp 6757 89
= 0 2845
imp 6759 89
all 6760
imp 6761 89
imp 6762 89
imp 2844 6763
imp 6764 89
= 0 2857
imp 6766 89
all 6767
imp 6768 89
imp 6769 89
imp 2856 6770
imp 6771 89
imp 6772 89
imp 6765 6773
imp 6774 89
imp 6775 89
imp 6758 6776
imp 6777 89
imp 6778 89
imp 2021 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 2014 6784
imp 2017 6785
all 6786
= 0 2889
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 2886 6792
imp 6793 89
= 0 2904
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 2902 6799
imp 6800 89
= 0 2919
imp 6802 89
all 6803
imp 6804 89
imp 6805 89
imp 2917 6806
imp 6807 89
imp 6808 89
imp 6801 6809
imp 6810 89
imp 6811 89
imp 6794 6812
imp 6813 89
imp 6814 89
imp 2077 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
= 0 2943
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 2942 6825
imp 6826 89
= 0 2955
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 2954 6832
imp 6833 89
= 0 2967
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 2966 6839
imp 6840 89
imp 6841 89
imp 6834 6842
imp 6843 89
imp 6844 89
imp 6827 6845
imp 6846 89
imp 6847 89
imp 2077 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
imp 6820 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 2017 6859
imp 2073 6860
all 6861
all 6862
imp 6863 89
imp 6787 6864
imp 6865 89
imp 6866 89
imp 2016 6867
imp 6868 89
imp 6751 6869
imp 3134 6870
all 6871
all 6872
all 6873
all 6874
imp 6875 3325
imp 6724 6876
all 6877
all 6878
all 6879
all 6880
all 6881
all 6882
spec 3334 0 4882
spec 6883 0 6884
spec 6720 5 6885
spec 6718 1 6886
spec 6403 0 6887
spec 6389 0 6888
spec 6200 17 6889
spec 6011 168 6890
mp 4906 6891 4882
mp 5369 6892 4882
mp 4964 6893 4882
mp 5561 6894 4882
mp 5759 4882 6895
mp 4964 6896 4882
intro 6897
mp 5761 5762 6898
intro 6899
mp 3948 5750 6900
intro 6901
mp 5748 5749 6902
intro 6903
intro 6904
refl 168
law 6906
intro 6907
mp 5372 4882 6908
= 0 1
imp 6910 89
imp 283 6911
spec 189 0 4882
spec 6912 193 6913
spec 220 1 4882
mp 220 6914 6915
mp 5373 6916 4882
intro 6917
dne 6918
intro 6919
intro 6920
gen 6921
mp 5438 4882 6922
= 216 168
imp 6924 89
all 6925
imp 6926 89
spec 6912 6 6913
spec 220 5 4882
mp 6927 6928 6929
mp 5439 6930 4882
intro 6931
dne 6932
intro 6933
intro 6934
gen 6935
gen 6936
mp 5555 6923 6937
intro 6938
mp 5558 6909 6939
intro 6940
mp 5561 6905 6941
intro 6942
= 0 3147
imp 6944 89
all 6945
imp 6946 89
imp 6947 89
imp 3145 6948
imp 6949 89
= 0 3162
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
imp 3160 6955
imp 6956 89
= 0 3177
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 3175 6962
imp 6963 89
imp 6964 89
imp 6957 6965
imp 6966 89
imp 6967 89
imp 6950 6968
imp 6969 89
= 0 3195
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
imp 3194 6975
imp 6976 89
= 0 3207
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 3206 6982
imp 6983 89
= 0 3219
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 3218 6989
imp 6990 89
imp 6991 89
imp 6984 6992
imp 6993 89
imp 6994 89
imp 6977 6995
imp 6996 89
imp 6997 89
imp 2021 6998
imp 6999 89
imp 7000 89
all 7001
imp 7002 89
imp 2014 7003
imp 2017 7004
all 7005
= 0 3246
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 3245 7011
imp 7012 89
= 0 1776
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 1774 7018
imp 7019 89
= 0 1793
imp 7021 89
all 7022
imp 7023 89
imp 7024 89
imp 1791 7025
imp 7026 89
imp 7027 89
imp 7020 7028
imp 7029 89
imp 7030 89
imp 7013 7031
imp 7032 89
imp 7033 89
imp 2077 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
= 0 1759
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 1757 7044
imp 7045 89
= 0 3266
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
imp 3265 7051
imp 7052 89
= 0 3278
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 3277 7058
imp 7059 89
imp 7060 89
imp 7053 7061
imp 7062 89
imp 7063 89
imp 7046 7064
imp 7065 89
imp 7066 89
imp 2077 7067
imp 7068 89
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7039 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 2017 7078
imp 2073 7079
all 7080
all 7081
imp 7082 89
imp 7006 7083
imp 7084 89
imp 7085 89
imp 2016 7086
imp 7087 89
imp 6970 7088
imp 3915 7089
all 7090
all 7091
all 7092
all 7093
spec 3922 0 4882
spec 7094 0 7095
mp 5369 6943 7096
intro 7097
mp 4964 4882 4882
intro 7099
intro 7100
mp 4966 4882 7101
intro 7102
dne 7103
mp 4964 7098 7104
intro 7105
mp 4906 4882 4882
intro 7107
intro 7108
mp 4966 4882 7109
intro 7110
dne 7111
mp 4906 7106 7112
intro 7113
mp 4967 7114 4882
mp 5140 4882 7115
intro 7116
gen 7117
mp 4969 4882 7118
intro 7119
dne 7120
mp 5110 4882 7121
intro 7122
gen 7123
mp 4972 5080 7124
intro 7125
dne 7126
gen 7127
mp 3955 4882 7128
imp 3700 3884
imp 7130 89
imp 7131 89
imp 3775 7132
imp 7133 89
imp 7134 89
imp 3573 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
all 7144
imp 7145 89
imp 3700 4509
imp 7147 89
imp 7148 89
imp 3818 7149
imp 7150 89
imp 7151 89
imp 3573 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
s 3314
+ 7164 1
= 7165 3575
imp 7166 89
all 7167
imp 7168 89
+ 3580 3314
= 112 7170
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7169 7175
imp 7176 89
= 2078 3605
imp 7178 89
all 7179
imp 7180 89
+ 3610 519
= 112 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7181 7187
imp 7188 89
imp 7189 89
imp 3700 7190
imp 7191 89
imp 7192 89
imp 7177 7193
imp 7194 89
imp 7195 89
imp 3573 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
all 7205
imp 7206 89
* 1204 563
= 169 7208
imp 7209 89
all 7210
imp 7211 89
imp 528 264
imp 7212 7213
all 7214
all 7215
* 1204 222
s 7217
* 7218 5
s 7219
= 3806 7220
imp 7221 89
all 7222
imp 7223 89
* 1 7220
+ 7225 1091
= 17 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
+ 7217 51
s 7234
* 7235 5
s 7236
= 216 7237
imp 7238 89
all 7239
imp 7240 89
* 1 7237
+ 7242 0
= 17 7243
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
imp 7241 7248
imp 7249 89
+ 7217 792
s 7251
* 7252 5
s 7253
= 1619 7254
imp 7255 89
all 7256
imp 7257 89
* 1 7254
+ 7259 512
= 17 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7258 7265
imp 7266 89
imp 7267 89
imp 7250 7268
imp 7269 89
imp 7270 89
imp 7233 7271
imp 7272 89
imp 7273 89
imp 7216 7274
imp 7275 89
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
all 7280
* 1204 864
= 169 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 700
all 7287
all 7288
* 1204 561
s 7290
* 7291 5
s 7292
= 7165 7293
imp 7294 89
all 7295
imp 7296 89
* 1 7293
+ 7298 3314
= 17 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7297 7304
imp 7305 89
+ 7290 51
s 7307
* 7308 5
s 7309
= 216 7310
imp 7311 89
all 7312
imp 7313 89
* 1 7310
+ 7315 0
= 17 7316
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
imp 7314 7321
imp 7322 89
+ 7290 792
s 7324
* 7325 5
s 7326
= 665 7327
imp 7328 89
all 7329
imp 7330 89
* 1 7327
+ 7332 112
= 17 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7331 7338
imp 7339 89
imp 7340 89
imp 7323 7341
imp 7342 89
imp 7343 89
imp 7306 7344
imp 7345 89
imp 7346 89
imp 7289 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
* 1204 1091
= 169 7356
imp 7357 89
all 7358
imp 7359 89
imp 748 264
imp 7360 7361
all 7362
all 7363
s 4483
+ 7365 1
s 7208
* 7367 5
s 7368
= 7366 7369
imp 7370 89
all 7371
imp 7372 89
* 1 7369
+ 7374 4483
= 17 7375
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
imp 7373 7380
imp 7381 89
+ 7208 51
s 7383
* 7384 5
s 7385
= 562 7386
imp 7387 89
all 7388
imp 7389 89
* 1 7386
+ 7391 127
= 17 7392
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 7390 7397
imp 7398 89
+ 7208 792
s 7400
* 7401 5
s 7402
= 665 7403
imp 7404 89
all 7405
imp 7406 89
* 1 7403
+ 7408 112
= 17 7409
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7407 7414
imp 7415 89
imp 7416 89
imp 7399 7417
imp 7418 89
imp 7419 89
imp 7382 7420
imp 7421 89
imp 7422 89
imp 7364 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
all 7431
* 1204 3314
= 169 7433
imp 7434 89
all 7435
imp 7436 89
imp 7437 1164
all 7438
all 7439
s 7282
* 7441 5
s 7442
= 1374 7443
imp 7444 89
all 7445
imp 7446 89
* 1 7443
+ 7448 364
= 17 7449
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7447 7454
imp 7455 89
+ 7282 51
s 7457
* 7458 5
s 7459
= 562 7460
imp 7461 89
all 7462
imp 7463 89
* 1 7460
+ 7465 127
= 17 7466
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 7464 7471
imp 7472 89
+ 7282 792
s 7474
* 7475 5
s 7476
= 665 7477
imp 7478 89
all 7479
imp 7480 89
* 1 7477
+ 7482 112
= 17 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7481 7488
imp 7489 89
imp 7490 89
imp 7473 7491
imp 7492 89
imp 7493 89
imp 7456 7494
imp 7495 89
imp 7496 89
imp 7440 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
imp 7504 89
all 7505
all 7506
imp 1225 264
imp 1370 7508
all 7509
all 7510
imp 7511 1432
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
all 7519
all 7520
all 7521
= 1453 1156
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 1153 7527
imp 7528 89
imp 7529 264
imp 1370 7530
all 7531
all 7532
imp 7533 1432
imp 7534 89
imp 7535 89
all 7536
imp 7537 89
imp 7538 89
all 7539
imp 7540 89
all 7541
all 7542
all 7543
all 7544
spec 1445 17 4882
spec 7545 5 7546
spec 7522 193 7547
spec 7507 561 7548
spec 7432 0 7549
spec 7355 112 7550
= 7366 3575
imp 7552 89
all 7553
imp 7554 89
+ 3580 4483
= 112 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7555 7561
imp 7562 89
= 4099 3605
imp 7564 89
all 7565
imp 7566 89
+ 3610 690
= 112 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7567 7573
imp 7574 89
imp 7575 89
imp 3700 7576
imp 7577 89
imp 7578 89
imp 7563 7579
imp 7580 89
imp 7581 89
imp 3573 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
s 4527
+ 7594 1
= 7595 3575
imp 7596 89
all 7597
imp 7598 89
+ 3580 4527
= 112 7600
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 7599 7605
imp 7606 89
= 4484 3605
imp 7608 89
all 7609
imp 7610 89
+ 3610 739
= 112 7612
imp 7613 89
all 7614
imp 7615 89
imp 7616 89
imp 7611 7617
imp 7618 89
imp 7619 89
imp 3700 7620
imp 7621 89
imp 7622 89
imp 7607 7623
imp 7624 89
imp 7625 89
imp 3573 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
= 7 561
imp 7638 89
all 7639
imp 7640 89
imp 3741 7190
imp 7642 89
imp 7643 89
imp 4111 7644
imp 7645 89
imp 7646 89
imp 7641 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
= 864 0
= 364 51
imp 7653 7654
= 1091 193
= 7 563
imp 7657 89
all 7658
imp 7659 89
= 4099 5410
imp 7661 89
all 7662
imp 7663 89
+ 5415 690
= 127 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7664 7670
imp 7671 89
imp 7672 89
imp 5408 7673
imp 7674 89
imp 7675 89
imp 5393 7676
imp 7677 89
imp 7678 89
imp 7660 7679
imp 7680 89
imp 7681 89
all 7682
imp 7683 89
imp 5370 7684
imp 7656 7685
all 7686
= 3314 6
= 7 1091
imp 7689 89
all 7690
imp 7691 89
s 1216
s 7693
+ 7694 1
= 7695 5442
imp 7696 89
all 7697
imp 7698 89
+ 5447 7693
= 512 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7707 5489
imp 7708 89
imp 7709 89
imp 7692 7710
imp 7711 89
imp 7712 89
all 7713
imp 7714 89
= 4528 5472
imp 7716 89
all 7717
imp 7718 89
+ 5477 1154
= 512 7720
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 7719 7725
imp 7726 89
imp 7727 89
imp 5521 7728
imp 7729 89
imp 7730 89
imp 5509 7731
imp 7732 89
imp 7733 89
imp 7692 7734
imp 7735 89
imp 7736 89
all 7737
imp 7738 89
imp 7739 89
imp 7715 7740
imp 7741 89
imp 7742 89
all 7743
imp 7744 89
imp 5373 7745
imp 7688 7746
all 7747
all 7748
imp 7749 89
imp 7687 7750
imp 7751 89
imp 7752 89
imp 7655 7753
imp 7754 89
= 127 7556
imp 7756 89
all 7757
imp 7758 89
imp 7759 89
imp 7555 7760
imp 7761 89
= 127 3693
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
imp 3692 7767
imp 7768 89
= 127 7568
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7567 7774
imp 7775 89
imp 7776 89
imp 7769 7777
imp 7778 89
imp 7779 89
imp 7762 7780
imp 7781 89
imp 7782 89
imp 5712 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
spec 7635 5 4882
spec 7789 1 4882
= 562 3805
imp 7794 89
all 7795
imp 7796 89
imp 7797 3916
all 7798
all 7799
all 7800
all 7801
imp 7802 7274
imp 7803 89
spec 7199 168 4882
= 562 1091
imp 7806 89
all 7807
imp 7808 89
imp 7809 2713
all 7810
all 7811
all 7812
all 7813
imp 699 763
imp 7286 7815
all 7816
all 7817
* 7291 17
s 7819
= 7165 7820
imp 7821 89
all 7822
imp 7823 89
* 1 7820
+ 7825 3314
= 112 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7824 7831
imp 7832 89
* 7308 17
s 7834
= 216 7835
imp 7836 89
all 7837
imp 7838 89
* 1 7835
+ 7840 0
= 112 7841
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7839 7846
imp 7847 89
* 7325 17
s 7849
= 7 7850
imp 7851 89
all 7852
imp 7853 89
* 1 7850
+ 7855 5
= 112 7856
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
imp 7854 7861
imp 7862 89
imp 7863 89
imp 7848 7864
imp 7865 89
imp 7866 89
imp 7833 7867
imp 7868 89
= 1091 0
imp 7870 860
= 3314 193
= 7 864
imp 7873 89
all 7874
imp 7875 89
imp 7876 5872
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 5370 7881
imp 7872 7882
all 7883
= 4483 6
= 7 3314
imp 7886 89
all 7887
imp 7888 89
s 1453
s 7890
+ 7891 1
= 7892 5883
imp 7893 89
all 7894
imp 7895 89
+ 5888 7890
= 519 7897
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 7896 7902
imp 7903 89
imp 7904 5930
imp 7905 89
imp 7906 89
imp 7889 7907
imp 7908 89
imp 7909 89
all 7910
imp 7911 89
imp 7889 5981
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 7912 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 5373 7923
imp 7885 7924
all 7925
all 7926
imp 7927 89
imp 7884 7928
imp 7929 89
imp 7930 89
imp 7871 7931
imp 7932 89
= 562 7164
imp 7934 89
all 7935
imp 7936 89
imp 7937 2719
all 7938
all 7939
all 7940
all 7941
imp 7933 7942
imp 7869 7943
imp 3323 7944
imp 7818 7945
imp 748 2748
imp 7360 7947
all 7948
all 7949
= 562 4483
imp 7951 89
all 7952
imp 7953 89
imp 7954 3563
all 7955
all 7956
all 7957
all 7958
* 7367 112
s 7960
= 7366 7961
imp 7962 89
all 7963
imp 7964 89
* 1 7961
+ 7966 4483
= 127 7967
imp 7968 89
all 7969
imp 7970 89
imp 7971 89
imp 7965 7972
imp 7973 89
* 7384 112
s 7975
= 169 7976
imp 7977 89
all 7978
imp 7979 89
* 1 7976
+ 7981 17
= 127 7982
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
imp 7980 7987
imp 7988 89
* 7401 112
s 7990
= 7 7991
imp 7992 89
all 7993
imp 7994 89
* 1 7991
+ 7996 5
= 127 7997
imp 7998 89
all 7999
imp 8000 89
imp 8001 89
imp 7995 8002
imp 8003 89
imp 8004 89
imp 7989 8005
imp 8006 89
imp 8007 89
imp 7974 8008
imp 8009 89
= 3314 0
imp 8011 2015
= 4483 193
imp 7692 6110
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 2014 8018
imp 8013 8019
all 8020
= 4527 6
= 7 4483
imp 8023 89
all 8024
imp 8025 89
s 2085
s 8027
+ 8028 1
= 8029 1814
imp 8030 89
all 8031
imp 8032 89
+ 1819 8027
= 690 8034
imp 8035 89
all 8036
imp 8037 89
imp 8038 89
imp 8033 8039
imp 8040 89
imp 8041 1861
imp 8042 89
imp 8043 89
imp 8026 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 8026 6169
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8049 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 2017 8060
imp 8022 8061
all 8062
all 8063
imp 8064 89
imp 8021 8065
imp 8066 89
imp 8067 89
imp 8012 8068
imp 8069 89
= 562 7365
imp 8071 89
all 8072
imp 8073 89
imp 8074 3105
all 8075
all 8076
all 8077
all 8078
imp 8070 8079
imp 8010 8080
imp 7959 8081
imp 7950 8082
all 8083
imp 1163 528
imp 7437 8085
all 8086
all 8087
= 562 4527
imp 8089 89
all 8090
imp 8091 89
imp 8092 3003
all 8093
all 8094
all 8095
all 8096
* 7441 127
s 8098
= 665 8099
imp 8100 89
all 8101
imp 8102 89
* 1 8099
+ 8104 112
= 364 8105
imp 8106 89
all 8107
imp 8108 89
imp 8109 89
imp 8103 8110
imp 8111 89
* 7458 127
s 8113
= 169 8114
imp 8115 89
all 8116
imp 8117 89
* 1 8114
+ 8119 17
= 364 8120
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
imp 8118 8125
imp 8126 89
* 7475 127
s 8128
= 7 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 5
= 364 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
imp 8142 89
imp 8127 8143
imp 8144 89
imp 8145 89
imp 8112 8146
imp 8147 89
imp 7889 6298
imp 8149 89
imp 8150 89
all 8151
imp 8152 89
imp 2014 8153
imp 2017 8154
all 8155
= 7 4527
imp 8157 89
all 8158
imp 8159 89
imp 8160 6321
imp 8161 89
imp 8162 89
all 8163
imp 8164 89
imp 8160 6357
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 8165 8171
imp 8172 89
imp 8173 89
all 8174
imp 8175 89
imp 2017 8176
imp 2073 8177
all 8178
all 8179
imp 8180 89
imp 8156 8181
imp 8182 89
imp 8183 89
imp 2016 8184
imp 8185 89
= 562 7594
imp 8187 89
all 8188
imp 8189 89
imp 8190 2713
all 8191
all 8192
all 8193
all 8194
imp 8186 8195
imp 8148 8196
imp 8097 8197
imp 8088 8198
all 8199
all 8200
imp 1225 699
imp 3126 8202
all 8203
all 8204
* 1235 1453
s 8206
= 665 8207
imp 8208 89
all 8209
imp 8210 89
* 1 8207
+ 8212 112
= 2085 8213
imp 8214 89
all 8215
imp 8216 89
imp 8217 89
imp 8211 8218
imp 8219 89
* 1252 1453
s 8221
= 169 8222
imp 8223 89
all 8224
imp 8225 89
* 1 8222
+ 8227 17
= 2085 8228
imp 8229 89
all 8230
imp 8231 89
imp 8232 89
imp 8226 8233
imp 8234 89
* 1269 1453
s 8236
= 7 8237
imp 8238 89
all 8239
imp 8240 89
* 1 8237
+ 8242 5
= 2085 8243
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 8241 8248
imp 8249 89
imp 8250 89
imp 8235 8251
imp 8252 89
imp 8253 89
imp 8220 8254
imp 8255 89
= 169 3443
imp 8257 89
all 8258
imp 8259 89
+ 3448 17
= 2880 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8260 8266
imp 8267 89
= 793 3458
imp 8269 89
all 8270
imp 8271 89
+ 3463 51
= 2880 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8272 8278
imp 8279 89
= 665 3473
imp 8281 89
all 8282
imp 8283 89
+ 3478 112
= 2880 8285
imp 8286 89
all 8287
imp 8288 89
imp 8289 89
imp 8284 8290
imp 8291 89
imp 8292 89
imp 8280 8293
imp 8294 89
imp 8295 89
imp 8268 8296
imp 8297 89
imp 8298 89
imp 2021 8299
imp 8300 89
imp 8301 89
all 8302
imp 8303 89
imp 2014 8304
imp 2017 8305
all 8306
* 1751 2887
s 8308
= 2078 8309
imp 8310 89
all 8311
imp 8312 89
v n17
* 1 8309
+ 8315 519
= 8314 8316
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8313 8321
imp 8322 89
* 1768 2887
s 8324
= 665 8325
imp 8326 89
all 8327
imp 8328 89
* 1 8325
+ 8330 112
= 8314 8331
imp 8332 89
all 8333
imp 8334 89
imp 8335 89
imp 8329 8336
imp 8337 89
* 1785 2887
s 8339
= 169 8340
imp 8341 89
all 8342
imp 8343 89
* 1 8340
+ 8345 17
= 8314 8346
imp 8347 89
all 8348
imp 8349 89
imp 8350 89
imp 8344 8351
imp 8352 89
imp 8353 89
imp 8338 8354
imp 8355 89
imp 8356 89
imp 8323 8357
imp 8358 89
imp 8359 89
imp 2077 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
= 562 8309
imp 8366 89
all 8367
imp 8368 89
+ 8315 127
= 8314 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8369 8375
imp 8376 89
= 169 8325
imp 8378 89
all 8379
imp 8380 89
+ 8330 17
= 8314 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
= 1374 8340
imp 8390 89
all 8391
imp 8392 89
+ 8345 364
= 8314 8394
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 8393 8399
imp 8400 89
imp 8401 89
imp 8389 8402
imp 8403 89
imp 8404 89
imp 8377 8405
imp 8406 89
imp 8407 89
imp 2077 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8365 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 2017 8419
imp 2073 8420
all 8421
all 8422
imp 8423 89
imp 8307 8424
imp 8425 89
imp 8426 89
imp 2016 8427
imp 8428 89
imp 8256 8429
imp 3134 8430
all 8431
all 8432
all 8433
all 8434
imp 8435 3325
imp 8205 8436
all 8437
all 8438
all 8439
imp 1462 6410
imp 3126 8441
all 8442
all 8443
* 1235 2085
s 8445
= 665 8446
imp 8447 89
all 8448
imp 8449 89
* 1 8446
+ 8451 112
= 2402 8452
imp 8453 89
all 8454
imp 8455 89
imp 8456 89
imp 8450 8457
imp 8458 89
* 1252 2085
s 8460
= 169 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 17
= 2402 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
* 1269 2085
s 8475
= 7 8476
imp 8477 89
all 8478
imp 8479 89
* 1 8476
+ 8481 5
= 2402 8482
imp 8483 89
all 8484
imp 8485 89
imp 8486 89
imp 8480 8487
imp 8488 89
imp 8489 89
imp 8474 8490
imp 8491 89
imp 8492 89
imp 8459 8493
imp 8494 89
= 169 2882
imp 8496 89
all 8497
imp 8498 89
+ 2888 17
= 2887 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
imp 8499 8505
imp 8506 89
= 793 2898
imp 8508 89
all 8509
imp 8510 89
+ 2903 51
= 2887 8512
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
imp 8511 8517
imp 8518 89
= 665 2913
imp 8520 89
all 8521
imp 8522 89
+ 2918 112
= 2887 8524
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 8523 8529
imp 8530 89
imp 8531 89
imp 8519 8532
imp 8533 89
imp 8534 89
imp 8507 8535
imp 8536 89
imp 8537 89
imp 2021 8538
imp 8539 89
imp 8540 89
all 8541
imp 8542 89
imp 2014 8543
imp 2017 8544
all 8545
* 1751 8314
s 8547
= 2078 8548
imp 8549 89
all 8550
imp 8551 89
v n18
* 1 8548
+ 8554 519
= 8553 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8552 8560
imp 8561 89
* 1768 8314
s 8563
= 665 8564
imp 8565 89
all 8566
imp 8567 89
* 1 8564
+ 8569 112
= 8553 8570
imp 8571 89
all 8572
imp 8573 89
imp 8574 89
imp 8568 8575
imp 8576 89
* 1785 8314
s 8578
= 169 8579
imp 8580 89
all 8581
imp 8582 89
* 1 8579
+ 8584 17
= 8553 8585
imp 8586 89
all 8587
imp 8588 89
imp 8589 89
imp 8583 8590
imp 8591 89
imp 8592 89
imp 8577 8593
imp 8594 89
imp 8595 89
imp 8562 8596
imp 8597 89
imp 8598 89
imp 2077 8599
imp 8600 89
imp 8601 89
all 8602
imp 8603 89
= 562 8548
imp 8605 89
all 8606
imp 8607 89
+ 8554 127
= 8553 8609
imp 8610 89
all 8611
imp 8612 89
imp 8613 89
imp 8608 8614
imp 8615 89
= 169 8564
imp 8617 89
all 8618
imp 8619 89
+ 8569 17
= 8553 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8620 8626
imp 8627 89
= 1374 8579
imp 8629 89
all 8630
imp 8631 89
+ 8584 364
= 8553 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8632 8638
imp 8639 89
imp 8640 89
imp 8628 8641
imp 8642 89
imp 8643 89
imp 8616 8644
imp 8645 89
imp 8646 89
imp 2077 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
imp 8604 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 2017 8658
imp 2073 8659
all 8660
all 8661
imp 8662 89
imp 8546 8663
imp 8664 89
imp 8665 89
imp 2016 8666
imp 8667 89
imp 8495 8668
imp 3134 8669
all 8670
all 8671
all 8672
all 8673
imp 8674 6712
imp 8444 8675
all 8676
all 8677
all 8678
all 8679
* 168 1453
s 8681
= 7 8682
imp 8683 89
all 8684
imp 8685 89
* 1 8682
+ 8687 5
= 2085 8688
imp 8689 89
all 8690
imp 8691 89
imp 8692 89
imp 8686 8693
imp 8694 89
imp 8695 699
imp 3126 8696
all 8697
all 8698
* 1235 2402
s 8700
= 665 8701
imp 8702 89
all 8703
imp 8704 89
* 1 8701
+ 8706 112
= 2880 8707
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 8705 8712
imp 8713 89
* 1252 2402
s 8715
= 169 8716
imp 8717 89
all 8718
imp 8719 89
* 1 8716
+ 8721 17
= 2880 8722
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 8720 8727
imp 8728 89
* 1269 2402
s 8730
= 7 8731
imp 8732 89
all 8733
imp 8734 89
* 1 8731
+ 8736 5
= 2880 8737
imp 8738 89
all 8739
imp 8740 89
imp 8741 89
imp 8735 8742
imp 8743 89
imp 8744 89
imp 8729 8745
imp 8746 89
imp 8747 89
imp 8714 8748
imp 8749 89
= 169 8309
imp 8751 89
all 8752
imp 8753 89
+ 8315 17
= 8314 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8754 8760
imp 8761 89
= 793 8325
imp 8763 89
all 8764
imp 8765 89
+ 8330 51
= 8314 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8766 8772
imp 8773 89
= 665 8340
imp 8775 89
all 8776
imp 8777 89
+ 8345 112
= 8314 8779
imp 8780 89
all 8781
imp 8782 89
imp 8783 89
imp 8778 8784
imp 8785 89
imp 8786 89
imp 8774 8787
imp 8788 89
imp 8789 89
imp 8762 8790
imp 8791 89
imp 8792 89
imp 2021 8793
imp 8794 89
imp 8795 89
all 8796
imp 8797 89
imp 2014 8798
imp 2017 8799
all 8800
* 1751 8553
s 8802
= 2078 8803
imp 8804 89
all 8805
imp 8806 89
v n19
* 1 8803
+ 8809 519
= 8808 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8807 8815
imp 8816 89
* 1768 8553
s 8818
= 665 8819
imp 8820 89
all 8821
imp 8822 89
* 1 8819
+ 8824 112
= 8808 8825
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 8823 8830
imp 8831 89
* 1785 8553
s 8833
= 169 8834
imp 8835 89
all 8836
imp 8837 89
* 1 8834
+ 8839 17
= 8808 8840
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8838 8845
imp 8846 89
imp 8847 89
imp 8832 8848
imp 8849 89
imp 8850 89
imp 8817 8851
imp 8852 89
imp 8853 89
imp 2077 8854
imp 8855 89
imp 8856 89
all 8857
imp 8858 89
= 562 8803
imp 8860 89
all 8861
imp 8862 89
+ 8809 127
= 8808 8864
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 8863 8869
imp 8870 89
= 169 8819
imp 8872 89
all 8873
imp 8874 89
+ 8824 17
= 8808 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8875 8881
imp 8882 89
= 1374 8834
imp 8884 89
all 8885
imp 8886 89
+ 8839 364
= 8808 8888
imp 8889 89
all 8890
imp 8891 89
imp 8892 89
imp 8887 8893
imp 8894 89
imp 8895 89
imp 8883 8896
imp 8897 89
imp 8898 89
imp 8871 8899
imp 8900 89
imp 8901 89
imp 2077 8902
imp 8903 89
imp 8904 89
all 8905
imp 8906 89
imp 8907 89
imp 8859 8908
imp 8909 89
imp 8910 89
all 8911
imp 8912 89
imp 2017 8913
imp 2073 8914
all 8915
all 8916
imp 8917 89
imp 8801 8918
imp 8919 89
imp 8920 89
imp 2016 8921
imp 8922 89
imp 8750 8923
imp 3134 8924
all 8925
all 8926
all 8927
all 8928
imp 8929 3325
imp 8699 8930
all 8931
all 8932
all 8933
all 8934
all 8935
= 2402 1156
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 1153 8941
imp 8942 89
imp 8943 699
imp 3126 8944
all 8945
all 8946
= 2887 2785
imp 8948 89
all 8949
imp 8950 89
imp 8951 89
imp 2783 8952
imp 8953 89
= 2887 2800
imp 8955 89
all 8956
imp 8957 89
imp 8958 89
imp 2798 8959
imp 8960 89
= 2887 2815
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 2813 8966
imp 8967 89
imp 8968 89
imp 8961 8969
imp 8970 89
imp 8971 89
imp 8954 8972
imp 8973 89
= 8553 2833
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 2832 8979
imp 8980 89
= 8553 2845
imp 8982 89
all 8983
imp 8984 89
imp 8985 89
imp 2844 8986
imp 8987 89
= 8553 2857
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 2856 8993
imp 8994 89
imp 8995 89
imp 8988 8996
imp 8997 89
imp 8998 89
imp 8981 8999
imp 9000 89
imp 9001 89
imp 2021 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
imp 2014 9007
imp 2017 9008
all 9009
v n20
= 9011 2889
imp 9012 89
all 9013
imp 9014 89
imp 9015 89
imp 2886 9016
imp 9017 89
= 9011 2904
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 2902 9023
imp 9024 89
= 9011 2919
imp 9026 89
all 9027
imp 9028 89
imp 9029 89
imp 2917 9030
imp 9031 89
imp 9032 89
imp 9025 9033
imp 9034 89
imp 9035 89
imp 9018 9036
imp 9037 89
imp 9038 89
imp 2077 9039
imp 9040 89
imp 9041 89
all 9042
imp 9043 89
= 9011 2943
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
imp 2942 9049
imp 9050 89
= 9011 2955
imp 9052 89
all 9053
imp 9054 89
imp 9055 89
imp 2954 9056
imp 9057 89
= 9011 2967
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
imp 2966 9063
imp 9064 89
imp 9065 89
imp 9058 9066
imp 9067 89
imp 9068 89
imp 9051 9069
imp 9070 89
imp 9071 89
imp 2077 9072
imp 9073 89
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 9044 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 2017 9083
imp 2073 9084
all 9085
all 9086
imp 9087 89
imp 9010 9088
imp 9089 89
imp 9090 89
imp 2016 9091
imp 9092 89
imp 8974 9093
imp 3134 9094
all 9095
all 9096
all 9097
all 9098
imp 9099 3325
imp 8947 9100
all 9101
all 9102
all 9103
all 9104
all 9105
all 9106
spec 3334 127 4882
spec 9107 112 9108
spec 8936 5 9109
spec 8680 1 9110
spec 8440 168 9111
spec 8201 864 9112
spec 8084 0 9113
spec 7946 364 9114
mp 7216 9115 4882
mp 7814 9116 4882
mp 7273 9117 4882
mp 7755 9118 4882
mp 7802 4882 9119
mp 7273 9120 4882
intro 9121
mp 7804 7805 9122
intro 9123
mp 7201 7793 9124
intro 9125
mp 7791 7792 9126
intro 9127
intro 9128
= 0 864
= 216 1091
imp 9131 89
all 9132
imp 9133 89
spec 6912 864 6913
spec 220 512 4882
mp 9134 9135 9136
= 1 1091
refl 864
law 9139
subst 9138 864 0 4882 9140
mp 9130 9137 9141
intro 9142
dne 9143
intro 9144
mp 7655 4882 9145
= 4484 5852
imp 9147 89
all 9148
imp 9149 89
+ 5857 739
= 364 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9150 9156
imp 9157 89
imp 9158 89
imp 5850 9159
imp 9160 89
imp 9161 89
imp 5835 9162
imp 9163 89
imp 9164 89
imp 7876 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
= 690 1
imp 7872 9171
spec 1740 519 4882
spec 9172 1 9173
mp 7656 9174 4882
subst 9170 519 1 9175 4882
intro 9176
intro 9177
gen 9178
mp 7687 4882 9179
gen 6922
mp 7749 9180 9181
intro 9182
mp 7752 9146 9183
intro 9184
mp 7755 9129 9185
intro 9186
= 665 222
imp 9188 89
all 9189
imp 9190 89
s 2704
* 9192 5
s 9193
= 2078 9194
imp 9195 89
all 9196
imp 9197 89
* 1 9194
+ 9199 519
= 17 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9198 9205
imp 9206 89
+ 2704 51
s 9208
* 9209 5
s 9210
= 793 9211
imp 9212 89
all 9213
imp 9214 89
* 1 9211
+ 9216 51
= 17 9217
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 9215 9222
imp 9223 89
+ 2704 792
s 9225
* 9226 5
s 9227
= 1619 9228
imp 9229 89
all 9230
imp 9231 89
* 1 9228
+ 9233 512
= 17 9234
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 9232 9239
imp 9240 89
imp 9241 89
imp 9224 9242
imp 9243 89
imp 9244 89
imp 9207 9245
imp 9246 89
imp 9247 89
imp 9191 9248
imp 9249 89
spec 7650 17 4882
spec 92 168 4882
mp 9191 4882 9252
* 9192 127
s 9254
= 2078 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 519
= 364 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
* 9209 127
s 9269
= 793 9270
imp 9271 89
all 9272
imp 9273 89
* 1 9270
+ 9275 51
= 364 9276
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 9274 9281
imp 9282 89
* 9226 127
s 9284
= 1619 9285
imp 9286 89
all 9287
imp 9288 89
* 1 9285
+ 9290 512
= 364 9291
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 9289 9296
imp 9297 89
imp 9298 89
imp 9283 9299
imp 9300 89
imp 9301 89
imp 9268 9302
imp 9303 89
= 562 561
imp 9305 89
all 9306
imp 9307 89
= 4099 3141
imp 9309 89
all 9310
imp 9311 89
+ 3146 690
= 512 9313
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 9312 9318
imp 9319 89
= 793 3156
imp 9321 89
all 9322
imp 9323 89
+ 3161 51
= 512 9325
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
imp 9324 9330
imp 9331 89
imp 9332 3185
imp 9333 89
imp 9334 89
imp 9320 9335
imp 9336 89
* 1235 17
s 9338
= 4099 9339
imp 9340 89
all 9341
imp 9342 89
* 1 9339
+ 9344 690
= 112 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9343 9350
imp 9351 89
* 1252 17
s 9353
= 793 9354
imp 9355 89
all 9356
imp 9357 89
* 1 9354
+ 9359 51
= 112 9360
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 9358 9365
imp 9366 89
* 1269 17
s 9368
= 7 9369
imp 9370 89
all 9371
imp 9372 89
* 1 9369
+ 9374 5
= 112 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9373 9380
imp 9381 89
imp 9382 89
imp 9367 9383
imp 9384 89
imp 9385 89
imp 9352 9386
imp 9387 89
imp 9337 9388
imp 9308 9389
imp 7818 9390
= 1374 563
imp 9392 89
all 9393
imp 9394 89
* 1204 364
s 9396
* 9397 512
s 9398
= 4484 9399
imp 9400 89
all 9401
imp 9402 89
* 1 9399
+ 9404 739
= 519 9405
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 9403 9410
imp 9411 89
+ 9396 51
s 9413
* 9414 512
s 9415
= 169 9416
imp 9417 89
all 9418
imp 9419 89
* 1 9416
+ 9421 17
= 519 9422
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 9420 9427
imp 9428 89
+ 9396 792
s 9430
* 9431 512
s 9432
= 7 9433
imp 9434 89
all 9435
imp 9436 89
* 1 9433
+ 9438 5
= 519 9439
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
imp 9437 9444
imp 9445 89
imp 9446 89
imp 9429 9447
imp 9448 89
imp 9449 89
imp 9412 9450
imp 9451 89
* 9397 112
s 9453
= 4484 9454
imp 9455 89
all 9456
imp 9457 89
* 1 9454
+ 9459 739
= 127 9460
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 9458 9465
imp 9466 89
* 9414 112
s 9468
= 169 9469
imp 9470 89
all 9471
imp 9472 89
* 1 9469
+ 9474 17
= 127 9475
imp 9476 89
all 9477
imp 9478 89
imp 9479 89
imp 9473 9480
imp 9481 89
* 9431 112
s 9483
= 7 9484
imp 9485 89
all 9486
imp 9487 89
* 1 9484
+ 9489 5
= 127 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9488 9495
imp 9496 89
imp 9497 89
imp 9482 9498
imp 9499 89
imp 9500 89
imp 9467 9501
imp 9502 89
imp 9452 9503
imp 9395 9504
imp 7950 9505
all 9506
= 1619 864
imp 9508 89
all 9509
imp 9510 89
* 1376 519
s 9512
= 665 9513
imp 9514 89
all 9515
imp 9516 89
* 1 9513
+ 9518 112
= 690 9519
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
imp 9517 9524
imp 9525 89
* 1393 519
s 9527
= 169 9528
imp 9529 89
all 9530
imp 9531 89
* 1 9528
+ 9533 17
= 690 9534
imp 9535 89
all 9536
imp 9537 89
imp 9538 89
imp 9532 9539
imp 9540 89
* 1410 519
s 9542
= 7 9543
imp 9544 89
all 9545
imp 9546 89
* 1 9543
+ 9548 5
= 690 9549
imp 9550 89
all 9551
imp 9552 89
imp 9553 89
imp 9547 9554
imp 9555 89
imp 9556 89
imp 9541 9557
imp 9558 89
imp 9559 89
imp 9526 9560
imp 9561 89
* 1376 127
s 9563
= 665 9564
imp 9565 89
all 9566
imp 9567 89
* 1 9564
+ 9569 112
= 364 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9568 9575
imp 9576 89
* 1393 127
s 9578
= 169 9579
imp 9580 89
all 9581
imp 9582 89
* 1 9579
+ 9584 17
= 364 9585
imp 9586 89
all 9587
imp 9588 89
imp 9589 89
imp 9583 9590
imp 9591 89
* 1410 127
s 9593
= 7 9594
imp 9595 89
all 9596
imp 9597 89
* 1 9594
+ 9599 5
= 364 9600
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
imp 9598 9605
imp 9606 89
imp 9607 89
imp 9592 9608
imp 9609 89
imp 9610 89
imp 9577 9611
imp 9612 89
imp 9562 9613
imp 9511 9614
imp 8088 9615
all 9616
all 9617
* 1204 4483
= 169 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 8202
all 9624
all 9625
imp 1290 3190
imp 7809 9627
imp 9626 9628
all 9629
all 9630
all 9631
imp 1462 748
imp 1209 9633
all 9634
all 9635
imp 1534 1341
imp 1233 9637
imp 9636 9638
all 9639
all 9640
all 9641
all 9642
= 1154 741
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 738 9648
imp 9649 89
imp 8695 9650
imp 1209 9651
all 9652
all 9653
imp 3390 5588
imp 1233 9655
imp 9654 9656
all 9657
all 9658
all 9659
all 9660
all 9661
* 168 2085
s 9663
= 7 9664
imp 9665 89
all 9666
imp 9667 89
* 1 9664
+ 9669 5
= 2402 9670
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
imp 9668 9675
imp 9676 89
imp 9677 748
imp 1209 9678
all 9679
all 9680
imp 2828 1341
imp 1233 9682
imp 9681 9683
all 9684
all 9685
all 9686
all 9687
all 9688
all 9689
= 2880 1218
imp 9691 89
all 9692
imp 9693 89
imp 9694 89
imp 1215 9695
imp 9696 89
imp 9697 748
imp 1209 9698
all 9699
all 9700
= 2085 1243
imp 9702 89
all 9703
imp 9704 89
imp 9705 89
imp 1241 9706
imp 9707 89
= 2085 1260
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 1258 9713
imp 9714 89
= 2085 1277
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 1275 9720
imp 9721 89
imp 9722 89
imp 9715 9723
imp 9724 89
imp 9725 89
imp 9708 9726
imp 9727 89
imp 9728 1341
imp 1233 9729
imp 9701 9730
all 9731
all 9732
all 9733
all 9734
all 9735
all 9736
all 9737
spec 1352 127 4882
spec 9738 112 9739
spec 9690 5 9740
spec 9662 1 9741
spec 9643 168 9742
spec 9632 17 9743
spec 9618 512 9744
spec 9507 51 9745
spec 9391 364 9746
mp 7216 9747 4882
mp 9191 9748 9252
mp 9304 9749 4882
mp 9247 9253 9750
intro 9751
mp 9250 9251 9752
intro 9753
mp 7652 9187 9754
intro 9755
mp 7273 4882 4882
intro 9757
intro 9758
mp 7275 4882 9759
intro 9760
dne 9761
mp 7273 9756 9762
intro 9763
mp 7216 4882 4882
intro 9765
intro 9766
mp 7275 4882 9767
intro 9768
dne 9769
mp 7216 9764 9770
intro 9771
mp 7276 9772 4882
mp 7637 4882 9773
intro 9774
gen 9775
mp 7278 4882 9776
intro 9777
dne 9778
mp 7593 4882 9779
intro 9780
gen 9781
mp 7281 7551 9782
intro 9783
dne 9784
intro 9785
mp 3746 4882 4882
intro 9787
intro 9788
mp 3748 4882 9789
intro 9790
dne 9791
mp 3746 9786 9792
intro 9793
mp 3573 4882 4882
intro 9795
intro 9796
mp 3748 4882 9797
intro 9798
dne 9799
mp 3573 9794 9800
intro 9801
mp 3749 9802 4882
mp 7207 4882 9803
intro 9804
gen 9805
mp 3751 4882 9806
intro 9807
dne 9808
mp 7163 4882 9809
intro 9810
gen 9811
mp 3754 4882 9812
intro 9813
dne 9814
mp 7146 4882 9815
intro 9816
gen 9817
mp 3757 4882 9818
intro 9819
dne 9820
intro 9821
gen 9822
gen 9823
mp 3958 4882 9824
= 3806 3590
imp 9826 89
all 9827
imp 9828 89
+ 3595 1091
= 112 9830
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
imp 9829 9835
imp 9836 89
imp 9837 3884
imp 9838 89
imp 9839 89
imp 7177 9840
imp 9841 89
imp 9842 89
imp 3573 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
= 7165 3590
imp 9855 89
all 9856
imp 9857 89
+ 3595 3314
= 112 9859
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
imp 9858 9864
imp 9865 89
imp 9866 4509
imp 9867 89
imp 9868 89
imp 7563 9869
imp 9870 89
imp 9871 89
imp 3573 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
= 7366 3590
imp 9884 89
all 9885
imp 9886 89
+ 3595 4483
= 112 9888
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
imp 9887 9893
imp 9894 89
imp 9895 7190
imp 9896 89
imp 9897 89
imp 7607 9898
imp 9899 89
imp 9900 89
imp 3573 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 4180 7190
imp 9913 89
imp 9914 89
imp 4540 9915
imp 9916 89
imp 9917 89
imp 3573 9918
imp 9919 89
imp 9920 89
all 9921
imp 9922 89
imp 9923 89
all 9924
imp 9925 89
imp 9926 89
all 9927
= 7695 3575
imp 9929 89
all 9930
imp 9931 89
+ 3580 7693
= 112 9933
imp 9934 89
all 9935
imp 9936 89
imp 9937 89
imp 9932 9938
imp 9939 89
= 7595 3590
imp 9941 89
all 9942
imp 9943 89
+ 3595 4527
= 112 9945
imp 9946 89
all 9947
imp 9948 89
imp 9949 89
imp 9944 9950
imp 9951 89
imp 9952 7576
imp 9953 89
imp 9954 89
imp 9940 9955
imp 9956 89
imp 9957 89
imp 3573 9958
imp 9959 89
imp 9960 89
all 9961
imp 9962 89
imp 9963 89
all 9964
imp 9965 89
imp 9966 89
all 9967
imp 9968 89
= 7892 3575
imp 9970 89
all 9971
imp 9972 89
+ 3580 7890
= 112 9974
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
imp 9973 9979
imp 9980 89
= 7695 3590
imp 9982 89
all 9983
imp 9984 89
+ 3595 7693
= 112 9986
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 9985 9991
imp 9992 89
imp 9993 7620
imp 9994 89
imp 9995 89
imp 9981 9996
imp 9997 89
imp 9998 89
imp 3573 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
= 8029 3575
imp 10011 89
all 10012
imp 10013 89
+ 3580 8027
= 112 10015
imp 10016 89
all 10017
imp 10018 89
imp 10019 89
imp 10014 10020
imp 10021 89
= 7892 3590
imp 10023 89
all 10024
imp 10025 89
+ 3595 7890
= 112 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10026 10032
imp 10033 89
= 4528 3605
imp 10035 89
all 10036
imp 10037 89
+ 3610 1154
= 112 10039
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 10038 10044
imp 10045 89
imp 10046 89
imp 10034 10047
imp 10048 89
imp 10049 89
imp 10022 10050
imp 10051 89
imp 10052 89
imp 3573 10053
imp 10054 89
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
+ 7433 17
s 10065
* 10066 112
s 10067
= 7 10068
imp 10069 89
all 10070
imp 10071 89
* 1 10068
+ 10073 5
= 127 10074
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
imp 10072 10079
imp 10080 89
imp 528 10081
imp 7212 10082
all 10083
all 10084
imp 10085 89
imp 7440 10086
imp 10087 89
imp 10088 89
all 10089
imp 10090 89
imp 10091 89
all 10092
imp 9623 7508
all 10094
all 10095
+ 9619 17
s 10097
* 10098 112
s 10099
= 7 10100
imp 10101 89
all 10102
imp 10103 89
* 1 10100
+ 10105 5
= 127 10106
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 10104 10111
imp 10112 89
imp 699 10113
imp 511 10114
all 10115
all 10116
imp 10117 89
imp 10096 10118
imp 10119 89
imp 10120 89
all 10121
imp 10122 89
imp 10123 89
all 10124
imp 10125 89
* 1204 193
imp 1462 264
imp 683 10128
all 10129
all 10130
imp 748 1184
imp 511 10132
all 10133
all 10134
imp 10135 89
imp 10131 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
all 10144
imp 8695 264
imp 683 10146
all 10147
all 10148
= 1154 692
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 689 10154
imp 10155 89
imp 10156 1184
imp 511 10157
all 10158
all 10159
imp 10160 89
imp 10149 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
all 10169
all 10170
imp 9677 264
imp 683 10172
all 10173
all 10174
imp 10175 1189
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
all 10183
all 10184
all 10185
= 2880 1156
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 1153 10191
imp 10192 89
imp 10193 264
imp 683 10194
all 10195
all 10196
imp 10197 1189
imp 10198 89
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
all 10203
imp 10204 89
all 10205
all 10206
all 10207
all 10208
spec 1202 364 4882
spec 10209 127 10210
spec 10186 17 10211
spec 10171 5 10212
spec 10145 7217 10213
spec 10126 10127 10214
s 2402
s 10216
+ 10217 1
= 10218 3575
imp 10219 89
all 10220
imp 10221 89
+ 3580 10216
= 112 10223
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
imp 10222 10228
imp 10229 89
= 8029 3590
imp 10231 89
all 10232
imp 10233 89
+ 3595 8027
= 112 10235
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
imp 10234 10240
imp 10241 89
+ 7693 1
= 10243 3605
imp 10244 89
all 10245
imp 10246 89
+ 3610 1216
= 112 10248
imp 10249 89
all 10250
imp 10251 89
imp 10252 89
imp 10247 10253
imp 10254 89
imp 10255 89
imp 10242 10256
imp 10257 89
imp 10258 89
imp 10230 10259
imp 10260 89
imp 10261 89
imp 3573 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
imp 10267 89
all 10268
imp 10269 89
imp 10270 89
all 10271
imp 10272 89
s 2880
s 10274
+ 10275 1
= 10276 3575
imp 10277 89
all 10278
imp 10279 89
+ 3580 10274
= 112 10281
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
imp 10280 10286
imp 10287 89
= 10218 3590
imp 10289 89
all 10290
imp 10291 89
+ 3595 10216
= 112 10293
imp 10294 89
all 10295
imp 10296 89
imp 10297 89
imp 10292 10298
imp 10299 89
+ 7890 1
= 10301 3605
imp 10302 89
all 10303
imp 10304 89
+ 3610 1453
= 112 10306
imp 10307 89
all 10308
imp 10309 89
imp 10310 89
imp 10305 10311
imp 10312 89
imp 10313 89
imp 10300 10314
imp 10315 89
imp 10316 89
imp 10288 10317
imp 10318 89
imp 10319 89
imp 3573 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
imp 10328 89
all 10329
imp 10330 89
+ 4527 1091
= 562 10332
imp 10333 89
all 10334
imp 10335 89
imp 10336 3916
all 10337
all 10338
all 10339
all 10340
= 7892 1378
imp 10342 89
all 10343
imp 10344 89
+ 1383 7890
= 17 10346
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
imp 10345 10351
imp 10352 89
= 10243 1395
imp 10354 89
all 10355
imp 10356 89
+ 1400 1216
= 17 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10357 10363
imp 10364 89
= 4528 1412
imp 10366 89
all 10367
imp 10368 89
+ 1417 1154
= 17 10370
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
imp 10369 10375
imp 10376 89
imp 10377 89
imp 10365 10378
imp 10379 89
imp 10380 89
imp 10353 10381
imp 10382 89
+ 864 112
* 1204 10384
s 10385
* 10386 5
s 10387
= 10301 10388
imp 10389 89
all 10390
imp 10391 89
* 1 10388
+ 10393 1453
= 17 10394
imp 10395 89
all 10396
imp 10397 89
imp 10398 89
imp 10392 10399
imp 10400 89
+ 10385 51
s 10402
* 10403 5
s 10404
= 4528 10405
imp 10406 89
all 10407
imp 10408 89
* 1 10405
+ 10410 1154
= 17 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10409 10416
imp 10417 89
+ 10385 792
s 10419
* 10420 5
s 10421
= 4484 10422
imp 10423 89
all 10424
imp 10425 89
* 1 10422
+ 10427 739
= 17 10428
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
imp 10426 10433
imp 10434 89
imp 10435 89
imp 10418 10436
imp 10437 89
imp 10438 89
imp 10401 10439
imp 10440 89
* 1204 10332
= 169 10442
imp 10443 89
all 10444
imp 10445 89
imp 2748 264
imp 10446 10447
all 10448
all 10449
+ 3314 563
* 1204 10451
s 10452
* 10453 5
s 10454
= 10218 10455
imp 10456 89
all 10457
imp 10458 89
* 1 10455
+ 10460 10216
= 17 10461
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
imp 10459 10466
imp 10467 89
+ 10452 51
s 10469
* 10470 5
s 10471
= 8029 10472
imp 10473 89
all 10474
imp 10475 89
* 1 10472
+ 10477 8027
= 17 10478
imp 10479 89
all 10480
imp 10481 89
imp 10482 89
imp 10476 10483
imp 10484 89
+ 10452 792
s 10486
* 10487 5
s 10488
= 10243 10489
imp 10490 89
all 10491
imp 10492 89
* 1 10489
+ 10494 1216
= 17 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10493 10500
imp 10501 89
imp 10502 89
imp 10485 10503
imp 10504 89
imp 10505 89
imp 10468 10506
imp 10507 89
imp 10508 89
imp 10450 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
all 10515
+ 7693 3314
* 1204 10517
= 169 10518
imp 10519 89
all 10520
imp 10521 89
imp 10522 7213
all 10523
all 10524
+ 4483 864
* 1204 10526
s 10527
* 10528 5
s 10529
= 10276 10530
imp 10531 89
all 10532
imp 10533 89
* 1 10530
+ 10535 10274
= 17 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 10534 10541
imp 10542 89
+ 10527 51
s 10544
* 10545 5
s 10546
= 10218 10547
imp 10548 89
all 10549
imp 10550 89
* 1 10547
+ 10552 10216
= 17 10553
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
imp 10551 10558
imp 10559 89
+ 10527 792
s 10561
* 10562 5
s 10563
= 665 10564
imp 10565 89
all 10566
imp 10567 89
* 1 10564
+ 10569 112
= 17 10570
imp 10571 89
all 10572
imp 10573 89
imp 10574 89
imp 10568 10575
imp 10576 89
imp 10577 89
imp 10560 10578
imp 10579 89
imp 10580 89
imp 10543 10581
imp 10582 89
imp 10583 89
imp 10525 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
+ 7890 4483
* 1204 10593
= 169 10594
imp 10595 89
all 10596
imp 10597 89
imp 10598 700
all 10599
all 10600
s 2887
s 10602
+ 10603 1
s 10442
* 10605 5
s 10606
= 10604 10607
imp 10608 89
all 10609
imp 10610 89
* 1 10607
+ 10612 10602
= 17 10613
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
imp 10611 10618
imp 10619 89
+ 10442 51
s 10621
* 10622 5
s 10623
= 562 10624
imp 10625 89
all 10626
imp 10627 89
* 1 10624
+ 10629 127
= 17 10630
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 10628 10635
imp 10636 89
+ 10442 792
s 10638
* 10639 5
s 10640
= 665 10641
imp 10642 89
all 10643
imp 10644 89
* 1 10641
+ 10646 112
= 17 10647
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 10645 10652
imp 10653 89
imp 10654 89
imp 10637 10655
imp 10656 89
imp 10657 89
imp 10620 10658
imp 10659 89
imp 10660 89
imp 10601 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
all 10669
+ 8027 4527
* 1204 10671
= 169 10672
imp 10673 89
all 10674
imp 10675 89
imp 10676 7361
all 10677
all 10678
s 10518
* 10680 5
s 10681
= 1374 10682
imp 10683 89
all 10684
imp 10685 89
* 1 10682
+ 10687 364
= 17 10688
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 10686 10693
imp 10694 89
+ 10518 51
s 10696
* 10697 5
s 10698
= 562 10699
imp 10700 89
all 10701
imp 10702 89
* 1 10699
+ 10704 127
= 17 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10703 10710
imp 10711 89
+ 10518 792
s 10713
* 10714 5
s 10715
= 665 10716
imp 10717 89
all 10718
imp 10719 89
* 1 10716
+ 10721 112
= 17 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10720 10727
imp 10728 89
imp 10729 89
imp 10712 10730
imp 10731 89
imp 10732 89
imp 10695 10733
imp 10734 89
imp 10735 89
imp 10679 10736
imp 10737 89
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
all 10742
imp 10743 89
all 10744
all 10745
+ 563 168
= 1216 1156
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
imp 1153 10752
imp 10753 89
imp 10754 264
imp 1370 10755
all 10756
all 10757
imp 10758 1432
imp 10759 89
imp 10760 89
all 10761
imp 10762 89
imp 10763 89
all 10764
imp 10765 89
all 10766
all 10767
all 10768
all 10769
spec 1445 5 4882
spec 10770 1 10771
spec 1443 10747 10772
spec 10746 7693 10773
spec 10670 4527 10774
spec 10592 690 10775
= 10604 3575
imp 10777 89
all 10778
imp 10779 89
+ 3580 10602
= 112 10781
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 10780 10786
imp 10787 89
= 10276 3590
imp 10789 89
all 10790
imp 10791 89
+ 3595 10274
= 112 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10792 10798
imp 10799 89
+ 8027 1
= 10801 3605
imp 10802 89
all 10803
imp 10804 89
+ 3610 2085
= 112 10806
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
imp 10805 10811
imp 10812 89
imp 10813 89
imp 10800 10814
imp 10815 89
imp 10816 89
imp 10788 10817
imp 10818 89
imp 10819 89
imp 3573 10820
imp 10821 89
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
all 10829
imp 10830 89
s 8314
s 10832
+ 10833 1
= 10834 3575
imp 10835 89
all 10836
imp 10837 89
+ 3580 10832
= 112 10839
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 10838 10844
imp 10845 89
= 10604 3590
imp 10847 89
all 10848
imp 10849 89
+ 3595 10602
= 112 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
imp 10850 10856
imp 10857 89
+ 10216 1
= 10859 3605
imp 10860 89
all 10861
imp 10862 89
+ 3610 2402
= 112 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10863 10869
imp 10870 89
imp 10871 89
imp 10858 10872
imp 10873 89
imp 10874 89
imp 10846 10875
imp 10876 89
imp 10877 89
imp 3573 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
all 10887
imp 10888 89
= 7 10526
imp 10890 89
all 10891
imp 10892 89
= 10859 3590
imp 10894 89
all 10895
imp 10896 89
+ 3595 2402
= 112 10898
imp 10899 89
all 10900
imp 10901 89
imp 10902 89
imp 10897 10903
imp 10904 89
imp 10905 10814
imp 10906 89
imp 10907 89
imp 10288 10908
imp 10909 89
imp 10910 89
imp 10893 10911
imp 10912 89
imp 10913 89
all 10914
imp 10915 89
+ 10274 1
= 10917 3575
imp 10918 89
all 10919
imp 10920 89
+ 3580 2880
= 112 10922
imp 10923 89
all 10924
imp 10925 89
imp 10926 89
imp 10921 10927
imp 10928 89
= 10801 3590
imp 10930 89
all 10931
imp 10932 89
+ 3595 2085
= 112 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10933 10939
imp 10940 89
imp 10941 10314
imp 10942 89
imp 10943 89
imp 10929 10944
imp 10945 89
imp 10946 89
imp 10893 10947
imp 10948 89
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 10916 10953
imp 10954 89
= 7 10332
imp 10956 89
all 10957
imp 10958 89
= 10604 5380
imp 10960 89
all 10961
imp 10962 89
+ 5385 10602
= 127 10964
imp 10965 89
all 10966
imp 10967 89
imp 10968 89
imp 10963 10969
imp 10970 89
= 10917 5395
imp 10972 89
all 10973
imp 10974 89
+ 5400 2880
= 127 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
= 169 5410
imp 10984 89
all 10985
imp 10986 89
+ 5415 17
= 127 10988
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
imp 10987 10993
imp 10994 89
imp 10995 89
imp 10983 10996
imp 10997 89
imp 10998 89
imp 10971 10999
imp 11000 89
imp 11001 89
imp 10959 11002
imp 11003 89
imp 11004 89
all 11005
imp 11006 89
+ 10602 1
= 11008 5380
imp 11009 89
all 11010
imp 11011 89
+ 5385 2887
= 127 11013
imp 11014 89
all 11015
imp 11016 89
imp 11017 89
imp 11012 11018
imp 11019 89
= 169 5395
imp 11021 89
all 11022
imp 11023 89
+ 5400 17
= 127 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11024 11030
imp 11031 89
= 10801 5410
imp 11033 89
all 11034
imp 11035 89
+ 5415 2085
= 127 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11036 11042
imp 11043 89
imp 11044 89
imp 11032 11045
imp 11046 89
imp 11047 89
imp 11020 11048
imp 11049 89
imp 11050 89
imp 10959 11051
imp 11052 89
imp 11053 89
all 11054
imp 11055 89
imp 11056 89
imp 11007 11057
imp 11058 89
imp 11059 89
all 11060
imp 11061 89
= 8027 0
= 1154 7891
imp 11063 11064
= 10216 193
imp 5408 11045
imp 11067 89
imp 11068 89
imp 5393 11069
imp 11070 89
imp 11071 89
imp 10959 11072
imp 11073 89
imp 11074 89
all 11075
imp 11076 89
imp 11063 11077
imp 11066 11078
all 11079
= 10274 6
= 7 10593
imp 11082 89
all 11083
imp 11084 89
s 8553
s 11086
+ 11087 1
= 11088 5442
imp 11089 89
all 11090
imp 11091 89
+ 5447 11086
= 512 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11092 11098
imp 11099 89
imp 11100 5489
imp 11101 89
imp 11102 89
imp 11085 11103
imp 11104 89
imp 11105 89
all 11106
imp 11107 89
= 10917 5472
imp 11109 89
all 11110
imp 11111 89
+ 5477 2880
= 512 11113
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 11112 11118
imp 11119 89
imp 11120 89
imp 5521 11121
imp 11122 89
imp 11123 89
imp 5509 11124
imp 11125 89
imp 11126 89
imp 11085 11127
imp 11128 89
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 11108 11133
imp 11134 89
imp 11135 89
all 11136
imp 11137 89
imp 11066 11138
imp 11081 11139
all 11140
all 11141
imp 11142 89
imp 11080 11143
imp 11144 89
imp 11145 89
imp 11065 11146
imp 11147 89
= 127 10781
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
imp 10780 11153
imp 11154 89
= 127 10793
imp 11156 89
all 11157
imp 11158 89
imp 11159 89
imp 10792 11160
imp 11161 89
= 127 10806
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 10805 11167
imp 11168 89
imp 11169 89
imp 11162 11170
imp 11171 89
imp 11172 89
imp 11155 11173
imp 11174 89
imp 11175 89
imp 5712 11176
imp 11177 89
imp 11178 89
all 11179
imp 11180 89
imp 11181 89
all 11182
imp 11183 89
spec 10887 5 4882
spec 11182 1 4882
s 10593
= 562 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 3916
all 11192
all 11193
all 11194
all 11195
imp 11196 10509
imp 11197 89
+ 1091 561
spec 10323 11199 4882
= 562 10593
imp 11201 89
all 11202
imp 11203 89
imp 11204 3105
all 11205
all 11206
all 11207
all 11208
imp 10522 2709
all 11210
all 11211
= 562 10671
imp 11213 89
all 11214
imp 11215 89
imp 11216 2713
all 11217
all 11218
all 11219
all 11220
* 10528 17
s 11222
= 10276 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 10274
= 112 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
* 10545 17
s 11237
= 10218 11238
imp 11239 89
all 11240
imp 11241 89
* 1 11238
+ 11243 10216
= 112 11244
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
imp 11242 11249
imp 11250 89
* 10562 17
s 11252
= 7 11253
imp 11254 89
all 11255
imp 11256 89
* 1 11253
+ 11258 5
= 112 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11257 11264
imp 11265 89
imp 11266 89
imp 11251 11267
imp 11268 89
imp 11269 89
imp 11236 11270
imp 11271 89
= 10216 0
= 1 8028
imp 11273 11274
= 10274 193
= 7 10517
imp 11277 89
all 11278
imp 11279 89
imp 11280 5872
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
imp 11273 11285
imp 11276 11286
all 11287
= 10602 6
= 7 10671
imp 11290 89
all 11291
imp 11292 89
s 8808
s 11294
+ 11295 1
= 11296 5883
imp 11297 89
all 11298
imp 11299 89
+ 5888 11294
= 519 11301
imp 11302 89
all 11303
imp 11304 89
imp 11305 89
imp 11300 11306
imp 11307 89
imp 11308 5930
imp 11309 89
imp 11310 89
imp 11293 11311
imp 11312 89
imp 11313 89
all 11314
imp 11315 89
imp 11293 5981
imp 11317 89
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11316 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
imp 11276 11327
imp 11289 11328
all 11329
all 11330
imp 11331 89
imp 11288 11332
imp 11333 89
imp 11334 89
imp 11275 11335
imp 11336 89
s 10671
= 562 11338
imp 11339 89
all 11340
imp 11341 89
imp 11342 2719
all 11343
all 11344
all 11345
all 11346
imp 11337 11347
imp 11272 11348
imp 11221 11349
imp 11212 11350
imp 699 2748
imp 10598 11352
all 11353
all 11354
+ 10216 7693
= 562 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 3009
all 11361
all 11362
all 11363
all 11364
* 10605 112
s 11366
= 10604 11367
imp 11368 89
all 11369
imp 11370 89
* 1 11367
+ 11372 10602
= 127 11373
imp 11374 89
all 11375
imp 11376 89
imp 11377 89
imp 11371 11378
imp 11379 89
* 10622 112
s 11381
= 169 11382
imp 11383 89
all 11384
imp 11385 89
* 1 11382
+ 11387 17
= 127 11388
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 11386 11393
imp 11394 89
* 10639 112
s 11396
= 7 11397
imp 11398 89
all 11399
imp 11400 89
* 1 11397
+ 11402 5
= 127 11403
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11401 11408
imp 11409 89
imp 11410 89
imp 11395 11411
imp 11412 89
imp 11413 89
imp 11380 11414
imp 11415 89
= 10274 0
imp 11417 2015
= 10602 193
imp 11085 6110
imp 11420 89
imp 11421 89
all 11422
imp 11423 89
imp 2014 11424
imp 11419 11425
all 11426
= 10832 6
= 7 11356
imp 11429 89
all 11430
imp 11431 89
s 9011
s 11433
+ 11434 1
= 11435 1814
imp 11436 89
all 11437
imp 11438 89
+ 1819 11433
= 690 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11439 11445
imp 11446 89
imp 11447 1861
imp 11448 89
imp 11449 89
imp 11432 11450
imp 11451 89
imp 11452 89
all 11453
imp 11454 89
imp 11432 6169
imp 11456 89
imp 11457 89
all 11458
imp 11459 89
imp 11460 89
imp 11455 11461
imp 11462 89
imp 11463 89
all 11464
imp 11465 89
imp 2017 11466
imp 11428 11467
all 11468
all 11469
imp 11470 89
imp 11427 11471
imp 11472 89
imp 11473 89
imp 11418 11474
imp 11475 89
s 11356
= 562 11477
imp 11478 89
all 11479
imp 11480 89
imp 11481 3105
all 11482
all 11483
all 11484
all 11485
imp 11476 11486
imp 11416 11487
imp 11365 11488
imp 11355 11489
all 11490
imp 10676 749
all 11492
all 11493
+ 10274 7890
= 562 11495
imp 11496 89
all 11497
imp 11498 89
imp 11499 3563
all 11500
all 11501
all 11502
all 11503
* 10680 127
s 11505
= 665 11506
imp 11507 89
all 11508
imp 11509 89
* 1 11506
+ 11511 112
= 364 11512
imp 11513 89
all 11514
imp 11515 89
imp 11516 89
imp 11510 11517
imp 11518 89
* 10697 127
s 11520
= 169 11521
imp 11522 89
all 11523
imp 11524 89
* 1 11521
+ 11526 17
= 364 11527
imp 11528 89
all 11529
imp 11530 89
imp 11531 89
imp 11525 11532
imp 11533 89
* 10714 127
s 11535
= 7 11536
imp 11537 89
all 11538
imp 11539 89
* 1 11536
+ 11541 5
= 364 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 11540 11547
imp 11548 89
imp 11549 89
imp 11534 11550
imp 11551 89
imp 11552 89
imp 11519 11553
imp 11554 89
imp 11293 6298
imp 11556 89
imp 11557 89
all 11558
imp 11559 89
imp 2014 11560
imp 2017 11561
all 11562
= 7 11495
imp 11564 89
all 11565
imp 11566 89
imp 11567 6321
imp 11568 89
imp 11569 89
all 11570
imp 11571 89
imp 11567 6357
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 11572 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 2017 11583
imp 2073 11584
all 11585
all 11586
imp 11587 89
imp 11563 11588
imp 11589 89
imp 11590 89
imp 2016 11591
imp 11592 89
s 11495
= 562 11594
imp 11595 89
all 11596
imp 11597 89
imp 11598 2713
all 11599
all 11600
all 11601
all 11602
imp 11593 11603
imp 11555 11604
imp 11504 11605
imp 11494 11606
all 11607
all 11608
imp 1225 6410
imp 3126 11610
all 11611
all 11612
imp 8435 6712
imp 11613 11614
all 11615
all 11616
all 11617
all 11618
imp 1462 699
imp 3126 11620
all 11621
all 11622
imp 8674 3325
imp 11623 11624
all 11625
all 11626
all 11627
all 11628
all 11629
= 2085 1156
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
imp 1153 11635
imp 11636 89
imp 11637 699
imp 3126 11638
all 11639
all 11640
= 2880 2785
imp 11642 89
all 11643
imp 11644 89
imp 11645 89
imp 2783 11646
imp 11647 89
= 2880 2800
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
imp 2798 11653
imp 11654 89
= 2880 2815
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
imp 2813 11660
imp 11661 89
imp 11662 89
imp 11655 11663
imp 11664 89
imp 11665 89
imp 11648 11666
imp 11667 89
= 8314 2833
imp 11669 89
all 11670
imp 11671 89
imp 11672 89
imp 2832 11673
imp 11674 89
= 8314 2845
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 2844 11680
imp 11681 89
= 8314 2857
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 2856 11687
imp 11688 89
imp 11689 89
imp 11682 11690
imp 11691 89
imp 11692 89
imp 11675 11693
imp 11694 89
imp 11695 89
imp 2021 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 2014 11701
imp 2017 11702
all 11703
= 8808 2889
imp 11705 89
all 11706
imp 11707 89
imp 11708 89
imp 2886 11709
imp 11710 89
= 8808 2904
imp 11712 89
all 11713
imp 11714 89
imp 11715 89
imp 2902 11716
imp 11717 89
= 8808 2919
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 2917 11723
imp 11724 89
imp 11725 89
imp 11718 11726
imp 11727 89
imp 11728 89
imp 11711 11729
imp 11730 89
imp 11731 89
imp 2077 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
= 8808 2943
imp 11738 89
all 11739
imp 11740 89
imp 11741 89
imp 2942 11742
imp 11743 89
= 8808 2955
imp 11745 89
all 11746
imp 11747 89
imp 11748 89
imp 2954 11749
imp 11750 89
= 8808 2967
imp 11752 89
all 11753
imp 11754 89
imp 11755 89
imp 2966 11756
imp 11757 89
imp 11758 89
imp 11751 11759
imp 11760 89
imp 11761 89
imp 11744 11762
imp 11763 89
imp 11764 89
imp 2077 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
imp 11770 89
imp 11737 11771
imp 11772 89
imp 11773 89
all 11774
imp 11775 89
imp 2017 11776
imp 2073 11777
all 11778
all 11779
imp 11780 89
imp 11704 11781
imp 11782 89
imp 11783 89
imp 2016 11784
imp 11785 89
imp 11668 11786
imp 3134 11787
all 11788
all 11789
all 11790
all 11791
imp 11792 3325
imp 11641 11793
all 11794
all 11795
all 11796
all 11797
all 11798
all 11799
spec 3334 112 4882
spec 11800 17 11801
spec 11630 5 11802
spec 11619 1 11803
spec 3330 11199 11804
spec 11609 8027 11805
spec 11491 7890 11806
spec 11351 1154 11807
mp 10450 11808 4882
mp 11209 11809 4882
mp 10508 11810 4882
mp 11148 11811 4882
mp 11196 4882 11812
mp 10508 11813 4882
intro 11814
mp 11198 11200 11815
intro 11816
mp 10325 11186 11817
intro 11818
mp 11184 11185 11819
intro 11820
intro 11821
= 0 8027
= 216 10216
imp 11824 89
all 11825
imp 11826 89
spec 6912 8027 6913
spec 220 2085 4882
mp 11827 11828 11829
= 1 10216
refl 8027
law 11832
subst 11831 8027 0 4882 11833
mp 11823 11830 11834
intro 11835
dne 11836
intro 11837
mp 11065 4882 11838
intro 11838
gen 11840
mp 11080 4882 11841
= 1374 5883
imp 11843 89
all 11844
imp 11845 89
+ 5888 364
= 519 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11846 11852
imp 11853 89
= 11008 5913
imp 11855 89
all 11856
imp 11857 89
+ 5918 2887
= 519 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 11858 11864
imp 11865 89
imp 11866 89
imp 5962 11867
imp 11868 89
imp 11869 89
imp 11854 11870
imp 11871 89
imp 11872 89
imp 11293 11873
imp 11874 89
imp 11875 89
all 11876
imp 11877 89
imp 11878 89
imp 11316 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
= 2880 1
imp 11276 11885
spec 1740 2402 4882
spec 11886 1 11887
mp 11066 11888 4882
+ 11086 1
= 11890 5898
imp 11891 89
all 11892
imp 11893 89
+ 5903 8553
= 519 11895
imp 11896 89
all 11897
imp 11898 89
imp 11899 89
imp 11894 11900
imp 11901 89
imp 11902 5927
imp 11903 89
imp 11904 89
imp 11308 11905
imp 11906 89
imp 11907 89
imp 11293 11908
imp 11909 89
imp 11910 89
all 11911
imp 11912 89
= 665 5883
imp 11914 89
all 11915
imp 11916 89
+ 5888 112
= 519 11918
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
imp 11917 11923
imp 11924 89
imp 11925 11870
imp 11926 89
imp 11927 89
imp 11293 11928
imp 11929 89
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 11913 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
= 2887 1
imp 11419 11940
spec 1740 2880 4882
spec 11941 5 11942
mp 11081 11943 4882
subst 11939 2880 5 11944 4882
subst 11884 2402 1 11889 11945
intro 11946
intro 11947
gen 11948
gen 11949
mp 11142 11842 11950
intro 11951
mp 11145 11839 11952
intro 11953
mp 11148 11822 11954
intro 11955
spec 11060 1216 4882
mp 10955 11957 4882
intro 11958
mp 11062 11956 11959
intro 11960
= 4099 10451
imp 11962 89
all 11963
imp 11964 89
s 1366
* 11966 5
s 11967
= 10218 11968
imp 11969 89
all 11970
imp 11971 89
* 1 11968
+ 11973 10216
= 17 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 11972 11979
imp 11980 89
+ 1366 51
s 11982
* 11983 5
s 11984
= 10801 11985
imp 11986 89
all 11987
imp 11988 89
* 1 11985
+ 11990 2085
= 17 11991
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 11989 11996
imp 11997 89
+ 1366 792
s 11999
* 12000 5
s 12001
= 10301 12002
imp 12003 89
all 12004
imp 12005 89
* 1 12002
+ 12007 1453
= 17 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12006 12013
imp 12014 89
imp 12015 89
imp 11998 12016
imp 12017 89
imp 12018 89
imp 11981 12019
imp 12020 89
imp 12021 89
imp 11965 12022
imp 12023 89
spec 10914 519 4882
= 4099 3314
imp 12026 89
all 12027
imp 12028 89
= 4484 4483
imp 12030 89
all 12031
imp 12032 89
= 4484 5
imp 12034 89
all 12035
imp 12036 89
imp 12037 12037
imp 12033 12038
= 4528 17
imp 12040 89
all 12041
imp 12042 89
= 4528 5
imp 12044 89
all 12045
imp 12046 89
imp 108 12047
imp 12043 12048
all 12049
spec 125 1091 4882
spec 12050 1091 12051
spec 12039 11199 12052
spec 92 1091 4882
mp 12029 12053 12054
= 11199 11199
spec 11963 561 4882
refl 11199
law 12058
mp 12056 12057 12059
intro 12060
mp 11965 12055 12061
mp 11965 4882 12062
* 11966 112
s 12064
= 10218 12065
imp 12066 89
all 12067
imp 12068 89
* 1 12065
+ 12070 10216
= 127 12071
imp 12072 89
all 12073
imp 12074 89
imp 12075 89
imp 12069 12076
imp 12077 89
* 11983 112
s 12079
= 10801 12080
imp 12081 89
all 12082
imp 12083 89
* 1 12080
+ 12085 2085
= 127 12086
imp 12087 89
all 12088
imp 12089 89
imp 12090 89
imp 12084 12091
imp 12092 89
* 12000 112
s 12094
= 10301 12095
imp 12096 89
all 12097
imp 12098 89
* 1 12095
+ 12100 1453
= 127 12101
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 12099 12106
imp 12107 89
imp 12108 89
imp 12093 12109
imp 12110 89
imp 12111 89
imp 12078 12112
imp 12113 89
= 4484 10526
imp 12115 89
all 12116
imp 12117 89
* 1204 739
s 12119
* 12120 127
s 12121
= 10276 12122
imp 12123 89
all 12124
imp 12125 89
* 1 12122
+ 12127 10274
= 364 12128
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12126 12133
imp 12134 89
+ 12119 51
s 12136
* 12137 127
s 12138
= 10859 12139
imp 12140 89
all 12141
imp 12142 89
* 1 12139
+ 12144 2402
= 364 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12143 12150
imp 12151 89
+ 12119 792
s 12153
* 12154 127
s 12155
= 7 12156
imp 12157 89
all 12158
imp 12159 89
* 1 12156
+ 12161 5
= 364 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 12160 12167
imp 12168 89
imp 12169 89
imp 12152 12170
imp 12171 89
imp 12172 89
imp 12135 12173
imp 12174 89
* 12120 17
s 12176
= 10276 12177
imp 12178 89
all 12179
imp 12180 89
* 1 12177
+ 12182 10274
= 112 12183
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 12181 12188
imp 12189 89
* 12137 17
s 12191
= 10859 12192
imp 12193 89
all 12194
imp 12195 89
* 1 12192
+ 12197 2402
= 112 12198
imp 12199 89
all 12200
imp 12201 89
imp 12202 89
imp 12196 12203
imp 12204 89
* 12154 17
s 12206
= 7 12207
imp 12208 89
all 12209
imp 12210 89
* 1 12207
+ 12212 5
= 112 12213
imp 12214 89
all 12215
imp 12216 89
imp 12217 89
imp 12211 12218
imp 12219 89
imp 12220 89
imp 12205 12221
imp 12222 89
imp 12223 89
imp 12190 12224
imp 12225 89
imp 12175 12226
imp 12118 12227
imp 11212 12228
= 4528 10332
imp 12230 89
all 12231
imp 12232 89
* 1204 1154
s 12234
* 12235 364
s 12236
= 10604 12237
imp 12238 89
all 12239
imp 12240 89
* 1 12237
+ 12242 10602
= 512 12243
imp 12244 89
all 12245
imp 12246 89
imp 12247 89
imp 12241 12248
imp 12249 89
+ 12234 51
s 12251
* 12252 364
s 12253
= 169 12254
imp 12255 89
all 12256
imp 12257 89
* 1 12254
+ 12259 17
= 512 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12258 12265
imp 12266 89
+ 12234 792
s 12268
* 12269 364
s 12270
= 7 12271
imp 12272 89
all 12273
imp 12274 89
* 1 12271
+ 12276 5
= 512 12277
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 12275 12282
imp 12283 89
imp 12284 89
imp 12267 12285
imp 12286 89
imp 12287 89
imp 12250 12288
imp 12289 89
* 12235 112
s 12291
= 10604 12292
imp 12293 89
all 12294
imp 12295 89
* 1 12292
+ 12297 10602
= 127 12298
imp 12299 89
all 12300
imp 12301 89
imp 12302 89
imp 12296 12303
imp 12304 89
* 12252 112
s 12306
= 169 12307
imp 12308 89
all 12309
imp 12310 89
* 1 12307
+ 12312 17
= 127 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12311 12318
imp 12319 89
* 12269 112
s 12321
= 7 12322
imp 12323 89
all 12324
imp 12325 89
* 1 12322
+ 12327 5
= 127 12328
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
imp 12326 12333
imp 12334 89
imp 12335 89
imp 12320 12336
imp 12337 89
imp 12338 89
imp 12305 12339
imp 12340 89
imp 12290 12341
imp 12233 12342
imp 11355 12343
all 12344
= 10243 10517
imp 12346 89
all 12347
imp 12348 89
* 1204 1216
s 12350
* 12351 512
s 12352
= 665 12353
imp 12354 89
all 12355
imp 12356 89
* 1 12353
+ 12358 112
= 519 12359
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
imp 12357 12364
imp 12365 89
+ 12350 51
s 12367
* 12368 512
s 12369
= 169 12370
imp 12371 89
all 12372
imp 12373 89
* 1 12370
+ 12375 17
= 519 12376
imp 12377 89
all 12378
imp 12379 89
imp 12380 89
imp 12374 12381
imp 12382 89
+ 12350 792
s 12384
* 12385 512
s 12386
= 7 12387
imp 12388 89
all 12389
imp 12390 89
* 1 12387
+ 12392 5
= 519 12393
imp 12394 89
all 12395
imp 12396 89
imp 12397 89
imp 12391 12398
imp 12399 89
imp 12400 89
imp 12383 12401
imp 12402 89
imp 12403 89
imp 12366 12404
imp 12405 89
* 12351 127
s 12407
= 665 12408
imp 12409 89
all 12410
imp 12411 89
* 1 12408
+ 12413 112
= 364 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 12412 12419
imp 12420 89
* 12368 127
s 12422
= 169 12423
imp 12424 89
all 12425
imp 12426 89
* 1 12423
+ 12428 17
= 364 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12427 12434
imp 12435 89
* 12385 127
s 12437
= 7 12438
imp 12439 89
all 12440
imp 12441 89
* 1 12438
+ 12443 5
= 364 12444
imp 12445 89
all 12446
imp 12447 89
imp 12448 89
imp 12442 12449
imp 12450 89
imp 12451 89
imp 12436 12452
imp 12453 89
imp 12454 89
imp 12421 12455
imp 12456 89
imp 12406 12457
imp 12349 12458
imp 11494 12459
all 12460
all 12461
* 1204 11356
= 169 12463
imp 12464 89
all 12465
imp 12466 89
imp 12467 3127
all 12468
all 12469
imp 3070 3190
imp 11204 12471
imp 12470 12472
all 12473
all 12474
all 12475
imp 1462 9650
imp 1209 12477
all 12478
all 12479
imp 1534 5588
imp 1233 12481
imp 12480 12482
all 12483
all 12484
all 12485
all 12486
all 12487
imp 8695 748
imp 1209 12489
all 12490
all 12491
imp 3390 1341
imp 1233 12493
imp 12492 12494
all 12495
all 12496
all 12497
all 12498
all 12499
all 12500
= 2402 1218
imp 12502 89
all 12503
imp 12504 89
imp 12505 89
imp 1215 12506
imp 12507 89
imp 12508 748
imp 1209 12509
all 12510
all 12511
= 1453 1243
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 1241 12517
imp 12518 89
= 1453 1260
imp 12520 89
all 12521
imp 12522 89
imp 12523 89
imp 1258 12524
imp 12525 89
= 1453 1277
imp 12527 89
all 12528
imp 12529 89
imp 12530 89
imp 1275 12531
imp 12532 89
imp 12533 89
imp 12526 12534
imp 12535 89
imp 12536 89
imp 12519 12537
imp 12538 89
imp 12539 1341
imp 1233 12540
imp 12512 12541
all 12542
all 12543
all 12544
all 12545
all 12546
all 12547
all 12548
spec 1352 112 4882
spec 12549 17 12550
spec 12501 5 12551
spec 12488 1 12552
spec 1348 11199 12553
spec 12476 519 12554
spec 12462 8027 12555
spec 12345 1453 12556
spec 12229 1216 12557
mp 10450 12558 4882
mp 11965 12559 12062
mp 12114 12560 4882
mp 12021 12063 12561
intro 12562
mp 12024 12025 12563
intro 12564
mp 10916 4882 12565
+ 3314 364
s 12567
+ 12568 1
= 12569 10451
imp 12570 89
all 12571
imp 12572 89
* 1204 12567
s 12574
* 12575 5
s 12576
= 10859 12577
imp 12578 89
all 12579
imp 12580 89
* 1 12577
+ 12582 2402
= 17 12583
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 12581 12588
imp 12589 89
+ 12574 51
s 12591
* 12592 5
s 12593
= 10301 12594
imp 12595 89
all 12596
imp 12597 89
* 1 12594
+ 12599 1453
= 17 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12598 12605
imp 12606 89
+ 12574 792
s 12608
* 12609 5
s 12610
= 10243 12611
imp 12612 89
all 12613
imp 12614 89
* 1 12611
+ 12616 1216
= 17 12617
imp 12618 89
all 12619
imp 12620 89
imp 12621 89
imp 12615 12622
imp 12623 89
imp 12624 89
imp 12607 12625
imp 12626 89
imp 12627 89
imp 12590 12628
imp 12629 89
imp 12630 89
imp 12573 12631
imp 12632 89
+ 1091 127
spec 10950 12634 4882
+ 4483 512
s 12636
+ 12637 1
= 12638 5
imp 12639 89
all 12640
imp 12641 89
+ 561 1091
+ 563 3314
= 12644 1
+ 127 519
+ 51 12646
+ 51 12647
= 1 10451
= 10451 1
+ 51 519
+ 51 127
+ 12651 12652
+ 51 690
+ 51 364
+ 12654 12655
= 12656 1
+ 519 12652
+ 51 12658
+ 690 12655
+ 51 12660
= 12661 216
= 12660 1
+ 519 127
+ 51 12664
+ 690 364
+ 51 12666
= 12667 216
+ 690 1
+ 1 690
= 12669 12670
spec 15 519 4882
spec 12671 127 12672
refl 12665
law 12674
subst 12668 12664 12646 12673 12675
+ 690 216
+ 51 12669
= 12677 12678
+ 739 8
+ 739 1
+ 5 12681
= 12680 12682
all 12683
spec 34 519 4882
spec 12684 51 12685
spec 12679 127 12686
subst 12663 12665 12647 12676 12687
refl 12659
law 12689
subst 12662 12658 12647 12688 12690
+ 12654 1
= 12692 12678
+ 51 5
+ 12694 1
+ 51 8
= 12695 12696
all 12697
spec 23 51 4882
spec 12698 519 12699
spec 12693 12652 12700
subst 12657 12659 12648 12691 12701
+ 12651 561
+ 12654 563
= 12704 12692
= 563 1
+ 127 51
+ 1 364
= 4786 12708
spec 15 127 4882
spec 12709 51 12710
+ 364 51
= 1 12712
= 12712 1
+ 127 0
s 12715
+ 364 0
s 12717
= 12718 193
add0 127
law 12720
refl 12716
law 12722
subst 12719 12715 127 12721 12723
addS 127 0
law 12725
subst 12714 12716 561 12724 12726
refl 12707
law 12728
subst 12713 12707 561 12727 12729
subst 12706 12707 12652 12711 12730
refl 12703
law 12732
subst 12705 561 12652 12731 12733
+ 1 563
= 10451 12735
= 3314 1
+ 519 51
spec 12671 51 12672
+ 690 51
= 1 12740
= 12740 1
+ 519 0
s 12743
+ 690 0
s 12745
= 12746 193
add0 519
law 12748
refl 12744
law 12750
subst 12747 12743 519 12749 12751
addS 519 0
law 12753
subst 12742 12744 1091 12752 12754
refl 12738
law 12756
subst 12741 12738 1091 12755 12757
subst 12737 12738 12651 12739 12758
subst 12736 1091 12651 12759 12059
subst 12650 12703 12653 12734 12760
subst 12650 12653 12648 12702 12761
subst 12649 11199 12648 12762 12059
+ 12652 12651
+ 12655 12654
= 12765 1
+ 127 12651
+ 51 12767
+ 364 12654
+ 51 12769
= 12770 216
+ 364 216
+ 51 4786
= 12772 12773
+ 512 8
+ 5 4478
= 12775 12776
all 12777
spec 34 127 4882
spec 12778 51 12779
spec 12774 519 12780
refl 12768
law 12782
subst 12771 12767 12647 12781 12783
+ 12655 1
= 12785 12773
spec 12698 127 12699
spec 12786 12651 12787
subst 12766 12768 12648 12784 12788
+ 12652 1091
+ 12655 3314
= 12791 12785
refl 12790
law 12793
subst 12792 1091 12651 12759 12794
+ 1 3314
= 12644 12796
refl 12643
law 12798
subst 12797 561 12652 12731 12799
subst 12645 12790 12764 12795 12800
subst 12645 12764 12648 12789 12801
subst 12645 12648 11199 12763 12802
+ 864 4483
= 7 12804
imp 12805 89
all 12806
imp 12807 89
+ 127 1091
+ 364 3314
= 12810 1
= 1 12567
= 12567 1
+ 12651 127
+ 12654 364
= 12815 1
spec 12693 127 12700
subst 12816 12665 12647 12676 12817
= 12567 12708
refl 12634
law 12820
subst 12819 1091 12651 12759 12821
subst 12813 12814 12647 12818 12822
subst 12812 12634 12647 12823 12821
= 12810 4786
refl 12809
law 12826
subst 12825 1091 12651 12759 12827
subst 12811 12767 12647 12781 12828
subst 12811 12647 12634 12824 12829
+ 512 4483
s 12831
+ 12832 1
+ 864 5
= 12833 12834
imp 12835 89
all 12836
imp 12837 89
imp 12037 12838
imp 9511 12839
= 2078 1091
imp 12841 89
all 12842
imp 12843 89
+ 519 17
s 12845
+ 12846 1
+ 1091 5
= 12847 12848
imp 12849 89
all 12850
imp 12851 89
imp 108 12852
imp 12844 12853
all 12854
= 4099 112
imp 12856 89
all 12857
imp 12858 89
+ 690 17
s 12860
+ 12861 1
= 12862 135
imp 12863 89
all 12864
imp 12865 89
imp 108 12866
imp 12859 12867
all 12868
all 12869
spec 731 127 4882
spec 12870 561 12871
spec 12855 1091 12872
spec 12840 1091 12873
spec 92 561 4882
mp 9395 12874 12875
mp 12029 12876 12054
subst 12808 12809 12634 12830 12877
subst 12642 12643 11199 12803 12878
mp 12573 4882 12879
* 12575 112
s 12881
= 10859 12882
imp 12883 89
all 12884
imp 12885 89
* 1 12882
+ 12887 2402
= 127 12888
imp 12889 89
all 12890
imp 12891 89
imp 12892 89
imp 12886 12893
imp 12894 89
* 12592 112
s 12896
= 10301 12897
imp 12898 89
all 12899
imp 12900 89
* 1 12897
+ 12902 1453
= 127 12903
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 12901 12908
imp 12909 89
* 12609 112
s 12911
= 10243 12912
imp 12913 89
all 12914
imp 12915 89
* 1 12912
+ 12917 1216
= 127 12918
imp 12919 89
all 12920
imp 12921 89
imp 12922 89
imp 12916 12923
imp 12924 89
imp 12925 89
imp 12910 12926
imp 12927 89
imp 12928 89
imp 12895 12929
imp 12930 89
= 12638 10526
imp 12932 89
all 12933
imp 12934 89
* 1204 12636
s 12936
* 12937 127
s 12938
= 10917 12939
imp 12940 89
all 12941
imp 12942 89
* 1 12939
+ 12944 2880
= 364 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12943 12950
imp 12951 89
+ 12936 51
s 12953
* 12954 127
s 12955
= 10801 12956
imp 12957 89
all 12958
imp 12959 89
* 1 12956
+ 12961 2085
= 364 12962
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 12960 12967
imp 12968 89
+ 12936 792
s 12970
* 12971 127
s 12972
= 7 12973
imp 12974 89
all 12975
imp 12976 89
* 1 12973
+ 12978 5
= 364 12979
imp 12980 89
all 12981
imp 12982 89
imp 12983 89
imp 12977 12984
imp 12985 89
imp 12986 89
imp 12969 12987
imp 12988 89
imp 12989 89
imp 12952 12990
imp 12991 89
* 12937 17
s 12993
= 10917 12994
imp 12995 89
all 12996
imp 12997 89
* 1 12994
+ 12999 2880
= 112 13000
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
imp 12998 13005
imp 13006 89
* 12954 17
s 13008
= 10801 13009
imp 13010 89
all 13011
imp 13012 89
* 1 13009
+ 13014 2085
= 112 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 13013 13020
imp 13021 89
* 12971 17
s 13023
= 7 13024
imp 13025 89
all 13026
imp 13027 89
* 1 13024
+ 13029 5
= 112 13030
imp 13031 89
all 13032
imp 13033 89
imp 13034 89
imp 13028 13035
imp 13036 89
imp 13037 89
imp 13022 13038
imp 13039 89
imp 13040 89
imp 13007 13041
imp 13042 89
imp 12992 13043
imp 12935 13044
imp 11212 13045
+ 4527 519
s 13047
+ 13048 1
= 13049 10332
imp 13050 89
all 13051
imp 13052 89
* 1204 13047
s 13054
* 13055 364
s 13056
= 11008 13057
imp 13058 89
all 13059
imp 13060 89
* 1 13057
+ 13062 2887
= 512 13063
imp 13064 89
all 13065
imp 13066 89
imp 13067 89
imp 13061 13068
imp 13069 89
+ 13054 51
s 13071
* 13072 364
s 13073
= 169 13074
imp 13075 89
all 13076
imp 13077 89
* 1 13074
+ 13079 17
= 512 13080
imp 13081 89
all 13082
imp 13083 89
imp 13084 89
imp 13078 13085
imp 13086 89
+ 13054 792
s 13088
* 13089 364
s 13090
= 7 13091
imp 13092 89
all 13093
imp 13094 89
* 1 13091
+ 13096 5
= 512 13097
imp 13098 89
all 13099
imp 13100 89
imp 13101 89
imp 13095 13102
imp 13103 89
imp 13104 89
imp 13087 13105
imp 13106 89
imp 13107 89
imp 13070 13108
imp 13109 89
* 13055 112
s 13111
= 11008 13112
imp 13113 89
all 13114
imp 13115 89
* 1 13112
+ 13117 2887
= 127 13118
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13116 13123
imp 13124 89
* 13072 112
s 13126
= 169 13127
imp 13128 89
all 13129
imp 13130 89
* 1 13127
+ 13132 17
= 127 13133
imp 13134 89
all 13135
imp 13136 89
imp 13137 89
imp 13131 13138
imp 13139 89
* 13089 112
s 13141
= 7 13142
imp 13143 89
all 13144
imp 13145 89
* 1 13142
+ 13147 5
= 127 13148
imp 13149 89
all 13150
imp 13151 89
imp 13152 89
imp 13146 13153
imp 13154 89
imp 13155 89
imp 13140 13156
imp 13157 89
imp 13158 89
imp 13125 13159
imp 13160 89
imp 13110 13161
imp 13053 13162
imp 11355 13163
all 13164
+ 7693 690
s 13166
+ 13167 1
= 13168 10517
imp 13169 89
all 13170
imp 13171 89
* 1204 13166
s 13173
* 13174 512
s 13175
= 665 13176
imp 13177 89
all 13178
imp 13179 89
* 1 13176
+ 13181 112
= 519 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
+ 13173 51
s 13190
* 13191 512
s 13192
= 169 13193
imp 13194 89
all 13195
imp 13196 89
* 1 13193
+ 13198 17
= 519 13199
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 13197 13204
imp 13205 89
+ 13173 792
s 13207
* 13208 512
s 13209
= 7 13210
imp 13211 89
all 13212
imp 13213 89
* 1 13210
+ 13215 5
= 519 13216
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 13214 13221
imp 13222 89
imp 13223 89
imp 13206 13224
imp 13225 89
imp 13226 89
imp 13189 13227
imp 13228 89
* 13174 127
s 13230
= 665 13231
imp 13232 89
all 13233
imp 13234 89
* 1 13231
+ 13236 112
= 364 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13235 13242
imp 13243 89
* 13191 127
s 13245
= 169 13246
imp 13247 89
all 13248
imp 13249 89
* 1 13246
+ 13251 17
= 364 13252
imp 13253 89
all 13254
imp 13255 89
imp 13256 89
imp 13250 13257
imp 13258 89
* 13208 127
s 13260
= 7 13261
imp 13262 89
all 13263
imp 13264 89
* 1 13261
+ 13266 5
= 364 13267
imp 13268 89
all 13269
imp 13270 89
imp 13271 89
imp 13265 13272
imp 13273 89
imp 13274 89
imp 13259 13275
imp 13276 89
imp 13277 89
imp 13244 13278
imp 13279 89
imp 13229 13280
imp 13172 13281
imp 11494 13282
all 13283
all 13284
spec 12476 12634 12554
spec 13285 2085 13286
spec 13165 1216 13287
spec 13046 1154 13288
mp 10450 13289 4882
mp 12573 13290 12879
mp 12931 13291 4882
mp 12630 12880 13292
intro 13293
mp 12633 12635 13294
intro 13295
mp 10952 12566 13296
intro 13297
mp 10955 11961 13298
intro 13299
mp 10508 4882 4882
intro 13301
intro 13302
mp 10510 4882 13303
intro 13304
dne 13305
mp 10508 13300 13306
intro 13307
mp 10450 4882 4882
intro 13309
intro 13310
mp 10510 4882 13311
intro 13312
dne 13313
mp 10450 13308 13314
intro 13315
mp 10511 13316 4882
mp 10889 4882 13317
intro 13318
gen 13319
mp 10513 4882 13320
intro 13321
dne 13322
mp 10831 4882 13323
intro 13324
gen 13325
mp 10516 10776 13326
intro 13327
dne 13328
intro 13329
= 10301 9255
imp 13331 89
all 13332
imp 13333 89
+ 9260 1453
= 364 13335
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 13334 13340
imp 13341 89
= 4528 9270
imp 13343 89
all 13344
imp 13345 89
+ 9275 1154
= 364 13347
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 13346 13352
imp 13353 89
= 4484 9285
imp 13355 89
all 13356
imp 13357 89
+ 9290 739
= 364 13359
imp 13360 89
all 13361
imp 13362 89
imp 13363 89
imp 13358 13364
imp 13365 89
imp 13366 89
imp 13354 13367
imp 13368 89
imp 13369 89
imp 13342 13370
imp 13371 89
* 10098 127
s 13373
= 7 13374
imp 13375 89
all 13376
imp 13377 89
* 1 13374
+ 13379 5
= 364 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13378 13385
imp 13386 89
imp 699 13387
imp 7286 13388
all 13389
all 13390
= 10801 3141
imp 13392 89
all 13393
imp 13394 89
+ 3146 2085
= 512 13396
imp 13397 89
all 13398
imp 13399 89
imp 13400 89
imp 13395 13401
imp 13402 89
= 10243 3156
imp 13404 89
all 13405
imp 13406 89
+ 3161 1216
= 512 13408
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 13407 13413
imp 13414 89
imp 13415 3185
imp 13416 89
imp 13417 89
imp 13403 13418
imp 13419 89
* 1204 12634
s 13421
* 13422 17
s 13423
= 10801 13424
imp 13425 89
all 13426
imp 13427 89
* 1 13424
+ 13429 2085
= 112 13430
imp 13431 89
all 13432
imp 13433 89
imp 13434 89
imp 13428 13435
imp 13436 89
+ 13421 51
s 13438
* 13439 17
s 13440
= 10243 13441
imp 13442 89
all 13443
imp 13444 89
* 1 13441
+ 13446 1216
= 112 13447
imp 13448 89
all 13449
imp 13450 89
imp 13451 89
imp 13445 13452
imp 13453 89
+ 13421 792
s 13455
* 13456 17
s 13457
= 7 13458
imp 13459 89
all 13460
imp 13461 89
* 1 13458
+ 13463 5
= 112 13464
imp 13465 89
all 13466
imp 13467 89
imp 13468 89
imp 13462 13469
imp 13470 89
imp 13471 89
imp 13454 13472
imp 13473 89
imp 13474 89
imp 13437 13475
imp 13476 89
imp 13420 13477
imp 9308 13478
imp 13391 13479
* 1204 4527
+ 13481 17
s 13482
* 13483 364
s 13484
= 7 13485
imp 13486 89
all 13487
imp 13488 89
* 1 13485
+ 13490 5
= 512 13491
imp 13492 89
all 13493
imp 13494 89
imp 13495 89
imp 13489 13496
imp 13497 89
imp 748 13498
imp 7360 13499
all 13500
all 13501
= 10859 9399
imp 13503 89
all 13504
imp 13505 89
+ 9404 2402
= 519 13507
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 13506 13512
imp 13513 89
imp 13514 9450
imp 13515 89
= 169 12897
imp 13517 89
all 13518
imp 13519 89
+ 12902 17
= 127 13521
imp 13522 89
all 13523
imp 13524 89
imp 13525 89
imp 13520 13526
imp 13527 89
= 7 12912
imp 13529 89
all 13530
imp 13531 89
+ 12917 5
= 127 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13532 13538
imp 13539 89
imp 13540 89
imp 13528 13541
imp 13542 89
imp 13543 89
imp 12895 13544
imp 13545 89
imp 13516 13546
imp 9395 13547
imp 13502 13548
all 13549
* 1204 7693
+ 13551 17
s 13552
* 13553 512
s 13554
= 7 13555
imp 13556 89
all 13557
imp 13558 89
* 1 13555
+ 13560 5
= 519 13561
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 13559 13566
imp 13567 89
imp 1163 13568
imp 7437 13569
all 13570
all 13571
= 665 12939
imp 13573 89
all 13574
imp 13575 89
+ 12944 112
= 364 13577
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 13576 13582
imp 13583 89
= 169 12956
imp 13585 89
all 13586
imp 13587 89
+ 12961 17
= 364 13589
imp 13590 89
all 13591
imp 13592 89
imp 13593 89
imp 13588 13594
imp 13595 89
imp 13596 12987
imp 13597 89
imp 13598 89
imp 13584 13599
imp 13600 89
imp 9562 13601
imp 9511 13602
imp 13572 13603
all 13604
all 13605
* 1204 7890
+ 13607 17
s 13608
* 13609 519
s 13610
= 7 13611
imp 13612 89
all 13613
imp 13614 89
* 1 13611
+ 13616 5
= 690 13617
imp 13618 89
all 13619
imp 13620 89
imp 13621 89
imp 13615 13622
imp 13623 89
imp 1225 13624
imp 9623 13625
all 13626
all 13627
+ 4527 127
* 1204 13629
s 13630
* 13631 364
s 13632
= 665 13633
imp 13634 89
all 13635
imp 13636 89
* 1 13633
+ 13638 112
= 512 13639
imp 13640 89
all 13641
imp 13642 89
imp 13643 89
imp 13637 13644
imp 13645 89
+ 13630 51
s 13647
* 13648 364
s 13649
= 169 13650
imp 13651 89
all 13652
imp 13653 89
* 1 13650
+ 13655 17
= 512 13656
imp 13657 89
all 13658
imp 13659 89
imp 13660 89
imp 13654 13661
imp 13662 89
+ 13630 792
s 13664
* 13665 364
s 13666
= 7 13667
imp 13668 89
all 13669
imp 13670 89
* 1 13667
+ 13672 5
= 512 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13671 13678
imp 13679 89
imp 13680 89
imp 13663 13681
imp 13682 89
imp 13683 89
imp 13646 13684
imp 13685 89
imp 1290 13686
imp 7809 13687
imp 13628 13688
all 13689
all 13690
all 13691
* 1204 8027
+ 13693 17
s 13694
* 13695 690
s 13696
= 7 13697
imp 13698 89
all 13699
imp 13700 89
* 1 13697
+ 13702 5
= 739 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13701 13708
imp 13709 89
imp 1462 13710
imp 1209 13711
all 13712
all 13713
+ 7693 127
* 1204 13715
s 13716
* 13717 512
s 13718
= 665 13719
imp 13720 89
all 13721
imp 13722 89
* 1 13719
+ 13724 112
= 519 13725
imp 13726 89
all 13727
imp 13728 89
imp 13729 89
imp 13723 13730
imp 13731 89
+ 13716 51
s 13733
* 13734 512
s 13735
= 169 13736
imp 13737 89
all 13738
imp 13739 89
* 1 13736
+ 13741 17
= 519 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13740 13747
imp 13748 89
+ 13716 792
s 13750
* 13751 512
s 13752
= 7 13753
imp 13754 89
all 13755
imp 13756 89
* 1 13753
+ 13758 5
= 519 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13757 13764
imp 13765 89
imp 13766 89
imp 13749 13767
imp 13768 89
imp 13769 89
imp 13732 13770
imp 13771 89
imp 1534 13772
imp 1233 13773
imp 13714 13774
all 13775
all 13776
all 13777
all 13778
imp 8695 1479
imp 1209 13780
all 13781
all 13782
imp 3390 1592
imp 1233 13784
imp 13783 13785
all 13786
all 13787
all 13788
all 13789
all 13790
= 1216 1472
imp 13792 89
all 13793
imp 13794 89
imp 13795 89
imp 1470 13796
imp 13797 89
imp 9677 13798
imp 1209 13799
all 13800
all 13801
= 739 1545
imp 13803 89
all 13804
imp 13805 89
imp 13806 89
imp 1543 13807
imp 13808 89
= 739 1562
imp 13810 89
all 13811
imp 13812 89
imp 13813 89
imp 1560 13814
imp 13815 89
= 739 1579
imp 13817 89
all 13818
imp 13819 89
imp 13820 89
imp 1577 13821
imp 13822 89
imp 13823 89
imp 13816 13824
imp 13825 89
imp 13826 89
imp 13809 13827
imp 13828 89
imp 2828 13829
imp 1233 13830
imp 13802 13831
all 13832
all 13833
all 13834
all 13835
all 13836
all 13837
* 168 2402
s 13839
= 7 13840
imp 13841 89
all 13842
imp 13843 89
* 1 13840
+ 13845 5
= 2880 13846
imp 13847 89
all 13848
imp 13849 89
imp 13850 89
imp 13844 13851
imp 13852 89
imp 13853 1479
imp 1209 13854
all 13855
all 13856
imp 8256 1592
imp 1233 13858
imp 13857 13859
all 13860
all 13861
all 13862
all 13863
all 13864
all 13865
all 13866
= 2887 1455
imp 13868 89
all 13869
imp 13870 89
imp 13871 89
imp 1452 13872
imp 13873 89
imp 13874 1479
imp 1209 13875
all 13876
all 13877
= 2402 1491
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 1489 13883
imp 13884 89
= 2402 1506
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 1504 13890
imp 13891 89
= 2402 1521
imp 13893 89
all 13894
imp 13895 89
imp 13896 89
imp 1519 13897
imp 13898 89
imp 13899 89
imp 13892 13900
imp 13901 89
imp 13902 89
imp 13885 13903
imp 13904 89
imp 13905 1592
imp 1233 13906
imp 13878 13907
all 13908
all 13909
all 13910
all 13911
all 13912
all 13913
all 13914
all 13915
spec 1604 127 4882
spec 13916 112 13917
spec 13867 5 13918
spec 13838 1 13919
spec 13791 563 13920
spec 13779 168 13921
spec 13692 17 13922
spec 13606 1216 13923
spec 13550 739 13924
spec 13480 690 13925
mp 10085 13926 4882
mp 9191 13927 9252
mp 13372 13928 4882
mp 10441 13330 13929
intro 13930
= 7892 9513
imp 13932 89
all 13933
imp 13934 89
+ 9518 7890
= 690 13936
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
imp 13935 13941
imp 13942 89
= 10243 9528
imp 13944 89
all 13945
imp 13946 89
+ 9533 1216
= 690 13948
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 13947 13953
imp 13954 89
= 4528 9543
imp 13956 89
all 13957
imp 13958 89
+ 9548 1154
= 690 13960
imp 13961 89
all 13962
imp 13963 89
imp 13964 89
imp 13959 13965
imp 13966 89
imp 13967 89
imp 13955 13968
imp 13969 89
imp 13970 89
imp 13943 13971
imp 13972 89
imp 1225 763
imp 9623 13974
all 13975
all 13976
= 8029 1622
imp 13978 89
all 13979
imp 13980 89
+ 1627 8027
= 739 13982
imp 13983 89
all 13984
imp 13985 89
imp 13986 89
imp 13981 13987
imp 13988 89
= 10301 1639
imp 13990 89
all 13991
imp 13992 89
+ 1644 1453
= 739 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13993 13999
imp 14000 89
imp 14001 1712
imp 14002 89
imp 14003 89
imp 13989 14004
imp 14005 89
* 1620 17
s 14007
= 8029 14008
imp 14009 89
all 14010
imp 14011 89
* 1 14008
+ 14013 8027
= 112 14014
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14012 14019
imp 14020 89
* 1637 17
s 14022
= 10301 14023
imp 14024 89
all 14025
imp 14026 89
* 1 14023
+ 14028 1453
= 112 14029
imp 14030 89
all 14031
imp 14032 89
imp 14033 89
imp 14027 14034
imp 14035 89
* 1654 17
s 14037
= 7 14038
imp 14039 89
all 14040
imp 14041 89
* 1 14038
+ 14043 5
= 112 14044
imp 14045 89
all 14046
imp 14047 89
imp 14048 89
imp 14042 14049
imp 14050 89
imp 14051 89
imp 14036 14052
imp 14053 89
imp 14054 89
imp 14021 14055
imp 14056 89
imp 14006 14057
imp 12844 14058
imp 13977 14059
= 169 13481
imp 14061 89
all 14062
imp 14063 89
imp 1462 2748
imp 14064 14065
all 14066
all 14067
* 11966 739
s 14069
= 10218 14070
imp 14071 89
all 14072
imp 14073 89
* 1 14070
+ 14075 10216
= 1154 14076
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14074 14081
imp 14082 89
* 11983 739
s 14084
= 169 14085
imp 14086 89
all 14087
imp 14088 89
* 1 14085
+ 14090 17
= 1154 14091
imp 14092 89
all 14093
imp 14094 89
imp 14095 89
imp 14089 14096
imp 14097 89
* 12000 739
s 14099
= 7 14100
imp 14101 89
all 14102
imp 14103 89
* 1 14100
+ 14105 5
= 1154 14106
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14104 14111
imp 14112 89
imp 14113 89
imp 14098 14114
imp 14115 89
imp 14116 89
imp 14083 14117
imp 14118 89
= 169 12080
imp 14120 89
all 14121
imp 14122 89
+ 12085 17
= 127 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
imp 14123 14129
imp 14130 89
= 7 12095
imp 14132 89
all 14133
imp 14134 89
+ 12100 5
= 127 14136
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 14135 14141
imp 14142 89
imp 14143 89
imp 14131 14144
imp 14145 89
imp 14146 89
imp 12078 14147
imp 14148 89
imp 14119 14149
imp 12029 14150
imp 14068 14151
all 14152
= 169 13551
imp 14154 89
all 14155
imp 14156 89
imp 8695 528
imp 14157 14158
all 14159
all 14160
* 12120 1154
s 14162
= 665 14163
imp 14164 89
all 14165
imp 14166 89
* 1 14163
+ 14168 112
= 1216 14169
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 14167 14174
imp 14175 89
* 12137 1154
s 14177
= 169 14178
imp 14179 89
all 14180
imp 14181 89
* 1 14178
+ 14183 17
= 1216 14184
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 14182 14189
imp 14190 89
* 12154 1154
s 14192
= 7 14193
imp 14194 89
all 14195
imp 14196 89
* 1 14193
+ 14198 5
= 1216 14199
imp 14200 89
all 14201
imp 14202 89
imp 14203 89
imp 14197 14204
imp 14205 89
imp 14206 89
imp 14191 14207
imp 14208 89
imp 14209 89
imp 14176 14210
imp 14211 89
= 665 12122
imp 14213 89
all 14214
imp 14215 89
+ 12127 112
= 364 14217
imp 14218 89
all 14219
imp 14220 89
imp 14221 89
imp 14216 14222
imp 14223 89
= 169 12139
imp 14225 89
all 14226
imp 14227 89
+ 12144 17
= 364 14229
imp 14230 89
all 14231
imp 14232 89
imp 14233 89
imp 14228 14234
imp 14235 89
imp 14236 12170
imp 14237 89
imp 14238 89
imp 14224 14239
imp 14240 89
imp 14212 14241
imp 12033 14242
imp 14161 14243
all 14244
all 14245
= 169 13607
imp 14247 89
all 14248
imp 14249 89
imp 9677 699
imp 14250 14251
all 14252
all 14253
imp 2828 3190
imp 8092 14255
imp 14254 14256
all 14257
all 14258
all 14259
imp 13853 748
imp 1209 14261
all 14262
all 14263
imp 8256 1341
imp 1233 14265
imp 14264 14266
all 14267
all 14268
all 14269
all 14270
* 168 2880
s 14272
= 7 14273
imp 14274 89
all 14275
imp 14276 89
* 1 14273
+ 14278 5
= 2887 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14277 14284
imp 14285 89
imp 14286 9650
imp 1209 14287
all 14288
all 14289
imp 8495 5588
imp 1233 14291
imp 14290 14292
all 14293
all 14294
all 14295
all 14296
all 14297
* 168 2887
s 14299
= 7 14300
imp 14301 89
all 14302
imp 14303 89
* 1 14300
+ 14305 5
= 8314 14306
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14304 14311
imp 14312 89
imp 14313 748
imp 1209 14314
all 14315
all 14316
imp 8750 1341
imp 1233 14318
imp 14317 14319
all 14320
all 14321
all 14322
all 14323
all 14324
all 14325
= 8553 1218
imp 14327 89
all 14328
imp 14329 89
imp 14330 89
imp 1215 14331
imp 14332 89
imp 14333 748
imp 1209 14334
all 14335
all 14336
= 2887 1243
imp 14338 89
all 14339
imp 14340 89
imp 14341 89
imp 1241 14342
imp 14343 89
= 2887 1260
imp 14345 89
all 14346
imp 14347 89
imp 14348 89
imp 1258 14349
imp 14350 89
= 2887 1277
imp 14352 89
all 14353
imp 14354 89
imp 14355 89
imp 1275 14356
imp 14357 89
imp 14358 89
imp 14351 14359
imp 14360 89
imp 14361 89
imp 14344 14362
imp 14363 89
imp 14364 1341
imp 1233 14365
imp 14337 14366
all 14367
all 14368
all 14369
all 14370
all 14371
all 14372
all 14373
spec 1352 519 4882
spec 14374 512 14375
spec 14326 5 14376
spec 14298 1 14377
spec 14271 563 14378
spec 14260 364 14379
spec 14246 7693 14380
spec 14153 1154 14381
spec 14060 739 14382
mp 7440 14383 4882
spec 92 563 4882
mp 9511 14384 14385
mp 13973 14386 4882
mp 10383 13931 14387
intro 14388
imp 2708 13388
all 14390
all 14391
= 562 7693
imp 14393 89
all 14394
imp 14395 89
imp 14396 8430
all 14397
all 14398
all 14399
all 14400
+ 7693 364
= 562 14402
imp 14403 89
all 14404
imp 14405 89
imp 14406 2719
all 14407
all 14408
all 14409
all 14410
imp 3014 14411
imp 14401 14412
imp 14392 14413
imp 13977 14414
imp 2735 14065
all 14416
all 14417
imp 748 2769
imp 2708 14419
all 14420
all 14421
imp 2777 8669
all 14423
all 14424
all 14425
all 14426
imp 1233 3563
all 14428
all 14429
all 14430
all 14431
imp 14432 3110
imp 14427 14433
imp 14422 14434
imp 14418 14435
all 14436
= 519 2741
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 2739 14442
imp 14443 89
imp 8695 14444
imp 2735 14445
all 14446
all 14447
= 519 2762
imp 14449 89
all 14450
imp 14451 89
imp 14452 89
imp 2760 14453
imp 14454 89
imp 1163 14455
imp 2708 14456
all 14457
all 14458
imp 2777 8924
all 14460
all 14461
all 14462
all 14463
imp 1233 3003
all 14465
all 14466
all 14467
all 14468
= 739 3027
imp 14470 89
all 14471
imp 14472 89
imp 14473 89
imp 3025 14474
imp 14475 89
= 739 3042
imp 14477 89
all 14478
imp 14479 89
imp 14480 89
imp 3040 14481
imp 14482 89
= 739 3057
imp 14484 89
all 14485
imp 14486 89
imp 14487 89
imp 3055 14488
imp 14489 89
imp 14490 89
imp 14483 14491
imp 14492 89
imp 14493 89
imp 14476 14494
imp 14495 89
= 1216 2527
imp 14497 89
all 14498
imp 14499 89
imp 14500 89
imp 2526 14501
imp 14502 89
= 1216 2539
imp 14504 89
all 14505
imp 14506 89
imp 14507 89
imp 2538 14508
imp 14509 89
= 1216 2551
imp 14511 89
all 14512
imp 14513 89
imp 14514 89
imp 2550 14515
imp 14516 89
imp 14517 89
imp 14510 14518
imp 14519 89
imp 14520 89
imp 14503 14521
imp 14522 89
imp 14523 89
imp 2021 14524
imp 14525 89
imp 14526 89
all 14527
imp 14528 89
imp 2014 14529
imp 2017 14530
all 14531
= 2085 2583
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 2582 14537
imp 14538 89
= 2085 2595
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 2594 14544
imp 14545 89
= 2085 2607
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 2606 14551
imp 14552 89
imp 14553 89
imp 14546 14554
imp 14555 89
imp 14556 89
imp 14539 14557
imp 14558 89
imp 14559 89
imp 2077 14560
imp 14561 89
imp 14562 89
all 14563
imp 14564 89
= 2085 2631
imp 14566 89
all 14567
imp 14568 89
imp 14569 89
imp 2630 14570
imp 14571 89
= 2085 2643
imp 14573 89
all 14574
imp 14575 89
imp 14576 89
imp 2642 14577
imp 14578 89
= 2085 2655
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 2654 14584
imp 14585 89
imp 14586 89
imp 14579 14587
imp 14588 89
imp 14589 89
imp 14572 14590
imp 14591 89
imp 14592 89
imp 2077 14593
imp 14594 89
imp 14595 89
all 14596
imp 14597 89
imp 14598 89
imp 14565 14599
imp 14600 89
imp 14601 89
all 14602
imp 14603 89
imp 2017 14604
imp 2073 14605
all 14606
all 14607
imp 14608 89
imp 14532 14609
imp 14610 89
imp 14611 89
imp 2016 14612
imp 14613 89
imp 14496 14614
imp 3019 14615
all 14616
all 14617
all 14618
all 14619
imp 14469 14620
imp 14464 14621
imp 14459 14622
imp 14448 14623
all 14624
all 14625
imp 9677 2748
imp 2735 14627
all 14628
all 14629
imp 1225 2769
imp 2708 14631
all 14632
all 14633
* 1235 2880
s 14635
= 665 14636
imp 14637 89
all 14638
imp 14639 89
* 1 14636
+ 14641 112
= 2887 14642
imp 14643 89
all 14644
imp 14645 89
imp 14646 89
imp 14640 14647
imp 14648 89
* 1252 2880
s 14650
= 169 14651
imp 14652 89
all 14653
imp 14654 89
* 1 14651
+ 14656 17
= 2887 14657
imp 14658 89
all 14659
imp 14660 89
imp 14661 89
imp 14655 14662
imp 14663 89
* 1269 2880
s 14665
= 7 14666
imp 14667 89
all 14668
imp 14669 89
* 1 14666
+ 14671 5
= 2887 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14670 14677
imp 14678 89
imp 14679 89
imp 14664 14680
imp 14681 89
imp 14682 89
imp 14649 14683
imp 14684 89
= 169 8548
imp 14686 89
all 14687
imp 14688 89
+ 8554 17
= 8553 14690
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 14689 14695
imp 14696 89
= 793 8564
imp 14698 89
all 14699
imp 14700 89
+ 8569 51
= 8553 14702
imp 14703 89
all 14704
imp 14705 89
imp 14706 89
imp 14701 14707
imp 14708 89
= 665 8579
imp 14710 89
all 14711
imp 14712 89
+ 8584 112
= 8553 14714
imp 14715 89
all 14716
imp 14717 89
imp 14718 89
imp 14713 14719
imp 14720 89
imp 14721 89
imp 14709 14722
imp 14723 89
imp 14724 89
imp 14697 14725
imp 14726 89
imp 14727 89
imp 2021 14728
imp 14729 89
imp 14730 89
all 14731
imp 14732 89
imp 2014 14733
imp 2017 14734
all 14735
* 1751 8808
s 14737
= 2078 14738
imp 14739 89
all 14740
imp 14741 89
* 1 14738
+ 14743 519
= 9011 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14742 14749
imp 14750 89
* 1768 8808
s 14752
= 665 14753
imp 14754 89
all 14755
imp 14756 89
* 1 14753
+ 14758 112
= 9011 14759
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 14757 14764
imp 14765 89
* 1785 8808
s 14767
= 169 14768
imp 14769 89
all 14770
imp 14771 89
* 1 14768
+ 14773 17
= 9011 14774
imp 14775 89
all 14776
imp 14777 89
imp 14778 89
imp 14772 14779
imp 14780 89
imp 14781 89
imp 14766 14782
imp 14783 89
imp 14784 89
imp 14751 14785
imp 14786 89
imp 14787 89
imp 2077 14788
imp 14789 89
imp 14790 89
all 14791
imp 14792 89
= 562 14738
imp 14794 89
all 14795
imp 14796 89
+ 14743 127
= 9011 14798
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 14797 14803
imp 14804 89
= 169 14753
imp 14806 89
all 14807
imp 14808 89
+ 14758 17
= 9011 14810
imp 14811 89
all 14812
imp 14813 89
imp 14814 89
imp 14809 14815
imp 14816 89
= 1374 14768
imp 14818 89
all 14819
imp 14820 89
+ 14773 364
= 9011 14822
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
imp 14821 14827
imp 14828 89
imp 14829 89
imp 14817 14830
imp 14831 89
imp 14832 89
imp 14805 14833
imp 14834 89
imp 14835 89
imp 2077 14836
imp 14837 89
imp 14838 89
all 14839
imp 14840 89
imp 14841 89
imp 14793 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
imp 2017 14847
imp 2073 14848
all 14849
all 14850
imp 14851 89
imp 14736 14852
imp 14853 89
imp 14854 89
imp 2016 14855
imp 14856 89
imp 14685 14857
imp 2777 14858
all 14859
all 14860
all 14861
all 14862
imp 1233 8430
all 14864
all 14865
all 14866
all 14867
imp 14868 3110
imp 14863 14869
imp 14634 14870
imp 14630 14871
all 14872
all 14873
all 14874
imp 13853 2748
imp 2735 14876
all 14877
all 14878
= 1453 692
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 689 14884
imp 14885 89
imp 14886 2769
imp 2708 14887
all 14888
all 14889
* 1235 2887
s 14891
= 665 14892
imp 14893 89
all 14894
imp 14895 89
* 1 14892
+ 14897 112
= 8314 14898
imp 14899 89
all 14900
imp 14901 89
imp 14902 89
imp 14896 14903
imp 14904 89
* 1252 2887
s 14906
= 169 14907
imp 14908 89
all 14909
imp 14910 89
* 1 14907
+ 14912 17
= 8314 14913
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 14911 14918
imp 14919 89
* 1269 2887
s 14921
= 7 14922
imp 14923 89
all 14924
imp 14925 89
* 1 14922
+ 14927 5
= 8314 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14926 14933
imp 14934 89
imp 14935 89
imp 14920 14936
imp 14937 89
imp 14938 89
imp 14905 14939
imp 14940 89
= 169 8803
imp 14942 89
all 14943
imp 14944 89
+ 8809 17
= 8808 14946
imp 14947 89
all 14948
imp 14949 89
imp 14950 89
imp 14945 14951
imp 14952 89
= 793 8819
imp 14954 89
all 14955
imp 14956 89
+ 8824 51
= 8808 14958
imp 14959 89
all 14960
imp 14961 89
imp 14962 89
imp 14957 14963
imp 14964 89
= 665 8834
imp 14966 89
all 14967
imp 14968 89
+ 8839 112
= 8808 14970
imp 14971 89
all 14972
imp 14973 89
imp 14974 89
imp 14969 14975
imp 14976 89
imp 14977 89
imp 14965 14978
imp 14979 89
imp 14980 89
imp 14953 14981
imp 14982 89
imp 14983 89
imp 2021 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
imp 2014 14989
imp 2017 14990
all 14991
* 1751 9011
s 14993
= 2078 14994
imp 14995 89
all 14996
imp 14997 89
v n21
* 1 14994
+ 15000 519
= 14999 15001
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 14998 15006
imp 15007 89
* 1768 9011
s 15009
= 665 15010
imp 15011 89
all 15012
imp 15013 89
* 1 15010
+ 15015 112
= 14999 15016
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 15014 15021
imp 15022 89
* 1785 9011
s 15024
= 169 15025
imp 15026 89
all 15027
imp 15028 89
* 1 15025
+ 15030 17
= 14999 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15029 15036
imp 15037 89
imp 15038 89
imp 15023 15039
imp 15040 89
imp 15041 89
imp 15008 15042
imp 15043 89
imp 15044 89
imp 2077 15045
imp 15046 89
imp 15047 89
all 15048
imp 15049 89
= 562 14994
imp 15051 89
all 15052
imp 15053 89
+ 15000 127
= 14999 15055
imp 15056 89
all 15057
imp 15058 89
imp 15059 89
imp 15054 15060
imp 15061 89
= 169 15010
imp 15063 89
all 15064
imp 15065 89
+ 15015 17
= 14999 15067
imp 15068 89
all 15069
imp 15070 89
imp 15071 89
imp 15066 15072
imp 15073 89
= 1374 15025
imp 15075 89
all 15076
imp 15077 89
+ 15030 364
= 14999 15079
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 15078 15084
imp 15085 89
imp 15086 89
imp 15074 15087
imp 15088 89
imp 15089 89
imp 15062 15090
imp 15091 89
imp 15092 89
imp 2077 15093
imp 15094 89
imp 15095 89
all 15096
imp 15097 89
imp 15098 89
imp 15050 15099
imp 15100 89
imp 15101 89
all 15102
imp 15103 89
imp 2017 15104
imp 2073 15105
all 15106
all 15107
imp 15108 89
imp 14992 15109
imp 15110 89
imp 15111 89
imp 2016 15112
imp 15113 89
imp 14941 15114
imp 2777 15115
all 15116
all 15117
all 15118
all 15119
= 2887 2343
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 2341 15125
imp 15126 89
= 2887 2358
imp 15128 89
all 15129
imp 15130 89
imp 15131 89
imp 2356 15132
imp 15133 89
= 2887 2373
imp 15135 89
all 15136
imp 15137 89
imp 15138 89
imp 2371 15139
imp 15140 89
imp 15141 89
imp 15134 15142
imp 15143 89
imp 15144 89
imp 15127 15145
imp 15146 89
imp 15147 89
imp 2021 15148
imp 15149 89
imp 15150 89
all 15151
imp 15152 89
imp 2014 15153
imp 2017 15154
all 15155
= 8553 2404
imp 15157 89
all 15158
imp 15159 89
imp 15160 89
imp 2401 15161
imp 15162 89
= 8553 2419
imp 15164 89
all 15165
imp 15166 89
imp 15167 89
imp 2417 15168
imp 15169 89
= 8553 2434
imp 15171 89
all 15172
imp 15173 89
imp 15174 89
imp 2432 15175
imp 15176 89
imp 15177 89
imp 15170 15178
imp 15179 89
imp 15180 89
imp 15163 15181
imp 15182 89
imp 15183 89
imp 2077 15184
imp 15185 89
imp 15186 89
all 15187
imp 15188 89
= 8553 2458
imp 15190 89
all 15191
imp 15192 89
imp 15193 89
imp 2457 15194
imp 15195 89
= 8553 2470
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 2469 15201
imp 15202 89
= 8553 2482
imp 15204 89
all 15205
imp 15206 89
imp 15207 89
imp 2481 15208
imp 15209 89
imp 15210 89
imp 15203 15211
imp 15212 89
imp 15213 89
imp 15196 15214
imp 15215 89
imp 15216 89
imp 2077 15217
imp 15218 89
imp 15219 89
all 15220
imp 15221 89
imp 15222 89
imp 15189 15223
imp 15224 89
imp 15225 89
all 15226
imp 15227 89
imp 2017 15228
imp 2073 15229
all 15230
all 15231
imp 15232 89
imp 15156 15233
imp 15234 89
imp 15235 89
imp 2016 15236
imp 15237 89
imp 13905 15238
imp 1233 15239
all 15240
all 15241
all 15242
all 15243
imp 15244 3110
imp 15120 15245
imp 14890 15246
imp 14879 15247
all 15248
all 15249
all 15250
all 15251
imp 14286 2748
imp 2735 15253
all 15254
all 15255
* 1235 8314
s 15257
= 665 15258
imp 15259 89
all 15260
imp 15261 89
* 1 15258
+ 15263 112
= 8553 15264
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15262 15269
imp 15270 89
* 1252 8314
s 15272
= 169 15273
imp 15274 89
all 15275
imp 15276 89
* 1 15273
+ 15278 17
= 8553 15279
imp 15280 89
all 15281
imp 15282 89
imp 15283 89
imp 15277 15284
imp 15285 89
* 1269 8314
s 15287
= 7 15288
imp 15289 89
all 15290
imp 15291 89
* 1 15288
+ 15293 5
= 8553 15294
imp 15295 89
all 15296
imp 15297 89
imp 15298 89
imp 15292 15299
imp 15300 89
imp 15301 89
imp 15286 15302
imp 15303 89
imp 15304 89
imp 15271 15305
imp 15306 89
= 169 14738
imp 15308 89
all 15309
imp 15310 89
+ 14743 17
= 9011 15312
imp 15313 89
all 15314
imp 15315 89
imp 15316 89
imp 15311 15317
imp 15318 89
= 793 14753
imp 15320 89
all 15321
imp 15322 89
+ 14758 51
= 9011 15324
imp 15325 89
all 15326
imp 15327 89
imp 15328 89
imp 15323 15329
imp 15330 89
= 665 14768
imp 15332 89
all 15333
imp 15334 89
+ 14773 112
= 9011 15336
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
imp 15335 15341
imp 15342 89
imp 15343 89
imp 15331 15344
imp 15345 89
imp 15346 89
imp 15319 15347
imp 15348 89
imp 15349 89
imp 2021 15350
imp 15351 89
imp 15352 89
all 15353
imp 15354 89
imp 2014 15355
imp 2017 15356
all 15357
* 1751 14999
s 15359
= 2078 15360
imp 15361 89
all 15362
imp 15363 89
v n22
* 1 15360
+ 15366 519
= 15365 15367
imp 15368 89
all 15369
imp 15370 89
imp 15371 89
imp 15364 15372
imp 15373 89
* 1768 14999
s 15375
= 665 15376
imp 15377 89
all 15378
imp 15379 89
* 1 15376
+ 15381 112
= 15365 15382
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 15380 15387
imp 15388 89
* 1785 14999
s 15390
= 169 15391
imp 15392 89
all 15393
imp 15394 89
* 1 15391
+ 15396 17
= 15365 15397
imp 15398 89
all 15399
imp 15400 89
imp 15401 89
imp 15395 15402
imp 15403 89
imp 15404 89
imp 15389 15405
imp 15406 89
imp 15407 89
imp 15374 15408
imp 15409 89
imp 15410 89
imp 2077 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
= 562 15360
imp 15417 89
all 15418
imp 15419 89
+ 15366 127
= 15365 15421
imp 15422 89
all 15423
imp 15424 89
imp 15425 89
imp 15420 15426
imp 15427 89
= 169 15376
imp 15429 89
all 15430
imp 15431 89
+ 15381 17
= 15365 15433
imp 15434 89
all 15435
imp 15436 89
imp 15437 89
imp 15432 15438
imp 15439 89
= 1374 15391
imp 15441 89
all 15442
imp 15443 89
+ 15396 364
= 15365 15445
imp 15446 89
all 15447
imp 15448 89
imp 15449 89
imp 15444 15450
imp 15451 89
imp 15452 89
imp 15440 15453
imp 15454 89
imp 15455 89
imp 15428 15456
imp 15457 89
imp 15458 89
imp 2077 15459
imp 15460 89
imp 15461 89
all 15462
imp 15463 89
imp 15464 89
imp 15416 15465
imp 15466 89
imp 15467 89
all 15468
imp 15469 89
imp 2017 15470
imp 2073 15471
all 15472
all 15473
imp 15474 89
imp 15358 15475
imp 15476 89
imp 15477 89
imp 2016 15478
imp 15479 89
imp 15307 15480
imp 2777 15481
all 15482
all 15483
all 15484
all 15485
imp 15486 3111
imp 2773 15487
imp 15256 15488
all 15489
all 15490
all 15491
all 15492
all 15493
= 8314 1156
imp 15495 89
all 15496
imp 15497 89
imp 15498 89
imp 1153 15499
imp 15500 89
imp 15501 2748
imp 2735 15502
all 15503
all 15504
= 8808 2785
imp 15506 89
all 15507
imp 15508 89
imp 15509 89
imp 2783 15510
imp 15511 89
= 8808 2800
imp 15513 89
all 15514
imp 15515 89
imp 15516 89
imp 2798 15517
imp 15518 89
= 8808 2815
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
imp 2813 15524
imp 15525 89
imp 15526 89
imp 15519 15527
imp 15528 89
imp 15529 89
imp 15512 15530
imp 15531 89
= 14999 2833
imp 15533 89
all 15534
imp 15535 89
imp 15536 89
imp 2832 15537
imp 15538 89
= 14999 2845
imp 15540 89
all 15541
imp 15542 89
imp 15543 89
imp 2844 15544
imp 15545 89
= 14999 2857
imp 15547 89
all 15548
imp 15549 89
imp 15550 89
imp 2856 15551
imp 15552 89
imp 15553 89
imp 15546 15554
imp 15555 89
imp 15556 89
imp 15539 15557
imp 15558 89
imp 15559 89
imp 2021 15560
imp 15561 89
imp 15562 89
all 15563
imp 15564 89
imp 2014 15565
imp 2017 15566
all 15567
v n23
= 15569 2889
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 2886 15574
imp 15575 89
= 15569 2904
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 2902 15581
imp 15582 89
= 15569 2919
imp 15584 89
all 15585
imp 15586 89
imp 15587 89
imp 2917 15588
imp 15589 89
imp 15590 89
imp 15583 15591
imp 15592 89
imp 15593 89
imp 15576 15594
imp 15595 89
imp 15596 89
imp 2077 15597
imp 15598 89
imp 15599 89
all 15600
imp 15601 89
= 15569 2943
imp 15603 89
all 15604
imp 15605 89
imp 15606 89
imp 2942 15607
imp 15608 89
= 15569 2955
imp 15610 89
all 15611
imp 15612 89
imp 15613 89
imp 2954 15614
imp 15615 89
= 15569 2967
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 2966 15621
imp 15622 89
imp 15623 89
imp 15616 15624
imp 15625 89
imp 15626 89
imp 15609 15627
imp 15628 89
imp 15629 89
imp 2077 15630
imp 15631 89
imp 15632 89
all 15633
imp 15634 89
imp 15635 89
imp 15602 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 2017 15641
imp 2073 15642
all 15643
all 15644
imp 15645 89
imp 15568 15646
imp 15647 89
imp 15648 89
imp 2016 15649
imp 15650 89
imp 15532 15651
imp 2777 15652
all 15653
all 15654
all 15655
all 15656
imp 15657 3111
imp 2773 15658
imp 15505 15659
all 15660
all 15661
all 15662
all 15663
all 15664
all 15665
spec 3121 519 4882
spec 15666 512 15667
spec 15494 127 15668
spec 15252 112 15669
spec 14875 5 15670
spec 14626 1 15671
spec 14437 563 15672
spec 14415 168 15673
mp 7440 15674 4882
mp 10085 15675 4882
mp 8097 15676 4882
mp 7814 15677 4882
mp 10341 14389 15678
intro 15679
mp 10085 4882 4882
intro 15681
intro 15682
mp 10087 4882 15683
intro 15684
dne 15685
mp 10085 15680 15686
intro 15687
mp 7440 4882 4882
intro 15689
intro 15690
mp 10087 4882 15691
intro 15692
dne 15693
mp 7440 15688 15694
intro 15695
mp 10088 15696 4882
mp 10331 4882 15697
intro 15698
gen 15699
mp 10090 4882 15700
intro 15701
dne 15702
mp 10273 4882 15703
intro 15704
gen 15705
mp 10093 10215 15706
intro 15707
dne 15708
intro 15709
mp 9917 4882 4882
intro 15711
intro 15712
mp 9919 4882 15713
intro 15714
dne 15715
mp 9917 15710 15716
intro 15717
mp 9919 4882 9797
intro 15719
dne 15720
mp 3573 15718 15721
intro 15722
mp 9920 15723 4882
mp 10064 4882 15724
intro 15725
gen 15726
mp 9922 4882 15727
intro 15728
dne 15729
mp 10010 4882 15730
intro 15731
gen 15732
mp 9925 4882 15733
intro 15734
dne 15735
mp 9969 4882 15736
intro 15737
gen 15738
mp 9928 4882 15739
intro 15740
dne 15741
intro 15742
mp 3963 4882 4882
intro 15744
intro 15745
mp 3965 4882 15746
intro 15747
dne 15748
mp 3963 15743 15749
intro 15750
mp 3965 4882 9797
intro 15752
dne 15753
mp 3573 15751 15754
intro 15755
mp 3966 15756 4882
mp 9912 4882 15757
intro 15758
gen 15759
mp 3968 4882 15760
intro 15761
dne 15762
mp 9883 4882 15763
intro 15764
gen 15765
mp 3971 4882 15766
intro 15767
dne 15768
mp 9854 4882 15769
intro 15770
gen 15771
mp 3974 4882 15772
intro 15773
dne 15774
intro 15775
intro 15776
gen 15777
gen 15778
gen 15779
gen 15780
mp 4024 4882 15781
= 5 168
= 17 222
= 112 561
imp 5370 15785
= 364 0
= 1619 5852
imp 15788 89
all 15789
imp 15790 89
+ 5857 512
= 364 15792
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 15791 15797
imp 15798 89
imp 15799 89
imp 5850 15800
imp 15801 89
imp 15802 89
imp 5835 15803
imp 15804 89
imp 15805 89
imp 423 15806
imp 15807 89
imp 15808 89
all 15809
imp 15810 89
imp 15787 15811
imp 5373 15812
all 15813
= 512 193
imp 1749 5933
imp 15816 89
imp 15817 89
all 15818
imp 15819 89
= 4099 5913
imp 15821 89
all 15822
imp 15823 89
+ 5918 690
= 519 15825
imp 15826 89
all 15827
imp 15828 89
imp 15829 89
imp 15824 15830
imp 15831 89
imp 15832 89
imp 5962 15833
imp 15834 89
imp 15835 89
imp 5950 15836
imp 15837 89
imp 15838 89
imp 1749 15839
imp 15840 89
imp 15841 89
all 15842
imp 15843 89
imp 15844 89
imp 15820 15845
imp 15846 89
imp 15847 89
all 15848
imp 15849 89
imp 15815 15850
imp 5439 15851
all 15852
all 15853
imp 15854 89
imp 15814 15855
imp 15856 89
imp 15857 89
imp 15786 15858
= 7 6
imp 15860 89
all 15861
imp 15862 89
= 169 168
imp 15864 89
all 15865
imp 15866 89
* 1204 17
s 15868
* 15869 112
s 15870
= 216 15871
imp 15872 89
all 15873
imp 15874 89
* 1 15871
+ 15876 0
= 127 15877
imp 15878 89
all 15879
imp 15880 89
imp 15881 89
imp 15875 15882
imp 15883 89
+ 15868 51
s 15885
* 15886 112
s 15887
= 1619 15888
imp 15889 89
all 15890
imp 15891 89
* 1 15888
+ 15893 512
= 127 15894
imp 15895 89
all 15896
imp 15897 89
imp 15898 89
imp 15892 15899
imp 15900 89
+ 15868 792
s 15902
* 15903 112
s 15904
= 7 15905
imp 15906 89
all 15907
imp 15908 89
* 1 15905
+ 15910 5
= 127 15911
imp 15912 89
all 15913
imp 15914 89
imp 15915 89
imp 15909 15916
imp 15917 89
imp 15918 89
imp 15901 15919
imp 15920 89
imp 15921 89
imp 15884 15922
imp 15923 89
= 1 563
imp 5370 15925
= 512 0
= 7 127
imp 15928 89
all 15929
imp 15930 89
imp 15931 6110
imp 15932 89
imp 15933 89
all 15934
imp 15935 89
imp 15927 15936
imp 5373 15937
all 15938
= 519 193
imp 2021 6133
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
imp 2021 6169
imp 15946 89
imp 15947 89
all 15948
imp 15949 89
imp 15950 89
imp 15945 15951
imp 15952 89
imp 15953 89
all 15954
imp 15955 89
imp 15940 15956
imp 5439 15957
all 15958
all 15959
imp 15960 89
imp 15939 15961
imp 15962 89
imp 15963 89
imp 15926 15964
imp 15965 89
imp 15924 15966
imp 15867 15967
= 216 9255
imp 15969 89
all 15970
imp 15971 89
+ 9260 0
= 364 15973
imp 15974 89
all 15975
imp 15976 89
imp 15977 89
imp 15972 15978
imp 15979 89
= 169 9270
imp 15981 89
all 15982
imp 15983 89
+ 9275 17
= 364 15985
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
imp 15984 15990
imp 15991 89
= 7 9285
imp 15993 89
all 15994
imp 15995 89
+ 9290 5
= 364 15997
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15996 16002
imp 16003 89
imp 16004 89
imp 15992 16005
imp 16006 89
imp 16007 89
imp 15980 16008
imp 16009 89
imp 1749 6298
imp 16011 89
imp 16012 89
all 16013
imp 16014 89
imp 2014 16015
imp 5373 16016
all 16017
= 7 519
imp 16019 89
all 16020
imp 16021 89
= 216 1945
imp 16023 89
all 16024
imp 16025 89
+ 1950 0
= 739 16027
imp 16028 89
all 16029
imp 16030 89
imp 16031 89
imp 16026 16032
imp 16033 89
imp 16034 1992
imp 16035 89
imp 16036 89
imp 16022 16037
imp 16038 89
imp 16039 89
all 16040
imp 16041 89
imp 16022 6357
imp 16043 89
imp 16044 89
all 16045
imp 16046 89
imp 16047 89
imp 16042 16048
imp 16049 89
imp 16050 89
all 16051
imp 16052 89
imp 2017 16053
imp 5439 16054
all 16055
all 16056
imp 16057 89
imp 16018 16058
imp 16059 89
imp 16060 89
imp 6067 16061
imp 16062 89
imp 16010 16063
imp 9191 16064
all 16065
imp 9308 3916
all 16067
all 16068
spec 3572 1 4882
spec 16069 0 16070
spec 16066 127 16071
spec 15968 112 16072
spec 92 193 4882
mp 15863 16073 16074
mp 3660 16075 4882
mp 15786 4882 4882
intro 16077
intro 16078
mp 15859 16076 16079
intro 16080
dne 16081
refl 0
law 16083
mp 5370 16082 16084
intro 16085
mp 3660 4882 4882
intro 16087
intro 16088
mp 3662 4882 16089
intro 16090
dne 16091
mp 3660 16086 16092
intro 16093
mp 3662 4882 9797
intro 16095
dne 16096
mp 3573 16094 16097
intro 16098
mp 3663 16099 4882
mp 15785 4882 16100
intro 16101
gen 16102
mp 3665 4882 16103
intro 16104
dne 16105
mp 15784 4882 16106
intro 16107
gen 16108
mp 3668 4882 16109
intro 16110
dne 16111
mp 15783 4882 16112
intro 16113
gen 16114
mp 3671 4882 16115
intro 16116
dne 16117
intro 16118
gen 16119
gen 16120
mp 3675 4882 16121
imp 3741 3884
imp 16123 89
imp 16124 89
imp 3588 16125
imp 16126 89
imp 16127 89
imp 3573 16128
imp 16129 89
imp 16130 89
all 16131
imp 16132 89
imp 16133 89
all 16134
imp 16135 89
imp 16136 89
all 16137
imp 16138 89
imp 3741 4509
imp 16140 89
imp 16141 89
imp 3859 16142
imp 16143 89
imp 16144 89
imp 3573 16145
imp 16146 89
imp 16147 89
all 16148
imp 16149 89
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
all 16154
imp 16155 89
imp 3573 7647
imp 16157 89
imp 16158 89
all 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
all 16165
imp 16166 89
= 1619 5380
imp 16168 89
all 16169
imp 16170 89
+ 5385 512
= 127 16172
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 16171 16177
imp 16178 89
= 1374 5410
imp 16180 89
all 16181
imp 16182 89
+ 5415 364
= 127 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16183 16189
imp 16190 89
imp 16191 89
imp 5408 16192
imp 16193 89
imp 16194 89
imp 16179 16195
imp 16196 89
imp 16197 89
imp 379 16198
imp 16199 89
imp 16200 89
all 16201
= 561 561
= 563 193
imp 5370 15811
imp 16204 16205
all 16206
= 864 6
= 7366 5883
imp 16209 89
all 16210
imp 16211 89
+ 5888 4483
= 519 16213
imp 16214 89
all 16215
imp 16216 89
imp 16217 89
imp 16212 16218
imp 16219 89
imp 16220 5930
imp 16221 89
imp 16222 89
imp 1749 16223
imp 16224 89
imp 16225 89
all 16226
imp 16227 89
imp 16228 15845
imp 16229 89
imp 16230 89
all 16231
imp 16232 89
imp 5373 16233
imp 16208 16234
all 16235
all 16236
imp 16237 89
imp 16207 16238
= 561 0
= 112 51
imp 16240 16241
imp 16239 89
imp 16243 89
imp 16242 16244
= 3763 15871
imp 16246 89
all 16247
imp 16248 89
+ 15876 864
= 127 16250
imp 16251 89
all 16252
imp 16253 89
imp 16254 89
imp 16249 16255
imp 16256 89
= 216 15888
imp 16258 89
all 16259
imp 16260 89
+ 15893 0
= 127 16262
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 16261 16267
imp 16268 89
imp 16269 15919
imp 16270 89
imp 16271 89
imp 16257 16272
imp 16273 89
= 563 0
imp 16275 860
= 864 193
imp 5370 15936
imp 16277 16278
all 16279
= 1091 6
= 7595 1814
imp 16282 89
all 16283
imp 16284 89
+ 1819 4527
= 690 16286
imp 16287 89
all 16288
imp 16289 89
imp 16290 89
imp 16285 16291
imp 16292 89
imp 16293 1861
imp 16294 89
imp 16295 89
imp 2021 16296
imp 16297 89
imp 16298 89
all 16299
imp 16300 89
imp 16301 15951
imp 16302 89
imp 16303 89
all 16304
imp 16305 89
imp 5373 16306
imp 16281 16307
all 16308
all 16309
imp 16310 89
imp 16280 16311
imp 16312 89
imp 16313 89
imp 16276 16314
imp 16315 89
imp 16274 16316
imp 15867 16317
= 3806 9255
imp 16319 89
all 16320
imp 16321 89
+ 9260 1091
= 364 16323
imp 16324 89
all 16325
imp 16326 89
imp 16327 89
imp 16322 16328
imp 16329 89
imp 16330 16008
imp 16331 89
imp 7653 2015
imp 7656 16016
all 16334
= 7695 1945
imp 16336 89
all 16337
imp 16338 89
+ 1950 7693
= 739 16340
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
imp 16339 16345
imp 16346 89
imp 16347 1992
imp 16348 89
imp 16349 89
imp 16022 16350
imp 16351 89
imp 16352 89
all 16353
imp 16354 89
imp 16355 16048
imp 16356 89
imp 16357 89
all 16358
imp 16359 89
imp 2017 16360
imp 7688 16361
all 16362
all 16363
imp 16364 89
imp 16335 16365
imp 16366 89
imp 16367 89
imp 16333 16368
imp 16369 89
imp 16332 16370
imp 9191 16371
all 16372
spec 16069 561 16070
spec 16373 0 16374
spec 16318 112 16375
mp 15863 16376 16074
mp 3705 16377 4882
mp 16243 4882 4882
intro 16379
intro 16380
mp 16245 16378 16381
intro 16382
dne 16383
mp 16207 4882 4882
intro 16385
intro 16386
mp 16239 16384 16387
intro 16388
dne 16389
spec 16206 127 16390
refl 561
law 16392
mp 16203 16391 16393
mp 5370 16394 16084
imp 3741 7576
imp 16396 89
imp 16397 89
imp 4496 16398
imp 16399 89
imp 16400 89
imp 3573 16401
imp 16402 89
imp 16403 89
all 16404
imp 16405 89
imp 16406 89
all 16407
imp 16408 89
imp 16409 89
all 16410
imp 16411 89
= 7 168
imp 16413 89
all 16414
imp 16415 89
= 562 864
imp 16417 89
all 16418
imp 16419 89
imp 16420 3105
all 16421
all 16422
all 16423
all 16424
* 15869 127
s 16426
= 2078 16427
imp 16428 89
all 16429
imp 16430 89
* 1 16427
+ 16432 519
= 364 16433
imp 16434 89
all 16435
imp 16436 89
imp 16437 89
imp 16431 16438
imp 16439 89
* 15886 127
s 16441
= 793 16442
imp 16443 89
all 16444
imp 16445 89
* 1 16442
+ 16447 51
= 364 16448
imp 16449 89
all 16450
imp 16451 89
imp 16452 89
imp 16446 16453
imp 16454 89
* 15903 127
s 16456
= 7 16457
imp 16458 89
all 16459
imp 16460 89
* 1 16457
+ 16462 5
= 364 16463
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 16461 16468
imp 16469 89
imp 16470 89
imp 16455 16471
imp 16472 89
imp 16473 89
imp 16440 16474
imp 16475 89
imp 4540 3744
imp 16477 89
imp 16478 89
imp 3573 16479
imp 16480 89
imp 16481 89
all 16482
imp 16483 89
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
all 16488
imp 16489 89
imp 16476 16490
imp 586 16491
imp 7814 16492
= 665 561
imp 16494 89
all 16495
imp 16496 89
* 9192 364
s 16498
= 4099 16499
imp 16500 89
all 16501
imp 16502 89
* 1 16499
+ 16504 690
= 512 16505
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 16503 16510
imp 16511 89
* 9209 364
s 16513
= 169 16514
imp 16515 89
all 16516
imp 16517 89
* 1 16514
+ 16519 17
= 512 16520
imp 16521 89
all 16522
imp 16523 89
imp 16524 89
imp 16518 16525
imp 16526 89
* 9226 364
s 16528
= 7 16529
imp 16530 89
all 16531
imp 16532 89
* 1 16529
+ 16534 5
= 512 16535
imp 16536 89
all 16537
imp 16538 89
imp 16539 89
imp 16533 16540
imp 16541 89
imp 16542 89
imp 16527 16543
imp 16544 89
imp 16545 89
imp 16512 16546
imp 16547 89
= 10243 3575
imp 16549 89
all 16550
imp 16551 89
+ 3580 1216
= 112 16553
imp 16554 89
all 16555
imp 16556 89
imp 16557 89
imp 16552 16558
imp 16559 89
imp 16560 3622
imp 16561 89
imp 16562 89
imp 3573 16563
imp 16564 89
imp 16565 89
all 16566
imp 16567 89
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 16548 16574
imp 16497 16575
imp 3323 16576
all 16577
imp 567 3637
imp 7959 16579
all 16580
all 16581
imp 3070 3636
imp 16420 16583
imp 8097 16584
all 16585
all 16586
all 16587
imp 3339 8430
all 16589
all 16590
all 16591
all 16592
imp 1290 3636
imp 1233 16594
imp 16593 16595
all 16596
all 16597
all 16598
all 16599
= 2402 3347
imp 16601 89
all 16602
imp 16603 89
imp 16604 89
imp 3345 16605
imp 16606 89
= 2402 3362
imp 16608 89
all 16609
imp 16610 89
imp 16611 89
imp 3360 16612
imp 16613 89
= 2402 3377
imp 16615 89
all 16616
imp 16617 89
imp 16618 89
imp 3375 16619
imp 16620 89
imp 16621 89
imp 16614 16622
imp 16623 89
imp 16624 89
imp 16607 16625
imp 16626 89
= 2887 3395
imp 16628 89
all 16629
imp 16630 89
imp 16631 89
imp 3394 16632
imp 16633 89
= 2887 3407
imp 16635 89
all 16636
imp 16637 89
imp 16638 89
imp 3406 16639
imp 16640 89
= 2887 3419
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
imp 3418 16646
imp 16647 89
imp 16648 89
imp 16641 16649
imp 16650 89
imp 16651 89
imp 16634 16652
imp 16653 89
imp 16654 89
imp 2021 16655
imp 16656 89
imp 16657 89
all 16658
imp 16659 89
imp 2014 16660
imp 2017 16661
all 16662
= 8553 3449
imp 16664 89
all 16665
imp 16666 89
imp 16667 89
imp 3447 16668
imp 16669 89
= 8553 3464
imp 16671 89
all 16672
imp 16673 89
imp 16674 89
imp 3462 16675
imp 16676 89
= 8553 3479
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 3477 16682
imp 16683 89
imp 16684 89
imp 16677 16685
imp 16686 89
imp 16687 89
imp 16670 16688
imp 16689 89
imp 16690 89
imp 2077 16691
imp 16692 89
imp 16693 89
all 16694
imp 16695 89
= 8553 3503
imp 16697 89
all 16698
imp 16699 89
imp 16700 89
imp 3502 16701
imp 16702 89
= 8553 3515
imp 16704 89
all 16705
imp 16706 89
imp 16707 89
imp 3514 16708
imp 16709 89
= 8553 3527
imp 16711 89
all 16712
imp 16713 89
imp 16714 89
imp 3526 16715
imp 16716 89
imp 16717 89
imp 16710 16718
imp 16719 89
imp 16720 89
imp 16703 16721
imp 16722 89
imp 16723 89
imp 2077 16724
imp 16725 89
imp 16726 89
all 16727
imp 16728 89
imp 16729 89
imp 16696 16730
imp 16731 89
imp 16732 89
all 16733
imp 16734 89
imp 2017 16735
imp 2073 16736
all 16737
all 16738
imp 16739 89
imp 16663 16740
imp 16741 89
imp 16742 89
imp 2016 16743
imp 16744 89
imp 16627 16745
imp 3339 16746
all 16747
all 16748
all 16749
all 16750
= 1154 1298
imp 16752 89
all 16753
imp 16754 89
imp 16755 89
imp 1296 16756
imp 16757 89
= 1154 1313
imp 16759 89
all 16760
imp 16761 89
imp 16762 89
imp 1311 16763
imp 16764 89
= 1154 1328
imp 16766 89
all 16767
imp 16768 89
imp 16769 89
imp 1326 16770
imp 16771 89
imp 16772 89
imp 16765 16773
imp 16774 89
imp 16775 89
imp 16758 16776
imp 16777 89
imp 16778 3636
imp 1233 16779
imp 16751 16780
all 16781
all 16782
all 16783
all 16784
all 16785
spec 3645 112 4882
spec 16786 17 16787
spec 16600 6 16788
spec 16588 1 16789
spec 16582 364 16790
spec 16578 51 16791
spec 16493 127 16792
mp 16425 16793 4882
= 25 168
imp 16795 89
all 16796
imp 16797 89
imp 121 186
imp 756 16799
= 665 5
imp 16801 89
all 16802
imp 16803 89
imp 108 16804
imp 787 16805
all 16806
spec 125 193 4882
spec 16807 5 16808
spec 16800 6 16809
mp 379 16810 4882
spec 102 5 4882
mp 16798 16811 16812
mp 16416 16794 16813
mp 16197 16814 4882
intro 16815
mp 16197 4882 4882
intro 16817
intro 16818
mp 16199 4882 16819
intro 16820
dne 16821
mp 16197 16816 16822
intro 16823
mp 379 4882 4882
intro 16825
intro 16826
mp 16199 4882 16827
intro 16828
dne 16829
mp 379 16824 16830
intro 16831
mp 16200 16832 4882
mp 16412 4882 16833
intro 16834
gen 16835
mp 16202 16395 16836
intro 16837
dne 16838
intro 16839
mp 3705 4882 4882
intro 16841
intro 16842
mp 3707 4882 16843
intro 16844
dne 16845
mp 3705 16840 16846
intro 16847
mp 3707 4882 9797
intro 16849
dne 16850
mp 3573 16848 16851
intro 16852
mp 3708 16853 4882
mp 16167 4882 16854
intro 16855
gen 16856
mp 3710 4882 16857
intro 16858
dne 16859
mp 16156 4882 16860
intro 16861
gen 16862
mp 3713 4882 16863
intro 16864
dne 16865
mp 16139 4882 16866
intro 16867
gen 16868
mp 3716 4882 16869
intro 16870
dne 16871
intro 16872
gen 16873
gen 16874
mp 3761 4882 16875
imp 7177 4140
imp 16877 89
imp 16878 89
imp 3573 16879
imp 16880 89
imp 16881 89
all 16882
imp 16883 89
imp 16884 89
all 16885
imp 16886 89
imp 16887 89
all 16888
imp 16889 89
imp 3871 4509
imp 16891 89
imp 16892 89
imp 4111 16893
imp 16894 89
imp 16895 89
imp 3573 16896
imp 16897 89
imp 16898 89
all 16899
imp 16900 89
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
all 16905
imp 16906 89
imp 16907 89
imp 16890 16908
imp 16909 89
imp 16910 89
all 16911
imp 16912 89
imp 7563 4200
imp 16914 89
imp 16915 89
imp 3573 16916
imp 16917 89
imp 16918 89
all 16919
imp 16920 89
imp 16921 89
all 16922
imp 16923 89
imp 16924 89
all 16925
imp 16926 89
imp 3871 7190
imp 16928 89
imp 16929 89
imp 4496 16930
imp 16931 89
imp 16932 89
imp 3573 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
imp 16938 89
all 16939
imp 16940 89
imp 16941 89
all 16942
imp 16943 89
imp 16944 89
imp 16927 16945
imp 16946 89
imp 16947 89
all 16948
imp 16949 89
= 4484 3590
imp 16951 89
all 16952
imp 16953 89
+ 3595 739
= 112 16955
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
imp 16954 16960
imp 16961 89
imp 16962 3619
imp 16963 89
imp 16964 89
imp 7607 16965
imp 16966 89
imp 16967 89
imp 3573 16968
imp 16969 89
imp 16970 89
all 16971
imp 16972 89
imp 16973 89
all 16974
imp 16975 89
imp 16976 89
all 16977
imp 16978 89
imp 3871 7576
imp 16980 89
imp 16981 89
imp 4540 16982
imp 16983 89
imp 16984 89
imp 3573 16985
imp 16986 89
imp 16987 89
all 16988
imp 16989 89
imp 16990 89
all 16991
imp 16992 89
imp 16993 89
all 16994
imp 16995 89
imp 16996 89
imp 16979 16997
imp 16998 89
imp 16999 89
all 17000
imp 17001 89
= 7165 5822
imp 17003 89
all 17004
imp 17005 89
+ 5827 3314
= 364 17007
imp 17008 89
all 17009
imp 17010 89
imp 17011 89
imp 17006 17012
imp 17013 89
= 2078 5837
imp 17015 89
all 17016
imp 17017 89
+ 5842 519
= 364 17019
imp 17020 89
all 17021
imp 17022 89
imp 17023 89
imp 17018 17024
imp 17025 89
= 169 5852
imp 17027 89
all 17028
imp 17029 89
+ 5857 17
= 364 17031
imp 17032 89
all 17033
imp 17034 89
imp 17035 89
imp 17030 17036
imp 17037 89
imp 17038 89
imp 17026 17039
imp 17040 89
imp 17041 89
imp 17014 17042
imp 17043 89
imp 17044 89
imp 423 17045
imp 17046 89
imp 17047 89
all 17048
imp 17049 89
= 4099 5822
imp 17051 89
all 17052
imp 17053 89
+ 5827 690
= 364 17055
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 17054 17060
imp 17061 89
= 169 5837
imp 17063 89
all 17064
imp 17065 89
+ 5842 17
= 364 17067
imp 17068 89
all 17069
imp 17070 89
imp 17071 89
imp 17066 17072
imp 17073 89
imp 17074 15800
imp 17075 89
imp 17076 89
imp 17062 17077
imp 17078 89
imp 17079 89
imp 423 17080
imp 17081 89
imp 17082 89
all 17083
imp 17084 89
imp 17085 89
imp 17050 17086
imp 17087 89
imp 17088 89
all 17089
= 563 563
= 864 864
= 7366 5442
imp 17093 89
all 17094
imp 17095 89
+ 5447 4483
= 512 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 17096 17102
imp 17103 89
imp 17104 5489
imp 17105 89
imp 17106 89
imp 15931 17107
imp 17108 89
imp 17109 89
all 17110
imp 17111 89
= 4484 5442
imp 17113 89
all 17114
imp 17115 89
+ 5447 739
= 512 17117
imp 17118 89
all 17119
imp 17120 89
imp 17121 89
imp 17116 17122
imp 17123 89
= 2078 5472
imp 17125 89
all 17126
imp 17127 89
+ 5477 519
= 512 17129
imp 17130 89
all 17131
imp 17132 89
imp 17133 89
imp 17128 17134
imp 17135 89
imp 17136 89
imp 5521 17137
imp 17138 89
imp 17139 89
imp 17124 17140
imp 17141 89
imp 17142 89
imp 15931 17143
imp 17144 89
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
imp 17112 17149
imp 17150 89
imp 17151 89
all 17152
imp 17153 89
imp 16204 17154
imp 17092 17155
= 7595 5883
imp 17157 89
all 17158
imp 17159 89
+ 5888 4527
= 519 17161
imp 17162 89
all 17163
imp 17164 89
imp 17165 89
imp 17160 17166
imp 17167 89
imp 17168 5930
imp 17169 89
imp 17170 89
imp 1749 17171
imp 17172 89
imp 17173 89
all 17174
imp 17175 89
imp 17176 15845
imp 17177 89
imp 17178 89
all 17179
imp 17180 89
imp 16277 17181
imp 16281 17182
all 17183
imp 16275 15811
imp 16277 17185
all 17186
all 17184
imp 17188 89
imp 17187 17189
= 112 888
imp 16275 17191
imp 17190 89
imp 17193 89
imp 17192 17194
= 3806 15871
imp 17196 89
all 17197
imp 17198 89
+ 15876 1091
= 127 17200
imp 17201 89
all 17202
imp 17203 89
imp 17204 89
imp 17199 17205
imp 17206 89
= 3763 15888
imp 17208 89
all 17209
imp 17210 89
+ 15893 864
= 127 17212
imp 17213 89
all 17214
imp 17215 89
imp 17216 89
imp 17211 17217
imp 17218 89
imp 17219 15919
imp 17220 89
imp 17221 89
imp 17207 17222
imp 17223 89
= 1 1099
imp 7653 17225
imp 7653 15936
imp 7656 17227
all 17228
= 7695 1814
imp 17230 89
all 17231
imp 17232 89
+ 1819 7693
= 690 17234
imp 17235 89
all 17236
imp 17237 89
imp 17238 89
imp 17233 17239
imp 17240 89
imp 17241 1861
imp 17242 89
imp 17243 89
imp 2021 17244
imp 17245 89
imp 17246 89
all 17247
imp 17248 89
imp 17249 15951
imp 17250 89
imp 17251 89
all 17252
imp 17253 89
imp 7656 17254
imp 7688 17255
all 17256
all 17257
imp 17258 89
imp 17229 17259
imp 17260 89
imp 17261 89
imp 17226 17262
imp 17263 89
imp 17224 17264
imp 15867 17265
= 7165 9255
imp 17267 89
all 17268
imp 17269 89
+ 9260 3314
= 364 17271
imp 17272 89
all 17273
imp 17274 89
imp 17275 89
imp 17270 17276
imp 17277 89
imp 17278 16008
imp 17279 89
imp 7870 2015
imp 7872 16016
all 17282
= 7892 1945
imp 17284 89
all 17285
imp 17286 89
+ 1950 7890
= 739 17288
imp 17289 89
all 17290
imp 17291 89
imp 17292 89
imp 17287 17293
imp 17294 89
imp 17295 1992
imp 17296 89
imp 17297 89
imp 16022 17298
imp 17299 89
imp 17300 89
all 17301
imp 17302 89
imp 17303 16048
imp 17304 89
imp 17305 89
all 17306
imp 17307 89
imp 2017 17308
imp 7885 17309
all 17310
all 17311
imp 17312 89
imp 17283 17313
imp 17314 89
imp 17315 89
imp 17281 17316
imp 17317 89
imp 17280 17318
imp 9191 17319
all 17320
spec 16069 563 16070
spec 17321 561 17322
spec 17266 112 17323
mp 15863 17324 16074
mp 3792 17325 4882
mp 17193 4882 4882
intro 17327
intro 17328
mp 17195 17326 17329
intro 17330
dne 17331
mp 17188 4882 4882
intro 17333
intro 17334
mp 17190 17332 17335
intro 17336
dne 17337
spec 17184 364 17338
spec 17156 127 17339
refl 563
law 17341
mp 17091 17340 17342
mp 16203 17343 16393
= 4528 3590
imp 17345 89
all 17346
imp 17347 89
+ 3595 1154
= 112 17349
imp 17350 89
all 17351
imp 17352 89
imp 17353 89
imp 17348 17354
imp 17355 89
imp 17356 3619
imp 17357 89
imp 17358 89
imp 9940 17359
imp 17360 89
imp 17361 89
imp 3573 17362
imp 17363 89
imp 17364 89
all 17365
imp 17366 89
imp 17367 89
all 17368
imp 17369 89
imp 17370 89
all 17371
imp 17372 89
imp 3871 7620
imp 17374 89
imp 17375 89
imp 16560 17376
imp 17377 89
imp 17378 89
imp 3573 17379
imp 17380 89
imp 17381 89
all 17382
imp 17383 89
imp 17384 89
all 17385
imp 17386 89
imp 17387 89
all 17388
imp 17389 89
imp 17390 89
imp 17373 17391
imp 17392 89
imp 17393 89
all 17394
imp 17395 89
spec 17394 1 4882
imp 17356 3884
imp 17398 89
imp 17399 89
imp 9940 17400
imp 17401 89
imp 17402 89
imp 3573 17403
imp 17404 89
imp 17405 89
all 17406
imp 17407 89
imp 17408 89
all 17409
imp 17410 89
imp 17411 89
all 17412
imp 17413 89
= 169 561
imp 17415 89
all 17416
imp 17417 89
* 15869 364
s 17419
= 7366 17420
imp 17421 89
all 17422
imp 17423 89
* 1 17420
+ 17425 4483
= 512 17426
imp 17427 89
all 17428
imp 17429 89
imp 17430 89
imp 17424 17431
imp 17432 89
* 15886 364
s 17434
= 4099 17435
imp 17436 89
all 17437
imp 17438 89
* 1 17435
+ 17440 690
= 512 17441
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 17439 17446
imp 17447 89
* 15903 364
s 17449
= 7 17450
imp 17451 89
all 17452
imp 17453 89
* 1 17450
+ 17455 5
= 512 17456
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
imp 17454 17461
imp 17462 89
imp 17463 89
imp 17448 17464
imp 17465 89
imp 17466 89
imp 17433 17467
imp 17468 89
= 10243 3590
imp 17470 89
all 17471
imp 17472 89
+ 3595 1216
= 112 17474
imp 17475 89
all 17476
imp 17477 89
imp 17478 89
imp 17473 17479
imp 17480 89
imp 17481 3619
imp 17482 89
imp 17483 89
imp 9981 17484
imp 17485 89
imp 17486 89
imp 3573 17487
imp 17488 89
imp 17489 89
all 17490
imp 17491 89
imp 17492 89
all 17493
imp 17494 89
imp 17495 89
all 17496
imp 17497 89
imp 17469 17498
imp 17418 17499
imp 3323 17500
= 665 563
imp 17502 89
all 17503
imp 17504 89
* 9192 512
s 17506
= 7595 17507
imp 17508 89
all 17509
imp 17510 89
* 1 17507
+ 17512 4527
= 519 17513
imp 17514 89
all 17515
imp 17516 89
imp 17517 89
imp 17511 17518
imp 17519 89
* 9209 512
s 17521
= 169 17522
imp 17523 89
all 17524
imp 17525 89
* 1 17522
+ 17527 17
= 519 17528
imp 17529 89
all 17530
imp 17531 89
imp 17532 89
imp 17526 17533
imp 17534 89
* 9226 512
s 17536
= 7 17537
imp 17538 89
all 17539
imp 17540 89
* 1 17537
+ 17542 5
= 519 17543
imp 17544 89
all 17545
imp 17546 89
imp 17547 89
imp 17541 17548
imp 17549 89
imp 17550 89
imp 17535 17551
imp 17552 89
imp 17553 89
imp 17520 17554
imp 17555 89
imp 10022 3622
imp 17557 89
imp 17558 89
imp 3573 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 17564 89
all 17565
imp 17566 89
imp 17567 89
all 17568
imp 17569 89
imp 17556 17570
imp 17505 17571
imp 7959 17572
all 17573
imp 7809 16594
imp 14401 17575
all 17576
all 17577
all 17578
imp 3339 8669
all 17580
all 17581
all 17582
all 17583
imp 1534 3636
imp 1233 17585
imp 17584 17586
all 17587
all 17588
all 17589
all 17590
= 2880 3347
imp 17592 89
all 17593
imp 17594 89
imp 17595 89
imp 3345 17596
imp 17597 89
= 2880 3362
imp 17599 89
all 17600
imp 17601 89
imp 17602 89
imp 3360 17603
imp 17604 89
= 2880 3377
imp 17606 89
all 17607
imp 17608 89
imp 17609 89
imp 3375 17610
imp 17611 89
imp 17612 89
imp 17605 17613
imp 17614 89
imp 17615 89
imp 17598 17616
imp 17617 89
= 8314 3395
imp 17619 89
all 17620
imp 17621 89
imp 17622 89
imp 3394 17623
imp 17624 89
= 8314 3407
imp 17626 89
all 17627
imp 17628 89
imp 17629 89
imp 3406 17630
imp 17631 89
= 8314 3419
imp 17633 89
all 17634
imp 17635 89
imp 17636 89
imp 3418 17637
imp 17638 89
imp 17639 89
imp 17632 17640
imp 17641 89
imp 17642 89
imp 17625 17643
imp 17644 89
imp 17645 89
imp 2021 17646
imp 17647 89
imp 17648 89
all 17649
imp 17650 89
imp 2014 17651
imp 2017 17652
all 17653
= 8808 3449
imp 17655 89
all 17656
imp 17657 89
imp 17658 89
imp 3447 17659
imp 17660 89
= 8808 3464
imp 17662 89
all 17663
imp 17664 89
imp 17665 89
imp 3462 17666
imp 17667 89
= 8808 3479
imp 17669 89
all 17670
imp 17671 89
imp 17672 89
imp 3477 17673
imp 17674 89
imp 17675 89
imp 17668 17676
imp 17677 89
imp 17678 89
imp 17661 17679
imp 17680 89
imp 17681 89
imp 2077 17682
imp 17683 89
imp 17684 89
all 17685
imp 17686 89
= 8808 3503
imp 17688 89
all 17689
imp 17690 89
imp 17691 89
imp 3502 17692
imp 17693 89
= 8808 3515
imp 17695 89
all 17696
imp 17697 89
imp 17698 89
imp 3514 17699
imp 17700 89
= 8808 3527
imp 17702 89
all 17703
imp 17704 89
imp 17705 89
imp 3526 17706
imp 17707 89
imp 17708 89
imp 17701 17709
imp 17710 89
imp 17711 89
imp 17694 17712
imp 17713 89
imp 17714 89
imp 2077 17715
imp 17716 89
imp 17717 89
all 17718
imp 17719 89
imp 17720 89
imp 17687 17721
imp 17722 89
imp 17723 89
all 17724
imp 17725 89
imp 2017 17726
imp 2073 17727
all 17728
all 17729
imp 17730 89
imp 17654 17731
imp 17732 89
imp 17733 89
imp 2016 17734
imp 17735 89
imp 17618 17736
imp 3339 17737
all 17738
all 17739
all 17740
all 17741
= 1216 1298
imp 17743 89
all 17744
imp 17745 89
imp 17746 89
imp 1296 17747
imp 17748 89
= 1216 1313
imp 17750 89
all 17751
imp 17752 89
imp 17753 89
imp 1311 17754
imp 17755 89
= 1216 1328
imp 17757 89
all 17758
imp 17759 89
imp 17760 89
imp 1326 17761
imp 17762 89
imp 17763 89
imp 17756 17764
imp 17765 89
imp 17766 89
imp 17749 17767
imp 17768 89
imp 17769 3636
imp 1233 17770
imp 17742 17771
all 17772
all 17773
all 17774
all 17775
all 17776
spec 3645 127 4882
spec 17777 112 17778
spec 17591 168 17779
spec 17579 1 17780
spec 16587 1091 17781
spec 17574 512 17782
spec 17501 5 17783
mp 7814 17784 4882
= 113 222
imp 17786 89
all 17787
imp 17788 89
= 169 127
imp 17790 89
all 17791
imp 17792 89
imp 635 186
imp 17793 17794
spec 16807 17 16808
spec 17795 168 17796
mp 423 17797 4882
spec 102 17 4882
mp 17789 17798 17799
mp 226 17785 17800
mp 17044 17801 4882
intro 17802
mp 17044 4882 4882
intro 17804
intro 17805
mp 17046 4882 17806
intro 17807
dne 17808
mp 17044 17803 17809
intro 17810
mp 423 4882 4882
intro 17812
intro 17813
mp 17046 4882 17814
intro 17815
dne 17816
mp 423 17811 17817
intro 17818
mp 17047 17819 4882
mp 17414 4882 17820
intro 17821
gen 17822
mp 17049 4882 17823
intro 17824
dne 17825
mp 16979 4882 17826
imp 3603 7620
imp 17828 89
imp 17829 89
imp 16560 17830
imp 17831 89
imp 17832 89
imp 3573 17833
imp 17834 89
imp 17835 89
all 17836
imp 17837 89
imp 17838 89
all 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
= 4484 17420
imp 17845 89
all 17846
imp 17847 89
+ 17425 739
= 512 17849
imp 17850 89
all 17851
imp 17852 89
imp 17853 89
imp 17848 17854
imp 17855 89
= 665 17435
imp 17857 89
all 17858
imp 17859 89
+ 17440 112
= 512 17861
imp 17862 89
all 17863
imp 17864 89
imp 17865 89
imp 17860 17866
imp 17867 89
imp 17868 17464
imp 17869 89
imp 17870 89
imp 17856 17871
imp 17872 89
= 10301 3575
imp 17874 89
all 17875
imp 17876 89
+ 3580 1453
= 112 17878
imp 17879 89
all 17880
imp 17881 89
imp 17882 89
imp 17877 17883
imp 17884 89
imp 17885 3833
imp 17886 89
imp 17887 89
imp 3573 17888
imp 17889 89
imp 17890 89
all 17891
imp 17892 89
imp 17893 89
all 17894
imp 17895 89
imp 17896 89
all 17897
imp 17898 89
imp 17873 17899
imp 17418 17900
imp 3323 17901
= 4528 17507
imp 17903 89
all 17904
imp 17905 89
+ 17512 1154
= 519 17907
imp 17908 89
all 17909
imp 17910 89
imp 17911 89
imp 17906 17912
imp 17913 89
imp 17914 17554
imp 17915 89
= 10801 3575
imp 17917 89
all 17918
imp 17919 89
+ 3580 2085
= 112 17921
imp 17922 89
all 17923
imp 17924 89
imp 17925 89
imp 17920 17926
imp 17927 89
imp 17928 3622
imp 17929 89
imp 17930 89
imp 3573 17931
imp 17932 89
imp 17933 89
all 17934
imp 17935 89
imp 17936 89
all 17937
imp 17938 89
imp 17939 89
all 17940
imp 17941 89
imp 17916 17942
imp 17505 17943
imp 7959 17944
all 17945
spec 16587 519 17781
spec 17946 5 17947
spec 17902 364 17948
mp 7814 17949 4882
mp 226 17950 17800
mp 17079 17951 4882
intro 17952
mp 17079 4882 4882
intro 17954
intro 17955
mp 17081 4882 17956
intro 17957
dne 17958
mp 17079 17953 17959
intro 17960
mp 17081 4882 17814
intro 17962
dne 17963
mp 423 17961 17964
intro 17965
mp 17082 17966 4882
mp 17844 4882 17967
intro 17968
gen 17969
mp 17084 4882 17970
intro 17971
dne 17972
mp 16996 17827 17973
intro 17974
mp 16999 17397 17975
intro 17976
intro 17977
mp 17085 4882 4882
intro 17979
intro 17980
mp 17087 4882 17981
intro 17982
dne 17983
mp 17085 17978 17984
intro 17985
mp 17050 4882 4882
intro 17987
intro 17988
mp 17087 4882 17989
intro 17990
dne 17991
mp 17050 17986 17992
intro 17993
mp 17088 17994 4882
mp 17396 4882 17995
intro 17996
gen 17997
mp 17090 17344 17998
intro 17999
dne 18000
intro 18001
mp 3792 4882 4882
intro 18003
intro 18004
mp 3794 4882 18005
intro 18006
dne 18007
mp 3792 18002 18008
intro 18009
mp 3794 4882 9797
intro 18011
dne 18012
mp 3573 18010 18013
intro 18014
mp 3795 18015 4882
mp 17002 4882 18016
intro 18017
gen 18018
mp 3797 4882 18019
intro 18020
dne 18021
mp 16950 4882 18022
intro 18023
gen 18024
mp 3800 4882 18025
intro 18026
dne 18027
mp 16913 4882 18028
intro 18029
gen 18030
mp 3803 4882 18031
intro 18032
dne 18033
intro 18034
gen 18035
gen 18036
gen 18037
mp 3911 4882 18038
imp 3775 3622
imp 18040 89
imp 18041 89
imp 3573 18042
imp 18043 89
imp 18044 89
all 18045
imp 18046 89
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 18053 89
all 18054
imp 18055 89
all 18056
imp 4028 18057
all 18058
imp 3672 89
all 18060
imp 18061 89
all 18062
ind 4028
spec 18060 193 4882
spec 3954 1 4882
mp 3954 18065 18066
intro 18067
gen 18068
mp 18063 18064 18069
imp 3804 89
all 18071
imp 18072 89
imp 18056 18073
all 18074
imp 3717 89
all 18076
imp 18077 89
ind 18056
imp 3758 89
all 18080
spec 4027 51 4882
imp 3775 3703
imp 18083 89
imp 18084 89
imp 3573 18085
imp 18086 89
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
all 18091
imp 18092 89
imp 18093 89
all 18094
imp 18095 89
imp 18096 89
all 18097
imp 18098 89
spec 18097 1 4882
imp 3588 3744
imp 18101 89
imp 18102 89
imp 3573 18103
imp 18104 89
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
imp 18111 89
all 18112
imp 18113 89
imp 18114 18096
spec 3957 5 4882
spec 18115 1 18116
mp 3758 18117 4882
mp 3717 18100 18118
intro 18119
mp 18099 4882 18120
intro 18121
gen 18122
mp 18081 18082 18123
intro 18124
dne 18125
mp 18078 18079 18126
imp 4018 89
all 18128
imp 18129 89
imp 3989 89
all 18131
imp 4111 3622
imp 18133 89
imp 18134 89
imp 3573 18135
imp 18136 89
imp 18137 89
all 18138
imp 18139 89
imp 18140 89
all 18141
imp 18142 89
imp 18143 89
all 18144
imp 18145 89
imp 18146 89
all 18147
imp 18148 89
spec 18149 1 4882
imp 9837 3619
imp 18151 89
imp 18152 89
imp 7177 18153
imp 18154 89
imp 18155 89
imp 3573 18156
imp 18157 89
imp 18158 89
all 18159
imp 18160 89
imp 18161 89
all 18162
imp 18163 89
imp 18164 89
all 18165
imp 18166 89
imp 18167 89
all 18168
imp 18169 89
spec 18168 1 4882
imp 7177 4512
imp 18172 89
imp 18173 89
imp 3573 18174
imp 18175 89
imp 18176 89
all 18177
imp 18178 89
imp 18179 89
all 18180
imp 18181 89
imp 18182 89
all 18183
imp 18184 89
imp 4405 18167
imp 18185 18186
imp 7563 4183
imp 18188 89
imp 18189 89
imp 3573 18190
imp 18191 89
imp 18192 89
all 18193
imp 18194 89
imp 18195 89
all 18196
imp 18197 89
imp 18198 89
all 18199
imp 18200 89
imp 4496 3622
imp 18202 89
imp 18203 89
imp 3573 18204
imp 18205 89
imp 18206 89
all 18207
imp 18208 89
imp 18209 89
all 18210
imp 18211 89
imp 18212 89
all 18213
imp 18214 89
imp 9866 3619
imp 18216 89
imp 18217 89
imp 7563 18218
imp 18219 89
imp 18220 89
imp 3573 18221
imp 18222 89
imp 18223 89
all 18224
imp 18225 89
imp 18226 89
all 18227
imp 18228 89
imp 18229 89
all 18230
imp 18231 89
imp 18215 18232
imp 18201 18233
all 18234
imp 7607 3961
imp 18236 89
imp 18237 89
imp 3573 18238
imp 18239 89
imp 18240 89
all 18241
imp 18242 89
imp 18243 89
all 18244
imp 18245 89
imp 18246 89
all 18247
imp 18248 89
imp 4540 3622
imp 18250 89
imp 18251 89
imp 3573 18252
imp 18253 89
imp 18254 89
all 18255
imp 18256 89
imp 18257 89
all 18258
imp 18259 89
imp 18260 89
all 18261
imp 18262 89
imp 7607 4004
imp 18264 89
imp 18265 89
imp 3573 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
imp 18271 89
all 18272
imp 18273 89
imp 18274 89
all 18275
imp 18276 89
imp 18263 18277
imp 18249 18278
all 18279
all 18280
spec 4023 112 4882
spec 18281 17 18282
spec 18235 5 18283
spec 18187 1 18284
mp 3975 18285 4882
mp 3989 18286 4882
mp 4018 18171 18287
intro 18288
mp 18170 4882 18289
intro 18290
gen 18291
mp 18132 18150 18292
intro 18293
dne 18294
mp 18130 4882 18295
intro 18296
gen 18297
mp 18055 4882 18298
intro 18299
dne 18300
intro 18301
gen 18302
mp 18075 18127 18303
intro 18304
gen 18305
mp 18059 18070 18306
mp 4029 4882 18307
imp 3847 104
imp 3975 18309
all 18310
all 18311
all 18312
imp 4062 18313
all 18314
imp 3658 3961
imp 18316 89
imp 18317 89
imp 3573 18318
imp 18319 89
imp 18320 89
all 18321
imp 18322 89
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
imp 3658 3833
imp 18330 89
imp 18331 89
imp 3573 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 18337 89
all 18338
imp 18339 89
imp 18340 89
all 18341
imp 18342 89
imp 18343 104
imp 18329 18344
all 18345
all 18346
all 18347
ind 4062
= 17 1
= 1 5
imp 3658 4140
imp 18352 89
imp 18353 89
imp 3573 18354
imp 18355 89
imp 18356 89
all 18357
imp 18358 89
imp 18359 89
all 18360
imp 18361 89
imp 18362 89
all 18363
imp 18364 89
imp 18365 5818
spec 3674 17 4882
spec 18366 1 18367
mp 18343 18368 4882
refl 1
law 18370
subst 18351 1 168 18369 18371
spec 18366 5 18367
mp 18329 18373 4882
subst 18350 168 1 18372 18374
intro 18375
intro 18376
gen 18377
gen 18378
gen 18379
mp 18348 18349 18380
imp 3818 4452
imp 18382 89
imp 18383 89
imp 3573 18384
imp 18385 89
imp 18386 89
all 18387
imp 18388 89
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
imp 4018 104
imp 18395 18396
all 18397
all 18398
imp 18312 18399
all 18400
imp 18096 104
imp 7146 18402
all 18403
all 18404
ind 18312
imp 3859 3744
imp 18407 89
imp 18408 89
imp 3573 18409
imp 18410 89
imp 18411 89
all 18412
imp 18413 89
imp 18414 89
all 18415
imp 18416 89
imp 18417 89
all 18418
imp 18419 89
imp 18420 18350
imp 16156 18421
imp 4111 16125
imp 18423 89
imp 18424 89
imp 3573 18425
imp 18426 89
imp 18427 89
all 18428
imp 18429 89
imp 18430 89
all 18431
imp 18432 89
imp 18433 89
all 18434
imp 18435 89
imp 4111 3744
imp 18437 89
imp 18438 89
imp 3573 18439
imp 18440 89
imp 18441 89
all 18442
imp 18443 89
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
imp 18450 104
imp 18436 18451
all 18452
imp 4496 3961
imp 18454 89
imp 18455 89
imp 3573 18456
imp 18457 89
imp 18458 89
all 18459
imp 18460 89
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 4496 3833
imp 18468 89
imp 18469 89
imp 3573 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 18475 89
all 18476
imp 18477 89
imp 18478 89
all 18479
imp 18480 89
imp 18481 104
imp 18467 18482
all 18483
all 18484
spec 18485 51 4882
spec 18453 5 18486
spec 18422 1 18487
imp 3818 3703
imp 18489 89
imp 18490 89
imp 3573 18491
imp 18492 89
imp 18493 89
all 18494
imp 18495 89
imp 18496 89
all 18497
imp 18498 89
imp 18499 89
all 18500
imp 18501 89
imp 18502 18420
spec 3760 17 4882
spec 18503 5 18504
mp 7146 18505 4882
mp 16139 18488 18506
spec 18503 1 18504
mp 18096 18508 4882
mp 18114 18507 18509
intro 18510
intro 18511
gen 18512
gen 18513
mp 18405 18406 18514
imp 4496 3887
imp 18516 89
imp 18517 89
imp 3573 18518
imp 18519 89
imp 18520 89
all 18521
imp 18522 89
imp 18523 89
all 18524
imp 18525 89
imp 18526 89
all 18527
imp 18528 89
imp 18529 89
imp 16927 18530
imp 18531 89
imp 18532 89
all 18533
imp 18534 89
imp 18167 18535
imp 7563 3790
imp 18537 89
imp 18538 89
imp 3573 18539
imp 18540 89
imp 18541 89
all 18542
imp 18543 89
imp 18544 89
all 18545
imp 18546 89
imp 18547 89
all 18548
imp 18549 89
imp 7607 3833
imp 18551 89
imp 18552 89
imp 3573 18553
imp 18554 89
imp 18555 89
all 18556
imp 18557 89
imp 18558 89
all 18559
imp 18560 89
imp 18561 89
all 18562
imp 18563 89
imp 4540 3887
imp 18565 89
imp 18566 89
imp 3573 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
imp 18572 89
all 18573
imp 18574 89
imp 18575 89
all 18576
imp 18577 89
imp 18578 89
imp 18564 18579
imp 18580 89
imp 18581 89
all 18582
imp 18583 89
imp 18550 18584
all 18585
spec 3910 112 4882
spec 18586 17 18587
spec 18536 5 18588
mp 18395 18589 4882
imp 4496 16893
imp 18591 89
imp 18592 89
imp 3573 18593
imp 18594 89
imp 18595 89
all 18596
imp 18597 89
imp 18598 89
all 18599
imp 18600 89
imp 18601 89
all 18602
imp 18603 89
imp 18604 89
imp 16927 18605
imp 18606 89
imp 18607 89
all 18608
imp 16979 18579
imp 18610 89
imp 18611 89
all 18612
imp 18613 89
imp 18232 18614
imp 7607 3790
imp 18616 89
imp 18617 89
imp 3573 18618
imp 18619 89
imp 18620 89
all 18621
imp 18622 89
imp 18623 89
all 18624
imp 18625 89
imp 18626 89
all 18627
imp 18628 89
imp 9940 3833
imp 18630 89
imp 18631 89
imp 3573 18632
imp 18633 89
imp 18634 89
all 18635
imp 18636 89
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
all 18641
imp 18642 89
imp 16560 3887
imp 18644 89
imp 18645 89
imp 3573 18646
imp 18647 89
imp 18648 89
all 18649
imp 18650 89
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
all 18655
imp 18656 89
imp 18657 89
imp 18643 18658
imp 18659 89
imp 18660 89
all 18661
imp 18662 89
imp 18629 18663
all 18664
spec 3910 127 4882
spec 18665 112 18666
spec 18615 5 18667
mp 9854 18668 4882
= 112 17
imp 3603 4509
imp 18671 89
imp 18672 89
imp 4496 18673
imp 18674 89
imp 18675 89
imp 3573 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
imp 18681 89
all 18682
imp 18683 89
imp 18684 89
all 18685
imp 18686 89
imp 3603 7190
imp 18688 89
imp 18689 89
imp 4496 18690
imp 18691 89
imp 18692 89
imp 3573 18693
imp 18694 89
imp 18695 89
all 18696
imp 18697 89
imp 18698 89
all 18699
imp 18700 89
imp 18701 89
all 18702
imp 18703 89
imp 3830 7576
imp 18705 89
imp 18706 89
imp 4540 18707
imp 18708 89
imp 18709 89
imp 3573 18710
imp 18711 89
imp 18712 89
all 18713
imp 18714 89
imp 18715 89
all 18716
imp 18717 89
imp 18718 89
all 18719
imp 18720 89
imp 4540 3833
imp 18722 89
imp 18723 89
imp 3573 18724
imp 18725 89
imp 18726 89
all 18727
imp 18728 89
imp 18729 89
all 18730
imp 18731 89
imp 18732 89
all 18733
imp 18734 89
= 127 1
imp 18735 18736
imp 18721 18737
imp 16560 4377
imp 18739 89
imp 18740 89
imp 3573 18741
imp 18742 89
imp 18743 89
all 18744
imp 18745 89
imp 18746 89
all 18747
imp 18748 89
imp 18749 89
all 18750
imp 18751 89
imp 16560 4140
imp 18753 89
imp 18754 89
imp 3573 18755
imp 18756 89
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
all 18761
imp 18762 89
imp 18763 89
all 18764
imp 18765 89
imp 18766 104
imp 18752 18767
all 18768
imp 17885 3961
imp 18770 89
imp 18771 89
imp 3573 18772
imp 18773 89
imp 18774 89
all 18775
imp 18776 89
imp 18777 89
all 18778
imp 18779 89
imp 18780 89
all 18781
imp 18782 89
imp 17899 104
imp 18783 18784
all 18785
all 18786
spec 18787 5 4882
spec 18769 112 18788
spec 18738 17 18789
mp 18704 18790 4882
imp 4540 16930
imp 18792 89
imp 18793 89
imp 3573 18794
imp 18795 89
imp 18796 89
all 18797
imp 18798 89
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
all 18803
imp 18804 89
= 1 17
refl 5
law 18807
subst 18806 5 1 4882 18808
subst 18805 1 5 18809 4882
mp 18687 18791 18810
intro 18811
imp 16962 4509
imp 18813 89
imp 18814 89
imp 7607 18815
imp 18816 89
imp 18817 89
imp 3573 18818
imp 18819 89
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
all 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
imp 16979 18350
imp 18829 18830
imp 17373 104
imp 17414 18832
all 18833
spec 18834 5 4882
spec 18831 1 18835
mp 18201 18836 4882
mp 16927 18837 4882
mp 104 18812 18838
intro 18839
mp 18604 4882 4882
intro 18841
intro 18842
mp 18606 4882 18843
intro 18844
dne 18845
mp 18604 18840 18846
intro 18847
mp 16927 4882 4882
intro 18849
intro 18850
mp 18606 4882 18851
intro 18852
dne 18853
mp 16927 18848 18854
intro 18855
mp 18607 18856 4882
mp 18670 4882 18857
intro 18858
gen 18859
mp 18609 18669 18860
intro 18861
dne 18862
intro 18863
mp 16907 4882 4882
intro 18865
intro 18866
mp 16909 4882 18867
intro 18868
dne 18869
mp 16907 18864 18870
intro 18871
mp 16890 4882 4882
intro 18873
intro 18874
mp 16909 4882 18875
intro 18876
dne 18877
mp 16890 18872 18878
intro 18879
mp 16910 18880 4882
mp 37 4882 18881
intro 18882
gen 18883
mp 16912 18590 18884
intro 18885
dne 18886
intro 18887
intro 18888
gen 18889
gen 18890
intro 18891
gen 18892
mp 18401 18515 18893
intro 18894
gen 18895
mp 18315 18381 18896
mp 4063 18308 18897
intro 18898
mp 4863 18039 18899
intro 18900
mp 4866 16876 18901
intro 18902
mp 4869 16122 18903
intro 18904
mp 4872 15782 18905
intro 18906
mp 4875 9825 18907
intro 18908
mp 4878 7129 18909
intro 18910
mp 4881 4882 18911
imp 4496 4140
imp 18913 89
imp 18914 89
imp 3573 18915
imp 18916 89
imp 18917 89
all 18918
imp 18919 89
imp 18920 89
all 18921
imp 18922 89
imp 18923 89
all 18924
imp 18925 89
imp 18926 89
all 18927
imp 18263 89
all 18929
imp 18930 89
spec 4028 127 4882
spec 18931 17 18932
imp 16979 89
all 18934
imp 9940 3622
imp 18936 89
imp 18937 89
imp 3573 18938
imp 18939 89
imp 18940 89
all 18941
imp 18942 89
imp 18943 89
all 18944
imp 18945 89
imp 18946 89
all 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
spec 4028 563 4882
spec 18952 127 18953
imp 16574 89
all 18955
imp 17885 3622
imp 18957 89
imp 18958 89
imp 3573 18959
imp 18960 89
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
all 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
imp 18970 89
all 18971
imp 18972 89
spec 4028 512 4882
spec 18973 1 18974
= 1374 127
imp 18976 89
all 18977
imp 18978 89
= 4786 112
imp 18980 89
all 18981
imp 18982 89
= 1619 17
imp 18984 89
all 18985
imp 18986 89
imp 9952 3619
imp 18988 89
imp 18989 89
imp 9940 18990
imp 18991 89
imp 18992 89
imp 3573 18993
imp 18994 89
imp 18995 89
all 18996
imp 18997 89
imp 18998 89
all 18999
imp 19000 89
imp 19001 89
all 19002
imp 19003 89
= 1374 222
imp 19005 89
all 19006
imp 19007 89
= 1619 561
imp 19009 89
all 19010
imp 19011 89
= 562 5
imp 19013 89
all 19014
imp 19015 89
= 1619 5
imp 19017 89
all 19018
imp 19019 89
imp 19016 19020
imp 19012 19021
= 2078 17
imp 19023 89
all 19024
imp 19025 89
= 2078 5
imp 19027 89
all 19028
imp 19029 89
imp 108 19030
imp 19026 19031
all 19032
spec 125 561 4882
spec 19033 168 19034
spec 19022 112 19035
= 4478 5
imp 19037 89
all 19038
imp 19039 89
= 1619 6
imp 19041 89
all 19042
imp 19043 89
imp 19040 19044
spec 175 127 4882
spec 19045 17 19046
mp 18983 19047 4882
mp 19008 19036 19048
= 562 17
imp 19050 89
all 19051
imp 19052 89
imp 108 19016
imp 19053 19054
= 1374 17
imp 19056 89
all 19057
imp 19058 89
= 1374 5
imp 19060 89
all 19061
imp 19062 89
imp 108 19063
imp 19059 19064
all 19065
spec 125 168 4882
spec 19066 1 19067
spec 19055 112 19068
mp 16804 19069 4882
s 7694
+ 19071 1
= 19072 3575
imp 19073 89
all 19074
imp 19075 89
+ 3580 7694
= 112 19077
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
imp 19076 19082
imp 19083 89
imp 17356 7190
imp 19085 89
imp 19086 89
imp 19084 19087
imp 19088 89
imp 19089 89
imp 3573 19090
imp 19091 89
imp 19092 89
all 19093
imp 19094 89
imp 19095 89
all 19096
imp 19097 89
imp 19098 89
all 19099
imp 19100 89
imp 9993 3884
imp 19102 89
imp 19103 89
imp 9981 19104
imp 19105 89
imp 19106 89
imp 3573 19107
imp 19108 89
imp 19109 89
all 19110
imp 19111 89
imp 19112 89
all 19113
imp 19114 89
imp 19115 89
all 19116
imp 19117 89
s 7891
+ 19119 1
= 19120 3575
imp 19121 89
all 19122
imp 19123 89
+ 3580 7891
= 112 19125
imp 19126 89
all 19127
imp 19128 89
imp 19129 89
imp 19124 19130
imp 19131 89
imp 19132 17484
imp 19133 89
imp 19134 89
imp 3573 19135
imp 19136 89
imp 19137 89
all 19138
imp 19139 89
imp 19140 89
all 19141
imp 19142 89
imp 19143 89
all 19144
imp 19145 89
imp 19146 108
imp 19118 19147
imp 10034 3884
imp 19149 89
imp 19150 89
imp 10022 19151
imp 19152 89
imp 19153 89
imp 3573 19154
imp 19155 89
imp 19156 89
all 19157
imp 19158 89
imp 19159 89
all 19160
imp 19161 89
imp 19162 89
all 19163
imp 19164 89
s 8028
+ 19166 1
= 19167 3575
imp 19168 89
all 19169
imp 19170 89
+ 3580 8028
= 112 19172
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
imp 19171 19177
imp 19178 89
= 10301 3590
imp 19180 89
all 19181
imp 19182 89
+ 3595 1453
= 112 19184
imp 19185 89
all 19186
imp 19187 89
imp 19188 89
imp 19183 19189
imp 19190 89
imp 19191 3619
imp 19192 89
imp 19193 89
imp 19179 19194
imp 19195 89
imp 19196 89
imp 3573 19197
imp 19198 89
imp 19199 89
all 19200
imp 19201 89
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
all 19206
imp 19207 89
imp 19208 108
imp 19165 19209
all 19210
imp 10230 4452
imp 19212 89
imp 19213 89
imp 3573 19214
imp 19215 89
imp 19216 89
all 19217
imp 19218 89
imp 19219 89
all 19220
imp 19221 89
imp 19222 89
all 19223
imp 19224 89
s 10217
+ 19226 1
= 19227 3575
imp 19228 89
all 19229
imp 19230 89
+ 3580 10217
= 112 19232
imp 19233 89
all 19234
imp 19235 89
imp 19236 89
imp 19231 19237
imp 19238 89
imp 19239 3833
imp 19240 89
imp 19241 89
imp 3573 19242
imp 19243 89
imp 19244 89
all 19245
imp 19246 89
imp 19247 89
all 19248
imp 19249 89
imp 19250 89
all 19251
imp 19252 89
imp 19253 108
imp 19225 19254
all 19255
all 19256
spec 4471 1091 4882
spec 19257 512 19258
spec 19211 1 19259
spec 19148 112 19260
mp 19004 19261 4882
= 562 3575
imp 19263 89
all 19264
imp 19265 89
+ 3580 127
= 112 19267
imp 19268 89
all 19269
imp 19270 89
imp 19271 89
imp 19266 19272
imp 19273 89
imp 17481 7576
imp 19275 89
imp 19276 89
imp 19274 19277
imp 19278 89
imp 19279 89
imp 3573 19280
imp 19281 89
imp 19282 89
all 19283
imp 19284 89
imp 19285 89
all 19286
imp 19287 89
imp 19288 89
all 19289
imp 19290 89
+ 519 792
= 4555 1
+ 51 12651
= 1 7164
= 7164 1
+ 12651 51
+ 12654 51
= 19298 1
+ 51 12738
+ 51 12740
= 19301 216
refl 19300
law 19303
subst 19302 12738 12651 12739 19304
spec 12693 51 12700
subst 19299 19300 19294 19305 19306
s 12651
= 1 19298
+ 12651 0
s 19310
+ 12654 0
s 19312
= 19313 193
add0 12651
law 19315
refl 19311
law 19317
subst 19314 19310 12651 19316 19318
addS 12651 0
law 19320
subst 19299 19311 19308 19319 19321
refl 19297
law 19323
subst 19309 19297 19308 19322 19324
= 7164 193
refl 3805
law 19327
subst 19326 1091 12651 12759 19328
subst 19296 19308 19297 19325 19329
subst 19296 19297 19294 19307 19330
subst 19295 3805 19294 19331 19328
+ 51 51
+ 519 19333
+ 690 19333
= 19335 1
spec 12679 51 12686
subst 19336 19300 19294 19305 19337
= 4555 12669
= 1 19333
= 19333 1
+ 51 0
s 19342
= 19343 193
add0 51
law 19345
refl 19343
law 19347
subst 19344 19342 51 19346 19348
addS 51 0
law 19350
subst 19341 19343 792 19349 19351
refl 19333
law 19353
subst 19340 19333 792 19352 19354
refl 19292
law 19356
subst 19339 792 19333 19355 19357
subst 19293 19334 19294 19338 19358
subst 19293 19294 3805 19332 19359
subst 19291 19292 3805 19360 4882
mp 19101 19262 19361
mp 363 19070 19362
mp 4098 19049 19363
intro 19364
imp 17481 4509
imp 19366 89
imp 19367 89
imp 9981 19368
imp 19369 89
imp 19370 89
imp 3573 19371
imp 19372 89
imp 19373 89
all 19374
imp 19375 89
imp 19376 89
all 19377
imp 19378 89
imp 19379 89
all 19380
imp 19381 89
imp 9993 3619
imp 19383 89
imp 19384 89
imp 9981 19385
imp 19386 89
imp 19387 89
imp 3573 19388
imp 19389 89
imp 19390 89
all 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
imp 19396 89
all 19397
imp 19398 89
imp 17899 19399
imp 19382 19400
imp 19191 3884
imp 19402 89
imp 19403 89
imp 10022 19404
imp 19405 89
imp 19406 89
imp 3573 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
all 19416
imp 19417 89
imp 10034 3619
imp 19419 89
imp 19420 89
imp 10022 19421
imp 19422 89
imp 19423 89
imp 3573 19424
imp 19425 89
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
imp 19432 89
all 19433
imp 19434 89
imp 17942 19435
imp 19418 19436
all 19437
imp 10230 3961
imp 19439 89
imp 19440 89
imp 3573 19441
imp 19442 89
imp 19443 89
all 19444
imp 19445 89
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
all 19450
imp 19451 89
= 10859 3575
imp 19453 89
all 19454
imp 19455 89
+ 3580 2402
= 112 19457
imp 19458 89
all 19459
imp 19460 89
imp 19461 89
imp 19456 19462
imp 19463 89
imp 19464 3622
imp 19465 89
imp 19466 89
imp 3573 19467
imp 19468 89
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
all 19473
imp 19474 89
imp 19475 89
all 19476
imp 19477 89
imp 10230 4004
imp 19479 89
imp 19480 89
imp 3573 19481
imp 19482 89
imp 19483 89
all 19484
imp 19485 89
imp 19486 89
all 19487
imp 19488 89
imp 19489 89
all 19490
imp 19491 89
imp 19478 19492
imp 19452 19493
all 19494
all 19495
spec 4023 519 4882
spec 19496 512 19497
spec 19438 5 19498
spec 19401 1 19499
mp 17414 19500 4882
mp 16574 19501 4882
mp 19004 19365 19502
intro 19503
imp 16560 18815
imp 19505 89
imp 19506 89
imp 3573 19507
imp 19508 89
imp 19509 89
all 19510
imp 19511 89
imp 19512 89
all 19513
imp 19514 89
imp 19515 89
all 19516
imp 19517 89
= 2078 112
imp 19519 89
all 19520
imp 19521 89
imp 17885 19087
imp 19523 89
imp 19524 89
imp 3573 19525
imp 19526 89
imp 19527 89
all 19528
imp 19529 89
imp 19530 89
all 19531
imp 19532 89
imp 19533 89
all 19534
imp 19535 89
imp 17899 19016
imp 19536 19537
imp 19522 19538
= 4099 127
imp 19540 89
all 19541
imp 19542 89
imp 17481 3884
imp 19544 89
imp 19545 89
imp 17928 19546
imp 19547 89
imp 19548 89
imp 3573 19549
imp 19550 89
imp 19551 89
all 19552
imp 19553 89
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 17928 4140
imp 19561 89
imp 19562 89
imp 3573 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
all 19572
imp 19573 89
imp 19574 186
imp 19560 19575
imp 19543 19576
all 19577
= 665 364
imp 19579 89
all 19580
imp 19581 89
imp 19464 3961
imp 19583 89
imp 19584 89
imp 3573 19585
imp 19586 89
imp 19587 89
all 19588
imp 19589 89
imp 19590 89
all 19591
imp 19592 89
imp 19593 89
all 19594
imp 19595 89
imp 19464 4200
imp 19597 89
imp 19598 89
imp 3573 19599
imp 19600 89
imp 19601 89
all 19602
imp 19603 89
imp 19604 89
all 19605
imp 19606 89
imp 19607 89
all 19608
imp 19609 89
imp 19610 186
imp 19596 19611
imp 19582 19612
all 19613
all 19614
imp 10929 3961
imp 19616 89
imp 19617 89
imp 3573 19618
imp 19619 89
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
all 19627
imp 19628 89
imp 10929 4140
imp 19630 89
imp 19631 89
imp 3573 19632
imp 19633 89
imp 19634 89
all 19635
imp 19636 89
imp 19637 89
all 19638
imp 19639 89
imp 19640 89
all 19641
imp 19642 89
imp 19643 186
imp 19629 19644
imp 4098 19645
all 19646
all 19647
all 19648
spec 4161 519 4882
spec 19649 5 19650
spec 19615 364 19651
spec 19578 17 19652
spec 19539 1 19653
mp 18987 19654 4882
mp 19518 19655 4882
mp 16574 19656 4882
mp 16804 19504 19657
intro 19658
imp 17356 7620
imp 19660 89
imp 19661 89
imp 17885 19662
imp 19663 89
imp 19664 89
imp 3573 19665
imp 19666 89
imp 19667 89
all 19668
imp 19669 89
imp 19670 89
all 19671
imp 19672 89
imp 19673 89
all 19674
imp 19675 89
= 4484 3314
imp 19677 89
all 19678
imp 19679 89
= 4528 4483
imp 19681 89
all 19682
imp 19683 89
imp 17481 10047
imp 19685 89
imp 19686 89
imp 17928 19687
imp 19688 89
imp 19689 89
imp 3573 19690
imp 19691 89
imp 19692 89
all 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
all 19699
imp 19700 89
imp 17498 19030
imp 19701 19702
imp 19684 19703
= 10243 4527
imp 19705 89
all 19706
imp 19707 89
imp 19464 19404
imp 19709 89
imp 19710 89
imp 3573 19711
imp 19712 89
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 89
all 19720
imp 19721 89
imp 10022 19194
imp 19723 89
imp 19724 89
imp 3573 19725
imp 19726 89
imp 19727 89
all 19728
imp 19729 89
imp 19730 89
all 19731
imp 19732 89
imp 19733 89
all 19734
imp 19735 89
imp 19736 186
imp 19722 19737
imp 19708 19738
all 19739
= 665 7693
imp 19741 89
all 19742
imp 19743 89
imp 10941 3884
imp 19745 89
imp 19746 89
imp 3588 19747
imp 19748 89
imp 19749 89
imp 3573 19750
imp 19751 89
imp 19752 89
all 19753
imp 19754 89
imp 19755 89
all 19756
imp 19757 89
imp 19758 89
all 19759
imp 19760 89
imp 10941 3619
imp 19762 89
imp 19763 89
imp 10230 19764
imp 19765 89
imp 19766 89
imp 3573 19767
imp 19768 89
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 19775 89
all 19776
imp 19777 89
imp 19778 186
imp 19761 19779
imp 19744 19780
all 19781
all 19782
imp 10905 3884
imp 19784 89
imp 19785 89
imp 3588 19786
imp 19787 89
imp 19788 89
imp 3573 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
all 19798
imp 19799 89
imp 10905 3619
imp 19801 89
imp 19802 89
imp 3859 19803
imp 19804 89
imp 19805 89
imp 3573 19806
imp 19807 89
imp 19808 89
all 19809
imp 19810 89
imp 19811 89
all 19812
imp 19813 89
imp 19814 89
all 19815
imp 19816 89
imp 19817 186
imp 19800 19818
imp 4098 19819
all 19820
all 19821
all 19822
spec 4221 512 4882
spec 19823 1091 19824
spec 19783 690 19825
spec 19740 364 19826
spec 19704 5 19827
imp 12037 12047
imp 19684 19829
= 10243 17
imp 19831 89
all 19832
imp 19833 89
= 10243 5
imp 19835 89
all 19836
imp 19837 89
imp 108 19838
imp 19834 19839
all 19840
spec 125 3314 4882
spec 19841 1091 19842
spec 19830 1091 19843
= 12681 690
imp 19845 89
all 19846
imp 19847 89
+ 1154 1
= 19849 5
imp 19850 89
all 19851
imp 19852 89
= 4528 6
imp 19854 89
all 19855
imp 19856 89
imp 19853 19857
spec 175 690 4882
spec 19858 519 19859
mp 19848 19860 4882
mp 19680 19844 19861
mp 12029 19862 12054
mp 19680 19828 19863
mp 19676 19864 4882
mp 17414 19865 4882
mp 18987 19659 19866
intro 19867
imp 16962 7576
imp 19869 89
imp 19870 89
imp 17928 19871
imp 19872 89
imp 19873 89
imp 3573 19874
imp 19875 89
imp 19876 89
all 19877
imp 19878 89
imp 19879 89
all 19880
imp 19881 89
imp 19882 89
all 19883
imp 19884 89
= 19849 690
imp 19886 89
all 19887
imp 19888 89
+ 1216 1
= 19890 739
imp 19891 89
all 19892
imp 19893 89
imp 19464 19662
imp 19895 89
imp 19896 89
imp 3573 19897
imp 19898 89
imp 19899 89
all 19900
imp 19901 89
imp 19902 89
all 19903
imp 19904 89
imp 19905 89
all 19906
imp 19907 89
imp 17885 17359
imp 19909 89
imp 19910 89
imp 3573 19911
imp 19912 89
imp 19913 89
all 19914
imp 19915 89
imp 19916 89
all 19917
imp 19918 89
imp 19919 89
all 19920
imp 19921 89
imp 19922 19040
imp 19908 19923
imp 19894 19924
+ 1453 1
= 19926 1154
imp 19927 89
all 19928
imp 19929 89
imp 10929 19546
imp 19931 89
imp 19932 89
imp 3573 19933
imp 19934 89
imp 19935 89
all 19936
imp 19937 89
imp 19938 89
all 19939
imp 19940 89
imp 19941 89
all 19942
imp 19943 89
imp 17928 17484
imp 19945 89
imp 19946 89
imp 3573 19947
imp 19948 89
imp 19949 89
all 19950
imp 19951 89
imp 19952 89
all 19953
imp 19954 89
imp 19955 89
all 19956
imp 19957 89
imp 19958 108
imp 19944 19959
imp 19930 19960
all 19961
+ 2085 1
= 19963 112
imp 19964 89
all 19965
imp 19966 89
= 11008 3575
imp 19968 89
all 19969
imp 19970 89
+ 3580 2887
= 112 19972
imp 19973 89
all 19974
imp 19975 89
imp 19976 89
imp 19971 19977
imp 19978 89
imp 19979 19404
imp 19980 89
imp 19981 89
imp 3573 19982
imp 19983 89
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
imp 3588 19194
imp 19994 89
imp 19995 89
imp 3573 19996
imp 19997 89
imp 19998 89
all 19999
imp 20000 89
imp 20001 89
all 20002
imp 20003 89
imp 20004 89
all 20005
imp 20006 89
imp 20007 108
imp 19993 20008
imp 19967 20009
all 20010
all 20011
imp 3859 19747
imp 20013 89
imp 20014 89
imp 3573 20015
imp 20016 89
imp 20017 89
all 20018
imp 20019 89
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
all 20024
imp 20025 89
imp 3588 19764
imp 20027 89
imp 20028 89
imp 3573 20029
imp 20030 89
imp 20031 89
all 20032
imp 20033 89
imp 20034 89
all 20035
imp 20036 89
imp 20037 89
all 20038
imp 20039 89
imp 20040 108
imp 20026 20041
imp 132 20042
all 20043
all 20044
all 20045
spec 4448 364 4882
spec 20046 739 20047
spec 20012 519 20048
spec 19962 127 20049
spec 19925 17 20050
mp 19889 20051 4882
mp 19885 20052 4882
mp 19518 20053 4882
mp 18983 19868 20054
mp 18979 4882 20055
intro 20056
gen 20057
mp 18956 18975 20058
intro 20059
dne 20060
mp 720 4882 20061
intro 20062
gen 20063
mp 18935 18954 20064
intro 20065
dne 20066
mp 787 4882 20067
intro 20068
gen 20069
mp 18928 18933 20070
intro 20071
dne 20072
intro 20073
intro 20074
intro 20075
intro 20076
intro 20077
gen 20078
gen 20079
gen 20080
gen 20081
gen 20082
gen 20083
gen 20084
mp 4595 4882 20085
+ 1091 1204
s 20087
+ 20088 1
= 20089 3575
imp 20090 89
all 20091
imp 20092 89
+ 3580 20087
= 112 20094
imp 20095 89
all 20096
imp 20097 89
imp 20098 89
imp 20093 20099
imp 20100 89
imp 20101 3833
imp 20102 89
imp 20103 89
imp 3573 20104
imp 20105 89
imp 20106 89
all 20107
imp 20108 89
imp 20109 89
all 20110
imp 20111 89
imp 20112 89
all 20113
imp 20114 89
imp 20115 4677
imp 3975 20116
all 20117
all 20118
all 20119
imp 4682 20120
all 20121
+ 0 1204
s 20123
+ 20124 1
= 20125 3575
imp 20126 89
all 20127
imp 20128 89
+ 3580 20123
= 112 20130
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
imp 20129 20135
imp 20136 89
imp 20137 3833
imp 20138 89
imp 20139 89
imp 3573 20140
imp 20141 89
imp 20142 89
all 20143
imp 20144 89
imp 20145 89
all 20146
imp 20147 89
imp 20148 89
all 20149
imp 20150 89
imp 20151 4677
imp 18329 20152
all 20153
all 20154
all 20155
ind 4682
+ 690 1204
= 169 20158
imp 20159 89
all 20160
imp 20161 89
imp 20162 4335
all 20163
all 20164
s 4596
* 20166 5
s 20167
= 665 20168
imp 20169 89
all 20170
imp 20171 89
* 1 20168
+ 20173 112
= 17 20174
imp 20175 89
all 20176
imp 20177 89
imp 20178 89
imp 20172 20179
imp 20180 89
imp 20181 89
imp 20165 20182
imp 20183 89
imp 20184 89
imp 808 20185
imp 20186 89
imp 20187 89
all 20188
imp 20189 89
imp 20190 89
all 20191
imp 20192 89
imp 20193 89
all 20194
imp 683 4335
all 20196
all 20197
imp 20198 1011
imp 20199 89
imp 20200 89
imp 808 20201
imp 20202 89
imp 20203 89
all 20204
imp 20205 89
imp 20206 89
all 20207
imp 20208 89
imp 20209 89
all 20210
imp 20211 89
+ 17 1204
spec 1089 792 4882
spec 20212 20213 20214
* 222 222
+ 20216 1
= 20217 17
imp 20218 89
all 20219
imp 20220 89
* 6 6
+ 20222 1
= 20223 112
imp 20224 89
all 20225
imp 20226 89
= 1 112
imp 3658 4512
imp 20229 89
imp 20230 89
imp 3573 20231
imp 20232 89
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
all 20237
imp 20238 89
imp 20239 89
all 20240
imp 20241 89
imp 3658 4200
imp 20243 89
imp 20244 89
imp 3573 20245
imp 20246 89
imp 20247 89
all 20248
imp 20249 89
imp 20250 89
all 20251
imp 20252 89
imp 20253 89
all 20254
imp 20255 89
= 1 561
imp 20256 20257
spec 3674 112 4882
spec 20258 17 20259
mp 20242 20260 4882
refl 17
law 20262
subst 20228 17 222 20261 20263
+ 112 792
* 20265 20265
* 4940 4940
+ 127 792
* 20268 20268
= 20269 1
+ 112 4763
+ 112 20271
+ 112 20272
+ 112 20273
+ 51 20274
+ 51 20275
+ 51 20276
+ 51 20277
* 888 888
= 1 20279
= 20279 1
+ 51 112
+ 51 20282
* 20283 20283
+ 51 12652
* 20285 20285
= 20286 1
+ 51 20273
+ 51 20288
+ 20283 20289
+ 127 4795
+ 127 20291
+ 127 20292
+ 51 20293
+ 51 20294
+ 20285 20295
= 20296 1
+ 20282 20289
+ 51 20298
+ 12652 20295
+ 51 20300
= 20301 216
= 20300 1
+ 112 20289
+ 51 20304
+ 127 20295
+ 51 20306
= 20307 216
= 20306 1
+ 112 20288
+ 51 20310
+ 127 20294
+ 51 20312
= 20313 216
+ 127 216
+ 51 128
= 20315 20316
+ 364 8
+ 5 4786
= 20318 20319
all 20320
spec 34 112 4882
spec 20321 51 20322
spec 20317 20273 20323
refl 20311
law 20325
subst 20314 20310 20275 20324 20326
spec 20317 20288 20323
subst 20309 20311 20276 20327 20328
refl 20305
law 20330
subst 20308 20304 20276 20329 20331
+ 12652 1
= 20333 20316
spec 12698 112 12699
spec 20334 20289 20335
subst 20303 20305 20277 20332 20336
refl 20299
law 20338
subst 20302 20298 20277 20337 20339
+ 20285 1
+ 51 20333
= 20341 20342
spec 12698 20282 12699
spec 20343 20289 20344
subst 20297 20299 20278 20340 20345
* 51 20283
* 20282 20283
+ 20347 20348
* 51 20285
* 12652 20285
+ 20350 20351
= 20352 1
+ 20283 20348
+ 20285 20351
= 20355 20341
= 20351 1
+ 20283 20272
+ 20285 20292
= 20359 1
+ 20282 20272
+ 51 20361
+ 12652 20292
+ 51 20363
= 20364 216
spec 20334 20272 20335
refl 20362
law 20367
subst 20365 20361 20288 20366 20368
spec 20343 20272 20344
subst 20360 20362 20289 20369 20370
* 112 20283
+ 20347 20372
* 127 20285
+ 20350 20374
= 20375 1
+ 20283 20372
+ 20285 20374
= 20378 20341
= 20374 1
* 112 51
* 112 20282
+ 20381 20382
* 127 51
* 127 12652
+ 20384 20385
= 20386 1
+ 112 20382
+ 127 20385
= 20389 128
= 20385 1
+ 20381 4763
+ 20384 4795
+ 1 4795
= 20393 20394
spec 53 112 4882
refl 20392
law 20397
subst 20395 20381 112 20396 20398
* 127 216
* 127 1
+ 20384 20401
= 20400 20402
* 364 8
* 364 5
* 364 1
+ 20405 20406
= 20404 20407
all 20408
spec 74 112 4882
spec 20409 51 20410
spec 20403 112 20411
subst 20391 20392 20271 20399 20412
refl 20388
law 20414
subst 20390 20382 20271 20413 20415
+ 1 20385
= 20386 20417
refl 20383
law 20419
subst 20418 20381 112 20396 20420
subst 20387 20388 20272 20416 20421
spec 20403 20282 20411
subst 20380 20383 20272 20422 20423
refl 20377
law 20425
subst 20379 20372 20272 20424 20426
+ 1 20374
= 20375 20428
= 20350 1
* 51 51
* 51 20282
+ 20431 20432
* 51 12652
+ 20431 20434
= 20435 1
+ 51 20432
+ 51 20434
= 20438 216
= 20434 1
* 51 112
+ 20431 20441
* 51 127
+ 20431 20443
= 20444 1
+ 51 20441
+ 51 20443
= 20447 216
spec 56 112 4882
refl 20446
law 20450
subst 20448 20441 112 20449 20451
+ 1 20443
= 20444 20453
spec 56 51 4882
refl 20442
law 20456
subst 20454 20431 51 20455 20457
subst 20445 20446 20282 20452 20458
* 51 216
+ 20431 55
= 20460 20461
* 51 8
+ 794 55
= 20463 20464
all 20465
spec 74 51 4882
spec 20466 51 20467
spec 20462 112 20468
subst 20440 20442 20282 20459 20469
refl 20437
law 20471
subst 20439 20432 20282 20470 20472
+ 1 20434
= 20435 20474
refl 20433
law 20476
subst 20475 20431 51 20455 20477
subst 20436 20437 20283 20473 20478
spec 20462 20282 20468
subst 20430 20433 20283 20479 20480
refl 20373
law 20482
subst 20429 20347 20283 20481 20483
subst 20376 20377 20358 20427 20484
* 12652 1
+ 55 20401
= 20486 20487
* 12694 1
+ 55 59
= 20489 20490
all 20491
spec 80 51 4882
spec 20492 112 20493
spec 20488 20283 20494
subst 20357 20373 20358 20485 20495
subst 20357 20358 20289 20371 20496
refl 20354
law 20498
subst 20356 20348 20289 20497 20499
+ 1 20351
= 20352 20501
refl 20349
law 20503
subst 20502 20347 20283 20481 20504
subst 20353 20354 20290 20500 20505
* 20285 1
+ 55 20486
= 20507 20508
spec 20492 20282 20493
spec 20509 20283 20510
subst 20287 20349 20290 20506 20511
subst 20287 20290 20278 20346 20512
* 20283 4940
* 20285 888
= 20515 20507
= 888 1
+ 20282 51
+ 12652 51
= 20519 1
+ 112 51
+ 51 20521
+ 51 12707
= 20523 216
+ 1 127
= 128 20525
spec 15 112 4882
spec 20526 51 20527
refl 20522
law 20529
subst 20524 20521 20282 20528 20530
spec 20334 51 20335
subst 20520 20522 20283 20531 20532
s 20282
= 1 20519
+ 20282 0
s 20536
+ 12652 0
s 20538
= 20539 193
add0 20282
law 20541
refl 20537
law 20543
subst 20540 20536 20282 20542 20544
addS 20282 0
law 20546
subst 20520 20537 20534 20545 20547
refl 20518
law 20549
subst 20535 20518 20534 20548 20550
= 888 193
= 561 1
= 1 12707
= 12707 1
+ 112 0
s 20556
= 12716 193
add0 112
law 20559
refl 20557
law 20561
subst 20558 20556 112 20560 20562
addS 112 0
law 20564
subst 20555 20557 222 20563 20565
refl 20521
law 20567
subst 20554 20521 222 20566 20568
subst 20553 20521 20282 20528 20569
refl 4940
law 20571
subst 20552 222 20282 20570 20572
subst 20517 20534 20518 20551 20573
subst 20517 20518 20283 20533 20574
refl 20514
law 20576
subst 20516 4940 20283 20575 20577
* 1 888
= 20279 20579
refl 20267
law 20581
subst 20580 4940 20283 20575 20582
subst 20281 20514 20284 20578 20583
subst 20281 20284 20278 20513 20584
subst 20280 20267 20278 20585 20582
* 20283 20265
* 20285 20268
= 20588 20507
= 20268 1
+ 112 19333
+ 127 19333
= 20592 1
spec 20317 51 20323
subst 20593 20522 20283 20531 20594
= 20268 128
refl 20265
law 20597
subst 20596 792 19333 19355 20598
subst 20590 20591 20283 20595 20599
refl 20587
law 20601
subst 20589 20265 20283 20600 20602
* 1 20268
= 20269 20604
refl 20266
law 20606
subst 20605 20265 20283 20600 20607
subst 20270 20587 20284 20603 20608
subst 20270 20284 20278 20513 20609
subst 20270 20278 20267 20586 20610
+ 20269 1204
+ 20612 1
= 20613 20213
imp 20614 89
all 20615
imp 20616 89
+ 364 792
* 20618 20618
+ 20619 5
+ 20620 1
= 20621 135
imp 20622 89
all 20623
imp 20624 89
+ 20619 1
= 20626 112
imp 20627 89
all 20628
imp 20629 89
imp 20625 20630
+ 512 792
* 20632 20632
+ 20633 5
+ 20634 1
= 20635 18
imp 20636 89
all 20637
imp 20638 89
+ 20633 1
= 20640 17
imp 20641 89
all 20642
imp 20643 89
imp 20639 20644
all 20645
spec 166 20266 4882
spec 20646 5 20647
spec 20631 1204 20648
+ 20619 1204
+ 20650 1
= 20651 5
imp 20652 89
all 20653
imp 20654 89
= 1 20213
refl 4368
law 20657
subst 20656 4368 1 4882 20658
+ 739 1204
= 169 20660
imp 20661 89
all 20662
imp 20663 89
imp 20664 4335
all 20665
all 20666
* 4644 5
s 20668
= 665 20669
imp 20670 89
all 20671
imp 20672 89
* 1 20669
+ 20674 112
= 17 20675
imp 20676 89
all 20677
imp 20678 89
imp 20679 89
imp 20673 20680
imp 20681 89
imp 20682 89
imp 20667 20683
imp 20684 89
imp 20685 89
imp 808 20686
imp 20687 89
imp 20688 89
all 20689
imp 20690 89
imp 20691 89
all 20692
imp 20693 89
imp 20694 20655
spec 4642 112 4882
spec 20695 1 20696
mp 20193 20697 4882
subst 20655 1 4368 20659 20698
mp 20617 20649 20699
subst 318 20266 20267 20611 20700
subst 20227 222 17 20264 20701
intro 20702
imp 4300 4377
imp 20704 89
imp 20705 89
imp 3573 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
imp 20711 89
all 20712
imp 20713 89
imp 20714 89
all 20715
imp 20716 89
imp 4180 4509
imp 20718 89
imp 20719 89
imp 4300 20720
imp 20721 89
imp 20722 89
imp 3573 20723
imp 20724 89
imp 20725 89
all 20726
imp 20727 89
imp 20728 89
all 20729
imp 20730 89
imp 20731 89
all 20732
imp 20733 89
= 20213 1
imp 20694 20735
imp 20734 20736
imp 16962 3884
imp 20738 89
imp 20739 89
imp 4300 20740
imp 20741 89
imp 20742 89
imp 3573 20743
imp 20744 89
imp 20745 89
all 20746
imp 20747 89
imp 20748 89
all 20749
imp 20750 89
imp 20751 89
all 20752
imp 20753 89
+ 1154 1204
= 169 20755
imp 20756 89
all 20757
imp 20758 89
imp 20759 4335
all 20760
all 20761
s 20158
* 20763 5
s 20764
= 665 20765
imp 20766 89
all 20767
imp 20768 89
* 1 20765
+ 20770 112
= 17 20771
imp 20772 89
all 20773
imp 20774 89
imp 20775 89
imp 20769 20776
imp 20777 89
imp 20778 89
imp 20762 20779
imp 20780 89
imp 20781 89
imp 808 20782
imp 20783 89
imp 20784 89
all 20785
imp 20786 89
imp 20787 89
all 20788
imp 20789 89
imp 20790 4369
imp 20754 20791
all 20792
spec 4373 112 4882
spec 20793 5 20794
spec 20737 1 20795
imp 19274 20720
imp 20797 89
imp 20798 89
imp 3573 20799
imp 20800 89
imp 20801 89
all 20802
imp 20803 89
imp 20804 89
all 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
= 20123 1
+ 51 19333
= 1 1204
= 1204 1
+ 19333 51
+ 19333 1
+ 51 216
= 20816 20817
spec 12698 51 12699
spec 20818 51 20819
s 19333
= 1 20815
= 20815 1
+ 19333 0
s 20824
= 20825 193
add0 19333
law 20827
refl 20825
law 20829
subst 20826 20824 19333 20828 20830
addS 19333 0
law 20832
subst 20823 20825 20821 20831 20833
refl 20815
law 20835
subst 20822 20815 20821 20834 20836
= 1204 193
refl 1204
law 20839
subst 20838 792 19333 19355 20840
subst 20814 20821 20815 20837 20841
subst 20814 20815 20812 20820 20842
subst 20813 1204 20812 20843 20840
+ 0 20812
spec 3 20812 4882
= 20123 2
refl 20123
law 20848
subst 20847 1204 20812 20843 20849
subst 20811 20845 20812 20846 20850
subst 20811 20812 1204 20844 20851
subst 20810 20123 1204 20852 4882
mp 20717 20796 20853
mp 20193 20854 4882
mp 4369 20703 20855
mp 20221 4882 20856
intro 20857
gen 20858
mp 20195 20215 20859
intro 20860
dne 20861
intro 20862
intro 20863
gen 20864
gen 20865
gen 20866
mp 20156 20157 20867
imp 20101 4004
imp 20869 89
imp 20870 89
imp 3573 20871
imp 20872 89
imp 20873 89
all 20874
imp 20875 89
imp 20876 89
all 20877
imp 20878 89
imp 20879 89
all 20880
imp 20881 89
imp 20882 4677
imp 18395 20883
all 20884
all 20885
imp 20119 20886
all 20887
+ 864 1204
s 20889
+ 20890 1
= 20891 3575
imp 20892 89
all 20893
imp 20894 89
+ 3580 20889
= 112 20896
imp 20897 89
all 20898
imp 20899 89
imp 20900 89
imp 20895 20901
imp 20902 89
imp 20903 3703
imp 20904 89
imp 20905 89
imp 3573 20906
imp 20907 89
imp 20908 89
all 20909
imp 20910 89
imp 20911 89
all 20912
imp 20913 89
imp 20914 89
all 20915
imp 20916 89
imp 20917 4677
imp 7146 20918
all 20919
all 20920
ind 20119
+ 20166 1
= 20923 3575
imp 20924 89
all 20925
imp 20926 89
+ 3580 4596
= 112 20928
imp 20929 89
all 20930
imp 20931 89
imp 20932 89
imp 20927 20933
imp 20934 89
imp 20935 3744
imp 20936 89
imp 20937 89
imp 3573 20938
imp 20939 89
imp 20940 89
all 20941
imp 20942 89
imp 20943 89
all 20944
imp 20945 89
imp 20946 89
all 20947
imp 20948 89
imp 4657 3744
imp 20950 89
imp 20951 89
imp 3573 20952
imp 20953 89
imp 20954 89
all 20955
imp 20956 89
imp 20957 89
all 20958
imp 20959 89
imp 20960 89
all 20961
imp 20962 89
= 20217 5
imp 20964 89
all 20965
imp 20966 89
imp 20963 20967
imp 16156 20968
+ 20763 1
= 20970 3575
imp 20971 89
all 20972
imp 20973 89
+ 3580 20158
= 112 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
imp 20974 20980
imp 20981 89
imp 20982 3744
imp 20983 89
imp 20984 89
imp 3573 20985
imp 20986 89
imp 20987 89
all 20988
imp 20989 89
imp 20990 89
all 20991
imp 20992 89
imp 20993 89
all 20994
imp 20995 89
imp 20996 4677
imp 18436 20997
all 20998
s 20660
+ 21000 1
= 21001 3575
imp 21002 89
all 21003
imp 21004 89
+ 3580 20660
= 112 21006
imp 21007 89
all 21008
imp 21009 89
imp 21010 89
imp 21005 21011
imp 21012 89
imp 21013 3833
imp 21014 89
imp 21015 89
imp 3573 21016
imp 21017 89
imp 21018 89
all 21019
imp 21020 89
imp 21021 89
all 21022
imp 21023 89
imp 21024 89
all 21025
imp 21026 89
imp 21027 4677
imp 18467 21028
all 21029
all 21030
spec 21031 51 4882
spec 20999 5 21032
spec 20969 1 21033
mp 16139 21034 18506
s 20166
+ 21036 1
= 21037 3575
imp 21038 89
all 21039
imp 21040 89
+ 3580 20166
= 112 21042
imp 21043 89
all 21044
imp 21045 89
imp 21046 89
imp 21041 21047
imp 21048 89
imp 21049 3703
imp 21050 89
imp 21051 89
imp 3573 21052
imp 21053 89
imp 21054 89
all 21055
imp 21056 89
imp 21057 89
all 21058
imp 21059 89
imp 21060 89
all 21061
imp 21062 89
s 4644
+ 21064 1
= 21065 3575
imp 21066 89
all 21067
imp 21068 89
+ 3580 4644
= 112 21070
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
imp 21069 21075
imp 21076 89
imp 21077 3703
imp 21078 89
imp 21079 89
imp 3573 21080
imp 21081 89
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
imp 21088 89
all 21089
imp 21090 89
imp 21091 20963
spec 3760 20213 4882
spec 21092 1 21093
imp 19274 7132
imp 21095 89
imp 21096 89
imp 3573 21097
imp 21098 89
imp 21099 89
all 21100
imp 21101 89
imp 21102 89
all 21103
imp 21104 89
imp 21105 89
all 21106
imp 21107 89
+ 168 1204
s 20213
+ 222 1204
= 21111 1
+ 51 17
+ 51 21113
+ 51 21114
+ 51 21115
+ 112 1204
s 21117
= 1 21118
= 21118 1
+ 21115 51
+ 51 20283
+ 21122 51
= 21123 1
+ 21114 51
+ 51 21125
+ 20283 51
+ 51 21127
= 21128 216
= 21127 1
+ 21113 51
+ 51 21131
+ 51 20518
= 21133 216
= 20518 1
+ 17 51
+ 51 21136
= 20522 216
+ 1 112
= 113 21139
spec 15 17 4882
spec 21140 51 21141
refl 21137
law 21143
subst 21138 21136 21113 21142 21144
+ 20282 1
+ 51 113
= 21146 21147
spec 12698 17 12699
spec 21148 51 21149
subst 21135 21137 21114 21145 21150
refl 21132
law 21152
subst 21134 21131 21114 21151 21153
+ 20283 1
+ 51 21146
= 21155 21156
spec 12698 21113 12699
spec 21157 51 21158
subst 21130 21132 21115 21154 21159
refl 21126
law 21161
subst 21129 21125 21115 21160 21162
+ 21122 1
+ 51 21155
= 21164 21165
spec 12698 21114 12699
spec 21166 51 21167
subst 21124 21126 21116 21163 21168
s 21115
= 1 21123
+ 21115 0
s 21172
+ 21122 0
s 21174
= 21175 193
add0 21115
law 21177
refl 21173
law 21179
subst 21176 21172 21115 21178 21180
addS 21115 0
law 21182
subst 21124 21173 21170 21181 21183
refl 21121
law 21185
subst 21171 21121 21170 21184 21186
= 21118 193
= 21117 1
+ 17 20812
+ 112 20812
= 21191 1
+ 17 19333
+ 51 21193
+ 51 20591
= 21195 216
= 20591 1
+ 112 216
= 21198 21147
+ 127 8
+ 5 128
= 21200 21201
all 21202
spec 34 17 4882
spec 21203 51 21204
spec 21199 51 21205
subst 21197 21137 21114 21145 21206
refl 21194
law 21208
subst 21196 21193 21114 21207 21209
spec 21199 19333 21205
subst 21192 21194 21115 21210 21211
= 21117 113
refl 20213
law 21214
subst 21213 1204 20812 20843 21215
subst 21189 21190 21115 21212 21216
refl 21110
law 21218
subst 21188 20213 21115 21217 21219
subst 21120 21170 21121 21187 21220
subst 21120 21121 21116 21169 21221
subst 21119 21110 21116 21222 21219
+ 21113 20812
+ 20282 20812
= 21225 1
+ 51 21190
+ 51 21191
= 21228 216
refl 21227
law 21230
subst 21229 21190 21115 21212 21231
spec 21148 20812 21149
subst 21226 21227 21116 21232 21233
+ 21113 1204
+ 20282 1204
= 21236 21146
refl 21235
law 21238
subst 21237 1204 20812 20843 21239
+ 1 1204
= 21111 21241
= 222 1
= 1 20521
= 20521 1
+ 17 0
s 21246
= 20557 193
add0 17
law 21249
refl 21247
law 21251
subst 21248 21246 17 21250 21252
addS 17 0
law 21254
subst 21245 21247 168 21253 21255
refl 21136
law 21257
subst 21244 21136 168 21256 21258
subst 21243 21136 21113 21142 21259
refl 21109
law 21261
subst 21242 168 21113 21260 21262
subst 21112 21235 21224 21240 21263
subst 21112 21224 21116 21234 21264
subst 21112 21116 21110 21223 21265
subst 21108 21109 21110 21266 4882
mp 21063 21094 21267
mp 20949 21035 21268
intro 21269
intro 21270
gen 21271
gen 21272
mp 20921 20922 21273
s 21000
+ 21275 1
= 21276 3575
imp 21277 89
all 21278
imp 21279 89
+ 3580 21000
= 112 21281
imp 21282 89
all 21283
imp 21284 89
imp 21285 89
imp 21280 21286
imp 21287 89
imp 21288 4200
imp 21289 89
imp 21290 89
imp 3573 21291
imp 21292 89
imp 21293 89
all 21294
imp 21295 89
imp 21296 89
all 21297
imp 21298 89
imp 21299 89
all 21300
imp 21301 89
imp 21013 16893
imp 21303 89
imp 21304 89
imp 3573 21305
imp 21306 89
imp 21307 89
all 21308
imp 21309 89
imp 21310 89
all 21311
imp 21312 89
imp 21313 89
all 21314
imp 21315 89
imp 21316 89
imp 21302 21317
imp 21318 89
imp 21319 89
all 21320
s 20763
+ 21322 1
= 21323 3575
imp 21324 89
all 21325
imp 21326 89
+ 3580 20763
= 112 21328
imp 21329 89
all 21330
imp 21331 89
imp 21332 89
imp 21327 21333
imp 21334 89
imp 21335 9840
imp 21336 89
imp 21337 89
imp 3573 21338
imp 21339 89
imp 21340 89
all 21341
imp 21342 89
imp 21343 89
all 21344
imp 21345 89
imp 21346 89
all 21347
imp 21348 89
imp 21288 18218
imp 21350 89
imp 21351 89
imp 3573 21352
imp 21353 89
imp 21354 89
all 21355
imp 21356 89
imp 21357 89
all 21358
imp 21359 89
imp 21360 89
all 21361
imp 21362 89
s 20755
s 21364
+ 21365 1
= 21366 3575
imp 21367 89
all 21368
imp 21369 89
+ 3580 21364
= 112 21371
imp 21372 89
all 21373
imp 21374 89
imp 21375 89
imp 21370 21376
imp 21377 89
imp 21378 16965
imp 21379 89
imp 21380 89
imp 3573 21381
imp 21382 89
imp 21383 89
all 21384
imp 21385 89
imp 21386 89
all 21387
imp 21388 89
imp 21389 89
all 21390
imp 21391 89
+ 21364 1
= 21393 3575
imp 21394 89
all 21395
imp 21396 89
+ 3580 20755
= 112 21398
imp 21399 89
all 21400
imp 21401 89
imp 21402 89
imp 21397 21403
imp 21404 89
imp 21405 3887
imp 21406 89
imp 21407 89
imp 3573 21408
imp 21409 89
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
all 21414
imp 21415 89
imp 21416 89
all 21417
imp 21418 89
imp 21419 89
imp 21392 21420
imp 21421 89
imp 21422 89
all 21423
imp 21424 89
imp 21363 21425
imp 21378 3790
imp 21427 89
imp 21428 89
imp 3573 21429
imp 21430 89
imp 21431 89
all 21432
imp 21433 89
imp 21434 89
all 21435
imp 21436 89
imp 21437 89
all 21438
imp 21439 89
+ 1216 1204
s 21441
s 21442
+ 21443 1
= 21444 3575
imp 21445 89
all 21446
imp 21447 89
+ 3580 21442
= 112 21449
imp 21450 89
all 21451
imp 21452 89
imp 21453 89
imp 21448 21454
imp 21455 89
imp 21456 3833
imp 21457 89
imp 21458 89
imp 3573 21459
imp 21460 89
imp 21461 89
all 21462
imp 21463 89
imp 21464 89
all 21465
imp 21466 89
imp 21467 89
all 21468
imp 21469 89
+ 21442 1
= 21471 3575
imp 21472 89
all 21473
imp 21474 89
+ 3580 21441
= 112 21476
imp 21477 89
all 21478
imp 21479 89
imp 21480 89
imp 21475 21481
imp 21482 89
imp 21483 3887
imp 21484 89
imp 21485 89
imp 3573 21486
imp 21487 89
imp 21488 89
all 21489
imp 21490 89
imp 21491 89
all 21492
imp 21493 89
imp 21494 89
all 21495
imp 21496 89
imp 21497 89
imp 21470 21498
imp 21499 89
imp 21500 89
all 21501
imp 21502 89
imp 21440 21503
all 21504
spec 3910 4604 4882
spec 21505 112 21506
spec 21426 5 21507
imp 19274 9869
imp 21509 89
imp 21510 89
imp 3573 21511
imp 21512 89
imp 21513 89
all 21514
imp 21515 89
imp 21516 89
all 21517
imp 21518 89
imp 21519 89
all 21520
imp 21521 89
+ 561 1204
+ 563 1204
= 21524 1
+ 51 20285
+ 51 21526
= 1 4340
= 4340 1
+ 21526 51
+ 51 12655
+ 51 21531
+ 21532 51
= 21533 1
+ 20285 51
+ 51 21535
+ 21531 51
+ 51 21537
= 21538 216
= 21537 1
+ 51 20519
+ 12655 51
+ 51 21542
= 21543 216
= 21542 1
+ 51 12712
= 21546 216
refl 20523
law 21548
subst 21547 12707 12652 12711 21549
spec 12786 51 12787
subst 21545 20523 20285 21550 21551
refl 21541
law 21553
subst 21544 20519 20285 21552 21554
+ 21531 1
+ 51 12785
= 21556 21557
spec 12698 12652 12699
spec 21558 51 21559
subst 21540 21541 21526 21555 21560
refl 21536
law 21562
subst 21539 21535 21526 21561 21563
+ 21532 1
+ 51 21556
= 21565 21566
spec 12698 20285 12699
spec 21567 51 21568
subst 21534 21536 21527 21564 21569
s 21526
= 1 21533
+ 21526 0
s 21573
+ 21532 0
s 21575
= 21576 193
add0 21526
law 21578
refl 21574
law 21580
subst 21577 21573 21526 21579 21581
addS 21526 0
law 21583
subst 21534 21574 21571 21582 21584
refl 21530
law 21586
subst 21572 21530 21571 21585 21587
= 4340 193
= 4339 1
+ 127 20812
+ 364 20812
= 21592 1
+ 51 20592
+ 364 19333
+ 51 21595
= 21596 216
= 21595 1
spec 12774 51 12780
subst 21598 20523 20285 21550 21599
refl 21594
law 21601
subst 21597 20592 20285 21600 21602
spec 12774 19333 12780
subst 21593 21594 21526 21603 21604
= 4339 4786
refl 4604
law 21607
subst 21606 1204 20812 20843 21608
subst 21590 21591 21526 21605 21609
refl 4605
law 21611
subst 21589 4604 21526 21610 21612
subst 21529 21571 21530 21588 21613
subst 21529 21530 21527 21570 21614
subst 21528 4605 21527 21615 21612
+ 12652 20812
+ 12655 20812
= 21618 1
+ 51 21591
+ 51 21592
= 21621 216
refl 21620
law 21623
subst 21622 21591 21526 21605 21624
spec 12786 20812 12787
subst 21619 21620 21527 21625 21626
+ 12652 1204
+ 12655 1204
= 21629 12785
refl 21628
law 21631
subst 21630 1204 20812 20843 21632
= 21524 21241
refl 21523
law 21635
subst 21634 561 12652 12731 21636
subst 21525 21628 21617 21633 21637
subst 21525 21617 21527 21627 21638
subst 21525 21527 4605 21616 21639
subst 21522 21523 4605 21640 4882
mp 21349 21508 21641
* 561 561
+ 21643 1
= 21644 112
imp 21645 89
all 21646
imp 21647 89
imp 21405 3833
imp 21649 89
imp 21650 89
imp 3573 21651
imp 21652 89
imp 21653 89
all 21654
imp 21655 89
imp 21656 89
all 21657
imp 21658 89
imp 21659 89
all 21660
imp 21661 89
imp 21662 89
all 21663
imp 21483 3622
imp 21665 89
imp 21666 89
imp 3573 21667
imp 21668 89
imp 21669 89
all 21670
imp 21671 89
imp 21672 89
all 21673
imp 21674 89
imp 21675 89
all 21676
imp 21677 89
imp 21678 89
all 21679
imp 21680 89
spec 4028 4339 4882
spec 21681 5 21682
* 563 563
+ 21684 1
= 21685 127
imp 21686 89
all 21687
imp 21688 89
= 21685 5
imp 21690 89
all 21691
imp 21692 89
+ 4684 1
= 21694 17
imp 21695 89
all 21696
imp 21697 89
= 21694 5
imp 21699 89
all 21700
imp 21701 89
imp 108 21702
imp 21698 21703
* 1091 1091
+ 21705 1
= 21706 17
imp 21707 89
all 21708
imp 21709 89
= 21706 5
imp 21711 89
all 21712
imp 21713 89
imp 108 21714
imp 21710 21715
all 21716
spec 125 21643 4882
spec 21717 1 21718
spec 21704 112 21719
imp 4137 7620
imp 21721 89
imp 21722 89
imp 16560 21723
imp 21724 89
imp 21725 89
imp 3573 21726
imp 21727 89
imp 21728 89
all 21729
imp 21730 89
imp 21731 89
all 21732
imp 21733 89
imp 21734 89
all 21735
imp 21736 89
imp 21483 4140
imp 21738 89
imp 21739 89
imp 3573 21740
imp 21741 89
imp 21742 89
all 21743
imp 21744 89
imp 21745 89
all 21746
imp 21747 89
imp 21748 89
all 21749
imp 21750 89
imp 21751 21702
imp 21737 21752
imp 17885 4183
imp 21754 89
imp 21755 89
imp 3573 21756
imp 21757 89
imp 21758 89
all 21759
imp 21760 89
imp 21761 89
all 21762
imp 21763 89
imp 21764 89
all 21765
imp 21766 89
+ 1453 1204
s 21768
+ 21769 1
= 21770 3575
imp 21771 89
all 21772
imp 21773 89
+ 3580 21768
= 112 21775
imp 21776 89
all 21777
imp 21778 89
imp 21779 89
imp 21774 21780
imp 21781 89
imp 21782 4200
imp 21783 89
imp 21784 89
imp 3573 21785
imp 21786 89
imp 21787 89
all 21788
imp 21789 89
imp 21790 89
all 21791
imp 21792 89
imp 21793 89
all 21794
imp 21795 89
imp 21796 4677
imp 21767 21797
all 21798
imp 17928 3961
imp 21800 89
imp 21801 89
imp 3573 21802
imp 21803 89
imp 21804 89
all 21805
imp 21806 89
imp 21807 89
all 21808
imp 21809 89
imp 21810 89
all 21811
imp 21812 89
+ 2085 1204
s 21814
+ 21815 1
= 21816 3575
imp 21817 89
all 21818
imp 21819 89
+ 3580 21814
= 112 21821
imp 21822 89
all 21823
imp 21824 89
imp 21825 89
imp 21820 21826
imp 21827 89
imp 21828 3833
imp 21829 89
imp 21830 89
imp 3573 21831
imp 21832 89
imp 21833 89
all 21834
imp 21835 89
imp 21836 89
all 21837
imp 21838 89
imp 21839 89
all 21840
imp 21841 89
imp 21842 4677
imp 21813 21843
all 21844
all 21845
spec 21846 17 4882
spec 21799 127 21847
spec 21753 1 21848
mp 18721 21849 4882
mp 21662 21850 4882
mp 21693 21720 21851
imp 21405 18690
imp 21853 89
imp 21854 89
imp 3573 21855
imp 21856 89
imp 21857 89
all 21858
imp 21859 89
imp 21860 89
all 21861
imp 21862 89
imp 21863 89
all 21864
imp 21865 89
imp 21483 4377
imp 21867 89
imp 21868 89
imp 3573 21869
imp 21870 89
imp 21871 89
all 21872
imp 21873 89
imp 21874 89
all 21875
imp 21876 89
imp 21877 89
all 21878
imp 21879 89
imp 21483 3833
imp 21881 89
imp 21882 89
imp 3573 21883
imp 21884 89
imp 21885 89
all 21886
imp 21887 89
imp 21888 89
all 21889
imp 21890 89
imp 21891 89
all 21892
imp 21893 89
imp 21894 108
imp 21880 21895
imp 132 21896
imp 21782 4183
imp 21898 89
imp 21899 89
imp 3573 21900
imp 21901 89
imp 21902 89
all 21903
imp 21904 89
imp 21905 89
all 21906
imp 21907 89
imp 21908 89
all 21909
imp 21910 89
imp 21782 4140
imp 21912 89
imp 21913 89
imp 3573 21914
imp 21915 89
imp 21916 89
all 21917
imp 21918 89
imp 21919 89
all 21920
imp 21921 89
imp 21922 89
all 21923
imp 21924 89
imp 21925 108
imp 21911 21926
imp 4790 21927
all 21928
= 4478 112
imp 21930 89
all 21931
imp 21932 89
imp 21828 20740
imp 21934 89
imp 21935 89
imp 3573 21936
imp 21937 89
imp 21938 89
all 21939
imp 21940 89
imp 21941 89
all 21942
imp 21943 89
imp 21944 89
all 21945
imp 21946 89
imp 21842 108
imp 21947 21948
imp 21933 21949
all 21950
all 21951
+ 2402 1204
s 21953
+ 21954 1
= 21955 3575
imp 21956 89
all 21957
imp 21958 89
+ 3580 21953
= 112 21960
imp 21961 89
all 21962
imp 21963 89
imp 21964 89
imp 21959 21965
imp 21966 89
imp 21967 4377
imp 21968 89
imp 21969 89
imp 3573 21970
imp 21971 89
imp 21972 89
all 21973
imp 21974 89
imp 21975 89
all 21976
imp 21977 89
imp 21978 89
all 21979
imp 21980 89
imp 21967 3833
imp 21982 89
imp 21983 89
imp 3573 21984
imp 21985 89
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
all 21993
imp 21994 89
imp 21995 108
imp 21981 21996
imp 132 21997
all 21998
all 21999
all 22000
spec 4412 4596 4882
spec 22001 17 22002
spec 21952 5 22003
spec 21929 1 22004
spec 21897 112 22005
imp 21378 20740
imp 22007 89
imp 22008 89
imp 3573 22009
imp 22010 89
imp 22011 89
all 22012
imp 22013 89
imp 22014 89
all 22015
imp 22016 89
imp 22017 89
all 22018
imp 22019 89
= 2078 4644
imp 22021 89
all 22022
imp 22023 89
= 4099 20763
imp 22025 89
all 22026
imp 22027 89
imp 9940 19087
imp 22029 89
imp 22030 89
imp 3573 22031
imp 22032 89
imp 22033 89
all 22034
imp 22035 89
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
imp 21456 17359
imp 22043 89
imp 22044 89
imp 3573 22045
imp 22046 89
imp 22047 89
all 22048
imp 22049 89
imp 22050 89
all 22051
imp 22052 89
imp 22053 89
all 22054
imp 22055 89
imp 22056 635
imp 22042 22057
imp 22028 22058
= 4484 21000
imp 22060 89
all 22061
imp 22062 89
imp 9981 19546
imp 22064 89
imp 22065 89
imp 3573 22066
imp 22067 89
imp 22068 89
all 22069
imp 22070 89
imp 22071 89
all 22072
imp 22073 89
imp 22074 89
all 22075
imp 22076 89
s 21769
+ 22078 1
= 22079 3575
imp 22080 89
all 22081
imp 22082 89
+ 3580 21769
= 112 22084
imp 22085 89
all 22086
imp 22087 89
imp 22088 89
imp 22083 22089
imp 22090 89
imp 22091 17484
imp 22092 89
imp 22093 89
imp 3573 22094
imp 22095 89
imp 22096 89
all 22097
imp 22098 89
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
all 22103
imp 22104 89
imp 22105 108
imp 22077 22106
imp 22063 22107
all 22108
= 4528 112
imp 22110 89
all 22111
imp 22112 89
imp 19418 20008
imp 22113 22114
all 22115
all 22116
spec 20046 864 20047
spec 22117 20166 22118
spec 22109 17 22119
spec 22059 5 22120
= 20889 20166
spec 22022 1204 4882
= 20087 1
+ 51 512
+ 51 22125
+ 51 22126
+ 51 22127
= 1 4644
= 4644 1
+ 22127 51
+ 51 19294
+ 22132 51
= 22133 1
+ 22126 51
+ 51 22135
+ 19294 51
+ 51 22137
= 22138 216
= 22137 1
+ 22125 51
+ 51 22141
+ 51 19297
= 22143 216
= 19297 1
+ 512 51
+ 51 22146
= 19300 216
+ 1 519
= 4473 22149
spec 15 512 4882
spec 22150 51 22151
refl 22147
law 22153
subst 22148 22146 22125 22152 22154
+ 12651 1
+ 51 4473
= 22156 22157
spec 12698 512 12699
spec 22158 51 22159
subst 22145 22147 22126 22155 22160
refl 22142
law 22162
subst 22144 22141 22126 22161 22163
+ 19294 1
+ 51 22156
= 22165 22166
spec 12698 22125 12699
spec 22167 51 22168
subst 22140 22142 22127 22164 22169
refl 22136
law 22171
subst 22139 22135 22127 22170 22172
+ 22132 1
+ 51 22165
= 22174 22175
spec 12698 22126 12699
spec 22176 51 22177
subst 22134 22136 22128 22173 22178
s 22127
= 1 22133
+ 22127 0
s 22182
+ 22132 0
s 22184
= 22185 193
add0 22127
law 22187
refl 22183
law 22189
subst 22186 22182 22127 22188 22190
addS 22127 0
law 22192
subst 22134 22183 22180 22191 22193
refl 22131
law 22195
subst 22181 22131 22180 22194 22196
= 4644 193
= 4315 1
+ 512 20812
+ 519 20812
= 22201 1
+ 512 19333
+ 51 22203
+ 51 19334
= 22205 216
= 19334 1
+ 519 216
= 22208 22157
+ 690 8
+ 5 12669
= 22210 22211
all 22212
spec 34 512 4882
spec 22213 51 22214
spec 22209 51 22215
subst 22207 22147 22126 22155 22216
refl 22204
law 22218
subst 22206 22203 22126 22217 22219
spec 22209 19333 22215
subst 22202 22204 22127 22220 22221
= 4315 4473
refl 4596
law 22224
subst 22223 1204 20812 20843 22225
subst 22199 22200 22127 22222 22226
refl 20166
law 22228
subst 22198 4596 22127 22227 22229
subst 22130 22180 22131 22197 22230
subst 22130 22131 22128 22179 22231
subst 22129 20166 22128 22232 22229
+ 22125 20812
+ 12651 20812
= 22235 1
+ 51 22200
+ 51 22201
= 22238 216
refl 22237
law 22240
subst 22239 22200 22127 22222 22241
spec 22158 20812 22159
subst 22236 22237 22128 22242 22243
+ 22125 1204
+ 12651 1204
= 22246 22156
refl 22245
law 22248
subst 22247 1204 20812 20843 22249
= 20087 21241
= 1091 1
= 1 12738
= 12738 1
+ 512 0
s 22255
= 12744 193
add0 512
law 22258
refl 22256
law 22260
subst 22257 22255 512 22259 22261
addS 512 0
law 22263
subst 22254 22256 864 22262 22264
refl 22146
law 22266
subst 22253 22146 864 22265 22267
subst 22252 22146 22125 22152 22268
refl 20889
law 22270
subst 22251 864 22125 22269 22271
subst 22124 22245 22234 22250 22272
subst 22124 22234 22128 22244 22273
subst 22124 22128 20166 22233 22274
mp 22122 22123 22275
intro 22276
mp 22024 22121 22277
mp 18829 22278 4882
mp 22020 22279 4882
mp 117 22006 22280
mp 21662 22281 4882
mp 21866 22282 4882
mp 363 21852 22283
mp 21689 4882 22284
intro 22285
gen 22286
mp 21664 21683 22287
intro 22288
dne 22289
intro 22290
mp 21316 4882 4882
intro 22292
intro 22293
mp 21318 4882 22294
intro 22295
dne 22296
mp 21316 22291 22297
intro 22298
mp 21302 4882 4882
intro 22300
intro 22301
mp 21318 4882 22302
intro 22303
dne 22304
mp 21302 22299 22305
intro 22306
mp 21319 22307 4882
mp 21648 4882 22308
intro 22309
gen 22310
mp 21321 21642 22311
intro 22312
dne 22313
intro 22314
mp 16907 22315 18870
intro 22316
mp 16890 22317 18878
intro 22318
mp 16910 22319 4882
mp 20221 4882 22320
intro 22321
gen 22322
mp 16912 18590 22323
intro 22324
dne 22325
intro 22326
intro 22327
gen 22328
gen 22329
intro 22330
gen 22331
mp 20888 21274 22332
intro 22333
gen 22334
mp 20122 20868 22335
mp 4683 4882 22336
imp 4154 89
all 22338
imp 18215 89
all 22340
imp 22341 89
spec 4028 112 4882
spec 22342 17 22343
s 21684
+ 22345 1
= 22346 3590
imp 22347 89
all 22348
imp 22349 89
+ 3595 21684
= 112 22351
imp 22352 89
all 22353
imp 22354 89
imp 22355 89
imp 22350 22356
imp 22357 89
imp 22358 3619
imp 22359 89
imp 22360 89
imp 4496 22361
imp 22362 89
imp 22363 89
imp 3573 22364
imp 22365 89
imp 22366 89
all 22367
imp 22368 89
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
all 22376
* 193 193
spec 18931 22378 18932
imp 21405 16965
imp 22380 89
imp 22381 89
imp 3573 22382
imp 22383 89
imp 22384 89
all 22385
imp 22386 89
imp 22387 89
all 22388
imp 22389 89
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
all 22394
spec 21681 127 21682
+ 1453 792
s 22397
+ 22398 1
= 22399 3575
imp 22400 89
all 22401
imp 22402 89
+ 3580 22397
= 112 22404
imp 22405 89
all 22406
imp 22407 89
imp 22408 89
imp 22403 22409
imp 22410 89
imp 22411 3833
imp 22412 89
imp 22413 89
imp 3573 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
imp 22419 89
all 22420
imp 22421 89
imp 22422 89
all 22423
imp 22424 89
imp 22425 89
all 22426
+ 2085 792
s 22428
+ 22429 1
= 22430 3575
imp 22431 89
all 22432
imp 22433 89
+ 3580 22428
= 112 22435
imp 22436 89
all 22437
imp 22438 89
imp 22439 89
imp 22434 22440
imp 22441 89
imp 22442 3622
imp 22443 89
imp 22444 89
imp 3573 22445
imp 22446 89
imp 22447 89
all 22448
imp 22449 89
imp 22450 89
all 22451
imp 22452 89
imp 22453 89
all 22454
imp 22455 89
imp 22456 89
all 22457
imp 22458 89
spec 4028 19292 4882
spec 22459 5 22460
= 2078 512
imp 22462 89
all 22463
imp 22464 89
= 4099 364
imp 22466 89
all 22467
imp 22468 89
* 3314 3314
s 22470
+ 22471 1
= 22472 21684
imp 22473 89
all 22474
imp 22475 89
= 2078 127
imp 22477 89
all 22478
imp 22479 89
= 21685 112
imp 22481 89
all 22482
imp 22483 89
imp 21782 19385
imp 22485 89
imp 22486 89
imp 3573 22487
imp 22488 89
imp 22489 89
all 22490
imp 22491 89
imp 22492 89
all 22493
imp 22494 89
imp 22495 89
all 22496
imp 22497 89
= 128 512
imp 22499 89
all 22500
imp 22501 89
= 4786 5
imp 22503 89
all 22504
imp 22505 89
= 4099 5
imp 22507 89
all 22508
imp 22509 89
imp 22506 22510
imp 22469 22511
= 4484 17
imp 22513 89
all 22514
imp 22515 89
imp 108 12037
imp 22516 22517
all 22518
spec 125 864 4882
spec 22519 112 22520
spec 22512 364 22521
mp 22480 22522 4882
= 25 512
imp 22524 89
all 22525
imp 22526 89
imp 121 22506
imp 18983 22528
= 4478 17
imp 22530 89
all 22531
imp 22532 89
imp 108 19040
imp 22533 22534
all 22535
spec 125 112 4882
spec 22536 5 22537
spec 22529 364 22538
mp 4754 22539 4882
= 8 512
imp 22541 89
all 22542
imp 22543 89
imp 108 635
imp 4754 22545
all 22546
spec 125 5 4882
spec 22547 1 22548
spec 123 364 22549
mp 108 22550 4882
imp 17481 7620
imp 22552 89
imp 22553 89
imp 22091 22554
imp 22555 89
imp 22556 89
imp 3573 22557
imp 22558 89
imp 22559 89
all 22560
imp 22561 89
imp 22562 89
all 22563
imp 22564 89
imp 22565 89
all 22566
imp 22567 89
imp 21828 19151
imp 22569 89
imp 22570 89
imp 3573 22571
imp 22572 89
imp 22573 89
all 22574
imp 22575 89
imp 22576 89
all 22577
imp 22578 89
imp 22579 89
all 22580
imp 22581 89
s 21815
+ 22583 1
= 22584 3575
imp 22585 89
all 22586
imp 22587 89
+ 3580 21815
= 112 22589
imp 22590 89
all 22591
imp 22592 89
imp 22593 89
imp 22588 22594
imp 22595 89
imp 22596 19194
imp 22597 89
imp 22598 89
imp 3573 22599
imp 22600 89
imp 22601 89
all 22602
imp 22603 89
imp 22604 89
all 22605
imp 22606 89
imp 22607 89
all 22608
imp 22609 89
imp 22610 108
imp 22582 22611
imp 10242 3884
imp 22613 89
imp 22614 89
imp 21967 22615
imp 22616 89
imp 22617 89
imp 3573 22618
imp 22619 89
imp 22620 89
all 22621
imp 22622 89
imp 22623 89
all 22624
imp 22625 89
imp 22626 89
all 22627
imp 22628 89
s 21954
+ 22630 1
= 22631 3575
imp 22632 89
all 22633
imp 22634 89
+ 3580 21954
= 112 22636
imp 22637 89
all 22638
imp 22639 89
imp 22640 89
imp 22635 22641
imp 22642 89
imp 22643 19764
imp 22644 89
imp 22645 89
imp 3573 22646
imp 22647 89
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
imp 22657 108
imp 22629 22658
all 22659
+ 2880 1204
s 22661
+ 22662 1
= 22663 3575
imp 22664 89
all 22665
imp 22666 89
+ 3580 22661
= 112 22668
imp 22669 89
all 22670
imp 22671 89
imp 22672 89
imp 22667 22673
imp 22674 89
imp 22675 4452
imp 22676 89
imp 22677 89
imp 3573 22678
imp 22679 89
imp 22680 89
all 22681
imp 22682 89
imp 22683 89
all 22684
imp 22685 89
imp 22686 89
all 22687
imp 22688 89
s 22662
+ 22690 1
= 22691 3575
imp 22692 89
all 22693
imp 22694 89
+ 3580 22662
= 112 22696
imp 22697 89
all 22698
imp 22699 89
imp 22700 89
imp 22695 22701
imp 22702 89
imp 22703 3833
imp 22704 89
imp 22705 89
imp 3573 22706
imp 22707 89
imp 22708 89
all 22709
imp 22710 89
imp 22711 89
all 22712
imp 22713 89
imp 22714 89
all 22715
imp 22716 89
imp 22717 108
imp 22689 22718
all 22719
all 22720
spec 4471 20158 4882
spec 22721 519 22722
spec 22660 1 22723
spec 22612 364 22724
mp 22498 22725 4882
imp 19191 10047
imp 22727 89
imp 22728 89
imp 19274 22729
imp 22730 89
imp 22731 89
imp 3573 22732
imp 22733 89
imp 22734 89
all 22735
imp 22736 89
imp 22737 89
all 22738
imp 22739 89
imp 22740 89
all 22741
imp 22742 89
+ 690 4287
+ 739 4287
= 22745 1
+ 51 12654
+ 51 22747
+ 51 22748
= 1 21000
= 21000 1
+ 22748 51
+ 51 739
+ 51 22753
+ 51 22754
+ 22755 51
= 22756 1
+ 22747 51
+ 51 22758
+ 22754 51
+ 51 22760
= 22761 216
= 22760 1
+ 51 19298
+ 22753 51
+ 51 22765
= 22766 216
= 22765 1
+ 739 51
+ 51 22769
= 22770 216
+ 1 739
= 12681 22772
spec 15 690 4882
spec 22773 51 22774
refl 19301
law 22776
subst 22771 12740 12654 22775 22777
+ 22753 1
+ 51 12681
= 22779 22780
spec 12698 690 12699
spec 22781 51 22782
subst 22768 19301 22747 22778 22783
refl 22764
law 22785
subst 22767 19298 22747 22784 22786
+ 22754 1
+ 51 22779
= 22788 22789
spec 12698 12654 12699
spec 22790 51 22791
subst 22763 22764 22748 22787 22792
refl 22759
law 22794
subst 22762 22758 22748 22793 22795
+ 22755 1
+ 51 22788
= 22797 22798
spec 12698 22747 12699
spec 22799 51 22800
subst 22757 22759 22749 22796 22801
s 22748
= 1 22756
+ 22748 0
s 22805
+ 22755 0
s 22807
= 22808 193
add0 22748
law 22810
refl 22806
law 22812
subst 22809 22805 22748 22811 22813
addS 22748 0
law 22815
subst 22757 22806 22803 22814 22816
refl 22752
law 22818
subst 22804 22752 22803 22817 22819
= 21000 193
= 20660 1
+ 690 20812
+ 739 20812
= 22824 1
+ 51 19335
+ 739 19333
+ 51 22827
= 22828 216
= 22827 1
+ 739 216
= 22831 22780
+ 1154 8
+ 5 19849
= 22833 22834
all 22835
spec 34 690 4882
spec 22836 51 22837
spec 22832 51 22838
subst 22830 19301 22747 22778 22839
refl 22826
law 22841
subst 22829 19335 22747 22840 22842
spec 22832 19333 22838
subst 22825 22826 22748 22843 22844
= 20660 12681
refl 20158
law 22847
subst 22846 1204 20812 20843 22848
subst 22822 22823 22748 22845 22849
refl 20763
law 22851
subst 22821 20158 22748 22850 22852
subst 22751 22803 22752 22820 22853
subst 22751 22752 22749 22802 22854
subst 22750 20763 22749 22855 22852
+ 51 20812
+ 690 22857
+ 739 22857
= 22859 1
+ 51 22823
+ 51 22824
= 22862 216
refl 22861
law 22864
subst 22863 22823 22748 22845 22865
spec 22832 20812 22838
subst 22860 22861 22749 22866 22867
= 22745 12681
= 4287 1
+ 20812 51
= 22871 1
+ 51 20815
= 22873 216
refl 22873
law 22875
subst 22874 20815 20812 20820 22876
+ 20812 1
+ 51 20816
= 22878 22879
spec 12698 19333 12699
spec 22880 51 22881
subst 22872 22873 22857 22877 22882
s 20812
= 1 22871
+ 20812 0
s 22886
= 22887 193
add0 20812
law 22889
refl 22887
law 22891
subst 22888 22886 20812 22890 22892
addS 20812 0
law 22894
subst 22872 22887 22884 22893 22895
refl 22871
law 22897
subst 22885 22871 22884 22896 22898
= 4287 193
refl 4287
law 22901
subst 22900 1204 20812 20843 22902
subst 22870 22884 22871 22899 22903
subst 22870 22871 22857 22883 22904
refl 22744
law 22906
subst 22869 4287 22857 22905 22907
subst 22746 22858 22749 22868 22908
subst 22746 22749 20763 22856 22909
subst 22743 22744 20763 22910 4882
mp 22568 22726 22911
mp 22544 22551 22912
mp 22527 22540 22913
mp 22502 22523 22914
intro 22915
imp 19274 19151
imp 22917 89
imp 22918 89
imp 3573 22919
imp 22920 89
imp 22921 89
all 22922
imp 22923 89
imp 22924 89
all 22925
imp 22926 89
imp 22927 89
all 22928
imp 22929 89
+ 739 792
s 22931
= 22932 1
= 1 20660
subst 22934 20158 22748 22850 22848
s 22747
= 1 22760
+ 22747 0
s 22938
+ 22754 0
s 22940
= 22941 193
add0 22747
law 22943
refl 22939
law 22945
subst 22942 22938 22747 22944 22946
addS 22747 0
law 22948
subst 22763 22939 22936 22947 22949
refl 22758
law 22951
subst 22937 22758 22936 22950 22952
= 22932 193
= 22931 1
= 22931 12681
refl 4555
law 22957
subst 22956 792 19333 19355 22958
subst 22955 19335 22747 22840 22959
refl 4556
law 22961
subst 22954 4555 22747 22960 22962
subst 22933 22936 22758 22953 22963
subst 22933 22758 22748 22793 22964
subst 22933 22748 20158 22935 22965
s 22398
+ 22967 1
= 22968 3575
imp 22969 89
all 22970
imp 22971 89
+ 3580 22398
= 112 22973
imp 22974 89
all 22975
imp 22976 89
imp 22977 89
imp 22972 22978
imp 22979 89
imp 22980 19368
imp 22981 89
imp 22982 89
imp 3573 22983
imp 22984 89
imp 22985 89
all 22986
imp 22987 89
imp 22988 89
all 22989
imp 22990 89
imp 22991 89
all 22992
imp 22993 89
s 22429
+ 22995 1
= 22996 3575
imp 22997 89
all 22998
imp 22999 89
+ 3580 22429
= 112 23001
imp 23002 89
all 23003
imp 23004 89
imp 23005 89
imp 23000 23006
imp 23007 89
imp 19191 7190
imp 23009 89
imp 23010 89
imp 23008 23011
imp 23012 89
imp 23013 89
imp 3573 23014
imp 23015 89
imp 23016 89
all 23017
imp 23018 89
imp 23019 89
all 23020
imp 23021 89
imp 23022 89
all 23023
imp 23024 89
imp 22442 4140
imp 23026 89
imp 23027 89
imp 3573 23028
imp 23029 89
imp 23030 89
all 23031
imp 23032 89
imp 23033 89
all 23034
imp 23035 89
imp 23036 89
all 23037
imp 23038 89
imp 23008 19421
imp 23040 89
imp 23041 89
imp 3573 23042
imp 23043 89
imp 23044 89
all 23045
imp 23046 89
imp 23047 89
all 23048
imp 23049 89
imp 23050 89
all 23051
imp 23052 89
imp 23039 23053
imp 23025 23054
+ 2402 792
s 23056
s 23057
+ 23058 1
= 23059 3575
imp 23060 89
all 23061
imp 23062 89
+ 3580 23057
= 112 23064
imp 23065 89
all 23066
imp 23067 89
imp 23068 89
imp 23063 23069
imp 23070 89
imp 23071 19747
imp 23072 89
imp 23073 89
imp 3573 23074
imp 23075 89
imp 23076 89
all 23077
imp 23078 89
imp 23079 89
all 23080
imp 23081 89
imp 23082 89
all 23083
imp 23084 89
+ 23057 1
= 23086 3575
imp 23087 89
all 23088
imp 23089 89
+ 3580 23056
= 112 23091
imp 23092 89
all 23093
imp 23094 89
imp 23095 89
imp 23090 23096
imp 23097 89
imp 23098 3622
imp 23099 89
imp 23100 89
imp 3573 23101
imp 23102 89
imp 23103 89
all 23104
imp 23105 89
imp 23106 89
all 23107
imp 23108 89
imp 23109 89
all 23110
imp 23111 89
imp 10242 3619
imp 23113 89
imp 23114 89
imp 23071 23115
imp 23116 89
imp 23117 89
imp 3573 23118
imp 23119 89
imp 23120 89
all 23121
imp 23122 89
imp 23123 89
all 23124
imp 23125 89
imp 23126 89
all 23127
imp 23128 89
imp 23112 23129
imp 23085 23130
all 23131
+ 2880 792
s 23133
s 23134
+ 23135 1
= 23136 3575
imp 23137 89
all 23138
imp 23139 89
+ 3580 23134
= 112 23141
imp 23142 89
all 23143
imp 23144 89
imp 23145 89
imp 23140 23146
imp 23147 89
imp 23148 3961
imp 23149 89
imp 23150 89
imp 3573 23151
imp 23152 89
imp 23153 89
all 23154
imp 23155 89
imp 23156 89
all 23157
imp 23158 89
imp 23159 89
all 23160
imp 23161 89
+ 23134 1
= 23163 3575
imp 23164 89
all 23165
imp 23166 89
+ 3580 23133
= 112 23168
imp 23169 89
all 23170
imp 23171 89
imp 23172 89
imp 23167 23173
imp 23174 89
imp 23175 3622
imp 23176 89
imp 23177 89
imp 3573 23178
imp 23179 89
imp 23180 89
all 23181
imp 23182 89
imp 23183 89
all 23184
imp 23185 89
imp 23186 89
all 23187
imp 23188 89
imp 23148 4004
imp 23190 89
imp 23191 89
imp 3573 23192
imp 23193 89
imp 23194 89
all 23195
imp 23196 89
imp 23197 89
all 23198
imp 23199 89
imp 23200 89
all 23201
imp 23202 89
imp 23189 23203
imp 23162 23204
all 23205
all 23206
spec 4023 4555 4882
spec 23207 519 23208
spec 23132 17 23209
spec 23055 1 23210
imp 19274 23011
imp 23212 89
imp 23213 89
imp 3573 23214
imp 23215 89
imp 23216 89
all 23217
imp 23218 89
imp 23219 89
all 23220
imp 23221 89
imp 23222 89
all 23223
imp 23224 89
= 1 22932
subst 23226 4556 22748 22965 22962
subst 22822 22748 4556 23227 22850
subst 23225 20158 4556 23228 4882
mp 22994 23211 23229
mp 22425 23230 4882
subst 22930 4556 20158 22966 23231
mp 22498 22916 23232
intro 23233
= 12681 22931
imp 23235 89
all 23236
imp 23237 89
+ 1154 792
= 19849 23239
imp 23240 89
all 23241
imp 23242 89
imp 17928 4512
imp 23244 89
imp 23245 89
imp 3573 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
imp 23251 89
all 23252
imp 23253 89
imp 23254 89
all 23255
imp 23256 89
imp 23039 121
imp 23257 23258
imp 23243 23259
+ 1216 792
= 19890 23261
imp 23262 89
all 23263
imp 23264 89
imp 19464 4183
imp 23266 89
imp 23267 89
imp 3573 23268
imp 23269 89
imp 23270 89
all 23271
imp 23272 89
imp 23273 89
all 23274
imp 23275 89
imp 23276 89
all 23277
imp 23278 89
imp 23098 4200
imp 23280 89
imp 23281 89
imp 3573 23282
imp 23283 89
imp 23284 89
all 23285
imp 23286 89
imp 23287 89
all 23288
imp 23289 89
imp 23290 89
all 23291
imp 23292 89
imp 23293 108
imp 23279 23294
imp 23265 23295
all 23296
= 19926 112
imp 23298 89
all 23299
imp 23300 89
imp 10929 20740
imp 23302 89
imp 23303 89
imp 3573 23304
imp 23305 89
imp 23306 89
all 23307
imp 23308 89
imp 23309 89
all 23310
imp 23311 89
imp 23312 89
all 23313
imp 23314 89
imp 3588 16965
imp 23316 89
imp 23317 89
imp 3573 23318
imp 23319 89
imp 23320 89
all 23321
imp 23322 89
imp 23323 89
all 23324
imp 23325 89
imp 23326 89
all 23327
imp 23328 89
imp 23329 108
imp 23315 23330
imp 23301 23331
all 23332
all 23333
imp 3859 17400
imp 23335 89
imp 23336 89
imp 3573 23337
imp 23338 89
imp 23339 89
all 23340
imp 23341 89
imp 23342 89
all 23343
imp 23344 89
imp 23345 89
all 23346
imp 23347 89
imp 3588 17359
imp 23349 89
imp 23350 89
imp 3573 23351
imp 23352 89
imp 23353 89
all 23354
imp 23355 89
imp 23356 89
all 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 23362 108
imp 23348 23363
imp 132 23364
all 23365
all 23366
all 23367
spec 4448 17 4882
spec 23368 690 23369
spec 23334 4555 23370
spec 23297 5 23371
spec 23260 1 23372
= 4555 4555
spec 23236 792 4882
mp 23374 23375 22958
intro 23376
mp 23238 23373 23377
mp 18783 23378 4882
mp 22425 23379 4882
mp 108 23234 23380
intro 23381
= 22472 3590
imp 23383 89
all 23384
imp 23385 89
+ 3595 22470
= 112 23387
imp 23388 89
all 23389
imp 23390 89
imp 23391 89
imp 23386 23392
imp 23393 89
imp 23394 7190
imp 23395 89
imp 23396 89
imp 17885 23397
imp 23398 89
imp 23399 89
imp 3573 23400
imp 23401 89
imp 23402 89
all 23403
imp 23404 89
imp 23405 89
all 23406
imp 23407 89
imp 23408 89
all 23409
imp 23410 89
= 21694 127
imp 23412 89
all 23413
imp 23414 89
* 4483 4483
s 23416
+ 23417 1
= 23418 3590
imp 23419 89
all 23420
imp 23421 89
+ 3595 23416
= 112 23423
imp 23424 89
all 23425
imp 23426 89
imp 23427 89
imp 23422 23428
imp 23429 89
imp 23430 7576
imp 23431 89
imp 23432 89
imp 17928 23433
imp 23434 89
imp 23435 89
imp 3573 23436
imp 23437 89
imp 23438 89
all 23439
imp 23440 89
imp 23441 89
all 23442
imp 23443 89
imp 23444 89
all 23445
imp 23446 89
imp 19574 22506
imp 23447 23448
imp 23415 23449
= 21706 364
imp 23451 89
all 23452
imp 23453 89
* 4527 4527
s 23455
+ 23456 1
= 23457 3590
imp 23458 89
all 23459
imp 23460 89
+ 3595 23455
= 112 23462
imp 23463 89
all 23464
imp 23465 89
imp 23466 89
imp 23461 23467
imp 23468 89
imp 23469 3884
imp 23470 89
imp 23471 89
imp 19464 23472
imp 23473 89
imp 23474 89
imp 3573 23475
imp 23476 89
imp 23477 89
all 23478
imp 23479 89
imp 23480 89
all 23481
imp 23482 89
imp 23483 89
all 23484
imp 23485 89
imp 19610 108
imp 23486 23487
imp 23454 23488
all 23489
+ 22470 1
= 23491 112
imp 23492 89
all 23493
imp 23494 89
* 7693 7693
s 23496
+ 23497 1
= 23498 3590
imp 23499 89
all 23500
imp 23501 89
+ 3595 23496
= 112 23503
imp 23504 89
all 23505
imp 23506 89
imp 23507 89
imp 23502 23508
imp 23509 89
imp 23510 3884
imp 23511 89
imp 23512 89
imp 10929 23513
imp 23514 89
imp 23515 89
imp 3573 23516
imp 23517 89
imp 23518 89
all 23519
imp 23520 89
imp 23521 89
all 23522
imp 23523 89
imp 23524 89
all 23525
imp 23526 89
imp 10929 3833
imp 23528 89
imp 23529 89
imp 3573 23530
imp 23531 89
imp 23532 89
all 23533
imp 23534 89
imp 23535 89
all 23536
imp 23537 89
imp 23538 89
all 23539
imp 23540 89
imp 23541 108
imp 23527 23542
imp 23495 23543
all 23544
all 23545
imp 19979 4377
imp 23547 89
imp 23548 89
imp 3573 23549
imp 23550 89
imp 23551 89
all 23552
imp 23553 89
imp 23554 89
all 23555
imp 23556 89
imp 23557 89
all 23558
imp 23559 89
imp 19979 3833
imp 23561 89
imp 23562 89
imp 3573 23563
imp 23564 89
imp 23565 89
all 23566
imp 23567 89
imp 23568 89
all 23569
imp 23570 89
imp 23571 89
all 23572
imp 23573 89
imp 23574 108
imp 23560 23575
imp 132 23576
all 23577
all 23578
all 23579
spec 4412 690 4882
spec 23580 21643 23581
spec 23546 17 23582
spec 23490 112 23583
spec 23450 5 23584
mp 22484 23585 4882
mp 23411 23586 4882
mp 18783 23587 4882
mp 4754 23382 23588
intro 23589
imp 21782 19368
imp 23591 89
imp 23592 89
imp 3573 23593
imp 23594 89
imp 23595 89
all 23596
imp 23597 89
imp 23598 89
all 23599
imp 23600 89
imp 23601 89
all 23602
imp 23603 89
imp 17885 19277
imp 23605 89
imp 23606 89
imp 3573 23607
imp 23608 89
imp 23609 89
all 23610
imp 23611 89
imp 23612 89
all 23613
imp 23614 89
imp 23615 89
all 23616
imp 23617 89
imp 19191 7620
imp 23619 89
imp 23620 89
imp 17928 23621
imp 23622 89
imp 23623 89
imp 3573 23624
imp 23625 89
imp 23626 89
all 23627
imp 23628 89
imp 23629 89
all 23630
imp 23631 89
imp 23632 89
all 23633
imp 23634 89
imp 21828 19194
imp 23636 89
imp 23637 89
imp 3573 23638
imp 23639 89
imp 23640 89
all 23641
imp 23642 89
imp 23643 89
all 23644
imp 23645 89
imp 23646 89
all 23647
imp 23648 89
imp 23649 21702
imp 23635 23650
imp 19464 19747
imp 23652 89
imp 23653 89
imp 3573 23654
imp 23655 89
imp 23656 89
all 23657
imp 23658 89
imp 23659 89
all 23660
imp 23661 89
imp 23662 89
all 23663
imp 23664 89
imp 21967 19764
imp 23666 89
imp 23667 89
imp 3573 23668
imp 23669 89
imp 23670 89
all 23671
imp 23672 89
imp 23673 89
all 23674
imp 23675 89
imp 23676 89
all 23677
imp 23678 89
imp 23679 4677
imp 23665 23680
all 23681
imp 22675 3833
imp 23683 89
imp 23684 89
imp 3573 23685
imp 23686 89
imp 23687 89
all 23688
imp 23689 89
imp 23690 89
all 23691
imp 23692 89
imp 23693 89
all 23694
imp 23695 89
imp 23696 4677
imp 19629 23697
all 23698
all 23699
spec 4682 690 4882
spec 23700 519 23701
spec 23682 127 23702
spec 23651 17 23703
mp 23618 23704 4882
mp 23604 23705 4882
mp 22484 23590 23706
intro 23707
imp 23510 10047
imp 23709 89
imp 23710 89
imp 17885 23711
imp 23712 89
imp 23713 89
imp 3573 23714
imp 23715 89
imp 23716 89
all 23717
imp 23718 89
imp 23719 89
all 23720
imp 23721 89
imp 23722 89
all 23723
imp 23724 89
= 23418 4684
imp 23726 89
all 23727
imp 23728 89
* 7890 7890
s 23730
+ 23731 1
= 23732 3590
imp 23733 89
all 23734
imp 23735 89
+ 3595 23730
= 112 23737
imp 23738 89
all 23739
imp 23740 89
imp 23741 89
imp 23736 23742
imp 23743 89
imp 23744 10256
imp 23745 89
imp 23746 89
imp 17928 23747
imp 23748 89
imp 23749 89
imp 3573 23750
imp 23751 89
imp 23752 89
all 23753
imp 23754 89
imp 23755 89
all 23756
imp 23757 89
imp 23758 89
all 23759
imp 23760 89
imp 23430 3619
imp 23762 89
imp 23763 89
imp 17928 23764
imp 23765 89
imp 23766 89
imp 3573 23767
imp 23768 89
imp 23769 89
all 23770
imp 23771 89
imp 23772 89
all 23773
imp 23774 89
imp 23775 89
all 23776
imp 23777 89
imp 23778 22510
imp 23761 23779
imp 23729 23780
= 23457 21705
imp 23782 89
all 23783
imp 23784 89
* 8027 8027
s 23786
+ 23787 1
= 23788 3590
imp 23789 89
all 23790
imp 23791 89
+ 3595 23786
= 112 23793
imp 23794 89
all 23795
imp 23796 89
imp 23797 89
imp 23792 23798
imp 23799 89
imp 23800 3884
imp 23801 89
imp 23802 89
imp 19464 23803
imp 23804 89
imp 23805 89
imp 3573 23806
imp 23807 89
imp 23808 89
all 23809
imp 23810 89
imp 23811 89
all 23812
imp 23813 89
imp 23814 89
all 23815
imp 23816 89
imp 23469 3619
imp 23818 89
imp 23819 89
imp 19464 23820
imp 23821 89
imp 23822 89
imp 3573 23823
imp 23824 89
imp 23825 89
all 23826
imp 23827 89
imp 23828 89
all 23829
imp 23830 89
imp 23831 89
all 23832
imp 23833 89
imp 23834 186
imp 23817 23835
imp 23785 23836
all 23837
= 665 22470
imp 23839 89
all 23840
imp 23841 89
imp 23510 3619
imp 23843 89
imp 23844 89
imp 10929 23845
imp 23846 89
imp 23847 89
imp 3573 23848
imp 23849 89
imp 23850 89
all 23851
imp 23852 89
imp 23853 89
all 23854
imp 23855 89
imp 23856 89
all 23857
imp 23858 89
imp 23859 186
imp 19629 23860
imp 23842 23861
all 23862
all 23863
imp 19979 3961
imp 23865 89
imp 23866 89
imp 3573 23867
imp 23868 89
imp 23869 89
all 23870
imp 23871 89
imp 23872 89
all 23873
imp 23874 89
imp 23875 89
all 23876
imp 23877 89
imp 19979 4140
imp 23879 89
imp 23880 89
imp 3573 23881
imp 23882 89
imp 23883 89
all 23884
imp 23885 89
imp 23886 89
all 23887
imp 23888 89
imp 23889 89
all 23890
imp 23891 89
imp 23892 186
imp 23878 23893
imp 4098 23894
all 23895
all 23896
all 23897
spec 4161 690 4882
spec 23898 21643 23899
spec 23864 21705 23900
spec 23838 512 23901
spec 23781 112 23902
mp 22476 23903 4882
mp 23725 23904 4882
mp 23411 23905 4882
mp 22480 23708 23906
intro 23907
= 4099 563
imp 23909 89
all 23910
imp 23911 89
= 216 3314
imp 23913 89
all 23914
imp 23915 89
= 7165 563
imp 23917 89
all 23918
imp 23919 89
= 7366 864
imp 23921 89
all 23922
imp 23923 89
= 216 4483
imp 23925 89
all 23926
imp 23927 89
* 864 5
= 23418 23929
imp 23930 89
all 23931
imp 23932 89
imp 12037 23933
imp 23928 23934
imp 23924 23935
= 7595 1091
imp 23937 89
all 23938
imp 23939 89
* 4527 17
s 23941
+ 23942 1
* 1091 5
= 23943 23944
imp 23945 89
all 23946
imp 23947 89
imp 108 23948
imp 279 23949
imp 23940 23950
all 23951
= 7695 112
imp 23953 89
all 23954
imp 23955 89
* 7693 17
s 23957
+ 23958 1
= 23959 148
imp 23960 89
all 23961
imp 23962 89
imp 108 23963
imp 279 23964
imp 23956 23965
all 23966
all 23967
spec 1146 1091 4882
spec 23968 561 23969
spec 23952 1091 23970
spec 23936 561 23971
= 7366 5
imp 23973 89
all 23974
imp 23975 89
subst 15925 561 12652 12731 16393
subst 12714 12652 561 23977 12711
= 7 22146
imp 23979 89
all 23980
imp 23981 89
= 1 3314
refl 1091
law 23984
subst 23983 1091 12651 12759 23985
subst 12742 12651 1091 23986 12739
= 216 51
imp 23988 89
all 23989
imp 23990 89
= 4484 512
imp 23992 89
all 23993
imp 23994 89
s 22769
+ 23996 1
+ 512 5
= 23997 23998
imp 23999 89
all 24000
imp 24001 89
imp 283 24002
imp 23995 24003
= 4528 519
imp 24005 89
all 24006
imp 24007 89
+ 1154 17
s 24009
+ 24010 1
+ 519 5
= 24011 24012
imp 24013 89
all 24014
imp 24015 89
imp 108 24016
imp 24008 24017
all 24018
= 10243 112
imp 24020 89
all 24021
imp 24022 89
+ 1216 17
s 24024
+ 24025 1
= 24026 135
imp 24027 89
all 24028
imp 24029 89
imp 108 24030
imp 24023 24031
all 24032
all 24033
spec 731 519 4882
spec 24034 127 24035
spec 24019 51 24036
spec 24004 51 24037
mp 22469 24038 4882
spec 92 51 4882
mp 23991 24039 24040
subst 23982 12738 1091 23987 24041
subst 23976 12707 561 23978 24042
mp 23920 23972 24043
spec 220 519 4882
mp 23916 24044 24045
= 4099 7164
imp 24047 89
all 24048
imp 24049 89
= 4484 7365
imp 24051 89
all 24052
imp 24053 89
imp 23976 12037
imp 24054 24055
spec 12050 3805 12051
spec 24056 561 24057
spec 102 1091 4882
mp 24050 24058 24059
mp 23920 24060 24043
mp 23912 24046 24061
mp 22476 23908 24062
intro 24063
+ 739 690
s 24065
+ 24066 1
= 24067 364
imp 24068 89
all 24069
imp 24070 89
= 4099 24066
imp 24072 89
all 24073
imp 24074 89
+ 1154 739
s 24076
= 4484 24077
imp 24078 89
all 24079
imp 24080 89
+ 24077 1
= 24082 5
imp 24083 89
all 24084
imp 24085 89
imp 24086 12037
imp 24081 24087
+ 690 519
s 24089
spec 12050 24090 12051
spec 24088 127 24091
= 12669 24065
imp 24093 89
all 24094
imp 24095 89
= 12681 5
imp 24097 89
all 24098
imp 24099 89
= 4484 6
imp 24101 89
all 24102
imp 24103 89
imp 24100 24104
spec 175 519 4882
spec 24105 24089 24106
+ 519 690
= 24108 24089
spec 24094 690 4882
= 1 24065
spec 22773 519 22774
refl 24089
law 24113
subst 24111 24089 24108 24112 24114
mp 24109 24110 24115
intro 24116
mp 24096 24107 24117
mp 24075 24092 24118
imp 17928 19194
imp 24120 89
imp 24121 89
imp 3573 24122
imp 24123 89
imp 24124 89
all 24125
imp 24126 89
imp 24127 89
all 24128
imp 24129 89
imp 24130 89
all 24131
imp 24132 89
imp 24133 24086
= 24026 5
imp 24135 89
all 24136
imp 24137 89
imp 19478 24138
all 24139
spec 4073 690 4882
spec 24140 519 24141
spec 24134 127 24142
mp 23618 24143 4882
mp 24071 24119 24144
mp 22469 24064 24145
mp 22465 4882 24146
intro 24147
gen 24148
mp 22427 22461 24149
intro 24150
dne 24151
mp 4794 4882 24152
intro 24153
gen 24154
mp 18956 18975 24155
intro 24156
dne 24157
mp 18979 4882 24158
intro 24159
gen 24160
mp 22395 22396 24161
intro 24162
dne 24163
mp 720 4882 24164
intro 24165
gen 24166
mp 22377 22379 24167
intro 24168
dne 24169
mp 787 4882 24170
intro 24171
gen 24172
mp 22339 22344 24173
intro 24174
dne 24175
intro 24176
intro 24177
gen 24178
gen 24179
gen 24180
gen 24181
mp 4750 4882 24182
imp 23394 3619
imp 24184 89
imp 24185 89
imp 16560 24186
imp 24187 89
imp 24188 89
imp 3573 24189
imp 24190 89
imp 24191 89
all 24192
imp 24193 89
imp 24194 89
all 24195
imp 24196 89
imp 24197 89
all 24198
imp 24199 89
imp 24200 89
all 24201
spec 18973 20216 18974
spec 19055 5 19068
imp 16560 4512
imp 24205 89
imp 24206 89
imp 3573 24207
imp 24208 89
imp 24209 89
all 24210
imp 24211 89
imp 24212 89
all 24213
imp 24214 89
imp 24215 89
all 24216
imp 24217 89
= 562 21684
imp 24219 89
all 24220
imp 24221 89
= 1374 4684
imp 24223 89
all 24224
imp 24225 89
imp 17885 9915
imp 24227 89
imp 24228 89
imp 3573 24229
imp 24230 89
imp 24231 89
all 24232
imp 24233 89
imp 24234 89
all 24235
imp 24236 89
imp 24237 89
all 24238
imp 24239 89
imp 17885 23764
imp 24241 89
imp 24242 89
imp 3573 24243
imp 24244 89
imp 24245 89
all 24246
imp 24247 89
imp 24248 89
all 24249
imp 24250 89
imp 24251 89
all 24252
imp 24253 89
imp 24254 19016
imp 24240 24255
imp 24226 24256
= 1619 21705
imp 24258 89
all 24259
imp 24260 89
imp 17928 20740
imp 24262 89
imp 24263 89
imp 3573 24264
imp 24265 89
imp 24266 89
all 24267
imp 24268 89
imp 24269 89
all 24270
imp 24271 89
imp 24272 89
all 24273
imp 24274 89
imp 17928 23820
imp 24276 89
imp 24277 89
imp 3573 24278
imp 24279 89
imp 24280 89
all 24281
imp 24282 89
imp 24283 89
all 24284
imp 24285 89
imp 24286 89
all 24287
imp 24288 89
imp 24289 186
imp 24275 24290
imp 24261 24291
all 24292
imp 19464 23845
imp 24294 89
imp 24295 89
imp 3573 24296
imp 24297 89
imp 24298 89
all 24299
imp 24300 89
imp 24301 89
all 24302
imp 24303 89
imp 24304 89
all 24305
imp 24306 89
imp 24307 186
imp 19596 24308
imp 23842 24309
all 24310
all 24311
spec 19649 21643 19650
spec 24312 112 24313
spec 24293 17 24314
spec 24257 1 24315
+ 4803 512
= 112 24317
imp 22465 24318
= 4478 519
imp 24320 89
all 24321
imp 24322 89
* 512 512
+ 24324 512
+ 24325 364
= 112 24326
imp 24323 24327
imp 24328 89
imp 24319 24329
imp 24330 89
= 12669 512
imp 24332 89
all 24333
imp 24334 89
= 4473 512
imp 24336 89
all 24337
imp 24338 89
= 4099 519
imp 24340 89
all 24341
imp 24342 89
+ 24324 519
= 1 24344
imp 24343 24345
= 4473 690
imp 24347 89
all 24348
imp 24349 89
* 519 519
+ 24351 519
+ 24352 512
= 1 24353
imp 24350 24354
imp 24355 89
imp 24346 24356
imp 24357 89
= 7 4684
imp 24359 89
all 24360
imp 24361 89
imp 24358 24362
imp 24339 24363
imp 24335 24364
= 12681 17
imp 24366 89
all 24367
imp 24368 89
= 12669 17
imp 24370 89
all 24371
imp 24372 89
= 4484 690
imp 24374 89
all 24375
imp 24376 89
+ 24351 690
= 1 24378
imp 24377 24379
= 12669 739
imp 24381 89
all 24382
imp 24383 89
* 690 690
+ 24385 690
+ 24386 519
= 1 24387
imp 24384 24388
imp 24389 89
imp 24380 24390
imp 24391 89
imp 24392 4774
imp 24373 24393
imp 24369 24394
all 24395
= 19849 17
imp 24397 89
all 24398
imp 24399 89
+ 4755 739
= 1 24401
imp 22113 24402
= 113 1154
imp 24404 89
all 24405
imp 24406 89
* 739 739
+ 24408 739
+ 24409 17
= 1 24410
imp 24407 24411
imp 24412 89
imp 24403 24413
imp 24414 89
imp 24415 4774
imp 117 24416
imp 24400 24417
all 24418
all 24419
spec 4780 512 4882
spec 24420 364 24421
spec 24396 127 24422
spec 24365 112 24423
mp 4477 24424 4882
mp 4482 24425 4882
mp 24331 24426 4882
mp 24222 24316 24427
mp 24218 24428 4882
mp 24200 24429 4882
mp 16804 24204 24430
imp 186 108
imp 16798 24432
spec 125 1 4882
spec 124 193 24434
spec 24433 5 24435
spec 102 1 4882
mp 102 24436 24437
+ 1216 4287
s 24439
+ 24440 1
= 24441 3575
imp 24442 89
all 24443
imp 24444 89
+ 3580 24439
= 112 24446
imp 24447 89
all 24448
imp 24449 89
imp 24450 89
imp 24445 24451
imp 24452 89
imp 24453 4183
imp 24454 89
imp 24455 89
imp 3573 24456
imp 24457 89
imp 24458 89
all 24459
imp 24460 89
imp 24461 89
all 24462
imp 24463 89
imp 24464 89
all 24465
imp 24466 89
imp 23430 3884
imp 24468 89
imp 24469 89
imp 17885 24470
imp 24471 89
imp 24472 89
imp 3573 24473
imp 24474 89
imp 24475 89
all 24476
imp 24477 89
imp 24478 89
all 24479
imp 24480 89
imp 24481 89
all 24482
imp 24483 89
+ 1453 4287
s 24485
+ 24486 1
= 24487 3575
imp 24488 89
all 24489
imp 24490 89
+ 3580 24485
= 112 24492
imp 24493 89
all 24494
imp 24495 89
imp 24496 89
imp 24491 24497
imp 24498 89
imp 24499 16965
imp 24500 89
imp 24501 89
imp 3573 24502
imp 24503 89
imp 24504 89
all 24505
imp 24506 89
imp 24507 89
all 24508
imp 24509 89
imp 24510 89
all 24511
imp 24512 89
imp 24513 186
imp 24484 24514
imp 17928 23472
imp 24516 89
imp 24517 89
imp 3573 24518
imp 24519 89
imp 24520 89
all 24521
imp 24522 89
imp 24523 89
all 24524
imp 24525 89
imp 24526 89
all 24527
imp 24528 89
+ 2085 4287
s 24530
+ 24531 1
= 24532 3575
imp 24533 89
all 24534
imp 24535 89
+ 3580 24530
= 112 24537
imp 24538 89
all 24539
imp 24540 89
imp 24541 89
imp 24536 24542
imp 24543 89
imp 24544 17359
imp 24545 89
imp 24546 89
imp 3573 24547
imp 24548 89
imp 24549 89
all 24550
imp 24551 89
imp 24552 89
all 24553
imp 24554 89
imp 24555 89
all 24556
imp 24557 89
imp 24558 186
imp 24529 24559
all 24560
imp 19464 4701
imp 24562 89
imp 24563 89
imp 3573 24564
imp 24565 89
imp 24566 89
all 24567
imp 24568 89
imp 24569 89
all 24570
imp 24571 89
imp 24572 89
all 24573
imp 24574 89
+ 2402 4287
s 24576
+ 24577 1
= 24578 3575
imp 24579 89
all 24580
imp 24581 89
+ 3580 24576
= 112 24583
imp 24584 89
all 24585
imp 24586 89
imp 24587 89
imp 24582 24588
imp 24589 89
imp 24590 3833
imp 24591 89
imp 24592 89
imp 3573 24593
imp 24594 89
imp 24595 89
all 24596
imp 24597 89
imp 24598 89
all 24599
imp 24600 89
imp 24601 89
all 24602
imp 24603 89
imp 24604 186
imp 24575 24605
all 24606
all 24607
spec 4749 519 4882
spec 24608 127 24609
spec 24561 1 24610
spec 24515 5 24611
mp 24200 24612 4882
mp 24467 24613 4882
mp 379 24438 24614
mp 204 24431 24615
mp 787 4882 24616
intro 24617
gen 24618
mp 24202 24203 24619
intro 24620
dne 24621
intro 24622
intro 24623
intro 24624
intro 24625
intro 24626
gen 24627
gen 24628
gen 24629
gen 24630
gen 24631
gen 24632
gen 24633
mp 4851 24183 24634
intro 24635
mp 4854 22337 24636
intro 24637
mp 4857 20086 24638
intro 24639
mp 4860 18912 24640
intro 24641
intro 24642
mp 4851 24643 24634
intro 24644
imp 720 89
+ 4795 127
+ 24647 112
s 24648
+ 24649 1
= 24650 4672
imp 24651 89
all 24652
imp 24653 89
= 7 24649
imp 24655 89
all 24656
imp 24657 89
s 4805
= 169 24659
imp 24660 89
all 24661
imp 24662 89
+ 24659 1
= 24664 5
imp 24665 89
all 24666
imp 24667 89
imp 24668 186
imp 24663 24669
s 4765
spec 16807 24671 16808
spec 24670 20222 24672
= 193 24671
= 6 1
imp 24675 186
spec 110 193 4882
spec 24676 24671 24677
mp 4767 4882 4882
intro 24679
intro 24680
mp 4769 4882 24681
intro 24682
dne 24683
imp 19063 89
= 8 364
imp 24686 89
all 24687
imp 24688 89
imp 24685 24689
spec 776 112 4882
spec 24690 17 24691
mp 24646 24692 4882
mp 4762 24684 24693
refl 193
law 24695
subst 1738 1 4765 24694 24696
mp 24674 24678 24697
mp 24658 24673 24698
+ 4755 17
+ 24700 17
s 24701
+ 24702 1
= 24703 4672
imp 24704 89
all 24705
imp 24706 89
= 24650 24702
imp 24708 89
all 24709
imp 24710 89
+ 4764 112
s 24712
= 24664 24713
imp 24714 89
all 24715
imp 24716 89
+ 24713 1
= 24718 5
imp 24719 89
all 24720
imp 24721 89
imp 24722 24668
imp 24717 24723
s 24326
+ 24725 1
= 24726 17
imp 24727 89
all 24728
imp 24729 89
= 24726 5
imp 24731 89
all 24732
imp 24733 89
imp 108 24734
imp 24730 24735
all 24736
+ 339 5
+ 24738 5
s 24739
spec 125 24671 4882
spec 24737 24740 24741
spec 24724 20222 24742
+ 24648 1
= 24744 24701
imp 24745 89
all 24746
imp 24747 89
+ 4805 1
= 24749 5
imp 24750 89
all 24751
imp 24752 89
= 24664 6
imp 24754 89
all 24755
imp 24756 89
imp 24753 24757
spec 175 4765 4882
spec 24758 24739 24759
+ 24647 1
= 24761 24700
imp 24762 89
all 24763
imp 24764 89
+ 4804 1
= 24766 4764
imp 24767 89
all 24768
imp 24769 89
+ 4764 5
= 24749 24771
imp 24772 89
all 24773
imp 24774 89
imp 635 24775
imp 24770 24776
+ 24325 1
= 24778 24647
imp 24779 89
all 24780
imp 24781 89
+ 24325 17
+ 24783 1
+ 24647 5
= 24784 24785
imp 24786 89
all 24787
imp 24788 89
imp 108 24789
imp 24782 24790
all 24791
+ 24352 1
= 24793 112
imp 24794 89
all 24795
imp 24796 89
+ 24352 17
+ 24798 1
= 24799 135
imp 24800 89
all 24801
imp 24802 89
imp 108 24803
imp 24797 24804
all 24805
all 24806
spec 144 4764 4882
spec 24807 24738 24808
spec 24792 17 24809
spec 24777 5 24810
+ 4795 1
= 24812 4755
imp 24813 89
all 24814
imp 24815 89
+ 4803 1
= 24817 4763
imp 24818 89
all 24819
imp 24820 89
+ 4763 5
= 24766 24822
imp 24823 89
all 24824
imp 24825 89
imp 22506 24826
imp 24821 24827
+ 24324 1
= 24829 4795
imp 24830 89
all 24831
imp 24832 89
+ 24324 17
+ 24834 1
+ 4795 5
= 24835 24836
imp 24837 89
all 24838
imp 24839 89
imp 108 24840
imp 24833 24841
all 24842
+ 24351 1
= 24844 112
imp 24845 89
all 24846
imp 24847 89
+ 24351 17
+ 24849 1
= 24850 135
imp 24851 89
all 24852
imp 24853 89
imp 108 24854
imp 24848 24855
all 24856
all 24857
spec 144 4763 4882
spec 24858 339 24859
spec 24843 112 24860
spec 24828 5 24861
= 24817 148
imp 24863 89
all 24864
imp 24865 89
imp 22506 24866
imp 18983 24867
* 512 17
+ 24869 1
* 127 5
= 24870 24871
imp 24872 89
all 24873
imp 24874 89
imp 108 24875
imp 4785 24876
all 24877
= 4473 112
imp 24879 89
all 24880
imp 24881 89
* 519 17
+ 24883 1
= 24884 148
imp 24885 89
all 24886
imp 24887 89
imp 108 24888
imp 24882 24889
all 24890
all 24891
spec 157 112 4882
spec 24892 5 24893
spec 24878 112 24894
spec 24868 5 24895
mp 4754 24896 4882
mp 4754 24897 4882
mp 24816 24862 24898
mp 4754 24899 4882
mp 24765 24811 24900
mp 117 24901 4882
mp 24748 24760 24902
mp 24711 24743 24903
= 24740 20222
= 24702 1
imp 24906 24722
spec 110 24740 4882
spec 24907 20222 24908
+ 5 339
+ 5 24910
+ 51 24911
= 1 4672
= 4672 1
* 12694 12694
* 21113 21113
= 24916 1
+ 12694 24910
+ 21113 1
+ 51 25
= 24919 24920
spec 12698 5 12699
spec 24921 24910 24922
* 51 12694
* 5 12694
+ 24924 24925
* 51 21113
* 17 21113
+ 24927 24928
= 24929 1
+ 12694 24925
+ 21113 24928
= 24932 24919
= 24928 1
* 5 51
+ 24935 339
* 17 51
+ 24937 4755
+ 1 4755
= 24938 24939
spec 53 5 4882
refl 24936
law 24942
subst 24940 24935 5 24941 24943
* 17 216
+ 24937 70
= 24945 24946
* 112 8
+ 148 292
= 24948 24949
all 24950
spec 74 5 4882
spec 24951 51 24952
spec 24947 5 24953
subst 24934 24936 24910 24944 24954
refl 24931
law 24956
subst 24933 24925 24910 24955 24957
+ 1 24928
= 24929 24959
= 24927 1
+ 20431 794
* 51 17
+ 20431 24963
= 24964 1
+ 51 794
+ 51 24963
= 24967 216
spec 56 5 4882
refl 24966
law 24970
subst 24968 794 5 24969 24971
+ 1 24963
= 24964 24973
refl 24962
law 24975
subst 24974 20431 51 20455 24976
subst 24965 24966 12694 24972 24977
spec 20462 5 20468
subst 24961 24962 12694 24978 24979
refl 24926
law 24981
subst 24960 24924 12694 24980 24982
subst 24930 24931 24918 24958 24983
* 21113 1
+ 55 70
= 24985 24986
spec 20492 5 20493
spec 24987 12694 24988
subst 24917 24926 24918 24984 24989
subst 24917 24918 24912 24923 24990
* 12694 6
* 21113 168
= 24993 24985
= 168 1
+ 5 51
= 25 42
spec 15 5 4882
spec 24997 51 24998
= 1 21136
= 21136 1
+ 5 0
s 25002
= 21247 193
add0 5
law 25005
refl 25003
law 25007
subst 25004 25002 5 25006 25008
addS 5 0
law 25010
subst 25001 25003 6 25009 25011
refl 24996
law 25013
subst 25000 24996 6 25012 25014
subst 24995 24996 12694 24999 25015
refl 24992
law 25017
subst 24994 6 12694 25016 25018
* 1 168
= 4672 25020
refl 20222
law 25022
subst 25021 6 12694 25016 25023
subst 24914 24992 24915 25019 25024
subst 24914 24915 24912 24991 25025
subst 24913 20222 24912 25026 25023
+ 24911 51
+ 17 4755
+ 17 25029
+ 25030 51
= 25031 1
+ 51 24910
+ 5 25033
+ 17 216
= 25035 24920
+ 112 8
+ 5 113
= 25037 25038
all 25039
spec 34 5 4882
spec 25040 51 25041
spec 25036 24910 25042
+ 24910 51
+ 5 25044
+ 25029 51
+ 17 25046
= 25047 25
= 25046 1
+ 51 339
+ 5 25050
spec 25036 339 25042
+ 339 51
+ 5 25053
+ 4755 51
+ 17 25055
= 25056 25
+ 4755 1
= 25058 24939
spec 15 339 4882
spec 25059 51 25060
refl 25054
law 25062
subst 25057 25053 25050 25061 25063
+ 25029 1
+ 17 25058
= 25065 25066
= 159 25037
all 25068
spec 23 5 4882
spec 25069 339 25070
spec 25067 51 25071
subst 25049 25054 25051 25064 25072
subst 25049 25051 25033 25052 25073
refl 25045
law 25075
subst 25048 25044 25033 25074 25076
+ 25030 1
+ 17 25065
= 25078 25079
spec 25069 24910 25070
spec 25080 51 25081
subst 25032 25045 25034 25077 25082
subst 25032 25034 24912 25043 25083
s 24911
= 1 25031
+ 24911 0
s 25087
+ 25030 0
s 25089
= 25090 193
add0 24911
law 25092
refl 25088
law 25094
subst 25091 25087 24911 25093 25095
addS 24911 0
law 25097
subst 25032 25088 25085 25096 25098
refl 25028
law 25100
subst 25086 25028 25085 25099 25101
= 24702 193
= 24701 1
+ 24910 5
+ 25029 17
= 25106 1
+ 5 24738
+ 17 24700
= 25109 25
spec 25059 5 25060
refl 25108
law 25112
subst 25110 24738 24910 25111 25113
spec 25067 5 25071
subst 25107 25108 24911 25114 25115
= 24701 42
refl 24739
law 25118
subst 25117 24738 24910 25111 25119
subst 25104 25105 24911 25116 25120
refl 24740
law 25122
subst 25103 24739 24911 25121 25123
subst 24906 25085 25028 25102 25124
subst 24906 25028 24912 25084 25125
subst 24906 24912 20222 25027 25126
mp 24905 24909 25127
mp 24707 24904 25128
mp 24654 24699 25129
mp 4774 4882 25130
intro 25131
+ 4763 127
s 25133
+ 25134 1
= 25135 4672
imp 25136 89
all 25137
imp 25138 89
= 7 25134
imp 25140 89
all 25141
imp 25142 89
s 4796
= 169 25144
imp 25145 89
all 25146
imp 25147 89
+ 25144 1
= 25149 5
imp 25150 89
all 25151
imp 25152 89
imp 25153 186
imp 25148 25154
s 4756
spec 16807 25156 16808
spec 25155 20222 25157
= 193 25156
spec 24676 25156 24677
mp 4758 4882 4882
intro 25161
intro 25162
mp 4769 4882 25163
intro 25164
dne 25165
mp 720 25166 4882
subst 1738 1 4756 25167 24696
mp 25159 25160 25168
mp 25143 25158 25169
s 24700
+ 25171 1
= 25172 4672
imp 25173 89
all 25174
imp 25175 89
= 25135 25171
imp 25177 89
all 25178
imp 25179 89
s 4764
= 25149 25181
imp 25182 89
all 25183
imp 25184 89
+ 25181 1
= 25186 5
imp 25187 89
all 25188
imp 25189 89
imp 25190 25153
imp 25185 25191
s 24317
+ 25193 1
= 25194 17
imp 25195 89
all 25196
imp 25197 89
= 25194 5
imp 25199 89
all 25200
imp 25201 89
imp 108 25202
imp 25198 25203
all 25204
s 24738
spec 125 25156 4882
spec 25205 25206 25207
spec 25192 20222 25208
+ 25133 1
= 25210 24700
imp 25211 89
all 25212
imp 25213 89
+ 4796 1
= 25215 5
imp 25216 89
all 25217
imp 25218 89
= 25149 6
imp 25220 89
all 25221
imp 25222 89
imp 25219 25223
spec 175 4756 4882
spec 25224 24738 25225
+ 4763 1
= 25227 4755
imp 25228 89
all 25229
imp 25230 89
= 24812 4763
imp 25232 89
all 25233
imp 25234 89
= 25215 24822
imp 25236 89
all 25237
imp 25238 89
imp 22506 25239
imp 25235 25240
= 24817 4795
imp 25242 89
all 25243
imp 25244 89
+ 4803 17
+ 25246 1
= 25247 24836
imp 25248 89
all 25249
imp 25250 89
imp 108 25251
imp 25245 25252
all 25253
= 24829 112
imp 25255 89
all 25256
imp 25257 89
= 24835 135
imp 25259 89
all 25260
imp 25261 89
imp 108 25262
imp 25258 25263
all 25264
all 25265
spec 144 4755 4882
spec 25266 339 25267
spec 25254 112 25268
spec 25241 5 25269
= 24812 148
imp 25271 89
all 25272
imp 25273 89
imp 635 25274
imp 132 25275
* 364 17
+ 25277 1
= 25278 24871
imp 25279 89
all 25280
imp 25281 89
imp 108 25282
imp 4790 25283
all 25284
= 24870 148
imp 25286 89
all 25287
imp 25288 89
imp 108 25289
imp 21933 25290
all 25291
all 25292
spec 157 17 4882
spec 25293 5 25294
spec 25285 17 25295
spec 25276 5 25296
mp 117 25297 4882
mp 117 25298 4882
mp 25231 25270 25299
mp 4754 25300 4882
mp 25214 25226 25301
mp 25180 25209 25302
+ 25206 5
= 25304 20222
spec 25174 5 4882
+ 25171 17
= 25307 1
+ 25033 5
+ 51 25029
+ 25310 17
= 25311 1
+ 51 25105
+ 51 25106
= 25314 216
refl 25313
law 25316
subst 25315 25105 24911 25116 25317
+ 25310 1
+ 51 25065
= 25319 25320
spec 12698 24910 12699
spec 25321 5 25322
subst 25312 25313 24912 25318 25323
= 25307 42
= 25171 1
s 24910
= 1 25046
+ 24910 0
s 25329
+ 25029 0
s 25331
= 25332 193
add0 24910
law 25334
refl 25330
law 25336
subst 25333 25329 24910 25335 25337
addS 24910 0
law 25339
subst 25049 25330 25327 25338 25340
refl 25044
law 25342
subst 25328 25044 25327 25341 25343
= 25171 193
refl 25206
law 25346
subst 25345 24738 24910 25111 25347
subst 25326 25327 25044 25344 25348
subst 25326 25044 25033 25074 25349
refl 25304
law 25351
subst 25325 25206 25033 25350 25352
subst 25308 25309 24912 25324 25353
subst 25308 24912 20222 25027 25354
mp 25305 25306 25355
intro 25356
mp 25176 25303 25357
mp 25139 25170 25358
mp 4774 4882 25359
intro 25360
mp 24646 25132 25361
intro 25362
dne 25363
intro 25364
intro 25365
intro 25366
gen 25367
gen 25368
gen 25369
gen 25370
mp 4781 24645 25371
intro 25372
mp 4750 25373 24182
intro 25374
mp 4683 25375 22336
intro 25376
= 169 20889
imp 25378 89
all 25379
imp 25380 89
imp 25381 4335
all 25382
all 25383
s 21523
* 25385 5
s 25386
= 665 25387
imp 25388 89
all 25389
imp 25390 89
* 1 25387
+ 25392 112
= 17 25393
imp 25394 89
all 25395
imp 25396 89
imp 25397 89
imp 25391 25398
imp 25399 89
imp 25400 89
imp 25384 25401
imp 25402 89
imp 25403 89
imp 808 25404
imp 25405 89
imp 25406 89
all 25407
imp 25408 89
imp 25409 89
all 25410
imp 25411 89
+ 168 792
* 25413 25413
+ 25414 1204
+ 25415 1
= 25416 5
imp 25417 89
all 25418
imp 25419 89
imp 25412 25420
all 25421
imp 4642 25422
all 25423
= 169 20123
imp 25425 89
all 25426
imp 25427 89
imp 25428 4335
all 25429
all 25430
* 20124 5
s 25432
= 665 25433
imp 25434 89
all 25435
imp 25436 89
* 1 25433
+ 25438 112
= 17 25439
imp 25440 89
all 25441
imp 25442 89
imp 25443 89
imp 25437 25444
imp 25445 89
imp 25446 89
imp 25431 25447
imp 25448 89
imp 25449 89
imp 808 25450
imp 25451 89
imp 25452 89
all 25453
imp 25454 89
imp 25455 89
all 25456
imp 25457 89
+ 0 792
* 25459 25459
+ 25460 1204
+ 25461 1
= 25462 5
imp 25463 89
all 25464
imp 25465 89
imp 25458 25466
all 25467
ind 4642
s 4287
s 25470
s 25471
s 25472
= 169 1204
imp 25474 89
all 25475
imp 25476 89
imp 25477 4335
all 25478
all 25479
s 25473
+ 25481 1
* 4287 5
s 25483
= 25482 25484
imp 25485 89
all 25486
imp 25487 89
* 1 25484
+ 25489 25473
= 17 25490
imp 25491 89
all 25492
imp 25493 89
imp 25494 89
imp 25488 25495
imp 25496 89
imp 25497 89
imp 25480 25498
imp 25499 89
imp 25500 89
imp 808 25501
imp 25502 89
imp 25503 89
all 25504
imp 25505 89
imp 25506 89
all 25507
imp 25508 89
= 665 25484
imp 25510 89
all 25511
imp 25512 89
+ 25489 112
= 17 25514
imp 25515 89
all 25516
imp 25517 89
imp 25518 89
imp 25513 25519
imp 25520 89
imp 25521 89
imp 25480 25522
imp 25523 89
imp 25524 89
imp 808 25525
imp 25526 89
imp 25527 89
all 25528
imp 25529 89
imp 25530 89
all 25531
imp 25532 89
= 562 25484
imp 25534 89
all 25535
imp 25536 89
+ 25489 127
= 17 25538
imp 25539 89
all 25540
imp 25541 89
imp 25542 89
imp 25537 25543
imp 25544 89
imp 25545 89
imp 25480 25546
imp 25547 89
imp 25548 89
imp 808 25549
imp 25550 89
imp 25551 89
all 25552
imp 25553 89
imp 25554 89
all 25555
imp 25556 89
imp 25533 104
imp 25557 25558
all 25559
imp 919 4335
all 25561
all 25562
imp 25563 990
imp 25564 89
imp 25565 89
imp 808 25566
imp 25567 89
imp 25568 89
all 25569
imp 25570 89
imp 25571 89
all 25572
imp 25573 89
imp 25563 954
imp 25575 89
imp 25576 89
imp 808 25577
imp 25578 89
imp 25579 89
all 25580
imp 25581 89
imp 25582 89
all 25583
imp 25584 89
imp 25585 104
imp 25574 25586
all 25587
all 25588
spec 1006 792 4882
spec 25589 1204 25590
spec 25560 1 25591
spec 25559 25473 25592
imp 511 4335
all 25594
all 25595
* 222 5
s 25597
= 562 25598
imp 25599 89
all 25600
imp 25601 89
* 1 25598
+ 25603 127
= 17 25604
imp 25605 89
all 25606
imp 25607 89
imp 25608 89
imp 25602 25609
imp 25610 89
imp 25611 89
imp 25596 25612
imp 25613 89
imp 25614 89
imp 808 25615
imp 25616 89
imp 25617 89
all 25618
imp 25619 89
imp 25620 89
all 25621
imp 25622 89
subst 25623 20123 1204 20852 4882
mp 25533 25593 25624
* 4287 792
= 25626 1
+ 51 22857
+ 51 25628
+ 51 25629
+ 51 25630
= 1 25473
= 25473 1
+ 25630 51
= 25634 1
+ 25629 51
+ 51 25636
= 25637 216
= 25636 1
+ 25628 51
+ 51 25640
= 25641 216
= 25640 1
+ 22857 51
+ 51 25644
= 25645 216
= 25644 1
+ 51 22871
= 25648 216
refl 25648
law 25650
subst 25649 22871 22857 22883 25651
+ 22857 1
+ 51 22878
= 25653 25654
spec 12698 20812 12699
spec 25655 51 25656
subst 25647 25648 25628 25652 25657
refl 25645
law 25659
subst 25646 25644 25628 25658 25660
+ 25628 1
+ 51 25653
= 25662 25663
spec 12698 22857 12699
spec 25664 51 25665
subst 25643 25645 25629 25661 25666
refl 25641
law 25668
subst 25642 25640 25629 25667 25669
+ 25629 1
+ 51 25662
= 25671 25672
spec 12698 25628 12699
spec 25673 51 25674
subst 25639 25641 25630 25670 25675
refl 25637
law 25677
subst 25638 25636 25630 25676 25678
+ 25630 1
+ 51 25671
= 25680 25681
spec 12698 25629 12699
spec 25682 51 25683
subst 25635 25637 25631 25679 25684
s 25630
= 1 25634
+ 25630 0
s 25688
= 25689 193
add0 25630
law 25691
refl 25689
law 25693
subst 25690 25688 25630 25692 25694
addS 25630 0
law 25696
subst 25635 25689 25686 25695 25697
refl 25634
law 25699
subst 25687 25634 25686 25698 25700
= 25473 193
= 25472 1
s 25629
= 1 25636
+ 25629 0
s 25706
= 25707 193
add0 25629
law 25709
refl 25707
law 25711
subst 25708 25706 25629 25710 25712
addS 25629 0
law 25714
subst 25639 25707 25704 25713 25715
refl 25636
law 25717
subst 25705 25636 25704 25716 25718
= 25472 193
= 25471 1
s 25628
= 1 25640
+ 25628 0
s 25724
= 25725 193
add0 25628
law 25727
refl 25725
law 25729
subst 25726 25724 25628 25728 25730
addS 25628 0
law 25732
subst 25643 25725 25722 25731 25733
refl 25640
law 25735
subst 25723 25640 25722 25734 25736
= 25471 193
= 25470 1
s 22857
= 1 25644
+ 22857 0
s 25742
= 25743 193
add0 22857
law 25745
refl 25743
law 25747
subst 25744 25742 22857 25746 25748
addS 22857 0
law 25750
subst 25647 25743 25740 25749 25751
refl 25644
law 25753
subst 25741 25644 25740 25752 25754
= 25470 193
refl 25470
law 25757
subst 25756 4287 22857 22905 25758
subst 25739 25740 25644 25755 25759
subst 25739 25644 25628 25658 25760
refl 25471
law 25762
subst 25738 25470 25628 25761 25763
subst 25721 25722 25640 25737 25764
subst 25721 25640 25629 25667 25765
refl 25472
law 25767
subst 25720 25471 25629 25766 25768
subst 25703 25704 25636 25719 25769
subst 25703 25636 25630 25676 25770
refl 25473
law 25772
subst 25702 25472 25630 25771 25773
subst 25633 25686 25634 25701 25774
subst 25633 25634 25631 25685 25775
subst 25632 25473 25631 25776 25773
* 22857 19333
= 25778 1
+ 19333 25629
spec 20818 25629 20819
* 51 19333
* 20812 19333
+ 25782 25783
= 25784 1
+ 19333 25783
= 25786 20816
= 25783 1
+ 19333 22857
spec 20818 22857 20819
* 19333 19333
+ 25782 25791
= 25792 1
+ 19333 25791
= 25794 20816
= 25791 1
+ 19333 19333
spec 20818 19333 20819
+ 25782 25782
= 25799 1
+ 19333 25782
= 25801 20816
= 25782 1
+ 20431 20431
= 25804 1
+ 51 20431
= 25806 216
refl 25806
law 25808
subst 25807 20431 51 20455 25809
+ 1 20431
= 25804 25811
refl 25804
law 25813
subst 25812 20431 51 20455 25814
subst 25805 25806 19333 25810 25815
spec 20462 51 20468
subst 25803 25804 19333 25816 25817
refl 25801
law 25819
subst 25802 25782 19333 25818 25820
+ 1 25782
= 25799 25822
refl 25799
law 25824
subst 25823 25782 19333 25818 25825
subst 25800 25801 25797 25821 25826
* 19333 1
+ 55 55
= 25828 25829
spec 20492 51 20493
spec 25830 19333 25831
subst 25796 25799 25797 25827 25832
subst 25796 25797 22857 25798 25833
refl 25794
law 25835
subst 25795 25791 22857 25834 25836
+ 1 25791
= 25792 25838
refl 25792
law 25840
subst 25839 25782 19333 25818 25841
subst 25793 25794 25789 25837 25842
* 20812 1
+ 55 25828
= 25844 25845
spec 20492 19333 20493
spec 25846 19333 25847
subst 25788 25792 25789 25843 25848
subst 25788 25789 25629 25790 25849
refl 25786
law 25851
subst 25787 25783 25629 25850 25852
+ 1 25783
= 25784 25854
refl 25784
law 25856
subst 25855 25782 19333 25818 25857
subst 25785 25786 25780 25853 25858
* 22857 1
+ 55 25844
= 25860 25861
spec 20492 20812 20493
spec 25862 19333 25863
subst 25779 25784 25780 25859 25864
subst 25779 25780 25631 25781 25865
* 22857 792
= 25867 25860
refl 25867
law 25869
subst 25868 792 19333 19355 25870
* 1 792
= 25626 25872
refl 25626
law 25874
subst 25873 4287 22857 22905 25875
subst 25627 25867 25778 25871 25876
subst 25627 25778 25631 25866 25877
subst 25627 25631 25473 25777 25878
= 169 792
imp 25880 89
all 25881
imp 25882 89
imp 25883 4335
all 25884
all 25885
+ 25470 1
= 25887 1751
imp 25888 89
all 25889
imp 25890 89
* 1 1751
+ 25892 4287
= 17 25893
imp 25894 89
all 25895
imp 25896 89
imp 25897 89
imp 25891 25898
imp 25899 89
imp 25900 89
imp 25886 25901
imp 25902 89
imp 25903 89
imp 808 25904
imp 25905 89
imp 25906 89
all 25907
imp 25908 89
imp 25909 89
all 25910
imp 25911 89
= 665 1751
imp 25913 89
all 25914
imp 25915 89
+ 25892 112
= 17 25917
imp 25918 89
all 25919
imp 25920 89
imp 25921 89
imp 25916 25922
imp 25923 89
imp 25924 89
imp 25886 25925
imp 25926 89
imp 25927 89
imp 808 25928
imp 25929 89
imp 25930 89
all 25931
imp 25932 89
imp 25933 89
all 25934
imp 25935 89
* 112 792
s 25937
+ 25938 1
= 25939 25484
imp 25940 89
all 25941
imp 25942 89
+ 25489 25937
= 17 25944
imp 25945 89
all 25946
imp 25947 89
imp 25948 89
imp 25943 25949
imp 25950 89
imp 25951 89
imp 25480 25952
imp 25953 89
imp 25954 89
imp 808 25955
imp 25956 89
imp 25957 89
all 25958
imp 25959 89
imp 25960 89
all 25961
imp 25962 89
imp 25936 25963
imp 868 4335
all 25965
all 25966
= 25939 890
imp 25968 89
all 25969
imp 25970 89
+ 895 25937
= 17 25972
imp 25973 89
all 25974
imp 25975 89
imp 25976 89
imp 25971 25977
imp 25978 89
imp 25979 89
imp 25967 25980
imp 25981 89
imp 25982 89
imp 808 25983
imp 25984 89
imp 25985 89
all 25986
imp 25987 89
imp 25988 89
all 25989
imp 25990 89
imp 20209 25991
all 25992
spec 1052 792 4882
spec 25993 792 25994
spec 25964 4287 25995
* 792 792
= 25997 1
= 1 4287
subst 25999 4287 22857 22905 22902
* 19333 792
= 26001 25828
refl 26001
law 26003
subst 26002 792 19333 19355 26004
= 25997 25872
refl 25997
law 26007
subst 26006 792 19333 19355 26008
subst 25998 26001 25791 26005 26009
subst 25998 25791 22857 25834 26010
subst 25998 22857 4287 26000 26011
= 169 51
imp 26013 89
all 26014
imp 26015 89
imp 26016 4335
all 26017
all 26018
s 4281
= 4254 26020
imp 26021 89
all 26022
imp 26023 89
* 1 26020
+ 26025 792
= 17 26026
imp 26027 89
all 26028
imp 26029 89
imp 26030 89
imp 26024 26031
imp 26032 89
imp 26033 89
imp 26019 26034
imp 26035 89
imp 26036 89
imp 808 26037
imp 26038 89
imp 26039 89
all 26040
imp 26041 89
imp 26042 89
all 26043
imp 26044 89
= 665 26020
imp 26046 89
all 26047
imp 26048 89
+ 26025 112
= 17 26050
imp 26051 89
all 26052
imp 26053 89
imp 26054 89
imp 26049 26055
imp 26056 89
imp 26057 89
imp 26019 26058
imp 26059 89
imp 26060 89
imp 808 26061
imp 26062 89
imp 26063 89
all 26064
imp 26065 89
imp 26066 89
all 26067
imp 26068 89
= 25939 1751
imp 26070 89
all 26071
imp 26072 89
+ 25892 25937
= 17 26074
imp 26075 89
all 26076
imp 26077 89
imp 26078 89
imp 26073 26079
imp 26080 89
imp 26081 89
imp 25886 26082
imp 26083 89
imp 26084 89
imp 808 26085
imp 26086 89
imp 26087 89
all 26088
imp 26089 89
imp 26090 89
all 26091
imp 26092 89
imp 26069 26093
spec 25993 51 25994
spec 26094 792 26095
* 51 792
= 26097 1
= 1 792
refl 792
law 26100
subst 26099 792 19333 19355 26101
= 26097 55
refl 26097
law 26104
subst 26103 792 19333 19355 26105
subst 26098 25782 19333 25818 26106
subst 26098 19333 792 26102 26107
imp 812 4335
all 26109
all 26110
imp 26111 1073
imp 26112 89
imp 26113 89
imp 808 26114
imp 26115 89
imp 26116 89
all 26117
imp 26118 89
imp 26119 89
all 26120
imp 26121 89
imp 26111 848
imp 26123 89
imp 26124 89
imp 808 26125
imp 26126 89
imp 26127 89
all 26128
imp 26129 89
imp 26130 89
all 26131
imp 26132 89
= 25939 26020
imp 26134 89
all 26135
imp 26136 89
+ 26025 25937
= 17 26138
imp 26139 89
all 26140
imp 26141 89
imp 26142 89
imp 26137 26143
imp 26144 89
imp 26145 89
imp 26019 26146
imp 26147 89
imp 26148 89
imp 808 26149
imp 26150 89
imp 26151 89
all 26152
imp 26153 89
imp 26154 89
all 26155
imp 26156 89
imp 26133 26157
spec 25993 0 25994
spec 26158 51 26159
spec 1084 792 4882
mp 26122 26160 26161
subst 26069 26097 792 26108 26162
mp 26045 26096 26163
subst 25936 25997 4287 26012 26164
mp 25912 25996 26165
subst 25533 25626 25473 25879 26166
mp 25509 25625 26167
subst 18351 1 25473 26168 18371
+ 25461 51
= 26170 25473
= 25462 25473
imp 26172 89
spec 26173 51 4882
= 26170 1
+ 1 51
= 26170 26176
= 25461 1
+ 22857 20812
= 26179 1
+ 20812 20812
+ 51 26181
= 26182 216
= 26181 1
+ 19333 20812
+ 51 26185
= 26186 216
spec 20818 20812 20819
refl 26186
law 26189
subst 26187 26185 25628 26188 26190
spec 22880 20812 22881
subst 26184 26186 25629 26191 26192
refl 26182
law 26194
subst 26183 26181 25629 26193 26195
spec 25655 20812 25656
subst 26180 26182 25630 26196 26197
+ 22857 1204
= 26199 25653
refl 26199
law 26201
subst 26200 1204 20812 20843 26202
= 25461 21241
= 25460 1
* 19333 25459
= 26206 25828
= 25459 1
+ 0 19333
spec 3 19333 4882
= 25459 2
refl 25459
law 26212
subst 26211 792 19333 19355 26213
subst 26208 26209 19333 26210 26214
refl 26206
law 26216
subst 26207 25459 19333 26215 26217
* 1 25459
= 25460 26219
refl 25460
law 26221
subst 26220 25459 19333 26215 26222
subst 26205 26206 25791 26218 26223
subst 26205 25791 22857 25834 26224
refl 25461
law 26226
subst 26204 25460 22857 26225 26227
subst 26178 26199 26179 26203 26228
subst 26178 26179 25630 26198 26229
refl 26170
law 26231
subst 26177 25461 25630 26230 26232
subst 26175 25634 25631 25685 26233
subst 26175 25631 25473 25777 26234
mp 26171 26174 26235
intro 26236
subst 25466 25473 1 26169 26237
intro 26238
gen 26239
mp 25468 25469 26240
imp 4367 89
all 26242
spec 20212 4368 20214
+ 222 792
* 26245 26245
+ 26246 1204
+ 26247 1
= 26248 17
imp 26249 89
all 26250
imp 26251 89
+ 561 792
* 26253 26253
+ 26254 1204
+ 26255 1
= 26256 5
imp 26257 89
all 26258
imp 26259 89
= 169 4644
imp 26261 89
all 26262
imp 26263 89
imp 26264 4335
all 26265
all 26266
s 4340
* 26268 5
s 26269
= 562 26270
imp 26271 89
all 26272
imp 26273 89
* 1 26270
+ 26275 127
= 17 26276
imp 26277 89
all 26278
imp 26279 89
imp 26280 89
imp 26274 26281
imp 26282 89
imp 26283 89
imp 26267 26284
imp 26285 89
imp 26286 89
imp 808 26287
imp 26288 89
imp 26289 89
all 26290
imp 26291 89
imp 26292 89
all 26293
imp 26294 89
= 562 20168
imp 26296 89
all 26297
imp 26298 89
+ 20173 127
= 17 26300
imp 26301 89
all 26302
imp 26303 89
imp 26304 89
imp 26299 26305
imp 26306 89
imp 26307 89
imp 20165 26308
imp 26309 89
imp 26310 89
imp 808 26311
imp 26312 89
imp 26313 89
all 26314
imp 26315 89
imp 26316 89
all 26317
imp 26318 89
= 169 20763
imp 26320 89
all 26321
imp 26322 89
imp 26323 4335
all 26324
all 26325
* 21036 5
s 26327
= 665 26328
imp 26329 89
all 26330
imp 26331 89
* 1 26328
+ 26333 112
= 17 26334
imp 26335 89
all 26336
imp 26337 89
imp 26338 89
imp 26332 26339
imp 26340 89
imp 26341 89
imp 26326 26342
imp 26343 89
imp 26344 89
imp 808 26345
imp 26346 89
imp 26347 89
all 26348
imp 26349 89
imp 26350 89
all 26351
imp 26352 89
= 1 4320
imp 26353 26354
imp 26319 26355
= 562 20669
imp 26357 89
all 26358
imp 26359 89
+ 20674 127
= 17 26361
imp 26362 89
all 26363
imp 26364 89
imp 26365 89
imp 26360 26366
imp 26367 89
imp 26368 89
imp 20667 26369
imp 26370 89
imp 26371 89
imp 808 26372
imp 26373 89
imp 26374 89
all 26375
imp 26376 89
imp 26377 89
all 26378
imp 26379 89
= 169 21000
imp 26381 89
all 26382
imp 26383 89
imp 26384 4335
all 26385
all 26386
* 21064 5
s 26388
= 665 26389
imp 26390 89
all 26391
imp 26392 89
* 1 26389
+ 26394 112
= 17 26395
imp 26396 89
all 26397
imp 26398 89
imp 26399 89
imp 26393 26400
imp 26401 89
imp 26402 89
imp 26387 26403
imp 26404 89
imp 26405 89
imp 808 26406
imp 26407 89
imp 26408 89
all 26409
imp 26410 89
imp 26411 89
all 26412
imp 26413 89
imp 26414 26354
imp 26380 26415
all 26416
imp 1095 4335
all 26418
all 26419
imp 26420 1115
imp 26421 89
imp 26422 89
imp 808 26423
imp 26424 89
imp 26425 89
all 26426
imp 26427 89
imp 26428 89
all 26429
imp 26430 89
imp 26431 26354
imp 25574 26432
all 26433
all 26434
spec 1133 792 4882
spec 26435 20213 26436
spec 26417 1 26437
spec 26356 5 26438
mp 4367 26439 4882
= 1374 25598
imp 26441 89
all 26442
imp 26443 89
+ 25603 364
= 17 26445
imp 26446 89
all 26447
imp 26448 89
imp 26449 89
imp 26444 26450
imp 26451 89
imp 26452 89
imp 25596 26453
imp 26454 89
imp 26455 89
imp 808 26456
imp 26457 89
imp 26458 89
all 26459
imp 26460 89
imp 26461 89
all 26462
imp 26463 89
subst 26464 21109 21110 21266 4882
mp 26295 26440 26465
subst 18806 5 25872 26466 18808
+ 20266 1204
* 26468 792
+ 26469 1
= 26470 4320
imp 26471 89
all 26472
imp 26473 89
= 26248 26469
imp 26475 89
all 26476
imp 26477 89
* 20612 792
= 26256 26479
imp 26480 89
all 26481
imp 26482 89
+ 26479 1
= 26484 5
imp 26485 89
all 26486
imp 26487 89
imp 26488 26260
imp 26483 26489
+ 563 792
* 26491 26491
+ 26492 1204
+ 26493 1
= 26494 17
imp 26495 89
all 26496
imp 26497 89
= 26494 5
imp 26499 89
all 26500
imp 26501 89
imp 108 26502
imp 26498 26503
all 26504
* 4635 792
spec 125 25415 4882
spec 26505 26506 26507
spec 26490 25872 26508
* 792 17
+ 4755 26510
+ 26511 792
+ 25415 26512
= 26513 26506
spec 26476 26512 4882
* 792 112
+ 4763 26516
+ 26517 792
+ 26247 26518
= 26519 1
+ 4755 4755
+ 17 26521
+ 17 26522
+ 17 26523
+ 17 26524
+ 17 26525
+ 17 26526
+ 17 26527
+ 17 26528
+ 51 26529
+ 51 26530
+ 51 26531
+ 51 26532
+ 51 26533
+ 51 26534
+ 51 26535
+ 51 26536
+ 51 26537
+ 51 26538
+ 51 26539
+ 51 26540
+ 51 26541
+ 51 26542
= 1 26469
= 26469 1
+ 17 25030
+ 17 26546
+ 51 26547
+ 51 26548
+ 51 26549
+ 51 26550
+ 51 26551
+ 51 26552
+ 51 26553
* 26554 19333
+ 51 20278
+ 51 26556
+ 51 26557
* 26558 19333
= 26559 1
+ 19333 26541
spec 20818 26541 20819
* 26553 19333
+ 25782 26563
* 26557 19333
+ 25782 26565
= 26566 1
+ 19333 26563
+ 19333 26565
= 26569 20816
= 26565 1
+ 19333 26539
spec 20818 26539 20819
* 26552 19333
+ 25782 26574
* 26556 19333
+ 25782 26576
= 26577 1
+ 19333 26574
+ 19333 26576
= 26580 20816
= 26576 1
+ 19333 26537
spec 20818 26537 20819
* 26551 19333
+ 25782 26585
* 20278 19333
+ 25782 26587
= 26588 1
+ 19333 26585
+ 19333 26587
= 26591 20816
= 26587 1
+ 19333 26535
spec 20818 26535 20819
* 26550 19333
+ 25782 26596
* 20277 19333
+ 25782 26598
= 26599 1
+ 19333 26596
+ 19333 26598
= 26602 20816
= 26598 1
+ 19333 26533
spec 20818 26533 20819
* 26549 19333
+ 25782 26607
* 20276 19333
+ 25782 26609
= 26610 1
+ 19333 26607
+ 19333 26609
= 26613 20816
= 26609 1
+ 19333 26531
spec 20818 26531 20819
* 26548 19333
+ 25782 26618
* 20275 19333
+ 25782 26620
= 26621 1
+ 19333 26618
+ 19333 26620
= 26624 20816
= 26620 1
+ 19333 26529
spec 20818 26529 20819
* 26547 19333
+ 25782 26629
* 20274 19333
+ 25782 26631
= 26632 1
+ 19333 26629
+ 19333 26631
= 26635 20816
= 26631 1
+ 17 17
+ 26638 26527
+ 112 112
+ 26640 1
+ 112 113
= 26641 26642
+ 127 5
+ 26644 1
= 26645 21200
all 26646
spec 23 17 4882
spec 26647 17 26648
spec 26643 26527 26649
* 17 19333
* 26546 19333
+ 26651 26652
* 112 19333
* 20273 19333
+ 26654 26655
= 26656 1
+ 26638 26652
+ 26640 26655
= 26659 26641
= 26655 1
+ 26638 26525
spec 26643 26525 26649
* 25030 19333
+ 26651 26664
* 20272 19333
+ 26654 26666
= 26667 1
+ 26638 26664
+ 26640 26666
= 26670 26641
= 26666 1
+ 26638 26523
spec 26643 26523 26649
* 25029 19333
+ 26651 26675
* 20271 19333
+ 26654 26677
= 26678 1
+ 26638 26675
+ 26640 26677
= 26681 26641
= 26677 1
+ 26638 26521
spec 26643 26521 26649
* 4755 19333
+ 26651 26686
* 4763 19333
+ 26654 26688
= 26689 1
+ 26638 26686
+ 26640 26688
= 26692 26641
= 26688 1
* 4755 51
+ 26695 26695
* 4763 51
+ 26697 26697
= 26698 1
+ 4755 26695
+ 4763 26697
= 26701 25227
spec 53 4755 4882
refl 26700
law 26704
subst 26702 26695 4755 26703 26705
+ 1 26697
= 26698 26707
refl 26696
law 26709
subst 26708 26695 4755 26703 26710
subst 26699 26700 26521 26706 26711
* 4763 216
* 4763 1
+ 26697 26714
= 26713 26715
* 4795 8
* 4795 5
* 4795 1
+ 26718 26719
= 26717 26720
all 26721
spec 74 4755 4882
spec 26722 51 26723
spec 26716 51 26724
subst 26694 26696 26521 26712 26725
refl 26691
law 26727
subst 26693 26686 26521 26726 26728
+ 1 26688
= 26689 26730
= 26654 1
+ 24937 24937
+ 20381 20381
= 26734 1
+ 17 24937
+ 112 20381
= 26737 113
spec 53 17 4882
refl 26736
law 26740
subst 26738 24937 17 26739 26741
+ 1 20381
= 26734 26743
refl 26733
law 26745
subst 26744 24937 17 26739 26746
subst 26735 26736 26638 26742 26747
* 112 216
+ 20381 292
= 26749 26750
* 127 8
+ 24871 20401
= 26752 26753
all 26754
spec 74 17 4882
spec 26755 51 26756
spec 26751 51 26757
subst 26732 26733 26638 26748 26758
refl 26687
law 26760
subst 26731 26651 26638 26759 26761
subst 26690 26691 26684 26729 26762
* 20271 1
+ 292 26714
= 26764 26765
* 26644 1
+ 20401 59
= 26767 26768
all 26769
spec 80 17 4882
spec 26770 4755 26771
spec 26766 19333 26772
subst 26683 26687 26684 26763 26773
subst 26683 26684 26523 26685 26774
refl 26680
law 26776
subst 26682 26675 26523 26775 26777
+ 1 26677
= 26678 26779
refl 26676
law 26781
subst 26780 26651 26638 26759 26782
subst 26679 26680 26673 26778 26783
* 20272 1
+ 292 26764
= 26785 26786
spec 26770 25029 26771
spec 26787 19333 26788
subst 26672 26676 26673 26784 26789
subst 26672 26673 26525 26674 26790
refl 26669
law 26792
subst 26671 26664 26525 26791 26793
+ 1 26666
= 26667 26795
refl 26665
law 26797
subst 26796 26651 26638 26759 26798
subst 26668 26669 26662 26794 26799
* 20273 1
+ 292 26785
= 26801 26802
spec 26770 25030 26771
spec 26803 19333 26804
subst 26661 26665 26662 26800 26805
subst 26661 26662 26527 26663 26806
refl 26658
law 26808
subst 26660 26652 26527 26807 26809
+ 1 26655
= 26656 26811
refl 26653
law 26813
subst 26812 26651 26638 26759 26814
subst 26657 26658 26639 26810 26815
* 20274 1
+ 292 26801
= 26817 26818
spec 26770 26546 26771
spec 26819 19333 26820
subst 26637 26653 26639 26816 26821
subst 26637 26639 26529 26650 26822
refl 26634
law 26824
subst 26636 26629 26529 26823 26825
+ 1 26631
= 26632 26827
refl 26630
law 26829
subst 26828 25782 19333 25818 26830
subst 26633 26634 26627 26826 26831
* 20275 1
+ 55 26817
= 26833 26834
spec 20492 26547 20493
spec 26835 19333 26836
subst 26626 26630 26627 26832 26837
subst 26626 26627 26531 26628 26838
refl 26623
law 26840
subst 26625 26618 26531 26839 26841
+ 1 26620
= 26621 26843
refl 26619
law 26845
subst 26844 25782 19333 25818 26846
subst 26622 26623 26616 26842 26847
* 20276 1
+ 55 26833
= 26849 26850
spec 20492 26548 20493
spec 26851 19333 26852
subst 26615 26619 26616 26848 26853
subst 26615 26616 26533 26617 26854
refl 26612
law 26856
subst 26614 26607 26533 26855 26857
+ 1 26609
= 26610 26859
refl 26608
law 26861
subst 26860 25782 19333 25818 26862
subst 26611 26612 26605 26858 26863
* 20277 1
+ 55 26849
= 26865 26866
spec 20492 26549 20493
spec 26867 19333 26868
subst 26604 26608 26605 26864 26869
subst 26604 26605 26535 26606 26870
refl 26601
law 26872
subst 26603 26596 26535 26871 26873
+ 1 26598
= 26599 26875
refl 26597
law 26877
subst 26876 25782 19333 25818 26878
subst 26600 26601 26594 26874 26879
* 20278 1
+ 55 26865
= 26881 26882
spec 20492 26550 20493
spec 26883 19333 26884
subst 26593 26597 26594 26880 26885
subst 26593 26594 26537 26595 26886
refl 26590
law 26888
subst 26592 26585 26537 26887 26889
+ 1 26587
= 26588 26891
refl 26586
law 26893
subst 26892 25782 19333 25818 26894
subst 26589 26590 26583 26890 26895
* 26556 1
+ 55 26881
= 26897 26898
spec 20492 26551 20493
spec 26899 19333 26900
subst 26582 26586 26583 26896 26901
subst 26582 26583 26539 26584 26902
refl 26579
law 26904
subst 26581 26574 26539 26903 26905
+ 1 26576
= 26577 26907
refl 26575
law 26909
subst 26908 25782 19333 25818 26910
subst 26578 26579 26572 26906 26911
* 26557 1
+ 55 26897
= 26913 26914
spec 20492 26552 20493
spec 26915 19333 26916
subst 26571 26575 26572 26912 26917
subst 26571 26572 26541 26573 26918
refl 26568
law 26920
subst 26570 26563 26541 26919 26921
+ 1 26565
= 26566 26923
refl 26564
law 26925
subst 26924 25782 19333 25818 26926
subst 26567 26568 26561 26922 26927
* 26558 1
+ 55 26913
= 26929 26930
spec 20492 26553 20493
spec 26931 19333 26932
subst 26560 26564 26561 26928 26933
subst 26560 26561 26543 26562 26934
* 26554 792
* 26558 792
= 26937 26929
refl 26936
law 26939
subst 26938 792 19333 19355 26940
= 26469 25872
= 26468 1
+ 26551 20812
+ 20278 20812
= 26945 1
+ 26550 20812
+ 51 26947
+ 20277 20812
+ 51 26949
= 26950 216
= 26949 1
+ 26549 20812
+ 51 26953
+ 20276 20812
+ 51 26955
= 26956 216
= 26955 1
+ 26548 20812
+ 51 26959
+ 20275 20812
+ 51 26961
= 26962 216
= 26961 1
+ 26547 20812
+ 51 26965
+ 20274 20812
+ 51 26967
= 26968 216
= 26967 1
+ 51 26546
+ 51 26971
+ 51 26972
+ 17 26973
+ 51 20289
+ 112 26975
= 26976 1
+ 17 26972
+ 51 26978
= 20305 216
= 20304 1
+ 17 26971
+ 51 26982
= 20311 216
spec 21199 26546 21205
refl 26983
law 26986
subst 26984 26982 26548 26985 26987
spec 21199 26971 21205
subst 26981 26983 26549 26988 26989
refl 26979
law 26991
subst 26980 26978 26549 26990 26992
spec 21199 26972 21205
subst 26977 26979 26550 26993 26994
+ 26546 20812
+ 17 26996
+ 20273 20812
+ 112 26998
= 26999 113
= 26998 1
+ 51 25030
+ 51 27002
+ 51 27003
+ 17 27004
+ 51 20272
+ 51 27006
+ 51 27007
+ 112 27008
= 27009 1
+ 17 27003
+ 51 27011
+ 112 27007
+ 51 27013
= 27014 216
= 27013 1
+ 17 27002
+ 51 27017
+ 112 27006
+ 51 27019
= 27020 216
spec 21199 25030 21205
refl 27018
law 27023
subst 27021 27017 26971 27022 27024
spec 21199 27002 21205
subst 27016 27018 26972 27025 27026
refl 27012
law 27028
subst 27015 27011 26972 27027 27029
spec 21199 27003 21205
subst 27010 27012 26973 27030 27031
+ 25030 20812
+ 17 27033
+ 20272 20812
+ 112 27035
= 27036 113
= 27035 1
+ 51 25310
+ 51 27039
+ 17 27040
+ 51 20271
+ 51 27042
+ 51 27043
+ 112 27044
= 27045 1
+ 17 27039
+ 51 27047
+ 112 27043
+ 51 27049
= 27050 216
= 27049 1
+ 17 25310
+ 51 27053
+ 112 27042
+ 51 27055
= 27056 216
spec 21199 25029 21205
refl 27054
law 27059
subst 27057 27053 27002 27058 27060
spec 21199 25310 21205
subst 27052 27054 27003 27061 27062
refl 27048
law 27064
subst 27051 27047 27003 27063 27065
spec 21199 27039 21205
subst 27046 27048 27004 27066 27067
+ 25029 20812
+ 17 27069
+ 20271 20812
+ 112 27071
= 27072 113
= 27071 1
+ 51 4755
+ 51 27075
+ 51 27076
+ 17 27077
+ 51 4763
+ 51 27079
+ 51 27080
+ 112 27081
= 27082 1
+ 17 27076
+ 51 27084
+ 112 27080
+ 51 27086
= 27087 216
= 27086 1
+ 17 27075
+ 51 27090
+ 112 27079
+ 51 27092
= 27093 216
spec 21199 4755 21205
refl 27091
law 27096
subst 27094 27090 25310 27095 27097
spec 21199 27075 21205
subst 27089 27091 27039 27098 27099
refl 27085
law 27101
subst 27088 27084 27039 27100 27102
spec 21199 27076 21205
subst 27083 27085 27040 27103 27104
+ 4755 20812
+ 17 27106
+ 4763 20812
+ 112 27108
= 27109 113
= 27108 1
+ 4755 19333
+ 51 27112
+ 4763 19333
+ 51 27114
= 27115 216
= 27114 1
+ 51 25055
+ 4763 51
+ 51 27119
= 27120 216
+ 1 4763
= 25227 27122
spec 15 4755 4882
spec 27123 51 27124
refl 27118
law 27126
subst 27121 25055 27075 27125 27127
+ 4763 216
+ 51 25227
= 27129 27130
+ 4795 8
+ 5 24812
= 27132 27133
all 27134
spec 34 4755 4882
spec 27135 51 27136
spec 27131 51 27137
subst 27117 27118 27076 27128 27138
refl 27113
law 27140
subst 27116 27112 27076 27139 27141
spec 27131 19333 27137
subst 27111 27113 27077 27142 27143
refl 27107
law 27145
subst 27110 27106 27077 27144 27146
+ 20271 1
+ 112 25227
= 27148 27149
spec 26647 4755 26648
spec 27150 20812 27151
subst 27074 27107 27078 27147 27152
subst 27074 27078 27040 27105 27153
refl 27070
law 27155
subst 27073 27069 27040 27154 27156
+ 20272 1
+ 112 27148
= 27158 27159
spec 26647 25029 26648
spec 27160 20812 27161
subst 27038 27070 27041 27157 27162
subst 27038 27041 27004 27068 27163
refl 27034
law 27165
subst 27037 27033 27004 27164 27166
+ 20273 1
+ 112 27158
= 27168 27169
spec 26647 25030 26648
spec 27170 20812 27171
subst 27001 27034 27005 27167 27172
subst 27001 27005 26973 27032 27173
refl 26997
law 27175
subst 27000 26996 26973 27174 27176
+ 20274 1
+ 112 27168
= 27178 27179
spec 26647 26546 26648
spec 27180 20812 27181
subst 26970 26997 26974 27177 27182
subst 26970 26974 26550 26995 27183
refl 26966
law 27185
subst 26969 26965 26550 27184 27186
+ 20275 1
+ 51 27178
= 27188 27189
spec 12698 26547 12699
spec 27190 20812 27191
subst 26964 26966 26551 27187 27192
refl 26960
law 27194
subst 26963 26959 26551 27193 27195
+ 20276 1
+ 51 27188
= 27197 27198
spec 12698 26548 12699
spec 27199 20812 27200
subst 26958 26960 26552 27196 27201
refl 26954
law 27203
subst 26957 26953 26552 27202 27204
+ 20277 1
+ 51 27197
= 27206 27207
spec 12698 26549 12699
spec 27208 20812 27209
subst 26952 26954 26553 27205 27210
refl 26948
law 27212
subst 26951 26947 26553 27211 27213
+ 20278 1
+ 51 27206
= 27215 27216
spec 12698 26550 12699
spec 27217 20812 27218
subst 26946 26948 26554 27214 27219
+ 26551 1204
+ 20278 1204
= 27222 27215
refl 27221
law 27224
subst 27223 1204 20812 20843 27225
= 26468 21241
= 20266 1
* 21114 21114
= 20284 1
+ 21114 26972
= 20290 1
+ 21113 26972
+ 51 27233
= 20299 216
= 20298 1
spec 21148 26972 21149
subst 27236 26979 26550 26993 27237
refl 27234
law 27239
subst 27235 27233 26550 27238 27240
spec 21157 26972 21158
subst 27232 27234 26551 27241 27242
* 51 21114
* 21113 21114
+ 27244 27245
= 20349 1
+ 21114 27245
= 20354 21155
= 20348 1
+ 21114 25030
= 20358 1
+ 21113 25030
+ 51 27253
= 20362 216
spec 21148 25030 21149
refl 27254
law 27257
subst 27255 27253 26971 27256 27258
spec 21157 25030 21158
subst 27252 27254 26972 27259 27260
* 17 21114
+ 27244 27262
= 20373 1
+ 21114 27262
= 20377 21155
= 20372 1
+ 24937 24928
= 20383 1
+ 17 24928
= 20388 113
= 20382 1
= 20392 27122
refl 24938
law 27274
subst 27273 24937 17 26739 27275
spec 26751 17 26757
subst 27272 24938 25029 27276 27277
refl 27270
law 27279
subst 27271 24928 25029 27278 27280
+ 1 20382
= 20383 27282
refl 27268
law 27284
subst 27283 24937 17 26739 27285
subst 27269 27270 25030 27281 27286
spec 26751 21113 26757
subst 27267 27268 25030 27287 27288
refl 27265
law 27290
subst 27266 27262 25030 27289 27291
+ 1 20372
= 20373 27293
= 20347 1
+ 20431 24927
= 20433 1
+ 51 24927
= 20437 216
= 20432 1
= 20442 1
= 20446 216
spec 56 17 4882
refl 24967
law 27304
subst 27302 24963 17 27303 27305
+ 1 20441
= 20442 27307
refl 24964
law 27309
subst 27308 20431 51 20455 27310
subst 27301 24967 21113 27306 27311
spec 20462 17 20468
subst 27300 24964 21113 27312 27313
refl 27298
law 27315
subst 27299 24927 21113 27314 27316
+ 1 20432
= 20433 27318
refl 27296
law 27320
subst 27319 20431 51 20455 27321
subst 27297 27298 21114 27317 27322
spec 20462 21113 20468
subst 27295 27296 21114 27323 27324
refl 27263
law 27326
subst 27294 27244 21114 27325 27327
subst 27264 27265 27251 27292 27328
* 20282 1
+ 55 292
= 27330 27331
spec 20492 17 20493
spec 27332 21114 27333
subst 27250 27263 27251 27329 27334
subst 27250 27251 26972 27261 27335
refl 27248
law 27337
subst 27249 27245 26972 27336 27338
+ 1 20348
= 20349 27340
refl 27246
law 27342
subst 27341 27244 21114 27325 27343
subst 27247 27248 27231 27339 27344
* 20283 1
+ 55 27330
= 27346 27347
spec 20492 21113 20493
spec 27348 21114 27349
subst 27230 27246 27231 27345 27350
subst 27230 27231 26551 27243 27351
* 21114 4633
= 20587 27346
= 20265 1
= 20265 113
refl 4633
law 27357
subst 27356 792 19333 19355 27358
subst 27355 21193 21114 21207 27359
refl 27353
law 27361
subst 27354 4633 21114 27360 27362
* 1 20265
= 20266 27364
refl 4634
law 27366
subst 27365 4633 21114 27360 27367
subst 27228 27353 27229 27363 27368
subst 27228 27229 26551 27352 27369
refl 4635
law 27371
subst 27227 4634 26551 27370 27372
subst 26943 27221 26944 27226 27373
subst 26943 26944 26554 27220 27374
refl 26506
law 27376
subst 26942 4635 26554 27375 27377
subst 26545 26936 26555 26941 27378
subst 26545 26555 26543 26935 27379
subst 26544 26506 26543 27380 27377
+ 17 26547
+ 17 27382
+ 51 27383
+ 51 27384
+ 51 27385
+ 51 27386
+ 51 27387
+ 51 27388
+ 51 27389
+ 51 27390
+ 51 27391
+ 51 27392
+ 51 27393
+ 51 27394
+ 27395 27003
+ 112 20274
+ 112 27397
+ 51 27398
+ 51 27399
+ 51 27400
+ 51 27401
+ 51 27402
+ 51 27403
+ 51 27404
+ 51 27405
+ 51 27406
+ 51 27407
+ 51 27408
+ 51 27409
+ 27410 27007
= 27411 1
+ 27394 27003
+ 51 27413
+ 27409 27007
+ 51 27415
= 27416 216
= 27415 1
+ 27393 27003
+ 51 27419
+ 27408 27007
+ 51 27421
= 27422 216
= 27421 1
+ 27392 27003
+ 51 27425
+ 27407 27007
+ 51 27427
= 27428 216
= 27427 1
+ 27391 27003
+ 51 27431
+ 27406 27007
+ 51 27433
= 27434 216
= 27433 1
+ 27390 27003
+ 51 27437
+ 27405 27007
+ 51 27439
= 27440 216
= 27439 1
+ 27389 27003
+ 51 27443
+ 27404 27007
+ 51 27445
= 27446 216
= 27445 1
+ 27388 27003
+ 51 27449
+ 27403 27007
+ 51 27451
= 27452 216
= 27451 1
+ 27387 27003
+ 51 27455
+ 27402 27007
+ 51 27457
= 27458 216
= 27457 1
+ 27386 27003
+ 51 27461
+ 27401 27007
+ 51 27463
= 27464 216
= 27463 1
+ 27385 27003
+ 51 27467
+ 27400 27007
+ 51 27469
= 27470 216
= 27469 1
+ 27384 27003
+ 51 27473
+ 27399 27007
+ 51 27475
= 27476 216
= 27475 1
+ 27383 27003
+ 51 27479
+ 27398 27007
+ 51 27481
= 27482 216
= 27481 1
+ 51 26528
+ 51 27485
+ 17 27486
+ 4763 4763
+ 112 27488
+ 112 27489
+ 112 27490
+ 112 27491
+ 112 27492
+ 112 27493
+ 112 27494
+ 51 27495
+ 51 27496
+ 112 27497
= 27498 1
+ 17 27485
+ 51 27500
+ 112 27496
+ 51 27502
= 27503 216
spec 21199 26528 21205
refl 27501
law 27506
subst 27504 27500 26530 27505 27507
spec 21199 27485 21205
subst 27499 27501 26531 27508 27509
+ 27382 27003
+ 17 27511
+ 27397 27007
+ 112 27513
= 27514 113
= 27513 1
+ 51 26527
+ 51 27517
+ 17 27518
+ 51 27494
+ 51 27520
+ 112 27521
= 27522 1
+ 17 27517
+ 51 27524
+ 112 27520
+ 51 27526
= 27527 216
spec 21199 26527 21205
refl 27525
law 27530
subst 27528 27524 27485 27529 27531
spec 21199 27517 21205
subst 27523 27525 27486 27532 27533
+ 26547 27003
+ 17 27535
+ 20274 27007
+ 112 27537
= 27538 113
= 27537 1
+ 51 26526
+ 51 27541
+ 17 27542
+ 51 27493
+ 51 27544
+ 112 27545
= 27546 1
+ 17 27541
+ 51 27548
+ 112 27544
+ 51 27550
= 27551 216
spec 21199 26526 21205
refl 27549
law 27554
subst 27552 27548 27517 27553 27555
spec 21199 27541 21205
subst 27547 27549 27518 27556 27557
+ 26546 27003
+ 17 27559
+ 20273 27007
+ 112 27561
= 27562 113
= 27561 1
+ 51 26525
+ 51 27565
+ 17 27566
+ 51 27492
+ 51 27568
+ 112 27569
= 27570 1
+ 17 27565
+ 51 27572
+ 112 27568
+ 51 27574
= 27575 216
spec 21199 26525 21205
refl 27573
law 27578
subst 27576 27572 27541 27577 27579
spec 21199 27565 21205
subst 27571 27573 27542 27580 27581
+ 25030 27003
+ 17 27583
+ 20272 27007
+ 112 27585
= 27586 113
= 27585 1
+ 51 26524
+ 51 27589
+ 17 27590
+ 51 27491
+ 51 27592
+ 112 27593
= 27594 1
+ 17 27589
+ 51 27596
+ 112 27592
+ 51 27598
= 27599 216
spec 21199 26524 21205
refl 27597
law 27602
subst 27600 27596 27565 27601 27603
spec 21199 27589 21205
subst 27595 27597 27566 27604 27605
+ 25029 27003
+ 17 27607
+ 20271 27007
+ 112 27609
= 27610 113
= 27609 1
+ 51 26523
+ 51 27613
+ 17 27614
+ 51 27490
+ 51 27616
+ 112 27617
= 27618 1
+ 17 27613
+ 51 27620
+ 112 27616
+ 51 27622
= 27623 216
spec 21199 26523 21205
refl 27621
law 27626
subst 27624 27620 27589 27625 27627
spec 21199 27613 21205
subst 27619 27621 27590 27628 27629
+ 4755 27003
+ 17 27631
+ 4763 27007
+ 112 27633
= 27634 113
= 27633 1
+ 4755 27002
+ 51 27637
+ 4763 27006
+ 51 27639
= 27640 216
= 27639 1
+ 4755 25030
+ 51 27643
+ 4763 20272
+ 51 27645
= 27646 216
= 27645 1
+ 4755 25029
+ 17 27649
+ 4763 20271
+ 112 27651
= 27652 113
+ 4763 113
= 27654 27149
spec 27135 17 27136
spec 27655 4755 27656
refl 27650
law 27658
subst 27653 27649 26522 27657 27659
spec 27655 25029 27656
subst 27648 27650 26523 27660 27661
refl 27644
law 27663
subst 27647 27643 26523 27662 27664
spec 27131 25030 27137
subst 27642 27644 27613 27665 27666
refl 27638
law 27668
subst 27641 27637 27613 27667 27669
spec 27131 27002 27137
subst 27636 27638 27614 27670 27671
refl 27632
law 27673
subst 27635 27631 27614 27672 27674
spec 27150 27003 27151
subst 27612 27632 27615 27675 27676
subst 27612 27615 27590 27630 27677
refl 27608
law 27679
subst 27611 27607 27590 27678 27680
spec 27160 27003 27161
subst 27588 27608 27591 27681 27682
subst 27588 27591 27566 27606 27683
refl 27584
law 27685
subst 27587 27583 27566 27684 27686
spec 27170 27003 27171
subst 27564 27584 27567 27687 27688
subst 27564 27567 27542 27582 27689
refl 27560
law 27691
subst 27563 27559 27542 27690 27692
spec 27180 27003 27181
subst 27540 27560 27543 27693 27694
subst 27540 27543 27518 27558 27695
refl 27536
law 27697
subst 27539 27535 27518 27696 27698
+ 27397 1
+ 112 27178
= 27700 27701
spec 26647 26547 26648
spec 27702 27003 27703
subst 27516 27536 27519 27699 27704
subst 27516 27519 27486 27534 27705
refl 27512
law 27707
subst 27515 27511 27486 27706 27708
+ 27398 1
+ 112 27700
= 27710 27711
spec 26647 27382 26648
spec 27712 27003 27713
subst 27484 27512 27487 27709 27714
subst 27484 27487 26531 27510 27715
refl 27480
law 27717
subst 27483 27479 26531 27716 27718
+ 27399 1
+ 51 27710
= 27720 27721
spec 12698 27383 12699
spec 27722 27003 27723
subst 27478 27480 26532 27719 27724
refl 27474
law 27726
subst 27477 27473 26532 27725 27727
+ 27400 1
+ 51 27720
= 27729 27730
spec 12698 27384 12699
spec 27731 27003 27732
subst 27472 27474 26533 27728 27733
refl 27468
law 27735
subst 27471 27467 26533 27734 27736
+ 27401 1
+ 51 27729
= 27738 27739
spec 12698 27385 12699
spec 27740 27003 27741
subst 27466 27468 26534 27737 27742
refl 27462
law 27744
subst 27465 27461 26534 27743 27745
+ 27402 1
+ 51 27738
= 27747 27748
spec 12698 27386 12699
spec 27749 27003 27750
subst 27460 27462 26535 27746 27751
refl 27456
law 27753
subst 27459 27455 26535 27752 27754
+ 27403 1
+ 51 27747
= 27756 27757
spec 12698 27387 12699
spec 27758 27003 27759
subst 27454 27456 26536 27755 27760
refl 27450
law 27762
subst 27453 27449 26536 27761 27763
+ 27404 1
+ 51 27756
= 27765 27766
spec 12698 27388 12699
spec 27767 27003 27768
subst 27448 27450 26537 27764 27769
refl 27444
law 27771
subst 27447 27443 26537 27770 27772
+ 27405 1
+ 51 27765
= 27774 27775
spec 12698 27389 12699
spec 27776 27003 27777
subst 27442 27444 26538 27773 27778
refl 27438
law 27780
subst 27441 27437 26538 27779 27781
+ 27406 1
+ 51 27774
= 27783 27784
spec 12698 27390 12699
spec 27785 27003 27786
subst 27436 27438 26539 27782 27787
refl 27432
law 27789
subst 27435 27431 26539 27788 27790
+ 27407 1
+ 51 27783
= 27792 27793
spec 12698 27391 12699
spec 27794 27003 27795
subst 27430 27432 26540 27791 27796
refl 27426
law 27798
subst 27429 27425 26540 27797 27799
+ 27408 1
+ 51 27792
= 27801 27802
spec 12698 27392 12699
spec 27803 27003 27804
subst 27424 27426 26541 27800 27805
refl 27420
law 27807
subst 27423 27419 26541 27806 27808
+ 27409 1
+ 51 27801
= 27810 27811
spec 12698 27393 12699
spec 27812 27003 27813
subst 27418 27420 26542 27809 27814
refl 27414
law 27816
subst 27417 27413 26542 27815 27817
+ 27410 1
+ 51 27810
= 27819 27820
spec 12698 27394 12699
spec 27821 27003 27822
subst 27412 27414 26543 27818 27823
+ 27395 26512
+ 27410 26518
= 27826 27819
= 26518 1
+ 25030 19333
+ 20272 19333
= 27830 1
+ 25029 19333
+ 17 27832
+ 20271 19333
+ 112 27834
= 27835 113
= 27834 1
+ 17 27112
+ 112 27114
= 27839 113
refl 27838
law 27841
subst 27840 27112 27076 27139 27842
spec 27150 19333 27151
subst 27837 27838 27084 27843 27844
subst 27837 27084 27039 27100 27845
refl 27833
law 27847
subst 27836 27832 27039 27846 27848
spec 27160 19333 27161
subst 27831 27833 27047 27849 27850
subst 27831 27047 27003 27063 27851
+ 25030 792
+ 20272 792
= 27854 27158
refl 27853
law 27856
subst 27855 792 19333 19355 27857
+ 1 792
= 26518 27859
= 26517 1
+ 4755 26638
+ 4763 26640
= 27863 1
+ 112 4764
= 27865 113
spec 27123 17 27124
refl 25109
law 27868
subst 27866 24700 25029 27867 27869
spec 27655 17 27656
subst 27864 25109 25030 27870 27871
= 26517 25227
= 26516 1
* 19333 17
* 19333 112
= 27876 1
+ 24963 24963
+ 20441 20441
= 27879 1
+ 17 24963
+ 112 20441
= 27882 113
refl 27881
law 27884
subst 27883 24963 17 27303 27885
= 27879 27307
refl 27878
law 27888
subst 27887 24963 17 27303 27889
subst 27880 27881 26638 27886 27890
spec 25830 17 25831
subst 27877 27878 26638 27891 27892
= 26516 966
refl 26510
law 27895
subst 27894 792 19333 19355 27896
subst 27874 27875 26638 27893 27897
refl 26511
law 27899
subst 27873 26510 26638 27898 27900
subst 27861 27862 25030 27872 27901
refl 26512
law 27903
subst 27860 26511 25030 27902 27904
subst 27828 27853 27829 27858 27905
subst 27828 27829 27003 27852 27906
refl 27825
law 27908
subst 27827 26512 27003 27907 27909
+ 1 26518
= 26519 27911
= 26247 1
+ 27392 20812
+ 27407 20812
= 27915 1
+ 27391 20812
+ 51 27917
+ 27406 20812
+ 51 27919
= 27920 216
= 27919 1
+ 27390 20812
+ 51 27923
+ 27405 20812
+ 51 27925
= 27926 216
= 27925 1
+ 27389 20812
+ 51 27929
+ 27404 20812
+ 51 27931
= 27932 216
= 27931 1
+ 27388 20812
+ 51 27935
+ 27403 20812
+ 51 27937
= 27938 216
= 27937 1
+ 27387 20812
+ 51 27941
+ 27402 20812
+ 51 27943
= 27944 216
= 27943 1
+ 27386 20812
+ 51 27947
+ 27401 20812
+ 51 27949
= 27950 216
= 27949 1
+ 27385 20812
+ 51 27953
+ 27400 20812
+ 51 27955
= 27956 216
= 27955 1
+ 27384 20812
+ 51 27959
+ 27399 20812
+ 51 27961
= 27962 216
= 27961 1
+ 27383 20812
+ 51 27965
+ 27398 20812
+ 51 27967
= 27968 216
= 27967 1
+ 51 27382
+ 51 27971
+ 51 27972
+ 17 27973
+ 51 27397
+ 51 27975
+ 51 27976
+ 112 27977
= 27978 1
+ 17 27972
+ 51 27980
+ 112 27976
+ 51 27982
= 27983 216
= 27982 1
+ 17 27971
+ 51 27986
+ 112 27975
+ 51 27988
= 27989 216
spec 21199 27382 21205
refl 27987
law 27992
subst 27990 27986 27384 27991 27993
spec 21199 27971 21205
subst 27985 27987 27385 27994 27995
refl 27981
law 27997
subst 27984 27980 27385 27996 27998
spec 21199 27972 21205
subst 27979 27981 27386 27999 28000
+ 27382 20812
+ 17 28002
+ 27397 20812
+ 112 28004
= 28005 113
= 28004 1
+ 17 26550
+ 112 20277
= 28009 1
+ 17 26549
+ 51 28011
+ 112 20276
+ 51 28013
= 28014 216
= 28013 1
+ 17 26548
+ 51 28017
+ 112 20275
+ 51 28019
= 28020 216
spec 21199 26547 21205
refl 28018
law 28023
subst 28021 28017 27971 28022 28024
spec 21199 26548 21205
subst 28016 28018 27972 28025 28026
refl 28012
law 28028
subst 28015 28011 27972 28027 28029
spec 21199 26549 21205
subst 28010 28012 27973 28030 28031
+ 17 26965
+ 112 26967
= 28034 113
refl 28033
law 28036
subst 28035 26965 26550 27184 28037
spec 27702 20812 27703
subst 28007 28033 28008 28038 28039
subst 28007 28008 27973 28032 28040
refl 28003
law 28042
subst 28006 28002 27973 28041 28043
spec 27712 20812 27713
subst 27970 28003 27974 28044 28045
subst 27970 27974 27386 28001 28046
refl 27966
law 28048
subst 27969 27965 27386 28047 28049
spec 27722 20812 27723
subst 27964 27966 27387 28050 28051
refl 27960
law 28053
subst 27963 27959 27387 28052 28054
spec 27731 20812 27732
subst 27958 27960 27388 28055 28056
refl 27954
law 28058
subst 27957 27953 27388 28057 28059
spec 27740 20812 27741
subst 27952 27954 27389 28060 28061
refl 27948
law 28063
subst 27951 27947 27389 28062 28064
spec 27749 20812 27750
subst 27946 27948 27390 28065 28066
refl 27942
law 28068
subst 27945 27941 27390 28067 28069
spec 27758 20812 27759
subst 27940 27942 27391 28070 28071
refl 27936
law 28073
subst 27939 27935 27391 28072 28074
spec 27767 20812 27768
subst 27934 27936 27392 28075 28076
refl 27930
law 28078
subst 27933 27929 27392 28077 28079
spec 27776 20812 27777
subst 27928 27930 27393 28080 28081
refl 27924
law 28083
subst 27927 27923 27393 28082 28084
spec 27785 20812 27786
subst 27922 27924 27394 28085 28086
refl 27918
law 28088
subst 27921 27917 27394 28087 28089
spec 27794 20812 27795
subst 27916 27918 27395 28090 28091
+ 27392 1204
+ 27407 1204
= 28094 27792
refl 28093
law 28096
subst 28095 1204 20812 20843 28097
= 26247 21241
= 26246 1
* 21115 21115
* 21122 21122
= 28102 1
+ 51 27973
+ 51 28104
+ 51 28105
+ 21115 28106
+ 51 27977
+ 51 28108
+ 51 28109
+ 21122 28110
= 28111 1
+ 21114 28106
+ 51 28113
+ 20283 28110
+ 51 28115
= 28116 216
= 28115 1
+ 21113 28106
+ 51 28119
+ 20282 28110
+ 51 28121
= 28122 216
= 28121 1
+ 17 28106
+ 51 28125
+ 112 28110
+ 51 28127
= 28128 216
= 28127 1
+ 17 28105
+ 51 28131
+ 112 28109
+ 51 28133
= 28134 216
= 28133 1
+ 17 28104
+ 51 28137
+ 112 28108
+ 51 28139
= 28140 216
= 28139 1
+ 51 27974
+ 51 27978
= 28144 216
refl 28143
law 28146
subst 28145 27974 27386 28001 28147
spec 21199 27973 21205
subst 28142 28143 27387 28148 28149
refl 28138
law 28151
subst 28141 28137 27387 28150 28152
spec 21199 28104 21205
subst 28136 28138 27388 28153 28154
refl 28132
law 28156
subst 28135 28131 27388 28155 28157
spec 21199 28105 21205
subst 28130 28132 27389 28158 28159
refl 28126
law 28161
subst 28129 28125 27389 28160 28162
spec 21148 28106 21149
subst 28124 28126 27390 28163 28164
refl 28120
law 28166
subst 28123 28119 27390 28165 28167
spec 21157 28106 21158
subst 28118 28120 27391 28168 28169
refl 28114
law 28171
subst 28117 28113 27391 28170 28172
spec 21166 28106 21167
subst 28112 28114 27392 28173 28174
* 51 21115
* 21114 21115
+ 28176 28177
* 51 21122
* 20283 21122
+ 28179 28180
= 28181 1
+ 21115 28177
+ 21122 28180
= 28184 21164
= 28180 1
+ 21115 26550
+ 21122 20277
= 28188 1
+ 21114 26550
+ 51 28190
+ 20283 20277
+ 51 28192
= 28193 216
= 28192 1
+ 21113 26550
+ 51 28196
+ 20282 20277
+ 51 28198
= 28199 216
= 28198 1
+ 51 28008
+ 51 28009
= 28203 216
refl 28202
law 28205
subst 28204 28008 27973 28032 28206
spec 21148 26550 21149
subst 28201 28202 28104 28207 28208
refl 28197
law 28210
subst 28200 28196 28104 28209 28211
spec 21157 26550 21158
subst 28195 28197 28105 28212 28213
refl 28191
law 28215
subst 28194 28190 28105 28214 28216
spec 21166 26550 21167
subst 28189 28191 28106 28217 28218
* 21113 21115
+ 28176 28220
* 20282 21122
+ 28179 28222
= 28223 1
+ 21115 28220
+ 21122 28222
= 28226 21164
= 28222 1
+ 21115 26546
+ 21122 20273
= 28230 1
+ 21114 26546
+ 51 28232
+ 20283 20273
+ 51 28234
= 28235 216
= 28234 1
+ 21113 26546
+ 51 28238
+ 20282 20273
+ 51 28240
= 28241 216
spec 21148 26546 21149
refl 28239
law 28244
subst 28242 28238 26548 28243 28245
spec 21157 26546 21158
subst 28237 28239 26549 28246 28247
refl 28233
law 28249
subst 28236 28232 26549 28248 28250
spec 21166 26546 21167
subst 28231 28233 26550 28251 28252
* 17 21115
+ 28176 28254
* 112 21122
+ 28179 28256
= 28257 1
+ 21115 28254
+ 21122 28256
= 28260 21164
= 28256 1
+ 24937 27262
+ 20381 20372
= 28264 1
+ 17 27262
+ 112 20372
= 28267 113
refl 28266
law 28269
subst 28268 27262 25030 27289 28270
= 28264 27293
refl 28263
law 28273
subst 28272 24937 17 26739 28274
subst 28265 28266 26546 28271 28275
spec 26751 21114 26757
subst 28262 28263 26546 28276 28277
refl 28259
law 28279
subst 28261 28254 26546 28278 28280
+ 1 28256
= 28257 28282
= 28179 1
+ 20431 27244
+ 20431 20347
= 28286 1
+ 51 27244
+ 51 20347
= 28289 216
refl 28288
law 28291
subst 28290 27244 21114 27325 28292
+ 1 20347
= 28286 28294
refl 28285
law 28296
subst 28295 20431 51 20455 28297
subst 28287 28288 21115 28293 28298
spec 20462 21114 20468
subst 28284 28285 21115 28299 28300
refl 28255
law 28302
subst 28283 28176 21115 28301 28303
subst 28258 28259 28229 28281 28304
spec 27332 21115 27333
subst 28228 28255 28229 28305 28306
subst 28228 28229 26550 28253 28307
refl 28225
law 28309
subst 28227 28220 26550 28308 28310
+ 1 28222
= 28223 28312
refl 28221
law 28314
subst 28313 28176 21115 28301 28315
subst 28224 28225 28187 28311 28316
spec 27348 21115 27349
subst 28186 28221 28187 28317 28318
subst 28186 28187 28106 28219 28319
refl 28183
law 28321
subst 28185 28177 28106 28320 28322
+ 1 28180
= 28181 28324
refl 28178
law 28326
subst 28325 28176 21115 28301 28327
subst 28182 28183 28107 28323 28328
* 21122 1
+ 55 27346
= 28330 28331
spec 20492 21114 20493
spec 28332 21115 28333
subst 28103 28178 28107 28329 28334
subst 28103 28107 27392 28175 28335
* 21115 25413
* 21122 26245
= 28338 28330
= 26245 1
+ 21113 19333
+ 20282 19333
= 28342 1
spec 21148 19333 21149
subst 28343 21194 21115 21210 28344
+ 21113 792
+ 20282 792
= 28347 21146
refl 28346
law 28349
subst 28348 792 19333 19355 28350
= 26245 27859
refl 25413
law 28353
subst 28352 168 21113 21260 28354
subst 28340 28346 28341 28351 28355
subst 28340 28341 21115 28345 28356
refl 28337
law 28358
subst 28339 25413 21115 28357 28359
* 1 26245
= 26246 28361
refl 25414
law 28363
subst 28362 25413 21115 28357 28364
subst 28100 28337 28101 28360 28365
subst 28100 28101 27392 28336 28366
refl 25415
law 28368
subst 28099 25414 27392 28367 28369
subst 27913 28093 27914 28098 28370
subst 27913 27914 27395 28092 28371
refl 26513
law 28373
subst 27912 25415 27395 28372 28374
subst 26520 27825 27396 27910 28375
subst 26520 27396 26543 27824 28376
subst 26520 26543 26506 27381 28377
mp 26514 26515 28378
intro 28379
mp 26478 26509 28380
= 793 792
imp 28382 89
all 28383
imp 28384 89
+ 26468 1
= 28386 5
imp 28387 89
all 28388
imp 28389 89
= 20613 17
imp 28391 89
all 28392
imp 28393 89
= 793 5
imp 28395 89
all 28396
imp 28397 89
= 26484 69
imp 28399 89
all 28400
imp 28401 89
imp 28398 28402
imp 28394 28403
= 20651 112
imp 28405 89
all 28406
imp 28407 89
* 20650 17
+ 28409 1
= 28410 148
imp 28411 89
all 28412
imp 28413 89
imp 108 28414
imp 28408 28415
all 28416
+ 20633 1204
+ 28418 1
= 28419 112
imp 28420 89
all 28421
imp 28422 89
* 28418 17
+ 28424 1
= 28425 148
imp 28426 89
all 28427
imp 28428 89
imp 108 28429
imp 28423 28430
all 28431
all 28432
spec 157 4635 4882
spec 28433 1 28434
spec 28417 792 28435
spec 28404 792 28436
= 20613 5
imp 28438 89
all 28439
imp 28440 89
imp 20193 28441
spec 28442 1 4882
mp 4367 28443 4882
mp 28390 28437 28444
spec 92 792 4882
mp 28385 28445 28446
mp 26474 28381 28447
subst 26260 25872 5 26467 28448
mp 26252 4882 28449
intro 28450
gen 28451
mp 26243 26244 28452
intro 28453
dne 28454
intro 28455
gen 28456
intro 28457
gen 28458
mp 25424 26241 28459
mp 4643 25377 28460
intro 28461
mp 4595 28462 20085
intro 28463
s 3762
+ 28465 1
= 28466 3590
imp 28467 89
all 28468
imp 28469 89
+ 3595 3762
= 112 28471
imp 28472 89
all 28473
imp 28474 89
imp 28475 89
imp 28470 28476
imp 28477 89
imp 28478 3884
imp 28479 89
imp 28480 89
imp 3859 28481
imp 28482 89
imp 28483 89
imp 3573 28484
imp 28485 89
imp 28486 89
all 28487
imp 28488 89
imp 28489 89
all 28490
imp 28491 89
imp 28492 89
all 28493
imp 28494 89
imp 4018 108
imp 28495 28496
all 28497
all 28498
imp 4470 28499
all 28500
imp 18096 108
imp 16139 28502
all 28503
all 28504
ind 4470
imp 18350 121
spec 110 5 4882
spec 28507 1 28508
spec 4062 17 4882
spec 18485 51 28510
spec 18453 5 28511
spec 18422 1 28512
mp 16139 28513 4882
mp 18114 28514 18509
mp 104 28509 28515
intro 28516
intro 28517
gen 28518
gen 28519
mp 28505 28506 28520
imp 4111 3887
imp 28522 89
imp 28523 89
imp 3573 28524
imp 28525 89
imp 28526 89
all 28527
imp 28528 89
imp 28529 89
all 28530
imp 28531 89
imp 28532 89
all 28533
imp 28534 89
imp 28535 89
imp 16890 28536
imp 28537 89
imp 28538 89
all 28539
spec 18536 1 18588
mp 4018 28541 4882
s 3805
+ 28543 1
= 28544 3590
imp 28545 89
all 28546
imp 28547 89
+ 3595 3805
= 112 28549
imp 28550 89
all 28551
imp 28552 89
imp 28553 89
imp 28548 28554
imp 28555 89
imp 28556 4509
imp 28557 89
imp 28558 89
imp 4111 28559
imp 28560 89
imp 28561 89
imp 3573 28562
imp 28563 89
imp 28564 89
all 28565
imp 28566 89
imp 28567 89
all 28568
imp 28569 89
imp 28570 89
all 28571
imp 28572 89
= 3924 5
imp 28574 89
all 28575
imp 28576 89
= 3676 17
imp 28578 89
all 28579
imp 28580 89
s 7164
+ 28582 1
= 28583 3590
imp 28584 89
all 28585
imp 28586 89
+ 3595 7164
= 112 28588
imp 28589 89
all 28590
imp 28591 89
imp 28592 89
imp 28587 28593
imp 28594 89
imp 28595 7190
imp 28596 89
imp 28597 89
imp 4496 28598
imp 28599 89
imp 28600 89
imp 3573 28601
imp 28602 89
imp 28603 89
all 28604
imp 28605 89
imp 28606 89
all 28607
imp 28608 89
imp 28609 89
all 28610
imp 28611 89
imp 18215 635
imp 28612 28613
imp 28581 28614
= 3763 112
imp 28616 89
all 28617
imp 28618 89
s 7365
+ 28620 1
= 28621 3590
imp 28622 89
all 28623
imp 28624 89
+ 3595 7365
= 112 28626
imp 28627 89
all 28628
imp 28629 89
imp 28630 89
imp 28625 28631
imp 28632 89
imp 28633 3884
imp 28634 89
imp 28635 89
imp 4540 28636
imp 28637 89
imp 28638 89
imp 3573 28639
imp 28640 89
imp 28641 89
all 28642
imp 28643 89
imp 28644 89
all 28645
imp 28646 89
imp 28647 89
all 28648
imp 28649 89
imp 18735 108
imp 28650 28651
imp 28619 28652
all 28653
= 3806 112
imp 28655 89
all 28656
imp 28657 89
s 7594
+ 28659 1
= 28660 3590
imp 28661 89
all 28662
imp 28663 89
+ 3595 7594
= 112 28665
imp 28666 89
all 28667
imp 28668 89
imp 28669 89
imp 28664 28670
imp 28671 89
imp 28672 3884
imp 28673 89
imp 28674 89
imp 16560 28675
imp 28676 89
imp 28677 89
imp 3573 28678
imp 28679 89
imp 28680 89
all 28681
imp 28682 89
imp 28683 89
all 28684
imp 28685 89
imp 28686 89
all 28687
imp 28688 89
imp 16560 3833
imp 28690 89
imp 28691 89
imp 3573 28692
imp 28693 89
imp 28694 89
all 28695
imp 28696 89
imp 28697 89
all 28698
imp 28699 89
imp 28700 89
all 28701
imp 28702 89
imp 28703 108
imp 28689 28704
imp 28658 28705
all 28706
all 28707
imp 17885 4377
imp 28709 89
imp 28710 89
imp 3573 28711
imp 28712 89
imp 28713 89
all 28714
imp 28715 89
imp 28716 89
all 28717
imp 28718 89
imp 28719 89
all 28720
imp 28721 89
imp 17899 108
imp 28722 28723
imp 132 28724
all 28725
all 28726
all 28727
spec 4412 127 4882
spec 28728 4940 28729
spec 28708 1 28730
spec 28654 17 28731
spec 28615 5 28732
+ 563 127
s 28734
+ 28735 1
= 28736 5
imp 28737 89
all 28738
imp 28739 89
= 3924 28735
imp 28741 89
all 28742
imp 28743 89
+ 864 364
s 28745
= 3676 28746
imp 28747 89
all 28748
imp 28749 89
+ 28746 1
= 28751 5
imp 28752 89
all 28753
imp 28754 89
= 3676 5
imp 28756 89
all 28757
imp 28758 89
imp 28755 28759
imp 28750 28760
= 3763 17
imp 28762 89
all 28763
imp 28764 89
= 3763 5
imp 28766 89
all 28767
imp 28768 89
imp 108 28769
imp 28765 28770
all 28771
+ 561 112
s 28773
spec 125 4940 4882
spec 28772 28774 28775
spec 28761 1 28776
+ 4940 127
= 28778 28774
spec 28742 127 4882
+ 888 364
= 28781 1
+ 112 127
+ 51 28783
+ 51 28784
= 1 28735
= 28735 1
+ 28784 51
+ 127 364
+ 51 28789
+ 28790 51
= 28791 1
+ 28783 51
+ 51 28793
+ 28789 51
+ 51 28795
= 28796 216
= 28795 1
+ 112 12652
spec 20317 127 20323
+ 112 12707
+ 127 12712
= 28802 128
refl 28801
law 28804
subst 28803 12707 12652 12711 28805
+ 28789 1
+ 127 4786
= 28807 28808
+ 475 1
= 28810 20318
all 28811
spec 23 112 4882
spec 28812 127 28813
spec 28809 51 28814
subst 28798 28801 28799 28806 28815
subst 28798 28799 28784 28800 28816
refl 28794
law 28818
subst 28797 28793 28784 28817 28819
+ 28790 1
+ 51 28807
= 28821 28822
spec 12698 28783 12699
spec 28823 51 28824
subst 28792 28794 28785 28820 28825
s 28784
= 1 28791
+ 28784 0
s 28829
+ 28790 0
s 28831
= 28832 193
add0 28784
law 28834
refl 28830
law 28836
subst 28833 28829 28784 28835 28837
addS 28784 0
law 28839
subst 28792 28830 28827 28838 28840
refl 28788
law 28842
subst 28828 28788 28827 28841 28843
= 28735 193
= 28734 1
+ 12652 112
+ 12655 127
= 28848 1
+ 127 112
+ 51 28850
+ 364 127
+ 51 28852
= 28853 216
spec 12709 112 12710
refl 28851
law 28856
subst 28854 28850 28783 28855 28857
spec 12786 112 12787
subst 28849 28851 28784 28858 28859
= 28734 20525
refl 28773
law 28862
subst 28861 561 12652 12731 28863
subst 28846 28847 28784 28860 28864
refl 28774
law 28866
subst 28845 28773 28784 28865 28867
subst 28787 28827 28788 28844 28868
subst 28787 28788 28785 28826 28869
subst 28786 28774 28785 28870 28867
+ 20283 127
+ 20285 364
= 28873 1
+ 20282 127
+ 51 28875
+ 12652 364
+ 51 28877
= 28878 216
spec 20334 127 20335
refl 28876
law 28881
subst 28879 28875 28784 28880 28882
spec 20343 127 20344
subst 28874 28876 28785 28883 28884
= 28781 12708
refl 28778
law 28887
subst 28886 4940 20283 20575 28888
subst 28782 28872 28785 28885 28889
subst 28782 28785 28774 28871 28890
mp 28779 28780 28891
intro 28892
mp 28744 28777 28893
imp 16927 28755
imp 7607 3622
imp 28896 89
imp 28897 89
imp 3573 28898
imp 28899 89
imp 28900 89
all 28901
imp 28902 89
imp 28903 89
all 28904
imp 28905 89
imp 28906 89
all 28907
imp 28908 89
+ 1091 17
s 28910
+ 28911 1
= 28912 5
imp 28913 89
all 28914
imp 28915 89
imp 28909 28916
all 28917
spec 4073 561 4882
spec 28918 112 28919
spec 28895 1 28920
mp 16890 28921 4882
mp 28740 28894 28922
mp 28577 28733 28923
mp 28573 28924 4882
mp 28535 28925 4882
intro 28926
mp 28535 4882 4882
intro 28928
intro 28929
mp 28537 4882 28930
intro 28931
dne 28932
mp 28535 28927 28933
intro 28934
mp 28537 4882 18875
intro 28936
dne 28937
mp 16890 28935 28938
intro 28939
mp 28538 28940 4882
mp 117 4882 28941
intro 28942
gen 28943
mp 28540 28542 28944
intro 28945
dne 28946
intro 28947
intro 28948
gen 28949
gen 28950
intro 28951
gen 28952
mp 28501 28521 28953
gen 28954
mp 4472 28464 28955
intro 28956
imp 18670 89
imp 16804 121
imp 17789 28959
spec 22547 6 22548
spec 28960 1 28961
mp 16798 28962 16812
imp 4111 18815
imp 28964 89
imp 28965 89
imp 3573 28966
imp 28967 89
imp 28968 89
all 28969
imp 28970 89
imp 28971 89
all 28972
imp 28973 89
imp 28974 89
all 28975
imp 28976 89
imp 3859 16965
imp 28978 89
imp 28979 89
imp 3573 28980
imp 28981 89
imp 28982 89
all 28983
imp 28984 89
imp 28985 89
all 28986
imp 28987 89
imp 28988 89
all 28989
imp 28990 89
imp 28991 16804
imp 28977 28992
imp 18979 28993
imp 4496 17400
imp 28995 89
imp 28996 89
imp 3573 28997
imp 28998 89
imp 28999 89
all 29000
imp 29001 89
imp 29002 89
all 29003
imp 29004 89
imp 29005 89
all 29006
imp 29007 89
imp 4111 17359
imp 29009 89
imp 29010 89
imp 3573 29011
imp 29012 89
imp 29013 89
all 29014
imp 29015 89
imp 29016 89
all 29017
imp 29018 89
imp 29019 89
all 29020
imp 29021 89
imp 29022 186
imp 29008 29023
imp 4794 29024
all 29025
= 665 512
imp 29027 89
all 29028
imp 29029 89
imp 3588 19546
imp 29031 89
imp 29032 89
imp 3573 29033
imp 29034 89
imp 29035 89
all 29036
imp 29037 89
imp 29038 89
all 29039
imp 29040 89
imp 29041 89
all 29042
imp 29043 89
imp 4496 17484
imp 29045 89
imp 29046 89
imp 3573 29047
imp 29048 89
imp 29049 89
all 29050
imp 29051 89
imp 29052 89
all 29053
imp 29054 89
imp 29055 89
all 29056
imp 29057 89
imp 29058 186
imp 29044 29059
imp 29030 29060
all 29061
all 29062
imp 3588 19404
imp 29064 89
imp 29065 89
imp 3573 29066
imp 29067 89
imp 29068 89
all 29069
imp 29070 89
imp 29071 89
all 29072
imp 29073 89
imp 29074 89
all 29075
imp 29076 89
imp 3859 19194
imp 29078 89
imp 29079 89
imp 3573 29080
imp 29081 89
imp 29082 89
all 29083
imp 29084 89
imp 29085 89
all 29086
imp 29087 89
imp 29088 89
all 29089
imp 29090 89
imp 29091 186
imp 29077 29092
imp 4098 29093
all 29094
all 29095
all 29096
spec 4221 127 4882
spec 29097 17 29098
spec 29063 112 29099
spec 29026 5 29100
spec 28994 1 29101
imp 18736 89
imp 29103 19063
imp 22506 29104
spec 210 112 4882
spec 29105 17 29106
mp 132 29107 4882
mp 28958 29108 4882
mp 720 29102 29109
mp 4427 29110 4882
mp 4441 29111 4882
mp 186 28963 29112
mp 108 4882 29113
intro 29114
imp 3859 18815
imp 29116 89
imp 29117 89
imp 3573 29118
imp 29119 89
imp 29120 89
all 29121
imp 29122 89
imp 29123 89
all 29124
imp 29125 89
imp 29126 89
all 29127
imp 29128 89
imp 28991 18350
imp 29129 29130
imp 4111 17400
imp 29132 89
imp 29133 89
imp 3573 29134
imp 29135 89
imp 29136 89
all 29137
imp 29138 89
imp 29139 89
all 29140
imp 29141 89
imp 29142 89
all 29143
imp 29144 89
imp 29022 104
imp 29145 29146
all 29147
spec 18485 127 28510
spec 29148 5 29149
spec 29131 1 29150
imp 19274 18815
imp 29152 89
imp 29153 89
imp 3573 29154
imp 29155 89
imp 29156 89
all 29157
imp 29158 89
imp 29159 89
all 29160
imp 29161 89
imp 29162 89
all 29163
imp 29164 89
subst 29165 112 17 4882 4882
mp 4197 29151 29166
mp 4441 29167 4882
mp 104 28509 29168
mp 108 4882 29169
intro 29170
mp 28958 29115 29171
intro 29172
dne 29173
intro 29174
intro 29175
intro 29176
gen 29177
gen 29178
gen 29179
gen 29180
gen 29181
mp 4449 28957 29182
intro 29183
imp 4496 20720
imp 29185 89
imp 29186 89
imp 3573 29187
imp 29188 89
imp 29189 89
all 29190
imp 29191 89
imp 29192 89
all 29193
imp 29194 89
imp 29195 89
all 29196
imp 29197 89
imp 18926 16804
imp 29198 29199
imp 18979 29200
imp 4540 20740
imp 29202 89
imp 29203 89
imp 3573 29204
imp 29205 89
imp 29206 89
all 29207
imp 29208 89
imp 29209 89
all 29210
imp 29211 89
imp 29212 89
all 29213
imp 29214 89
imp 4540 4200
imp 29216 89
imp 29217 89
imp 3573 29218
imp 29219 89
imp 29220 89
all 29221
imp 29222 89
imp 29223 89
all 29224
imp 29225 89
imp 29226 89
all 29227
imp 29228 89
imp 29229 186
imp 29215 29230
imp 4794 29231
all 29232
imp 16560 3961
imp 29234 89
imp 29235 89
imp 3573 29236
imp 29237 89
imp 29238 89
all 29239
imp 29240 89
imp 29241 89
all 29242
imp 29243 89
imp 29244 89
all 29245
imp 29246 89
imp 16560 16965
imp 29248 89
imp 29249 89
imp 3573 29250
imp 29251 89
imp 29252 89
all 29253
imp 29254 89
imp 29255 89
all 29256
imp 29257 89
imp 29258 89
all 29259
imp 29260 89
imp 29261 186
imp 29247 29262
imp 29030 29263
all 29264
all 29265
imp 17885 4140
imp 29267 89
imp 29268 89
imp 3573 29269
imp 29270 89
imp 29271 89
all 29272
imp 29273 89
imp 29274 89
all 29275
imp 29276 89
imp 29277 89
all 29278
imp 29279 89
imp 29280 186
imp 18783 29281
imp 4098 29282
all 29283
all 29284
all 29285
spec 4161 127 4882
spec 29286 17 29287
spec 29266 112 29288
spec 29233 5 29289
spec 29201 1 29290
mp 720 29291 29109
mp 4391 29292 4882
mp 4405 29293 4882
mp 186 28963 29294
mp 108 4882 29295
intro 29296
imp 18926 18350
imp 4526 29298
imp 4540 4183
imp 29300 89
imp 29301 89
imp 3573 29302
imp 29303 89
imp 29304 89
all 29305
imp 29306 89
imp 29307 89
all 29308
imp 29309 89
imp 29310 89
all 29311
imp 29312 89
imp 29229 104
imp 29313 29314
all 29315
imp 28703 104
imp 29247 29317
all 29318
all 29319
spec 4062 127 4882
spec 29320 17 29321
spec 29316 5 29322
spec 29299 1 29323
subst 18604 112 17 4882 4882
mp 4125 29324 29325
mp 4405 29326 4882
mp 104 28509 29327
mp 108 4882 29328
intro 29329
mp 28958 29297 29330
intro 29331
dne 29332
intro 29333
intro 29334
intro 29335
gen 29336
gen 29337
gen 29338
gen 29339
gen 29340
mp 4413 29184 29341
intro 29342
imp 4300 4452
imp 29344 89
imp 29345 89
imp 3573 29346
imp 29347 89
imp 29348 89
all 29349
imp 29350 89
imp 29351 89
all 29352
imp 29353 89
imp 29354 89
all 29355
imp 29356 89
= 169 20087
imp 29358 89
all 29359
imp 29360 89
imp 29361 4335
all 29362
all 29363
s 21524
* 29365 5
s 29366
= 665 29367
imp 29368 89
all 29369
imp 29370 89
* 1 29367
+ 29372 112
= 17 29373
imp 29374 89
all 29375
imp 29376 89
imp 29377 89
imp 29371 29378
imp 29379 89
imp 29380 89
imp 29364 29381
imp 29382 89
imp 29383 89
imp 808 29384
imp 29385 89
imp 29386 89
all 29387
imp 29388 89
imp 29389 89
all 29390
imp 29391 89
imp 29392 4369
imp 29357 29393
all 29394
all 29395
imp 4373 29396
all 29397
imp 4300 7132
imp 29399 89
imp 29400 89
imp 3573 29401
imp 29402 89
imp 29403 89
all 29404
imp 29405 89
imp 29406 89
all 29407
imp 29408 89
imp 29409 89
all 29410
imp 29411 89
imp 25458 4369
imp 29412 29413
all 29414
all 29415
ind 4373
* 792 51
+ 29418 1204
+ 29419 1204
= 29420 1
+ 25628 20812
= 29422 1
+ 51 26179
= 29424 216
refl 29424
law 29426
subst 29425 26179 25630 26198 29427
spec 25664 20812 25665
subst 29423 29424 25631 29428 29429
+ 25628 1204
= 29431 25662
refl 29431
law 29433
subst 29432 1204 20812 20843 29434
= 29420 21241
= 29419 1
+ 19333 1204
= 29438 20816
refl 29438
law 29440
subst 29439 1204 20812 20843 29441
= 29419 21241
= 29418 1
* 19333 51
= 29445 1
spec 25830 51 25831
subst 29446 25804 19333 25816 29447
= 29418 52
refl 29418
law 29450
subst 29449 792 19333 19355 29451
subst 29444 29445 19333 29448 29452
refl 29419
law 29454
subst 29443 29418 19333 29453 29455
subst 29437 29438 26185 29442 29456
subst 29437 26185 25628 26188 29457
refl 29420
law 29459
subst 29436 29419 25628 29458 29460
subst 29421 29431 29422 29435 29461
subst 29421 29422 25631 29430 29462
subst 29421 25631 25473 25777 29463
subst 29421 25473 1 26169 29464
= 20213 21241
imp 4266 16125
imp 29467 89
imp 29468 89
imp 3573 29469
imp 29470 89
imp 29471 89
all 29472
imp 29473 89
imp 29474 89
all 29475
imp 29476 89
imp 29477 89
all 29478
imp 29479 89
imp 4266 3744
imp 29481 89
imp 29482 89
imp 3573 29483
imp 29484 89
imp 29485 89
all 29486
imp 29487 89
imp 29488 89
all 29489
imp 29490 89
imp 29491 89
all 29492
imp 29493 89
= 1 29419
imp 29494 29495
spec 4285 51 4882
spec 29496 5 29497
imp 4300 3703
imp 29499 89
imp 29500 89
imp 3573 29501
imp 29502 89
imp 29503 89
all 29504
imp 29505 89
imp 29506 89
all 29507
imp 29508 89
imp 29509 89
all 29510
imp 29511 89
imp 29512 29494
spec 3760 792 4882
spec 29513 5 29514
mp 29412 29515 4882
mp 29480 29498 29516
subst 29466 5 29419 29517 20658
subst 20735 29420 1 29465 29518
intro 29519
intro 29520
gen 29521
gen 29522
mp 29416 29417 29523
imp 4300 4140
imp 29525 89
imp 29526 89
imp 3573 29527
imp 29528 89
imp 29529 89
all 29530
imp 29531 89
imp 29532 89
all 29533
imp 29534 89
imp 29535 89
all 29536
imp 29537 89
imp 4266 16893
imp 29539 89
imp 29540 89
imp 3573 29541
imp 29542 89
imp 29543 89
all 29544
imp 29545 89
imp 29546 89
all 29547
imp 29548 89
imp 29549 89
all 29550
imp 29551 89
imp 29552 89
imp 29538 29553
imp 29554 89
imp 29555 89
all 29556
imp 4300 18153
imp 29558 89
imp 29559 89
imp 3573 29560
imp 29561 89
imp 29562 89
all 29563
imp 29564 89
imp 29565 89
all 29566
imp 29567 89
imp 29568 89
all 29569
imp 29570 89
imp 4300 4200
imp 29572 89
imp 29573 89
imp 3573 29574
imp 29575 89
imp 29576 89
all 29577
imp 29578 89
imp 29579 89
all 29580
imp 29581 89
imp 29582 89
all 29583
imp 29584 89
imp 4266 3887
imp 29586 89
imp 29587 89
imp 3573 29588
imp 29589 89
imp 29590 89
all 29591
imp 29592 89
imp 29593 89
all 29594
imp 29595 89
imp 29596 89
all 29597
imp 29598 89
imp 29599 89
imp 29585 29600
imp 29601 89
imp 29602 89
all 29603
imp 29604 89
imp 29571 29605
imp 4300 3790
imp 29607 89
imp 29608 89
imp 3573 29609
imp 29610 89
imp 29611 89
all 29612
imp 29613 89
imp 29614 89
all 29615
imp 29616 89
imp 29617 89
all 29618
imp 29619 89
imp 4300 3833
imp 29621 89
imp 29622 89
imp 3573 29623
imp 29624 89
imp 29625 89
all 29626
imp 29627 89
imp 29628 89
all 29629
imp 29630 89
imp 29631 89
all 29632
imp 29633 89
imp 29634 29600
imp 29635 89
imp 29636 89
all 29637
imp 29638 89
imp 29620 29639
all 29640
spec 3910 792 4882
spec 29641 17 29642
spec 29606 5 29643
mp 29357 29644 4882
= 20213 5
imp 20694 89
all 29647
spec 20212 21117 20214
= 21117 17
= 112 4282
= 17 25872
= 4604 1
+ 4282 1204
+ 26510 1204
+ 29655 1204
= 29656 1
* 4368 792
* 20213 792
= 29659 1
subst 20228 17 25872 4882 20263
= 29659 25872
refl 29658
law 29663
subst 29662 4368 1 4882 29664
subst 29660 25872 17 29661 29665
+ 5 5
+ 51 29667
+ 51 29668
+ 51 29669
+ 51 29670
+ 51 29671
+ 51 29672
= 1 29659
+ 51 12694
+ 51 29675
* 29676 19333
* 21115 19333
= 29678 1
+ 19333 29671
spec 20818 29671 20819
* 29675 19333
+ 25782 29682
* 21114 19333
+ 25782 29684
= 29685 1
+ 19333 29682
+ 19333 29684
= 29688 20816
= 29684 1
+ 19333 29669
spec 20818 29669 20819
* 12694 19333
+ 25782 29693
* 21113 19333
+ 25782 29695
= 29696 1
+ 19333 29693
+ 19333 29695
= 29699 20816
= 29695 1
+ 19333 29667
spec 20818 29667 20819
* 5 19333
+ 25782 29704
+ 25782 26651
= 29706 1
+ 19333 29704
+ 19333 26651
= 29709 20816
= 26651 1
+ 24935 24935
= 26733 1
+ 5 24935
= 26736 25
refl 29714
law 29716
subst 29715 24935 5 24941 29717
+ 1 24937
= 26733 29719
refl 29712
law 29721
subst 29720 24935 5 24941 29722
subst 29713 29714 29667 29718 29723
spec 24947 51 24953
subst 29711 29712 29667 29724 29725
refl 29708
law 29727
subst 29710 29704 29667 29726 29728
+ 1 26651
= 29706 29730
refl 29705
law 29732
subst 29731 25782 19333 25818 29733
subst 29707 29708 29702 29729 29734
spec 24987 19333 24988
subst 29701 29705 29702 29735 29736
subst 29701 29702 29669 29703 29737
refl 29698
law 29739
subst 29700 29693 29669 29738 29740
+ 1 29695
= 29696 29742
refl 29694
law 29744
subst 29743 25782 19333 25818 29745
subst 29697 29698 29691 29741 29746
* 21114 1
+ 55 24985
= 29748 29749
spec 20492 12694 20493
spec 29750 19333 29751
subst 29690 29694 29691 29747 29752
subst 29690 29691 29671 29692 29753
refl 29687
law 29755
subst 29689 29682 29671 29754 29756
+ 1 29684
= 29685 29758
refl 29683
law 29760
subst 29759 25782 19333 25818 29761
subst 29686 29687 29680 29757 29762
* 21115 1
+ 55 29748
= 29764 29765
spec 20492 29675 20493
spec 29766 19333 29767
subst 29679 29683 29680 29763 29768
subst 29679 29680 29673 29681 29769
* 29676 792
* 21115 792
= 29772 29764
refl 29771
law 29774
subst 29773 792 19333 19355 29775
+ 5 20812
= 21190 1
+ 5 19333
+ 51 29779
= 21194 216
= 21193 1
+ 51 24996
= 21137 216
refl 29783
law 29785
subst 29784 24996 12694 24999 29786
spec 25036 51 25042
subst 29782 29783 29675 29787 29788
refl 29780
law 29790
subst 29781 29779 29675 29789 29791
spec 25036 19333 25042
subst 29778 29780 29676 29792 29793
= 20213 25
subst 29795 1204 20812 20843 20658
subst 20735 29777 29676 29794 29796
subst 29662 4368 29676 29797 29664
subst 29660 29771 29677 29776 29798
subst 29660 29677 29673 29770 29799
subst 29674 29658 29673 29800 29664
+ 29670 20812
+ 51 26638
+ 51 29803
+ 51 29804
+ 29805 20812
= 29806 1
+ 29669 20812
+ 51 29808
+ 29804 20812
+ 51 29810
= 29811 216
= 29810 1
+ 29668 20812
+ 51 29814
+ 29803 20812
+ 51 29816
= 29817 216
= 29816 1
+ 29667 20812
+ 51 29820
+ 26638 20812
+ 51 29822
= 29823 216
= 29822 1
+ 5 29676
+ 17 21115
= 29827 1
+ 5 29675
+ 51 29829
+ 17 21114
+ 51 29831
= 29832 216
= 29831 1
+ 5 12694
+ 51 29835
+ 17 21113
+ 51 29837
= 29838 216
spec 25036 5 25042
refl 29836
law 29841
subst 29839 29835 29668 29840 29842
spec 25036 12694 25042
subst 29834 29836 29669 29843 29844
refl 29830
law 29846
subst 29833 29829 29669 29845 29847
spec 25036 29675 25042
subst 29828 29830 29670 29848 29849
+ 5 29777
+ 17 21190
= 29852 25
refl 29851
law 29854
subst 29853 29777 29676 29794 29855
+ 26638 1
+ 17 25
= 29857 29858
spec 25069 5 25070
spec 29859 20812 29860
subst 29825 29851 29826 29856 29861
subst 29825 29826 29670 29850 29862
refl 29821
law 29864
subst 29824 29820 29670 29863 29865
+ 29803 1
+ 51 29857
= 29867 29868
spec 12698 29667 12699
spec 29869 20812 29870
subst 29819 29821 29671 29866 29871
refl 29815
law 29873
subst 29818 29814 29671 29872 29874
+ 29804 1
+ 51 29867
= 29876 29877
spec 12698 29668 12699
spec 29878 20812 29879
subst 29813 29815 29672 29875 29880
refl 29809
law 29882
subst 29812 29808 29672 29881 29883
+ 29805 1
+ 51 29876
= 29885 29886
spec 12698 29669 12699
spec 29887 20812 29888
subst 29807 29809 29673 29884 29889
+ 29670 1204
+ 29805 1204
= 29892 29885
refl 29891
law 29894
subst 29893 1204 20812 20843 29895
= 29656 21241
= 29655 1
+ 29667 1204
+ 26638 1204
= 29900 29857
refl 29899
law 29902
subst 29901 1204 20812 20843 29903
= 29655 21241
= 26510 1
* 19333 5
= 27875 1
+ 794 794
= 27878 1
+ 5 794
= 27881 25
refl 29911
law 29913
subst 29912 794 5 24969 29914
= 27878 24973
refl 29909
law 29917
subst 29916 794 5 24969 29918
subst 29910 29911 29667 29915 29919
spec 25830 5 25831
subst 29908 29909 29667 29920 29921
* 1 17
= 26510 29923
refl 4281
law 29925
subst 29924 792 19333 19355 29926
subst 29906 29907 29667 29922 29927
refl 4282
law 29929
subst 29905 4281 29667 29928 29930
subst 29898 29899 29820 29904 29931
subst 29898 29820 29670 29863 29932
refl 29654
law 29934
subst 29897 4282 29670 29933 29935
subst 29657 29891 29802 29896 29936
subst 29657 29802 29673 29890 29937
subst 29657 29673 29658 29801 29938
subst 29657 29658 17 29666 29939
= 4604 21241
refl 21117
law 29942
subst 29941 112 4282 4882 29943
subst 29653 29654 17 29940 29944
intro 29945
= 1374 26389
imp 29947 89
all 29948
imp 29949 89
+ 26394 364
= 17 29951
imp 29952 89
all 29953
imp 29954 89
imp 29955 89
imp 29950 29956
imp 29957 89
imp 29958 89
imp 26387 29959
imp 29960 89
imp 29961 89
imp 808 29962
imp 29963 89
imp 29964 89
all 29965
imp 29966 89
imp 29967 89
all 29968
imp 29969 89
= 562 20765
imp 29971 89
all 29972
imp 29973 89
+ 20770 127
= 17 29975
imp 29976 89
all 29977
imp 29978 89
imp 29979 89
imp 29974 29980
imp 29981 89
imp 29982 89
imp 20762 29983
imp 29984 89
imp 29985 89
imp 808 29986
imp 29987 89
imp 29988 89
all 29989
imp 29990 89
imp 29991 89
all 29992
imp 29993 89
= 169 21364
imp 29995 89
all 29996
imp 29997 89
imp 29998 4335
all 29999
all 30000
* 21322 5
s 30002
= 665 30003
imp 30004 89
all 30005
imp 30006 89
* 1 30003
+ 30008 112
= 17 30009
imp 30010 89
all 30011
imp 30012 89
imp 30013 89
imp 30007 30014
imp 30015 89
imp 30016 89
imp 30001 30017
imp 30018 89
imp 30019 89
imp 808 30020
imp 30021 89
imp 30022 89
all 30023
imp 30024 89
imp 30025 89
all 30026
imp 30027 89
imp 30028 26354
imp 29994 30029
= 169 21441
imp 30031 89
all 30032
imp 30033 89
imp 30034 4335
all 30035
all 30036
* 21000 5
s 30038
= 562 30039
imp 30040 89
all 30041
imp 30042 89
* 1 30039
+ 30044 127
= 17 30045
imp 30046 89
all 30047
imp 30048 89
imp 30049 89
imp 30043 30050
imp 30051 89
imp 30052 89
imp 30037 30053
imp 30054 89
imp 30055 89
imp 808 30056
imp 30057 89
imp 30058 89
all 30059
imp 30060 89
imp 30061 89
all 30062
imp 30063 89
= 169 21442
imp 30065 89
all 30066
imp 30067 89
imp 30068 4335
all 30069
all 30070
* 21275 5
s 30072
= 665 30073
imp 30074 89
all 30075
imp 30076 89
* 1 30073
+ 30078 112
= 17 30079
imp 30080 89
all 30081
imp 30082 89
imp 30083 89
imp 30077 30084
imp 30085 89
imp 30086 89
imp 30071 30087
imp 30088 89
imp 30089 89
imp 808 30090
imp 30091 89
imp 30092 89
all 30093
imp 30094 89
imp 30095 89
all 30096
imp 30097 89
imp 30098 26354
imp 30064 30099
all 30100
spec 26435 4604 26436
spec 30101 1 30102
spec 30030 17 30103
mp 20694 30104 4882
= 1619 25598
imp 30106 89
all 30107
imp 30108 89
+ 25603 512
= 17 30110
imp 30111 89
all 30112
imp 30113 89
imp 30114 89
imp 30109 30115
imp 30116 89
imp 30117 89
imp 25596 30118
imp 30119 89
imp 30120 89
imp 808 30121
imp 30122 89
imp 30123 89
all 30124
imp 30125 89
imp 30126 89
all 30127
imp 30128 89
subst 30129 21523 4605 21640 4882
mp 29970 30105 30130
mp 29652 29946 30131
intro 30132
imp 4266 18690
imp 30134 89
imp 30135 89
imp 3573 30136
imp 30137 89
imp 30138 89
all 30139
imp 30140 89
imp 30141 89
all 30142
imp 30143 89
imp 30144 89
all 30145
imp 30146 89
imp 4266 3833
imp 30148 89
imp 30149 89
imp 3573 30150
imp 30151 89
imp 30152 89
all 30153
imp 30154 89
imp 30155 89
all 30156
imp 30157 89
imp 30158 89
all 30159
imp 30160 89
= 1 29655
imp 30161 30162
spec 4285 5 4882
spec 30163 112 30164
mp 30147 30165 4882
mp 29651 30133 30166
intro 30167
imp 4300 4183
imp 30169 89
imp 30170 89
imp 3573 30171
imp 30172 89
imp 30173 89
all 30174
imp 30175 89
imp 30176 89
all 30177
imp 30178 89
imp 30179 89
all 30180
imp 30181 89
imp 4300 18815
imp 30183 89
imp 30184 89
imp 3573 30185
imp 30186 89
imp 30187 89
all 30188
imp 30189 89
imp 30190 89
all 30191
imp 30192 89
imp 30193 89
all 30194
imp 30195 89
imp 20790 20735
imp 30196 30197
imp 4300 17400
imp 30199 89
imp 30200 89
imp 3573 30201
imp 30202 89
imp 30203 89
all 30204
imp 30205 89
imp 30206 89
all 30207
imp 30208 89
imp 30209 89
all 30210
imp 30211 89
= 665 30039
imp 30213 89
all 30214
imp 30215 89
+ 30044 112
= 17 30217
imp 30218 89
all 30219
imp 30220 89
imp 30221 89
imp 30216 30222
imp 30223 89
imp 30224 89
imp 30037 30225
imp 30226 89
imp 30227 89
imp 808 30228
imp 30229 89
imp 30230 89
all 30231
imp 30232 89
imp 30233 89
all 30234
imp 30235 89
imp 30236 4369
imp 30212 30237
all 30238
spec 30239 5 4882
spec 30198 1 30240
mp 30182 30241 4882
mp 20694 30242 4882
mp 4369 30168 30243
mp 29650 4882 30244
intro 30245
gen 30246
mp 29648 29649 30247
intro 30248
dne 30249
intro 30250
mp 29552 4882 4882
intro 30252
intro 30253
mp 29554 4882 30254
intro 30255
dne 30256
mp 29552 30251 30257
intro 30258
mp 29538 4882 4882
intro 30260
intro 30261
mp 29554 4882 30262
intro 30263
dne 30264
mp 29538 30259 30265
intro 30266
mp 29555 30267 4882
mp 29646 4882 30268
intro 30269
gen 30270
mp 29557 29645 30271
intro 30272
dne 30273
intro 30274
intro 30275
gen 30276
gen 30277
intro 30278
gen 30279
mp 29398 29524 30280
mp 4374 29343 30281
intro 30282
imp 4266 3790
imp 30284 89
imp 30285 89
imp 3573 30286
imp 30287 89
imp 30288 89
all 30289
imp 30290 89
imp 30291 89
all 30292
imp 30293 89
imp 30294 89
all 30295
imp 30296 89
* 792 6
+ 30298 1204
= 1 30299
imp 30297 30300
all 30301
imp 4285 30302
all 30303
imp 4266 3703
imp 30305 89
imp 30306 89
imp 3573 30307
imp 30308 89
imp 30309 89
all 30310
imp 30311 89
imp 30312 89
all 30313
imp 30314 89
imp 30315 89
all 30316
imp 30317 89
* 792 0
+ 30319 1204
= 1 30320
imp 30318 30321
all 30322
ind 4285
+ 51 792
= 30325 1
= 30320 1
= 30320 21241
= 30319 1
* 19333 0
mul0 19333
law 30331
* 1 0
= 30319 30333
refl 30319
law 30335
subst 30334 792 19333 19355 30336
subst 30329 30330 0 30332 30337
refl 30320
law 30339
subst 30328 30319 0 30338 30340
subst 30327 20123 20845 20850 30341
subst 30327 20845 20812 20846 30342
subst 30321 30320 20812 30343 30340
= 30325 216
refl 30325
law 30346
subst 30345 792 19333 19355 30347
subst 30326 20812 30320 30344 30348
imp 4234 3744
imp 30350 89
imp 30351 89
imp 3573 30352
imp 30353 89
imp 30354 89
all 30355
imp 30356 89
imp 30357 89
all 30358
imp 30359 89
imp 30360 89
all 30361
imp 30362 89
= 1 30325
imp 30363 30364
spec 4252 51 4882
spec 30365 1 30366
imp 30318 30363
spec 3760 51 4882
spec 30368 1 30369
mp 30318 30370 4882
mp 30363 30367 30371
subst 104 30325 30320 30349 30372
intro 30373
gen 30374
mp 30323 30324 30375
imp 4234 3887
imp 30377 89
imp 30378 89
imp 3573 30379
imp 30380 89
imp 30381 89
all 30382
imp 30383 89
imp 30384 89
all 30385
imp 30386 89
imp 30387 89
all 30388
imp 30389 89
imp 30390 89
imp 30161 30391
imp 30392 89
imp 30393 89
all 30394
imp 4266 4004
imp 30396 89
imp 30397 89
imp 3573 30398
imp 30399 89
imp 30400 89
all 30401
imp 30402 89
imp 30403 89
all 30404
imp 30405 89
imp 30406 89
all 30407
imp 30408 89
imp 4266 4140
imp 30410 89
imp 30411 89
imp 3573 30412
imp 30413 89
imp 30414 89
all 30415
imp 30416 89
imp 30417 89
all 30418
imp 30419 89
imp 30420 89
all 30421
imp 30422 89
imp 30423 30391
imp 30424 89
imp 30425 89
all 30426
imp 30427 89
imp 30409 30428
imp 30395 89
imp 30297 30430
all 30431
spec 3910 51 4882
spec 30432 5 30433
spec 30429 1 30434
mp 30297 30435 4882
* 792 168
+ 30437 1204
= 5 30438
= 4249 1
+ 29655 792
+ 26516 1204
+ 30442 792
= 30443 1
+ 51 29805
+ 51 30445
* 792 222
+ 30447 1204
= 1 30448
= 30448 1
+ 51 26640
+ 51 30451
+ 30452 20812
= 30453 1
+ 30451 20812
+ 51 30455
= 30456 216
= 30455 1
+ 26640 20812
+ 51 30459
= 30460 216
= 30459 1
+ 112 21122
= 30463 1
+ 112 20283
+ 51 30465
= 30466 216
= 30465 1
+ 112 20282
+ 51 30469
= 30470 216
spec 21199 17 21205
refl 29838
law 30473
subst 30471 29837 29803 30472 30474
spec 21199 21113 21205
subst 30468 29838 29804 30475 30476
refl 29832
law 30478
subst 30467 29831 29804 30477 30479
spec 21199 21114 21205
subst 30464 29832 29805 30480 30481
+ 112 21191
= 30483 113
refl 29852
law 30485
subst 30484 21190 21115 21212 30486
spec 26643 20812 26649
subst 30462 29852 29827 30487 30488
subst 30462 29827 29805 30482 30489
refl 29823
law 30491
subst 30461 29822 29805 30490 30492
+ 30451 1
+ 51 26641
= 30494 30495
spec 12698 26638 12699
spec 30496 20812 30497
subst 30458 29823 30445 30493 30498
refl 29817
law 30500
subst 30457 29816 30445 30499 30501
+ 30452 1
+ 51 30494
= 30503 30504
spec 12698 29803 12699
spec 30505 20812 30506
subst 30454 29817 30446 30502 30507
+ 29804 1204
+ 30452 1204
= 30510 30503
refl 30509
law 30512
subst 30511 1204 20812 20843 30513
= 30448 21241
= 30447 1
* 19333 21113
* 19333 20282
= 30518 1
+ 21113 21113
+ 20282 20282
= 30521 1
spec 21148 21113 21149
subst 30522 29838 29804 30475 30523
+ 24927 24927
+ 20432 20432
= 30526 1
+ 21113 24927
+ 20282 20432
= 30529 21146
refl 30528
law 30531
subst 30530 24927 21113 27314 30532
= 30526 27318
refl 30525
law 30535
subst 30534 24927 21113 27314 30536
subst 30527 30528 30520 30533 30537
spec 25830 21113 25831
subst 30519 30525 30520 30538 30539
subst 30519 30520 29804 30524 30540
* 19333 168
* 19333 222
= 30543 25828
refl 30542
law 30545
subst 30544 168 21113 21260 30546
* 1 222
= 30447 30548
refl 30437
law 30550
subst 30549 792 19333 19355 30551
subst 30516 30542 30517 30547 30552
subst 30516 30517 29804 30541 30553
refl 30438
law 30555
subst 30515 30437 29804 30554 30556
subst 30450 30509 29810 30514 30557
subst 30450 29810 30446 30508 30558
subst 30449 30438 30446 30559 30556
+ 29805 19333
+ 51 30452
+ 30562 19333
= 30563 1
+ 29804 19333
+ 51 30565
+ 30452 19333
+ 51 30567
= 30568 216
= 30567 1
+ 29803 19333
+ 51 30571
+ 30451 19333
+ 51 30573
= 30574 216
= 30573 1
+ 26638 19333
+ 51 30577
+ 26640 19333
+ 51 30579
= 30580 216
= 30579 1
+ 17 21193
+ 112 20591
= 30584 113
refl 30583
law 30586
subst 30585 21193 21114 21207 30587
spec 26643 19333 26649
subst 30582 30583 29831 30588 30589
subst 30582 29831 29804 30477 30590
refl 30578
law 30592
subst 30581 30577 29804 30591 30593
spec 30496 19333 30497
subst 30576 30578 29805 30594 30595
refl 30572
law 30597
subst 30575 30571 29805 30596 30598
spec 30505 19333 30506
subst 30570 30572 30445 30599 30600
refl 30566
law 30602
subst 30569 30565 30445 30601 30603
+ 30562 1
+ 51 30503
= 30605 30606
spec 12698 29804 12699
spec 30607 19333 30608
subst 30564 30566 30446 30604 30609
+ 29805 792
+ 30562 792
= 30612 30605
refl 30611
law 30614
subst 30613 792 19333 19355 30615
= 30443 27859
= 30442 1
+ 26640 1204
= 30619 26641
refl 29900
law 30621
subst 30620 1204 20812 20843 30622
= 30442 21241
refl 29655
law 30625
subst 30624 26510 26638 27898 30626
subst 30618 29900 29822 30623 30627
subst 30618 29822 29805 30490 30628
refl 30441
law 30630
subst 30617 29655 29805 30629 30631
subst 30444 30611 30561 30616 30632
subst 30444 30561 30446 30610 30633
subst 30444 30446 30438 30560 30634
= 4249 27859
= 1 30442
imp 30423 30637
spec 30638 1 4882
mp 30161 30639 4882
refl 27859
law 30641
subst 30636 1 29655 30640 30642
subst 30440 30441 30438 30635 30643
spec 4252 1 4882
spec 4251 5 30645
mp 30390 30646 4882
subst 18350 27859 30438 30644 30647
intro 30648
mp 30390 4882 4882
intro 30650
intro 30651
mp 30392 4882 30652
intro 30653
dne 30654
mp 30390 30649 30655
intro 30656
mp 30161 4882 4882
intro 30658
intro 30659
mp 30392 4882 30660
intro 30661
dne 30662
mp 30161 30657 30663
intro 30664
mp 30393 30665 4882
mp 30439 4882 30666
intro 30667
gen 30668
mp 30395 30436 30669
intro 30670
dne 30671
intro 30672
gen 30673
intro 30674
gen 30675
mp 30304 30376 30676
mp 4286 30283 30677
intro 30678
imp 4234 3790
imp 30680 89
imp 30681 89
imp 3573 30682
imp 30683 89
imp 30684 89
all 30685
imp 30686 89
imp 30687 89
all 30688
imp 30689 89
imp 30690 89
all 30691
imp 30692 89
+ 6 792
= 1 30694
imp 30693 30695
all 30696
imp 4252 30697
all 30698
imp 4234 3703
imp 30700 89
imp 30701 89
imp 3573 30702
imp 30703 89
imp 30704 89
all 30705
imp 30706 89
imp 30707 89
all 30708
imp 30709 89
imp 30710 89
all 30711
imp 30712 89
= 1 25459
imp 30713 30714
all 30715
ind 4252
= 792 1
subst 30714 25459 19333 26215 26213
subst 30718 19333 25459 30719 19355
imp 3658 3744
imp 30721 89
imp 30722 89
imp 3573 30723
imp 30724 89
imp 30725 89
all 30726
imp 30727 89
imp 30728 89
all 30729
imp 30730 89
imp 30731 89
all 30732
imp 30733 89
imp 30734 26099
spec 3674 51 4882
spec 30735 1 30736
imp 30713 30734
spec 3760 0 4882
spec 30738 1 30739
mp 30713 30740 4882
mp 30734 30737 30741
subst 104 792 25459 30720 30742
intro 30743
gen 30744
mp 30716 30717 30745
imp 4234 3833
imp 30747 89
imp 30748 89
imp 3573 30749
imp 30750 89
imp 30751 89
all 30752
imp 30753 89
imp 30754 89
all 30755
imp 30756 89
imp 30757 89
all 30758
imp 30759 89
imp 3658 3887
imp 30761 89
imp 30762 89
imp 3573 30763
imp 30764 89
imp 30765 89
all 30766
imp 30767 89
imp 30768 89
all 30769
imp 30770 89
imp 30771 89
all 30772
imp 30773 89
imp 30774 89
imp 30760 30775
imp 30776 89
imp 30777 89
all 30778
imp 4234 4004
imp 30780 89
imp 30781 89
imp 3573 30782
imp 30783 89
imp 30784 89
all 30785
imp 30786 89
imp 30787 89
all 30788
imp 30789 89
imp 30790 89
all 30791
imp 30792 89
imp 4234 4140
imp 30794 89
imp 30795 89
imp 3573 30796
imp 30797 89
imp 30798 89
all 30799
imp 30800 89
imp 30801 89
all 30802
imp 30803 89
imp 30804 89
all 30805
imp 30806 89
imp 30807 30775
imp 30808 89
imp 30809 89
all 30810
imp 30811 89
imp 30793 30812
imp 30779 89
imp 30693 30814
all 30815
spec 3910 0 4882
spec 30816 5 30817
spec 30813 1 30818
mp 30693 30819 4882
= 5 25413
s 4633
s 20265
= 30823 1
= 1 26245
subst 30825 25413 21115 28357 28354
s 21114
= 1 21127
+ 21114 0
s 30829
+ 20283 0
s 30831
= 30832 193
add0 21114
law 30834
refl 30830
law 30836
subst 30833 30829 21114 30835 30837
addS 21114 0
law 30839
subst 21130 30830 30827 30838 30840
refl 21125
law 30842
subst 30828 21125 30827 30841 30843
= 30823 193
refl 30822
law 30846
subst 30845 4633 21114 27360 30847
subst 30824 30827 21125 30844 30848
subst 30824 21125 21115 21160 30849
subst 30824 21115 25413 30826 30850
= 1 20265
imp 30807 30852
spec 30853 1 4882
mp 30760 30854 4882
subst 1738 1 4633 30855 24696
subst 24675 30822 25413 30851 30856
spec 3674 1 4882
spec 3673 5 30858
mp 30774 30859 4882
subst 18350 193 25413 30857 30860
intro 30861
mp 30774 4882 4882
intro 30863
intro 30864
mp 30776 4882 30865
intro 30866
dne 30867
mp 30774 30862 30868
intro 30869
mp 30760 4882 4882
intro 30871
intro 30872
mp 30776 4882 30873
intro 30874
dne 30875
mp 30760 30870 30876
intro 30877
mp 30777 30878 4882
mp 30821 4882 30879
intro 30880
gen 30881
mp 30779 30820 30882
intro 30883
dne 30884
intro 30885
gen 30886
intro 30887
gen 30888
mp 30699 30746 30889
mp 4253 30679 30890
intro 30891
imp 3818 4200
imp 30893 89
imp 30894 89
imp 3573 30895
imp 30896 89
imp 30897 89
all 30898
imp 30899 89
imp 30900 89
all 30901
imp 30902 89
imp 30903 89
all 30904
imp 30905 89
imp 30906 186
imp 4197 30907
imp 16497 30908
all 30909
all 30910
all 30911
imp 4220 30912
all 30913
= 665 0
imp 30915 89
all 30916
imp 30917 89
imp 3588 4377
imp 30919 89
imp 30920 89
imp 3573 30921
imp 30922 89
imp 30923 89
all 30924
imp 30925 89
imp 30926 89
all 30927
imp 30928 89
imp 30929 89
all 30930
imp 30931 89
imp 18365 186
imp 30932 30933
imp 30918 30934
all 30935
all 30936
all 30937
ind 4220
= 665 112
imp 30940 89
all 30941
imp 30942 89
spec 181 17 4882
= 2 112
imp 30945 89
all 30946
imp 30947 89
imp 97 19016
imp 3915 30949
spec 19066 0 19067
spec 30950 17 30951
mp 30918 30952 4882
spec 97 17 4882
mp 30948 30953 30954
mp 30943 30944 30955
intro 30956
dne 30957
intro 30958
intro 30959
intro 30960
gen 30961
gen 30962
gen 30963
mp 30938 30939 30964
= 17 112
imp 30966 89
imp 4111 16965
imp 30968 89
imp 30969 89
imp 3573 30970
imp 30971 89
imp 30972 89
all 30973
imp 30974 89
imp 30975 89
all 30976
imp 30977 89
imp 30978 89
all 30979
imp 30980 89
imp 30981 89
all 30982
spec 22342 127 22343
= 1374 512
imp 30985 89
all 30986
imp 30987 89
imp 4111 19087
imp 30989 89
imp 30990 89
imp 3573 30991
imp 30992 89
imp 30993 89
all 30994
imp 30995 89
imp 30996 89
all 30997
imp 30998 89
imp 30999 89
all 31000
imp 31001 89
imp 4496 17359
imp 31003 89
imp 31004 89
imp 3573 31005
imp 31006 89
imp 31007 89
all 31008
imp 31009 89
imp 31010 89
all 31011
imp 31012 89
imp 31013 89
all 31014
imp 31015 89
imp 31016 19016
imp 31002 31017
imp 30988 31018
= 1619 519
imp 31020 89
all 31021
imp 31022 89
imp 4496 19546
imp 31024 89
imp 31025 89
imp 3573 31026
imp 31027 89
imp 31028 89
all 31029
imp 31030 89
imp 31031 89
all 31032
imp 31033 89
imp 31034 89
all 31035
imp 31036 89
imp 4540 17484
imp 31038 89
imp 31039 89
imp 3573 31040
imp 31041 89
imp 31042 89
all 31043
imp 31044 89
imp 31045 89
all 31046
imp 31047 89
imp 31048 89
all 31049
imp 31050 89
imp 31051 186
imp 31037 31052
imp 31023 31053
all 31054
= 665 690
imp 31056 89
all 31057
imp 31058 89
imp 16560 19194
imp 31060 89
imp 31061 89
imp 3573 31062
imp 31063 89
imp 31064 89
all 31065
imp 31066 89
imp 31067 89
all 31068
imp 31069 89
imp 31070 89
all 31071
imp 31072 89
imp 31073 186
imp 29077 31074
imp 31059 31075
all 31076
all 31077
spec 31078 112 4882
spec 31055 17 31079
spec 31019 1 31080
mp 1233 31081 4882
mp 29129 31082 4882
mp 30981 31083 4882
mp 16804 24204 31084
imp 7177 20740
imp 31086 89
imp 31087 89
imp 3573 31088
imp 31089 89
imp 31090 89
all 31091
imp 31092 89
imp 31093 89
all 31094
imp 31095 89
imp 31096 89
all 31097
imp 31098 89
imp 7563 17359
imp 31100 89
imp 31101 89
imp 3573 31102
imp 31103 89
imp 31104 89
all 31105
imp 31106 89
imp 31107 89
all 31108
imp 31109 89
imp 31110 89
all 31111
imp 31112 89
imp 31113 186
imp 29008 31114
imp 4540 19546
imp 31116 89
imp 31117 89
imp 3573 31118
imp 31119 89
imp 31120 89
all 31121
imp 31122 89
imp 31123 89
all 31124
imp 31125 89
imp 31126 89
all 31127
imp 31128 89
imp 7607 17484
imp 31130 89
imp 31131 89
imp 3573 31132
imp 31133 89
imp 31134 89
all 31135
imp 31136 89
imp 31137 89
all 31138
imp 31139 89
imp 31140 89
all 31141
imp 31142 89
imp 31143 186
imp 31129 31144
all 31145
imp 18643 186
imp 29247 31147
all 31148
all 31149
spec 4167 127 4882
spec 31150 364 31151
spec 31146 1 31152
spec 31115 5 31153
mp 30981 31154 4882
mp 31099 31155 4882
mp 379 24438 31156
mp 204 31085 31157
mp 787 4882 31158
intro 31159
gen 31160
mp 30983 30984 31161
intro 31162
dne 31163
intro 31164
imp 1721 19016
imp 635 31166
spec 210 17 4882
spec 31167 112 31168
= 562 6
imp 31170 89
all 31171
imp 31172 89
imp 31173 635
spec 306 17 4882
spec 31174 112 31175
mp 16497 31176 4882
mp 4762 31169 31177
mp 30967 31178 4882
mp 4098 31165 31179
mp 186 4882 31180
intro 31181
imp 7177 16965
imp 31183 89
imp 31184 89
imp 3573 31185
imp 31186 89
imp 31187 89
all 31188
imp 31189 89
imp 31190 89
all 31191
imp 31192 89
imp 31193 89
all 31194
imp 31195 89
imp 31196 16804
imp 28977 31197
all 31115
imp 18564 186
imp 4554 31200
all 31201
all 31202
spec 4167 112 4882
spec 31203 127 31204
spec 31199 5 31205
spec 31198 1 31206
subst 29165 17 112 4882 4882
mp 4427 31207 31208
mp 30906 31209 4882
mp 186 4882 31210
intro 31211
mp 30967 31182 31212
intro 31213
dne 31214
intro 31215
intro 31216
intro 31217
gen 31218
gen 31219
gen 31220
intro 31221
gen 31222
mp 30914 30965 31223
gen 31224
mp 4222 30892 31225
intro 31226
= 28544 3575
imp 31228 89
all 31229
imp 31230 89
+ 3580 3805
= 112 31232
imp 31233 89
all 31234
imp 31235 89
imp 31236 89
imp 31231 31237
imp 31238 89
imp 31239 3833
imp 31240 89
imp 31241 89
imp 3573 31242
imp 31243 89
imp 31244 89
all 31245
imp 31246 89
imp 31247 89
all 31248
imp 31249 89
imp 31250 89
all 31251
imp 31252 89
imp 31253 186
imp 3975 31254
all 31255
all 31256
all 31257
imp 4167 31258
all 31259
imp 30760 186
imp 18329 31261
all 31262
all 31263
all 31264
ind 4167
subst 18806 5 168 18374 18808
subst 5818 168 21113 21260 6907
s 12652
+ 31269 1
= 31270 5
imp 31271 89
all 31272
imp 31273 89
imp 30807 31274
s 21113
+ 31276 1
= 31277 5
imp 31278 89
all 31279
imp 31280 89
imp 4248 31281
all 31282
spec 4073 51 4882
spec 31283 17 31284
spec 31275 1 31285
mp 30760 31286 4882
subst 379 21113 168 31268 31287
subst 379 168 5 31267 31288
intro 31289
intro 31290
gen 31291
gen 31292
gen 31293
mp 31265 31266 31294
imp 31239 4004
imp 31296 89
imp 31297 89
imp 3573 31298
imp 31299 89
imp 31300 89
all 31301
imp 31302 89
imp 31303 89
all 31304
imp 31305 89
imp 31306 89
all 31307
imp 31308 89
imp 31309 186
imp 18395 31310
all 31311
all 31312
imp 31257 31313
all 31314
= 28466 3575
imp 31316 89
all 31317
imp 31318 89
+ 3580 3762
= 112 31320
imp 31321 89
all 31322
imp 31323 89
imp 31324 89
imp 31319 31325
imp 31326 89
imp 31327 3703
imp 31328 89
imp 31329 89
imp 3573 31330
imp 31331 89
imp 31332 89
all 31333
imp 31334 89
imp 31335 89
all 31336
imp 31337 89
imp 31338 89
all 31339
imp 31340 89
imp 31341 186
imp 7146 31342
all 31343
all 31344
ind 31257
imp 3775 3744
imp 31347 89
imp 31348 89
imp 3573 31349
imp 31350 89
imp 31351 89
all 31352
imp 31353 89
imp 31354 89
all 31355
imp 31356 89
imp 31357 89
all 31358
imp 31359 89
imp 3818 3744
imp 31361 89
imp 31362 89
imp 3573 31363
imp 31364 89
imp 31365 89
all 31366
imp 31367 89
imp 31368 89
all 31369
imp 31370 89
imp 31371 89
all 31372
imp 31373 89
imp 31374 16804
imp 16156 31375
imp 7177 3744
imp 31377 89
imp 31378 89
imp 3573 31379
imp 31380 89
imp 31381 89
all 31382
imp 31383 89
imp 31384 89
all 31385
imp 31386 89
imp 31387 89
all 31388
imp 31389 89
imp 31390 186
imp 18436 31391
all 31392
imp 7563 3833
imp 31394 89
imp 31395 89
imp 3573 31396
imp 31397 89
imp 31398 89
all 31399
imp 31400 89
imp 31401 89
all 31402
imp 31403 89
imp 31404 89
all 31405
imp 31406 89
imp 31407 186
imp 18467 31408
all 31409
all 31410
spec 31411 51 4882
spec 31393 5 31412
spec 31376 1 31413
mp 16139 31414 18506
imp 31239 3703
imp 31416 89
imp 31417 89
imp 3573 31418
imp 31419 89
imp 31420 89
all 31421
imp 31422 89
imp 31423 89
all 31424
imp 31425 89
imp 31426 89
all 31427
imp 31428 89
imp 31429 31374
spec 3760 168 4882
spec 31430 1 31431
mp 31341 31432 4882
mp 31360 31415 31433
intro 31434
intro 31435
gen 31436
gen 31437
mp 31345 31346 31438
= 28621 3575
imp 31440 89
all 31441
imp 31442 89
+ 3580 7365
= 112 31444
imp 31445 89
all 31446
imp 31447 89
imp 31448 89
imp 31443 31449
imp 31450 89
imp 31451 4200
imp 31452 89
imp 31453 89
imp 3573 31454
imp 31455 89
imp 31456 89
all 31457
imp 31458 89
imp 31459 89
all 31460
imp 31461 89
imp 31462 89
all 31463
imp 31464 89
imp 7563 16893
imp 31466 89
imp 31467 89
imp 3573 31468
imp 31469 89
imp 31470 89
all 31471
imp 31472 89
imp 31473 89
all 31474
imp 31475 89
imp 31476 89
all 31477
imp 31478 89
imp 31479 89
imp 31465 31480
imp 31481 89
imp 31482 89
all 31483
= 28583 3575
imp 31485 89
all 31486
imp 31487 89
+ 3580 7164
= 112 31489
imp 31490 89
all 31491
imp 31492 89
imp 31493 89
imp 31488 31494
imp 31495 89
imp 31496 9840
imp 31497 89
imp 31498 89
imp 3573 31499
imp 31500 89
imp 31501 89
all 31502
imp 31503 89
imp 31504 89
all 31505
imp 31506 89
imp 31507 89
all 31508
imp 31509 89
imp 31451 18218
imp 31511 89
imp 31512 89
imp 3573 31513
imp 31514 89
imp 31515 89
all 31516
imp 31517 89
imp 31518 89
all 31519
imp 31520 89
imp 31521 89
all 31522
imp 31523 89
= 28660 3575
imp 31525 89
all 31526
imp 31527 89
+ 3580 7594
= 112 31529
imp 31530 89
all 31531
imp 31532 89
imp 31533 89
imp 31528 31534
imp 31535 89
imp 31536 16965
imp 31537 89
imp 31538 89
imp 3573 31539
imp 31540 89
imp 31541 89
all 31542
imp 31543 89
imp 31544 89
all 31545
imp 31546 89
imp 31547 89
all 31548
imp 31549 89
imp 7607 3887
imp 31551 89
imp 31552 89
imp 3573 31553
imp 31554 89
imp 31555 89
all 31556
imp 31557 89
imp 31558 89
all 31559
imp 31560 89
imp 31561 89
all 31562
imp 31563 89
imp 31564 89
imp 31550 31565
imp 31566 89
imp 31567 89
all 31568
imp 31569 89
imp 31524 31570
imp 31536 3790
imp 31572 89
imp 31573 89
imp 3573 31574
imp 31575 89
imp 31576 89
all 31577
imp 31578 89
imp 31579 89
all 31580
imp 31581 89
imp 31582 89
all 31583
imp 31584 89
imp 19084 3833
imp 31586 89
imp 31587 89
imp 3573 31588
imp 31589 89
imp 31590 89
all 31591
imp 31592 89
imp 31593 89
all 31594
imp 31595 89
imp 31596 89
all 31597
imp 31598 89
imp 9940 3887
imp 31600 89
imp 31601 89
imp 3573 31602
imp 31603 89
imp 31604 89
all 31605
imp 31606 89
imp 31607 89
all 31608
imp 31609 89
imp 31610 89
all 31611
imp 31612 89
imp 31613 89
imp 31599 31614
imp 31615 89
imp 31616 89
all 31617
imp 31618 89
imp 31585 31619
all 31620
spec 3910 561 4882
spec 31621 112 31622
spec 31571 5 31623
mp 31510 31624 4882
imp 18564 89
all 31626
spec 18952 5 18953
imp 108 19020
imp 18987 31629
spec 19033 1 19034
spec 31630 112 31631
mp 19063 31632 4882
spec 24433 112 24435
mp 102 31634 24437
imp 7607 18690
imp 31636 89
imp 31637 89
imp 3573 31638
imp 31639 89
imp 31640 89
all 31641
imp 31642 89
imp 31643 89
all 31644
imp 31645 89
imp 31646 89
all 31647
imp 31648 89
imp 9940 4377
imp 31650 89
imp 31651 89
imp 3573 31652
imp 31653 89
imp 31654 89
all 31655
imp 31656 89
imp 31657 89
all 31658
imp 31659 89
imp 31660 89
all 31661
imp 31662 89
imp 31663 31147
imp 720 31664
imp 9981 4183
imp 31666 89
imp 31667 89
imp 3573 31668
imp 31669 89
imp 31670 89
all 31671
imp 31672 89
imp 31673 89
all 31674
imp 31675 89
imp 31676 89
all 31677
imp 31678 89
imp 9981 4140
imp 31680 89
imp 31681 89
imp 3573 31682
imp 31683 89
imp 31684 89
all 31685
imp 31686 89
imp 31687 89
all 31688
imp 31689 89
imp 31690 89
all 31691
imp 31692 89
imp 31693 186
imp 31679 31694
imp 18979 31695
all 31696
imp 10022 3961
imp 31698 89
imp 31699 89
imp 3573 31700
imp 31701 89
imp 31702 89
all 31703
imp 31704 89
imp 31705 89
all 31706
imp 31707 89
imp 31708 89
all 31709
imp 31710 89
imp 10022 4200
imp 31712 89
imp 31713 89
imp 3573 31714
imp 31715 89
imp 31716 89
all 31717
imp 31718 89
imp 31719 89
all 31720
imp 31721 89
imp 31722 89
all 31723
imp 31724 89
imp 31725 186
imp 31711 31726
imp 19582 31727
all 31728
all 31729
imp 10230 4140
imp 31731 89
imp 31732 89
imp 3573 31733
imp 31734 89
imp 31735 89
all 31736
imp 31737 89
imp 31738 89
all 31739
imp 31740 89
imp 31741 89
all 31742
imp 31743 89
imp 31744 186
imp 19452 31745
imp 4098 31746
all 31747
all 31748
all 31749
spec 4161 864 4882
spec 31750 5 31751
spec 31730 17 31752
spec 31697 1 31753
spec 31665 112 31754
mp 787 31755 4882
mp 18564 31756 4882
mp 31649 31757 4882
mp 15931 31635 31758
mp 363 31633 31759
intro 31760
imp 31536 20740
imp 31762 89
imp 31763 89
imp 3573 31764
imp 31765 89
imp 31766 89
all 31767
imp 31768 89
imp 31769 89
all 31770
imp 31771 89
imp 31772 89
all 31773
imp 31774 89
imp 19084 17359
imp 31776 89
imp 31777 89
imp 3573 31778
imp 31779 89
imp 31780 89
all 31781
imp 31782 89
imp 31783 89
all 31784
imp 31785 89
imp 31786 89
all 31787
imp 31788 89
imp 31789 19016
imp 22042 31790
imp 19146 186
imp 22077 31792
all 31793
spec 31794 17 4882
spec 31791 5 31795
mp 18829 31796 4882
mp 31775 31797 4882
mp 787 31761 31798
intro 31799
imp 9940 4140
imp 31801 89
imp 31802 89
imp 3573 31803
imp 31804 89
imp 31805 89
all 31806
imp 31807 89
imp 31808 89
all 31809
imp 31810 89
imp 31811 89
all 31812
imp 31813 89
imp 31814 19020
imp 21737 31815
imp 9981 4200
imp 31817 89
imp 31818 89
imp 3573 31819
imp 31820 89
imp 31821 89
all 31822
imp 31823 89
imp 31824 89
all 31825
imp 31826 89
imp 31827 89
all 31828
imp 31829 89
imp 31830 186
imp 21767 31831
all 31832
imp 10022 3833
imp 31834 89
imp 31835 89
imp 3573 31836
imp 31837 89
imp 31838 89
all 31839
imp 31840 89
imp 31841 89
all 31842
imp 31843 89
imp 31844 89
all 31845
imp 31846 89
imp 31847 186
imp 21813 31848
all 31849
all 31850
spec 31851 17 4882
spec 31833 127 31852
spec 31816 1 31853
mp 18721 31854 4882
mp 18564 31855 4882
mp 19063 31800 31856
mp 18979 4882 31857
intro 31858
gen 31859
mp 31627 31628 31860
intro 31861
dne 31862
intro 31863
mp 31479 4882 4882
intro 31865
intro 31866
mp 31481 4882 31867
intro 31868
dne 31869
mp 31479 31864 31870
intro 31871
mp 31465 4882 4882
intro 31873
intro 31874
mp 31481 4882 31875
intro 31876
dne 31877
mp 31465 31872 31878
intro 31879
mp 31482 31880 4882
mp 720 4882 31881
intro 31882
gen 31883
mp 31484 31625 31884
intro 31885
dne 31886
intro 31887
mp 16907 31888 18870
intro 31889
mp 16890 31890 18878
intro 31891
mp 16910 31892 4882
mp 787 4882 31893
intro 31894
gen 31895
mp 16912 18590 31896
intro 31897
dne 31898
intro 31899
intro 31900
gen 31901
gen 31902
intro 31903
gen 31904
mp 31315 31439 31905
intro 31906
gen 31907
mp 31260 31295 31908
mp 4168 31227 31909
intro 31910
imp 4111 18153
imp 31912 89
imp 31913 89
imp 3573 31914
imp 31915 89
imp 31916 89
all 31917
imp 31918 89
imp 31919 89
all 31920
imp 31921 89
imp 31922 89
all 31923
imp 31924 89
imp 31925 186
imp 4125 31926
imp 16497 31927
all 31928
all 31929
all 31930
imp 4160 31931
all 31932
imp 3859 3703
imp 31934 89
imp 31935 89
imp 3573 31936
imp 31937 89
imp 31938 89
all 31939
imp 31940 89
imp 31941 89
all 31942
imp 31943 89
imp 31944 89
all 31945
imp 31946 89
imp 31947 186
imp 4043 31948
imp 30918 31949
all 31950
all 31951
all 31952
ind 4160
mp 31953 31954 30964
imp 4496 4200
imp 31956 89
imp 31957 89
imp 3573 31958
imp 31959 89
imp 31960 89
all 31961
imp 31962 89
imp 31963 89
all 31964
imp 31965 89
imp 31966 89
all 31967
imp 31968 89
imp 31969 89
all 31970
spec 18931 112 18932
imp 9928 89
imp 4540 16965
imp 31974 89
imp 31975 89
imp 3573 31976
imp 31977 89
imp 31978 89
all 31979
imp 31980 89
imp 31981 89
all 31982
imp 31983 89
imp 31984 89
all 31985
imp 31986 89
imp 31987 19016
imp 31973 31988
imp 30988 31989
imp 16560 20740
imp 31991 89
imp 31992 89
imp 3573 31993
imp 31994 89
imp 31995 89
all 31996
imp 31997 89
imp 31998 89
all 31999
imp 32000 89
imp 32001 89
all 32002
imp 32003 89
imp 16560 17359
imp 32005 89
imp 32006 89
imp 3573 32007
imp 32008 89
imp 32009 89
all 32010
imp 32011 89
imp 32012 89
all 32013
imp 32014 89
imp 32015 89
all 32016
imp 32017 89
imp 32018 186
imp 32004 32019
imp 31023 32020
all 32021
imp 17885 17484
imp 32023 89
imp 32024 89
imp 3573 32025
imp 32026 89
imp 32027 89
all 32028
imp 32029 89
imp 32030 89
all 32031
imp 32032 89
imp 32033 89
all 32034
imp 32035 89
imp 32036 186
imp 18783 32037
imp 31059 32038
all 32039
all 32040
spec 32041 112 4882
spec 32022 17 32042
spec 31990 1 32043
mp 1233 32044 4882
mp 4526 32045 4882
mp 31969 32046 4882
mp 16804 24204 32047
imp 9866 3884
imp 32049 89
imp 32050 89
imp 4496 32051
imp 32052 89
imp 32053 89
imp 3573 32054
imp 32055 89
imp 32056 89
all 32057
imp 32058 89
imp 32059 89
all 32060
imp 32061 89
imp 32062 89
all 32063
imp 32064 89
imp 9895 3619
imp 32066 89
imp 32067 89
imp 4540 32068
imp 32069 89
imp 32070 89
imp 3573 32071
imp 32072 89
imp 32073 89
all 32074
imp 32075 89
imp 32076 89
all 32077
imp 32078 89
imp 32079 89
all 32080
imp 32081 89
imp 32082 186
imp 29215 32083
imp 16560 17400
imp 32085 89
imp 32086 89
imp 3573 32087
imp 32088 89
imp 32089 89
all 32090
imp 32091 89
imp 32092 89
all 32093
imp 32094 89
imp 32095 89
all 32096
imp 32097 89
imp 16560 18990
imp 32099 89
imp 32100 89
imp 3573 32101
imp 32102 89
imp 32103 89
all 32104
imp 32105 89
imp 32106 89
all 32107
imp 32108 89
imp 32109 89
all 32110
imp 32111 89
imp 32112 186
imp 32098 32113
all 32114
imp 17885 4004
imp 32116 89
imp 32117 89
imp 3573 32118
imp 32119 89
imp 32120 89
all 32121
imp 32122 89
imp 32123 89
all 32124
imp 32125 89
imp 32126 89
all 32127
imp 32128 89
imp 32129 186
imp 18783 32130
all 32131
all 32132
spec 4093 364 4882
spec 32133 127 32134
spec 32115 1 32135
spec 32084 5 32136
mp 31969 32137 4882
mp 32065 32138 4882
mp 379 24438 32139
mp 204 32048 32140
mp 787 4882 32141
intro 32142
gen 32143
mp 31971 31972 32144
intro 32145
dne 32146
intro 32147
mp 4098 32148 31179
mp 186 4882 32149
intro 32150
imp 4496 18218
imp 32152 89
imp 32153 89
imp 3573 32154
imp 32155 89
imp 32156 89
all 32157
imp 32158 89
imp 32159 89
all 32160
imp 32161 89
imp 32162 89
all 32163
imp 32164 89
imp 32165 16804
imp 29198 32166
all 32084
imp 16560 4004
imp 32169 89
imp 32170 89
imp 3573 32171
imp 32172 89
imp 32173 89
all 32174
imp 32175 89
imp 32176 89
all 32177
imp 32178 89
imp 32179 89
all 32180
imp 32181 89
imp 32182 186
imp 29247 32183
all 32184
all 32185
spec 4093 127 4882
spec 32186 112 32187
spec 32168 5 32188
spec 32167 1 32189
subst 18604 17 112 4882 4882
mp 4391 32190 32191
mp 31925 32192 4882
subst 787 17 112 4882 32193
mp 186 4882 32194
intro 32195
mp 30967 32151 32196
intro 32197
dne 32198
intro 32199
intro 32200
intro 32201
gen 32202
gen 32203
gen 32204
intro 32205
gen 32206
mp 31933 31955 32207
gen 32208
mp 4162 31911 32209
intro 32210
imp 4018 186
imp 3975 32212
all 32213
all 32214
all 32215
imp 4093 32216
all 32217
imp 3658 4004
imp 32219 89
imp 32220 89
imp 3573 32221
imp 32222 89
imp 32223 89
all 32224
imp 32225 89
imp 32226 89
all 32227
imp 32228 89
imp 32229 89
all 32230
imp 32231 89
imp 32232 186
imp 18329 32233
all 32234
all 32235
all 32236
ind 4093
imp 3658 18153
imp 32239 89
imp 32240 89
imp 3573 32241
imp 32242 89
imp 32243 89
all 32244
imp 32245 89
imp 32246 89
all 32247
imp 32248 89
imp 32249 89
all 32250
imp 32251 89
= 1 4940
imp 32252 32253
spec 3674 168 4882
spec 32254 1 32255
mp 32232 32256 4882
subst 18351 1 816 32257 18371
= 7 888
imp 32259 89
all 32260
imp 32261 89
spec 92 816 4882
subst 32262 168 5 31267 32263
subst 16804 816 1 32258 32264
intro 32265
intro 32266
gen 32267
gen 32268
gen 32269
mp 32237 32238 32270
imp 16927 104
imp 18201 32272
imp 7607 20740
imp 32274 89
imp 32275 89
imp 3573 32276
imp 32277 89
imp 32278 89
all 32279
imp 32280 89
imp 32281 89
all 32282
imp 32283 89
imp 32284 89
all 32285
imp 32286 89
imp 16979 104
imp 32287 32288
all 32289
imp 9940 3961
imp 32291 89
imp 32292 89
imp 3573 32293
imp 32294 89
imp 32295 89
all 32296
imp 32297 89
imp 32298 89
all 32299
imp 32300 89
imp 32301 89
all 32302
imp 32303 89
imp 18643 104
imp 32304 32305
all 32306
all 32307
spec 4062 561 4882
spec 32308 112 32309
spec 32290 1 32310
spec 32273 17 32311
mp 16890 32312 4882
mp 18185 32313 4882
s 475
+ 32315 1
= 32316 17
imp 32317 89
all 32318
imp 32319 89
= 7 32315
imp 32321 89
all 32322
imp 32323 89
= 169 1169
imp 32325 89
all 32326
imp 32327 89
+ 1169 1
= 32329 5
imp 32330 89
all 32331
imp 32332 89
imp 32333 186
imp 32328 32334
s 128
spec 16807 32336 16808
spec 32335 5 32337
= 8 475
imp 32339 89
all 32340
imp 32341 89
spec 175 1 4882
spec 174 128 32343
= 20525 128
spec 32340 127 4882
= 1 475
spec 12709 1 12710
refl 128
law 32349
subst 32347 128 20525 32348 32350
mp 32345 32346 32351
intro 32352
mp 32342 32344 32353
mp 32324 32338 32354
imp 18215 32333
= 12847 5
imp 32357 89
all 32358
imp 32359 89
imp 18263 32360
all 32361
spec 4073 127 4882
spec 32362 1 32363
spec 32356 5 32364
mp 28535 32365 4882
mp 32320 32355 32366
subst 423 1 17 32314 32367
intro 32368
mp 28535 32369 28933
intro 32370
mp 16890 32371 28938
intro 32372
mp 28538 32373 4882
mp 787 4882 32374
intro 32375
gen 32376
mp 28540 28542 32377
intro 32378
dne 32379
intro 32380
intro 32381
gen 32382
gen 32383
gen 32384
intro 32385
gen 32386
mp 32218 32271 32387
mp 4094 32211 32388
intro 32389
+ 222 17
s 32391
+ 32392 1
= 32393 5
imp 32394 89
all 32395
imp 32396 89
imp 18053 32397
all 32398
all 32399
imp 4073 32400
all 32401
+ 0 17
s 32403
+ 32404 1
= 32405 5
imp 32406 89
all 32407
imp 32408 89
imp 3672 32409
all 32410
all 32411
ind 4073
+ 0 112
s 32414
+ 32415 1
= 32416 5
imp 32417 89
all 32418
imp 32419 89
= 1 168
imp 18343 32421
spec 3674 5 4882
spec 32422 1 32423
mp 3672 32424 4882
subst 18351 1 6 32425 18371
+ 0 5
s 32427
= 32428 6
= 32404 1
imp 32430 32420
spec 110 32428 4882
spec 32431 6 32432
refl 6
law 32434
subst 32421 6 12694 25016 32435
= 32404 193
spec 3 5 4882
refl 32428
law 32439
subst 32437 32427 5 32438 32440
subst 32430 6 24996 25015 32441
subst 32430 24996 12694 24999 32442
subst 32430 12694 6 32436 32443
mp 32429 32433 32444
subst 32420 6 1 32426 32445
intro 32446
gen 32447
gen 32448
mp 32412 32413 32449
+ 222 168
s 32451
+ 32452 1
= 32453 5
imp 32454 89
all 32455
imp 32456 89
imp 3804 32457
all 32458
imp 32399 32459
all 32460
+ 168 0
s 32462
+ 32463 1
= 32464 5
imp 32465 89
all 32466
imp 32467 89
imp 3717 32468
all 32469
ind 32399
+ 6 0
= 1 32462
= 32462 1
+ 12694 0
add0 12694
law 32476
+ 1 0
= 32462 32478
refl 32472
law 32480
subst 32479 6 12694 25016 32481
subst 32474 32475 12694 32477 32482
subst 32473 32472 12694 32483 32481
subst 25001 12694 32472 32484 24999
s 20521
+ 32486 1
= 32487 5
imp 32488 89
all 32489
imp 32490 89
imp 18114 32491
= 722 5
imp 32493 89
all 32494
imp 32495 89
imp 3989 32496
all 32497
spec 32498 51 4882
spec 32492 1 32499
imp 18096 18114
spec 3760 5 4882
spec 32501 1 32502
mp 3717 32503 4882
mp 3758 32500 32504
subst 379 24996 32472 32485 32505
intro 32506
gen 32507
mp 32470 32471 32508
imp 28540 89
imp 4018 32510
imp 7177 3790
imp 32512 89
imp 32513 89
imp 3573 32514
imp 32515 89
imp 32516 89
all 32517
imp 32518 89
imp 32519 89
all 32520
imp 32521 89
imp 32522 89
all 32523
imp 32524 89
imp 31407 18530
imp 32526 89
imp 32527 89
all 32528
imp 32529 89
imp 32525 32530
all 32531
spec 3910 17 4882
spec 32532 5 32533
spec 32511 1 32534
mp 3804 32535 4882
+ 561 222
s 32537
+ 32538 1
= 32539 17
imp 32540 89
all 32541
imp 32542 89
s 26644
+ 32544 1
= 32545 17
imp 32546 89
all 32547
imp 32548 89
= 32539 32544
imp 32550 89
all 32551
imp 32552 89
+ 563 561
s 32554
+ 32555 1
+ 364 17
s 32557
= 32556 32558
imp 32559 89
all 32560
imp 32561 89
+ 32558 1
= 32563 5
imp 32564 89
all 32565
imp 32566 89
= 32556 5
imp 32568 89
all 32569
imp 32570 89
imp 32567 32571
imp 32562 32572
+ 864 563
s 32574
+ 32575 1
= 32576 17
imp 32577 89
all 32578
imp 32579 89
= 32576 5
imp 32581 89
all 32582
imp 32583 89
imp 108 32584
imp 32580 32585
all 32586
s 113
spec 125 32452 4882
spec 32587 32588 32589
spec 32573 5 32590
+ 32537 1
= 32592 26644
imp 32593 89
all 32594
imp 32595 89
+ 32554 1
= 32597 5
imp 32598 89
all 32599
imp 32600 89
= 32556 6
imp 32602 89
all 32603
imp 32604 89
imp 32601 32605
spec 175 32451 4882
spec 32606 113 32607
= 8 26644
imp 32609 89
all 32610
imp 32611 89
= 32592 5
imp 32613 89
all 32614
imp 32615 89
= 32597 17
imp 32617 89
all 32618
imp 32619 89
imp 108 32601
imp 32620 32621
+ 32574 1
= 32623 17
imp 32624 89
all 32625
imp 32626 89
= 32623 5
imp 32628 89
all 32629
imp 32630 89
imp 108 32631
imp 32627 32632
all 32633
spec 125 32451 4882
spec 32634 1 32635
spec 32622 113 32636
+ 28774 1
= 32638 5
imp 32639 89
all 32640
imp 32641 89
= 32592 28774
imp 32643 89
all 32644
imp 32645 89
= 32597 28735
imp 32647 89
all 32648
imp 32649 89
imp 28740 32601
imp 32650 32651
spec 32634 32392 32635
spec 32652 1 32653
= 32451 32392
= 32537 1
imp 32656 32601
spec 110 32451 4882
spec 32657 32392 32658
+ 17 112
+ 51 32660
+ 51 32661
= 1 28774
= 28774 1
+ 32661 51
= 28788 1
+ 32660 51
+ 51 32667
= 28794 216
= 28793 1
+ 17 20282
spec 21199 112 21205
+ 17 20521
= 28801 113
refl 32673
law 32675
subst 32674 20521 20282 20528 32676
+ 28783 1
+ 112 128
= 32678 32679
spec 26647 112 26648
spec 32680 51 32681
subst 32670 32673 32671 32677 32682
subst 32670 32671 32661 32672 32683
refl 32668
law 32685
subst 32669 32667 32661 32684 32686
+ 28784 1
+ 51 32678
= 32688 32689
spec 12698 32660 12699
spec 32690 51 32691
subst 32666 32668 32662 32687 32692
s 32661
= 1 28788
+ 32661 0
s 32696
= 28830 193
add0 32661
law 32699
refl 32697
law 32701
subst 32698 32696 32661 32700 32702
addS 32661 0
law 32704
subst 32666 32697 32694 32703 32705
refl 32665
law 32707
subst 32695 32665 32694 32706 32708
= 28774 193
= 28773 1
+ 20282 17
= 28847 1
+ 51 4064
= 28851 216
spec 20526 17 20527
refl 32714
law 32717
subst 32715 4064 32660 32716 32718
spec 20334 17 20335
subst 32713 32714 32661 32719 32720
= 28773 21139
refl 32391
law 32723
subst 32722 222 20282 20570 32724
subst 32711 32712 32661 32721 32725
refl 32392
law 32727
subst 32710 32391 32661 32726 32728
subst 32664 32694 32665 32709 32729
subst 32664 32665 32662 32693 32730
subst 32663 32392 32662 32731 32728
+ 20282 21113
+ 12652 20282
= 32734 1
+ 112 21113
+ 51 32736
+ 127 20282
+ 51 32738
= 32739 216
= 32738 1
spec 20317 17 20323
subst 32741 32714 32661 32719 32742
refl 32737
law 32744
subst 32740 32736 32661 32743 32745
spec 20334 21113 20335
subst 32735 32737 32662 32746 32747
+ 20282 168
+ 12652 222
= 32750 20333
refl 32749
law 32752
subst 32751 168 21113 21260 32753
+ 1 222
= 32537 32755
refl 32451
law 32757
subst 32756 222 20282 20570 32758
subst 32656 32749 32733 32754 32759
subst 32656 32733 32662 32748 32760
subst 32656 32662 32392 32732 32761
mp 32655 32659 32762
mp 32646 32654 32763
imp 16890 28740
spec 32765 1 4882
mp 3847 32766 4882
mp 32642 32764 32767
mp 32616 32637 32768
= 21139 113
spec 32610 112 4882
= 1 26644
spec 20526 1 20527
refl 113
law 32774
subst 32772 113 21139 32773 32775
mp 32770 32771 32776
intro 32777
mp 32612 32769 32778
mp 32596 32608 32779
mp 32553 32591 32780
imp 18146 32567
all 32356
spec 32783 1 4882
spec 32782 5 32784
mp 3901 32785 4882
mp 32549 32781 32786
intro 32787
mp 3901 4882 4882
intro 32789
intro 32790
mp 3903 4882 32791
intro 32792
dne 32793
mp 3901 32788 32794
intro 32795
mp 3847 4882 4882
intro 32797
intro 32798
mp 3903 4882 32799
intro 32800
dne 32801
mp 3847 32796 32802
intro 32803
mp 3904 32804 4882
mp 32543 4882 32805
intro 32806
gen 32807
mp 3906 32536 32808
intro 32809
dne 32810
intro 32811
gen 32812
intro 32813
gen 32814
mp 32461 32509 32815
intro 32816
gen 32817
mp 32402 32450 32818
mp 4074 32390 32819
intro 32820
mp 4063 32821 18897
intro 32822
mp 4029 32823 18307
intro 32824
mp 4024 32825 15781
intro 32826
mp 3958 32827 9824
intro 32828
mp 3955 32829 7128
intro 32830
= 562 127
imp 32832 89
all 32833
imp 32834 89
spec 181 112 4882
= 2 127
imp 32837 89
all 32838
imp 32839 89
= 1374 0
imp 32841 89
all 32842
imp 32843 89
imp 97 19063
imp 32844 32845
all 31630
spec 125 222 4882
spec 32847 0 32848
spec 32846 112 32849
mp 3915 32850 4882
spec 97 112 4882
mp 32840 32851 32852
mp 32835 32836 32853
intro 32854
dne 32855
intro 32856
intro 32857
gen 32858
gen 32859
gen 32860
gen 32861
gen 32862
gen 32863
mp 3923 32831 32864
intro 32865
mp 3911 32866 18038
intro 32867
mp 3761 32868 16875
intro 32869
mp 3675 32870 16121
intro 32871
= 2085 1298
imp 32873 89
all 32874
imp 32875 89
imp 32876 89
imp 1296 32877
imp 32878 89
= 2085 1313
imp 32880 89
all 32881
imp 32882 89
imp 32883 89
imp 1311 32884
imp 32885 89
= 2085 1328
imp 32887 89
all 32888
imp 32889 89
imp 32890 89
imp 1326 32891
imp 32892 89
imp 32893 89
imp 32886 32894
imp 32895 89
imp 32896 89
imp 32879 32897
imp 32898 89
= 2880 2205
imp 32900 89
all 32901
imp 32902 89
imp 32903 89
imp 2204 32904
imp 32905 89
= 2880 2217
imp 32907 89
all 32908
imp 32909 89
imp 32910 89
imp 2216 32911
imp 32912 89
= 2880 2229
imp 32914 89
all 32915
imp 32916 89
imp 32917 89
imp 2228 32918
imp 32919 89
imp 32920 89
imp 32913 32921
imp 32922 89
imp 32923 89
imp 32906 32924
imp 32925 89
imp 32926 89
imp 2021 32927
imp 32928 89
imp 32929 89
all 32930
imp 32931 89
imp 2014 32932
imp 2017 32933
all 32934
= 8314 2256
imp 32936 89
all 32937
imp 32938 89
imp 32939 89
imp 2255 32940
imp 32941 89
= 8314 1904
imp 32943 89
all 32944
imp 32945 89
imp 32946 89
imp 1902 32947
imp 32948 89
= 8314 1919
imp 32950 89
all 32951
imp 32952 89
imp 32953 89
imp 1917 32954
imp 32955 89
imp 32956 89
imp 32949 32957
imp 32958 89
imp 32959 89
imp 32942 32960
imp 32961 89
imp 32962 89
imp 2077 32963
imp 32964 89
imp 32965 89
all 32966
imp 32967 89
= 8314 1889
imp 32969 89
all 32970
imp 32971 89
imp 32972 89
imp 1887 32973
imp 32974 89
= 8314 2276
imp 32976 89
all 32977
imp 32978 89
imp 32979 89
imp 2275 32980
imp 32981 89
= 8314 2288
imp 32983 89
all 32984
imp 32985 89
imp 32986 89
imp 2287 32987
imp 32988 89
imp 32989 89
imp 32982 32990
imp 32991 89
imp 32992 89
imp 32975 32993
imp 32994 89
imp 32995 89
imp 2077 32996
imp 32997 89
imp 32998 89
all 32999
imp 33000 89
imp 33001 89
imp 32968 33002
imp 33003 89
imp 33004 89
all 33005
imp 33006 89
imp 2017 33007
imp 2073 33008
all 33009
all 33010
imp 33011 89
imp 32935 33012
imp 33013 89
imp 33014 89
imp 2016 33015
imp 33016 89
imp 32899 33017
imp 567 33018
all 33019
all 33020
all 33021
all 33022
= 739 3722
imp 33024 89
all 33025
imp 33026 89
imp 33027 89
imp 3721 33028
imp 33029 89
= 739 3864
imp 33031 89
all 33032
imp 33033 89
imp 33034 89
imp 3863 33035
imp 33036 89
= 665 3605
imp 33038 89
all 33039
imp 33040 89
+ 3610 112
= 739 33042
imp 33043 89
all 33044
imp 33045 89
imp 33046 89
imp 33041 33047
imp 33048 89
imp 33049 89
imp 33037 33050
imp 33051 89
imp 33052 89
imp 33030 33053
imp 33054 89
imp 33055 89
imp 33023 33056
imp 33057 89
imp 33058 89
all 33059
imp 33060 89
imp 33061 89
all 33062
imp 33063 89
spec 3634 512 4882
imp 567 3003
all 33066
all 33067
all 33068
all 33069
imp 33070 1864
imp 33071 89
imp 33072 89
all 33073
imp 33074 89
spec 33062 364 4882
imp 3318 3563
all 33077
all 33078
all 33079
all 33080
imp 1341 89
imp 33081 33082
imp 33083 89
spec 33073 112 4882
= 1374 1154
imp 33086 89
all 33087
imp 33088 89
* 9397 1216
s 33090
= 562 33091
imp 33092 89
all 33093
imp 33094 89
* 1 33091
+ 33096 127
= 1453 33097
imp 33098 89
all 33099
imp 33100 89
imp 33101 89
imp 33095 33102
imp 33103 89
* 9414 1216
s 33105
= 665 33106
imp 33107 89
all 33108
imp 33109 89
* 1 33106
+ 33111 112
= 1453 33112
imp 33113 89
all 33114
imp 33115 89
imp 33116 89
imp 33110 33117
imp 33118 89
* 9431 1216
s 33120
= 7 33121
imp 33122 89
all 33123
imp 33124 89
* 1 33121
+ 33126 5
= 1453 33127
imp 33128 89
all 33129
imp 33130 89
imp 33131 89
imp 33125 33132
imp 33133 89
imp 33134 89
imp 33119 33135
imp 33136 89
imp 33137 89
imp 33104 33138
imp 33139 89
imp 5374 32421
imp 16022 2871
imp 33142 89
imp 33143 89
all 33144
imp 33145 89
imp 5374 33146
imp 5440 33147
all 33148
= 364 6
= 7 739
imp 33151 89
all 33152
imp 33153 89
= 4099 2882
imp 33155 89
all 33156
imp 33157 89
+ 2888 690
= 2887 33159
imp 33160 89
all 33161
imp 33162 89
imp 33163 89
imp 33158 33164
imp 33165 89
imp 33166 2930
imp 33167 89
imp 33168 89
imp 33154 33169
imp 33170 89
imp 33171 89
all 33172
imp 33173 89
imp 33154 2981
imp 33175 89
imp 33176 89
all 33177
imp 33178 89
imp 33179 89
imp 33174 33180
imp 33181 89
imp 33182 89
all 33183
imp 33184 89
imp 5440 33185
imp 33150 33186
all 33187
all 33188
imp 33189 89
imp 33149 33190
imp 33191 89
imp 33192 89
imp 33141 33193
imp 33194 89
imp 33140 33195
imp 33089 33196
= 1619 1216
imp 33198 89
all 33199
imp 33200 89
* 1376 1453
s 33202
= 1374 33203
imp 33204 89
all 33205
imp 33206 89
* 1 33203
+ 33208 364
= 2085 33209
imp 33210 89
all 33211
imp 33212 89
imp 33213 89
imp 33207 33214
imp 33215 89
* 1393 1453
s 33217
= 169 33218
imp 33219 89
all 33220
imp 33221 89
* 1 33218
+ 33223 17
= 2085 33224
imp 33225 89
all 33226
imp 33227 89
imp 33228 89
imp 33222 33229
imp 33230 89
* 1410 1453
s 33232
= 7 33233
imp 33234 89
all 33235
imp 33236 89
* 1 33233
+ 33238 5
= 2085 33239
imp 33240 89
all 33241
imp 33242 89
imp 33243 89
imp 33237 33244
imp 33245 89
imp 33246 89
imp 33231 33247
imp 33248 89
imp 33249 89
imp 33216 33250
imp 33251 89
imp 5820 2015
imp 2077 8299
imp 33254 89
imp 33255 89
all 33256
imp 33257 89
imp 2014 33258
imp 5881 33259
all 33260
= 512 6
= 7 1154
imp 33263 89
all 33264
imp 33265 89
= 4484 8309
imp 33267 89
all 33268
imp 33269 89
+ 8315 739
= 8314 33271
imp 33272 89
all 33273
imp 33274 89
imp 33275 89
imp 33270 33276
imp 33277 89
imp 33278 8357
imp 33279 89
imp 33280 89
imp 33266 33281
imp 33282 89
imp 33283 89
all 33284
imp 33285 89
imp 33266 8408
imp 33287 89
imp 33288 89
all 33289
imp 33290 89
imp 33291 89
imp 33286 33292
imp 33293 89
imp 33294 89
all 33295
imp 33296 89
imp 2017 33297
imp 33262 33298
all 33299
all 33300
imp 33301 89
imp 33261 33302
imp 33303 89
imp 33304 89
imp 33253 33305
imp 33306 89
imp 33252 33307
imp 33201 33308
all 33309
= 2078 1453
imp 33311 89
all 33312
imp 33313 89
* 1620 2085
s 33315
= 665 33316
imp 33317 89
all 33318
imp 33319 89
* 1 33316
+ 33321 112
= 2402 33322
imp 33323 89
all 33324
imp 33325 89
imp 33326 89
imp 33320 33327
imp 33328 89
* 1637 2085
s 33330
= 169 33331
imp 33332 89
all 33333
imp 33334 89
* 1 33331
+ 33336 17
= 2402 33337
imp 33338 89
all 33339
imp 33340 89
imp 33341 89
imp 33335 33342
imp 33343 89
* 1654 2085
s 33345
= 7 33346
imp 33347 89
all 33348
imp 33349 89
* 1 33346
+ 33351 5
= 2402 33352
imp 33353 89
all 33354
imp 33355 89
imp 33356 89
imp 33350 33357
imp 33358 89
imp 33359 89
imp 33344 33360
imp 33361 89
imp 33362 89
imp 33329 33363
imp 33364 89
imp 33154 8538
imp 33366 89
imp 33367 89
all 33368
imp 33369 89
imp 2014 33370
imp 2017 33371
all 33372
= 7 1216
imp 33374 89
all 33375
imp 33376 89
imp 33377 8599
imp 33378 89
imp 33379 89
all 33380
imp 33381 89
imp 33377 8647
imp 33383 89
imp 33384 89
all 33385
imp 33386 89
imp 33387 89
imp 33382 33388
imp 33389 89
imp 33390 89
all 33391
imp 33392 89
imp 2017 33393
imp 2073 33394
all 33395
all 33396
imp 33397 89
imp 33373 33398
imp 33399 89
imp 33400 89
imp 2016 33401
imp 33402 89
imp 33365 33403
imp 33314 33404
all 33405
all 33406
= 562 2085
imp 33408 89
all 33409
imp 33410 89
imp 33411 8924
all 33412
all 33413
all 33414
spec 33415 112 4882
spec 33407 17 33416
spec 33310 5 33417
spec 33197 1 33418
= 4099 739
imp 33420 89
all 33421
imp 33422 89
= 1374 4483
imp 33424 89
all 33425
imp 33426 89
imp 12037 19063
imp 33427 33428
spec 32847 1091 32848
spec 33429 690 33430
mp 3318 33431 4882
mp 33423 33432 4882
mp 3339 33419 33433
mp 3390 33434 4882
intro 33435
intro 33436
gen 33437
gen 33438
gen 33439
gen 33440
mp 33081 4882 33441
mp 1341 33442 4882
intro 33443
mp 33084 33085 33444
intro 33445
mp 33075 33076 33446
intro 33447
mp 33064 33065 33448
intro 33449
intro 33450
intro 33451
intro 33452
gen 33453
gen 33454
gen 33455
gen 33456
gen 33457
gen 33458
gen 33459
mp 3646 32872 33460
intro 33461
= 112 519
imp 33463 89
= 128 690
imp 33465 89
all 33466
imp 33467 89
= 169 12234
imp 33469 89
all 33470
imp 33471 89
imp 9677 1462
imp 33472 33473
all 33474
all 33475
= 169 12350
imp 33477 89
all 33478
imp 33479 89
imp 13853 8695
imp 33480 33481
all 33482
all 33483
= 4786 739
imp 33485 89
all 33486
imp 33487 89
imp 16022 8299
imp 33489 89
imp 33490 89
all 33491
imp 33492 89
imp 5374 33493
imp 5440 33494
all 33495
= 4099 8309
imp 33497 89
all 33498
imp 33499 89
+ 8315 690
= 8314 33501
imp 33502 89
all 33503
imp 33504 89
imp 33505 89
imp 33500 33506
imp 33507 89
imp 33508 8357
imp 33509 89
imp 33510 89
imp 33154 33511
imp 33512 89
imp 33513 89
all 33514
imp 33515 89
imp 33154 8408
imp 33517 89
imp 33518 89
all 33519
imp 33520 89
imp 33521 89
imp 33516 33522
imp 33523 89
imp 33524 89
all 33525
imp 33526 89
imp 5440 33527
imp 33150 33528
all 33529
all 33530
imp 33531 89
imp 33496 33532
imp 33533 89
imp 33534 89
imp 33141 33535
imp 33536 89
imp 16022 3433
imp 33538 89
imp 33539 89
all 33540
imp 33541 89
imp 5374 33542
imp 5440 33543
all 33544
= 4099 3443
imp 33546 89
all 33547
imp 33548 89
+ 3448 690
= 2880 33550
imp 33551 89
all 33552
imp 33553 89
imp 33554 89
imp 33549 33555
imp 33556 89
imp 33557 3490
imp 33558 89
imp 33559 89
imp 33154 33560
imp 33561 89
imp 33562 89
all 33563
imp 33564 89
imp 33154 3541
imp 33566 89
imp 33567 89
all 33568
imp 33569 89
imp 33570 89
imp 33565 33571
imp 33572 89
imp 33573 89
all 33574
imp 33575 89
imp 5440 33576
imp 33150 33577
all 33578
all 33579
imp 33580 89
imp 33545 33581
imp 33582 89
imp 33583 89
imp 33141 33584
imp 33585 89
imp 33537 33586
imp 33488 33587
imp 33484 33588
* 1204 1453
= 169 33590
imp 33591 89
all 33592
imp 33593 89
imp 14286 9677
imp 33594 33595
all 33596
all 33597
= 4478 1154
imp 33599 89
all 33600
imp 33601 89
imp 2077 8538
imp 33603 89
imp 33604 89
all 33605
imp 33606 89
imp 2014 33607
imp 5881 33608
all 33609
= 4484 8548
imp 33611 89
all 33612
imp 33613 89
+ 8554 739
= 8553 33615
imp 33616 89
all 33617
imp 33618 89
imp 33619 89
imp 33614 33620
imp 33621 89
imp 33622 8596
imp 33623 89
imp 33624 89
imp 33266 33625
imp 33626 89
imp 33627 89
all 33628
imp 33629 89
imp 33266 8647
imp 33631 89
imp 33632 89
all 33633
imp 33634 89
imp 33635 89
imp 33630 33636
imp 33637 89
imp 33638 89
all 33639
imp 33640 89
imp 2017 33641
imp 33262 33642
all 33643
all 33644
imp 33645 89
imp 33610 33646
imp 33647 89
imp 33648 89
imp 33253 33649
imp 33650 89
imp 2077 2871
imp 33652 89
imp 33653 89
all 33654
imp 33655 89
imp 2014 33656
imp 5881 33657
all 33658
= 4484 2882
imp 33660 89
all 33661
imp 33662 89
+ 2888 739
= 2887 33664
imp 33665 89
all 33666
imp 33667 89
imp 33668 89
imp 33663 33669
imp 33670 89
imp 33671 2930
imp 33672 89
imp 33673 89
imp 33266 33674
imp 33675 89
imp 33676 89
all 33677
imp 33678 89
imp 33266 2981
imp 33680 89
imp 33681 89
all 33682
imp 33683 89
imp 33684 89
imp 33679 33685
imp 33686 89
imp 33687 89
all 33688
imp 33689 89
imp 2017 33690
imp 33262 33691
all 33692
all 33693
imp 33694 89
imp 33659 33695
imp 33696 89
imp 33697 89
imp 33253 33698
imp 33699 89
imp 33651 33700
imp 33602 33701
imp 33598 33702
all 33703
* 1204 2085
= 169 33705
imp 33706 89
all 33707
imp 33708 89
imp 14313 13853
imp 33709 33710
all 33711
all 33712
= 4473 1216
imp 33714 89
all 33715
imp 33716 89
imp 33154 8793
imp 33718 89
imp 33719 89
all 33720
imp 33721 89
imp 2014 33722
imp 2017 33723
all 33724
imp 33377 8854
imp 33726 89
imp 33727 89
all 33728
imp 33729 89
imp 33377 8902
imp 33731 89
imp 33732 89
all 33733
imp 33734 89
imp 33735 89
imp 33730 33736
imp 33737 89
imp 33738 89
all 33739
imp 33740 89
imp 2017 33741
imp 2073 33742
all 33743
all 33744
imp 33745 89
imp 33725 33746
imp 33747 89
imp 33748 89
imp 2016 33749
imp 33750 89
imp 33154 8299
imp 33752 89
imp 33753 89
all 33754
imp 33755 89
imp 2014 33756
imp 2017 33757
all 33758
imp 33377 8360
imp 33760 89
imp 33761 89
all 33762
imp 33763 89
imp 33377 8408
imp 33765 89
imp 33766 89
all 33767
imp 33768 89
imp 33769 89
imp 33764 33770
imp 33771 89
imp 33772 89
all 33773
imp 33774 89
imp 2017 33775
imp 2073 33776
all 33777
all 33778
imp 33779 89
imp 33759 33780
imp 33781 89
imp 33782 89
imp 2016 33783
imp 33784 89
imp 33751 33785
imp 33717 33786
imp 33713 33787
all 33788
all 33789
* 1204 2402
= 169 33791
imp 33792 89
all 33793
imp 33794 89
* 168 8314
s 33796
= 7 33797
imp 33798 89
all 33799
imp 33800 89
* 1 33797
+ 33802 5
= 8553 33803
imp 33804 89
all 33805
imp 33806 89
imp 33807 89
imp 33801 33808
imp 33809 89
imp 33810 14286
imp 33795 33811
all 33812
all 33813
= 128 1453
imp 33815 89
all 33816
imp 33817 89
imp 14857 8668
imp 33818 33819
imp 33814 33820
all 33821
all 33822
all 33823
* 168 8553
s 33825
= 7 33826
imp 33827 89
all 33828
imp 33829 89
* 1 33826
+ 33831 5
= 8808 33832
imp 33833 89
all 33834
imp 33835 89
imp 33836 89
imp 33830 33837
imp 33838 89
imp 33839 14313
imp 1209 33840
all 33841
all 33842
imp 15114 8923
imp 1745 33844
imp 33843 33845
all 33846
all 33847
all 33848
all 33849
* 168 8808
s 33851
= 7 33852
imp 33853 89
all 33854
imp 33855 89
* 1 33852
+ 33857 5
= 9011 33858
imp 33859 89
all 33860
imp 33861 89
imp 33862 89
imp 33856 33863
imp 33864 89
= 8553 741
imp 33866 89
all 33867
imp 33868 89
imp 33869 89
imp 738 33870
imp 33871 89
imp 33865 33872
imp 1209 33873
all 33874
all 33875
= 8553 2205
imp 33877 89
all 33878
imp 33879 89
imp 33880 89
imp 2204 33881
imp 33882 89
= 8553 2217
imp 33884 89
all 33885
imp 33886 89
imp 33887 89
imp 2216 33888
imp 33889 89
= 8553 2229
imp 33891 89
all 33892
imp 33893 89
imp 33894 89
imp 2228 33895
imp 33896 89
imp 33897 89
imp 33890 33898
imp 33899 89
imp 33900 89
imp 33883 33901
imp 33902 89
imp 33903 89
imp 2021 33904
imp 33905 89
imp 33906 89
all 33907
imp 33908 89
imp 2014 33909
imp 2017 33910
all 33911
= 9011 2256
imp 33913 89
all 33914
imp 33915 89
imp 33916 89
imp 2255 33917
imp 33918 89
= 9011 1904
imp 33920 89
all 33921
imp 33922 89
imp 33923 89
imp 1902 33924
imp 33925 89
= 9011 1919
imp 33927 89
all 33928
imp 33929 89
imp 33930 89
imp 1917 33931
imp 33932 89
imp 33933 89
imp 33926 33934
imp 33935 89
imp 33936 89
imp 33919 33937
imp 33938 89
imp 33939 89
imp 2077 33940
imp 33941 89
imp 33942 89
all 33943
imp 33944 89
= 9011 1889
imp 33946 89
all 33947
imp 33948 89
imp 33949 89
imp 1887 33950
imp 33951 89
= 9011 2276
imp 33953 89
all 33954
imp 33955 89
imp 33956 89
imp 2275 33957
imp 33958 89
= 9011 2288
imp 33960 89
all 33961
imp 33962 89
imp 33963 89
imp 2287 33964
imp 33965 89
imp 33966 89
imp 33959 33967
imp 33968 89
imp 33969 89
imp 33952 33970
imp 33971 89
imp 33972 89
imp 2077 33973
imp 33974 89
imp 33975 89
all 33976
imp 33977 89
imp 33978 89
imp 33945 33979
imp 33980 89
imp 33981 89
all 33982
imp 33983 89
imp 2017 33984
imp 2073 33985
all 33986
all 33987
imp 33988 89
imp 33912 33989
imp 33990 89
imp 33991 89
imp 2016 33992
imp 33993 89
imp 15480 33994
imp 1745 33995
imp 33876 33996
all 33997
all 33998
all 33999
all 34000
all 34001
* 168 9011
s 34003
= 7 34004
imp 34005 89
all 34006
imp 34007 89
* 1 34004
+ 34009 5
= 14999 34010
imp 34011 89
all 34012
imp 34013 89
imp 34014 89
imp 34008 34015
imp 34016 89
imp 34017 748
imp 1209 34018
all 34019
all 34020
= 169 14994
imp 34022 89
all 34023
imp 34024 89
+ 15000 17
= 14999 34026
imp 34027 89
all 34028
imp 34029 89
imp 34030 89
imp 34025 34031
imp 34032 89
= 793 15010
imp 34034 89
all 34035
imp 34036 89
+ 15015 51
= 14999 34038
imp 34039 89
all 34040
imp 34041 89
imp 34042 89
imp 34037 34043
imp 34044 89
= 665 15025
imp 34046 89
all 34047
imp 34048 89
+ 15030 112
= 14999 34050
imp 34051 89
all 34052
imp 34053 89
imp 34054 89
imp 34049 34055
imp 34056 89
imp 34057 89
imp 34045 34058
imp 34059 89
imp 34060 89
imp 34033 34061
imp 34062 89
imp 34063 89
imp 2021 34064
imp 34065 89
imp 34066 89
all 34067
imp 34068 89
imp 2014 34069
imp 2017 34070
all 34071
* 1751 15365
s 34073
= 2078 34074
imp 34075 89
all 34076
imp 34077 89
* 1 34074
+ 34079 519
= 15569 34080
imp 34081 89
all 34082
imp 34083 89
imp 34084 89
imp 34078 34085
imp 34086 89
* 1768 15365
s 34088
= 665 34089
imp 34090 89
all 34091
imp 34092 89
* 1 34089
+ 34094 112
= 15569 34095
imp 34096 89
all 34097
imp 34098 89
imp 34099 89
imp 34093 34100
imp 34101 89
* 1785 15365
s 34103
= 169 34104
imp 34105 89
all 34106
imp 34107 89
* 1 34104
+ 34109 17
= 15569 34110
imp 34111 89
all 34112
imp 34113 89
imp 34114 89
imp 34108 34115
imp 34116 89
imp 34117 89
imp 34102 34118
imp 34119 89
imp 34120 89
imp 34087 34121
imp 34122 89
imp 34123 89
imp 2077 34124
imp 34125 89
imp 34126 89
all 34127
imp 34128 89
= 562 34074
imp 34130 89
all 34131
imp 34132 89
+ 34079 127
= 15569 34134
imp 34135 89
all 34136
imp 34137 89
imp 34138 89
imp 34133 34139
imp 34140 89
= 169 34089
imp 34142 89
all 34143
imp 34144 89
+ 34094 17
= 15569 34146
imp 34147 89
all 34148
imp 34149 89
imp 34150 89
imp 34145 34151
imp 34152 89
= 1374 34104
imp 34154 89
all 34155
imp 34156 89
+ 34109 364
= 15569 34158
imp 34159 89
all 34160
imp 34161 89
imp 34162 89
imp 34157 34163
imp 34164 89
imp 34165 89
imp 34153 34166
imp 34167 89
imp 34168 89
imp 34141 34169
imp 34170 89
imp 34171 89
imp 2077 34172
imp 34173 89
imp 34174 89
all 34175
imp 34176 89
imp 34177 89
imp 34129 34178
imp 34179 89
imp 34180 89
all 34181
imp 34182 89
imp 2017 34183
imp 2073 34184
all 34185
all 34186
imp 34187 89
imp 34072 34188
imp 34189 89
imp 34190 89
imp 2016 34191
imp 34192 89
imp 34193 2323
imp 1745 34194
imp 34021 34195
all 34196
all 34197
all 34198
all 34199
all 34200
all 34201
= 15365 1218
imp 34203 89
all 34204
imp 34205 89
imp 34206 89
imp 1215 34207
imp 34208 89
imp 34209 748
imp 1209 34210
all 34211
all 34212
= 15365 2026
imp 34214 89
all 34215
imp 34216 89
imp 34217 89
imp 2025 34218
imp 34219 89
= 15365 2038
imp 34221 89
all 34222
imp 34223 89
imp 34224 89
imp 2037 34225
imp 34226 89
= 15365 2050
imp 34228 89
all 34229
imp 34230 89
imp 34231 89
imp 2049 34232
imp 34233 89
imp 34234 89
imp 34227 34235
imp 34236 89
imp 34237 89
imp 34220 34238
imp 34239 89
imp 34240 89
imp 2021 34241
imp 34242 89
imp 34243 89
all 34244
imp 34245 89
imp 2014 34246
imp 2017 34247
all 34248
v n24
= 34250 2087
imp 34251 89
all 34252
imp 34253 89
imp 34254 89
imp 2084 34255
imp 34256 89
= 34250 2102
imp 34258 89
all 34259
imp 34260 89
imp 34261 89
imp 2100 34262
imp 34263 89
= 34250 2117
imp 34265 89
all 34266
imp 34267 89
imp 34268 89
imp 2115 34269
imp 34270 89
imp 34271 89
imp 34264 34272
imp 34273 89
imp 34274 89
imp 34257 34275
imp 34276 89
imp 34277 89
imp 2077 34278
imp 34279 89
imp 34280 89
all 34281
imp 34282 89
= 34250 2141
imp 34284 89
all 34285
imp 34286 89
imp 34287 89
imp 2140 34288
imp 34289 89
= 34250 2153
imp 34291 89
all 34292
imp 34293 89
imp 34294 89
imp 2152 34295
imp 34296 89
= 34250 2165
imp 34298 89
all 34299
imp 34300 89
imp 34301 89
imp 2164 34302
imp 34303 89
imp 34304 89
imp 34297 34305
imp 34306 89
imp 34307 89
imp 34290 34308
imp 34309 89
imp 34310 89
imp 2077 34311
imp 34312 89
imp 34313 89
all 34314
imp 34315 89
imp 34316 89
imp 34283 34317
imp 34318 89
imp 34319 89
all 34320
imp 34321 89
imp 2017 34322
imp 2073 34323
all 34324
all 34325
imp 34326 89
imp 34249 34327
imp 34328 89
imp 34329 89
imp 2016 34330
imp 34331 89
imp 34332 2323
imp 1745 34333
imp 34213 34334
all 34335
all 34336
all 34337
all 34338
all 34339
all 34340
all 34341
spec 2334 1216 4882
spec 34342 1154 34343
spec 34202 739 34344
spec 34002 690 34345
spec 33850 519 34346
spec 33824 112 34347
spec 33790 17 34348
spec 33704 5 34349
spec 33589 1 34350
mp 33476 34351 4882
= 128 561
imp 34353 89
all 34354
imp 34355 89
= 4786 563
imp 34357 89
all 34358
imp 34359 89
imp 19063 22506
imp 34360 34361
spec 22536 222 22537
spec 34362 519 34363
spec 102 112 4882
mp 34356 34364 34365
mp 3134 34366 4882
mp 33468 34352 34367
= 1374 739
imp 34369 89
all 34370
imp 34371 89
* 9397 1453
s 34373
= 562 34374
imp 34375 89
all 34376
imp 34377 89
* 1 34374
+ 34379 127
= 2085 34380
imp 34381 89
all 34382
imp 34383 89
imp 34384 89
imp 34378 34385
imp 34386 89
* 9414 1453
s 34388
= 665 34389
imp 34390 89
all 34391
imp 34392 89
* 1 34389
+ 34394 112
= 2085 34395
imp 34396 89
all 34397
imp 34398 89
imp 34399 89
imp 34393 34400
imp 34401 89
* 9431 1453
s 34403
= 7 34404
imp 34405 89
all 34406
imp 34407 89
* 1 34404
+ 34409 5
= 2085 34410
imp 34411 89
all 34412
imp 34413 89
imp 34414 89
imp 34408 34415
imp 34416 89
imp 34417 89
imp 34402 34418
imp 34419 89
imp 34420 89
imp 34387 34421
imp 34422 89
imp 34423 33537
imp 34372 34424
= 1619 1154
imp 34426 89
all 34427
imp 34428 89
* 1376 2085
s 34430
= 1374 34431
imp 34432 89
all 34433
imp 34434 89
* 1 34431
+ 34436 364
= 2402 34437
imp 34438 89
all 34439
imp 34440 89
imp 34441 89
imp 34435 34442
imp 34443 89
* 1393 2085
s 34445
= 169 34446
imp 34447 89
all 34448
imp 34449 89
* 1 34446
+ 34451 17
= 2402 34452
imp 34453 89
all 34454
imp 34455 89
imp 34456 89
imp 34450 34457
imp 34458 89
* 1410 2085
s 34460
= 7 34461
imp 34462 89
all 34463
imp 34464 89
* 1 34461
+ 34466 5
= 2402 34467
imp 34468 89
all 34469
imp 34470 89
imp 34471 89
imp 34465 34472
imp 34473 89
imp 34474 89
imp 34459 34475
imp 34476 89
imp 34477 89
imp 34444 34478
imp 34479 89
imp 34480 33651
imp 34429 34481
all 34482
= 2078 1216
imp 34484 89
all 34485
imp 34486 89
* 1620 2402
s 34488
= 665 34489
imp 34490 89
all 34491
imp 34492 89
* 1 34489
+ 34494 112
= 2880 34495
imp 34496 89
all 34497
imp 34498 89
imp 34499 89
imp 34493 34500
imp 34501 89
* 1637 2402
s 34503
= 169 34504
imp 34505 89
all 34506
imp 34507 89
* 1 34504
+ 34509 17
= 2880 34510
imp 34511 89
all 34512
imp 34513 89
imp 34514 89
imp 34508 34515
imp 34516 89
* 1654 2402
s 34518
= 7 34519
imp 34520 89
all 34521
imp 34522 89
* 1 34519
+ 34524 5
= 2880 34525
imp 34526 89
all 34527
imp 34528 89
imp 34529 89
imp 34523 34530
imp 34531 89
imp 34532 89
imp 34517 34533
imp 34534 89
imp 34535 89
imp 34502 34536
imp 34537 89
imp 34538 33751
imp 34487 34539
all 34540
all 34541
= 562 1453
imp 34543 89
all 34544
imp 34545 89
imp 34546 14858
all 34547
all 34548
all 34549
spec 34550 112 4882
spec 34542 17 34551
spec 34483 5 34552
spec 34425 1 34553
mp 3134 34554 4882
* 9397 1154
s 34556
= 562 34557
imp 34558 89
all 34559
imp 34560 89
* 1 34557
+ 34562 127
= 1216 34563
imp 34564 89
all 34565
imp 34566 89
imp 34567 89
imp 34561 34568
imp 34569 89
* 9414 1154
s 34571
= 665 34572
imp 34573 89
all 34574
imp 34575 89
* 1 34572
+ 34577 112
= 1216 34578
imp 34579 89
all 34580
imp 34581 89
imp 34582 89
imp 34576 34583
imp 34584 89
* 9431 1154
s 34586
= 7 34587
imp 34588 89
all 34589
imp 34590 89
* 1 34587
+ 34592 5
= 1216 34593
imp 34594 89
all 34595
imp 34596 89
imp 34597 89
imp 34591 34598
imp 34599 89
imp 34600 89
imp 34585 34601
imp 34602 89
imp 34603 89
imp 34570 34604
imp 34605 89
imp 34606 34423
imp 34372 34607
imp 33484 34608
* 1376 1216
s 34610
= 1374 34611
imp 34612 89
all 34613
imp 34614 89
* 1 34611
+ 34616 364
= 1453 34617
imp 34618 89
all 34619
imp 34620 89
imp 34621 89
imp 34615 34622
imp 34623 89
* 1393 1216
s 34625
= 169 34626
imp 34627 89
all 34628
imp 34629 89
* 1 34626
+ 34631 17
= 1453 34632
imp 34633 89
all 34634
imp 34635 89
imp 34636 89
imp 34630 34637
imp 34638 89
* 1410 1216
s 34640
= 7 34641
imp 34642 89
all 34643
imp 34644 89
* 1 34641
+ 34646 5
= 1453 34647
imp 34648 89
all 34649
imp 34650 89
imp 34651 89
imp 34645 34652
imp 34653 89
imp 34654 89
imp 34639 34655
imp 34656 89
imp 34657 89
imp 34624 34658
imp 34659 89
imp 34660 34480
imp 34429 34661
imp 33598 34662
all 34663
* 1620 1453
s 34665
= 665 34666
imp 34667 89
all 34668
imp 34669 89
* 1 34666
+ 34671 112
= 2085 34672
imp 34673 89
all 34674
imp 34675 89
imp 34676 89
imp 34670 34677
imp 34678 89
* 1637 1453
s 34680
= 169 34681
imp 34682 89
all 34683
imp 34684 89
* 1 34681
+ 34686 17
= 2085 34687
imp 34688 89
all 34689
imp 34690 89
imp 34691 89
imp 34685 34692
imp 34693 89
* 1654 1453
s 34695
= 7 34696
imp 34697 89
all 34698
imp 34699 89
* 1 34696
+ 34701 5
= 2085 34702
imp 34703 89
all 34704
imp 34705 89
imp 34706 89
imp 34700 34707
imp 34708 89
imp 34709 89
imp 34694 34710
imp 34711 89
imp 34712 89
imp 34679 34713
imp 34714 89
imp 34715 34538
imp 34487 34716
imp 33713 34717
all 34718
all 34719
imp 8495 14685
imp 34546 34721
imp 33814 34722
all 34723
all 34724
all 34725
imp 8750 14941
imp 1233 34727
imp 33843 34728
all 34729
all 34730
all 34731
all 34732
= 2887 1298
imp 34734 89
all 34735
imp 34736 89
imp 34737 89
imp 1296 34738
imp 34739 89
= 2887 1313
imp 34741 89
all 34742
imp 34743 89
imp 34744 89
imp 1311 34745
imp 34746 89
= 2887 1328
imp 34748 89
all 34749
imp 34750 89
imp 34751 89
imp 1326 34752
imp 34753 89
imp 34754 89
imp 34747 34755
imp 34756 89
imp 34757 89
imp 34740 34758
imp 34759 89
imp 34760 15307
imp 1233 34761
imp 33876 34762
all 34763
all 34764
all 34765
all 34766
all 34767
* 1235 8553
s 34769
= 665 34770
imp 34771 89
all 34772
imp 34773 89
* 1 34770
+ 34775 112
= 8808 34776
imp 34777 89
all 34778
imp 34779 89
imp 34780 89
imp 34774 34781
imp 34782 89
* 1252 8553
s 34784
= 169 34785
imp 34786 89
all 34787
imp 34788 89
* 1 34785
+ 34790 17
= 8808 34791
imp 34792 89
all 34793
imp 34794 89
imp 34795 89
imp 34789 34796
imp 34797 89
* 1269 8553
s 34799
= 7 34800
imp 34801 89
all 34802
imp 34803 89
* 1 34800
+ 34805 5
= 8808 34806
imp 34807 89
all 34808
imp 34809 89
imp 34810 89
imp 34804 34811
imp 34812 89
imp 34813 89
imp 34798 34814
imp 34815 89
imp 34816 89
imp 34783 34817
imp 34818 89
imp 1341 34819
imp 1233 34820
imp 34021 34821
all 34822
all 34823
all 34824
all 34825
all 34826
all 34827
= 9011 1243
imp 34829 89
all 34830
imp 34831 89
imp 34832 89
imp 1241 34833
imp 34834 89
= 9011 1260
imp 34836 89
all 34837
imp 34838 89
imp 34839 89
imp 1258 34840
imp 34841 89
= 9011 1277
imp 34843 89
all 34844
imp 34845 89
imp 34846 89
imp 1275 34847
imp 34848 89
imp 34849 89
imp 34842 34850
imp 34851 89
imp 34852 89
imp 34835 34853
imp 34854 89
imp 1341 34855
imp 1233 34856
imp 34213 34857
all 34858
all 34859
all 34860
all 34861
all 34862
all 34863
all 34864
spec 1364 1216 4882
spec 34865 1154 34866
spec 34828 739 34867
spec 34768 690 34868
spec 34733 519 34869
spec 34726 112 34870
spec 34720 17 34871
spec 34664 5 34872
spec 34609 1 34873
mp 33476 34874 4882
mp 3134 34875 4882
mp 1534 34876 4882
mp 2828 34555 34877
mp 3002 34368 34878
intro 34879
spec 29105 519 29106
= 1374 6
imp 34882 89
all 34883
imp 34884 89
imp 34885 22506
spec 306 112 4882
spec 34886 519 34887
mp 3318 34888 4882
mp 33468 34881 34889
mp 33464 34890 4882
mp 3134 34880 34891
mp 2517 4882 34892
intro 34893
= 665 14070
imp 34895 89
all 34896
imp 34897 89
+ 14075 112
= 1154 34899
imp 34900 89
all 34901
imp 34902 89
imp 34903 89
imp 34898 34904
imp 34905 89
imp 34906 14117
imp 34907 89
= 17 512
= 5 364
= 1 127
imp 34911 89
imp 34910 34912
imp 34913 89
imp 34914 89
imp 34909 34915
imp 34916 89
subst 18351 1 127 4882 18371
imp 5374 5881
= 5 0
= 4099 2111
imp 34921 89
all 34922
imp 34923 89
+ 2116 690
= 2085 34925
imp 34926 89
all 34927
imp 34928 89
imp 34929 89
imp 34924 34930
imp 34931 89
imp 34932 89
imp 3414 34933
imp 34934 89
imp 34935 89
imp 3402 34936
imp 34937 89
imp 34938 89
imp 16022 34939
imp 34940 89
imp 34941 89
all 34942
imp 34943 89
imp 34920 34944
imp 5440 34945
all 34946
= 17 193
= 4528 3473
imp 34949 89
all 34950
imp 34951 89
+ 3478 1154
= 2880 34953
imp 34954 89
all 34955
imp 34956 89
imp 34957 89
imp 34952 34958
imp 34959 89
imp 34960 89
imp 3522 34961
imp 34962 89
imp 34963 89
imp 3510 34964
imp 34965 89
imp 34966 89
imp 33154 34967
imp 34968 89
imp 34969 89
all 34970
imp 34971 89
imp 34972 89
imp 33565 34973
imp 34974 89
imp 34975 89
all 34976
imp 34977 89
imp 34948 34978
imp 33150 34979
all 34980
all 34981
imp 34982 89
imp 34947 34983
imp 34984 89
imp 34985 89
imp 34919 34986
imp 34987 89
subst 18806 5 364 4882 18808
= 364 864
imp 191 34990
= 519 0
imp 34992 34944
imp 194 34993
all 34994
= 17 6
= 690 193
= 1374 3443
imp 34998 89
all 34999
imp 35000 89
+ 3448 364
= 2880 35002
imp 35003 89
all 35004
imp 35005 89
imp 35006 89
imp 35001 35007
imp 35008 89
imp 35009 3490
imp 35010 89
imp 35011 89
imp 33154 35012
imp 35013 89
imp 35014 89
all 35015
imp 35016 89
imp 35017 34973
imp 35018 89
imp 35019 89
all 35020
imp 35021 89
imp 34997 35022
imp 34996 35023
all 35024
all 35025
imp 35026 89
imp 34995 35027
imp 35028 89
imp 35029 89
imp 34991 35030
imp 35031 89
subst 20228 17 512 4882 20263
imp 34992 34990
imp 423 34939
imp 35035 89
imp 35036 89
all 35037
imp 35038 89
imp 34992 35039
imp 34997 35040
all 35041
= 739 6
= 10301 3443
imp 35044 89
all 35045
imp 35046 89
+ 3448 1453
= 2880 35048
imp 35049 89
all 35050
imp 35051 89
imp 35052 89
imp 35047 35053
imp 35054 89
imp 35055 3490
imp 35056 89
imp 35057 89
imp 1749 35058
imp 35059 89
imp 35060 89
all 35061
imp 35062 89
imp 1749 34967
imp 35064 89
imp 35065 89
all 35066
imp 35067 89
imp 35068 89
imp 35063 35069
imp 35070 89
imp 35071 89
all 35072
imp 35073 89
imp 34997 35074
imp 35043 35075
all 35076
all 35077
imp 35078 89
imp 35042 35079
imp 35080 89
imp 35081 89
imp 35034 35082
imp 35083 89
refl 112
law 35085
subst 34911 112 519 4882 35086
subst 35084 519 112 35087 4882
subst 35032 512 17 35033 35088
subst 34988 364 5 34989 35089
subst 33586 127 1 34918 35090
intro 35091
mp 34911 4882 4882
intro 35093
intro 35094
mp 34913 4882 35095
intro 35096
dne 35097
mp 34911 35092 35098
intro 35099
mp 34910 4882 4882
intro 35101
intro 35102
mp 34913 4882 35103
intro 35104
dne 35105
mp 34910 35100 35106
intro 35107
mp 34914 4882 4882
intro 35109
intro 35110
mp 34916 4882 35111
intro 35112
dne 35113
mp 34914 35108 35114
intro 35115
mp 34909 4882 4882
intro 35117
intro 35118
mp 34916 4882 35119
intro 35120
dne 35121
mp 34909 35116 35122
intro 35123
= 2078 14070
imp 35125 89
all 35126
imp 35127 89
+ 14075 519
= 1154 35129
imp 35130 89
all 35131
imp 35132 89
imp 35133 89
imp 35128 35134
imp 35135 89
= 1619 14085
imp 35137 89
all 35138
imp 35139 89
+ 14090 512
= 1154 35141
imp 35142 89
all 35143
imp 35144 89
imp 35145 89
imp 35140 35146
imp 35147 89
= 1374 14100
imp 35149 89
all 35150
imp 35151 89
+ 14105 364
= 1154 35153
imp 35154 89
all 35155
imp 35156 89
imp 35157 89
imp 35152 35158
imp 35159 89
imp 35160 89
imp 35148 35161
imp 35162 89
imp 35163 89
imp 35136 35164
imp 35165 89
= 562 14163
imp 35167 89
all 35168
imp 35169 89
+ 14168 127
= 1216 35171
imp 35172 89
all 35173
imp 35174 89
imp 35175 89
imp 35170 35176
imp 35177 89
= 665 14178
imp 35179 89
all 35180
imp 35181 89
+ 14183 112
= 1216 35183
imp 35184 89
all 35185
imp 35186 89
imp 35187 89
imp 35182 35188
imp 35189 89
= 169 14193
imp 35191 89
all 35192
imp 35193 89
+ 14198 17
= 1216 35195
imp 35196 89
all 35197
imp 35198 89
imp 35199 89
imp 35194 35200
imp 35201 89
imp 35202 89
imp 35190 35203
imp 35204 89
imp 35205 89
imp 35178 35206
imp 35207 89
= 4099 14163
imp 35209 89
all 35210
imp 35211 89
+ 14168 690
= 1216 35213
imp 35214 89
all 35215
imp 35216 89
imp 35217 89
imp 35212 35218
imp 35219 89
= 2078 14178
imp 35221 89
all 35222
imp 35223 89
+ 14183 519
= 1216 35225
imp 35226 89
all 35227
imp 35228 89
imp 35229 89
imp 35224 35230
imp 35231 89
imp 35232 14207
imp 35233 89
imp 35234 89
imp 35220 35235
imp 35236 89
imp 34909 187
imp 35238 89
imp 35239 89
imp 33463 35240
imp 35241 89
imp 35237 35242
imp 35208 35243
* 12235 1216
s 35245
= 1374 35246
imp 35247 89
all 35248
imp 35249 89
* 1 35246
+ 35251 364
= 1453 35252
imp 35253 89
all 35254
imp 35255 89
imp 35256 89
imp 35250 35257
imp 35258 89
* 12252 1216
s 35260
= 562 35261
imp 35262 89
all 35263
imp 35264 89
* 1 35261
+ 35266 127
= 1453 35267
imp 35268 89
all 35269
imp 35270 89
imp 35271 89
imp 35265 35272
imp 35273 89
* 12269 1216
s 35275
= 665 35276
imp 35277 89
all 35278
imp 35279 89
* 1 35276
+ 35281 112
= 1453 35282
imp 35283 89
all 35284
imp 35285 89
imp 35286 89
imp 35280 35287
imp 35288 89
imp 35289 89
imp 35274 35290
imp 35291 89
imp 35292 89
imp 35259 35293
imp 35294 89
= 4484 35246
imp 35296 89
all 35297
imp 35298 89
+ 35251 739
= 1453 35300
imp 35301 89
all 35302
imp 35303 89
imp 35304 89
imp 35299 35305
imp 35306 89
= 169 35261
imp 35308 89
all 35309
imp 35310 89
+ 35266 17
= 1453 35312
imp 35313 89
all 35314
imp 35315 89
imp 35316 89
imp 35311 35317
imp 35318 89
= 7 35276
imp 35320 89
all 35321
imp 35322 89
+ 35281 5
= 1453 35324
imp 35325 89
all 35326
imp 35327 89
imp 35328 89
imp 35323 35329
imp 35330 89
imp 35331 89
imp 35319 35332
imp 35333 89
imp 35334 89
imp 35307 35335
imp 35336 89
= 127 690
= 112 5
imp 18350 89
imp 35339 35340
imp 35341 89
imp 35342 89
imp 35338 35343
imp 35344 89
imp 35337 35345
imp 35295 35346
all 35347
* 12351 1453
s 35349
= 1619 35350
imp 35351 89
all 35352
imp 35353 89
* 1 35350
+ 35355 512
= 2085 35356
imp 35357 89
all 35358
imp 35359 89
imp 35360 89
imp 35354 35361
imp 35362 89
* 12368 1453
s 35364
= 1374 35365
imp 35366 89
all 35367
imp 35368 89
* 1 35365
+ 35370 364
= 2085 35371
imp 35372 89
all 35373
imp 35374 89
imp 35375 89
imp 35369 35376
imp 35377 89
* 12385 1453
s 35379
= 562 35380
imp 35381 89
all 35382
imp 35383 89
* 1 35380
+ 35385 127
= 2085 35386
imp 35387 89
all 35388
imp 35389 89
imp 35390 89
imp 35384 35391
imp 35392 89
imp 35393 89
imp 35378 35394
imp 35395 89
imp 35396 89
imp 35363 35397
imp 35398 89
= 665 35350
imp 35400 89
all 35401
imp 35402 89
+ 35355 112
= 2085 35404
imp 35405 89
all 35406
imp 35407 89
imp 35408 89
imp 35403 35409
imp 35410 89
= 169 35365
imp 35412 89
all 35413
imp 35414 89
+ 35370 17
= 2085 35416
imp 35417 89
all 35418
imp 35419 89
imp 35420 89
imp 35415 35421
imp 35422 89
= 7 35380
imp 35424 89
all 35425
imp 35426 89
+ 35385 5
= 2085 35428
imp 35429 89
all 35430
imp 35431 89
imp 35432 89
imp 35427 35433
imp 35434 89
imp 35435 89
imp 35423 35436
imp 35437 89
imp 35438 89
imp 35411 35439
imp 35440 89
imp 35441 1726
imp 35399 35442
all 35443
all 35444
s 33590
* 35446 2085
s 35447
= 2078 35448
imp 35449 89
all 35450
imp 35451 89
* 1 35448
+ 35453 519
= 2402 35454
imp 35455 89
all 35456
imp 35457 89
imp 35458 89
imp 35452 35459
imp 35460 89
+ 33590 51
s 35462
* 35463 2085
s 35464
= 1619 35465
imp 35466 89
all 35467
imp 35468 89
* 1 35465
+ 35470 512
= 2402 35471
imp 35472 89
all 35473
imp 35474 89
imp 35475 89
imp 35469 35476
imp 35477 89
+ 33590 792
s 35479
* 35480 2085
s 35481
= 562 35482
imp 35483 89
all 35484
imp 35485 89
* 1 35482
+ 35487 127
= 2402 35488
imp 35489 89
all 35490
imp 35491 89
imp 35492 89
imp 35486 35493
imp 35494 89
imp 35495 89
imp 35478 35496
imp 35497 89
imp 35498 89
imp 35461 35499
imp 35500 89
= 665 35448
imp 35502 89
all 35503
imp 35504 89
+ 35453 112
= 2402 35506
imp 35507 89
all 35508
imp 35509 89
imp 35510 89
imp 35505 35511
imp 35512 89
= 169 35465
imp 35514 89
all 35515
imp 35516 89
+ 35470 17
= 2402 35518
imp 35519 89
all 35520
imp 35521 89
imp 35522 89
imp 35517 35523
imp 35524 89
= 7 35482
imp 35526 89
all 35527
imp 35528 89
+ 35487 5
= 2402 35530
imp 35531 89
all 35532
imp 35533 89
imp 35534 89
imp 35529 35535
imp 35536 89
imp 35537 89
imp 35525 35538
imp 35539 89
imp 35540 89
imp 35513 35541
imp 35542 89
= 512 17
= 364 5
imp 35545 1721
imp 35546 89
imp 35547 89
imp 35544 35548
imp 35549 89
imp 35543 35550
imp 35501 35551
all 35552
all 35553
all 35554
s 33705
* 35556 2402
s 35557
= 4099 35558
imp 35559 89
all 35560
imp 35561 89
* 1 35558
+ 35563 690
= 2880 35564
imp 35565 89
all 35566
imp 35567 89
imp 35568 89
imp 35562 35569
imp 35570 89
+ 33705 51
s 35572
* 35573 2402
s 35574
= 1374 35575
imp 35576 89
all 35577
imp 35578 89
* 1 35575
+ 35580 364
= 2880 35581
imp 35582 89
all 35583
imp 35584 89
imp 35585 89
imp 35579 35586
imp 35587 89
+ 33705 792
s 35589
* 35590 2402
s 35591
= 562 35592
imp 35593 89
all 35594
imp 35595 89
* 1 35592
+ 35597 127
= 2880 35598
imp 35599 89
all 35600
imp 35601 89
imp 35602 89
imp 35596 35603
imp 35604 89
imp 35605 89
imp 35588 35606
imp 35607 89
imp 35608 89
imp 35571 35609
imp 35610 89
= 665 35558
imp 35612 89
all 35613
imp 35614 89
+ 35563 112
= 2880 35616
imp 35617 89
all 35618
imp 35619 89
imp 35620 89
imp 35615 35621
imp 35622 89
= 169 35575
imp 35624 89
all 35625
imp 35626 89
+ 35580 17
= 2880 35628
imp 35629 89
all 35630
imp 35631 89
imp 35632 89
imp 35627 35633
imp 35634 89
= 7 35592
imp 35636 89
all 35637
imp 35638 89
+ 35597 5
= 2880 35640
imp 35641 89
all 35642
imp 35643 89
imp 35644 89
imp 35639 35645
imp 35646 89
imp 35647 89
imp 35635 35648
imp 35649 89
imp 35650 89
imp 35623 35651
imp 35652 89
= 519 17
imp 35654 1724
imp 35655 89
imp 35653 35656
imp 35611 35657
all 35658
all 35659
all 35660
all 35661
s 33791
* 35663 2880
s 35664
= 1619 35665
imp 35666 89
all 35667
imp 35668 89
* 1 35665
+ 35670 512
= 2887 35671
imp 35672 89
all 35673
imp 35674 89
imp 35675 89
imp 35669 35676
imp 35677 89
+ 33791 51
s 35679
* 35680 2880
s 35681
= 1374 35682
imp 35683 89
all 35684
imp 35685 89
* 1 35682
+ 35687 364
= 2887 35688
imp 35689 89
all 35690
imp 35691 89
imp 35692 89
imp 35686 35693
imp 35694 89
+ 33791 792
s 35696
* 35697 2880
s 35698
= 562 35699
imp 35700 89
all 35701
imp 35702 89
* 1 35699
+ 35704 127
= 2887 35705
imp 35706 89
all 35707
imp 35708 89
imp 35709 89
imp 35703 35710
imp 35711 89
imp 35712 89
imp 35695 35713
imp 35714 89
imp 35715 89
imp 35678 35716
imp 35717 89
= 665 35665
imp 35719 89
all 35720
imp 35721 89
+ 35670 112
= 2887 35723
imp 35724 89
all 35725
imp 35726 89
imp 35727 89
imp 35722 35728
imp 35729 89
= 169 35682
imp 35731 89
all 35732
imp 35733 89
+ 35687 17
= 2887 35735
imp 35736 89
all 35737
imp 35738 89
imp 35739 89
imp 35734 35740
imp 35741 89
= 7 35699
imp 35743 89
all 35744
imp 35745 89
+ 35704 5
= 2887 35747
imp 35748 89
all 35749
imp 35750 89
imp 35751 89
imp 35746 35752
imp 35753 89
imp 35754 89
imp 35742 35755
imp 35756 89
imp 35757 89
imp 35730 35758
imp 35759 89
imp 35760 1726
imp 35718 35761
all 35762
all 35763
all 35764
all 35765
all 35766
* 1620 2887
s 35768
= 1619 35769
imp 35770 89
all 35771
imp 35772 89
* 1 35769
+ 35774 512
= 8314 35775
imp 35776 89
all 35777
imp 35778 89
imp 35779 89
imp 35773 35780
imp 35781 89
* 1637 2887
s 35783
= 1374 35784
imp 35785 89
all 35786
imp 35787 89
* 1 35784
+ 35789 364
= 8314 35790
imp 35791 89
all 35792
imp 35793 89
imp 35794 89
imp 35788 35795
imp 35796 89
* 1654 2887
s 35798
= 562 35799
imp 35800 89
all 35801
imp 35802 89
* 1 35799
+ 35804 127
= 8314 35805
imp 35806 89
all 35807
imp 35808 89
imp 35809 89
imp 35803 35810
imp 35811 89
imp 35812 89
imp 35797 35813
imp 35814 89
imp 35815 89
imp 35782 35816
imp 35817 89
= 665 35769
imp 35819 89
all 35820
imp 35821 89
+ 35774 112
= 8314 35823
imp 35824 89
all 35825
imp 35826 89
imp 35827 89
imp 35822 35828
imp 35829 89
= 169 35784
imp 35831 89
all 35832
imp 35833 89
+ 35789 17
= 8314 35835
imp 35836 89
all 35837
imp 35838 89
imp 35839 89
imp 35834 35840
imp 35841 89
= 7 35799
imp 35843 89
all 35844
imp 35845 89
+ 35804 5
= 8314 35847
imp 35848 89
all 35849
imp 35850 89
imp 35851 89
imp 35846 35852
imp 35853 89
imp 35854 89
imp 35842 35855
imp 35856 89
imp 35857 89
imp 35830 35858
imp 35859 89
imp 35860 1726
imp 35818 35861
all 35862
all 35863
all 35864
all 35865
all 35866
all 35867
= 8553 1628
imp 35869 89
all 35870
imp 35871 89
imp 35872 89
imp 1626 35873
imp 35874 89
= 8553 1645
imp 35876 89
all 35877
imp 35878 89
imp 35879 89
imp 1643 35880
imp 35881 89
= 8553 1662
imp 35883 89
all 35884
imp 35885 89
imp 35886 89
imp 1660 35887
imp 35888 89
imp 35889 89
imp 35882 35890
imp 35891 89
imp 35892 89
imp 35875 35893
imp 35894 89
= 8553 1680
imp 35896 89
all 35897
imp 35898 89
imp 35899 89
imp 1679 35900
imp 35901 89
= 8553 1692
imp 35903 89
all 35904
imp 35905 89
imp 35906 89
imp 1691 35907
imp 35908 89
= 8553 1704
imp 35910 89
all 35911
imp 35912 89
imp 35913 89
imp 1703 35914
imp 35915 89
imp 35916 89
imp 35909 35917
imp 35918 89
imp 35919 89
imp 35902 35920
imp 35921 89
imp 35922 1726
imp 35895 35923
all 35924
all 35925
all 35926
all 35927
all 35928
all 35929
all 35930
spec 1736 739 4882
spec 35931 690 35932
spec 35868 519 35933
spec 35767 17 35934
spec 35662 5 35935
spec 35555 1 35936
spec 35445 512 35937
spec 35348 364 35938
spec 35244 127 35939
mp 34908 35940 4882
mp 35166 35941 4882
mp 34917 35124 35942
intro 35943
subst 1932 112 519 4882 4882
mp 34908 35944 35945
mp 2517 4882 35946
intro 35947
mp 33464 34894 35948
intro 35949
dne 35950
intro 35951
intro 35952
gen 35953
gen 35954
gen 35955
gen 35956
intro 35957
intro 35958
intro 35959
intro 35960
gen 35961
gen 35962
gen 35963
gen 35964
gen 35965
gen 35966
gen 35967
gen 35968
mp 3335 33462 35969
intro 35970
imp 2777 89
spec 24690 364 24691
mp 35972 35973 4882
imp 5374 15783
= 562 1913
imp 35976 89
all 35977
imp 35978 89
+ 1918 127
= 1216 35980
imp 35981 89
all 35982
imp 35983 89
imp 35984 89
imp 35979 35985
imp 35986 89
imp 35987 89
imp 2045 35988
imp 35989 89
imp 35990 89
imp 2033 35991
imp 35992 89
imp 35993 89
imp 16022 35994
imp 35995 89
imp 35996 89
all 35997
imp 35998 89
imp 5374 35999
imp 5440 36000
all 36001
= 4099 2080
imp 36003 89
all 36004
imp 36005 89
+ 2086 690
= 2085 36007
imp 36008 89
all 36009
imp 36010 89
imp 36011 89
imp 36006 36012
imp 36013 89
imp 36014 2128
imp 36015 89
imp 36016 89
imp 33154 36017
imp 36018 89
imp 36019 89
all 36020
imp 36021 89
= 1619 2111
imp 36023 89
all 36024
imp 36025 89
+ 2116 512
= 2085 36027
imp 36028 89
all 36029
imp 36030 89
imp 36031 89
imp 36026 36032
imp 36033 89
imp 36034 89
imp 2160 36035
imp 36036 89
imp 36037 89
imp 2148 36038
imp 36039 89
imp 36040 89
imp 33154 36041
imp 36042 89
imp 36043 89
all 36044
imp 36045 89
imp 36046 89
imp 36022 36047
imp 36048 89
imp 36049 89
all 36050
imp 36051 89
imp 5440 36052
imp 33150 36053
all 36054
all 36055
imp 36056 89
imp 36002 36057
imp 36058 89
imp 36059 89
imp 35975 36060
imp 36061 89
imp 5820 15784
imp 2365 2663
imp 36064 89
imp 36065 89
imp 2350 36066
imp 36067 89
imp 36068 89
imp 423 36069
imp 36070 89
imp 36071 89
all 36072
imp 36073 89
imp 5820 36074
imp 5881 36075
all 36076
= 4484 2397
imp 36078 89
all 36079
imp 36080 89
+ 2403 739
= 2402 36082
imp 36083 89
all 36084
imp 36085 89
imp 36086 89
imp 36081 36087
imp 36088 89
imp 36089 2445
imp 36090 89
imp 36091 89
imp 1749 36092
imp 36093 89
imp 36094 89
all 36095
imp 36096 89
= 2078 2428
imp 36098 89
all 36099
imp 36100 89
+ 2433 519
= 2402 36102
imp 36103 89
all 36104
imp 36105 89
imp 36106 89
imp 36101 36107
imp 36108 89
imp 36109 89
imp 2477 36110
imp 36111 89
imp 36112 89
imp 2465 36113
imp 36114 89
imp 36115 89
imp 1749 36116
imp 36117 89
imp 36118 89
all 36119
imp 36120 89
imp 36121 89
imp 36097 36122
imp 36123 89
imp 36124 89
all 36125
imp 36126 89
imp 5881 36127
imp 33262 36128
all 36129
all 36130
imp 36131 89
imp 36077 36132
imp 36133 89
imp 36134 89
imp 36063 36135
imp 36136 89
= 562 2111
imp 36138 89
all 36139
imp 36140 89
+ 2116 127
= 2085 36142
imp 36143 89
all 36144
imp 36145 89
imp 36146 89
imp 36141 36147
imp 36148 89
imp 36149 89
imp 3414 36150
imp 36151 89
imp 36152 89
imp 3402 36153
imp 36154 89
imp 36155 89
imp 423 36156
imp 36157 89
imp 36158 89
all 36159
imp 36160 89
imp 5374 36161
imp 5440 36162
all 36163
imp 1749 33560
imp 36165 89
imp 36166 89
all 36167
imp 36168 89
= 1619 3473
imp 36170 89
all 36171
imp 36172 89
+ 3478 512
= 2880 36174
imp 36175 89
all 36176
imp 36177 89
imp 36178 89
imp 36173 36179
imp 36180 89
imp 36181 89
imp 3522 36182
imp 36183 89
imp 36184 89
imp 3510 36185
imp 36186 89
imp 36187 89
imp 1749 36188
imp 36189 89
imp 36190 89
all 36191
imp 36192 89
imp 36193 89
imp 36169 36194
imp 36195 89
imp 36196 89
all 36197
imp 36198 89
imp 5440 36199
imp 33150 36200
all 36201
all 36202
imp 36203 89
imp 36164 36204
imp 36205 89
imp 36206 89
imp 35975 36207
imp 36208 89
+ 12119 17
s 36210
* 36211 1154
s 36212
= 7 36213
imp 36214 89
all 36215
imp 36216 89
* 1 36213
+ 36218 5
= 1216 36219
imp 36220 89
all 36221
imp 36222 89
imp 36223 89
imp 36217 36224
imp 36225 89
imp 8695 36226
imp 1370 36227
all 36228
all 36229
= 169 12119
imp 36231 89
all 36232
imp 36233 89
+ 12234 17
s 36235
* 36236 1216
s 36237
= 7 36238
imp 36239 89
all 36240
imp 36241 89
* 1 36238
+ 36243 5
= 1453 36244
imp 36245 89
all 36246
imp 36247 89
imp 36248 89
imp 36242 36249
imp 36250 89
imp 9677 36251
imp 36234 36252
all 36253
all 36254
= 25 519
imp 36256 89
all 36257
imp 36258 89
imp 5820 5818
imp 15931 2871
imp 36261 89
imp 36262 89
all 36263
imp 36264 89
imp 5820 36265
imp 5881 36266
all 36267
imp 2021 33674
imp 36269 89
imp 36270 89
all 36271
imp 36272 89
imp 2021 2981
imp 36274 89
imp 36275 89
all 36276
imp 36277 89
imp 36278 89
imp 36273 36279
imp 36280 89
imp 36281 89
all 36282
imp 36283 89
imp 5881 36284
imp 33262 36285
all 36286
all 36287
imp 36288 89
imp 36268 36289
imp 36290 89
imp 36291 89
imp 36260 36292
imp 36293 89
+ 1154 127
= 7 36295
imp 36296 89
all 36297
imp 36298 89
imp 36299 2387
imp 36300 89
imp 36301 89
all 36302
imp 36303 89
imp 5820 36304
imp 5881 36305
all 36306
+ 1453 512
= 7 36308
imp 36309 89
all 36310
imp 36311 89
imp 36312 36092
imp 36313 89
imp 36314 89
all 36315
imp 36316 89
imp 36312 2496
imp 36318 89
imp 36319 89
all 36320
imp 36321 89
imp 36322 89
imp 36317 36323
imp 36324 89
imp 36325 89
all 36326
imp 36327 89
imp 5881 36328
imp 33262 36329
all 36330
all 36331
imp 36332 89
imp 36307 36333
imp 36334 89
imp 36335 89
imp 36260 36336
imp 36337 89
imp 36294 36338
imp 36259 36339
imp 36255 36340
+ 12350 17
s 36342
* 36343 1453
s 36344
= 7 36345
imp 36346 89
all 36347
imp 36348 89
* 1 36345
+ 36350 5
= 2085 36351
imp 36352 89
all 36353
imp 36354 89
imp 36355 89
imp 36349 36356
imp 36357 89
imp 13853 36358
imp 33472 36359
all 36360
all 36361
= 113 690
imp 36363 89
all 36364
imp 36365 89
imp 15787 2015
imp 1749 8299
imp 36368 89
imp 36369 89
all 36370
imp 36371 89
imp 2014 36372
imp 15815 36373
all 36374
= 519 6
= 4528 8309
imp 36377 89
all 36378
imp 36379 89
+ 8315 1154
= 8314 36381
imp 36382 89
all 36383
imp 36384 89
imp 36385 89
imp 36380 36386
imp 36387 89
imp 36388 8357
imp 36389 89
imp 36390 89
imp 16022 36391
imp 36392 89
imp 36393 89
all 36394
imp 36395 89
imp 16022 8408
imp 36397 89
imp 36398 89
all 36399
imp 36400 89
imp 36401 89
imp 36396 36402
imp 36403 89
imp 36404 89
all 36405
imp 36406 89
imp 2017 36407
imp 36376 36408
all 36409
all 36410
imp 36411 89
imp 36375 36412
imp 36413 89
imp 36414 89
imp 36367 36415
imp 36416 89
+ 1216 364
= 7 36418
imp 36419 89
all 36420
imp 36421 89
imp 36422 3433
imp 36423 89
imp 36424 89
all 36425
imp 36426 89
imp 2014 36427
imp 15815 36428
all 36429
+ 2085 519
= 7 36431
imp 36432 89
all 36433
imp 36434 89
= 4528 3443
imp 36436 89
all 36437
imp 36438 89
+ 3448 1154
= 2880 36440
imp 36441 89
all 36442
imp 36443 89
imp 36444 89
imp 36439 36445
imp 36446 89
imp 36447 3490
imp 36448 89
imp 36449 89
imp 36435 36450
imp 36451 89
imp 36452 89
all 36453
imp 36454 89
imp 36435 3541
imp 36456 89
imp 36457 89
all 36458
imp 36459 89
imp 36460 89
imp 36455 36461
imp 36462 89
imp 36463 89
all 36464
imp 36465 89
imp 2017 36466
imp 36376 36467
all 36468
all 36469
imp 36470 89
imp 36430 36471
imp 36472 89
imp 36473 89
imp 36367 36474
imp 36475 89
imp 36417 36476
imp 36366 36477
imp 36362 36478
all 36479
+ 33590 17
s 36481
* 36482 2085
s 36483
= 7 36484
imp 36485 89
all 36486
imp 36487 89
* 1 36484
+ 36489 5
= 2402 36490
imp 36491 89
all 36492
imp 36493 89
imp 36494 89
imp 36488 36495
imp 36496 89
imp 14286 36497
imp 33480 36498
all 36499
all 36500
= 128 739
imp 36502 89
all 36503
imp 36504 89
imp 36312 2871
imp 36506 89
imp 36507 89
all 36508
imp 36509 89
imp 2014 36510
imp 2017 36511
all 36512
+ 2402 690
= 7 36514
imp 36515 89
all 36516
imp 36517 89
imp 36518 2933
imp 36519 89
imp 36520 89
all 36521
imp 36522 89
imp 36518 2981
imp 36524 89
imp 36525 89
all 36526
imp 36527 89
imp 36528 89
imp 36523 36529
imp 36530 89
imp 36531 89
all 36532
imp 36533 89
imp 2017 36534
imp 2073 36535
all 36536
all 36537
imp 36538 89
imp 36513 36539
imp 36540 89
imp 36541 89
imp 2016 36542
imp 36543 89
imp 8668 36544
imp 36505 36545
imp 36501 36546
all 36547
all 36548
+ 33705 17
s 36550
* 36551 2402
s 36552
= 7 36553
imp 36554 89
all 36555
imp 36556 89
* 1 36553
+ 36558 5
= 2880 36559
imp 36560 89
all 36561
imp 36562 89
imp 36563 89
imp 36557 36564
imp 36565 89
imp 14313 36566
imp 33594 36567
all 36568
all 36569
= 128 1154
imp 36571 89
all 36572
imp 36573 89
+ 2085 512
= 7 36575
imp 36576 89
all 36577
imp 36578 89
imp 36579 8299
imp 36580 89
imp 36581 89
all 36582
imp 36583 89
imp 2014 36584
imp 2017 36585
all 36586
+ 2880 690
= 7 36588
imp 36589 89
all 36590
imp 36591 89
imp 36592 8360
imp 36593 89
imp 36594 89
all 36595
imp 36596 89
imp 36592 8408
imp 36598 89
imp 36599 89
all 36600
imp 36601 89
imp 36602 89
imp 36597 36603
imp 36604 89
imp 36605 89
all 36606
imp 36607 89
imp 2017 36608
imp 2073 36609
all 36610
all 36611
imp 36612 89
imp 36587 36613
imp 36614 89
imp 36615 89
imp 2016 36616
imp 36617 89
imp 8923 36618
imp 36574 36619
imp 36570 36620
all 36621
all 36622
all 36623
+ 33791 17
s 36625
* 36626 2880
s 36627
= 7 36628
imp 36629 89
all 36630
imp 36631 89
* 1 36628
+ 36633 5
= 2887 36634
imp 36635 89
all 36636
imp 36637 89
imp 36638 89
imp 36632 36639
imp 36640 89
imp 33810 36641
imp 1209 36642
all 36643
all 36644
+ 2402 512
= 7 36646
imp 36647 89
all 36648
imp 36649 89
imp 36650 8538
imp 36651 89
imp 36652 89
all 36653
imp 36654 89
imp 2014 36655
imp 2017 36656
all 36657
+ 2887 690
= 7 36659
imp 36660 89
all 36661
imp 36662 89
imp 36663 8599
imp 36664 89
imp 36665 89
all 36666
imp 36667 89
imp 36663 8647
imp 36669 89
imp 36670 89
all 36671
imp 36672 89
imp 36673 89
imp 36668 36674
imp 36675 89
imp 36676 89
all 36677
imp 36678 89
imp 2017 36679
imp 2073 36680
all 36681
all 36682
imp 36683 89
imp 36658 36684
imp 36685 89
imp 36686 89
imp 2016 36687
imp 36688 89
imp 14857 36689
imp 1745 36690
imp 36645 36691
all 36692
all 36693
all 36694
all 36695
* 1464 2887
s 36697
= 7 36698
imp 36699 89
all 36700
imp 36701 89
* 1 36698
+ 36703 5
= 8314 36704
imp 36705 89
all 36706
imp 36707 89
imp 36708 89
imp 36702 36709
imp 36710 89
imp 33839 36711
imp 1209 36712
all 36713
all 36714
imp 2522 8793
imp 36716 89
imp 36717 89
all 36718
imp 36719 89
imp 2014 36720
imp 2017 36721
all 36722
imp 2578 8854
imp 36724 89
imp 36725 89
all 36726
imp 36727 89
imp 2578 8902
imp 36729 89
imp 36730 89
all 36731
imp 36732 89
imp 36733 89
imp 36728 36734
imp 36735 89
imp 36736 89
all 36737
imp 36738 89
imp 2017 36739
imp 2073 36740
all 36741
all 36742
imp 36743 89
imp 36723 36744
imp 36745 89
imp 36746 89
imp 2016 36747
imp 36748 89
imp 15114 36749
imp 1745 36750
imp 36715 36751
all 36752
all 36753
all 36754
all 36755
all 36756
= 8553 1472
imp 36758 89
all 36759
imp 36760 89
imp 36761 89
imp 1470 36762
imp 36763 89
imp 33865 36764
imp 1209 36765
all 36766
all 36767
= 8553 2527
imp 36769 89
all 36770
imp 36771 89
imp 36772 89
imp 2526 36773
imp 36774 89
= 8553 2539
imp 36776 89
all 36777
imp 36778 89
imp 36779 89
imp 2538 36780
imp 36781 89
= 8553 2551
imp 36783 89
all 36784
imp 36785 89
imp 36786 89
imp 2550 36787
imp 36788 89
imp 36789 89
imp 36782 36790
imp 36791 89
imp 36792 89
imp 36775 36793
imp 36794 89
imp 36795 89
imp 2522 36796
imp 36797 89
imp 36798 89
all 36799
imp 36800 89
imp 2014 36801
imp 2017 36802
all 36803
= 9011 2583
imp 36805 89
all 36806
imp 36807 89
imp 36808 89
imp 2582 36809
imp 36810 89
= 9011 2595
imp 36812 89
all 36813
imp 36814 89
imp 36815 89
imp 2594 36816
imp 36817 89
= 9011 2607
imp 36819 89
all 36820
imp 36821 89
imp 36822 89
imp 2606 36823
imp 36824 89
imp 36825 89
imp 36818 36826
imp 36827 89
imp 36828 89
imp 36811 36829
imp 36830 89
imp 36831 89
imp 2578 36832
imp 36833 89
imp 36834 89
all 36835
imp 36836 89
= 9011 2631
imp 36838 89
all 36839
imp 36840 89
imp 36841 89
imp 2630 36842
imp 36843 89
= 9011 2643
imp 36845 89
all 36846
imp 36847 89
imp 36848 89
imp 2642 36849
imp 36850 89
= 9011 2655
imp 36852 89
all 36853
imp 36854 89
imp 36855 89
imp 2654 36856
imp 36857 89
imp 36858 89
imp 36851 36859
imp 36860 89
imp 36861 89
imp 36844 36862
imp 36863 89
imp 36864 89
imp 2578 36865
imp 36866 89
imp 36867 89
all 36868
imp 36869 89
imp 36870 89
imp 36837 36871
imp 36872 89
imp 36873 89
all 36874
imp 36875 89
imp 2017 36876
imp 2073 36877
all 36878
all 36879
imp 36880 89
imp 36804 36881
imp 36882 89
imp 36883 89
imp 2016 36884
imp 36885 89
imp 15480 36886
imp 1745 36887
imp 36768 36888
all 36889
all 36890
all 36891
all 36892
all 36893
all 36894
imp 34017 1479
imp 1209 36896
all 36897
all 36898
imp 34193 2690
imp 1745 36900
imp 36899 36901
all 36902
all 36903
all 36904
all 36905
all 36906
all 36907
all 36908
= 15365 1455
imp 36910 89
all 36911
imp 36912 89
imp 36913 89
imp 1452 36914
imp 36915 89
imp 36916 1479
imp 1209 36917
all 36918
all 36919
= 15365 2343
imp 36921 89
all 36922
imp 36923 89
imp 36924 89
imp 2341 36925
imp 36926 89
= 15365 2358
imp 36928 89
all 36929
imp 36930 89
imp 36931 89
imp 2356 36932
imp 36933 89
= 15365 2373
imp 36935 89
all 36936
imp 36937 89
imp 36938 89
imp 2371 36939
imp 36940 89
imp 36941 89
imp 36934 36942
imp 36943 89
imp 36944 89
imp 36927 36945
imp 36946 89
imp 36947 89
imp 2021 36948
imp 36949 89
imp 36950 89
all 36951
imp 36952 89
imp 2014 36953
imp 2017 36954
all 36955
= 34250 2404
imp 36957 89
all 36958
imp 36959 89
imp 36960 89
imp 2401 36961
imp 36962 89
= 34250 2419
imp 36964 89
all 36965
imp 36966 89
imp 36967 89
imp 2417 36968
imp 36969 89
= 34250 2434
imp 36971 89
all 36972
imp 36973 89
imp 36974 89
imp 2432 36975
imp 36976 89
imp 36977 89
imp 36970 36978
imp 36979 89
imp 36980 89
imp 36963 36981
imp 36982 89
imp 36983 89
imp 2077 36984
imp 36985 89
imp 36986 89
all 36987
imp 36988 89
= 34250 2458
imp 36990 89
all 36991
imp 36992 89
imp 36993 89
imp 2457 36994
imp 36995 89
= 34250 2470
imp 36997 89
all 36998
imp 36999 89
imp 37000 89
imp 2469 37001
imp 37002 89
= 34250 2482
imp 37004 89
all 37005
imp 37006 89
imp 37007 89
imp 2481 37008
imp 37009 89
imp 37010 89
imp 37003 37011
imp 37012 89
imp 37013 89
imp 36996 37014
imp 37015 89
imp 37016 89
imp 2077 37017
imp 37018 89
imp 37019 89
all 37020
imp 37021 89
imp 37022 89
imp 36989 37023
imp 37024 89
imp 37025 89
all 37026
imp 37027 89
imp 2017 37028
imp 2073 37029
all 37030
all 37031
imp 37032 89
imp 36956 37033
imp 37034 89
imp 37035 89
imp 2016 37036
imp 37037 89
imp 37038 2690
imp 1745 37039
imp 36920 37040
all 37041
all 37042
all 37043
all 37044
all 37045
all 37046
all 37047
all 37048
spec 2702 1154 4882
spec 37049 739 37050
spec 36909 690 37051
spec 36895 519 37052
spec 36757 512 37053
spec 36696 364 37054
spec 36624 1 37055
spec 36549 112 37056
spec 36480 17 37057
spec 36341 5 37058
mp 36230 37059 4882
spec 24433 364 24435
mp 102 37061 24437
mp 2021 37062 4882
mp 22544 37060 37063
* 15869 1216
s 37065
= 1374 37066
imp 37067 89
all 37068
imp 37069 89
* 1 37066
+ 37071 364
= 1453 37072
imp 37073 89
all 37074
imp 37075 89
imp 37076 89
imp 37070 37077
imp 37078 89
* 15886 1216
s 37080
= 562 37081
imp 37082 89
all 37083
imp 37084 89
* 1 37081
+ 37086 127
= 1453 37087
imp 37088 89
all 37089
imp 37090 89
imp 37091 89
imp 37085 37092
imp 37093 89
* 15903 1216
s 37095
= 7 37096
imp 37097 89
all 37098
imp 37099 89
* 1 37096
+ 37101 5
= 1453 37102
imp 37103 89
all 37104
imp 37105 89
imp 37106 89
imp 37100 37107
imp 37108 89
imp 37109 89
imp 37094 37110
imp 37111 89
imp 37112 89
imp 37079 37113
imp 37114 89
imp 37115 36294
imp 919 37116
* 9192 1453
s 37118
= 1619 37119
imp 37120 89
all 37121
imp 37122 89
* 1 37119
+ 37124 512
= 2085 37125
imp 37126 89
all 37127
imp 37128 89
imp 37129 89
imp 37123 37130
imp 37131 89
* 9209 1453
s 37133
= 169 37134
imp 37135 89
all 37136
imp 37137 89
* 1 37134
+ 37139 17
= 2085 37140
imp 37141 89
all 37142
imp 37143 89
imp 37144 89
imp 37138 37145
imp 37146 89
* 9226 1453
s 37148
= 7 37149
imp 37150 89
all 37151
imp 37152 89
* 1 37149
+ 37154 5
= 2085 37155
imp 37156 89
all 37157
imp 37158 89
imp 37159 89
imp 37153 37160
imp 37161 89
imp 37162 89
imp 37147 37163
imp 37164 89
imp 37165 89
imp 37132 37166
imp 37167 89
imp 37168 36417
imp 31059 37169
all 37170
= 562 1154
imp 37172 89
all 37173
imp 37174 89
imp 37175 8924
all 37176
all 37177
all 37178
spec 37179 1 4882
spec 17582 112 37180
spec 37171 17 37181
spec 37117 5 37182
mp 2021 37183 4882
* 1204 24012
s 37185
* 37186 690
s 37187
= 562 37188
imp 37189 89
all 37190
imp 37191 89
* 1 37188
+ 37193 127
= 739 37194
imp 37195 89
all 37196
imp 37197 89
imp 37198 89
imp 37192 37199
imp 37200 89
+ 37185 51
s 37202
* 37203 690
s 37204
= 665 37205
imp 37206 89
all 37207
imp 37208 89
* 1 37205
+ 37210 112
= 739 37211
imp 37212 89
all 37213
imp 37214 89
imp 37215 89
imp 37209 37216
imp 37217 89
+ 37185 792
s 37219
* 37220 690
s 37221
= 169 37222
imp 37223 89
all 37224
imp 37225 89
* 1 37222
+ 37227 17
= 739 37228
imp 37229 89
all 37230
imp 37231 89
imp 37232 89
imp 37226 37233
imp 37234 89
imp 37235 89
imp 37218 37236
imp 37237 89
imp 37238 89
imp 37201 37239
imp 37240 89
* 1204 12860
s 37242
* 37243 739
s 37244
= 1374 37245
imp 37246 89
all 37247
imp 37248 89
* 1 37245
+ 37250 364
= 1154 37251
imp 37252 89
all 37253
imp 37254 89
imp 37255 89
imp 37249 37256
imp 37257 89
+ 37242 51
s 37259
* 37260 739
s 37261
= 562 37262
imp 37263 89
all 37264
imp 37265 89
* 1 37262
+ 37267 127
= 1154 37268
imp 37269 89
all 37270
imp 37271 89
imp 37272 89
imp 37266 37273
imp 37274 89
+ 37242 792
s 37276
* 37277 739
s 37278
= 7 37279
imp 37280 89
all 37281
imp 37282 89
* 1 37279
+ 37284 5
= 1154 37285
imp 37286 89
all 37287
imp 37288 89
imp 37289 89
imp 37283 37290
imp 37291 89
imp 37292 89
imp 37275 37293
imp 37294 89
imp 37295 89
imp 37258 37296
imp 37297 89
imp 37298 37115
imp 919 37299
imp 36255 37300
+ 739 112
* 1204 37302
s 37303
* 37304 1154
s 37305
= 1619 37306
imp 37307 89
all 37308
imp 37309 89
* 1 37306
+ 37311 512
= 1216 37312
imp 37313 89
all 37314
imp 37315 89
imp 37316 89
imp 37310 37317
imp 37318 89
+ 37303 51
s 37320
* 37321 1154
s 37322
= 169 37323
imp 37324 89
all 37325
imp 37326 89
* 1 37323
+ 37328 17
= 1216 37329
imp 37330 89
all 37331
imp 37332 89
imp 37333 89
imp 37327 37334
imp 37335 89
+ 37303 792
s 37337
* 37338 1154
s 37339
= 7 37340
imp 37341 89
all 37342
imp 37343 89
* 1 37340
+ 37345 5
= 1216 37346
imp 37347 89
all 37348
imp 37349 89
imp 37350 89
imp 37344 37351
imp 37352 89
imp 37353 89
imp 37336 37354
imp 37355 89
imp 37356 89
imp 37319 37357
imp 37358 89
imp 37359 37168
imp 31059 37360
imp 36362 37361
all 37362
* 1204 36295
s 37364
* 37365 1216
s 37366
= 665 37367
imp 37368 89
all 37369
imp 37370 89
* 1 37367
+ 37372 112
= 1453 37373
imp 37374 89
all 37375
imp 37376 89
imp 37377 89
imp 37371 37378
imp 37379 89
+ 37364 51
s 37381
* 37382 1216
s 37383
= 169 37384
imp 37385 89
all 37386
imp 37387 89
* 1 37384
+ 37389 17
= 1453 37390
imp 37391 89
all 37392
imp 37393 89
imp 37394 89
imp 37388 37395
imp 37396 89
+ 37364 792
s 37398
* 37399 1216
s 37400
= 7 37401
imp 37402 89
all 37403
imp 37404 89
* 1 37401
+ 37406 5
= 1453 37407
imp 37408 89
all 37409
imp 37410 89
imp 37411 89
imp 37405 37412
imp 37413 89
imp 37414 89
imp 37397 37415
imp 37416 89
imp 37417 89
imp 37380 37418
imp 37419 89
imp 37420 8495
imp 3339 37421
imp 36501 37422
all 37423
all 37424
+ 1216 127
* 1204 37426
s 37427
* 37428 1453
s 37429
= 665 37430
imp 37431 89
all 37432
imp 37433 89
* 1 37430
+ 37435 112
= 2085 37436
imp 37437 89
all 37438
imp 37439 89
imp 37440 89
imp 37434 37441
imp 37442 89
+ 37427 51
s 37444
* 37445 1453
s 37446
= 169 37447
imp 37448 89
all 37449
imp 37450 89
* 1 37447
+ 37452 17
= 2085 37453
imp 37454 89
all 37455
imp 37456 89
imp 37457 89
imp 37451 37458
imp 37459 89
+ 37427 792
s 37461
* 37462 1453
s 37463
= 7 37464
imp 37465 89
all 37466
imp 37467 89
* 1 37464
+ 37469 5
= 2085 37470
imp 37471 89
all 37472
imp 37473 89
imp 37474 89
imp 37468 37475
imp 37476 89
imp 37477 89
imp 37460 37478
imp 37479 89
imp 37480 89
imp 37443 37481
imp 37482 89
imp 37483 8750
imp 37175 37484
imp 36570 37485
all 37486
all 37487
all 37488
+ 1453 127
* 1204 37490
s 37491
* 37492 2085
s 37493
= 665 37494
imp 37495 89
all 37496
imp 37497 89
* 1 37494
+ 37499 112
= 2402 37500
imp 37501 89
all 37502
imp 37503 89
imp 37504 89
imp 37498 37505
imp 37506 89
+ 37491 51
s 37508
* 37509 2085
s 37510
= 169 37511
imp 37512 89
all 37513
imp 37514 89
* 1 37511
+ 37516 17
= 2402 37517
imp 37518 89
all 37519
imp 37520 89
imp 37521 89
imp 37515 37522
imp 37523 89
+ 37491 792
s 37525
* 37526 2085
s 37527
= 7 37528
imp 37529 89
all 37530
imp 37531 89
* 1 37528
+ 37533 5
= 2402 37534
imp 37535 89
all 37536
imp 37537 89
imp 37538 89
imp 37532 37539
imp 37540 89
imp 37541 89
imp 37524 37542
imp 37543 89
imp 37544 89
imp 37507 37545
imp 37546 89
imp 37547 14685
imp 1233 37548
imp 36645 37549
all 37550
all 37551
all 37552
all 37553
* 1537 2402
s 37555
= 665 37556
imp 37557 89
all 37558
imp 37559 89
* 1 37556
+ 37561 112
= 2880 37562
imp 37563 89
all 37564
imp 37565 89
imp 37566 89
imp 37560 37567
imp 37568 89
* 1554 2402
s 37570
= 169 37571
imp 37572 89
all 37573
imp 37574 89
* 1 37571
+ 37576 17
= 2880 37577
imp 37578 89
all 37579
imp 37580 89
imp 37581 89
imp 37575 37582
imp 37583 89
* 1571 2402
s 37585
= 7 37586
imp 37587 89
all 37588
imp 37589 89
* 1 37586
+ 37591 5
= 2880 37592
imp 37593 89
all 37594
imp 37595 89
imp 37596 89
imp 37590 37597
imp 37598 89
imp 37599 89
imp 37584 37600
imp 37601 89
imp 37602 89
imp 37569 37603
imp 37604 89
imp 37605 14941
imp 1233 37606
imp 36715 37607
all 37608
all 37609
all 37610
all 37611
all 37612
= 2887 1545
imp 37614 89
all 37615
imp 37616 89
imp 37617 89
imp 1543 37618
imp 37619 89
= 2887 1562
imp 37621 89
all 37622
imp 37623 89
imp 37624 89
imp 1560 37625
imp 37626 89
= 2887 1579
imp 37628 89
all 37629
imp 37630 89
imp 37631 89
imp 1577 37632
imp 37633 89
imp 37634 89
imp 37627 37635
imp 37636 89
imp 37637 89
imp 37620 37638
imp 37639 89
imp 37640 15307
imp 1233 37641
imp 36768 37642
all 37643
all 37644
all 37645
all 37646
all 37647
all 37648
imp 1592 34819
imp 1233 37650
imp 36899 37651
all 37652
all 37653
all 37654
all 37655
all 37656
all 37657
all 37658
= 9011 1491
imp 37660 89
all 37661
imp 37662 89
imp 37663 89
imp 1489 37664
imp 37665 89
= 9011 1506
imp 37667 89
all 37668
imp 37669 89
imp 37670 89
imp 1504 37671
imp 37672 89
= 9011 1521
imp 37674 89
all 37675
imp 37676 89
imp 37677 89
imp 1519 37678
imp 37679 89
imp 37680 89
imp 37673 37681
imp 37682 89
imp 37683 89
imp 37666 37684
imp 37685 89
imp 1592 37686
imp 1233 37687
imp 36920 37688
all 37689
all 37690
all 37691
all 37692
all 37693
all 37694
all 37695
all 37696
spec 1617 1154 4882
spec 37697 739 37698
spec 37659 690 37699
spec 37649 519 37700
spec 37613 512 37701
spec 37554 364 37702
spec 37489 1 37703
spec 37425 112 37704
spec 37363 17 37705
spec 37301 5 37706
mp 36230 37707 4882
mp 2021 37708 4882
= 1374 1753
imp 37710 89
all 37711
imp 37712 89
+ 1758 364
= 1154 37714
imp 37715 89
all 37716
imp 37717 89
imp 37718 89
imp 37713 37719
imp 37720 89
= 562 1770
imp 37722 89
all 37723
imp 37724 89
+ 1775 127
= 1154 37726
imp 37727 89
all 37728
imp 37729 89
imp 37730 89
imp 37725 37731
imp 37732 89
imp 37733 2559
imp 37734 89
imp 37735 89
imp 37721 37736
imp 37737 89
= 1 24012
refl 4478
law 37740
subst 37739 4478 127 4882 37741
subst 37738 127 4478 37742 4882
mp 37241 37709 37743
mp 1932 37184 37744
mp 36209 37064 37745
subst 36137 4478 127 4882 37746
intro 37747
+ 5 519
s 37749
+ 37750 1
+ 512 519
= 37751 37752
imp 37753 89
all 37754
imp 37755 89
s 18
+ 37757 1
= 37758 24012
imp 37759 89
all 37760
imp 37761 89
imp 37762 919
spec 790 1 4882
spec 789 364 37764
spec 37763 512 37765
+ 17 690
s 37767
+ 37768 1
= 37769 5
imp 37770 89
all 37771
imp 37772 89
+ 364 512
spec 22150 364 22151
= 7 24089
imp 37776 89
all 37777
imp 37778 89
+ 1 512
= 364 1
spec 22150 1 22151
subst 37781 4478 37780 37782 37742
subst 37779 127 37780 37783 4882
subst 37773 3015 37774 37775 37784
mp 37756 37766 37785
mp 2021 37748 37786
mp 36062 4882 37787
intro 37788
gen 37789
mp 4784 35974 37790
intro 37791
dne 37792
mp 3104 4882 37793
intro 37794
imp 9677 1163
imp 1370 37796
all 37797
all 37798
imp 13853 1225
imp 36234 37800
all 37801
all 37802
= 4786 519
imp 37804 89
all 37805
imp 37806 89
imp 16022 2064
imp 37808 89
imp 37809 89
all 37810
imp 37811 89
imp 5374 37812
imp 5440 37813
all 37814
imp 33154 2179
imp 37816 89
imp 37817 89
all 37818
imp 37819 89
imp 37820 89
imp 36022 37821
imp 37822 89
imp 37823 89
all 37824
imp 37825 89
imp 5440 37826
imp 33150 37827
all 37828
all 37829
imp 37830 89
imp 37815 37831
imp 37832 89
imp 37833 89
imp 33141 37834
imp 37835 89
imp 33537 37836
imp 37807 37837
imp 37803 37838
imp 14286 1462
imp 33472 37840
all 37841
all 37842
= 4478 690
imp 37844 89
all 37845
imp 37846 89
imp 2077 2387
imp 37848 89
imp 37849 89
all 37850
imp 37851 89
imp 2014 37852
imp 5881 37853
all 37854
imp 33266 36092
imp 37856 89
imp 37857 89
all 37858
imp 37859 89
imp 33266 2496
imp 37861 89
imp 37862 89
all 37863
imp 37864 89
imp 37865 89
imp 37860 37866
imp 37867 89
imp 37868 89
all 37869
imp 37870 89
imp 2017 37871
imp 33262 37872
all 37873
all 37874
imp 37875 89
imp 37855 37876
imp 37877 89
imp 37878 89
imp 33253 37879
imp 37880 89
imp 33651 37881
imp 37847 37882
imp 37843 37883
all 37884
imp 14313 8695
imp 33480 37886
all 37887
all 37888
= 4473 739
imp 37890 89
all 37891
imp 37892 89
imp 33154 3433
imp 37894 89
imp 37895 89
all 37896
imp 37897 89
imp 2014 37898
imp 2017 37899
all 37900
imp 33377 3493
imp 37902 89
imp 37903 89
all 37904
imp 37905 89
imp 33377 3541
imp 37907 89
imp 37908 89
all 37909
imp 37910 89
imp 37911 89
imp 37906 37912
imp 37913 89
imp 37914 89
all 37915
imp 37916 89
imp 2017 37917
imp 2073 37918
all 37919
all 37920
imp 37921 89
imp 37901 37922
imp 37923 89
imp 37924 89
imp 2016 37925
imp 37926 89
imp 33751 37927
imp 37893 37928
imp 37889 37929
all 37930
all 37931
imp 33810 9677
imp 33594 37933
all 37934
all 37935
imp 14857 3002
imp 36574 37937
imp 37936 37938
all 37939
all 37940
all 37941
imp 33839 13853
imp 1209 37943
all 37944
all 37945
imp 15114 8429
imp 1745 37947
imp 37946 37948
all 37949
all 37950
all 37951
all 37952
= 2887 741
imp 37954 89
all 37955
imp 37956 89
imp 37957 89
imp 738 37958
imp 37959 89
imp 33865 37960
imp 1209 37961
all 37962
all 37963
= 2887 2205
imp 37965 89
all 37966
imp 37967 89
imp 37968 89
imp 2204 37969
imp 37970 89
= 2887 2217
imp 37972 89
all 37973
imp 37974 89
imp 37975 89
imp 2216 37976
imp 37977 89
= 2887 2229
imp 37979 89
all 37980
imp 37981 89
imp 37982 89
imp 2228 37983
imp 37984 89
imp 37985 89
imp 37978 37986
imp 37987 89
imp 37988 89
imp 37971 37989
imp 37990 89
imp 37991 89
imp 2021 37992
imp 37993 89
imp 37994 89
all 37995
imp 37996 89
imp 2014 37997
imp 2017 37998
all 37999
= 8553 2256
imp 38001 89
all 38002
imp 38003 89
imp 38004 89
imp 2255 38005
imp 38006 89
= 8553 1904
imp 38008 89
all 38009
imp 38010 89
imp 38011 89
imp 1902 38012
imp 38013 89
= 8553 1919
imp 38015 89
all 38016
imp 38017 89
imp 38018 89
imp 1917 38019
imp 38020 89
imp 38021 89
imp 38014 38022
imp 38023 89
imp 38024 89
imp 38007 38025
imp 38026 89
imp 38027 89
imp 2077 38028
imp 38029 89
imp 38030 89
all 38031
imp 38032 89
= 8553 1889
imp 38034 89
all 38035
imp 38036 89
imp 38037 89
imp 1887 38038
imp 38039 89
= 8553 2276
imp 38041 89
all 38042
imp 38043 89
imp 38044 89
imp 2275 38045
imp 38046 89
= 8553 2288
imp 38048 89
all 38049
imp 38050 89
imp 38051 89
imp 2287 38052
imp 38053 89
imp 38054 89
imp 38047 38055
imp 38056 89
imp 38057 89
imp 38040 38058
imp 38059 89
imp 38060 89
imp 2077 38061
imp 38062 89
imp 38063 89
all 38064
imp 38065 89
imp 38066 89
imp 38033 38067
imp 38068 89
imp 38069 89
all 38070
imp 38071 89
imp 2017 38072
imp 2073 38073
all 38074
all 38075
imp 38076 89
imp 38000 38077
imp 38078 89
imp 38079 89
imp 2016 38080
imp 38081 89
imp 15480 38082
imp 1745 38083
imp 37964 38084
all 38085
all 38086
all 38087
all 38088
all 38089
spec 34202 519 34344
spec 38090 512 38091
spec 37953 364 38092
spec 37942 112 38093
spec 37932 17 38094
spec 37885 5 38095
spec 37839 1 38096
mp 37799 38097 4882
spec 34362 364 34363
mp 34356 38099 34365
mp 2777 38100 4882
mp 22502 38098 38101
= 1374 519
imp 38103 89
all 38104
imp 38105 89
imp 38106 34424
= 1619 690
imp 38108 89
all 38109
imp 38110 89
imp 38111 34481
all 38112
= 2078 739
imp 38114 89
all 38115
imp 38116 89
imp 38117 34539
all 38118
all 38119
imp 37175 14858
all 38121
all 38122
all 38123
spec 38124 112 4882
spec 38120 17 38125
spec 38113 5 38126
spec 38107 1 38127
mp 2777 38128 4882
* 9397 690
s 38130
= 562 38131
imp 38132 89
all 38133
imp 38134 89
* 1 38131
+ 38136 127
= 739 38137
imp 38138 89
all 38139
imp 38140 89
imp 38141 89
imp 38135 38142
imp 38143 89
* 9414 690
s 38145
= 665 38146
imp 38147 89
all 38148
imp 38149 89
* 1 38146
+ 38151 112
= 739 38152
imp 38153 89
all 38154
imp 38155 89
imp 38156 89
imp 38150 38157
imp 38158 89
* 9431 690
s 38160
= 7 38161
imp 38162 89
all 38163
imp 38164 89
* 1 38161
+ 38166 5
= 739 38167
imp 38168 89
all 38169
imp 38170 89
imp 38171 89
imp 38165 38172
imp 38173 89
imp 38174 89
imp 38159 38175
imp 38176 89
imp 38177 89
imp 38144 38178
imp 38179 89
imp 38180 34423
imp 38106 38181
imp 37803 38182
* 1376 739
s 38184
= 1374 38185
imp 38186 89
all 38187
imp 38188 89
* 1 38185
+ 38190 364
= 1154 38191
imp 38192 89
all 38193
imp 38194 89
imp 38195 89
imp 38189 38196
imp 38197 89
* 1393 739
s 38199
= 169 38200
imp 38201 89
all 38202
imp 38203 89
* 1 38200
+ 38205 17
= 1154 38206
imp 38207 89
all 38208
imp 38209 89
imp 38210 89
imp 38204 38211
imp 38212 89
* 1410 739
s 38214
= 7 38215
imp 38216 89
all 38217
imp 38218 89
* 1 38215
+ 38220 5
= 1154 38221
imp 38222 89
all 38223
imp 38224 89
imp 38225 89
imp 38219 38226
imp 38227 89
imp 38228 89
imp 38213 38229
imp 38230 89
imp 38231 89
imp 38198 38232
imp 38233 89
imp 38234 34480
imp 38111 38235
imp 37843 38236
all 38237
* 1620 1154
s 38239
= 665 38240
imp 38241 89
all 38242
imp 38243 89
* 1 38240
+ 38245 112
= 1216 38246
imp 38247 89
all 38248
imp 38249 89
imp 38250 89
imp 38244 38251
imp 38252 89
* 1637 1154
s 38254
= 169 38255
imp 38256 89
all 38257
imp 38258 89
* 1 38255
+ 38260 17
= 1216 38261
imp 38262 89
all 38263
imp 38264 89
imp 38265 89
imp 38259 38266
imp 38267 89
* 1654 1154
s 38269
= 7 38270
imp 38271 89
all 38272
imp 38273 89
* 1 38270
+ 38275 5
= 1216 38276
imp 38277 89
all 38278
imp 38279 89
imp 38280 89
imp 38274 38281
imp 38282 89
imp 38283 89
imp 38268 38284
imp 38285 89
imp 38286 89
imp 38253 38287
imp 38288 89
imp 38289 34538
imp 38117 38290
imp 37889 38291
all 38292
all 38293
imp 2828 14685
imp 37175 38295
imp 37936 38296
all 38297
all 38298
all 38299
imp 8256 14941
imp 1233 38301
imp 37946 38302
all 38303
all 38304
all 38305
all 38306
= 2402 1298
imp 38308 89
all 38309
imp 38310 89
imp 38311 89
imp 1296 38312
imp 38313 89
= 2402 1313
imp 38315 89
all 38316
imp 38317 89
imp 38318 89
imp 1311 38319
imp 38320 89
= 2402 1328
imp 38322 89
all 38323
imp 38324 89
imp 38325 89
imp 1326 38326
imp 38327 89
imp 38328 89
imp 38321 38329
imp 38330 89
imp 38331 89
imp 38314 38332
imp 38333 89
imp 38334 15307
imp 1233 38335
imp 37964 38336
all 38337
all 38338
all 38339
all 38340
all 38341
spec 34828 519 34867
spec 38342 512 38343
spec 38307 364 38344
spec 38300 112 38345
spec 38294 17 38346
spec 38238 5 38347
spec 38183 1 38348
mp 37799 38349 4882
mp 2777 38350 4882
mp 3070 38351 4882
mp 2828 38129 38352
mp 3002 38102 38353
mp 3104 4882 38354
intro 38355
mp 35972 37795 38356
intro 38357
dne 38358
intro 38359
intro 38360
gen 38361
gen 38362
gen 38363
gen 38364
intro 38365
intro 38366
intro 38367
intro 38368
gen 38369
gen 38370
gen 38371
gen 38372
gen 38373
gen 38374
gen 38375
gen 38376
mp 3122 35971 38377
intro 38378
imp 1462 1163
imp 1370 38380
all 38381
all 38382
imp 16022 2387
imp 38384 89
imp 38385 89
all 38386
imp 38387 89
imp 5374 38388
imp 5440 38389
all 38390
= 4099 2397
imp 38392 89
all 38393
imp 38394 89
+ 2403 690
= 2402 38396
imp 38397 89
all 38398
imp 38399 89
imp 38400 89
imp 38395 38401
imp 38402 89
imp 38403 2445
imp 38404 89
imp 38405 89
imp 33154 38406
imp 38407 89
imp 38408 89
all 38409
imp 38410 89
imp 33154 2496
imp 38412 89
imp 38413 89
all 38414
imp 38415 89
imp 38416 89
imp 38411 38417
imp 38418 89
imp 38419 89
all 38420
imp 38421 89
imp 5440 38422
imp 33150 38423
all 38424
all 38425
imp 38426 89
imp 38391 38427
imp 38428 89
imp 38429 89
imp 33141 38430
imp 38431 89
imp 16022 2565
imp 38433 89
imp 38434 89
all 38435
imp 38436 89
imp 5374 38437
imp 5440 38438
all 38439
= 4099 2337
imp 38441 89
all 38442
imp 38443 89
+ 2342 690
= 1453 38445
imp 38446 89
all 38447
imp 38448 89
imp 38449 89
imp 38444 38450
imp 38451 89
imp 38452 2618
imp 38453 89
imp 38454 89
imp 33154 38455
imp 38456 89
imp 38457 89
all 38458
imp 38459 89
imp 33154 2669
imp 38461 89
imp 38462 89
all 38463
imp 38464 89
imp 38465 89
imp 38460 38466
imp 38467 89
imp 38468 89
all 38469
imp 38470 89
imp 5440 38471
imp 33150 38472
all 38473
all 38474
imp 38475 89
imp 38440 38476
imp 38477 89
imp 38478 89
imp 33141 38479
imp 38480 89
imp 38432 38481
imp 4802 38482
imp 38383 38483
imp 8695 1225
imp 36234 38485
all 38486
all 38487
imp 2077 3433
imp 38489 89
imp 38490 89
all 38491
imp 38492 89
imp 2014 38493
imp 5881 38494
all 38495
= 4484 3443
imp 38497 89
all 38498
imp 38499 89
+ 3448 739
= 2880 38501
imp 38502 89
all 38503
imp 38504 89
imp 38505 89
imp 38500 38506
imp 38507 89
imp 38508 3490
imp 38509 89
imp 38510 89
imp 33266 38511
imp 38512 89
imp 38513 89
all 38514
imp 38515 89
imp 33266 3541
imp 38517 89
imp 38518 89
all 38519
imp 38520 89
imp 38521 89
imp 38516 38522
imp 38523 89
imp 38524 89
all 38525
imp 38526 89
imp 2017 38527
imp 33262 38528
all 38529
all 38530
imp 38531 89
imp 38496 38532
imp 38533 89
imp 38534 89
imp 33253 38535
imp 38536 89
imp 2077 2064
imp 38538 89
imp 38539 89
all 38540
imp 38541 89
imp 2014 38542
imp 5881 38543
all 38544
= 4484 2080
imp 38546 89
all 38547
imp 38548 89
+ 2086 739
= 2085 38550
imp 38551 89
all 38552
imp 38553 89
imp 38554 89
imp 38549 38555
imp 38556 89
imp 38557 2128
imp 38558 89
imp 38559 89
imp 33266 38560
imp 38561 89
imp 38562 89
all 38563
imp 38564 89
imp 33266 2179
imp 38566 89
imp 38567 89
all 38568
imp 38569 89
imp 38570 89
imp 38565 38571
imp 38572 89
imp 38573 89
all 38574
imp 38575 89
imp 2017 38576
imp 33262 38577
all 38578
all 38579
imp 38580 89
imp 38545 38581
imp 38582 89
imp 38583 89
imp 33253 38584
imp 38585 89
imp 38537 38586
imp 24323 38587
imp 38488 38588
all 38589
imp 33154 2871
imp 38591 89
imp 38592 89
all 38593
imp 38594 89
imp 2014 38595
imp 2017 38596
all 38597
imp 33377 2933
imp 38599 89
imp 38600 89
all 38601
imp 38602 89
imp 33377 2981
imp 38604 89
imp 38605 89
all 38606
imp 38607 89
imp 38608 89
imp 38603 38609
imp 38610 89
imp 38611 89
all 38612
imp 38613 89
imp 2017 38614
imp 2073 38615
all 38616
all 38617
imp 38618 89
imp 38598 38619
imp 38620 89
imp 38621 89
imp 2016 38622
imp 38623 89
imp 33154 2387
imp 38625 89
imp 38626 89
all 38627
imp 38628 89
imp 2014 38629
imp 2017 38630
all 38631
imp 33377 2448
imp 38633 89
imp 38634 89
all 38635
imp 38636 89
imp 33377 2496
imp 38638 89
imp 38639 89
all 38640
imp 38641 89
imp 38642 89
imp 38637 38643
imp 38644 89
imp 38645 89
all 38646
imp 38647 89
imp 2017 38648
imp 2073 38649
all 38650
all 38651
imp 38652 89
imp 38632 38653
imp 38654 89
imp 38655 89
imp 2016 38656
imp 38657 89
imp 38624 38658
imp 24350 38659
imp 33476 38660
all 38661
all 38662
imp 8429 3562
imp 36505 38664
imp 33484 38665
all 38666
all 38667
all 38668
imp 1209 33595
all 38670
all 38671
imp 8668 3002
imp 1745 38673
imp 38672 38674
all 38675
all 38676
all 38677
all 38678
= 2880 741
imp 38680 89
all 38681
imp 38682 89
imp 38683 89
imp 738 38684
imp 38685 89
imp 14313 38686
imp 1209 38687
all 38688
all 38689
imp 8923 33017
imp 1745 38691
imp 38690 38692
all 38693
all 38694
all 38695
all 38696
all 38697
imp 33810 748
imp 1209 38699
all 38700
all 38701
imp 14857 2323
imp 1745 38703
imp 38702 38704
all 38705
all 38706
all 38707
all 38708
all 38709
all 38710
= 8808 1218
imp 38712 89
all 38713
imp 38714 89
imp 38715 89
imp 1215 38716
imp 38717 89
imp 38718 748
imp 1209 38719
all 38720
all 38721
= 8808 2026
imp 38723 89
all 38724
imp 38725 89
imp 38726 89
imp 2025 38727
imp 38728 89
= 8808 2038
imp 38730 89
all 38731
imp 38732 89
imp 38733 89
imp 2037 38734
imp 38735 89
= 8808 2050
imp 38737 89
all 38738
imp 38739 89
imp 38740 89
imp 2049 38741
imp 38742 89
imp 38743 89
imp 38736 38744
imp 38745 89
imp 38746 89
imp 38729 38747
imp 38748 89
imp 38749 89
imp 2021 38750
imp 38751 89
imp 38752 89
all 38753
imp 38754 89
imp 2014 38755
imp 2017 38756
all 38757
= 14999 2087
imp 38759 89
all 38760
imp 38761 89
imp 38762 89
imp 2084 38763
imp 38764 89
= 14999 2102
imp 38766 89
all 38767
imp 38768 89
imp 38769 89
imp 2100 38770
imp 38771 89
= 14999 2117
imp 38773 89
all 38774
imp 38775 89
imp 38776 89
imp 2115 38777
imp 38778 89
imp 38779 89
imp 38772 38780
imp 38781 89
imp 38782 89
imp 38765 38783
imp 38784 89
imp 38785 89
imp 2077 38786
imp 38787 89
imp 38788 89
all 38789
imp 38790 89
= 14999 2141
imp 38792 89
all 38793
imp 38794 89
imp 38795 89
imp 2140 38796
imp 38797 89
= 14999 2153
imp 38799 89
all 38800
imp 38801 89
imp 38802 89
imp 2152 38803
imp 38804 89
= 14999 2165
imp 38806 89
all 38807
imp 38808 89
imp 38809 89
imp 2164 38810
imp 38811 89
imp 38812 89
imp 38805 38813
imp 38814 89
imp 38815 89
imp 38798 38816
imp 38817 89
imp 38818 89
imp 2077 38819
imp 38820 89
imp 38821 89
all 38822
imp 38823 89
imp 38824 89
imp 38791 38825
imp 38826 89
imp 38827 89
all 38828
imp 38829 89
imp 2017 38830
imp 2073 38831
all 38832
all 38833
imp 38834 89
imp 38758 38835
imp 38836 89
imp 38837 89
imp 2016 38838
imp 38839 89
imp 38840 2323
imp 1745 38841
imp 38722 38842
all 38843
all 38844
all 38845
all 38846
all 38847
all 38848
all 38849
spec 2334 690 4882
spec 38850 519 38851
spec 38711 512 38852
spec 38698 364 38853
spec 38679 127 38854
spec 38669 112 38855
spec 38663 17 38856
spec 38590 5 38857
spec 38484 1 38858
mp 1229 38859 4882
spec 34362 127 34363
mp 34356 38861 34365
mp 1233 38862 4882
mp 1745 38860 38863
* 9397 739
s 38865
= 562 38866
imp 38867 89
all 38868
imp 38869 89
* 1 38866
+ 38871 127
= 1154 38872
imp 38873 89
all 38874
imp 38875 89
imp 38876 89
imp 38870 38877
imp 38878 89
* 9414 739
s 38880
= 665 38881
imp 38882 89
all 38883
imp 38884 89
* 1 38881
+ 38886 112
= 1154 38887
imp 38888 89
all 38889
imp 38890 89
imp 38891 89
imp 38885 38892
imp 38893 89
* 9431 739
s 38895
= 7 38896
imp 38897 89
all 38898
imp 38899 89
* 1 38896
+ 38901 5
= 1154 38902
imp 38903 89
all 38904
imp 38905 89
imp 38906 89
imp 38900 38907
imp 38908 89
imp 38909 89
imp 38894 38910
imp 38911 89
imp 38912 89
imp 38879 38913
imp 38914 89
imp 38915 38432
imp 30988 38916
* 1376 1154
s 38918
= 1374 38919
imp 38920 89
all 38921
imp 38922 89
* 1 38919
+ 38924 364
= 1216 38925
imp 38926 89
all 38927
imp 38928 89
imp 38929 89
imp 38923 38930
imp 38931 89
* 1393 1154
s 38933
= 169 38934
imp 38935 89
all 38936
imp 38937 89
* 1 38934
+ 38939 17
= 1216 38940
imp 38941 89
all 38942
imp 38943 89
imp 38944 89
imp 38938 38945
imp 38946 89
* 1410 1154
s 38948
= 7 38949
imp 38950 89
all 38951
imp 38952 89
* 1 38949
+ 38954 5
= 1216 38955
imp 38956 89
all 38957
imp 38958 89
imp 38959 89
imp 38953 38960
imp 38961 89
imp 38962 89
imp 38947 38963
imp 38964 89
imp 38965 89
imp 38932 38966
imp 38967 89
imp 38968 38537
imp 31023 38969
all 38970
= 2078 690
imp 38972 89
all 38973
imp 38974 89
* 1620 1216
s 38976
= 665 38977
imp 38978 89
all 38979
imp 38980 89
* 1 38977
+ 38982 112
= 1453 38983
imp 38984 89
all 38985
imp 38986 89
imp 38987 89
imp 38981 38988
imp 38989 89
* 1637 1216
s 38991
= 169 38992
imp 38993 89
all 38994
imp 38995 89
* 1 38992
+ 38997 17
= 1453 38998
imp 38999 89
all 39000
imp 39001 89
imp 39002 89
imp 38996 39003
imp 39004 89
* 1654 1216
s 39006
= 7 39007
imp 39008 89
all 39009
imp 39010 89
* 1 39007
+ 39012 5
= 1453 39013
imp 39014 89
all 39015
imp 39016 89
imp 39017 89
imp 39011 39018
imp 39019 89
imp 39020 89
imp 39005 39021
imp 39022 89
imp 39023 89
imp 38990 39024
imp 39025 89
imp 39026 38624
imp 38975 39027
all 39028
all 39029
spec 16592 112 4882
spec 39030 17 39031
spec 38971 5 39032
spec 38917 1 39033
mp 1233 39034 4882
* 9397 519
s 39036
= 562 39037
imp 39038 89
all 39039
imp 39040 89
* 1 39037
+ 39042 127
= 690 39043
imp 39044 89
all 39045
imp 39046 89
imp 39047 89
imp 39041 39048
imp 39049 89
* 9414 519
s 39051
= 665 39052
imp 39053 89
all 39054
imp 39055 89
* 1 39052
+ 39057 112
= 690 39058
imp 39059 89
all 39060
imp 39061 89
imp 39062 89
imp 39056 39063
imp 39064 89
* 9431 519
s 39066
= 7 39067
imp 39068 89
all 39069
imp 39070 89
* 1 39067
+ 39072 5
= 690 39073
imp 39074 89
all 39075
imp 39076 89
imp 39077 89
imp 39071 39078
imp 39079 89
imp 39080 89
imp 39065 39081
imp 39082 89
imp 39083 89
imp 39050 39084
imp 39085 89
imp 39086 38915
imp 30988 39087
imp 38383 39088
* 1376 690
s 39090
= 1374 39091
imp 39092 89
all 39093
imp 39094 89
* 1 39091
+ 39096 364
= 739 39097
imp 39098 89
all 39099
imp 39100 89
imp 39101 89
imp 39095 39102
imp 39103 89
* 1393 690
s 39105
= 169 39106
imp 39107 89
all 39108
imp 39109 89
* 1 39106
+ 39111 17
= 739 39112
imp 39113 89
all 39114
imp 39115 89
imp 39116 89
imp 39110 39117
imp 39118 89
* 1410 690
s 39120
= 7 39121
imp 39122 89
all 39123
imp 39124 89
* 1 39121
+ 39126 5
= 739 39127
imp 39128 89
all 39129
imp 39130 89
imp 39131 89
imp 39125 39132
imp 39133 89
imp 39134 89
imp 39119 39135
imp 39136 89
imp 39137 89
imp 39104 39138
imp 39139 89
imp 39140 38968
imp 31023 39141
imp 38488 39142
all 39143
* 1620 739
s 39145
= 665 39146
imp 39147 89
all 39148
imp 39149 89
* 1 39146
+ 39151 112
= 1154 39152
imp 39153 89
all 39154
imp 39155 89
imp 39156 89
imp 39150 39157
imp 39158 89
* 1637 739
s 39160
= 169 39161
imp 39162 89
all 39163
imp 39164 89
* 1 39161
+ 39166 17
= 1154 39167
imp 39168 89
all 39169
imp 39170 89
imp 39171 89
imp 39165 39172
imp 39173 89
* 1654 739
s 39175
= 7 39176
imp 39177 89
all 39178
imp 39179 89
* 1 39176
+ 39181 5
= 1154 39182
imp 39183 89
all 39184
imp 39185 89
imp 39186 89
imp 39180 39187
imp 39188 89
imp 39189 89
imp 39174 39190
imp 39191 89
imp 39192 89
imp 39159 39193
imp 39194 89
imp 39195 39026
imp 38975 39196
imp 33476 39197
all 39198
all 39199
imp 3390 8256
imp 3339 39201
imp 33484 39202
all 39203
all 39204
all 39205
imp 2828 8495
imp 1233 39207
imp 38672 39208
all 39209
all 39210
all 39211
all 39212
imp 32899 8750
imp 1233 39214
imp 38690 39215
all 39216
all 39217
all 39218
all 39219
all 39220
imp 1341 14685
imp 1233 39222
imp 38702 39223
all 39224
all 39225
all 39226
all 39227
all 39228
all 39229
= 8314 1243
imp 39231 89
all 39232
imp 39233 89
imp 39234 89
imp 1241 39235
imp 39236 89
= 8314 1260
imp 39238 89
all 39239
imp 39240 89
imp 39241 89
imp 1258 39242
imp 39243 89
= 8314 1277
imp 39245 89
all 39246
imp 39247 89
imp 39248 89
imp 1275 39249
imp 39250 89
imp 39251 89
imp 39244 39252
imp 39253 89
imp 39254 89
imp 39237 39255
imp 39256 89
imp 1341 39257
imp 1233 39258
imp 38722 39259
all 39260
all 39261
all 39262
all 39263
all 39264
all 39265
all 39266
spec 1364 690 4882
spec 39267 519 39268
spec 39230 512 39269
spec 39221 364 39270
spec 39213 127 39271
spec 39206 112 39272
spec 39200 17 39273
spec 39144 5 39274
spec 39089 1 39275
mp 1229 39276 4882
mp 1233 39277 4882
mp 1341 39278 4882
mp 1290 39035 39279
mp 2200 38864 39280
intro 39281
intro 39282
gen 39283
gen 39284
gen 39285
gen 39286
intro 39287
intro 39288
gen 39289
gen 39290
gen 39291
gen 39292
gen 39293
mp 2731 38379 39294
intro 39295
mp 2016 4882 4882
intro 39297
intro 39298
mp 2516 4882 39299
intro 39300
dne 39301
mp 2014 39302 4882
intro 39303
mp 2016 4882 39304
= 665 2080
imp 39306 89
all 39307
imp 39308 89
+ 2086 112
= 2085 39310
imp 39311 89
all 39312
imp 39313 89
imp 39314 89
imp 39309 39315
imp 39316 89
imp 3414 2125
imp 39318 89
imp 39319 89
imp 39317 39320
imp 39321 89
imp 39322 89
imp 16022 39323
imp 39324 89
imp 39325 89
all 39326
imp 39327 89
+ 739 519
= 7 39329
imp 39330 89
all 39331
imp 39332 89
= 665 1883
imp 39334 89
all 39335
imp 39336 89
+ 1888 112
= 1216 39338
imp 39339 89
all 39340
imp 39341 89
imp 39342 89
imp 39337 39343
imp 39344 89
imp 2045 1927
imp 39346 89
imp 39347 89
imp 39345 39348
imp 39349 89
imp 39350 89
imp 39333 39351
imp 39352 89
imp 39353 89
all 39354
imp 39355 89
imp 39328 39356
imp 24323 39357
imp 36255 39358
imp 2465 2445
imp 39360 89
imp 39361 89
imp 2077 39362
imp 39363 89
imp 39364 89
all 39365
imp 39366 89
imp 2638 2618
imp 39368 89
imp 39369 89
imp 2578 39370
imp 39371 89
imp 39372 89
all 39373
imp 39374 89
imp 39367 39375
imp 24350 39376
imp 36362 39377
all 39378
imp 3510 3490
imp 39380 89
imp 39381 89
imp 33154 39382
imp 39383 89
imp 39384 89
all 39385
imp 39386 89
+ 1216 739
= 7 39388
imp 39389 89
all 39390
imp 39391 89
imp 2148 2128
imp 39393 89
imp 39394 89
imp 39392 39395
imp 39396 89
imp 39397 89
all 39398
imp 39399 89
imp 39387 39400
imp 24384 39401
imp 36501 39402
all 39403
all 39404
imp 2950 2930
imp 39406 89
imp 39407 89
imp 1749 39408
imp 39409 89
imp 39410 89
all 39411
imp 39412 89
+ 1453 364
= 7 39414
imp 39415 89
all 39416
imp 39417 89
imp 39418 39362
imp 39419 89
imp 39420 89
all 39421
imp 39422 89
imp 39413 39423
imp 36574 39424
imp 36570 39425
all 39426
all 39427
all 39428
imp 8377 8357
imp 39430 89
imp 39431 89
imp 1749 39432
imp 39433 89
imp 39434 89
all 39435
imp 39436 89
+ 2085 364
= 7 39438
imp 39439 89
all 39440
imp 39441 89
imp 39442 39382
imp 39443 89
imp 39444 89
all 39445
imp 39446 89
imp 39437 39447
imp 1745 39448
imp 36645 39449
all 39450
all 39451
all 39452
all 39453
imp 8616 8596
imp 39455 89
imp 39456 89
imp 1749 39457
imp 39458 89
imp 39459 89
all 39460
imp 39461 89
imp 1943 39408
imp 39463 89
imp 39464 89
all 39465
imp 39466 89
imp 39462 39467
imp 1745 39468
imp 36715 39469
all 39470
all 39471
all 39472
all 39473
all 39474
imp 8871 8851
imp 39476 89
imp 39477 89
imp 1749 39478
imp 39479 89
imp 39480 89
all 39481
imp 39482 89
= 8314 1951
imp 39484 89
all 39485
imp 39486 89
imp 39487 89
imp 1949 39488
imp 39489 89
= 8314 1966
imp 39491 89
all 39492
imp 39493 89
imp 39494 89
imp 1964 39495
imp 39496 89
= 8314 1981
imp 39498 89
all 39499
imp 39500 89
imp 39501 89
imp 1979 39502
imp 39503 89
imp 39504 89
imp 39497 39505
imp 39506 89
imp 39507 89
imp 39490 39508
imp 39509 89
imp 39510 89
imp 1943 39511
imp 39512 89
imp 39513 89
all 39514
imp 39515 89
imp 39483 39516
imp 1745 39517
imp 36768 39518
all 39519
all 39520
all 39521
all 39522
all 39523
all 39524
imp 14805 14785
imp 39526 89
imp 39527 89
imp 1749 39528
imp 39529 89
imp 39530 89
all 39531
imp 39532 89
imp 39533 2000
imp 1745 39534
imp 36899 39535
all 39536
all 39537
all 39538
all 39539
all 39540
all 39541
all 39542
= 14999 1889
imp 39544 89
all 39545
imp 39546 89
imp 39547 89
imp 1887 39548
imp 39549 89
= 14999 1904
imp 39551 89
all 39552
imp 39553 89
imp 39554 89
imp 1902 39555
imp 39556 89
= 14999 1919
imp 39558 89
all 39559
imp 39560 89
imp 39561 89
imp 1917 39562
imp 39563 89
imp 39564 89
imp 39557 39565
imp 39566 89
imp 39567 89
imp 39550 39568
imp 39569 89
imp 39570 89
imp 1749 39571
imp 39572 89
imp 39573 89
all 39574
imp 39575 89
imp 39576 2000
imp 1745 39577
imp 36920 39578
all 39579
all 39580
all 39581
all 39582
all 39583
all 39584
all 39585
all 39586
spec 2012 1154 4882
spec 39587 739 39588
spec 39543 690 39589
spec 39525 519 39590
spec 39475 512 39591
spec 39454 364 39592
spec 39429 127 39593
spec 39405 1 39594
spec 39379 51 39595
spec 39359 5 39596
mp 36230 39597 4882
mp 4802 39598 4882
imp 16022 36156
imp 39600 89
imp 39601 89
all 39602
imp 39603 89
imp 5374 39604
imp 5440 39605
all 39606
imp 33154 36188
imp 39608 89
imp 39609 89
all 39610
imp 39611 89
imp 39612 89
imp 33565 39613
imp 39614 89
imp 39615 89
all 39616
imp 39617 89
imp 5440 39618
imp 33150 39619
all 39620
all 39621
imp 39622 89
imp 39607 39623
imp 39624 89
imp 39625 89
imp 35975 39626
mp 39625 4882 4882
intro 39628
intro 39629
mp 39627 4882 39630
intro 39631
dne 39632
mp 39607 4882 4882
intro 39634
intro 39635
mp 39624 39633 39636
intro 39637
dne 39638
spec 39606 1 39639
mp 2017 39640 4882
mp 2014 39641 4882
mp 2392 39599 39642
intro 39643
intro 39644
gen 39645
mp 2573 4882 39646
= 364 168
imp 35009 36185
imp 39649 89
imp 39650 89
imp 33154 39651
imp 39652 89
imp 39653 89
all 39654
imp 39655 89
imp 39656 89
imp 33565 39657
imp 39658 89
imp 39659 89
all 39660
imp 39661 89
imp 5440 39662
imp 39648 39663
= 2078 2913
imp 39665 89
all 39666
imp 39667 89
+ 2918 519
= 2887 39669
imp 39670 89
all 39671
imp 39672 89
imp 39673 89
imp 39668 39674
imp 39675 89
imp 39676 89
imp 2962 39677
imp 39678 89
imp 39679 89
imp 2950 39680
imp 39681 89
imp 39682 89
imp 33266 39683
imp 39684 89
imp 39685 89
all 39686
imp 39687 89
imp 39688 89
imp 33679 39689
imp 39690 89
imp 39691 89
all 39692
imp 39693 89
imp 5881 39694
imp 33262 39695
all 39696
imp 2852 2490
imp 39698 89
imp 39699 89
imp 2840 39700
imp 39701 89
imp 39702 89
imp 2077 39703
imp 39704 89
imp 39705 89
all 39706
imp 39707 89
imp 5820 39708
imp 5881 39709
all 39710
all 39697
imp 39712 89
imp 39711 39713
imp 39714 89
imp 39715 89
imp 36063 39716
mp 39715 4882 4882
intro 39718
intro 39719
mp 39717 4882 39720
intro 39721
dne 39722
mp 39712 4882 4882
intro 39724
intro 39725
mp 39714 39723 39726
intro 39727
dne 39728
spec 39697 5 39729
spec 39664 1 39730
mp 2073 39731 4882
mp 2017 39732 4882
= 562 2096
imp 39734 89
all 39735
imp 39736 89
+ 2101 127
= 2085 39738
imp 39739 89
all 39740
imp 39741 89
imp 39742 89
imp 39737 39743
imp 39744 89
imp 39745 2125
imp 39746 89
imp 39747 89
imp 36014 39748
imp 39749 89
imp 39750 89
imp 39392 39751
imp 39752 89
imp 39753 89
all 39754
imp 39755 89
= 1374 2080
imp 39757 89
all 39758
imp 39759 89
+ 2086 364
= 2085 39761
imp 39762 89
all 39763
imp 39764 89
imp 39765 89
imp 39760 39766
imp 39767 89
imp 39768 36038
imp 39769 89
imp 39770 89
imp 39392 39771
imp 39772 89
imp 39773 89
all 39774
imp 39775 89
imp 39776 89
imp 39756 39777
imp 39778 89
imp 39779 89
all 39780
imp 39781 89
spec 39780 1 4882
= 562 3458
imp 39784 89
all 39785
imp 39786 89
+ 3463 127
= 2880 39788
imp 39789 89
all 39790
imp 39791 89
imp 39792 89
imp 39787 39793
imp 39794 89
imp 39795 3487
imp 39796 89
imp 39797 89
imp 33557 39798
imp 39799 89
imp 39800 89
imp 33154 39801
imp 39802 89
imp 39803 89
all 39804
imp 39805 89
imp 39806 39756
imp 24384 39807
imp 36501 39808
= 12681 1154
imp 39810 89
all 39811
imp 39812 89
+ 1453 1154
= 7 39814
imp 39815 89
all 39816
imp 39817 89
imp 39818 36092
imp 39819 89
imp 39820 89
all 39821
imp 39822 89
imp 33679 39823
imp 39813 39824
imp 36570 39825
all 39826
imp 33709 36642
all 39828
all 39829
= 19849 1216
imp 39831 89
all 39832
imp 39833 89
imp 33377 39432
imp 39835 89
imp 39836 89
all 39837
imp 39838 89
+ 2085 1216
= 7 39840
imp 39841 89
all 39842
imp 39843 89
imp 39844 39382
imp 39845 89
imp 39846 89
all 39847
imp 39848 89
imp 39839 39849
imp 39834 39850
imp 39830 39851
all 39852
all 39853
* 1204 2880
+ 39855 17
s 39856
* 39857 2887
s 39858
= 7 39859
imp 39860 89
all 39861
imp 39862 89
* 1 39859
+ 39864 5
= 8314 39865
imp 39866 89
all 39867
imp 39868 89
imp 39869 89
imp 39863 39870
imp 39871 89
imp 33839 39872
imp 33795 39873
all 39874
all 39875
+ 2402 364
= 7 39877
imp 39878 89
all 39879
imp 39880 89
imp 39881 39408
imp 39882 89
imp 39883 89
all 39884
imp 39885 89
imp 39462 39886
imp 33818 39887
imp 39876 39888
all 39889
all 39890
all 39891
* 1204 2887
+ 39893 17
s 39894
* 39895 8314
s 39896
= 7 39897
imp 39898 89
all 39899
imp 39900 89
* 1 39897
+ 39902 5
= 8553 39903
imp 39904 89
all 39905
imp 39906 89
imp 39907 89
imp 39901 39908
imp 39909 89
imp 33865 39910
imp 1209 39911
all 39912
all 39913
+ 2880 364
= 7 39915
imp 39916 89
all 39917
imp 39918 89
imp 39919 39432
imp 39920 89
imp 39921 89
all 39922
imp 39923 89
imp 39483 39924
imp 1745 39925
imp 39914 39926
all 39927
all 39928
all 39929
all 39930
* 1464 8553
s 39932
= 7 39933
imp 39934 89
all 39935
imp 39936 89
* 1 39933
+ 39938 5
= 8808 39939
imp 39940 89
all 39941
imp 39942 89
imp 39943 89
imp 39937 39944
imp 39945 89
imp 34017 39946
imp 1209 39947
all 39948
all 39949
imp 1943 39457
imp 39951 89
imp 39952 89
all 39953
imp 39954 89
imp 39533 39955
imp 1745 39956
imp 39950 39957
all 39958
all 39959
all 39960
all 39961
all 39962
* 168 14999
s 39964
= 7 39965
imp 39966 89
all 39967
imp 39968 89
* 1 39965
+ 39970 5
= 15365 39971
imp 39972 89
all 39973
imp 39974 89
imp 39975 89
imp 39969 39976
imp 39977 89
= 9011 1472
imp 39979 89
all 39980
imp 39981 89
imp 39982 89
imp 1470 39983
imp 39984 89
imp 39978 39985
imp 1209 39986
all 39987
all 39988
imp 15062 15042
imp 39990 89
imp 39991 89
imp 1749 39992
imp 39993 89
imp 39994 89
all 39995
imp 39996 89
= 8808 1951
imp 39998 89
all 39999
imp 40000 89
imp 40001 89
imp 1949 40002
imp 40003 89
= 8808 1966
imp 40005 89
all 40006
imp 40007 89
imp 40008 89
imp 1964 40009
imp 40010 89
= 8808 1981
imp 40012 89
all 40013
imp 40014 89
imp 40015 89
imp 1979 40016
imp 40017 89
imp 40018 89
imp 40011 40019
imp 40020 89
imp 40021 89
imp 40004 40022
imp 40023 89
imp 40024 89
imp 1943 40025
imp 40026 89
imp 40027 89
all 40028
imp 40029 89
imp 39997 40030
imp 1745 40031
imp 39989 40032
all 40033
all 40034
all 40035
all 40036
all 40037
all 40038
* 168 15365
s 40040
= 7 40041
imp 40042 89
all 40043
imp 40044 89
* 1 40041
+ 40046 5
= 15569 40047
imp 40048 89
all 40049
imp 40050 89
imp 40051 89
imp 40045 40052
imp 40053 89
imp 40054 1479
imp 1209 40055
all 40056
all 40057
imp 15428 15408
imp 40059 89
imp 40060 89
imp 1749 40061
imp 40062 89
imp 40063 89
all 40064
imp 40065 89
imp 40066 2000
imp 1745 40067
imp 40058 40068
all 40069
all 40070
all 40071
all 40072
all 40073
all 40074
all 40075
= 34250 1455
imp 40077 89
all 40078
imp 40079 89
imp 40080 89
imp 1452 40081
imp 40082 89
imp 40083 1479
imp 1209 40084
all 40085
all 40086
= 15569 1889
imp 40088 89
all 40089
imp 40090 89
imp 40091 89
imp 1887 40092
imp 40093 89
= 15569 1904
imp 40095 89
all 40096
imp 40097 89
imp 40098 89
imp 1902 40099
imp 40100 89
= 15569 1919
imp 40102 89
all 40103
imp 40104 89
imp 40105 89
imp 1917 40106
imp 40107 89
imp 40108 89
imp 40101 40109
imp 40110 89
imp 40111 89
imp 40094 40112
imp 40113 89
imp 40114 89
imp 1749 40115
imp 40116 89
imp 40117 89
all 40118
imp 40119 89
imp 40120 2000
imp 1745 40121
imp 40087 40122
all 40123
all 40124
all 40125
all 40126
all 40127
all 40128
all 40129
all 40130
spec 2012 1453 4882
spec 40131 1216 40132
spec 40076 1154 40133
spec 40039 739 40134
spec 39963 690 40135
spec 39931 519 40136
spec 39892 512 40137
spec 39854 364 40138
spec 39827 5 40139
spec 39809 1 40140
mp 36362 40141 4882
mp 24350 40142 4882
mp 2453 40143 4882
mp 2626 4882 40144
imp 39768 2128
imp 40146 89
imp 40147 89
imp 39392 40148
imp 40149 89
imp 40150 89
all 40151
imp 40152 89
imp 35017 40153
imp 24384 40154
imp 36501 40155
= 1619 2882
imp 40157 89
all 40158
imp 40159 89
+ 2888 512
= 2887 40161
imp 40162 89
all 40163
imp 40164 89
imp 40165 89
imp 40160 40166
imp 40167 89
imp 40168 2930
imp 40169 89
imp 40170 89
imp 33266 40171
imp 40172 89
imp 40173 89
all 40174
imp 40175 89
= 1619 2397
imp 40177 89
all 40178
imp 40179 89
+ 2403 512
= 2402 40181
imp 40182 89
all 40183
imp 40184 89
imp 40185 89
imp 40180 40186
imp 40187 89
imp 40188 2445
imp 40189 89
imp 40190 89
imp 39818 40191
imp 40192 89
imp 40193 89
all 40194
imp 40195 89
imp 40176 40196
imp 39813 40197
imp 36570 40198
all 40199
spec 39854 17 40138
spec 40200 1 40201
spec 40156 112 40202
mp 36362 40203 4882
mp 24350 40204 4882
mp 2501 40205 4882
mp 2674 40145 40206
intro 40207
mp 2677 39783 40208
intro 40209
intro 40210
mp 2501 4882 4882
intro 40212
intro 40213
mp 2503 4882 40214
intro 40215
dne 40216
mp 2501 40211 40217
intro 40218
mp 2453 4882 4882
intro 40220
intro 40221
mp 2503 4882 40222
intro 40223
dne 40224
mp 2453 40219 40225
intro 40226
mp 2504 40227 4882
mp 39782 4882 40228
intro 40229
gen 40230
mp 2506 39733 40231
intro 40232
dne 40233
intro 40234
intro 40235
gen 40236
gen 40237
mp 2684 39647 40238
intro 40239
mp 2687 39305 40240
intro 40241
intro 40242
intro 40243
intro 40244
gen 40245
gen 40246
gen 40247
gen 40248
gen 40249
gen 40250
gen 40251
gen 40252
gen 40253
gen 40254
mp 2703 39296 40255
intro 40256
mp 2199 4882 39299
intro 40258
dne 40259
mp 2014 40260 4882
intro 40261
mp 2016 4882 40262
= 665 2337
imp 40264 89
all 40265
imp 40266 89
+ 2342 112
= 1453 40268
imp 40269 89
all 40270
imp 40271 89
imp 40272 89
imp 40267 40273
imp 40274 89
imp 2365 2615
imp 40276 89
imp 40277 89
imp 40275 40278
imp 40279 89
imp 40280 89
imp 16022 40281
imp 40282 89
imp 40283 89
all 40284
imp 40285 89
= 665 1753
imp 40287 89
all 40288
imp 40289 89
+ 1758 112
= 1154 40291
imp 40292 89
all 40293
imp 40294 89
imp 40295 89
imp 40290 40296
imp 40297 89
imp 2546 1801
imp 40299 89
imp 40300 89
imp 40298 40301
imp 40302 89
imp 40303 89
imp 16022 40304
imp 40305 89
imp 40306 89
all 40307
imp 40308 89
imp 40286 40309
imp 24323 40310
imp 38488 40311
imp 2077 39395
imp 40313 89
imp 40314 89
all 40315
imp 40316 89
imp 2077 1933
imp 40318 89
imp 40319 89
all 40320
imp 40321 89
imp 40317 40322
imp 24350 40323
imp 33476 40324
all 40325
imp 33154 39362
imp 40327 89
imp 40328 89
all 40329
imp 40330 89
imp 33154 39370
imp 40332 89
imp 40333 89
all 40334
imp 40335 89
imp 40331 40336
imp 24384 40337
imp 33484 40338
all 40339
all 40340
imp 1749 39382
imp 40342 89
imp 40343 89
all 40344
imp 40345 89
imp 1749 39395
imp 40347 89
imp 40348 89
all 40349
imp 40350 89
imp 40346 40351
imp 36574 40352
imp 33598 40353
all 40354
all 40355
all 40356
imp 1209 33710
all 40358
all 40359
imp 1749 39362
imp 40361 89
imp 40362 89
all 40363
imp 40364 89
imp 39413 40365
imp 1745 40366
imp 40360 40367
all 40368
all 40369
all 40370
all 40371
imp 33810 37960
imp 1209 40373
all 40374
all 40375
= 2880 1820
imp 40377 89
all 40378
imp 40379 89
imp 40380 89
imp 1818 40381
imp 40382 89
= 2880 1835
imp 40384 89
all 40385
imp 40386 89
imp 40387 89
imp 1833 40388
imp 40389 89
= 2880 1850
imp 40391 89
all 40392
imp 40393 89
imp 40394 89
imp 1848 40395
imp 40396 89
imp 40397 89
imp 40390 40398
imp 40399 89
imp 40400 89
imp 40383 40401
imp 40402 89
imp 40403 89
imp 1749 40404
imp 40405 89
imp 40406 89
all 40407
imp 40408 89
imp 39437 40409
imp 1745 40410
imp 40376 40411
all 40412
all 40413
all 40414
all 40415
all 40416
imp 33839 748
imp 1209 40418
all 40419
all 40420
imp 39462 1869
imp 1745 40422
imp 40421 40423
all 40424
all 40425
all 40426
all 40427
all 40428
all 40429
= 9011 1218
imp 40431 89
all 40432
imp 40433 89
imp 40434 89
imp 1215 40435
imp 40436 89
imp 40437 748
imp 1209 40438
all 40439
all 40440
= 8808 1759
imp 40442 89
all 40443
imp 40444 89
imp 40445 89
imp 1757 40446
imp 40447 89
= 8808 1776
imp 40449 89
all 40450
imp 40451 89
imp 40452 89
imp 1774 40453
imp 40454 89
= 8808 1793
imp 40456 89
all 40457
imp 40458 89
imp 40459 89
imp 1791 40460
imp 40461 89
imp 40462 89
imp 40455 40463
imp 40464 89
imp 40465 89
imp 40448 40466
imp 40467 89
imp 40468 89
imp 1749 40469
imp 40470 89
imp 40471 89
all 40472
imp 40473 89
imp 40474 1869
imp 1745 40475
imp 40441 40476
all 40477
all 40478
all 40479
all 40480
all 40481
all 40482
all 40483
spec 1880 739 4882
spec 40484 690 40485
spec 40430 519 40486
spec 40417 512 40487
spec 40372 364 40488
spec 40357 127 40489
spec 40341 1 40490
spec 40326 51 40491
spec 40312 5 40492
mp 38383 40493 4882
mp 4802 40494 4882
= 562 2367
imp 40496 89
all 40497
imp 40498 89
+ 2372 127
= 1453 40500
imp 40501 89
all 40502
imp 40503 89
imp 40504 89
imp 40499 40505
imp 40506 89
imp 40507 89
imp 2365 40508
imp 40509 89
imp 40510 89
imp 2350 40511
imp 40512 89
imp 40513 89
imp 16022 40514
imp 40515 89
imp 40516 89
all 40517
imp 40518 89
imp 5374 40519
imp 5440 40520
all 40521
= 1619 2428
imp 40523 89
all 40524
imp 40525 89
+ 2433 512
= 2402 40527
imp 40528 89
all 40529
imp 40530 89
imp 40531 89
imp 40526 40532
imp 40533 89
imp 40534 89
imp 2477 40535
imp 40536 89
imp 40537 89
imp 2465 40538
imp 40539 89
imp 40540 89
imp 33154 40541
imp 40542 89
imp 40543 89
all 40544
imp 40545 89
imp 40546 89
imp 38411 40547
imp 40548 89
imp 40549 89
all 40550
imp 40551 89
imp 5440 40552
imp 33150 40553
all 40554
all 40555
imp 40556 89
imp 40522 40557
imp 40558 89
imp 40559 89
imp 35975 40560
mp 40559 4882 4882
intro 40562
intro 40563
mp 40561 4882 40564
intro 40565
dne 40566
mp 40522 4882 4882
intro 40568
intro 40569
mp 40558 40567 40570
intro 40571
dne 40572
spec 40521 1 40573
mp 2017 40574 4882
mp 2014 40575 4882
mp 2069 40495 40576
intro 40577
intro 40578
gen 40579
mp 2251 4882 40580
= 1374 2397
imp 40582 89
all 40583
imp 40584 89
+ 2403 364
= 2402 40586
imp 40587 89
all 40588
imp 40589 89
imp 40590 89
imp 40585 40591
imp 40592 89
imp 40593 40538
imp 40594 89
imp 40595 89
imp 33154 40596
imp 40597 89
imp 40598 89
all 40599
imp 40600 89
imp 40601 89
imp 38411 40602
imp 40603 89
imp 40604 89
all 40605
imp 40606 89
imp 5440 40607
imp 39648 40608
= 2078 3473
imp 40610 89
all 40611
imp 40612 89
+ 3478 519
= 2880 40614
imp 40615 89
all 40616
imp 40617 89
imp 40618 89
imp 40613 40619
imp 40620 89
imp 40621 89
imp 3522 40622
imp 40623 89
imp 40624 89
imp 3510 40625
imp 40626 89
imp 40627 89
imp 33266 40628
imp 40629 89
imp 40630 89
all 40631
imp 40632 89
imp 40633 89
imp 38516 40634
imp 40635 89
imp 40636 89
all 40637
imp 40638 89
imp 5881 40639
imp 33262 40640
all 40641
imp 3414 2173
imp 40643 89
imp 40644 89
imp 3402 40645
imp 40646 89
imp 40647 89
imp 2077 40648
imp 40649 89
imp 40650 89
all 40651
imp 40652 89
imp 5820 40653
imp 5881 40654
all 40655
all 40642
imp 40657 89
imp 40656 40658
imp 40659 89
imp 40660 89
imp 36063 40661
mp 40660 4882 4882
intro 40663
intro 40664
mp 40662 4882 40665
intro 40666
dne 40667
mp 40657 4882 4882
intro 40669
intro 40670
mp 40659 40668 40671
intro 40672
dne 40673
spec 40642 5 40674
spec 40609 1 40675
mp 2073 40676 4882
mp 2017 40677 4882
= 562 2352
imp 40679 89
all 40680
imp 40681 89
+ 2357 127
= 1453 40683
imp 40684 89
all 40685
imp 40686 89
imp 40687 89
imp 40682 40688
imp 40689 89
imp 40690 2615
imp 40691 89
imp 40692 89
imp 38452 40693
imp 40694 89
imp 40695 89
imp 33154 40696
imp 40697 89
imp 40698 89
all 40699
imp 40700 89
= 1374 2337
imp 40702 89
all 40703
imp 40704 89
+ 2342 364
= 1453 40706
imp 40707 89
all 40708
imp 40709 89
imp 40710 89
imp 40705 40711
imp 40712 89
= 1619 2367
imp 40714 89
all 40715
imp 40716 89
+ 2372 512
= 1453 40718
imp 40719 89
all 40720
imp 40721 89
imp 40722 89
imp 40717 40723
imp 40724 89
imp 40725 89
imp 2650 40726
imp 40727 89
imp 40728 89
imp 40713 40729
imp 40730 89
imp 40731 89
imp 33154 40732
imp 40733 89
imp 40734 89
all 40735
imp 40736 89
imp 40737 89
imp 40701 40738
imp 40739 89
imp 40740 89
all 40741
imp 40742 89
spec 40741 1 4882
= 562 2413
imp 40745 89
all 40746
imp 40747 89
+ 2418 127
= 2402 40749
imp 40750 89
all 40751
imp 40752 89
imp 40753 89
imp 40748 40754
imp 40755 89
imp 40756 2442
imp 40757 89
imp 40758 89
imp 38403 40759
imp 40760 89
imp 40761 89
imp 33154 40762
imp 40763 89
imp 40764 89
all 40765
imp 40766 89
imp 40767 40701
imp 24384 40768
imp 33484 40769
imp 38516 38565
imp 39813 40771
imp 33598 40772
all 40773
imp 33377 39408
imp 40775 89
imp 40776 89
all 40777
imp 40778 89
imp 33377 39362
imp 40780 89
imp 40781 89
all 40782
imp 40783 89
imp 40779 40784
imp 39834 40785
imp 33713 40786
all 40787
all 40788
imp 39437 40346
imp 33818 40790
imp 33814 40791
all 40792
all 40793
all 40794
imp 39462 39413
imp 1745 40796
imp 33843 40797
all 40798
all 40799
all 40800
all 40801
= 8314 1820
imp 40803 89
all 40804
imp 40805 89
imp 40806 89
imp 1818 40807
imp 40808 89
= 8314 1835
imp 40810 89
all 40811
imp 40812 89
imp 40813 89
imp 1833 40814
imp 40815 89
= 8314 1850
imp 40817 89
all 40818
imp 40819 89
imp 40820 89
imp 1848 40821
imp 40822 89
imp 40823 89
imp 40816 40824
imp 40825 89
imp 40826 89
imp 40809 40827
imp 40828 89
imp 40829 89
imp 1749 40830
imp 40831 89
imp 40832 89
all 40833
imp 40834 89
imp 39483 40835
imp 1745 40836
imp 33876 40837
all 40838
all 40839
all 40840
all 40841
all 40842
imp 39533 1869
imp 1745 40844
imp 34021 40845
all 40846
all 40847
all 40848
all 40849
all 40850
all 40851
= 14999 1759
imp 40853 89
all 40854
imp 40855 89
imp 40856 89
imp 1757 40857
imp 40858 89
= 14999 1776
imp 40860 89
all 40861
imp 40862 89
imp 40863 89
imp 1774 40864
imp 40865 89
= 14999 1793
imp 40867 89
all 40868
imp 40869 89
imp 40870 89
imp 1791 40871
imp 40872 89
imp 40873 89
imp 40866 40874
imp 40875 89
imp 40876 89
imp 40859 40877
imp 40878 89
imp 40879 89
imp 1749 40880
imp 40881 89
imp 40882 89
all 40883
imp 40884 89
imp 40885 1869
imp 1745 40886
imp 34213 40887
all 40888
all 40889
all 40890
all 40891
all 40892
all 40893
all 40894
spec 1880 1216 4882
spec 40895 1154 40896
spec 40852 739 40897
spec 40843 690 40898
spec 40802 519 40899
spec 40795 512 40900
spec 40789 364 40901
spec 40774 5 40902
spec 40770 1 40903
mp 33476 40904 4882
mp 24350 40905 4882
mp 2136 40906 4882
mp 2271 4882 40907
imp 40593 2445
imp 40909 89
imp 40910 89
imp 33154 40911
imp 40912 89
imp 40913 89
all 40914
imp 40915 89
imp 40713 2618
imp 40917 89
imp 40918 89
imp 33154 40919
imp 40920 89
imp 40921 89
all 40922
imp 40923 89
imp 40916 40924
imp 24384 40925
imp 33484 40926
= 1619 3443
imp 40928 89
all 40929
imp 40930 89
+ 3448 512
= 2880 40932
imp 40933 89
all 40934
imp 40935 89
imp 40936 89
imp 40931 40937
imp 40938 89
imp 40939 3490
imp 40940 89
imp 40941 89
imp 33266 40942
imp 40943 89
imp 40944 89
all 40945
imp 40946 89
= 1619 2080
imp 40948 89
all 40949
imp 40950 89
+ 2086 512
= 2085 40952
imp 40953 89
all 40954
imp 40955 89
imp 40956 89
imp 40951 40957
imp 40958 89
imp 40959 2128
imp 40960 89
imp 40961 89
imp 33266 40962
imp 40963 89
imp 40964 89
all 40965
imp 40966 89
imp 40947 40967
imp 39813 40968
imp 33598 40969
all 40970
spec 40789 17 40901
spec 40971 1 40972
spec 40927 112 40973
mp 33476 40974 4882
mp 24350 40975 4882
mp 2184 40976 4882
mp 2307 40908 40977
intro 40978
mp 2310 40744 40979
intro 40980
intro 40981
mp 2184 4882 4882
intro 40983
intro 40984
mp 2186 4882 40985
intro 40986
dne 40987
mp 2184 40982 40988
intro 40989
mp 2136 4882 4882
intro 40991
intro 40992
mp 2186 4882 40993
intro 40994
dne 40995
mp 2136 40990 40996
intro 40997
mp 2187 40998 4882
mp 40743 4882 40999
intro 41000
gen 41001
mp 2189 40678 41002
intro 41003
dne 41004
intro 41005
intro 41006
gen 41007
gen 41008
mp 2317 40581 41009
intro 41010
mp 2320 40263 41011
intro 41012
intro 41013
intro 41014
intro 41015
gen 41016
gen 41017
gen 41018
gen 41019
gen 41020
gen 41021
gen 41022
gen 41023
gen 41024
mp 2335 40257 41025
intro 41026
imp 37738 89
imp 2522 41028
imp 41029 89
imp 41030 89
all 41031
imp 41032 89
s 24012
+ 41034 1
= 41035 1939
imp 41036 89
all 41037
imp 41038 89
imp 37241 89
imp 41039 41040
imp 41041 89
spec 41031 4478 4882
= 12862 5
imp 41044 89
all 41045
imp 41046 89
+ 127 512
= 1 1939
spec 22150 127 22151
refl 1535
law 41051
subst 41049 1535 41048 41050 41052
+ 512 690
= 7 41054
imp 41055 89
all 41056
imp 41057 89
subst 37739 4478 37780 37782 37741
= 4473 519
imp 41060 89
all 41061
imp 41062 89
= 12669 5
imp 41064 89
all 41065
imp 41066 89
= 37769 23998
imp 41068 89
all 41069
imp 41070 89
imp 41067 41071
imp 683 41072
= 665 519
imp 41074 89
all 41075
imp 41076 89
= 4066 24012
imp 41078 89
all 41079
imp 41080 89
imp 108 41081
imp 41077 41082
all 41083
spec 731 1 4882
spec 730 127 41085
spec 41084 512 41086
spec 41073 512 41087
mp 1749 41088 4882
spec 92 512 4882
mp 41063 41089 41090
subst 41058 37780 4478 41059 41091
subst 41047 41048 1535 41053 41092
mp 41039 4882 41093
imp 37115 37298
imp 919 41095
imp 36255 41096
imp 37168 37359
imp 31059 41098
imp 36362 41099
all 41100
imp 8495 37420
imp 3339 41102
imp 36501 41103
all 41104
all 41105
imp 8750 37483
imp 37175 41107
imp 36570 41108
all 41109
all 41110
all 41111
imp 14685 37547
imp 1233 41113
imp 36645 41114
all 41115
all 41116
all 41117
all 41118
imp 14941 37605
imp 1233 41120
imp 36715 41121
all 41122
all 41123
all 41124
all 41125
all 41126
imp 15307 37640
imp 1233 41128
imp 36768 41129
all 41130
all 41131
all 41132
all 41133
all 41134
all 41135
imp 34819 1592
imp 1233 41137
imp 36899 41138
all 41139
all 41140
all 41141
all 41142
all 41143
all 41144
all 41145
imp 37686 1592
imp 1233 41147
imp 36920 41148
all 41149
all 41150
all 41151
all 41152
all 41153
all 41154
all 41155
all 41156
spec 1604 1154 4882
spec 41157 739 41158
spec 41146 690 41159
spec 41136 519 41160
spec 41127 512 41161
spec 41119 364 41162
spec 41112 1 41163
spec 41106 112 41164
spec 41101 17 41165
spec 41097 5 41166
mp 36230 41167 4882
imp 19040 186
imp 683 41169
spec 16807 127 16808
spec 41170 364 41171
mp 1749 41172 4882
mp 4802 41173 4882
mp 2021 41168 41174
mp 1932 41175 4882
mp 37241 41094 41176
intro 41177
mp 41042 41043 41178
intro 41179
intro 41180
mp 1932 4882 4882
intro 41182
intro 41183
mp 1934 4882 41184
intro 41185
dne 41186
mp 1932 41181 41187
intro 41188
mp 1749 4882 4882
intro 41190
intro 41191
mp 1934 4882 41192
intro 41193
dne 41194
mp 1749 41189 41195
intro 41196
mp 1935 41197 4882
mp 41033 4882 41198
intro 41199
gen 41200
mp 1937 4882 41201
intro 41202
dne 41203
intro 41204
intro 41205
intro 41206
gen 41207
gen 41208
gen 41209
gen 41210
gen 41211
gen 41212
gen 41213
gen 41214
gen 41215
gen 41216
mp 2013 41027 41217
intro 41218
= 1374 1945
imp 41220 89
all 41221
imp 41222 89
+ 1950 364
= 739 41224
imp 41225 89
all 41226
imp 41227 89
imp 41228 89
imp 41223 41229
imp 41230 89
= 562 1960
imp 41232 89
all 41233
imp 41234 89
+ 1965 127
= 739 41236
imp 41237 89
all 41238
imp 41239 89
imp 41240 89
imp 41235 41241
imp 41242 89
imp 41243 2237
imp 41244 89
imp 41245 89
imp 41231 41246
imp 41247 89
imp 41248 89
imp 2021 41249
imp 41250 89
imp 41251 89
all 41252
imp 41253 89
spec 41252 1 4882
* 15869 1154
s 41256
= 1374 41257
imp 41258 89
all 41259
imp 41260 89
* 1 41257
+ 41262 364
= 1216 41263
imp 41264 89
all 41265
imp 41266 89
imp 41267 89
imp 41261 41268
imp 41269 89
* 15886 1154
s 41271
= 562 41272
imp 41273 89
all 41274
imp 41275 89
* 1 41272
+ 41277 127
= 1216 41278
imp 41279 89
all 41280
imp 41281 89
imp 41282 89
imp 41276 41283
imp 41284 89
* 15903 1154
s 41286
= 7 41287
imp 41288 89
all 41289
imp 41290 89
* 1 41287
+ 41292 5
= 1216 41293
imp 41294 89
all 41295
imp 41296 89
imp 41297 89
imp 41291 41298
imp 41299 89
imp 41300 89
imp 41285 41301
imp 41302 89
imp 41303 89
imp 41270 41304
imp 41305 89
* 15869 690
s 41307
= 1374 41308
imp 41309 89
all 41310
imp 41311 89
* 1 41308
+ 41313 364
= 739 41314
imp 41315 89
all 41316
imp 41317 89
imp 41318 89
imp 41312 41319
imp 41320 89
* 15886 690
s 41322
= 562 41323
imp 41324 89
all 41325
imp 41326 89
* 1 41323
+ 41328 127
= 739 41329
imp 41330 89
all 41331
imp 41332 89
imp 41333 89
imp 41327 41334
imp 41335 89
* 15903 690
s 41337
= 7 41338
imp 41339 89
all 41340
imp 41341 89
* 1 41338
+ 41343 5
= 739 41344
imp 41345 89
all 41346
imp 41347 89
imp 41348 89
imp 41342 41349
imp 41350 89
imp 41351 89
imp 41336 41352
imp 41353 89
imp 41354 89
imp 41321 41355
imp 41356 89
imp 41306 41357
imp 919 41358
imp 38488 41359
* 9192 1216
s 41361
= 1619 41362
imp 41363 89
all 41364
imp 41365 89
* 1 41362
+ 41367 512
= 1453 41368
imp 41369 89
all 41370
imp 41371 89
imp 41372 89
imp 41366 41373
imp 41374 89
* 9209 1216
s 41376
= 169 41377
imp 41378 89
all 41379
imp 41380 89
* 1 41377
+ 41382 17
= 1453 41383
imp 41384 89
all 41385
imp 41386 89
imp 41387 89
imp 41381 41388
imp 41389 89
* 9226 1216
s 41391
= 7 41392
imp 41393 89
all 41394
imp 41395 89
* 1 41392
+ 41397 5
= 1453 41398
imp 41399 89
all 41400
imp 41401 89
imp 41402 89
imp 41396 41403
imp 41404 89
imp 41405 89
imp 41390 41406
imp 41407 89
imp 41408 89
imp 41375 41409
imp 41410 89
* 9192 739
s 41412
= 1619 41413
imp 41414 89
all 41415
imp 41416 89
* 1 41413
+ 41418 512
= 1154 41419
imp 41420 89
all 41421
imp 41422 89
imp 41423 89
imp 41417 41424
imp 41425 89
* 9209 739
s 41427
= 169 41428
imp 41429 89
all 41430
imp 41431 89
* 1 41428
+ 41433 17
= 1154 41434
imp 41435 89
all 41436
imp 41437 89
imp 41438 89
imp 41432 41439
imp 41440 89
* 9226 739
s 41442
= 7 41443
imp 41444 89
all 41445
imp 41446 89
* 1 41443
+ 41448 5
= 1154 41449
imp 41450 89
all 41451
imp 41452 89
imp 41453 89
imp 41447 41454
imp 41455 89
imp 41456 89
imp 41441 41457
imp 41458 89
imp 41459 89
imp 41426 41460
imp 41461 89
imp 41411 41462
imp 31059 41463
imp 33476 41464
all 41465
imp 8256 3390
imp 3339 41467
imp 33484 41468
all 41469
all 41470
imp 8495 2828
imp 37175 41472
imp 33598 41473
all 41474
all 41475
all 41476
imp 8750 8256
imp 1233 41478
imp 40360 41479
all 41480
all 41481
all 41482
all 41483
imp 14685 38334
imp 1233 41485
imp 40376 41486
all 41487
all 41488
all 41489
all 41490
all 41491
imp 14941 1341
imp 1233 41493
imp 40421 41494
all 41495
all 41496
all 41497
all 41498
all 41499
all 41500
= 8553 1243
imp 41502 89
all 41503
imp 41504 89
imp 41505 89
imp 1241 41506
imp 41507 89
= 8553 1260
imp 41509 89
all 41510
imp 41511 89
imp 41512 89
imp 1258 41513
imp 41514 89
= 8553 1277
imp 41516 89
all 41517
imp 41518 89
imp 41519 89
imp 1275 41520
imp 41521 89
imp 41522 89
imp 41515 41523
imp 41524 89
imp 41525 89
imp 41508 41526
imp 41527 89
imp 41528 1341
imp 1233 41529
imp 40441 41530
all 41531
all 41532
all 41533
all 41534
all 41535
all 41536
all 41537
spec 1352 739 4882
spec 41538 690 41539
spec 41501 519 41540
spec 41492 512 41541
spec 41484 364 41542
spec 41477 1 41543
spec 41471 112 41544
spec 41466 17 41545
spec 41360 5 41546
mp 38383 41547 4882
mp 2021 41548 41174
mp 1806 41549 4882
mp 1863 41190 41550
intro 41551
mp 1866 41255 41552
intro 41553
intro 41554
mp 1806 4882 4882
intro 41556
intro 41557
mp 1808 4882 41558
intro 41559
dne 41560
mp 1806 41555 41561
intro 41562
mp 1808 4882 41192
intro 41564
dne 41565
mp 1749 41563 41566
intro 41567
mp 1809 41568 4882
mp 41254 4882 41569
intro 41570
gen 41571
mp 1811 4882 41572
intro 41573
dne 41574
intro 41575
intro 41576
intro 41577
gen 41578
gen 41579
gen 41580
gen 41581
gen 41582
gen 41583
gen 41584
gen 41585
gen 41586
mp 1881 41219 41587
intro 41588
imp 318 18350
imp 121 41590
spec 214 5 4882
spec 41591 1 41592
= 665 6
imp 41594 89
all 41595
imp 41596 89
imp 41597 121
spec 306 5 4882
spec 41598 1 41599
imp 24995 16804
spec 110 6 4882
spec 41601 193 41602
mp 1738 41603 4882
mp 173 41600 41604
mp 108 41593 41605
spec 306 1 4882
spec 305 5 41607
= 193 6
spec 24676 6 24677
subst 32421 6 193 4882 32435
mp 41609 41610 41611
mp 16416 41608 41612
mp 204 41606 41613
intro 41614
gen 41615
gen 41616
mp 1741 41589 41617
intro 41618
= 7 14070
imp 41620 89
all 41621
imp 41622 89
+ 14075 5
= 1154 41624
imp 41625 89
all 41626
imp 41627 89
imp 41628 89
imp 41623 41629
imp 41630 89
= 512 1
imp 41631 41632
imp 35136 41633
= 169 14163
imp 41635 89
all 41636
imp 41637 89
+ 14168 17
= 1216 41639
imp 41640 89
all 41641
imp 41642 89
imp 41643 89
imp 41638 41644
imp 41645 89
= 7 14163
imp 41647 89
all 41648
imp 41649 89
+ 14168 5
= 1216 41651
imp 41652 89
all 41653
imp 41654 89
imp 41655 89
imp 41650 41656
imp 41657 89
imp 41658 104
imp 41646 41659
all 41660
* 222 1216
s 41662
= 169 41663
imp 41664 89
all 41665
imp 41666 89
* 1 41663
+ 41668 17
= 1453 41669
imp 41670 89
all 41671
imp 41672 89
imp 41673 89
imp 41667 41674
imp 41675 89
= 7 41663
imp 41677 89
all 41678
imp 41679 89
+ 41668 5
= 1453 41681
imp 41682 89
all 41683
imp 41684 89
imp 41685 89
imp 41680 41686
imp 41687 89
imp 41688 104
imp 41676 41689
all 41690
all 41691
= 2085 462
imp 41693 89
all 41694
imp 41695 89
imp 41696 89
imp 460 41697
imp 41698 89
= 2085 617
imp 41700 89
all 41701
imp 41702 89
imp 41703 89
imp 616 41704
imp 41705 89
imp 41706 104
imp 41699 41707
all 41708
all 41709
all 41710
spec 630 690 4882
spec 41711 519 41712
spec 41692 1375 41713
spec 41661 364 41714
spec 41634 17 41715
mp 1635 41716 4882
mp 1687 41717 4882
mp 1718 4882 41718
= 7 14085
imp 41720 89
all 41721
imp 41722 89
+ 14090 5
= 1154 41724
imp 41725 89
all 41726
imp 41727 89
imp 41728 89
imp 41723 41729
imp 41730 89
imp 41731 37781
imp 35148 41732
= 7 14178
imp 41734 89
all 41735
imp 41736 89
+ 14183 5
= 1216 41738
imp 41739 89
all 41740
imp 41741 89
imp 41742 89
imp 41737 41743
imp 41744 89
imp 41745 104
imp 14191 41746
all 41747
spec 41692 1392 41713
spec 41748 127 41749
spec 41733 5 41750
mp 1652 41751 4882
mp 1699 41752 4882
mp 1719 4882 41753
imp 14113 18736
imp 35160 41755
imp 14206 104
imp 35202 41757
all 41758
spec 41692 1409 41713
spec 41759 112 41760
spec 41756 1 41761
mp 1669 41762 4882
mp 1711 41763 4882
mp 1720 41754 41764
intro 41765
mp 1723 41719 41766
intro 41767
intro 41768
mp 1711 4882 4882
intro 41770
intro 41771
mp 1713 4882 41772
intro 41773
dne 41774
mp 1711 41769 41775
intro 41776
mp 1699 4882 4882
intro 41778
intro 41779
mp 1713 4882 41780
intro 41781
dne 41782
mp 1699 41777 41783
intro 41784
mp 1714 4882 4882
intro 41786
intro 41787
mp 1716 4882 41788
intro 41789
dne 41790
mp 1714 41785 41791
intro 41792
mp 1687 4882 4882
intro 41794
intro 41795
mp 1716 4882 41796
intro 41797
dne 41798
mp 1687 41793 41799
intro 41800
mp 1717 41801 4882
intro 41802
mp 1669 4882 4882
intro 41804
intro 41805
mp 1671 4882 41806
intro 41807
dne 41808
mp 1669 41803 41809
intro 41810
mp 1652 4882 4882
intro 41812
intro 41813
mp 1671 4882 41814
intro 41815
dne 41816
mp 1652 41811 41817
intro 41818
mp 1672 4882 4882
intro 41820
intro 41821
mp 1674 4882 41822
intro 41823
dne 41824
mp 1672 41819 41825
intro 41826
mp 1635 4882 4882
intro 41828
intro 41829
mp 1674 4882 41830
intro 41831
dne 41832
mp 1635 41827 41833
intro 41834
mp 1675 41835 4882
intro 41836
intro 41837
gen 41838
gen 41839
gen 41840
gen 41841
gen 41842
gen 41843
gen 41844
gen 41845
gen 41846
mp 1737 41619 41847
intro 41848
= 7 34557
imp 41850 89
all 41851
imp 41852 89
+ 34562 5
= 1216 41854
imp 41855 89
all 41856
imp 41857 89
imp 41858 89
imp 41853 41859
imp 41860 89
imp 41861 89
all 41862
imp 1462 89
all 41864
imp 41865 89
= 2085 257
imp 41867 89
all 41868
imp 41869 89
imp 41870 89
imp 246 41871
imp 41872 89
imp 41873 89
all 41874
imp 41875 89
all 41876
spec 274 739 4882
spec 41877 690 41878
spec 41866 2704 41879
= 7 34611
imp 41881 89
all 41882
imp 41883 89
+ 34616 5
= 1453 41885
imp 41886 89
all 41887
imp 41888 89
imp 41889 89
imp 41884 41890
imp 41891 89
* 1204 1939
s 41893
* 41894 690
s 41895
= 562 41896
imp 41897 89
all 41898
imp 41899 89
* 1 41896
+ 41901 127
= 739 41902
imp 41903 89
all 41904
imp 41905 89
imp 41906 89
imp 41900 41907
imp 41908 89
= 7 41896
imp 41910 89
all 41911
imp 41912 89
+ 41901 5
= 739 41914
imp 41915 89
all 41916
imp 41917 89
imp 41918 89
imp 41913 41919
imp 41920 89
* 1204 2518
s 41922
* 41923 739
s 41924
= 169 41925
imp 41926 89
all 41927
imp 41928 89
* 1 41925
+ 41930 17
= 1154 41931
imp 41932 89
all 41933
imp 41934 89
imp 41935 89
imp 41929 41936
imp 41937 89
= 7 41925
imp 41939 89
all 41940
imp 41941 89
+ 41930 5
= 1154 41943
imp 41944 89
all 41945
imp 41946 89
imp 41947 89
imp 41942 41948
imp 41949 89
imp 41950 104
imp 41938 41951
* 1204 39329
s 41953
* 41954 1154
s 41955
= 169 41956
imp 41957 89
all 41958
imp 41959 89
* 1 41956
+ 41961 17
= 1216 41962
imp 41963 89
all 41964
imp 41965 89
imp 41966 89
imp 41960 41967
imp 41968 89
= 7 41956
imp 41970 89
all 41971
imp 41972 89
+ 41961 5
= 1216 41974
imp 41975 89
all 41976
imp 41977 89
imp 41978 89
imp 41973 41979
imp 41980 89
imp 41981 104
imp 41969 41982
all 41983
spec 41692 1536 41713
spec 41984 1 41985
spec 41952 112 41986
* 6 739
s 41988
= 169 41989
imp 41990 89
all 41991
imp 41992 89
* 1 41989
+ 41994 17
= 1154 41995
imp 41996 89
all 41997
imp 41998 89
imp 41999 89
imp 41993 42000
imp 42001 89
+ 1375 1234
+ 1205 9396
= 42004 1
+ 512 512
+ 512 42006
+ 127 42007
+ 127 42008
+ 127 42009
= 1 41893
= 41893 1
* 20812 41048
+ 364 519
* 20812 42014
= 42015 1
+ 127 42006
+ 127 42017
+ 41048 42018
+ 519 519
+ 364 42020
+ 364 42021
+ 42014 42022
= 42023 1
+ 512 42018
+ 127 42025
+ 519 42022
+ 364 42027
= 42028 4786
= 42027 1
+ 512 42017
+ 127 42031
+ 519 42021
+ 364 42033
= 42034 4786
+ 519 4786
+ 364 4473
= 42036 42037
spec 22213 127 22214
spec 42038 42006 42039
refl 42032
law 42041
subst 42035 42031 42008 42040 42042
spec 42038 42017 42039
subst 42030 42032 42009 42043 42044
refl 42026
law 42046
subst 42029 42025 42009 42045 42047
+ 42014 1
= 42049 42037
+ 23998 1
= 42051 12775
all 42052
spec 23 127 4882
spec 42053 512 42054
spec 42050 42018 42055
subst 42024 42026 42010 42048 42056
* 51 41048
* 19333 41048
+ 42058 42059
* 51 42014
* 19333 42014
+ 42061 42062
= 42063 1
+ 41048 42059
+ 42014 42062
= 42066 42049
= 42062 1
+ 41048 41048
+ 42014 42014
= 42070 1
+ 512 41048
+ 127 42072
+ 519 42014
+ 364 42074
= 42075 4786
spec 42038 512 42039
refl 42073
law 42078
subst 42076 42072 42017 42077 42079
spec 42050 41048 42055
subst 42071 42073 42018 42080 42081
+ 42058 42058
+ 42061 42061
= 42084 1
+ 41048 42058
+ 42014 42061
= 42087 42049
= 42061 1
* 51 512
+ 20443 42090
* 51 364
* 51 519
+ 42092 42093
= 42094 1
+ 127 42090
+ 364 42093
= 42097 4786
spec 56 512 4882
refl 42096
law 42100
subst 42098 42090 512 42099 42101
+ 1 42093
= 42094 42103
spec 56 127 4882
refl 42091
law 42106
subst 42104 20443 127 42105 42107
subst 42095 42096 41048 42102 42108
* 51 4786
+ 42092 55
= 42110 42111
spec 20466 127 20467
spec 42112 512 42113
subst 42089 42091 41048 42109 42114
refl 42086
law 42116
subst 42088 42058 41048 42115 42117
+ 1 42061
= 42084 42119
refl 42083
law 42121
subst 42120 42058 41048 42115 42122
subst 42085 42086 42069 42118 42123
spec 25830 41048 25831
subst 42068 42083 42069 42124 42125
subst 42068 42069 42018 42082 42126
refl 42065
law 42128
subst 42067 42059 42018 42127 42129
+ 1 42062
= 42063 42131
refl 42060
law 42133
subst 42132 42058 41048 42115 42134
subst 42064 42065 42019 42130 42135
spec 25846 41048 25847
subst 42016 42060 42019 42136 42137
subst 42016 42019 42010 42057 42138
* 20812 1535
* 20812 1939
= 42141 25844
refl 42140
law 42143
subst 42142 1535 41048 41050 42144
* 1 1939
= 41893 42146
refl 1536
law 42148
subst 42147 1204 20812 20843 42149
subst 42012 42140 42013 42145 42150
subst 42012 42013 42010 42139 42151
subst 42011 1536 42010 42152 42149
+ 127 127
+ 127 42154
+ 42007 42155
+ 519 42020
+ 364 364
+ 364 42158
+ 42157 42159
= 42160 1
+ 127 42018
+ 512 42162
+ 364 42022
+ 519 42164
= 42165 1
spec 42038 42018 42039
subst 42166 42026 42010 42048 42167
+ 42006 42155
+ 512 42169
+ 42020 42159
+ 519 42171
= 42172 4473
= 42171 1
+ 127 41048
+ 127 42175
+ 512 42176
+ 364 42014
+ 364 42178
+ 519 42179
= 42180 1
+ 512 42175
+ 127 42182
+ 519 42178
+ 364 42184
= 42185 4786
= 42184 1
spec 42038 41048 42039
subst 42187 42073 42018 42080 42188
refl 42183
law 42190
subst 42186 42182 42018 42189 42191
spec 42038 42175 42039
subst 42181 42183 42162 42192 42193
+ 512 42155
+ 512 42195
+ 519 42159
+ 519 42197
= 42198 4473
= 42197 1
+ 512 42154
+ 127 42201
+ 519 42158
+ 364 42203
= 42204 4786
= 42203 1
+ 127 1535
+ 364 1939
= 42208 4786
refl 42207
law 42210
subst 42209 1535 41048 41050 42211
spec 42038 127 42039
subst 42206 42207 42175 42212 42213
refl 42202
law 42215
subst 42205 42201 42175 42214 42216
spec 42038 42154 42039
subst 42200 42202 42176 42217 42218
refl 42196
law 42220
subst 42199 42195 42176 42219 42221
+ 42020 1
+ 519 4473
= 42223 42224
+ 690 5
+ 42226 1
= 42227 22210
all 42228
spec 23 512 4882
spec 42229 512 42230
spec 42225 42155 42231
subst 42174 42196 42177 42222 42232
subst 42174 42177 42162 42194 42233
refl 42170
law 42235
subst 42173 42169 42162 42234 42236
+ 42157 1
+ 519 42223
= 42238 42239
spec 42229 42006 42230
spec 42240 42155 42241
subst 42161 42170 42163 42237 42242
subst 42161 42163 42010 42168 42243
+ 42007 1234
+ 42157 9396
= 42246 42238
= 9396 1
* 20812 127
* 20812 364
= 42250 1
* 19333 127
+ 20443 42252
* 19333 364
+ 42092 42254
= 42255 1
+ 127 42252
+ 364 42254
= 42258 4786
= 42254 1
+ 20443 20443
+ 42092 42092
= 42262 1
+ 127 20443
+ 364 42092
= 42265 4786
refl 42264
law 42267
subst 42266 20443 127 42105 42268
+ 1 42092
= 42262 42270
refl 42261
law 42272
subst 42271 20443 127 42105 42273
subst 42263 42264 42154 42269 42274
spec 25830 127 25831
subst 42260 42261 42154 42275 42276
refl 42257
law 42278
subst 42259 42252 42154 42277 42279
+ 1 42254
= 42255 42281
refl 42253
law 42283
subst 42282 20443 127 42105 42284
subst 42256 42257 42155 42280 42285
spec 25846 127 25847
subst 42251 42253 42155 42286 42287
* 1 364
= 9396 42289
refl 1234
law 42291
subst 42290 1204 20812 20843 42292
subst 42248 42249 42155 42288 42293
refl 42245
law 42295
subst 42247 1234 42155 42294 42296
+ 1 9396
= 42004 42298
= 1205 1
* 20812 512
* 20812 519
= 42302 1
* 19333 512
+ 42090 42304
* 19333 519
+ 42093 42306
= 42307 1
+ 512 42304
+ 519 42306
= 42310 4473
= 42306 1
+ 42090 42090
+ 42093 42093
= 42314 1
+ 512 42090
+ 519 42093
= 42317 4473
refl 42316
law 42319
subst 42318 42090 512 42099 42320
= 42314 42103
refl 42313
law 42323
subst 42322 42090 512 42099 42324
subst 42315 42316 42006 42321 42325
spec 25830 512 25831
subst 42312 42313 42006 42326 42327
refl 42309
law 42329
subst 42311 42304 42006 42328 42330
+ 1 42306
= 42307 42332
refl 42305
law 42334
subst 42333 42090 512 42099 42335
subst 42308 42309 42007 42331 42336
spec 25846 512 25847
subst 42303 42305 42007 42337 42338
* 1 519
= 1205 42340
refl 1375
law 42342
subst 42341 1204 20812 20843 42343
subst 42300 42301 42007 42339 42344
refl 42003
law 42346
subst 42299 1375 42007 42345 42347
subst 42005 42245 42156 42297 42348
subst 42005 42156 42010 42244 42349
subst 42005 42010 1536 42153 42350
+ 9397 1
= 42352 1375
imp 42353 89
all 42354
imp 42355 89
+ 1376 1
= 42357 1205
imp 42358 89
all 42359
imp 42360 89
+ 1366 1375
s 42362
* 42363 739
s 42364
= 7 42365
imp 42366 89
all 42367
imp 42368 89
* 1 42365
+ 42370 5
= 1154 42371
imp 42372 89
all 42373
imp 42374 89
imp 42375 89
imp 42369 42376
imp 42377 89
imp 41892 42378
imp 42361 42379
spec 36229 1234 4882
spec 42380 1 42381
+ 7208 1
= 42383 1375
imp 42384 89
all 42385
imp 42386 89
= 42352 7208
imp 42388 89
all 42389
imp 42390 89
= 42357 7282
imp 42392 89
all 42393
imp 42394 89
+ 7282 1
= 42396 5
imp 42397 89
all 42398
imp 42399 89
= 42357 5
imp 42401 89
all 42402
imp 42403 89
imp 42400 42404
imp 42395 42405
+ 1620 1
= 42407 17
imp 42408 89
all 42409
imp 42410 89
= 42407 5
imp 42412 89
all 42413
imp 42414 89
imp 108 42415
imp 42411 42416
all 42417
spec 125 1235 4882
spec 42418 7290 42419
spec 42406 9396 42420
+ 1235 792
= 42422 7290
spec 42389 792 4882
+ 9397 792
= 42425 1
+ 51 42155
+ 51 42427
+ 51 42428
= 1 7208
= 7208 1
* 20812 12652
* 20812 12655
= 42433 1
+ 51 42154
+ 51 42435
+ 12652 42436
+ 51 42158
+ 51 42438
+ 12655 42439
= 42440 1
+ 127 42436
+ 51 42442
+ 364 42439
+ 51 42444
= 42445 216
= 42444 1
+ 127 42435
+ 51 42448
+ 364 42438
+ 51 42450
= 42451 216
spec 12774 42154 12780
refl 42449
law 42454
subst 42452 42448 42427 42453 42455
spec 12774 42435 12780
subst 42447 42449 42428 42456 42457
refl 42443
law 42459
subst 42446 42442 42428 42458 42460
spec 12786 42436 12787
subst 42441 42443 42429 42461 42462
* 19333 12652
+ 20434 42464
* 51 12655
* 19333 12655
+ 42466 42467
= 42468 1
+ 12652 42464
+ 12655 42467
= 42471 12785
= 42467 1
+ 12652 12652
+ 12655 12655
= 42475 1
+ 127 12652
+ 51 42477
+ 364 12655
+ 51 42479
= 42480 216
spec 12774 127 12780
refl 42478
law 42483
subst 42481 42477 42435 42482 42484
spec 12786 12652 12787
subst 42476 42478 42436 42485 42486
+ 20434 20434
+ 42466 42466
= 42489 1
+ 12652 20434
+ 12655 42466
= 42492 12785
= 42466 1
+ 20431 42092
= 42495 1
+ 51 42092
= 42497 216
refl 20447
law 42499
subst 42498 20443 127 42105 42500
= 42495 42270
refl 20444
law 42503
subst 42502 20431 51 20455 42504
subst 42496 20447 12652 42501 42505
spec 20462 127 20468
subst 42494 20444 12652 42506 42507
refl 42491
law 42509
subst 42493 20434 12652 42508 42510
+ 1 42466
= 42489 42512
refl 42488
law 42514
subst 42513 20434 12652 42508 42515
subst 42490 42491 42474 42511 42516
spec 25830 12652 25831
subst 42473 42488 42474 42517 42518
subst 42473 42474 42436 42487 42519
refl 42470
law 42521
subst 42472 42464 42436 42520 42522
+ 1 42467
= 42468 42524
refl 42465
law 42526
subst 42525 20434 12652 42508 42527
subst 42469 42470 42437 42523 42528
spec 25846 12652 25847
subst 42434 42465 42437 42529 42530
subst 42434 42437 42429 42463 42531
* 20812 561
* 20812 563
= 42534 25844
refl 42533
law 42536
subst 42535 561 12652 12731 42537
* 1 563
= 7208 42539
refl 7290
law 42541
subst 42540 1204 20812 20843 42542
subst 42431 42533 42432 42538 42543
subst 42431 42432 42429 42532 42544
subst 42430 7290 42429 42545 42542
+ 42427 19333
+ 51 42159
+ 42548 19333
= 42549 1
+ 42155 19333
+ 51 42551
+ 42159 19333
+ 51 42553
= 42554 216
= 42553 1
+ 42154 19333
+ 127 42557
+ 42158 19333
+ 364 42559
= 42560 4786
= 42559 1
+ 127 20285
+ 364 21531
= 42564 1
spec 12774 12652 12780
subst 42565 42478 42436 42485 42566
+ 127 20592
+ 364 21595
= 42569 4786
refl 42568
law 42571
subst 42570 20592 20285 21600 42572
+ 42158 1
+ 364 4786
= 42574 42575
spec 42053 127 42054
spec 42576 19333 42577
subst 42562 42568 42563 42573 42578
subst 42562 42563 42436 42567 42579
refl 42558
law 42581
subst 42561 42557 42436 42580 42582
+ 42159 1
+ 364 42574
= 42584 42585
spec 42053 42154 42054
spec 42586 19333 42587
subst 42556 42558 42442 42583 42588
subst 42556 42442 42428 42458 42589
refl 42552
law 42591
subst 42555 42551 42428 42590 42592
+ 42548 1
+ 51 42584
= 42594 42595
spec 12698 42155 12699
spec 42596 19333 42597
subst 42550 42552 42429 42593 42598
+ 42427 792
+ 42548 792
= 42601 42594
refl 42600
law 42603
subst 42602 792 19333 19355 42604
= 42425 27859
= 9397 1
+ 42155 51
+ 42159 51
= 42609 1
+ 42154 51
+ 127 42611
+ 42158 51
+ 364 42613
= 42614 4786
= 42613 1
+ 127 12707
+ 364 12712
= 42618 4786
refl 42617
law 42620
subst 42619 12707 12652 12711 42621
spec 42576 51 42577
subst 42616 42617 42477 42622 42623
subst 42616 42477 42435 42482 42624
refl 42612
law 42626
subst 42615 42611 42435 42625 42627
spec 42586 51 42587
subst 42610 42612 42448 42628 42629
subst 42610 42448 42427 42453 42630
s 42155
= 1 42609
+ 42155 0
s 42634
+ 42159 0
s 42636
= 42637 193
add0 42155
law 42639
refl 42635
law 42641
subst 42638 42634 42155 42640 42642
addS 42155 0
law 42644
subst 42610 42635 42632 42643 42645
refl 42608
law 42647
subst 42633 42608 42632 42646 42648
= 9397 193
refl 1235
law 42651
subst 42650 1234 42155 42294 42652
subst 42607 42632 42608 42649 42653
subst 42607 42608 42427 42631 42654
refl 42422
law 42656
subst 42606 1235 42427 42655 42657
subst 42426 42600 42547 42605 42658
subst 42426 42547 42429 42599 42659
subst 42426 42429 7290 42546 42660
mp 42423 42424 42661
intro 42662
mp 42391 42421 42663
= 4254 1204
imp 42665 89
all 42666
imp 42667 89
= 42396 1750
imp 42669 89
all 42670
imp 42671 89
imp 19020 42672
imp 42668 42673
+ 15868 1
= 42675 1750
imp 42676 89
all 42677
imp 42678 89
imp 108 42679
imp 42668 42680
all 42681
= 4254 112
imp 42683 89
all 42684
imp 42685 89
= 42675 148
imp 42687 89
all 42688
imp 42689 89
imp 108 42690
imp 42686 42691
all 42692
all 42693
spec 157 1204 4882
spec 42694 1204 42695
spec 42682 561 42696
spec 42674 364 42697
spec 92 1204 4882
mp 42668 42698 42699
mp 30988 42700 4882
mp 42387 42664 42701
mp 42356 42382 42702
mp 41861 42703 4882
subst 42002 42003 1536 42351 42704
mp 41921 41987 42705
mp 41909 42706 4882
subst 41892 1 112 42707 4882
mp 34570 4882 42708
intro 42709
gen 42710
mp 41863 41880 42711
intro 42712
dne 42713
mp 1498 4882 42714
= 7 34572
imp 42716 89
all 42717
imp 42718 89
+ 34577 5
= 1216 42720
imp 42721 89
all 42722
imp 42723 89
imp 42724 89
imp 42719 42725
imp 42726 89
imp 42727 89
all 42728
spec 41866 9208 41879
= 7 34626
imp 42731 89
all 42732
imp 42733 89
+ 34631 5
= 1453 42735
imp 42736 89
all 42737
imp 42738 89
imp 42739 89
imp 42734 42740
imp 42741 89
+ 41893 51
s 42743
* 42744 690
s 42745
= 665 42746
imp 42747 89
all 42748
imp 42749 89
* 1 42746
+ 42751 112
= 739 42752
imp 42753 89
all 42754
imp 42755 89
imp 42756 89
imp 42750 42757
imp 42758 89
= 7 42746
imp 42760 89
all 42761
imp 42762 89
+ 42751 5
= 739 42764
imp 42765 89
all 42766
imp 42767 89
imp 42768 89
imp 42763 42769
imp 42770 89
+ 41922 51
s 42772
* 42773 739
s 42774
= 169 42775
imp 42776 89
all 42777
imp 42778 89
* 1 42775
+ 42780 17
= 1154 42781
imp 42782 89
all 42783
imp 42784 89
imp 42785 89
imp 42779 42786
imp 42787 89
= 7 42775
imp 42789 89
all 42790
imp 42791 89
+ 42780 5
= 1154 42793
imp 42794 89
all 42795
imp 42796 89
imp 42797 89
imp 42792 42798
imp 42799 89
imp 42800 104
imp 42788 42801
+ 41953 51
s 42803
* 42804 1154
s 42805
= 169 42806
imp 42807 89
all 42808
imp 42809 89
* 1 42806
+ 42811 17
= 1216 42812
imp 42813 89
all 42814
imp 42815 89
imp 42816 89
imp 42810 42817
imp 42818 89
= 7 42806
imp 42820 89
all 42821
imp 42822 89
+ 42811 5
= 1216 42824
imp 42825 89
all 42826
imp 42827 89
imp 42828 89
imp 42823 42829
imp 42830 89
imp 42831 104
imp 42819 42832
all 42833
spec 41692 1553 41713
spec 42834 1 42835
spec 42802 17 42836
+ 1375 1251
+ 1205 9413
= 42839 1
+ 51 42010
= 1 42743
= 42743 1
+ 42010 51
+ 364 42157
+ 364 42845
+ 364 42846
+ 42847 51
= 42848 1
+ 51 42009
+ 127 42850
spec 12774 42009 12780
+ 42009 51
+ 127 42853
+ 42846 51
+ 364 42855
= 42856 4786
= 42855 1
+ 51 42008
+ 127 42859
spec 12774 42008 12780
+ 42008 51
+ 127 42862
+ 42845 51
+ 364 42864
= 42865 4786
= 42864 1
+ 51 42007
+ 127 42868
spec 12774 42007 12780
+ 42007 51
+ 127 42871
+ 42157 51
+ 364 42873
= 42874 4786
= 42873 1
+ 51 42006
+ 512 42877
spec 22209 42006 22215
+ 42006 51
+ 512 42880
+ 42020 51
+ 519 42882
= 42883 4473
= 42882 1
+ 512 22125
spec 22209 512 22215
+ 512 22146
+ 519 12738
= 42889 4473
refl 42888
law 42891
subst 42890 22146 22125 22152 42892
spec 42225 51 42231
subst 42885 42888 42886 42893 42894
subst 42885 42886 42877 42887 42895
refl 42881
law 42897
subst 42884 42880 42877 42896 42898
spec 42240 51 42241
subst 42876 42881 42878 42899 42900
subst 42876 42878 42868 42879 42901
refl 42872
law 42903
subst 42875 42871 42868 42902 42904
+ 42845 1
+ 364 42238
= 42906 42907
spec 42053 42007 42054
spec 42908 51 42909
subst 42867 42872 42869 42905 42910
subst 42867 42869 42859 42870 42911
refl 42863
law 42913
subst 42866 42862 42859 42912 42914
+ 42846 1
+ 364 42906
= 42916 42917
spec 42053 42008 42054
spec 42918 51 42919
subst 42858 42863 42860 42915 42920
subst 42858 42860 42850 42861 42921
refl 42854
law 42923
subst 42857 42853 42850 42922 42924
+ 42847 1
+ 364 42916
= 42926 42927
spec 42053 42009 42054
spec 42928 51 42929
subst 42849 42854 42851 42925 42930
subst 42849 42851 42841 42852 42931
= 42743 26176
refl 1553
law 42934
subst 42933 1536 42010 42152 42935
subst 42843 42844 42841 42932 42936
subst 42842 1553 42841 42937 42935
+ 42007 42427
+ 42157 42548
= 42940 1
+ 51 42162
+ 512 42942
+ 51 42164
+ 519 42944
= 42945 1
+ 51 42163
+ 51 42165
= 42948 216
refl 42947
law 42950
subst 42949 42163 42010 42168 42951
spec 22209 42162 22215
subst 42946 42947 42841 42952 42953
+ 42006 42427
+ 512 42955
+ 42020 42548
+ 519 42957
= 42958 4473
= 42957 1
+ 51 42176
+ 512 42961
+ 51 42179
+ 519 42963
= 42964 1
+ 51 42177
+ 51 42180
= 42967 216
refl 42966
law 42969
subst 42968 42177 42162 42194 42970
spec 22209 42176 22215
subst 42965 42966 42942 42971 42972
+ 512 42427
+ 512 42974
+ 519 42548
+ 519 42976
= 42977 4473
= 42976 1
+ 51 42195
+ 51 42197
= 42981 216
refl 42980
law 42983
subst 42982 42195 42176 42219 42984
spec 22209 42155 22215
subst 42979 42980 42961 42985 42986
refl 42975
law 42988
subst 42978 42974 42961 42987 42989
spec 42225 42427 42231
subst 42960 42975 42962 42990 42991
subst 42960 42962 42942 42973 42992
refl 42956
law 42994
subst 42959 42955 42942 42993 42995
spec 42240 42427 42241
subst 42941 42956 42943 42996 42997
subst 42941 42943 42841 42954 42998
+ 42007 1251
+ 42157 9413
= 43001 42238
= 9413 1
= 9413 26176
refl 1251
law 43005
subst 43004 1234 42155 42294 43006
subst 43003 42608 42427 42631 43007
refl 43000
law 43009
subst 43002 1251 42427 43008 43010
+ 1 9413
= 42839 43012
refl 42838
law 43014
subst 43013 1375 42007 42345 43015
subst 42840 43000 42939 43011 43016
subst 42840 42939 42841 42999 43017
subst 42840 42841 1553 42938 43018
+ 9414 1
= 43020 1375
imp 43021 89
all 43022
imp 43023 89
+ 1393 1
= 43025 1205
imp 43026 89
all 43027
imp 43028 89
+ 1366 1392
s 43030
* 43031 739
s 43032
= 7 43033
imp 43034 89
all 43035
imp 43036 89
* 1 43033
+ 43038 5
= 1154 43039
imp 43040 89
all 43041
imp 43042 89
imp 43043 89
imp 43037 43044
imp 43045 89
imp 42742 43046
imp 43029 43047
spec 36229 1251 4882
spec 43048 1 43049
= 43020 7208
imp 43051 89
all 43052
imp 43053 89
= 43025 7282
imp 43055 89
all 43056
imp 43057 89
= 43025 5
imp 43059 89
all 43060
imp 43061 89
imp 42400 43062
imp 43058 43063
+ 1637 1
= 43065 17
imp 43066 89
all 43067
imp 43068 89
= 43065 5
imp 43070 89
all 43071
imp 43072 89
imp 108 43073
imp 43069 43074
all 43075
spec 125 1252 4882
spec 43076 7290 43077
spec 43064 9396 43078
+ 1252 51
= 43080 7290
spec 43052 51 4882
+ 9414 51
= 43083 1
+ 42428 51
+ 51 42548
+ 43086 51
= 43087 1
+ 42427 51
+ 51 43089
+ 42548 51
+ 51 43091
= 43092 216
= 43091 1
+ 51 42608
+ 51 42609
= 43096 216
refl 43095
law 43098
subst 43097 42608 42427 42631 43099
spec 42596 51 42597
subst 43094 43095 42428 43100 43101
refl 43090
law 43103
subst 43093 43089 42428 43102 43104
+ 43086 1
+ 51 42594
= 43106 43107
spec 12698 42427 12699
spec 43108 51 43109
subst 43088 43090 42429 43105 43110
= 43083 26176
= 9414 1
s 42427
= 1 43091
+ 42427 0
s 43116
+ 42548 0
s 43118
= 43119 193
add0 42427
law 43121
refl 43117
law 43123
subst 43120 43116 42427 43122 43124
addS 42427 0
law 43126
subst 43094 43117 43114 43125 43127
refl 43089
law 43129
subst 43115 43089 43114 43128 43130
= 9414 193
refl 1252
law 43133
subst 43132 1251 42427 43008 43134
subst 43113 43114 43089 43131 43135
subst 43113 43089 42428 43102 43136
refl 43080
law 43138
subst 43112 1252 42428 43137 43139
subst 43084 43085 42429 43111 43140
subst 43084 42429 7290 42546 43141
mp 43081 43082 43142
intro 43143
mp 43054 43079 43144
mp 42387 43145 42701
mp 43024 43050 43146
mp 42727 43147 4882
subst 42002 42838 1553 43019 43148
mp 42771 42837 43149
mp 42759 43150 4882
subst 42742 1 17 43151 4882
mp 34585 4882 43152
intro 43153
gen 43154
mp 42729 42730 43155
intro 43156
dne 43157
mp 1513 4882 43158
all 34601
spec 41866 9225 41879
= 169 34587
imp 43162 89
all 43163
imp 43164 89
+ 34592 17
= 1216 43166
imp 43167 89
all 43168
imp 43169 89
imp 43170 89
imp 43165 43171
imp 43172 89
+ 41893 792
s 43174
* 43175 690
s 43176
= 169 43177
imp 43178 89
all 43179
imp 43180 89
* 1 43177
+ 43182 17
= 739 43183
imp 43184 89
all 43185
imp 43186 89
imp 43187 89
imp 43181 43188
imp 43189 89
= 7 43177
imp 43191 89
all 43192
imp 43193 89
+ 43182 5
= 739 43195
imp 43196 89
all 43197
imp 43198 89
imp 43199 89
imp 43194 43200
imp 43201 89
+ 41922 792
s 43203
* 43204 739
s 43205
= 169 43206
imp 43207 89
all 43208
imp 43209 89
* 1 43206
+ 43211 17
= 1154 43212
imp 43213 89
all 43214
imp 43215 89
imp 43216 89
imp 43210 43217
imp 43218 89
= 7 43206
imp 43220 89
all 43221
imp 43222 89
+ 43211 5
= 1154 43224
imp 43225 89
all 43226
imp 43227 89
imp 43228 89
imp 43223 43229
imp 43230 89
imp 43231 104
imp 43219 43232
+ 41953 792
s 43234
* 43235 1154
s 43236
= 169 43237
imp 43238 89
all 43239
imp 43240 89
* 1 43237
+ 43242 17
= 1216 43243
imp 43244 89
all 43245
imp 43246 89
imp 43247 89
imp 43241 43248
imp 43249 89
= 7 43237
imp 43251 89
all 43252
imp 43253 89
+ 43242 5
= 1216 43255
imp 43256 89
all 43257
imp 43258 89
imp 43259 89
imp 43254 43260
imp 43261 89
imp 43262 104
imp 43250 43263
all 43264
spec 41692 1570 41713
spec 43265 1 43266
spec 43233 5 43267
+ 1375 1268
+ 1205 9430
= 43270 1
+ 51 42841
= 1 43174
= 43174 1
+ 42010 19333
+ 42847 19333
= 43276 1
+ 51 42850
+ 127 43278
+ 51 42846
+ 51 43280
+ 364 43281
= 43282 1
+ 51 42851
+ 364 43280
+ 51 43285
= 43286 216
refl 43284
law 43288
subst 43287 42851 42841 42852 43289
spec 12774 42850 12780
subst 43283 43284 43272 43290 43291
+ 42009 19333
+ 127 43293
+ 42846 19333
+ 364 43295
= 43296 4786
= 43295 1
+ 51 42859
+ 127 43299
+ 51 42845
+ 51 43301
+ 364 43302
= 43303 1
+ 51 42860
+ 364 43301
+ 51 43306
= 43307 216
refl 43305
law 43309
subst 43308 42860 42850 42861 43310
spec 12774 42859 12780
subst 43304 43305 43278 43311 43312
+ 42008 19333
+ 127 43314
+ 42845 19333
+ 364 43316
= 43317 4786
= 43316 1
+ 51 42868
+ 127 43320
+ 51 42157
+ 51 43322
+ 364 43323
= 43324 1
+ 51 42869
+ 364 43322
+ 51 43327
= 43328 216
refl 43326
law 43330
subst 43329 42869 42859 42870 43331
spec 12774 42868 12780
subst 43325 43326 43299 43332 43333
+ 42007 19333
+ 127 43335
+ 42157 19333
+ 364 43337
= 43338 4786
= 43337 1
+ 51 42877
+ 512 43341
+ 51 42020
+ 51 43343
+ 519 43344
= 43345 1
+ 51 42878
+ 519 43343
+ 51 43348
= 43349 216
refl 43347
law 43351
subst 43350 42878 42868 42879 43352
spec 22209 42877 22215
subst 43346 43347 43320 43353 43354
+ 42006 19333
+ 512 43356
+ 42020 19333
+ 519 43358
= 43359 4473
= 43358 1
+ 512 22126
+ 519 19294
= 43363 1
+ 51 42886
+ 519 12651
+ 51 43366
= 43367 216
refl 43365
law 43369
subst 43368 42886 42877 42887 43370
spec 22209 22125 22215
subst 43364 43365 43341 43371 43372
+ 512 22203
+ 519 19334
= 43375 4473
refl 43374
law 43377
subst 43376 22203 22126 22217 43378
spec 42225 19333 42231
subst 43361 43374 43362 43379 43380
subst 43361 43362 43341 43373 43381
refl 43357
law 43383
subst 43360 43356 43341 43382 43384
spec 42240 19333 42241
subst 43340 43357 43342 43385 43386
subst 43340 43342 43320 43355 43387
refl 43336
law 43389
subst 43339 43335 43320 43388 43390
spec 42908 19333 42909
subst 43319 43336 43321 43391 43392
subst 43319 43321 43299 43334 43393
refl 43315
law 43395
subst 43318 43314 43299 43394 43396
spec 42918 19333 42919
subst 43298 43315 43300 43397 43398
subst 43298 43300 43278 43313 43399
refl 43294
law 43401
subst 43297 43293 43278 43400 43402
spec 42928 19333 42929
subst 43277 43294 43279 43403 43404
subst 43277 43279 43272 43292 43405
+ 42010 792
+ 42847 792
= 43408 42926
refl 43407
law 43410
subst 43409 792 19333 19355 43411
= 43174 27859
refl 1570
law 43414
subst 43413 1536 42010 42152 43415
subst 43274 43407 43275 43412 43416
subst 43274 43275 43272 43406 43417
subst 43273 1570 43272 43418 43415
+ 42007 42428
+ 42157 43086
= 43421 1
+ 51 42942
+ 512 43423
+ 51 42944
+ 519 43425
= 43426 1
+ 51 42943
+ 51 42945
= 43429 216
refl 43428
law 43431
subst 43430 42943 42841 42954 43432
spec 22209 42942 22215
subst 43427 43428 43272 43433 43434
+ 42006 42428
+ 512 43436
+ 42020 43086
+ 519 43438
= 43439 4473
= 43438 1
+ 51 42961
+ 512 43442
+ 51 42963
+ 519 43444
= 43445 1
+ 51 42962
+ 51 42964
= 43448 216
refl 43447
law 43450
subst 43449 42962 42942 42973 43451
spec 22209 42961 22215
subst 43446 43447 43423 43452 43453
+ 512 42428
+ 512 43455
+ 519 43086
+ 519 43457
= 43458 4473
= 43457 1
+ 51 42974
+ 51 42976
= 43462 216
refl 43461
law 43464
subst 43463 42974 42961 42987 43465
spec 22209 42427 22215
subst 43460 43461 43442 43466 43467
refl 43456
law 43469
subst 43459 43455 43442 43468 43470
spec 42225 42428 42231
subst 43441 43456 43443 43471 43472
subst 43441 43443 43423 43454 43473
refl 43437
law 43475
subst 43440 43436 43423 43474 43476
spec 42240 42428 42241
subst 43422 43437 43424 43477 43478
subst 43422 43424 43272 43435 43479
+ 42007 1268
+ 42157 9430
= 43482 42238
= 9430 1
+ 42155 792
+ 42159 792
= 43486 42584
refl 43485
law 43488
subst 43487 792 19333 19355 43489
= 9430 27859
refl 1268
law 43492
subst 43491 1234 42155 42294 43493
subst 43484 43485 42551 43490 43494
subst 43484 42551 42428 42590 43495
refl 43481
law 43497
subst 43483 1268 42428 43496 43498
+ 1 9430
= 43270 43500
refl 43269
law 43502
subst 43501 1375 42007 42345 43503
subst 43271 43481 43420 43499 43504
subst 43271 43420 43272 43480 43505
subst 43271 43272 1570 43419 43506
+ 9431 1
= 43508 1375
imp 43509 89
all 43510
imp 43511 89
+ 1410 1
= 43513 1205
imp 43514 89
all 43515
imp 43516 89
+ 1366 1409
s 43518
* 43519 739
s 43520
= 7 43521
imp 43522 89
all 43523
imp 43524 89
* 1 43521
+ 43526 5
= 1154 43527
imp 43528 89
all 43529
imp 43530 89
imp 43531 89
imp 43525 43532
imp 43533 89
imp 34654 43534
imp 43517 43535
spec 36229 1268 4882
spec 43536 1 43537
= 43508 7208
imp 43539 89
all 43540
imp 43541 89
= 43513 7282
imp 43543 89
all 43544
imp 43545 89
= 43513 5
imp 43547 89
all 43548
imp 43549 89
imp 42400 43550
imp 43546 43551
+ 1654 1
= 43553 17
imp 43554 89
all 43555
imp 43556 89
= 43553 5
imp 43558 89
all 43559
imp 43560 89
imp 108 43561
imp 43557 43562
all 43563
spec 125 1269 4882
spec 43564 7290 43565
spec 43552 9396 43566
+ 1269 0
= 43568 7290
spec 43540 0 4882
+ 9431 0
= 43571 1
+ 42429 0
add0 42429
law 43574
= 43571 32478
= 9431 1
s 42428
= 1 43087
+ 42428 0
s 43580
+ 43086 0
s 43582
= 43583 193
add0 42428
law 43585
refl 43581
law 43587
subst 43584 43580 42428 43586 43588
addS 42428 0
law 43590
subst 43088 43581 43578 43589 43591
refl 43085
law 43593
subst 43579 43085 43578 43592 43594
= 9431 193
refl 1269
law 43597
subst 43596 1268 42428 43496 43598
subst 43577 43578 43085 43595 43599
subst 43577 43085 42429 43111 43600
refl 43568
law 43602
subst 43576 1269 42429 43601 43603
subst 43572 43573 42429 43575 43604
subst 43572 42429 7290 42546 43605
mp 43569 43570 43606
intro 43607
mp 43542 43567 43608
mp 42387 43609 42701
mp 43512 43538 43610
mp 34600 43611 4882
subst 42002 43269 1570 43507 43612
mp 43202 43268 43613
mp 43190 43614 4882
subst 34654 1 5 43615 4882
mp 43173 4882 43616
intro 43617
gen 43618
mp 43160 43161 43619
intro 43620
dne 43621
mp 1528 43159 43622
intro 43623
mp 1531 42715 43624
intro 43625
intro 43626
mp 1586 4882 4882
intro 43628
intro 43629
mp 1588 4882 43630
intro 43631
dne 43632
mp 1586 43627 43633
intro 43634
mp 1569 4882 4882
intro 43636
intro 43637
mp 1588 4882 43638
intro 43639
dne 43640
mp 1569 43635 43641
intro 43642
mp 1589 4882 4882
intro 43644
intro 43645
mp 1591 4882 43646
intro 43647
dne 43648
mp 1589 43643 43649
intro 43650
mp 1552 4882 4882
intro 43652
intro 43653
mp 1591 4882 43654
intro 43655
dne 43656
mp 1552 43651 43657
intro 43658
mp 1592 43659 4882
intro 43660
intro 43661
intro 43662
gen 43663
gen 43664
gen 43665
gen 43666
gen 43667
gen 43668
gen 43669
gen 43670
gen 43671
gen 43672
mp 1618 41849 43673
intro 43674
* 6 690
s 43676
= 562 43677
imp 43678 89
all 43679
imp 43680 89
* 1 43677
+ 43682 127
= 739 43683
imp 43684 89
all 43685
imp 43686 89
imp 43687 89
imp 43681 43688
imp 43689 89
+ 9396 2704
+ 364 112
* 1204 43692
= 42003 1
+ 112 42159
+ 112 43695
+ 112 43696
= 1 1536
= 1536 1
+ 112 364
* 20812 43700
= 42013 1
+ 112 42158
+ 112 43703
+ 43700 43704
= 42019 1
+ 364 43704
+ 112 43707
= 42026 128
= 42025 1
+ 364 43703
+ 112 43711
= 42032 128
+ 512 128
+ 127 4478
= 43714 43715
+ 519 8
+ 5 4473
= 43717 43718
all 43719
spec 34 364 4882
spec 43720 112 43721
spec 43716 42158 43722
refl 43712
law 43724
subst 43713 43711 43695 43723 43725
spec 43716 43703 43722
subst 43710 43712 43696 43726 43727
refl 43708
law 43729
subst 43709 43707 43696 43728 43730
+ 41048 1
= 43732 43715
spec 28812 364 28813
spec 43733 43704 43734
subst 43706 43708 43697 43731 43735
* 51 43700
* 19333 43700
+ 43737 43738
= 42060 1
+ 43700 43738
= 42065 43732
= 42059 1
+ 43700 43700
= 42069 1
+ 364 43700
+ 112 43746
= 42073 128
spec 43716 364 43722
refl 43747
law 43750
subst 43748 43746 43703 43749 43751
spec 43733 43700 43734
subst 43745 43747 43704 43752 43753
+ 43737 43737
= 42083 1
+ 43700 43737
= 42086 43732
= 42058 1
+ 20441 42092
= 42091 1
+ 112 42092
= 42096 128
spec 56 364 4882
refl 43762
law 43765
subst 43763 42092 364 43764 43766
+ 1 42090
= 42091 43768
refl 43760
law 43770
subst 43769 20441 112 20449 43771
subst 43761 43762 43700 43767 43772
* 51 128
+ 20443 55
= 43774 43775
spec 20466 112 20467
spec 43776 364 43777
subst 43759 43760 43700 43773 43778
refl 43757
law 43780
subst 43758 43737 43700 43779 43781
+ 1 42058
= 42083 43783
refl 43755
law 43785
subst 43784 43737 43700 43779 43786
subst 43756 43757 43744 43782 43787
spec 25830 43700 25831
subst 43743 43755 43744 43788 43789
subst 43743 43744 43704 43754 43790
refl 43741
law 43792
subst 43742 43738 43704 43791 43793
+ 1 42059
= 42060 43795
refl 43739
law 43797
subst 43796 43737 43700 43779 43798
subst 43740 43741 43705 43794 43799
spec 25846 43700 25847
subst 43702 43739 43705 43800 43801
subst 43702 43705 43697 43736 43802
* 20812 43692
= 42140 25844
= 4478 37780
spec 15 364 4882
spec 43806 112 43807
refl 43804
law 43809
subst 43805 43692 43700 43808 43810
* 1 1535
= 1536 43812
refl 43693
law 43814
subst 43813 1204 20812 20843 43815
subst 43699 43804 43701 43811 43816
subst 43699 43701 43697 43803 43817
subst 43698 43693 43697 43818 43815
+ 112 26640
+ 42159 43820
= 42156 1
+ 112 43704
+ 364 43823
= 42163 1
spec 43716 43704 43722
subst 43825 43708 43697 43731 43826
+ 42158 43820
+ 364 43828
= 42170 4478
= 42169 1
+ 112 43700
+ 112 43832
+ 364 43833
= 42177 1
+ 364 43832
+ 112 43836
= 42183 128
= 42182 1
spec 43716 43700 43722
subst 43839 43747 43704 43752 43840
refl 43837
law 43842
subst 43838 43836 43704 43841 43843
spec 43716 43832 43722
subst 43835 43837 43823 43844 43845
+ 364 43820
+ 364 43847
= 42196 4478
= 42195 1
+ 364 26640
+ 112 43851
= 42202 128
= 42201 1
+ 112 43692
= 42207 128
refl 43855
law 43857
subst 43856 43692 43700 43808 43858
spec 43716 112 43722
subst 43854 43855 43832 43859 43860
refl 43852
law 43862
subst 43853 43851 43832 43861 43863
spec 43716 26640 43722
subst 43850 43852 43833 43864 43865
refl 43848
law 43867
subst 43849 43847 43833 43866 43868
+ 42006 1
+ 512 4478
= 43870 43871
+ 24012 1
= 43873 43717
all 43874
spec 23 364 4882
spec 43875 364 43876
spec 43872 43820 43877
subst 43831 43848 43834 43869 43878
subst 43831 43834 43823 43846 43879
refl 43829
law 43881
subst 43830 43828 43823 43880 43882
+ 42007 1
+ 512 43870
= 43884 43885
spec 43875 42158 43876
spec 43886 43820 43887
subst 43822 43829 43824 43883 43888
subst 43822 43824 43697 43827 43889
+ 42159 2704
= 42245 43884
= 1234 1
* 20812 112
= 42249 1
+ 20441 27876
= 42253 1
+ 112 27876
= 42257 128
= 42252 1
= 42261 1
= 42264 128
refl 27882
law 43903
subst 43902 20441 112 20449 43904
= 42261 20453
refl 27879
law 43907
subst 43906 20441 112 20449 43908
subst 43901 27882 26640 43905 43909
spec 25830 112 25831
subst 43900 27879 26640 43910 43911
refl 43898
law 43913
subst 43899 27876 26640 43912 43914
+ 1 42252
= 42253 43916
refl 43896
law 43918
subst 43917 20441 112 20449 43919
subst 43897 43898 43820 43915 43920
spec 25846 112 25847
subst 43895 43896 43820 43921 43922
* 1 127
= 1234 43924
refl 2704
law 43926
subst 43925 1204 20812 20843 43927
subst 43893 43894 43820 43923 43928
refl 43891
law 43930
subst 43892 2704 43820 43929 43931
+ 1 1234
= 42003 43933
= 1375 1
= 42301 1
= 42305 1
= 42309 4478
= 42304 1
= 42313 1
= 42316 4478
refl 42265
law 43942
subst 43941 42092 364 43764 43943
= 42313 43768
refl 42262
law 43946
subst 43945 42092 364 43764 43947
subst 43940 42265 42158 43944 43948
spec 25830 364 25831
subst 43939 42262 42158 43949 43950
refl 42258
law 43952
subst 43938 42254 42158 43951 43953
+ 1 42304
= 42305 43955
refl 42255
law 43957
subst 43956 42092 364 43764 43958
subst 43937 42258 42159 43954 43959
spec 25846 364 25847
subst 43936 42255 42159 43960 43961
* 1 512
= 1375 43963
refl 9396
law 43965
subst 43964 1204 20812 20843 43966
subst 43935 42250 42159 43962 43967
refl 43691
law 43969
subst 43934 9396 42159 43968 43970
subst 43694 43891 43821 43932 43971
subst 43694 43821 43697 43890 43972
subst 43694 43697 43693 43819 43973
+ 1235 1
= 43975 9396
imp 43976 89
all 43977
imp 43978 89
s 42004
* 43980 690
s 43981
= 7 43982
imp 43983 89
all 43984
imp 43985 89
* 1 43982
+ 43987 5
= 739 43988
imp 43989 89
all 43990
imp 43991 89
imp 43992 89
imp 43986 43993
imp 43994 89
imp 41861 43995
imp 42356 43996
spec 1482 2704 4882
spec 43997 17 43998
+ 7290 1
= 44000 9396
imp 44001 89
all 44002
imp 44003 89
= 43975 7290
imp 44005 89
all 44006
imp 44007 89
= 42383 5
imp 44009 89
all 44010
imp 44011 89
= 42352 5
imp 44013 89
all 44014
imp 44015 89
imp 44012 44016
imp 42391 44017
= 42357 17
imp 44019 89
all 44020
imp 44021 89
imp 108 42404
imp 44022 44023
all 44024
spec 125 9192 4882
spec 44025 7217 44026
spec 44018 1234 44027
+ 9192 792
= 44029 7217
spec 44006 792 4882
= 42422 1
+ 51 43820
+ 51 44033
+ 51 44034
= 1 7290
= 7290 1
* 20812 20282
= 42432 1
+ 20282 30452
= 42437 1
+ 112 30452
+ 51 44042
= 42443 216
= 42442 1
+ 112 30451
+ 51 44046
= 42449 216
spec 20317 26640 20323
refl 44047
law 44050
subst 44048 44046 44033 44049 44051
spec 20317 30451 20323
subst 44045 44047 44034 44052 44053
refl 44043
law 44055
subst 44044 44042 44034 44054 44056
spec 20334 30452 20335
subst 44041 44043 44035 44057 44058
+ 20432 30518
= 42465 1
+ 20282 30518
= 42470 20333
= 42464 1
= 42474 1
= 42478 216
spec 20317 112 20323
refl 30470
law 44068
subst 44066 30469 30451 44067 44069
spec 20334 20282 20335
subst 44065 30470 30452 44070 44071
= 42488 1
= 42491 20333
refl 30529
law 44075
subst 44074 20432 20282 20470 44076
= 42488 20474
refl 30526
law 44079
subst 44078 20432 20282 20470 44080
subst 44073 30529 30521 44077 44081
spec 25830 20282 25831
subst 44064 30526 30521 44082 44083
subst 44064 30521 30452 44072 44084
refl 44062
law 44086
subst 44063 30518 30452 44085 44087
+ 1 42464
= 42465 44089
refl 44060
law 44091
subst 44090 20432 20282 20470 44092
subst 44061 44062 44040 44088 44093
spec 25846 20282 25847
subst 44039 44060 44040 44094 44095
subst 44039 44040 44035 44059 44096
* 20812 222
= 42533 25844
refl 44098
law 44100
subst 44099 222 20282 20570 44101
* 1 561
= 7290 44103
refl 7217
law 44105
subst 44104 1204 20812 20843 44106
subst 44037 44098 44038 44102 44107
subst 44037 44038 44035 44097 44108
subst 44036 7217 44035 44109 44106
+ 44033 19333
= 42547 1
+ 43820 19333
+ 51 44113
= 42552 216
= 42551 1
+ 112 30579
= 42558 128
= 42557 1
= 42563 1
spec 20317 20282 20323
subst 44120 30470 30452 44070 44121
= 42568 128
refl 30584
law 44124
subst 44123 20591 20283 20595 44125
+ 42154 1
+ 127 128
= 44127 44128
spec 28812 112 28813
spec 44129 19333 44130
subst 44119 30584 30465 44126 44131
subst 44119 30465 30452 44122 44132
refl 44117
law 44134
subst 44118 30579 30452 44133 44135
+ 42155 1
+ 127 44127
= 44137 44138
spec 28812 26640 28813
spec 44139 19333 44140
subst 44116 44117 44042 44136 44141
subst 44116 44042 44034 44054 44142
refl 44114
law 44144
subst 44115 44113 44034 44143 44145
+ 42427 1
+ 51 44137
= 44147 44148
spec 12698 43820 12699
spec 44149 19333 44150
subst 44112 44114 44035 44146 44151
+ 44033 792
= 42600 44147
refl 44153
law 44155
subst 44154 792 19333 19355 44156
= 42422 27859
= 1235 1
+ 43820 51
= 42608 1
+ 26640 51
+ 112 44162
= 42612 128
= 42611 1
+ 112 20521
= 42617 128
refl 44166
law 44168
subst 44167 20521 20282 20528 44169
spec 44129 51 44130
subst 44165 44166 30469 44170 44171
subst 44165 30469 30451 44067 44172
refl 44163
law 44174
subst 44164 44162 30451 44173 44175
spec 44139 51 44140
subst 44161 44163 44046 44176 44177
subst 44161 44046 44033 44049 44178
s 43820
= 1 42608
+ 43820 0
s 44182
= 42635 193
add0 43820
law 44185
refl 44183
law 44187
subst 44184 44182 43820 44186 44188
addS 43820 0
law 44190
subst 44161 44183 44180 44189 44191
refl 44160
law 44193
subst 44181 44160 44180 44192 44194
= 1235 193
refl 9192
law 44197
subst 44196 2704 43820 43929 44198
subst 44159 44180 44160 44195 44199
subst 44159 44160 44033 44179 44200
refl 44029
law 44202
subst 44158 9192 44033 44201 44203
subst 44032 44153 44111 44157 44204
subst 44032 44111 44035 44152 44205
subst 44032 44035 7217 44110 44206
mp 44030 44031 44207
intro 44208
mp 44008 44028 44209
= 42383 1750
imp 44211 89
all 44212
imp 44213 89
imp 19063 44214
imp 42668 44215
spec 42682 222 42696
spec 44216 127 44217
mp 42668 44218 42699
mp 1233 44219 4882
mp 44004 44210 44220
mp 43979 43999 44221
mp 1498 44222 4882
subst 43690 43691 43693 43974 44223
mp 1552 4882 44224
= 665 43677
imp 44226 89
all 44227
imp 44228 89
+ 43682 112
= 739 44230
imp 44231 89
all 44232
imp 44233 89
imp 44234 89
imp 44229 44235
imp 44236 89
+ 9396 9208
+ 43693 51
= 42838 1
+ 51 43697
= 1 1553
= 1553 1
+ 43697 51
= 42844 1
+ 51 43696
+ 112 44246
spec 20317 43696 20323
+ 43696 51
+ 112 44249
= 42854 128
= 42853 1
+ 51 43695
+ 112 44253
spec 20317 43695 20323
+ 43695 51
+ 112 44256
= 42863 128
= 42862 1
+ 112 42548
spec 20317 42159 20323
+ 112 42609
= 42872 128
= 42871 1
+ 512 216
+ 51 4478
= 44265 44266
spec 43720 51 43721
spec 44267 42158 44268
= 42881 4478
= 42880 1
spec 44267 364 44268
= 42888 4478
spec 43806 51 43807
refl 42618
law 44275
subst 44273 12712 12655 44274 44276
spec 43872 51 43877
subst 44271 42618 42479 44277 44278
subst 44271 42479 42438 44272 44279
refl 42614
law 44281
subst 44270 42613 42438 44280 44282
spec 43886 51 43887
subst 44264 42614 42450 44283 44284
subst 44264 42450 42548 44269 44285
refl 44262
law 44287
subst 44263 42609 42548 44286 44288
+ 42008 1
+ 127 43884
= 44290 44291
spec 28812 42159 28813
spec 44292 51 44293
subst 44259 44262 44260 44289 44294
subst 44259 44260 44253 44261 44295
refl 44257
law 44297
subst 44258 44256 44253 44296 44298
+ 42009 1
+ 127 44290
= 44300 44301
spec 28812 43695 28813
spec 44302 51 44303
subst 44252 44257 44254 44299 44304
subst 44252 44254 44246 44255 44305
refl 44250
law 44307
subst 44251 44249 44246 44306 44308
+ 42010 1
+ 127 44300
= 44310 44311
spec 28812 43696 28813
spec 44312 51 44313
subst 44245 44250 44247 44309 44314
subst 44245 44247 44241 44248 44315
= 1553 26176
refl 44239
law 44318
subst 44317 43693 43697 43818 44319
subst 44243 44244 44241 44316 44320
subst 44242 44239 44241 44321 44319
+ 42159 44033
= 42939 1
+ 51 43823
+ 364 44325
= 42943 1
+ 51 43824
= 42947 216
refl 44328
law 44330
subst 44329 43824 43697 43827 44331
spec 44267 43823 44268
subst 44327 44328 44241 44332 44333
+ 42158 44033
+ 364 44335
= 42956 4478
= 42955 1
+ 51 43833
+ 364 44339
= 42962 1
+ 51 43834
= 42966 216
refl 44342
law 44344
subst 44343 43834 43823 43846 44345
spec 44267 43833 44268
subst 44341 44342 44325 44346 44347
+ 364 44033
+ 364 44349
= 42975 4478
= 42974 1
+ 51 43847
= 42980 216
refl 44353
law 44355
subst 44354 43847 43833 43866 44356
spec 44267 43820 44268
subst 44352 44353 44339 44357 44358
refl 44350
law 44360
subst 44351 44349 44339 44359 44361
spec 43872 44033 43877
subst 44338 44350 44340 44362 44363
subst 44338 44340 44325 44348 44364
refl 44336
law 44366
subst 44337 44335 44325 44365 44367
spec 43886 44033 43887
subst 44324 44336 44326 44368 44369
subst 44324 44326 44241 44334 44370
+ 42159 9208
= 43000 43884
= 1251 1
= 1251 26176
refl 9208
law 44376
subst 44375 2704 43820 43929 44377
subst 44374 44160 44033 44179 44378
refl 44372
law 44380
subst 44373 9208 44033 44379 44381
+ 1 1251
= 42838 44383
refl 44238
law 44385
subst 44384 9396 42159 43968 44386
subst 44240 44372 44323 44382 44387
subst 44240 44323 44241 44371 44388
subst 44240 44241 44239 44322 44389
+ 1252 1
= 44391 9396
imp 44392 89
all 44393
imp 44394 89
s 42839
* 44396 690
s 44397
= 7 44398
imp 44399 89
all 44400
imp 44401 89
* 1 44398
+ 44403 5
= 739 44404
imp 44405 89
all 44406
imp 44407 89
imp 44408 89
imp 44402 44409
imp 44410 89
imp 42727 44411
imp 43024 44412
spec 1482 9208 4882
spec 44413 5 44414
= 44391 7290
imp 44416 89
all 44417
imp 44418 89
= 43020 5
imp 44420 89
all 44421
imp 44422 89
imp 44012 44423
imp 43054 44424
= 43025 17
imp 44426 89
all 44427
imp 44428 89
imp 108 43062
imp 44429 44430
all 44431
spec 125 9209 4882
spec 44432 7217 44433
spec 44425 1234 44434
+ 9209 51
= 44436 7217
spec 44417 51 4882
= 43080 1
+ 44034 51
= 43085 1
+ 44033 51
+ 51 44442
= 43090 216
= 43089 1
+ 51 44160
= 43095 216
refl 44446
law 44448
subst 44447 44160 44033 44179 44449
spec 44149 51 44150
subst 44445 44446 44034 44450 44451
refl 44443
law 44453
subst 44444 44442 44034 44452 44454
+ 42428 1
+ 51 44147
= 44456 44457
spec 12698 44033 12699
spec 44458 51 44459
subst 44441 44443 44035 44455 44460
= 43080 26176
= 1252 1
s 44033
= 1 43089
+ 44033 0
s 44466
= 43117 193
add0 44033
law 44469
refl 44467
law 44471
subst 44468 44466 44033 44470 44472
addS 44033 0
law 44474
subst 44445 44467 44464 44473 44475
refl 44442
law 44477
subst 44465 44442 44464 44476 44478
= 1252 193
refl 9209
law 44481
subst 44480 9208 44033 44379 44482
subst 44463 44464 44442 44479 44483
subst 44463 44442 44034 44452 44484
refl 44436
law 44486
subst 44462 9209 44034 44485 44487
subst 44439 44440 44035 44461 44488
subst 44439 44035 7217 44110 44489
mp 44437 44438 44490
intro 44491
mp 44419 44435 44492
mp 44004 44493 44220
mp 44395 44415 44494
mp 1513 44495 4882
subst 44237 44238 44239 44390 44496
mp 1569 4882 44497
= 169 43677
imp 44499 89
all 44500
imp 44501 89
+ 43682 17
= 739 44503
imp 44504 89
all 44505
imp 44506 89
imp 44507 89
imp 44502 44508
imp 44509 89
+ 9396 9225
+ 43693 792
= 43269 1
+ 51 44241
= 1 1570
= 1570 1
+ 43697 19333
= 43275 1
+ 51 44246
+ 112 44519
= 43279 1
+ 51 44247
= 43284 216
refl 44522
law 44524
subst 44523 44247 44241 44248 44525
spec 20317 44246 20323
subst 44521 44522 44514 44526 44527
+ 43696 19333
+ 112 44529
= 43294 128
= 43293 1
+ 51 44253
+ 112 44533
= 43300 1
+ 51 44254
= 43305 216
refl 44536
law 44538
subst 44537 44254 44246 44255 44539
spec 20317 44253 20323
subst 44535 44536 44519 44540 44541
+ 43695 19333
+ 112 44543
= 43315 128
= 43314 1
+ 112 43086
= 43321 1
+ 51 44260
= 43326 216
refl 44549
law 44551
subst 44550 44260 44253 44261 44552
spec 20317 42548 20323
subst 44548 44549 44533 44553 44554
+ 112 42553
= 43336 128
= 43335 1
= 43342 1
= 43347 216
refl 42451
law 44561
subst 44560 42450 42548 44269 44562
spec 44267 42438 44268
subst 44559 42451 43086 44563 44564
= 43357 4478
= 43356 1
= 43362 1
= 43365 216
refl 42480
law 44570
subst 44569 42479 42438 44272 44571
spec 44267 12655 44268
subst 44568 42480 42439 44572 44573
= 43374 4478
= 22203 1
= 22147 216
refl 21546
law 44578
subst 44577 12712 12655 44274 44579
spec 44267 51 44268
subst 44576 21546 21531 44580 44581
refl 42569
law 44583
subst 44575 21595 21531 44582 44584
spec 43872 19333 43877
subst 44567 42569 42564 44585 44586
subst 44567 42564 42439 44574 44587
refl 42560
law 44589
subst 44566 42559 42439 44588 44590
spec 43886 19333 43887
subst 44558 42560 42444 44591 44592
subst 44558 42444 43086 44565 44593
refl 44556
law 44595
subst 44557 42553 43086 44594 44596
spec 44292 19333 44293
subst 44546 44556 44547 44597 44598
subst 44546 44547 44533 44555 44599
refl 44544
law 44601
subst 44545 44543 44533 44600 44602
spec 44302 19333 44303
subst 44532 44544 44534 44603 44604
subst 44532 44534 44519 44542 44605
refl 44530
law 44607
subst 44531 44529 44519 44606 44608
spec 44312 19333 44313
subst 44518 44530 44520 44609 44610
subst 44518 44520 44514 44528 44611
+ 43697 792
= 43407 44310
refl 44613
law 44615
subst 44614 792 19333 19355 44616
= 1570 27859
refl 44512
law 44619
subst 44618 43693 43697 43818 44620
subst 44516 44613 44517 44617 44621
subst 44516 44517 44514 44612 44622
subst 44515 44512 44514 44623 44620
+ 42159 44034
= 43420 1
+ 51 44325
+ 364 44627
= 43424 1
+ 51 44326
= 43428 216
refl 44630
law 44632
subst 44631 44326 44241 44334 44633
spec 44267 44325 44268
subst 44629 44630 44514 44634 44635
+ 42158 44034
+ 364 44637
= 43437 4478
= 43436 1
+ 51 44339
+ 364 44641
= 43443 1
+ 51 44340
= 43447 216
refl 44644
law 44646
subst 44645 44340 44325 44348 44647
spec 44267 44339 44268
subst 44643 44644 44627 44648 44649
+ 364 44034
+ 364 44651
= 43456 4478
= 43455 1
+ 51 44349
= 43461 216
refl 44655
law 44657
subst 44656 44349 44339 44359 44658
spec 44267 44033 44268
subst 44654 44655 44641 44659 44660
refl 44652
law 44662
subst 44653 44651 44641 44661 44663
spec 43872 44034 43877
subst 44640 44652 44642 44664 44665
subst 44640 44642 44627 44650 44666
refl 44638
law 44668
subst 44639 44637 44627 44667 44669
spec 43886 44034 43887
subst 44626 44638 44628 44670 44671
subst 44626 44628 44514 44636 44672
+ 42159 9225
= 43481 43884
= 1268 1
+ 43820 792
= 43485 44137
refl 44677
law 44679
subst 44678 792 19333 19355 44680
= 1268 27859
refl 9225
law 44683
subst 44682 2704 43820 43929 44684
subst 44676 44677 44113 44681 44685
subst 44676 44113 44034 44143 44686
refl 44674
law 44688
subst 44675 9225 44034 44687 44689
+ 1 1268
= 43269 44691
refl 44511
law 44693
subst 44692 9396 42159 43968 44694
subst 44513 44674 44625 44690 44695
subst 44513 44625 44514 44673 44696
subst 44513 44514 44512 44624 44697
+ 1269 1
= 44699 9396
imp 44700 89
all 44701
imp 44702 89
s 43270
* 44704 690
s 44705
= 7 44706
imp 44707 89
all 44708
imp 44709 89
* 1 44706
+ 44711 5
= 739 44712
imp 44713 89
all 44714
imp 44715 89
imp 44716 89
imp 44710 44717
imp 44718 89
imp 34600 44719
imp 43512 44720
spec 1482 9225 4882
spec 44721 1 44722
= 44699 7290
imp 44724 89
all 44725
imp 44726 89
= 43508 5
imp 44728 89
all 44729
imp 44730 89
imp 44012 44731
imp 43542 44732
= 43513 17
imp 44734 89
all 44735
imp 44736 89
imp 108 43550
imp 44737 44738
all 44739
spec 125 9226 4882
spec 44740 7217 44741
spec 44733 1234 44742
+ 9226 0
= 44744 7217
spec 44725 0 4882
= 43568 1
+ 44035 0
add0 44035
law 44749
= 43568 32478
= 1269 1
s 44034
= 1 43085
+ 44034 0
s 44755
= 43581 193
add0 44034
law 44758
refl 44756
law 44760
subst 44757 44755 44034 44759 44761
addS 44034 0
law 44763
subst 44441 44756 44753 44762 44764
refl 44440
law 44766
subst 44754 44440 44753 44765 44767
= 1269 193
refl 9226
law 44770
subst 44769 9225 44034 44687 44771
subst 44752 44753 44440 44768 44772
subst 44752 44440 44035 44461 44773
refl 44744
law 44775
subst 44751 9226 44035 44774 44776
subst 44747 44748 44035 44750 44777
subst 44747 44035 7217 44110 44778
mp 44745 44746 44779
intro 44780
mp 44727 44743 44781
mp 44004 44782 44220
mp 44703 44723 44783
mp 1528 44784 4882
subst 44510 44511 44512 44698 44785
mp 1586 44498 44786
intro 44787
mp 1589 44225 44788
intro 44789
intro 44790
mp 1528 4882 4882
intro 44792
intro 44793
mp 1530 4882 44794
intro 44795
dne 44796
mp 1528 44791 44797
intro 44798
mp 1513 4882 4882
intro 44800
intro 44801
mp 1530 4882 44802
intro 44803
dne 44804
mp 1513 44799 44805
intro 44806
mp 1531 4882 4882
intro 44808
intro 44809
mp 1533 4882 44810
intro 44811
dne 44812
mp 1531 44807 44813
intro 44814
mp 1498 4882 4882
intro 44816
intro 44817
mp 1533 4882 44818
intro 44819
dne 44820
mp 1498 44815 44821
intro 44822
mp 1534 44823 4882
intro 44824
intro 44825
intro 44826
gen 44827
gen 44828
gen 44829
gen 44830
gen 44831
gen 44832
gen 44833
gen 44834
gen 44835
gen 44836
mp 1605 43675 44837
intro 44838
imp 1373 89
imp 1391 44840
imp 44841 89
imp 44842 89
all 44843
imp 44844 89
imp 44845 89
all 44846
* 1620 5
s 44848
= 665 44849
imp 44850 89
all 44851
imp 44852 89
* 1 44849
+ 44854 112
= 17 44855
imp 44856 89
all 44857
imp 44858 89
imp 44859 89
imp 44853 44860
imp 44861 89
imp 36234 7508
all 44863
all 44864
imp 44865 89
imp 44862 44866
imp 44867 89
imp 44868 89
all 44869
imp 44870 89
imp 44871 89
all 44872
imp 44873 89
imp 10131 89
imp 679 44875
imp 44876 89
imp 44877 89
all 44878
imp 44879 89
imp 44880 89
all 44881
imp 44882 89
all 44883
= 2085 692
imp 44885 89
all 44886
imp 44887 89
imp 44888 89
imp 689 44889
imp 44890 89
imp 44891 264
imp 683 44892
all 44893
all 44894
imp 44895 89
imp 679 44896
imp 44897 89
imp 44898 89
all 44899
imp 44900 89
imp 44901 89
all 44902
imp 44903 89
all 44904
all 44905
spec 715 364 4882
spec 44906 127 44907
spec 44884 2704 44908
spec 44874 17 44909
= 1619 44849
imp 44911 89
all 44912
imp 44913 89
+ 44854 512
= 17 44915
imp 44916 89
all 44917
imp 44918 89
imp 44919 89
imp 44914 44920
imp 44921 89
* 1637 5
s 44923
= 1374 44924
imp 44925 89
all 44926
imp 44927 89
* 1 44924
+ 44929 364
= 17 44930
imp 44931 89
all 44932
imp 44933 89
imp 44934 89
imp 44928 44935
imp 44936 89
* 1654 5
s 44938
= 562 44939
imp 44940 89
all 44941
imp 44942 89
* 1 44939
+ 44944 127
= 17 44945
imp 44946 89
all 44947
imp 44948 89
imp 44949 89
imp 44943 44950
imp 44951 89
imp 44952 89
imp 44937 44953
imp 44954 89
imp 44955 89
imp 44922 44956
imp 44957 89
imp 44958 89
imp 44865 44959
imp 44960 89
imp 44961 89
all 44962
imp 44963 89
imp 44964 89
all 44965
imp 44966 89
imp 33472 10128
all 44968
all 44969
= 2078 11968
imp 44971 89
all 44972
imp 44973 89
+ 11973 519
= 17 44975
imp 44976 89
all 44977
imp 44978 89
imp 44979 89
imp 44974 44980
imp 44981 89
= 1619 11985
imp 44983 89
all 44984
imp 44985 89
+ 11990 512
= 17 44987
imp 44988 89
all 44989
imp 44990 89
imp 44991 89
imp 44986 44992
imp 44993 89
= 1374 12002
imp 44995 89
all 44996
imp 44997 89
+ 12007 364
= 17 44999
imp 45000 89
all 45001
imp 45002 89
imp 45003 89
imp 44998 45004
imp 45005 89
imp 45006 89
imp 44994 45007
imp 45008 89
imp 45009 89
imp 44982 45010
imp 45011 89
imp 45012 89
imp 44970 45013
imp 45014 89
imp 45015 89
all 45016
imp 45017 89
imp 45018 89
all 45019
imp 45020 89
= 169 12251
imp 45022 89
all 45023
imp 45024 89
imp 45025 10447
all 45026
all 45027
imp 45028 89
imp 44994 45029
imp 45030 89
imp 45031 89
all 45032
imp 45033 89
imp 45034 89
all 45035
* 12137 5
s 45037
= 665 45038
imp 45039 89
all 45040
imp 45041 89
* 1 45038
+ 45043 112
= 17 45044
imp 45045 89
all 45046
imp 45047 89
imp 45048 89
imp 45042 45049
imp 45050 89
= 169 12367
imp 45052 89
all 45053
imp 45054 89
imp 45055 7213
all 45056
all 45057
imp 45058 89
imp 45051 45059
imp 45060 89
imp 45061 89
all 45062
imp 45063 89
imp 45064 89
all 45065
imp 45066 89
imp 6410 264
imp 683 45068
all 45069
all 45070
imp 45071 89
imp 679 45072
imp 45073 89
imp 45074 89
all 45075
imp 45076 89
imp 45077 89
all 45078
imp 45079 89
all 45080
all 45081
spec 715 5 4882
spec 45082 1 45083
spec 713 9413 45084
spec 45067 112 45085
imp 33480 10146
all 45087
all 45088
* 12120 5
s 45090
= 4099 45091
imp 45092 89
all 45093
imp 45094 89
* 1 45091
+ 45096 690
= 17 45097
imp 45098 89
all 45099
imp 45100 89
imp 45101 89
imp 45095 45102
imp 45103 89
= 2078 45038
imp 45105 89
all 45106
imp 45107 89
+ 45043 519
= 17 45109
imp 45110 89
all 45111
imp 45112 89
imp 45113 89
imp 45108 45114
imp 45115 89
* 12154 5
s 45117
= 1619 45118
imp 45119 89
all 45120
imp 45121 89
* 1 45118
+ 45123 512
= 17 45124
imp 45125 89
all 45126
imp 45127 89
imp 45128 89
imp 45122 45129
imp 45130 89
imp 45131 89
imp 45116 45132
imp 45133 89
imp 45134 89
imp 45104 45135
imp 45136 89
imp 45137 89
imp 45089 45138
imp 45139 89
imp 45140 89
all 45141
imp 45142 89
imp 45143 89
all 45144
imp 45145 89
imp 33594 10172
all 45147
all 45148
* 12235 5
s 45150
= 4484 45151
imp 45152 89
all 45153
imp 45154 89
* 1 45151
+ 45156 739
= 17 45157
imp 45158 89
all 45159
imp 45160 89
imp 45161 89
imp 45155 45162
imp 45163 89
* 12252 5
s 45165
= 4099 45166
imp 45167 89
all 45168
imp 45169 89
* 1 45166
+ 45171 690
= 17 45172
imp 45173 89
all 45174
imp 45175 89
imp 45176 89
imp 45170 45177
imp 45178 89
* 12269 5
s 45180
= 2078 45181
imp 45182 89
all 45183
imp 45184 89
* 1 45181
+ 45186 519
= 17 45187
imp 45188 89
all 45189
imp 45190 89
imp 45191 89
imp 45185 45192
imp 45193 89
imp 45194 89
imp 45179 45195
imp 45196 89
imp 45197 89
imp 45164 45198
imp 45199 89
imp 45200 89
imp 45149 45201
imp 45202 89
imp 45203 89
all 45204
imp 45205 89
imp 45206 89
all 45207
imp 45208 89
= 169 35479
imp 45210 89
all 45211
imp 45212 89
imp 45213 10447
all 45214
all 45215
imp 45216 89
imp 45194 45217
imp 45218 89
imp 45219 89
all 45220
imp 45221 89
imp 45222 89
all 45223
* 12385 5
s 45225
= 665 45226
imp 45227 89
all 45228
imp 45229 89
* 1 45226
+ 45231 112
= 17 45232
imp 45233 89
all 45234
imp 45235 89
imp 45236 89
imp 45230 45237
imp 45238 89
= 169 35589
imp 45240 89
all 45241
imp 45242 89
imp 45243 7213
all 45244
all 45245
imp 45246 89
imp 45239 45247
imp 45248 89
imp 45249 89
all 45250
imp 45251 89
imp 45252 89
all 45253
imp 45254 89
spec 713 1653 45084
spec 45255 127 45256
imp 13853 264
imp 33709 45258
all 45259
all 45260
* 12351 5
s 45262
= 4528 45263
imp 45264 89
all 45265
imp 45266 89
* 1 45263
+ 45268 1154
= 17 45269
imp 45270 89
all 45271
imp 45272 89
imp 45273 89
imp 45267 45274
imp 45275 89
* 12368 5
s 45277
= 4484 45278
imp 45279 89
all 45280
imp 45281 89
* 1 45278
+ 45283 739
= 17 45284
imp 45285 89
all 45286
imp 45287 89
imp 45288 89
imp 45282 45289
imp 45290 89
= 4099 45226
imp 45292 89
all 45293
imp 45294 89
+ 45231 690
= 17 45296
imp 45297 89
all 45298
imp 45299 89
imp 45300 89
imp 45295 45301
imp 45302 89
imp 45303 89
imp 45291 45304
imp 45305 89
imp 45306 89
imp 45276 45307
imp 45308 89
imp 45309 89
imp 45261 45310
imp 45311 89
imp 45312 89
all 45313
imp 45314 89
imp 45315 89
all 45316
imp 45317 89
imp 14286 264
imp 33795 45319
all 45320
all 45321
* 35446 5
s 45323
= 10243 45324
imp 45325 89
all 45326
imp 45327 89
* 1 45324
+ 45329 1216
= 17 45330
imp 45331 89
all 45332
imp 45333 89
imp 45334 89
imp 45328 45335
imp 45336 89
* 35463 5
s 45338
= 4528 45339
imp 45340 89
all 45341
imp 45342 89
* 1 45339
+ 45344 1154
= 17 45345
imp 45346 89
all 45347
imp 45348 89
imp 45349 89
imp 45343 45350
imp 45351 89
* 35480 5
s 45353
= 4484 45354
imp 45355 89
all 45356
imp 45357 89
* 1 45354
+ 45359 739
= 17 45360
imp 45361 89
all 45362
imp 45363 89
imp 45364 89
imp 45358 45365
imp 45366 89
imp 45367 89
imp 45352 45368
imp 45369 89
imp 45370 89
imp 45337 45371
imp 45372 89
imp 45373 89
imp 45322 45374
imp 45375 89
imp 45376 89
all 45377
imp 45378 89
imp 45379 89
all 45380
imp 45381 89
= 364 257
imp 45383 89
all 45384
imp 45385 89
imp 45386 89
imp 246 45387
imp 45388 89
imp 13853 45389
imp 33709 45390
all 45391
all 45392
= 112 45269
imp 45394 89
all 45395
imp 45396 89
imp 45397 89
imp 45267 45398
imp 45399 89
= 112 45284
imp 45401 89
all 45402
imp 45403 89
imp 45404 89
imp 45282 45405
imp 45406 89
= 112 45296
imp 45408 89
all 45409
imp 45410 89
imp 45411 89
imp 45295 45412
imp 45413 89
imp 45414 89
imp 45407 45415
imp 45416 89
imp 45417 89
imp 45400 45418
imp 45419 89
imp 45420 89
imp 45393 45421
imp 45422 89
imp 45423 89
all 45424
imp 45425 89
spec 45380 5 4882
spec 45424 1 4882
= 665 35589
imp 45429 89
all 45430
imp 45431 89
* 222 512
s 45433
= 7 45434
imp 45435 89
all 45436
imp 45437 89
* 1 45434
+ 45439 5
= 519 45440
imp 45441 89
all 45442
imp 45443 89
imp 45444 89
imp 45438 45445
imp 45446 89
imp 45447 624
imp 45432 45448
= 169 35696
imp 45450 89
all 45451
imp 45452 89
imp 45453 11352
all 45454
spec 45455 5 4882
spec 45449 1 45456
+ 33590 1
= 45458 35479
imp 45459 89
all 45460
imp 45461 89
= 665 33705
imp 45463 89
all 45464
imp 45465 89
+ 33705 1
= 45467 5
imp 45468 89
all 45469
imp 45470 89
imp 45471 16804
imp 45466 45472
all 19055
spec 125 6 4882
spec 45474 12350 45475
spec 45473 12384 45476
mp 33594 45477 4882
= 12384 12384
spec 45460 792 4882
refl 12384
law 45481
mp 45479 45480 45482
intro 45483
mp 45462 45478 45484
mp 45213 45457 45485
= 169 35462
imp 45487 89
all 45488
imp 45489 89
= 665 35572
imp 45491 89
all 45492
imp 45493 89
* 222 690
s 45495
= 7 45496
imp 45497 89
all 45498
imp 45499 89
* 1 45496
+ 45501 5
= 739 45502
imp 45503 89
all 45504
imp 45505 89
imp 45506 89
imp 45500 45507
imp 45508 89
imp 45509 45447
imp 45494 45510
= 169 35679
imp 45512 89
all 45513
imp 45514 89
imp 45515 3127
all 45516
spec 45517 5 4882
spec 45511 1 45518
= 45458 35462
imp 45520 89
all 45521
imp 45522 89
spec 45473 12367 45476
mp 33594 45524 4882
= 12367 12367
spec 45521 51 4882
refl 12367
law 45528
mp 45526 45527 45529
intro 45530
mp 45523 45525 45531
mp 45490 45519 45532
* 222 2402
s 45534
= 7 45535
imp 45536 89
all 45537
imp 45538 89
* 1 45535
+ 45540 5
= 2880 45541
imp 45542 89
all 45543
imp 45544 89
imp 45545 89
imp 45539 45546
imp 45547 89
imp 45548 45509
imp 45466 45549
imp 14286 1163
imp 33795 45551
all 45552
spec 45553 5 4882
spec 45550 1 45554
mp 33594 45555 4882
mp 9677 45556 4882
mp 699 45533 45557
mp 2748 45486 45558
intro 45559
intro 45560
gen 45561
gen 45562
mp 45149 4882 45563
= 4484 12292
imp 45565 89
all 45566
imp 45567 89
+ 12297 739
= 127 45569
imp 45570 89
all 45571
imp 45572 89
imp 45573 89
imp 45568 45574
imp 45575 89
+ 12235 1
= 45577 12268
imp 45578 89
all 45579
imp 45580 89
+ 12351 1
= 45582 12384
imp 45583 89
all 45584
imp 45585 89
= 7 12408
imp 45587 89
all 45588
imp 45589 89
+ 12413 5
= 364 45591
imp 45592 89
all 45593
imp 45594 89
imp 45595 89
imp 45590 45596
imp 45597 89
* 12351 17
s 45599
= 7 45600
imp 45601 89
all 45602
imp 45603 89
* 1 45600
+ 45605 5
= 112 45606
imp 45607 89
all 45608
imp 45609 89
imp 45610 89
imp 45604 45611
imp 45612 89
imp 45598 45613
imp 45586 45614
spec 45215 12119 4882
spec 45615 690 45616
+ 12120 51
= 45618 12153
spec 45579 51 4882
+ 12235 51
= 45621 1
+ 739 739
+ 739 45623
+ 51 45624
+ 51 45625
= 1 12268
= 12268 1
+ 45624 19333
+ 1154 1154
+ 1154 45630
+ 45631 19333
= 45632 1
+ 51 45623
+ 51 45634
+ 739 45635
+ 51 45630
+ 51 45637
+ 1154 45638
= 45639 1
+ 739 45634
+ 51 45641
+ 1154 45637
+ 51 45643
= 45644 216
+ 1154 216
+ 51 19849
= 45646 45647
+ 1216 8
+ 5 19890
= 45649 45650
all 45651
spec 34 739 4882
spec 45652 51 45653
spec 45648 45623 45654
refl 45642
law 45656
subst 45645 45641 45625 45655 45657
spec 45648 45634 45654
subst 45640 45642 45626 45658 45659
+ 45623 19333
+ 739 45661
+ 45630 19333
+ 1154 45663
= 45664 19849
= 45663 1
+ 739 22754
+ 51 1154
+ 51 45668
+ 1154 45669
= 45670 1
+ 739 22753
+ 51 45672
+ 1154 45668
+ 51 45674
= 45675 216
spec 45648 739 45654
refl 45673
law 45678
subst 45676 45672 45634 45677 45679
spec 45648 22753 45654
subst 45671 45673 45635 45680 45681
+ 739 22827
+ 1154 19333
+ 1154 45684
= 45685 19849
= 45684 1
+ 1154 51
+ 51 45688
= 45689 216
+ 1 1154
= 19849 45691
spec 15 739 4882
spec 45692 51 45693
refl 22770
law 45695
subst 45690 22769 22753 45694 45696
spec 45648 51 45654
subst 45687 22770 22754 45697 45698
refl 45683
law 45700
subst 45686 22827 22754 45699 45701
+ 45630 1
+ 1154 19849
= 45703 45704
+ 1216 5
+ 45706 1
= 45707 45649
all 45708
spec 23 739 4882
spec 45709 739 45710
spec 45705 19333 45711
subst 45666 45683 45667 45702 45712
subst 45666 45667 45635 45682 45713
refl 45662
law 45715
subst 45665 45661 45635 45714 45716
+ 45631 1
+ 1154 45703
= 45718 45719
spec 45709 45623 45710
spec 45720 19333 45721
subst 45633 45662 45636 45717 45722
subst 45633 45636 45626 45660 45723
+ 45624 792
+ 45631 792
= 45726 45718
refl 45725
law 45728
subst 45727 792 19333 19355 45729
= 12268 27859
= 12234 1
* 20812 739
* 20812 1154
= 45734 1
* 51 739
* 19333 739
+ 45736 45737
* 51 1154
* 19333 1154
+ 45739 45740
= 45741 1
+ 739 45737
+ 1154 45740
= 45744 19849
= 45740 1
+ 45736 45736
+ 45739 45739
= 45748 1
+ 739 45736
+ 1154 45739
= 45751 19849
spec 56 739 4882
refl 45750
law 45754
subst 45752 45736 739 45753 45755
+ 1 45739
= 45748 45757
refl 45747
law 45759
subst 45758 45736 739 45753 45760
subst 45749 45750 45623 45756 45761
spec 25830 739 25831
subst 45746 45747 45623 45762 45763
refl 45743
law 45765
subst 45745 45737 45623 45764 45766
+ 1 45740
= 45741 45768
refl 45738
law 45770
subst 45769 45736 739 45753 45771
subst 45742 45743 45624 45767 45772
spec 25846 739 25847
subst 45735 45738 45624 45773 45774
* 1 1154
= 12234 45776
refl 12119
law 45778
subst 45777 1204 20812 20843 45779
subst 45732 45733 45624 45775 45780
refl 12153
law 45782
subst 45731 12119 45624 45781 45783
subst 45628 45725 45629 45730 45784
subst 45628 45629 45626 45724 45785
subst 45627 12153 45626 45786 45783
+ 45625 51
+ 51 45631
+ 45789 51
= 45790 1
+ 45624 51
+ 51 45792
+ 45631 51
+ 51 45794
= 45795 216
= 45794 1
+ 45623 51
+ 739 45798
+ 45630 51
+ 1154 45800
= 45801 19849
= 45800 1
+ 739 22769
+ 1154 45688
= 45805 19849
refl 45804
law 45807
subst 45806 22769 22753 45694 45808
spec 45705 51 45711
subst 45803 45804 45672 45809 45810
subst 45803 45672 45634 45677 45811
refl 45799
law 45813
subst 45802 45798 45634 45812 45814
spec 45720 51 45721
subst 45797 45799 45641 45815 45816
subst 45797 45641 45625 45655 45817
refl 45793
law 45819
subst 45796 45792 45625 45818 45820
+ 45789 1
+ 51 45718
= 45822 45823
spec 12698 45624 12699
spec 45824 51 45825
subst 45791 45793 45626 45821 45826
= 45621 26176
= 12235 1
s 45624
= 1 45794
+ 45624 0
s 45832
+ 45631 0
s 45834
= 45835 193
add0 45624
law 45837
refl 45833
law 45839
subst 45836 45832 45624 45838 45840
addS 45624 0
law 45842
subst 45797 45833 45830 45841 45843
refl 45792
law 45845
subst 45831 45792 45830 45844 45846
= 12235 193
refl 12120
law 45849
subst 45848 12119 45624 45781 45850
subst 45829 45830 45792 45847 45851
subst 45829 45792 45625 45818 45852
refl 45618
law 45854
subst 45828 12120 45625 45853 45855
subst 45622 45788 45626 45827 45856
subst 45622 45626 12153 45787 45857
mp 45619 45620 45858
intro 45859
mp 45581 45617 45860
= 4484 12237
imp 45862 89
all 45863
imp 45864 89
+ 12242 739
= 512 45866
imp 45867 89
all 45868
imp 45869 89
imp 45870 89
imp 45865 45871
imp 45872 89
= 45577 12251
imp 45874 89
all 45875
imp 45876 89
= 45582 12367
imp 45878 89
all 45879
imp 45880 89
= 7 12353
imp 45882 89
all 45883
imp 45884 89
+ 12358 5
= 519 45886
imp 45887 89
all 45888
imp 45889 89
imp 45890 89
imp 45885 45891
imp 45892 89
imp 45893 45598
imp 45881 45894
imp 45490 11352
all 45896
spec 45897 12119 4882
spec 45895 690 45898
= 12120 12136
= 45582 5
imp 45901 89
all 45902
imp 45903 89
imp 45829 45904
spec 110 12120 4882
spec 45905 12136 45906
= 1 12251
= 12251 1
= 12251 26176
refl 12136
law 45911
subst 45910 12119 45624 45781 45912
subst 45909 45792 45625 45818 45913
subst 45908 12136 45625 45914 45912
subst 45829 45625 12136 45915 45853
mp 45900 45907 45916
mp 45877 45899 45917
mp 45873 45918 4882
mp 45576 45861 45919
mp 45164 4882 45920
= 4099 12307
imp 45922 89
all 45923
imp 45924 89
+ 12312 690
= 127 45926
imp 45927 89
all 45928
imp 45929 89
imp 45930 89
imp 45925 45931
imp 45932 89
+ 12252 1
= 45934 12268
imp 45935 89
all 45936
imp 45937 89
+ 12368 1
= 45939 12384
imp 45940 89
all 45941
imp 45942 89
= 7 12423
imp 45944 89
all 45945
imp 45946 89
+ 12428 5
= 364 45948
imp 45949 89
all 45950
imp 45951 89
imp 45952 89
imp 45947 45953
imp 45954 89
* 12368 17
s 45956
= 7 45957
imp 45958 89
all 45959
imp 45960 89
* 1 45957
+ 45962 5
= 112 45963
imp 45964 89
all 45965
imp 45966 89
imp 45967 89
imp 45961 45968
imp 45969 89
imp 45955 45970
imp 45943 45971
spec 45215 12136 4882
spec 45972 519 45973
= 12137 12153
= 12252 1
= 45939 5
imp 45977 89
all 45978
imp 45979 89
imp 45976 45980
spec 110 12137 4882
spec 45981 12153 45982
s 45625
= 1 45790
+ 45625 0
s 45986
+ 45789 0
s 45988
= 45989 193
add0 45625
law 45991
refl 45987
law 45993
subst 45990 45986 45625 45992 45994
addS 45625 0
law 45996
subst 45791 45987 45984 45995 45997
refl 45788
law 45999
subst 45985 45788 45984 45998 46000
= 12252 193
refl 12137
law 46003
subst 46002 12136 45625 45914 46004
subst 45976 45984 45788 46001 46005
subst 45976 45788 45626 45827 46006
subst 45976 45626 12153 45787 46007
mp 45975 45983 46008
mp 45938 45974 46009
mp 45933 46010 4882
mp 45179 4882 46011
mp 45194 46012 4882
intro 46013
mp 45197 45921 46014
intro 46015
mp 45200 45564 46016
intro 46017
mp 45203 45428 46018
intro 46019
mp 45426 45427 46020
intro 46021
intro 46022
mp 45216 4882 4882
intro 46024
intro 46025
mp 45218 4882 46026
intro 46027
dne 46028
mp 45216 46023 46029
intro 46030
mp 45194 4882 4882
intro 46032
intro 46033
mp 45218 4882 46034
intro 46035
dne 46036
mp 45194 46031 46037
intro 46038
mp 45219 46039 4882
mp 45382 4882 46040
intro 46041
gen 46042
mp 45221 4882 46043
intro 46044
dne 46045
mp 45318 4882 46046
intro 46047
gen 46048
mp 45224 45257 46049
intro 46050
dne 46051
intro 46052
mp 45028 4882 4882
intro 46054
intro 46055
mp 45030 4882 46056
intro 46057
dne 46058
mp 45028 46053 46059
intro 46060
mp 44994 4882 4882
intro 46062
intro 46063
mp 45030 4882 46064
intro 46065
dne 46066
mp 44994 46061 46067
intro 46068
mp 45031 46069 4882
mp 45209 4882 46070
intro 46071
gen 46072
mp 45033 4882 46073
intro 46074
dne 46075
mp 45146 4882 46076
intro 46077
gen 46078
mp 45036 45086 46079
intro 46080
dne 46081
intro 46082
mp 1373 4882 4882
intro 46084
intro 46085
mp 44841 4882 46086
intro 46087
dne 46088
mp 1373 46083 46089
intro 46090
mp 1391 4882 4882
intro 46092
intro 46093
mp 44841 4882 46094
intro 46095
dne 46096
mp 1391 46091 46097
intro 46098
mp 44842 46099 4882
mp 45021 4882 46100
intro 46101
gen 46102
mp 44844 4882 46103
intro 46104
dne 46105
mp 44967 4882 46106
intro 46107
gen 46108
mp 44847 44910 46109
intro 46110
dne 46111
gen 46112
gen 46113
gen 46114
gen 46115
gen 46116
gen 46117
mp 1446 44839 46118
intro 46119
= 7 39037
imp 46121 89
all 46122
imp 46123 89
+ 39042 5
= 690 46125
imp 46126 89
all 46127
imp 46128 89
imp 46129 89
imp 46124 46130
imp 46131 89
= 7 38866
imp 46133 89
all 46134
imp 46135 89
+ 38871 5
= 1154 46137
imp 46138 89
all 46139
imp 46140 89
imp 46141 89
imp 46136 46142
imp 46143 89
imp 46132 46144
imp 42356 46145
imp 38383 46146
imp 748 1225
imp 1209 46148
imp 38488 46149
all 46150
imp 511 33473
all 46152
all 46153
imp 1163 1462
imp 756 46155
imp 46154 46156
all 46157
all 46158
= 2085 521
imp 46160 89
all 46161
imp 46162 89
imp 46163 89
imp 518 46164
imp 46165 89
imp 13853 46166
imp 511 46167
all 46168
all 46169
= 1216 643
imp 46171 89
all 46172
imp 46173 89
imp 46174 89
imp 641 46175
imp 46176 89
imp 46177 8695
imp 756 46178
imp 46170 46179
all 46180
all 46181
all 46182
imp 14286 528
imp 511 46184
all 46185
all 46186
imp 763 9677
imp 756 46188
imp 46187 46189
all 46190
all 46191
all 46192
all 46193
= 8314 741
imp 46195 89
all 46196
imp 46197 89
imp 46198 89
imp 738 46199
imp 46200 89
imp 46201 528
imp 511 46202
all 46203
all 46204
= 2880 521
imp 46206 89
all 46207
imp 46208 89
imp 46209 89
imp 518 46210
imp 46211 89
imp 763 46212
imp 756 46213
imp 46205 46214
all 46215
all 46216
all 46217
all 46218
all 46219
spec 772 690 4882
spec 46220 519 46221
spec 46194 512 46222
spec 46183 364 46223
spec 46159 1234 46224
spec 46151 2704 46225
spec 46147 17 46226
mp 1229 46227 4882
mp 43979 46228 44221
mp 1305 46229 4882
mp 1250 4882 46230
= 7 39052
imp 46232 89
all 46233
imp 46234 89
+ 39057 5
= 690 46236
imp 46237 89
all 46238
imp 46239 89
imp 46240 89
imp 46235 46241
imp 46242 89
= 7 38881
imp 46244 89
all 46245
imp 46246 89
+ 38886 5
= 1154 46248
imp 46249 89
all 46250
imp 46251 89
imp 46252 89
imp 46247 46253
imp 46254 89
imp 46243 46255
imp 43024 46256
imp 38383 46257
spec 46151 9208 46225
spec 46258 5 46259
mp 1229 46260 4882
mp 44395 46261 44494
mp 1320 46262 4882
mp 1267 4882 46263
imp 39080 38909
imp 43512 46265
imp 38383 46266
spec 46151 9225 46225
spec 46267 1 46268
mp 1229 46269 4882
mp 44703 46270 44783
mp 1335 46271 4882
mp 1284 46264 46272
intro 46273
mp 1287 46231 46274
intro 46275
intro 46276
mp 1335 4882 4882
intro 46278
intro 46279
mp 1337 4882 46280
intro 46281
dne 46282
mp 1335 46277 46283
intro 46284
mp 1320 4882 4882
intro 46286
intro 46287
mp 1337 4882 46288
intro 46289
dne 46290
mp 1320 46285 46291
intro 46292
mp 1338 4882 4882
intro 46294
intro 46295
mp 1340 4882 46296
intro 46297
dne 46298
mp 1338 46293 46299
intro 46300
mp 1305 4882 4882
intro 46302
intro 46303
mp 1340 4882 46304
intro 46305
dne 46306
mp 1305 46301 46307
intro 46308
mp 1341 46309 4882
intro 46310
intro 46311
intro 46312
gen 46313
gen 46314
gen 46315
gen 46316
gen 46317
gen 46318
gen 46319
gen 46320
gen 46321
mp 1365 46120 46322
intro 46323
imp 46144 46132
imp 42356 46325
spec 1228 2704 4882
spec 46326 17 46327
mp 43979 46328 44221
mp 1250 46329 4882
mp 1305 4882 46330
imp 46255 46243
imp 43024 46332
spec 1228 9208 4882
spec 46333 5 46334
mp 44395 46335 44494
mp 1267 46336 4882
mp 1320 4882 46337
imp 38909 39080
imp 43512 46339
spec 1228 9225 4882
spec 46340 1 46341
mp 44703 46342 44783
mp 1284 46343 4882
mp 1335 46338 46344
intro 46345
mp 1338 46331 46346
intro 46347
intro 46348
mp 1284 4882 4882
intro 46350
intro 46351
mp 1286 4882 46352
intro 46353
dne 46354
mp 1284 46349 46355
intro 46356
mp 1267 4882 4882
intro 46358
intro 46359
mp 1286 4882 46360
intro 46361
dne 46362
mp 1267 46357 46363
intro 46364
mp 1287 4882 4882
intro 46366
intro 46367
mp 1289 4882 46368
intro 46369
dne 46370
mp 1287 46365 46371
intro 46372
mp 1250 4882 4882
intro 46374
intro 46375
mp 1289 4882 46376
intro 46377
dne 46378
mp 1250 46373 46379
intro 46380
mp 1290 46381 4882
intro 46382
intro 46383
intro 46384
gen 46385
gen 46386
gen 46387
gen 46388
gen 46389
gen 46390
gen 46391
gen 46392
gen 46393
mp 1353 46324 46394
intro 46395
= 169 563
imp 46397 89
all 46398
imp 46399 89
imp 46400 1185
all 46401
all 46402
imp 46403 89
imp 1167 46404
imp 46405 89
imp 46406 89
all 46407
imp 46408 89
imp 46409 89
all 46410
imp 46411 89
imp 1197 46412
all 46413
imp 511 7361
all 46415
all 46416
* 32558 112
s 46418
= 7 46419
imp 46420 89
all 46421
imp 46422 89
* 1 46419
+ 46424 5
= 127 46425
imp 46426 89
all 46427
imp 46428 89
imp 46429 89
imp 46423 46430
imp 46431 89
imp 528 46432
imp 812 46433
all 46434
all 46435
imp 46436 89
imp 46417 46437
imp 46438 89
imp 46439 89
all 46440
imp 46441 89
imp 46442 89
all 46443
imp 46444 89
ind 1197
= 690 257
imp 46447 89
all 46448
imp 46449 89
imp 46450 89
imp 246 46451
imp 46452 89
imp 699 46453
imp 17793 46454
all 46455
all 46456
* 721 112
s 46458
= 7 46459
imp 46460 89
all 46461
imp 46462 89
* 1 46459
+ 46464 5
= 690 46465
imp 46466 89
all 46467
imp 46468 89
imp 46469 89
imp 46463 46470
imp 46471 89
imp 2748 46472
imp 812 46473
all 46474
all 46475
imp 46476 89
imp 46457 46477
imp 46478 89
imp 46479 89
all 46480
imp 46481 89
spec 46443 127 4882
imp 528 528
imp 756 46484
all 46485
all 46486
* 4065 512
s 46488
= 7 46489
imp 46490 89
all 46491
imp 46492 89
* 1 46489
+ 46494 5
= 519 46495
imp 46496 89
all 46497
imp 46498 89
imp 46499 89
imp 46493 46500
imp 46501 89
imp 763 46502
imp 812 46503
all 46504
all 46505
imp 46506 89
imp 46487 46507
imp 46508 89
spec 46480 112 4882
intro 4882
intro 46511
gen 46512
gen 46513
mp 46487 4882 46514
= 169 17
imp 46516 89
all 46517
imp 46518 89
spec 181 5 4882
= 2 17
imp 46521 89
all 46522
imp 46523 89
imp 97 16804
imp 30918 46525
spec 45474 0 45475
spec 46526 5 46527
mp 812 46528 4882
spec 97 5 4882
mp 46524 46529 46530
mp 46519 46520 46531
intro 46532
dne 46533
intro 46534
intro 46535
gen 46536
gen 46537
mp 46506 46515 46538
intro 46539
mp 46509 46510 46540
intro 46541
mp 46482 46483 46542
intro 46543
mp 46445 46446 46544
imp 919 7508
all 46546
all 46547
* 12846 112
s 46549
= 7 46550
imp 46551 89
all 46552
imp 46553 89
* 1 46550
+ 46555 5
= 127 46556
imp 46557 89
all 46558
imp 46559 89
imp 46560 89
imp 46554 46561
imp 46562 89
imp 748 46563
imp 868 46564
all 46565
all 46566
imp 46567 89
imp 46548 46568
imp 46569 89
imp 46570 89
all 46571
imp 46572 89
imp 46573 89
all 46574
imp 46575 89
= 169 690
imp 46577 89
all 46578
imp 46579 89
imp 46580 10128
all 46581
all 46582
* 12861 112
s 46584
= 7 46585
imp 46586 89
all 46587
imp 46588 89
* 1 46585
+ 46590 5
= 127 46591
imp 46592 89
all 46593
imp 46594 89
imp 46595 89
imp 46589 46596
imp 46597 89
imp 1163 46598
imp 1095 46599
all 46600
all 46601
imp 46602 89
imp 46583 46603
imp 46604 89
imp 46605 89
all 46606
imp 46607 89
imp 46608 89
all 46609
imp 46610 89
* 561 512
s 46612
= 7 46613
imp 46614 89
all 46615
imp 46616 89
* 1 46613
+ 46618 5
= 519 46619
imp 46620 89
all 46621
imp 46622 89
imp 46623 89
imp 46617 46624
imp 46625 89
imp 46626 89
all 46627
imp 699 89
all 46629
imp 46630 89
= 739 257
imp 46632 89
all 46633
imp 46634 89
imp 46635 89
imp 246 46636
imp 46637 89
imp 46638 89
all 46639
imp 46640 89
all 46641
spec 274 364 4882
spec 46642 127 46643
spec 46631 17 46644
= 169 739
imp 46646 89
all 46647
imp 46648 89
imp 46649 10146
all 46650
all 46651
= 169 3314
imp 46653 89
all 46654
imp 46655 89
+ 739 17
s 46657
* 46658 112
s 46659
= 7 46660
imp 46661 89
all 46662
imp 46663 89
* 1 46660
+ 46665 5
= 127 46666
imp 46667 89
all 46668
imp 46669 89
imp 46670 89
imp 46664 46671
imp 46672 89
imp 1225 46673
imp 46656 46674
all 46675
all 46676
imp 46677 89
imp 46652 46678
imp 46679 89
imp 46680 89
all 46681
imp 46682 89
imp 46683 89
all 46684
imp 46685 89
+ 519 512
s 46687
* 46688 5
s 46689
= 665 46690
imp 46691 89
all 46692
imp 46693 89
* 1 46690
+ 46695 112
= 17 46696
imp 46697 89
all 46698
imp 46699 89
imp 46700 89
imp 46694 46701
imp 46702 89
= 169 24065
imp 46704 89
all 46705
imp 46706 89
imp 46707 7213
all 46708
all 46709
imp 46710 89
imp 46703 46711
imp 46712 89
imp 46713 89
all 46714
imp 46715 89
imp 46716 89
all 46717
* 24090 5
s 46719
= 665 46720
imp 46721 89
all 46722
imp 46723 89
* 1 46720
+ 46725 112
= 17 46726
imp 46727 89
all 46728
imp 46729 89
imp 46730 89
imp 46724 46731
imp 46732 89
= 169 24076
imp 46734 89
all 46735
imp 46736 89
imp 46737 700
all 46738
all 46739
imp 46740 89
imp 46733 46741
imp 46742 89
imp 46743 89
all 46744
imp 46745 89
imp 46746 89
all 46747
imp 46748 89
imp 683 7361
all 46750
all 46751
imp 46752 89
imp 679 46753
imp 46754 89
imp 46755 89
all 46756
imp 46757 89
imp 46758 89
all 46759
imp 46760 89
all 46761
imp 10156 264
imp 683 46763
all 46764
all 46765
imp 46766 89
imp 679 46767
imp 46768 89
imp 46769 89
all 46770
imp 46771 89
imp 46772 89
all 46773
imp 46774 89
all 46775
all 46776
spec 715 17 4882
spec 46777 5 46778
spec 46762 28850 46779
spec 46749 1 46780
= 169 1154
imp 46782 89
all 46783
imp 46784 89
imp 46785 10172
all 46786
all 46787
= 169 4483
imp 46789 89
all 46790
imp 46791 89
* 24010 112
s 46793
= 7 46794
imp 46795 89
all 46796
imp 46797 89
* 1 46794
+ 46799 5
= 127 46800
imp 46801 89
all 46802
imp 46803 89
imp 46804 89
imp 46798 46805
imp 46806 89
imp 1462 46807
imp 46792 46808
all 46809
all 46810
imp 46811 89
imp 46788 46812
imp 46813 89
imp 46814 89
all 46815
imp 46816 89
imp 46817 89
all 46818
imp 46819 89
= 169 1216
imp 46821 89
all 46822
imp 46823 89
imp 46824 45258
all 46825
all 46826
= 169 4527
imp 46828 89
all 46829
imp 46830 89
* 24025 112
s 46832
= 7 46833
imp 46834 89
all 46835
imp 46836 89
* 1 46833
+ 46838 5
= 127 46839
imp 46840 89
all 46841
imp 46842 89
imp 46843 89
imp 46837 46844
imp 46845 89
imp 8695 46846
imp 46831 46847
all 46848
all 46849
imp 46850 89
imp 46827 46851
imp 46852 89
imp 46853 89
all 46854
imp 46855 89
imp 46856 89
all 46857
imp 46858 89
imp 9677 45389
imp 46785 46860
all 46861
all 46862
= 364 46800
imp 46864 89
all 46865
imp 46866 89
imp 46867 89
imp 46798 46868
imp 46869 89
imp 1462 46870
imp 46792 46871
all 46872
all 46873
imp 46874 89
imp 46863 46875
imp 46876 89
imp 46877 89
all 46878
imp 46879 89
spec 46857 5 4882
spec 46878 1 4882
= 665 24076
imp 46883 89
all 46884
imp 46885 89
* 222 519
s 46887
= 7 46888
imp 46889 89
all 46890
imp 46891 89
* 1 46888
+ 46893 5
= 690 46894
imp 46895 89
all 46896
imp 46897 89
imp 46898 89
imp 46892 46899
imp 46900 89
imp 46901 624
imp 46886 46902
+ 1216 1154
= 169 46904
imp 46905 89
all 46906
imp 46907 89
imp 46908 7947
all 46909
spec 46910 5 4882
spec 46903 1 46911
= 12681 24065
imp 46913 89
all 46914
imp 46915 89
= 665 1154
imp 46917 89
all 46918
imp 46919 89
imp 19853 16804
imp 46920 46921
spec 45474 690 45475
spec 46922 24089 46923
mp 46649 46924 4882
= 24089 24089
spec 46914 519 4882
mp 46926 46927 24114
intro 46928
mp 46916 46925 46929
mp 46707 46912 46930
* 222 2085
s 46932
= 7 46933
imp 46934 89
all 46935
imp 46936 89
* 1 46933
+ 46938 5
= 2402 46939
imp 46940 89
all 46941
imp 46942 89
imp 46943 89
imp 46937 46944
imp 46945 89
imp 46946 46901
imp 46920 46947
imp 46824 14261
all 46949
spec 46950 5 4882
spec 46948 1 46951
mp 46649 46952 4882
mp 8695 46953 4882
mp 528 46931 46954
intro 46955
intro 46956
gen 46957
gen 46958
mp 46652 4882 46959
= 5 519
imp 46961 89
* 46658 512
s 46963
= 7 46964
imp 46965 89
all 46966
imp 46967 89
* 1 46964
+ 46969 5
= 519 46970
imp 46971 89
all 46972
imp 46973 89
imp 46974 89
imp 46968 46975
imp 46976 89
+ 46658 1
= 46978 24065
imp 46979 89
all 46980
imp 46981 89
+ 1154 112
s 46983
+ 46984 1
= 46985 24076
imp 46986 89
all 46987
imp 46988 89
* 46984 519
s 46990
= 7 46991
imp 46992 89
all 46993
imp 46994 89
* 1 46991
+ 46996 5
= 690 46997
imp 46998 89
all 46999
imp 47000 89
imp 47001 89
imp 46995 47002
imp 47003 89
* 46984 127
s 47005
= 7 47006
imp 47007 89
all 47008
imp 47009 89
* 1 47006
+ 47011 5
= 364 47012
imp 47013 89
all 47014
imp 47015 89
imp 47016 89
imp 47010 47017
imp 47018 89
imp 47004 47019
imp 46989 47020
spec 46910 42226 4882
spec 47021 1 47022
= 46985 5
imp 47024 89
all 47025
imp 47026 89
+ 739 1154
= 7 47028
imp 47029 89
all 47030
imp 47031 89
+ 5 690
= 1 46657
spec 22773 5 22774
refl 42226
law 47036
subst 47034 42226 47033 47035 47037
= 12681 739
imp 47039 89
all 47040
imp 47041 89
= 665 739
imp 47043 89
all 47044
imp 47045 89
+ 112 1154
s 47047
+ 47048 1
+ 739 5
= 47049 47050
imp 47051 89
all 47052
imp 47053 89
imp 19853 47054
imp 47046 47055
+ 1154 5
= 722 47057
imp 47058 89
all 47059
imp 47060 89
imp 108 47061
imp 37175 47062
all 47063
= 1374 112
imp 47065 89
all 47066
imp 47067 89
= 32563 135
imp 47069 89
all 47070
imp 47071 89
imp 108 47072
imp 47068 47073
all 47074
all 47075
spec 731 5 4882
spec 47076 519 47077
spec 47064 690 47078
spec 47056 690 47079
mp 46580 47080 4882
spec 92 690 4882
mp 47042 47081 47082
subst 47032 47033 42226 47038 47083
subst 47027 24108 24089 24115 47084
mp 46982 47023 47085
imp 41688 47004
imp 47046 47087
* 24025 690
s 47089
= 7 47090
imp 47091 89
all 47092
imp 47093 89
* 1 47090
+ 47095 5
= 739 47096
imp 47097 89
all 47098
imp 47099 89
imp 47100 89
imp 47094 47101
imp 47102 89
imp 8695 47103
imp 46785 47104
all 47105
spec 47106 5 4882
spec 47088 1 47107
mp 46580 47108 4882
mp 1225 47109 4882
mp 46977 47086 47110
intro 47111
= 25 690
imp 47113 89
all 47114
imp 47115 89
imp 35340 16804
imp 121 47117
spec 210 5 4882
spec 47118 519 47119
spec 41598 519 41599
mp 46656 47121 4882
mp 47116 47120 47122
mp 46962 47123 4882
mp 46580 47112 47124
mp 46673 4882 47125
intro 47126
s 47057
* 47128 127
s 47129
= 169 47130
imp 47131 89
all 47132
imp 47133 89
* 1 47130
+ 47135 17
= 364 47136
imp 47137 89
all 47138
imp 47139 89
imp 47140 89
imp 47134 47141
imp 47142 89
subst 18806 5 519 4882 18808
* 24077 127
s 47145
= 7 47146
imp 47147 89
all 47148
imp 47149 89
* 1 47146
+ 47151 5
= 364 47152
imp 47153 89
all 47154
imp 47155 89
imp 47156 89
imp 47150 47157
imp 47158 89
* 3314 1154
s 47160
= 7 47161
imp 47162 89
all 47163
imp 47164 89
* 1 47161
+ 47166 5
= 1216 47167
imp 47168 89
all 47169
imp 47170 89
imp 47171 89
imp 47165 47172
imp 47173 89
= 1374 47161
imp 47175 89
all 47176
imp 47177 89
+ 47166 364
= 1216 47179
imp 47180 89
all 47181
imp 47182 89
imp 47183 89
imp 47178 47184
imp 47185 89
* 4483 1216
s 47187
= 1619 47188
imp 47189 89
all 47190
imp 47191 89
* 1 47188
+ 47193 512
= 1453 47194
imp 47195 89
all 47196
imp 47197 89
imp 47198 89
imp 47192 47199
imp 47200 89
= 7 47188
imp 47202 89
all 47203
imp 47204 89
+ 47193 5
= 1453 47206
imp 47207 89
all 47208
imp 47209 89
imp 47210 89
imp 47205 47211
imp 47212 89
imp 47213 37781
imp 47201 47214
* 4527 1453
s 47216
= 169 47217
imp 47218 89
all 47219
imp 47220 89
* 1 47217
+ 47222 17
= 2085 47223
imp 47224 89
all 47225
imp 47226 89
imp 47227 89
imp 47221 47228
imp 47229 89
= 7 47217
imp 47231 89
all 47232
imp 47233 89
+ 47222 5
= 2085 47235
imp 47236 89
all 47237
imp 47238 89
imp 47239 89
imp 47234 47240
imp 47241 89
imp 47242 104
imp 47230 47243
all 47244
= 169 46933
imp 47246 89
all 47247
imp 47248 89
+ 46938 17
= 2402 47250
imp 47251 89
all 47252
imp 47253 89
imp 47254 89
imp 47249 47255
imp 47256 89
imp 46946 104
imp 47257 47258
all 47259
all 47260
= 2880 462
imp 47262 89
all 47263
imp 47264 89
imp 47265 89
imp 460 47266
imp 47267 89
= 2880 617
imp 47269 89
all 47270
imp 47271 89
imp 47272 89
imp 616 47273
imp 47274 89
imp 47275 104
imp 47268 47276
all 47277
all 47278
all 47279
spec 630 1154 4882
spec 47280 739 47281
spec 47261 519 47282
spec 47245 127 47283
spec 47215 1 47284
mp 47186 47285 4882
* 6 1216
s 47287
= 169 47288
imp 47289 89
all 47290
imp 47291 89
* 1 47288
+ 47293 17
= 1453 47294
imp 47295 89
all 47296
imp 47297 89
imp 47298 89
imp 47292 47299
imp 47300 89
subst 47301 5 519 4882 4882
mp 47174 47286 47302
subst 47159 127 1 47303 4882
subst 47143 519 5 47144 47304
mp 46673 4882 47305
intro 47306
mp 46962 47127 47307
intro 47308
dne 47309
intro 47310
intro 47311
gen 47312
gen 47313
mp 46677 46960 47314
intro 47315
mp 46680 46882 47316
intro 47317
mp 46880 46881 47318
intro 47319
intro 47320
mp 46710 4882 4882
intro 47322
intro 47323
mp 46712 4882 47324
intro 47325
dne 47326
mp 46710 47321 47327
intro 47328
mp 46703 4882 4882
intro 47330
intro 47331
mp 46712 4882 47332
intro 47333
dne 47334
mp 46703 47329 47335
intro 47336
mp 46713 47337 4882
mp 46859 4882 47338
intro 47339
gen 47340
mp 46715 4882 47341
intro 47342
dne 47343
mp 46820 4882 47344
intro 47345
gen 47346
mp 46718 46781 47347
intro 47348
dne 47349
mp 46686 4882 47350
intro 47351
gen 47352
mp 46628 46645 47353
intro 47354
dne 47355
intro 47356
mp 1188 4882 4882
intro 47358
intro 47359
mp 1190 4882 47360
intro 47361
dne 47362
mp 1188 47357 47363
intro 47364
mp 1167 4882 4882
intro 47366
intro 47367
mp 1190 4882 47368
intro 47369
dne 47370
mp 1167 47365 47371
intro 47372
mp 1191 47373 4882
mp 46611 4882 47374
intro 47375
gen 47376
mp 1193 4882 47377
intro 47378
dne 47379
mp 46576 4882 47380
intro 47381
gen 47382
mp 1196 4882 47383
intro 47384
dne 47385
intro 47386
gen 47387
mp 46414 46545 47388
gen 47389
gen 47390
gen 47391
gen 47392
gen 47393
mp 1203 46396 47394
intro 47395
* 561 17
+ 47397 1
= 47398 148
imp 47399 89
all 47400
imp 47401 89
= 1136 47397
imp 47403 89
all 47404
imp 47405 89
* 364 112
s 47407
+ 47408 1
* 563 112
= 47409 47410
imp 47411 89
all 47412
imp 47413 89
+ 47410 1
= 47415 5
imp 47416 89
all 47417
imp 47418 89
= 47409 5
imp 47420 89
all 47421
imp 47422 89
imp 47419 47423
imp 47414 47424
* 512 127
s 47426
+ 47427 1
= 47428 17
imp 47429 89
all 47430
imp 47431 89
= 47428 5
imp 47433 89
all 47434
imp 47435 89
imp 108 47436
imp 47432 47437
all 47438
s 148
spec 125 47440 4882
spec 47439 25597 47441
spec 47425 70 47442
+ 146 51
+ 47444 1
= 47445 47397
imp 47446 89
all 47447
imp 47448 89
= 1136 47444
imp 47450 89
all 47451
imp 47452 89
+ 47407 51
= 47409 47454
imp 47455 89
all 47456
imp 47457 89
+ 47454 1
= 47459 5
imp 47460 89
all 47461
imp 47462 89
imp 47463 47423
imp 47458 47464
+ 148 51
spec 47439 47466 47441
spec 47465 25597 47467
= 47440 47466
= 1135 1
imp 47470 47423
spec 110 47440 4882
spec 47471 47466 47472
+ 51 1127
= 1 47444
= 47444 1
+ 1127 51
* 17 127
+ 47478 1
+ 1 47478
= 47479 47480
spec 15 1127 4882
spec 47481 51 47482
= 47444 26176
= 20401 43924
spec 66 112 4882
spec 47485 5 47486
refl 47466
law 47488
subst 47484 148 1127 47487 47489
subst 47476 47477 47474 47483 47490
subst 47475 47466 47474 47491 47489
s 1127
+ 47478 51
= 1 47494
= 47494 1
+ 1127 0
s 47497
+ 47478 0
s 47499
= 47500 193
add0 1127
law 47502
refl 47498
law 47504
subst 47501 47497 1127 47503 47505
addS 1127 0
law 47507
subst 47496 47498 47493 47506 47508
refl 47477
law 47510
subst 47495 47477 47493 47509 47511
= 1135 193
refl 47440
law 47514
subst 47513 148 1127 47487 47515
subst 47470 47493 47477 47512 47516
subst 47470 47477 47474 47483 47517
subst 47470 47474 47466 47492 47518
mp 47469 47473 47519
mp 47453 47468 47520
+ 146 17
+ 47522 1
= 47523 47397
imp 47524 89
all 47525
imp 47526 89
= 47445 47522
imp 47528 89
all 47529
imp 47530 89
+ 47407 112
= 47459 47532
imp 47533 89
all 47534
imp 47535 89
+ 47532 1
= 47537 5
imp 47538 89
all 47539
imp 47540 89
imp 47541 47463
imp 47536 47542
+ 47426 51
+ 47544 1
= 47545 17
imp 47546 89
all 47547
imp 47548 89
= 47545 5
imp 47550 89
all 47551
imp 47552 89
imp 108 47553
imp 47549 47554
all 47555
+ 148 5
spec 125 47466 4882
spec 47556 47557 47558
spec 47543 25597 47559
= 147 146
imp 47561 89
all 47562
imp 47563 89
+ 47407 1
= 47565 47407
imp 47566 89
all 47567
imp 47568 89
+ 47407 5
= 47459 47570
imp 47571 89
all 47572
imp 47573 89
imp 283 47574
imp 47569 47575
+ 47426 1
= 47577 47426
imp 47578 89
all 47579
imp 47580 89
+ 47426 17
+ 47582 1
+ 47426 5
= 47583 47584
imp 47585 89
all 47586
imp 47587 89
imp 108 47588
imp 47581 47589
all 47590
* 519 364
+ 47592 1
= 47593 112
imp 47594 89
all 47595
imp 47596 89
+ 47592 17
+ 47598 1
= 47599 135
imp 47600 89
all 47601
imp 47602 89
imp 108 47603
imp 47597 47604
all 47605
all 47606
spec 144 148 4882
spec 47607 148 47608
spec 47591 51 47609
spec 47576 5 47610
spec 92 148 4882
mp 47564 47611 47612
mp 279 47613 4882
mp 47531 47560 47614
= 47557 25597
= 47522 1
imp 47617 47541
spec 110 47557 4882
spec 47618 25597 47619
+ 5 1127
= 1 47397
= 47397 1
* 20282 5
* 12652 17
= 47625 1
+ 794 148
+ 24963 146
= 47628 1
+ 5 148
+ 17 146
= 47631 25
refl 47630
law 47633
subst 47632 148 1127 47487 47634
+ 1 146
= 47628 47636
refl 47627
law 47638
subst 47637 794 5 24969 47639
subst 47629 47630 47621 47635 47640
spec 20488 5 20494
subst 47626 47627 47621 47641 47642
= 47397 29923
refl 25597
law 47645
subst 47644 222 20282 20570 47646
subst 47623 47624 47621 47643 47647
subst 47622 25597 47621 47648 47646
+ 1127 5
spec 47481 5 47482
= 47522 42
refl 47557
law 47653
subst 47652 148 1127 47487 47654
subst 47617 47650 47621 47651 47655
subst 47617 47621 25597 47649 47656
mp 47616 47620 47657
mp 47527 47615 47658
mp 47449 47521 47659
mp 47406 47443 47660
= 47415 24871
imp 47662 89
all 47663
imp 47664 89
imp 121 47665
imp 18979 47666
* 864 17
+ 47668 1
= 47669 20405
imp 47670 89
all 47671
imp 47672 89
imp 108 47673
imp 4794 47674
all 47675
* 1091 17
+ 47677 1
= 47678 148
imp 47679 89
all 47680
imp 47681 89
imp 108 47682
imp 19522 47683
all 47684
all 47685
spec 157 222 4882
spec 47686 17 47687
spec 47676 5 47688
spec 47667 1 47689
mp 720 47690 4882
mp 108 47691 4882
mp 47402 47661 47692
intro 47693
intro 47694
intro 47695
gen 47696
gen 47697
gen 47698
gen 47699
mp 1147 47396 47700
intro 47701
* 127 512
s 47703
+ 47704 1
= 47705 1101
imp 47706 89
all 47707
imp 47708 89
+ 1106 47703
= 17 47710
imp 47711 89
all 47712
imp 47713 89
imp 47714 89
imp 47709 47715
imp 47716 89
imp 47717 89
imp 1098 47718
imp 47719 89
imp 47720 89
imp 808 47721
imp 47722 89
imp 47723 89
all 47724
imp 47725 89
imp 47726 89
all 47727
imp 47728 89
* 5 739
s 47730
+ 47731 1
= 47732 818
imp 47733 89
all 47734
imp 47735 89
+ 823 47730
= 127 47737
imp 47738 89
all 47739
imp 47740 89
imp 47741 89
imp 47736 47742
imp 47743 89
imp 264 47744
imp 46656 47745
all 47746
all 47747
* 3762 5
s 47749
= 562 47750
imp 47751 89
all 47752
imp 47753 89
* 1 47750
+ 47755 127
= 17 47756
imp 47757 89
all 47758
imp 47759 89
imp 47760 89
imp 47754 47761
imp 47762 89
imp 47763 89
imp 47748 47764
imp 47765 89
imp 47766 89
imp 808 47767
imp 47768 89
imp 47769 89
all 47770
imp 47771 89
imp 47772 89
all 47773
imp 47774 89
= 665 47750
imp 47776 89
all 47777
imp 47778 89
+ 47755 112
= 17 47780
imp 47781 89
all 47782
imp 47783 89
imp 47784 89
imp 47779 47785
imp 47786 89
imp 47787 89
imp 47748 47788
imp 47789 89
imp 47790 89
imp 808 47791
imp 47792 89
imp 47793 89
all 47794
imp 47795 89
imp 47796 89
all 47797
imp 47798 89
imp 47799 104
imp 47775 47800
* 5 1154
s 47802
+ 47803 1
= 47804 818
imp 47805 89
all 47806
imp 47807 89
+ 823 47802
= 127 47809
imp 47810 89
all 47811
imp 47812 89
imp 47813 89
imp 47808 47814
imp 47815 89
imp 264 47816
imp 46792 47817
all 47818
all 47819
* 3805 5
s 47821
= 562 47822
imp 47823 89
all 47824
imp 47825 89
* 1 47822
+ 47827 127
= 17 47828
imp 47829 89
all 47830
imp 47831 89
imp 47832 89
imp 47826 47833
imp 47834 89
imp 47835 89
imp 47820 47836
imp 47837 89
imp 47838 89
imp 808 47839
imp 47840 89
imp 47841 89
all 47842
imp 47843 89
imp 47844 89
all 47845
imp 47846 89
= 665 47822
imp 47848 89
all 47849
imp 47850 89
+ 47827 112
= 17 47852
imp 47853 89
all 47854
imp 47855 89
imp 47856 89
imp 47851 47857
imp 47858 89
imp 47859 89
imp 47820 47860
imp 47861 89
imp 47862 89
imp 808 47863
imp 47864 89
imp 47865 89
all 47866
imp 47867 89
imp 47868 89
all 47869
imp 47870 89
imp 47871 104
imp 47847 47872
all 47873
* 5 1216
s 47875
+ 47876 1
= 47877 818
imp 47878 89
all 47879
imp 47880 89
+ 823 47875
= 127 47882
imp 47883 89
all 47884
imp 47885 89
imp 47886 89
imp 47881 47887
imp 47888 89
imp 264 47889
imp 919 47890
all 47891
all 47892
imp 47893 990
imp 47894 89
imp 47895 89
imp 808 47896
imp 47897 89
imp 47898 89
all 47899
imp 47900 89
imp 47901 89
all 47902
imp 47903 89
imp 47893 954
imp 47905 89
imp 47906 89
imp 808 47907
imp 47908 89
imp 47909 89
all 47910
imp 47911 89
imp 47912 89
all 47913
imp 47914 89
imp 47915 104
imp 47904 47916
all 47917
all 47918
spec 1006 112 4882
spec 47919 168 47920
spec 47874 1 47921
spec 47801 1127 47922
mp 1126 47923 4882
imp 46580 47745
all 47925
all 47926
s 23929
= 665 47928
imp 47929 89
all 47930
imp 47931 89
* 1 47928
+ 47933 112
= 17 47934
imp 47935 89
all 47936
imp 47937 89
imp 47938 89
imp 47932 47939
imp 47940 89
imp 47941 89
imp 47927 47942
imp 47943 89
imp 47944 89
imp 808 47945
imp 47946 89
imp 47947 89
all 47948
imp 47949 89
imp 47950 89
all 47951
imp 47952 89
* 112 519
s 47954
+ 47955 1
= 47956 47750
imp 47957 89
all 47958
imp 47959 89
+ 47755 47954
= 17 47961
imp 47962 89
all 47963
imp 47964 89
imp 47965 89
imp 47960 47966
imp 47967 89
imp 47968 89
imp 47748 47969
imp 47970 89
imp 47971 89
imp 808 47972
imp 47973 89
imp 47974 89
all 47975
imp 47976 89
imp 47977 89
all 47978
imp 47979 89
imp 47953 47980
imp 683 47817
all 47982
all 47983
imp 47984 1011
imp 47985 89
imp 47986 89
imp 808 47987
imp 47988 89
imp 47989 89
all 47990
imp 47991 89
imp 47992 89
all 47993
imp 47994 89
imp 868 47817
all 47996
all 47997
* 112 690
s 47999
+ 48000 1
= 48001 890
imp 48002 89
all 48003
imp 48004 89
+ 895 47999
= 17 48006
imp 48007 89
all 48008
imp 48009 89
imp 48010 89
imp 48005 48011
imp 48012 89
imp 48013 89
imp 47998 48014
imp 48015 89
imp 48016 89
imp 808 48017
imp 48018 89
imp 48019 89
all 48020
imp 48021 89
imp 48022 89
all 48023
imp 48024 89
imp 47995 48025
all 48026
spec 1052 112 4882
spec 48027 17 48028
spec 47981 5 48029
mp 1001 48030 4882
mp 47729 47924 48031
intro 48032
intro 48033
gen 48034
gen 48035
gen 48036
gen 48037
mp 1134 47702 48038
intro 48039
imp 915 89
all 48041
imp 48042 89
imp 1088 48043
all 48044
imp 859 89
all 48046
imp 48047 89
ind 1088
spec 48046 51 4882
spec 1084 1 4882
mp 1084 48050 48051
intro 48052
mp 48048 48049 48053
imp 1126 89
all 48055
imp 48056 89
spec 48055 29923 4882
* 112 512
s 48059
+ 48060 1
= 48061 1101
imp 48062 89
all 48063
imp 48064 89
+ 1106 48059
= 17 48066
imp 48067 89
all 48068
imp 48069 89
imp 48070 89
imp 48065 48071
imp 48072 89
imp 48073 89
imp 1098 48074
imp 48075 89
imp 48076 89
imp 808 48077
imp 48078 89
imp 48079 89
all 48080
imp 48081 89
imp 48082 89
all 48083
imp 48084 89
imp 965 48085
imp 683 47745
all 48087
all 48088
imp 48089 1011
imp 48090 89
imp 48091 89
imp 808 48092
imp 48093 89
imp 48094 89
all 48095
imp 48096 89
imp 48097 89
all 48098
imp 48099 89
imp 868 47745
all 48101
all 48102
= 47956 890
imp 48104 89
all 48105
imp 48106 89
+ 895 47954
= 17 48108
imp 48109 89
all 48110
imp 48111 89
imp 48112 89
imp 48107 48113
imp 48114 89
imp 48115 89
imp 48103 48116
imp 48117 89
imp 48118 89
imp 808 48119
imp 48120 89
imp 48121 89
all 48122
imp 48123 89
imp 48124 89
all 48125
imp 48126 89
imp 48100 48127
all 48128
spec 1052 17 4882
spec 48129 5 48130
spec 48086 1 48131
mp 1022 48132 4882
mp 1049 48058 48133
intro 48134
mp 48057 4882 48135
intro 48136
gen 48137
mp 1087 4882 48138
intro 48139
dne 48140
intro 48141
gen 48142
mp 48045 48054 48143
gen 48144
mp 1090 48040 48145
intro 48146
= 51 801
imp 48148 89
all 48149
imp 48150 89
imp 48151 89
imp 799 48152
imp 48153 89
= 51 257
imp 48155 89
all 48156
imp 48157 89
imp 48158 89
imp 246 48159
imp 48160 89
* 5 127
s 48162
+ 48163 1
= 48164 818
imp 48165 89
all 48166
imp 48167 89
+ 823 48162
= 51 48169
imp 48170 89
all 48171
imp 48172 89
imp 48173 89
imp 48168 48174
imp 48175 89
imp 48161 48176
imp 812 48177
all 48178
all 48179
imp 48154 89
imp 48180 48181
imp 48182 89
imp 48183 89
imp 48154 48184
imp 48185 89
imp 48186 89
all 48187
imp 48188 89
spec 1082 51 4882
s 20431
= 793 48191
imp 48192 89
all 48193
imp 48194 89
* 1 48191
+ 48196 51
= 51 48197
imp 48198 89
all 48199
imp 48200 89
imp 48201 89
imp 48195 48202
imp 48203 89
* 168 51
s 48205
= 7 48206
imp 48207 89
all 48208
imp 48209 89
* 1 48206
+ 48211 5
= 51 48212
imp 48213 89
all 48214
imp 48215 89
imp 48216 89
imp 48210 48217
imp 48218 89
+ 47493 1
* 816 51
s 48221
= 48220 48222
imp 48223 89
all 48224
imp 48225 89
* 1 48222
+ 48227 1127
= 51 48228
imp 48229 89
all 48230
imp 48231 89
imp 48232 89
imp 48226 48233
imp 48234 89
imp 48219 48235
imp 812 48236
all 48237
all 48238
imp 48204 89
imp 48239 48240
imp 48241 89
imp 48242 89
imp 48204 48243
imp 48244 89
spec 48187 51 4882
+ 792 0
= 48247 48191
spec 48193 0 4882
= 48247 1
= 1 48191
= 48191 1
= 48191 193
refl 48191
law 48254
subst 48253 20431 51 20455 48255
subst 48252 792 19333 19355 48256
subst 48251 48191 19333 48257 48255
= 48247 32478
refl 48247
law 48260
subst 48259 792 19333 19355 48261
subst 48250 20824 19333 20828 48262
subst 48250 19333 48191 48258 48263
mp 48248 48249 48264
intro 48265
mp 48195 4882 48266
* 0 48191
+ 48268 51
= 51 48269
spec 48199 0 4882
= 1 48269
= 48269 1
+ 0 51
spec 3 51 4882
= 48269 26176
= 48268 1
* 0 19333
spec 49 19333 4882
= 48268 48
refl 48268
law 48281
subst 48280 48191 19333 48257 48282
subst 48277 48278 0 48279 48283
refl 48269
law 48285
subst 48276 48268 0 48284 48286
subst 48273 48274 51 48275 48287
subst 48272 48269 51 48288 48286
mp 48270 48271 48289
intro 48290
mp 48201 48267 48291
intro 48292
mp 48204 4882 48293
mp 48239 4882 46538
mp 48204 48295 48293
intro 48296
mp 48242 48294 48297
intro 48298
mp 48245 48246 48299
intro 48300
mp 48189 48190 48301
intro 48302
gen 48303
mp 1085 48147 48304
intro 48305
* 364 519
s 48307
+ 48308 1
= 48309 47750
imp 48310 89
all 48311
imp 48312 89
+ 47755 48307
= 17 48314
imp 48315 89
all 48316
imp 48317 89
imp 48318 89
imp 48313 48319
imp 48320 89
imp 48321 89
imp 47748 48322
imp 48323 89
imp 48324 89
imp 808 48325
imp 48326 89
imp 48327 89
all 48328
imp 48329 89
imp 48330 89
all 48331
imp 48332 89
imp 46656 10447
all 48334
all 48335
imp 48336 89
imp 48321 48337
imp 48338 89
imp 48339 89
all 48340
imp 48341 89
imp 48342 89
all 48343
imp 46792 7213
all 48345
all 48346
imp 48347 89
imp 47859 48348
imp 48349 89
imp 48350 89
all 48351
imp 48352 89
imp 48353 89
all 48354
imp 48355 89
spec 713 222 45084
spec 48356 47478 48357
* 512 690
s 48359
+ 48360 1
= 48361 47822
imp 48362 89
all 48363
imp 48364 89
+ 47827 48359
= 17 48366
imp 48367 89
all 48368
imp 48369 89
imp 48370 89
imp 48365 48371
imp 48372 89
imp 48373 89
imp 47820 48374
imp 48375 89
imp 48376 89
imp 808 48377
imp 48378 89
imp 48379 89
all 48380
imp 48381 89
imp 48382 89
all 48383
imp 48384 89
imp 46831 47890
all 48386
all 48387
* 519 739
s 48389
+ 48390 1
* 7164 5
s 48392
= 48391 48393
imp 48394 89
all 48395
imp 48396 89
* 1 48393
+ 48398 48389
= 17 48399
imp 48400 89
all 48401
imp 48402 89
imp 48403 89
imp 48397 48404
imp 48405 89
imp 48406 89
imp 48388 48407
imp 48408 89
imp 48409 89
imp 808 48410
imp 48411 89
imp 48412 89
all 48413
imp 48414 89
imp 48415 89
all 48416
imp 48417 89
= 112 801
imp 48419 89
all 48420
imp 48421 89
imp 48422 89
imp 799 48423
imp 48424 89
= 364 47809
imp 48426 89
all 48427
imp 48428 89
imp 48429 89
imp 47808 48430
imp 48431 89
imp 45389 48432
imp 46792 48433
all 48434
all 48435
= 112 48366
imp 48437 89
all 48438
imp 48439 89
imp 48440 89
imp 48365 48441
imp 48442 89
imp 48443 89
imp 48436 48444
imp 48445 89
imp 48446 89
imp 48425 48447
imp 48448 89
imp 48449 89
all 48450
imp 48451 89
spec 48416 5 4882
spec 48450 1 4882
s 20441
= 793 48455
imp 48456 89
all 48457
imp 48458 89
* 1 48455
+ 48460 51
= 127 48461
imp 48462 89
all 48463
imp 48464 89
imp 48465 89
imp 48459 48466
imp 48467 89
= 216 864
imp 48469 89
all 48470
imp 48471 89
s 20443
= 7 48473
imp 48474 89
all 48475
imp 48476 89
* 1 48473
+ 48478 5
= 364 48479
imp 48480 89
all 48481
imp 48482 89
imp 48483 89
imp 48477 48484
imp 48485 89
s 24963
= 7 48487
imp 48488 89
all 48489
imp 48490 89
* 1 48487
+ 48492 5
= 112 48493
imp 48494 89
all 48495
imp 48496 89
imp 48497 89
imp 48491 48498
imp 48499 89
imp 48486 48500
imp 9134 48501
spec 48335 0 4882
spec 48502 51 48503
spec 220 364 4882
mp 48472 48504 48505
mp 48468 48506 4882
mp 808 4882 48507
* 816 364
s 48509
= 47732 48510
imp 48511 89
all 48512
imp 48513 89
* 1 48510
+ 48515 47730
= 512 48516
imp 48517 89
all 48518
imp 48519 89
imp 48520 89
imp 48514 48521
imp 48522 89
+ 816 1
= 48524 3314
imp 48525 89
all 48526
imp 48527 89
= 4941 4483
imp 48529 89
all 48530
imp 48531 89
* 4940 512
s 48533
= 7 48534
imp 48535 89
all 48536
imp 48537 89
* 1 48534
+ 48539 5
= 519 48540
imp 48541 89
all 48542
imp 48543 89
imp 48544 89
imp 48538 48545
imp 48546 89
* 4940 127
s 48548
= 7 48549
imp 48550 89
all 48551
imp 48552 89
* 1 48549
+ 48554 5
= 364 48555
imp 48556 89
all 48557
imp 48558 89
imp 48559 89
imp 48553 48560
imp 48561 89
imp 48547 48562
imp 48532 48563
* 1 690
imp 46831 11352
all 48566
spec 48567 6 4882
spec 48564 48565 48568
= 4941 6
imp 48570 89
all 48571
imp 48572 89
imp 16804 48573
spec 175 6 4882
spec 48574 519 48575
mp 46580 48576 4882
mp 48528 48569 48577
= 47804 48534
imp 48579 89
all 48580
imp 48581 89
+ 48539 47802
= 519 48583
imp 48584 89
all 48585
imp 48586 89
imp 48587 89
imp 48582 48588
imp 48589 89
imp 45447 48590
imp 47046 48591
* 816 519
s 48593
= 47877 48594
imp 48595 89
all 48596
imp 48597 89
* 1 48594
+ 48599 47875
= 690 48600
imp 48601 89
all 48602
imp 48603 89
imp 48604 89
imp 48598 48605
imp 48606 89
imp 699 48607
imp 46785 48608
all 48609
spec 48610 5 4882
spec 48592 1 48611
mp 46580 48612 4882
all 48567
= 169 7693
imp 48615 89
all 48616
imp 48617 89
imp 48618 749
all 48619
all 48620
= 665 4483
imp 48622 89
all 48623
imp 48624 89
imp 624 45447
imp 48625 48626
imp 48621 48627
= 169 7890
imp 48629 89
all 48630
imp 48631 89
imp 48632 3127
all 48633
all 48634
imp 2748 699
imp 46831 48636
imp 48635 48637
all 48638
imp 511 1226
all 48640
all 48641
imp 528 748
imp 756 48643
imp 48642 48644
all 48645
all 48646
= 1154 521
imp 48648 89
all 48649
imp 48650 89
imp 48651 89
imp 518 48652
imp 48653 89
imp 1462 48654
imp 511 48655
all 48656
all 48657
= 690 643
imp 48659 89
all 48660
imp 48661 89
imp 48662 89
imp 641 48663
imp 48664 89
imp 48665 1163
imp 756 48666
imp 48658 48667
all 48668
all 48669
all 48670
imp 511 14158
all 48672
all 48673
imp 763 1225
imp 756 48675
imp 48674 48676
all 48677
all 48678
all 48679
all 48680
= 2402 741
imp 48682 89
all 48683
imp 48684 89
imp 48685 89
imp 738 48686
imp 48687 89
imp 48688 528
imp 511 48689
all 48690
all 48691
= 1453 521
imp 48693 89
all 48694
imp 48695 89
imp 48696 89
imp 518 48697
imp 48698 89
imp 763 48699
imp 756 48700
imp 48692 48701
all 48702
all 48703
all 48704
all 48705
all 48706
spec 772 364 4882
spec 48707 127 48708
spec 48681 112 48709
spec 48671 17 48710
spec 48647 1091 48711
spec 48639 5 48712
spec 48628 1 48713
mp 48614 48714 4882
mp 46656 48715 4882
mp 264 48716 4882
mp 2748 48613 48717
mp 48523 48578 48718
intro 48719
mp 46580 48720 47124
mp 47744 4882 48721
intro 48722
* 17 1154
s 48724
+ 48725 1
s 6
* 48727 127
s 48728
= 48726 48729
imp 48730 89
all 48731
imp 48732 89
* 1 48729
+ 48734 48724
= 364 48735
imp 48736 89
all 48737
imp 48738 89
imp 48739 89
imp 48733 48740
imp 48741 89
* 7365 127
s 48743
= 47804 48744
imp 48745 89
all 48746
imp 48747 89
* 1 48744
+ 48749 47802
= 364 48750
imp 48751 89
all 48752
imp 48753 89
imp 48754 89
imp 48748 48755
imp 48756 89
* 3314 112
s 48758
= 7 48759
imp 48760 89
all 48761
imp 48762 89
* 1 48759
+ 48764 5
= 127 48765
imp 48766 89
all 48767
imp 48768 89
imp 48769 89
imp 48763 48770
imp 48771 89
= 2078 48759
imp 48773 89
all 48774
imp 48775 89
+ 48764 519
= 127 48777
imp 48778 89
all 48779
imp 48780 89
imp 48781 89
imp 48776 48782
imp 48783 89
* 4483 127
s 48785
= 4099 48786
imp 48787 89
all 48788
imp 48789 89
* 1 48786
+ 48791 690
= 364 48792
imp 48793 89
all 48794
imp 48795 89
imp 48796 89
imp 48790 48797
imp 48798 89
= 7 48786
imp 48800 89
all 48801
imp 48802 89
+ 48791 5
= 364 48804
imp 48805 89
all 48806
imp 48807 89
imp 48808 89
imp 48803 48809
imp 48810 89
= 519 1
imp 48811 48812
imp 48799 48813
* 4527 364
s 48815
= 169 48816
imp 48817 89
all 48818
imp 48819 89
* 1 48816
+ 48821 17
= 512 48822
imp 48823 89
all 48824
imp 48825 89
imp 48826 89
imp 48820 48827
imp 48828 89
= 7 48816
imp 48830 89
all 48831
imp 48832 89
+ 48821 5
= 512 48834
imp 48835 89
all 48836
imp 48837 89
imp 48838 89
imp 48833 48839
imp 48840 89
imp 48841 104
imp 48829 48842
all 48843
= 169 45434
imp 48845 89
all 48846
imp 48847 89
+ 45439 17
= 519 48849
imp 48850 89
all 48851
imp 48852 89
imp 48853 89
imp 48848 48854
imp 48855 89
imp 45447 104
imp 48856 48857
all 48858
all 48859
= 690 462
imp 48861 89
all 48862
imp 48863 89
imp 48864 89
imp 460 48865
imp 48866 89
= 690 617
imp 48868 89
all 48869
imp 48870 89
imp 48871 89
imp 616 48872
imp 48873 89
imp 48874 104
imp 48867 48875
all 48876
all 48877
all 48878
spec 630 112 4882
spec 48879 17 48880
spec 48860 519 48881
spec 48844 512 48882
spec 48814 1 48883
* 3314 364
s 48885
= 2078 48886
imp 48887 89
all 48888
imp 48889 89
* 1 48886
+ 48891 519
= 512 48892
imp 48893 89
all 48894
imp 48895 89
imp 48896 89
imp 48890 48897
imp 48898 89
* 4483 512
s 48900
= 7 48901
imp 48902 89
all 48903
imp 48904 89
* 1 48901
+ 48906 5
= 519 48907
imp 48908 89
all 48909
imp 48910 89
imp 48911 89
imp 48905 48912
imp 48913 89
imp 48914 48811
imp 12033 48915
spec 48567 519 4882
spec 48916 512 48917
mp 12029 48918 12054
mp 48899 48919 4882
mp 48784 48884 48920
= 169 425
imp 48922 89
all 48923
imp 48924 89
* 1 425
+ 48926 17
= 364 48927
imp 48928 89
all 48929
imp 48930 89
imp 48931 89
imp 48925 48932
imp 48933 89
subst 48934 5 519 4882 4882
mp 48772 48921 48935
subst 48757 512 1 48936 4882
subst 48742 519 5 47144 48937
mp 47744 4882 48938
intro 48939
mp 46962 48723 48940
intro 48941
dne 48942
intro 48943
intro 48944
gen 48945
gen 48946
mp 47748 4882 48947
mp 48321 48948 4882
intro 48949
mp 48324 48508 48950
intro 48951
mp 48327 48454 48952
intro 48953
mp 48452 48453 48954
intro 48955
intro 48956
mp 48336 4882 4882
intro 48958
intro 48959
mp 48338 4882 48960
intro 48961
dne 48962
mp 48336 48957 48963
intro 48964
mp 48321 4882 4882
intro 48966
intro 48967
mp 48338 4882 48968
intro 48969
dne 48970
mp 48321 48965 48971
intro 48972
mp 48339 48973 4882
mp 48418 4882 48974
intro 48975
gen 48976
mp 48341 4882 48977
intro 48978
dne 48979
mp 48385 4882 48980
intro 48981
gen 48982
mp 48344 48358 48983
intro 48984
dne 48985
intro 48986
mp 679 4882 4882
intro 48988
intro 48989
mp 1012 4882 48990
intro 48991
dne 48992
mp 679 48987 48993
intro 48994
mp 1010 4882 4882
intro 48996
intro 48997
mp 1012 4882 48998
intro 48999
dne 49000
mp 1010 48995 49001
intro 49002
mp 1013 4882 4882
intro 49004
intro 49005
mp 1015 4882 49006
intro 49007
dne 49008
mp 1013 49003 49009
intro 49010
mp 808 4882 4882
intro 49012
intro 49013
mp 1015 4882 49014
intro 49015
dne 49016
mp 808 49011 49017
intro 49018
mp 1016 49019 4882
mp 48333 4882 49020
intro 49021
gen 49022
mp 1018 4882 49023
intro 49024
dne 49025
mp 47729 4882 49026
intro 49027
gen 49028
mp 1021 4882 49029
intro 49030
dne 49031
intro 49032
gen 49033
gen 49034
gen 49035
mp 1053 48306 49036
intro 49037
= 562 1101
imp 49039 89
all 49040
imp 49041 89
+ 1106 127
= 17 49043
imp 49044 89
all 49045
imp 49046 89
imp 49047 89
imp 49042 49048
imp 49049 89
imp 49050 89
imp 1098 49051
imp 49052 89
imp 49053 89
imp 808 49054
imp 49055 89
imp 49056 89
all 49057
imp 49058 89
imp 49059 89
all 49060
imp 49061 89
imp 1126 104
imp 49062 49063
all 49064
all 49065
imp 1005 49066
all 49067
imp 812 884
all 49069
all 49070
= 562 795
imp 49072 89
all 49073
imp 49074 89
+ 800 127
= 17 49076
imp 49077 89
all 49078
imp 49079 89
imp 49080 89
imp 49075 49081
imp 49082 89
imp 49083 89
imp 49071 49084
imp 49085 89
imp 49086 89
imp 808 49087
imp 49088 89
imp 49089 89
all 49090
imp 49091 89
imp 49092 89
all 49093
imp 49094 89
imp 49071 848
imp 49096 89
imp 49097 89
imp 808 49098
imp 49099 89
imp 49100 89
all 49101
imp 49102 89
imp 49103 89
all 49104
imp 49105 89
imp 49106 104
imp 49095 49107
all 49108
all 49109
ind 1005
imp 812 935
all 49112
all 49113
imp 49114 848
imp 49115 89
imp 49116 89
imp 808 49117
imp 49118 89
imp 49119 89
all 49120
imp 49121 89
imp 49122 89
all 49123
imp 49124 89
imp 49125 860
spec 862 17 4882
spec 49126 1 49127
mp 49106 49128 4882
subst 18351 1 51 49129 18371
spec 49126 5 49127
mp 49095 49131 4882
subst 18350 51 1 49130 49132
intro 49133
intro 49134
gen 49135
gen 49136
mp 49110 49111 49137
= 17 43924
imp 49139 89
imp 47953 49140
imp 49141 89
imp 49142 89
all 49143
imp 46649 47817
all 49145
all 49146
s 23944
= 665 49148
imp 49149 89
all 49150
imp 49151 89
* 1 49148
+ 49153 112
= 17 49154
imp 49155 89
all 49156
imp 49157 89
imp 49158 89
imp 49152 49159
imp 49160 89
imp 49161 89
imp 49147 49162
imp 49163 89
imp 49164 89
imp 808 49165
imp 49166 89
imp 49167 89
all 49168
imp 49169 89
imp 49170 89
all 49171
imp 49172 89
= 5 42289
imp 49174 89
imp 49173 49175
imp 49176 89
imp 49177 89
all 49178
imp 49179 89
imp 47799 49180
imp 47998 904
imp 49182 89
imp 49183 89
imp 808 49184
imp 49185 89
imp 49186 89
all 49187
imp 49188 89
imp 49189 89
all 49190
imp 49191 89
= 5 43963
imp 49193 89
imp 47915 49194
imp 49195 89
imp 49196 89
all 49197
imp 49198 89
imp 49192 49199
all 49200
spec 976 112 4882
spec 49201 17 49202
spec 49181 5 49203
mp 49062 49204 4882
= 17 42289
imp 49206 89
imp 49173 49207
imp 49208 89
imp 49209 89
all 49210
imp 46785 47890
all 49212
all 49213
* 3314 5
s 49215
= 665 49216
imp 49217 89
all 49218
imp 49219 89
* 1 49216
+ 49221 112
= 17 49222
imp 49223 89
all 49224
imp 49225 89
imp 49226 89
imp 49220 49227
imp 49228 89
imp 49229 89
imp 49214 49230
imp 49231 89
imp 49232 89
imp 808 49233
imp 49234 89
imp 49235 89
all 49236
imp 49237 89
imp 49238 89
all 49239
imp 49240 89
imp 49241 49194
imp 49242 89
imp 49243 89
all 49244
imp 49245 89
imp 47871 49246
imp 868 47890
all 49248
all 49249
imp 49250 904
imp 49251 89
imp 49252 89
imp 808 49253
imp 49254 89
imp 49255 89
all 49256
imp 49257 89
imp 49258 89
all 49259
imp 49260 89
* 5 1453
s 49262
+ 49263 1
= 49264 818
imp 49265 89
all 49266
imp 49267 89
+ 823 49262
= 127 49269
imp 49270 89
all 49271
imp 49272 89
imp 49273 89
imp 49268 49274
imp 49275 89
imp 264 49276
imp 919 49277
all 49278
all 49279
imp 49280 954
imp 49281 89
imp 49282 89
imp 808 49283
imp 49284 89
imp 49285 89
all 49286
imp 49287 89
imp 49288 89
all 49289
imp 49290 89
= 5 42340
imp 49292 89
imp 49291 49293
imp 49294 89
imp 49295 89
all 49296
imp 49297 89
imp 49261 49298
all 49299
spec 976 127 4882
spec 49300 112 49301
spec 49247 5 49302
mp 47775 49303 4882
* 17 512
= 49305 1
mp 49206 4882 4882
intro 49307
intro 49308
mp 49208 4882 49309
intro 49310
dne 49311
subst 20228 17 42289 49312 20263
= 49305 43963
= 562 49148
imp 49315 89
all 49316
imp 49317 89
+ 49153 127
= 17 49319
imp 49320 89
all 49321
imp 49322 89
imp 49323 89
imp 49318 49324
imp 49325 89
imp 49326 89
imp 49147 49327
imp 49328 89
imp 49329 89
imp 808 49330
imp 49331 89
imp 49332 89
all 49333
imp 49334 89
imp 49335 89
all 49336
imp 49337 89
= 1374 49216
imp 49339 89
all 49340
imp 49341 89
+ 49221 364
= 17 49343
imp 49344 89
all 49345
imp 49346 89
imp 49347 89
imp 49342 49348
imp 49349 89
imp 49350 89
imp 49214 49351
imp 49352 89
imp 49353 89
imp 808 49354
imp 49355 89
imp 49356 89
all 49357
imp 49358 89
imp 49359 89
all 49360
imp 49361 89
imp 49241 18350
imp 49362 49363
imp 46824 49277
all 49365
all 49366
* 4483 5
s 49368
= 562 49369
imp 49370 89
all 49371
imp 49372 89
* 1 49369
+ 49374 127
= 17 49375
imp 49376 89
all 49377
imp 49378 89
imp 49379 89
imp 49373 49380
imp 49381 89
imp 49382 89
imp 49367 49383
imp 49384 89
imp 49385 89
imp 808 49386
imp 49387 89
imp 49388 89
all 49389
imp 49390 89
imp 49391 89
all 49392
imp 49393 89
= 665 49369
imp 49395 89
all 49396
imp 49397 89
+ 49374 112
= 17 49399
imp 49400 89
all 49401
imp 49402 89
imp 49403 89
imp 49398 49404
imp 49405 89
imp 49406 89
imp 49367 49407
imp 49408 89
imp 49409 89
imp 808 49410
imp 49411 89
imp 49412 89
all 49413
imp 49414 89
imp 49415 89
all 49416
imp 49417 89
imp 49418 104
imp 49394 49419
all 49420
spec 49421 5 4882
spec 49364 1 49422
= 112 1054
imp 49424 89
imp 49338 49425
mp 49338 4882 4882
intro 49427
intro 49428
mp 49426 4882 49429
intro 49430
dne 49431
mp 49338 49423 49432
mp 49173 4882 4882
intro 49434
intro 49435
mp 49208 4882 49436
intro 49437
dne 49438
mp 49173 49433 49439
refl 1054
law 49441
subst 49314 5 1 49440 49442
subst 49306 42289 17 49313 49443
mp 49424 4882 4882
intro 49445
intro 49446
mp 49426 4882 49447
intro 49448
dne 49449
subst 18736 1054 17 49444 49450
mp 18670 4882 49451
intro 49452
gen 49453
mp 49211 49304 49454
intro 49455
dne 49456
mp 37 4882 49457
intro 49458
gen 49459
mp 49144 49205 49460
intro 49461
dne 49462
intro 49463
intro 49464
gen 49465
gen 49466
intro 49467
gen 49468
mp 49068 49138 49469
gen 49470
mp 1007 49038 49471
intro 49472
imp 49144 89
= 112 42289
imp 49475 89
imp 49173 49476
imp 49477 89
imp 49478 89
all 49479
imp 49480 89
* 563 17
s 49482
= 7 49483
imp 49484 89
all 49485
imp 49486 89
* 1 49483
+ 49488 5
= 112 49489
imp 49490 89
all 49491
imp 49492 89
imp 49493 89
imp 49487 49494
imp 49495 89
imp 49496 89
all 49497
imp 45389 89
all 49499
imp 49500 89
all 49501
spec 274 5 4882
spec 49502 1 49503
spec 272 112 49504
= 127 43963
imp 49506 89
imp 49241 49507
imp 49508 89
imp 49509 89
all 49510
imp 49511 89
spec 49510 1 4882
= 127 801
imp 49514 89
all 49515
imp 49516 89
imp 49517 89
imp 799 49518
imp 49519 89
= 512 257
imp 49521 89
all 49522
imp 49523 89
imp 49524 89
imp 246 49525
imp 49526 89
= 512 47737
imp 49528 89
all 49529
imp 49530 89
imp 49531 89
imp 47736 49532
imp 49533 89
imp 49527 49534
imp 46580 49535
all 49536
all 49537
= 169 47928
imp 49539 89
all 49540
imp 49541 89
+ 47933 17
= 127 49543
imp 49544 89
all 49545
imp 49546 89
imp 49547 89
imp 49542 49548
imp 49549 89
imp 49550 89
imp 49538 49551
imp 49552 89
imp 49553 89
imp 49520 49554
imp 49555 89
imp 49556 89
all 49557
imp 49558 89
spec 49171 17 4882
= 793 48487
imp 49561 89
all 49562
imp 49563 89
+ 48492 51
= 112 49565
imp 49566 89
all 49567
imp 49568 89
imp 49569 89
imp 49564 49570
imp 49571 89
* 816 127
s 49573
= 922 49574
imp 49575 89
all 49576
imp 49577 89
* 1 49574
+ 49579 920
= 364 49580
imp 49581 89
all 49582
imp 49583 89
imp 49584 89
imp 49578 49585
imp 49586 89
imp 763 49587
imp 919 49588
all 49589
all 49590
imp 49591 49497
imp 49592 89
imp 49593 89
imp 49572 49594
imp 49595 89
spec 49557 5 4882
mp 49572 4882 4882
= 665 3314
imp 49599 89
all 49600
imp 49601 89
= 7 384
imp 49603 89
all 49604
imp 49605 89
* 1 384
+ 49607 5
= 512 49608
imp 49609 89
all 49610
imp 49611 89
imp 49612 89
imp 49606 49613
imp 49614 89
* 4940 364
s 49616
= 47732 49617
imp 49618 89
all 49619
imp 49620 89
* 1 49617
+ 49622 47730
= 512 49623
imp 49624 89
all 49625
imp 49626 89
imp 49627 89
imp 49621 49628
imp 49629 89
imp 49615 49630
imp 49602 49631
* 816 512
s 49633
= 47804 49634
imp 49635 89
all 49636
imp 49637 89
* 1 49634
+ 49639 47802
= 519 49640
imp 49641 89
all 49642
imp 49643 89
imp 49644 89
imp 49638 49645
imp 49646 89
imp 528 49647
imp 46792 49648
all 49649
spec 49650 5 4882
spec 49632 1 49651
= 4473 1091
imp 49653 89
all 49654
imp 49655 89
imp 41067 16804
imp 31059 49657
spec 45474 512 45475
spec 49658 864 49659
mp 919 49660 4882
spec 102 512 4882
mp 49656 49661 49662
mp 1095 49652 49663
mp 763 49664 4882
intro 49665
intro 49666
gen 49667
gen 49668
mp 49591 4882 49669
mp 49496 49670 4882
intro 49671
mp 49593 49598 49672
intro 49673
mp 49596 49597 49674
intro 49675
mp 49559 49560 49676
intro 49677
mp 49173 4882 49678
* 1099 17
s 49680
= 815 49681
imp 49682 89
all 49683
imp 49684 89
* 1 49681
+ 49686 813
= 112 49687
imp 49688 89
all 49689
imp 49690 89
imp 49691 89
imp 49685 49692
imp 49693 89
= 562 49681
imp 49695 89
all 49696
imp 49697 89
+ 49686 127
= 112 49699
imp 49700 89
all 49701
imp 49702 89
imp 49703 89
imp 49698 49704
imp 49705 89
* 3762 112
s 49707
= 1374 49708
imp 49709 89
all 49710
imp 49711 89
* 1 49708
+ 49713 364
= 127 49714
imp 49715 89
all 49716
imp 49717 89
imp 49718 89
imp 49712 49719
imp 49720 89
= 7 49708
imp 49722 89
all 49723
imp 49724 89
+ 49713 5
= 127 49726
imp 49727 89
all 49728
imp 49729 89
imp 49730 89
imp 49725 49731
imp 49732 89
imp 49733 18736
imp 49721 49734
* 3805 127
s 49736
= 169 49737
imp 49738 89
all 49739
imp 49740 89
* 1 49737
+ 49742 17
= 364 49743
imp 49744 89
all 49745
imp 49746 89
imp 49747 89
imp 49741 49748
imp 49749 89
= 7 49737
imp 49751 89
all 49752
imp 49753 89
+ 49742 5
= 364 49755
imp 49756 89
all 49757
imp 49758 89
imp 49759 89
imp 49754 49760
imp 49761 89
imp 49762 104
imp 49750 49763
all 49764
= 169 384
imp 49766 89
all 49767
imp 49768 89
+ 49607 17
= 512 49770
imp 49771 89
all 49772
imp 49773 89
imp 49774 89
imp 49769 49775
imp 49776 89
imp 49615 104
imp 49777 49778
all 49779
all 49780
= 519 462
imp 49782 89
all 49783
imp 49784 89
imp 49785 89
imp 460 49786
imp 49787 89
= 519 617
imp 49789 89
all 49790
imp 49791 89
imp 49792 89
imp 616 49793
imp 49794 89
imp 49795 104
imp 49788 49796
all 49797
all 49798
all 49799
spec 630 17 4882
spec 49800 5 49801
spec 49781 561 49802
spec 49765 112 49803
spec 49735 42289 49804
mp 49706 49805 4882
* 864 112
s 49807
= 7 49808
imp 49809 89
all 49810
imp 49811 89
* 1 49808
+ 49813 5
= 127 49814
imp 49815 89
all 49816
imp 49817 89
imp 49818 89
imp 49812 49819
imp 49820 89
= 871 49708
imp 49822 89
all 49823
imp 49824 89
+ 49713 869
= 127 49826
imp 49827 89
all 49828
imp 49829 89
imp 49830 89
imp 49825 49831
imp 49832 89
imp 49821 49833
imp 9511 49834
imp 1095 49588
all 49836
spec 49837 127 4882
spec 49835 1 49838
mp 9395 49839 12875
mp 49496 49840 4882
mp 49694 49806 49841
mp 49475 49679 49842
intro 49843
mp 49478 49513 49844
intro 49845
mp 49512 4882 49846
intro 49847
gen 49848
mp 49498 49505 49849
intro 49850
dne 49851
intro 49852
mp 903 4882 4882
intro 49854
intro 49855
mp 905 4882 49856
intro 49857
dne 49858
mp 903 49853 49859
intro 49860
mp 887 4882 4882
intro 49862
intro 49863
mp 905 4882 49864
intro 49865
dne 49866
mp 887 49861 49867
intro 49868
mp 906 4882 4882
intro 49870
intro 49871
mp 908 4882 49872
intro 49873
dne 49874
mp 906 49869 49875
intro 49876
mp 908 4882 49014
intro 49878
dne 49879
mp 808 49877 49880
intro 49881
mp 909 49882 4882
mp 49481 4882 49883
intro 49884
gen 49885
mp 911 4882 49886
intro 49887
dne 49888
mp 49474 4882 49889
intro 49890
gen 49891
mp 914 4882 49892
intro 49893
dne 49894
intro 49895
gen 49896
gen 49897
gen 49898
mp 977 49473 49899
intro 49900
= 5 51
= 17 51
= 562 48487
imp 49904 89
all 49905
imp 49906 89
+ 48492 127
= 112 49908
imp 49909 89
all 49910
imp 49911 89
imp 49912 89
imp 49907 49913
imp 49914 89
imp 48500 1720
imp 49915 49916
= 169 48455
imp 49918 89
all 49919
imp 49920 89
+ 48460 17
= 127 49922
imp 49923 89
all 49924
imp 49925 89
imp 49926 89
imp 49921 49927
imp 49928 89
= 7 48455
imp 49930 89
all 49931
imp 49932 89
+ 48460 5
= 127 49934
imp 49935 89
all 49936
imp 49937 89
imp 49938 89
imp 49933 49939
imp 49940 89
imp 49941 104
imp 49929 49942
all 49943
= 512 462
imp 49945 89
all 49946
imp 49947 89
imp 49948 89
imp 460 49949
imp 49950 89
= 512 617
imp 49952 89
all 49953
imp 49954 89
imp 49955 89
imp 616 49956
imp 49957 89
imp 49958 104
imp 49951 49959
all 49960
all 49961
all 49962
spec 630 5 4882
spec 49963 1 49964
spec 628 0 49965
spec 49944 17 49966
spec 49917 51 49967
mp 847 49968 4882
mp 808 49969 4882
intro 49970
mp 847 4882 4882
intro 49972
intro 49973
mp 849 4882 49974
intro 49975
dne 49976
mp 847 49971 49977
intro 49978
mp 835 4882 4882
intro 49980
intro 49981
mp 849 4882 49982
intro 49983
dne 49984
mp 835 49979 49985
intro 49986
mp 850 4882 4882
intro 49988
intro 49989
mp 852 4882 49990
intro 49991
dne 49992
mp 850 49987 49993
intro 49994
mp 852 4882 49014
intro 49996
dne 49997
mp 808 49995 49998
intro 49999
mp 853 50000 4882
mp 49903 4882 50001
intro 50002
gen 50003
mp 855 4882 50004
intro 50005
dne 50006
mp 49902 4882 50007
intro 50008
gen 50009
mp 858 4882 50010
intro 50011
dne 50012
intro 50013
gen 50014
gen 50015
mp 863 49901 50016
intro 50017
+ 222 5
+ 50019 1
= 50020 18
imp 50021 89
all 50022
imp 50023 89
+ 561 5
+ 50025 1
= 50026 135
imp 50027 89
all 50028
imp 50029 89
imp 50030 720
+ 563 5
+ 50032 1
= 50033 18
imp 50034 89
all 50035
imp 50036 89
imp 50037 19059
all 50038
spec 166 168 4882
spec 50039 5 50040
spec 50031 1 50041
= 50020 778
imp 50043 89
all 50044
imp 50045 89
+ 561 17
+ 50047 1
= 50048 721
imp 50049 89
all 50050
imp 50051 89
= 50048 5
imp 50053 89
all 50054
imp 50055 89
imp 32496 50056
imp 50052 50057
+ 563 112
+ 50059 1
= 50060 17
imp 50061 89
all 50062
imp 50063 89
= 50060 5
imp 50065 89
all 50066
imp 50067 89
imp 108 50068
imp 50064 50069
all 50070
s 25
spec 125 169 4882
spec 50071 50072 50073
spec 50058 8 50074
= 169 50072
= 50019 1
imp 50077 50056
spec 110 169 4882
spec 50078 50072 50079
= 665 32588
spec 11 17 4882
spec 50081 1 50082
mp 50076 50080 50083
mp 50046 50075 50084
mp 783 50085 4882
mp 50024 50042 50086
intro 50087
gen 50088
gen 50089
gen 50090
mp 791 50018 50091
intro 50092
imp 204 89
spec 559 1 4882
spec 558 5 50095
mp 50094 50096 4882
mp 186 4882 50097
intro 50098
dne 50099
intro 50100
gen 50101
gen 50102
mp 777 50093 50103
intro 50104
imp 46901 89
all 50106
imp 748 89
all 50108
imp 50109 89
= 1154 257
imp 50111 89
all 50112
imp 50113 89
imp 50114 89
imp 246 50115
imp 50116 89
imp 50117 89
all 50118
imp 50119 89
all 50120
spec 274 512 4882
spec 50121 364 50122
spec 50110 5 50123
= 169 46888
imp 50125 89
all 50126
imp 50127 89
+ 46893 17
= 690 50129
imp 50130 89
all 50131
imp 50132 89
imp 50133 89
imp 50128 50134
imp 50135 89
* 561 690
s 50137
= 7 50138
imp 50139 89
all 50140
imp 50141 89
* 1 50138
+ 50143 5
= 739 50144
imp 50145 89
all 50146
imp 50147 89
imp 50148 89
imp 50142 50149
imp 50150 89
= 169 46613
imp 50152 89
all 50153
imp 50154 89
+ 46618 17
= 519 50156
imp 50157 89
all 50158
imp 50159 89
imp 50160 89
imp 50155 50161
imp 50162 89
imp 46626 104
imp 50163 50164
* 563 519
s 50166
= 169 50167
imp 50168 89
all 50169
imp 50170 89
* 1 50167
+ 50172 17
= 690 50173
imp 50174 89
all 50175
imp 50176 89
imp 50177 89
imp 50171 50178
imp 50179 89
= 7 50167
imp 50181 89
all 50182
imp 50183 89
+ 50172 5
= 690 50185
imp 50186 89
all 50187
imp 50188 89
imp 50189 89
imp 50184 50190
imp 50191 89
imp 50192 104
imp 50180 50193
all 50194
= 169 45496
imp 50196 89
all 50197
imp 50198 89
+ 45501 17
= 739 50200
imp 50201 89
all 50202
imp 50203 89
imp 50204 89
imp 50199 50205
imp 50206 89
imp 45509 104
imp 50207 50208
all 50209
all 50210
= 1154 462
imp 50212 89
all 50213
imp 50214 89
imp 50215 89
imp 460 50216
imp 50217 89
= 1154 617
imp 50219 89
all 50220
imp 50221 89
imp 50222 89
imp 616 50223
imp 50224 89
imp 50225 104
imp 50218 50226
all 50227
all 50228
all 50229
spec 630 364 4882
spec 50230 127 50231
spec 50211 17 50232
spec 50195 1 50233
spec 50165 5 50234
imp 50151 46626
imp 1233 50236
imp 683 3127
all 50238
spec 50239 17 4882
spec 50237 1 50240
mp 4098 50241 4882
mp 46901 50242 4882
mp 49615 50235 50243
mp 49777 50244 4882
subst 50151 1 5 50245 4882
mp 50136 4882 50246
intro 50247
gen 50248
mp 50107 50124 50249
intro 50250
dne 50251
intro 50252
intro 50253
intro 50254
gen 50255
gen 50256
gen 50257
gen 50258
gen 50259
gen 50260
gen 50261
mp 773 50105 50262
intro 50263
= 50048 135
imp 50265 89
all 50266
imp 50267 89
= 722 50047
imp 50269 89
all 50270
imp 50271 89
s 43692
+ 50273 1
= 50274 50059
imp 50275 89
all 50276
imp 50277 89
= 50274 5
imp 50279 89
all 50280
imp 50281 89
imp 50068 50282
imp 50278 50283
s 1535
+ 50285 1
= 50286 17
imp 50287 89
all 50288
imp 50289 89
= 50286 5
imp 50291 89
all 50292
imp 50293 89
imp 108 50294
imp 50290 50295
all 50296
spec 125 778 4882
spec 50297 50019 50298
spec 50284 25 50299
= 778 50019
= 721 1
imp 50302 50282
spec 110 778 4882
spec 50303 50019 50304
= 1 50047
= 562 32336
spec 11 112 4882
spec 50307 5 50308
refl 50019
law 50310
subst 50306 50019 778 50309 50311
mp 50301 50305 50312
mp 50272 50300 50313
= 50060 26644
imp 50315 89
all 50316
imp 50317 89
imp 121 50318
imp 18979 50319
+ 864 17
+ 50321 1
= 50322 475
imp 50323 89
all 50324
imp 50325 89
imp 108 50326
imp 4794 50327
all 50328
+ 28910 1
= 50330 135
imp 50331 89
all 50332
imp 50333 89
imp 108 50334
imp 19522 50335
all 50336
all 50337
spec 144 222 4882
spec 50338 17 50339
spec 50329 5 50340
spec 50320 1 50341
mp 720 50342 4882
mp 108 50343 4882
mp 50268 50314 50344
intro 50345
intro 50346
gen 50347
gen 50348
gen 50349
gen 50350
mp 732 50264 50351
intro 50352
imp 363 322
imp 283 50354
all 50355
+ 32557 1
= 50357 5
imp 50358 89
all 50359
imp 50360 89
imp 50361 89
imp 50356 50362
imp 50363 89
imp 50364 89
imp 283 50365
imp 50366 89
imp 50367 89
all 50368
+ 512 112
+ 50370 1
= 50371 5
imp 50372 89
all 50373
imp 50374 89
imp 50375 89
imp 325 50376
imp 50377 89
imp 50378 89
imp 283 50379
imp 50380 89
imp 50381 89
all 50382
imp 50383 89
spec 335 113 4882
spec 50384 5 50385
imp 919 7361
all 50387
all 50388
imp 50389 89
imp 989 50390
imp 50391 89
imp 50392 89
all 50393
imp 50394 89
imp 50395 89
all 50396
imp 50397 89
imp 699 650
imp 683 50399
all 50400
all 50401
imp 50402 89
all 50403
imp 24689 322
imp 283 50405
all 50406
imp 748 650
imp 919 50408
all 50409
all 50410
imp 50411 89
all 50412
imp 50413 89
imp 19040 50414
imp 50407 50415
imp 283 50416
= 4473 5
imp 50418 89
all 50419
imp 50420 89
imp 1163 650
imp 511 50422
all 50423
all 50424
imp 50425 89
all 50426
imp 50427 89
imp 50421 50428
imp 325 50429
imp 283 50430
all 50431
= 1216 521
imp 50433 89
all 50434
imp 50435 89
imp 50436 89
imp 518 50437
imp 50438 89
imp 50439 650
imp 511 50440
all 50441
all 50442
imp 50443 89
all 50444
imp 50445 89
imp 41067 50446
imp 325 50447
imp 283 50448
all 50449
all 50450
spec 663 127 4882
spec 50451 112 50452
spec 50432 17 50453
spec 50417 1 50454
mp 283 50455 4882
mp 50356 50456 4882
= 4786 32557
imp 50458 89
all 50459
imp 50460 89
= 4478 50370
imp 50462 89
all 50463
imp 50464 89
imp 50375 19040
imp 50465 50466
= 4473 17
imp 50468 89
all 50469
imp 50470 89
imp 108 50421
imp 50471 50472
all 50473
spec 125 127 4882
spec 50474 26644 50475
spec 50467 1 50476
= 26644 26644
spec 50459 5 4882
refl 26644
law 50480
mp 50478 50479 50481
intro 50482
mp 50461 50477 50483
mp 50361 50484 4882
mp 22506 50457 50485
= 1374 47928
imp 50487 89
all 50488
imp 50489 89
+ 47933 364
= 17 50491
imp 50492 89
all 50493
imp 50494 89
imp 50495 89
imp 50490 50496
imp 50497 89
imp 46580 1164
all 50499
all 50500
imp 50501 89
imp 50498 50502
imp 50503 89
imp 50504 89
all 50505
imp 50506 89
imp 50507 89
all 50508
imp 50509 89
s 47410
= 562 50511
imp 50512 89
all 50513
imp 50514 89
* 1 50511
+ 50516 127
= 5 50517
imp 50518 89
all 50519
imp 50520 89
imp 50521 89
imp 50515 50522
imp 50523 89
= 127 2741
imp 50525 89
all 50526
imp 50527 89
imp 50528 89
imp 2739 50529
imp 50530 89
= 112 2741
imp 50532 89
all 50533
imp 50534 89
imp 50535 89
imp 2739 50536
imp 50537 89
imp 50531 50538
imp 919 50539
all 50540
all 50541
imp 50542 89
imp 50524 50543
imp 50544 89
imp 50545 89
all 50546
imp 24689 416
imp 283 50548
all 50549
imp 22544 497
imp 283 50551
all 50552
* 864 127
s 50554
= 169 50555
imp 50556 89
all 50557
imp 50558 89
* 1 50555
+ 50560 17
= 5 50561
imp 50562 89
all 50563
imp 50564 89
imp 50565 89
imp 50559 50566
imp 50567 89
= 364 521
imp 50569 89
all 50570
imp 50571 89
imp 50572 89
imp 518 50573
imp 50574 89
imp 50575 535
imp 46580 50576
all 50577
all 50578
imp 50579 89
imp 50568 50580
imp 50581 89
imp 50582 89
all 50583
imp 50584 89
imp 318 50585
imp 50553 50586
imp 493 50587
imp 318 368
imp 283 50589
all 50590
= 5 49770
imp 50592 89
all 50593
imp 50594 89
imp 50595 89
imp 49769 50596
imp 50597 89
= 512 692
imp 50599 89
all 50600
imp 50601 89
imp 50602 89
imp 689 50603
imp 50604 89
= 112 692
imp 50606 89
all 50607
imp 50608 89
imp 50609 89
imp 689 50610
imp 50611 89
imp 50605 50612
imp 511 50613
all 50614
all 50615
imp 50616 89
imp 50598 50617
imp 50618 89
imp 50619 89
all 50620
imp 50621 89
imp 363 50622
imp 50591 50623
imp 359 50624
all 50625
spec 551 1 4882
spec 550 5 50627
spec 50626 112 50628
spec 50588 17 50629
mp 279 50630 4882
mp 50550 50631 4882
= 50371 17
imp 50633 89
all 50634
imp 50635 89
= 113 50370
imp 50637 89
all 50638
imp 50639 89
= 128 12664
imp 50641 89
all 50642
imp 50643 89
+ 12664 1
= 50645 5
imp 50646 89
all 50647
imp 50648 89
imp 50649 635
imp 50644 50650
= 4786 17
imp 50652 89
all 50653
imp 50654 89
imp 108 22506
imp 50655 50656
all 50657
spec 125 17 4882
spec 50658 32557 50659
spec 50651 5 50660
+ 17 364
= 50662 32557
spec 50638 364 4882
spec 21140 364 21141
mp 50663 50664 50665
intro 50666
mp 50640 50661 50667
mp 50636 50668 4882
mp 117 50632 50669
= 1619 49148
imp 50671 89
all 50672
imp 50673 89
+ 49153 512
= 17 50675
imp 50676 89
all 50677
imp 50678 89
imp 50679 89
imp 50674 50680
imp 50681 89
imp 46649 7508
all 50683
all 50684
imp 50685 89
imp 50682 50686
imp 50687 89
imp 50688 89
all 50689
imp 50690 89
imp 50691 89
all 50692
imp 50693 89
spec 50692 1 4882
imp 748 50538
imp 919 50696
all 50697
all 50698
imp 50699 89
imp 50524 50700
imp 50701 89
spec 50505 17 4882
mp 50524 4882 4882
= 364 45440
imp 50705 89
all 50706
imp 50707 89
imp 50708 89
imp 45438 50709
imp 50710 89
= 127 45440
imp 50712 89
all 50713
imp 50714 89
imp 50715 89
imp 45438 50716
imp 50717 89
imp 50711 50718
imp 31059 50719
= 364 692
imp 50721 89
all 50722
imp 50723 89
imp 50724 89
imp 689 50725
imp 50726 89
imp 50605 50727
imp 46649 50728
all 50729
spec 50730 5 4882
spec 50720 1 50731
mp 919 50732 4882
* 222 739
s 50734
= 7 50735
imp 50736 89
all 50737
imp 50738 89
* 1 50735
+ 50740 5
= 1154 50741
imp 50742 89
all 50743
imp 50744 89
imp 50745 89
imp 50739 50746
imp 50747 89
imp 50748 50711
imp 31059 50749
imp 1225 50605
imp 46649 50751
all 50752
spec 50753 5 4882
spec 50750 1 50754
mp 919 50755 4882
mp 748 50756 4882
mp 50531 50733 50757
intro 50758
intro 50759
gen 50760
gen 50761
mp 50699 50704 50762
intro 50763
mp 50702 50703 50764
intro 50765
mp 50507 50695 50766
intro 50767
intro 50768
mp 50542 4882 4882
intro 50770
intro 50771
mp 50544 4882 50772
intro 50773
dne 50774
mp 50542 50769 50775
intro 50776
intro 50704
intro 50778
mp 50544 4882 50779
intro 50780
dne 50781
mp 50524 50777 50782
intro 50783
mp 50545 50784 4882
mp 50694 4882 50785
intro 50786
gen 50787
mp 50547 50670 50788
intro 50789
dne 50790
mp 50510 4882 50791
intro 50792
gen 50793
mp 50404 50486 50794
intro 50795
dne 50796
intro 50797
mp 50361 4882 4882
intro 50799
intro 50800
mp 50363 4882 50801
intro 50802
dne 50803
mp 50361 50798 50804
intro 50805
mp 50356 4882 4882
intro 50807
intro 50808
mp 50363 4882 50809
intro 50810
dne 50811
mp 50356 50806 50812
intro 50813
mp 50364 4882 4882
intro 50815
intro 50816
mp 50366 4882 50817
intro 50818
dne 50819
mp 50364 50814 50820
intro 50821
mp 283 4882 4882
intro 50823
intro 50824
mp 50366 4882 50825
intro 50826
dne 50827
mp 283 50822 50828
intro 50829
mp 50367 50830 4882
mp 50398 4882 50831
intro 50832
gen 50833
mp 50369 50386 50834
intro 50835
dne 50836
gen 50837
gen 50838
gen 50839
gen 50840
mp 716 50353 50841
intro 50842
imp 699 50538
imp 17793 50844
all 50845
all 50846
imp 50847 89
all 50848
imp 50849 89
imp 318 50850
all 50851
= 25 17
imp 50853 89
all 50854
imp 50855 89
spec 50851 5 4882
spec 92 5 4882
mp 50856 50857 50858
intro 50859
imp 17418 50844
all 50861
all 50862
imp 50863 89
all 50864
imp 50865 89
imp 423 50866
imp 50851 50867
all 50868
imp 812 651
all 50870
all 50871
imp 50872 89
all 50873
imp 50874 89
imp 46524 50875
ind 50851
= 0 257
imp 50878 89
all 50879
imp 50880 89
imp 50881 89
imp 246 50882
imp 50883 89
imp 2748 50884
imp 812 50885
all 50886
all 50887
spec 50873 0 4882
mp 50888 50889 46538
intro 50890
intro 50891
mp 50876 50877 50892
mp 318 4882 4882
imp 748 535
imp 46400 50895
all 50896
all 50897
imp 50898 89
all 50899
imp 50900 89
imp 45447 89
all 50902
spec 46631 5 46644
imp 1163 50612
imp 868 50905
all 50906
all 50907
imp 50908 89
all 50909
imp 50910 89
* 561 364
s 50912
= 169 50913
imp 50914 89
all 50915
imp 50916 89
* 1 50913
+ 50918 17
= 5 50919
imp 50920 89
all 50921
imp 50922 89
imp 50923 89
imp 50917 50924
imp 50925 89
imp 50727 50612
imp 683 50927
all 50928
all 50929
imp 50930 89
imp 50926 50931
imp 50932 89
imp 50933 89
all 50934
= 216 364
imp 50936 89
all 50937
imp 50938 89
= 59 512
imp 50940 89
all 50941
imp 50942 89
imp 24689 50943
imp 283 50944
all 50945
* 563 512
s 50947
= 169 50948
imp 50949 89
all 50950
imp 50951 89
* 1 50948
+ 50953 17
= 5 50954
imp 50955 89
all 50956
imp 50957 89
imp 50958 89
imp 50952 50959
imp 50960 89
= 512 741
imp 50962 89
all 50963
imp 50964 89
imp 50965 89
imp 738 50966
imp 50967 89
= 112 741
imp 50969 89
all 50970
imp 50971 89
imp 50972 89
imp 738 50973
imp 50974 89
imp 50968 50975
imp 919 50976
all 50977
all 50978
imp 50979 89
imp 50961 50980
imp 50981 89
imp 50982 89
all 50983
imp 50984 89
imp 24689 50985
imp 50946 50986
imp 50939 50987
= 216 512
imp 50989 89
all 50990
imp 50991 89
= 59 519
imp 50993 89
all 50994
imp 50995 89
imp 318 50996
imp 283 50997
all 50998
= 5 50129
imp 51000 89
all 51001
imp 51002 89
imp 51003 89
imp 50128 51004
imp 51005 89
= 519 1156
imp 51007 89
all 51008
imp 51009 89
imp 51010 89
imp 1153 51011
imp 51012 89
= 112 1156
imp 51014 89
all 51015
imp 51016 89
imp 51017 89
imp 1153 51018
imp 51019 89
imp 51013 51020
imp 511 51021
all 51022
all 51023
imp 51024 89
imp 51006 51025
imp 51026 89
imp 51027 89
all 51028
imp 51029 89
imp 22544 51030
imp 50999 51031
imp 50992 51032
all 51033
= 690 521
imp 51035 89
all 51036
imp 51037 89
imp 51038 89
imp 518 51039
imp 51040 89
imp 51041 535
imp 511 51042
all 51043
all 51044
imp 51045 89
imp 507 51046
imp 51047 89
imp 51048 89
all 51049
imp 51050 89
imp 318 51051
imp 500 51052
imp 493 51053
all 51054
all 51055
spec 551 5 4882
spec 51056 112 51057
spec 51034 17 51058
spec 50988 1 51059
mp 359 51060 4882
= 8 519
imp 51062 89
all 51063
imp 51064 89
imp 51065 50943
imp 283 51066
spec 51067 1 4882
mp 283 51068 4882
= 25 364
imp 51070 89
all 51071
imp 51072 89
imp 22506 108
imp 51073 51074
spec 124 112 24434
spec 51075 364 51076
mp 363 51077 4882
mp 22502 51078 4882
mp 22544 51069 51079
intro 51080
intro 51081
gen 51082
mp 371 51061 51083
= 4473 127
imp 51085 89
all 51086
imp 51087 89
imp 41067 108
imp 47116 51089
spec 124 512 24434
spec 51090 112 51091
* 561 519
s 51093
= 7 51094
imp 51095 89
all 51096
imp 51097 89
* 1 51094
+ 51099 5
= 690 51100
imp 51101 89
all 51102
imp 51103 89
imp 51104 89
imp 51098 51105
imp 51106 89
= 8 690
imp 51108 89
all 51109
imp 51110 89
imp 51107 51111
= 8 739
imp 51113 89
all 51114
imp 51115 89
imp 748 51116
all 51117
= 8 1154
imp 51119 89
all 51120
imp 51121 89
imp 50117 51122
all 51123
all 51124
spec 556 512 4882
spec 51125 364 51126
spec 51118 17 51127
spec 51112 1 51128
mp 45447 51129 4882
mp 51065 51092 51130
mp 51088 51131 4882
mp 363 51084 51132
imp 1225 50975
imp 1095 51134
all 51135
all 51136
imp 51137 89
all 51138
imp 51139 89
spec 51138 1 4882
imp 34910 89
= 512 45502
imp 51143 89
all 51144
imp 51145 89
imp 51146 89
imp 45500 51147
imp 51148 89
= 127 45502
imp 51150 89
all 51151
imp 51152 89
imp 51153 89
imp 45500 51154
imp 51155 89
imp 51149 51156
imp 41077 51157
= 364 1156
imp 51159 89
all 51160
imp 51161 89
imp 51162 89
imp 1153 51163
imp 51164 89
imp 51013 51165
imp 46580 51166
all 51167
spec 51168 5 4882
spec 51158 1 51169
mp 683 51170 4882
* 222 1154
s 51172
= 7 51173
imp 51174 89
all 51175
imp 51176 89
* 1 51173
+ 51178 5
= 1216 51179
imp 51180 89
all 51181
imp 51182 89
imp 51183 89
imp 51177 51184
imp 51185 89
imp 51186 51149
imp 41077 51187
imp 1462 51013
imp 46580 51189
all 51190
spec 51191 5 4882
spec 51188 1 51192
mp 683 51193 4882
mp 1163 51194 4882
mp 50727 51171 51195
intro 51196
spec 47118 364 47119
spec 41598 364 41599
mp 868 51199 4882
mp 22527 51198 51200
mp 51142 51201 4882
mp 683 51197 51202
mp 50612 4882 51203
intro 51204
= 127 44503
imp 51206 89
all 51207
imp 51208 89
imp 51209 89
imp 44502 51210
imp 51211 89
* 864 739
s 51213
= 7 51214
imp 51215 89
all 51216
imp 51217 89
* 1 51214
+ 51219 5
= 1154 51220
imp 51221 89
all 51222
imp 51223 89
imp 51224 89
imp 51218 51225
imp 51226 89
* 1091 690
s 51228
= 7 51229
imp 51230 89
all 51231
imp 51232 89
* 1 51229
+ 51234 5
= 127 51235
imp 51236 89
all 51237
imp 51238 89
imp 51239 89
imp 51233 51240
imp 51241 89
= 562 51214
imp 51243 89
all 51244
imp 51245 89
+ 51219 127
= 1154 51247
imp 51248 89
all 51249
imp 51250 89
imp 51251 89
imp 51246 51252
imp 51253 89
* 1091 1154
s 51255
= 1374 51256
imp 51257 89
all 51258
imp 51259 89
* 1 51256
+ 51261 364
= 1216 51262
imp 51263 89
all 51264
imp 51265 89
imp 51266 89
imp 51260 51267
imp 51268 89
= 7 51256
imp 51270 89
all 51271
imp 51272 89
+ 51261 5
= 1216 51274
imp 51275 89
all 51276
imp 51277 89
imp 51278 89
imp 51273 51279
imp 51280 89
imp 51281 18736
imp 51269 51282
* 3314 1216
s 51284
= 169 51285
imp 51286 89
all 51287
imp 51288 89
* 1 51285
+ 51290 17
= 1453 51291
imp 51292 89
all 51293
imp 51294 89
imp 51295 89
imp 51289 51296
imp 51297 89
= 7 51285
imp 51299 89
all 51300
imp 51301 89
+ 51290 5
= 1453 51303
imp 51304 89
all 51305
imp 51306 89
imp 51307 89
imp 51302 51308
imp 51309 89
imp 51310 104
imp 51298 51311
all 51312
* 222 1453
s 51314
= 169 51315
imp 51316 89
all 51317
imp 51318 89
* 1 51315
+ 51320 17
= 2085 51321
imp 51322 89
all 51323
imp 51324 89
imp 51325 89
imp 51319 51326
imp 51327 89
= 7 51315
imp 51329 89
all 51330
imp 51331 89
+ 51320 5
= 2085 51333
imp 51334 89
all 51335
imp 51336 89
imp 51337 89
imp 51332 51338
imp 51339 89
imp 51340 104
imp 51328 51341
all 51342
all 51343
= 2402 462
imp 51345 89
all 51346
imp 51347 89
imp 51348 89
imp 460 51349
imp 51350 89
= 2402 617
imp 51352 89
all 51353
imp 51354 89
imp 51355 89
imp 616 51356
imp 51357 89
imp 51358 104
imp 51351 51359
all 51360
all 51361
all 51362
spec 630 739 4882
spec 51363 690 51364
spec 51344 364 51365
spec 51313 112 51366
spec 51283 1 51367
mp 51254 51368 4882
mp 51227 51369 4882
subst 51242 112 1 51370 4882
intro 51371
* 6 1154
s 51373
= 169 51374
imp 51375 89
all 51376
imp 51377 89
* 1 51374
+ 51379 17
= 1216 51380
imp 51381 89
all 51382
imp 51383 89
imp 51384 89
imp 51378 51385
imp 51386 89
= 1 512
refl 364
law 51389
subst 51388 364 5 34989 51390
subst 51387 5 364 51391 4882
mp 51227 51372 51392
subst 51212 364 5 34989 51393
mp 50612 4882 51394
intro 51395
mp 51142 51205 51396
intro 51397
dne 51398
intro 51399
intro 51400
gen 51401
gen 51402
mp 50908 51141 51403
intro 51404
intro 51405
mp 50930 4882 4882
intro 51407
intro 51408
mp 50932 4882 51409
intro 51410
dne 51411
mp 50930 51406 51412
intro 51413
mp 50926 4882 4882
intro 51415
intro 51416
mp 50932 4882 51417
intro 51418
dne 51419
mp 50926 51414 51420
intro 51421
mp 50933 51422 4882
mp 51140 4882 51423
intro 51424
gen 51425
mp 50935 51133 51426
intro 51427
dne 51428
mp 50911 4882 51429
intro 51430
gen 51431
mp 50903 50904 51432
intro 51433
dne 51434
mp 50901 4882 51435
intro 51436
gen 51437
mp 50849 50894 51438
intro 51439
dne 51440
intro 51441
spec 24433 17 24435
mp 102 51443 24437
mp 423 51444 4882
mp 318 51442 51445
intro 51446
intro 51447
gen 51448
mp 50869 50893 51449
mp 50852 50860 51450
intro 51451
intro 51452
intro 51453
gen 51454
gen 51455
gen 51456
gen 51457
mp 664 50843 51458
intro 51459
+ 470 5
= 51461 364
imp 51462 89
all 51463
imp 51464 89
imp 51465 89
imp 616 51466
imp 51467 89
+ 470 17
= 51469 364
imp 51470 89
all 51471
imp 51472 89
imp 51473 89
imp 460 51474
imp 51475 89
= 665 50913
imp 51477 89
all 51478
imp 51479 89
* 50913 1
+ 51481 112
= 51482 512
imp 51483 89
all 51484
imp 51485 89
imp 51486 89
imp 51480 51487
imp 51488 89
= 7 50913
imp 51490 89
all 51491
imp 51492 89
+ 51481 5
= 51494 512
imp 51495 89
all 51496
imp 51497 89
imp 51498 89
imp 51493 51499
imp 51500 89
imp 51501 18350
imp 51489 51502
* 50948 1
+ 51504 17
= 51505 519
imp 51506 89
all 51507
imp 51508 89
imp 51509 89
imp 50952 51510
imp 51511 89
= 7 50948
imp 51513 89
all 51514
imp 51515 89
+ 51504 5
= 51517 519
imp 51518 89
all 51519
imp 51520 89
imp 51521 89
imp 51516 51522
imp 51523 89
imp 51524 104
imp 51512 51525
all 51526
= 587 690
imp 51528 89
all 51529
imp 51530 89
imp 51531 89
imp 586 51532
imp 51533 89
= 228 690
imp 51535 89
all 51536
imp 51537 89
imp 51538 89
imp 226 51539
imp 51540 89
imp 51541 104
imp 51534 51542
all 51543
all 51544
spec 606 127 4882
spec 51545 241 51546
spec 51527 5 51547
spec 51503 1 51548
+ 50918 5
= 512 51550
imp 51551 89
all 51552
imp 51553 89
imp 51554 89
imp 51493 51555
imp 51556 89
imp 51557 51501
* 514 1
+ 51559 5
= 51560 519
imp 51561 89
all 51562
imp 51563 89
imp 51564 89
imp 518 51565
imp 51566 89
imp 528 51567
all 51568
= 248 690
imp 51570 89
all 51571
imp 51572 89
imp 51573 89
imp 246 51574
imp 51575 89
imp 46453 51576
all 51577
all 51578
spec 611 127 4882
spec 51579 112 51580
spec 51569 17 51581
spec 51558 5 51582
mp 469 51583 4882
mp 51476 51549 51584
spec 51558 1 51582
mp 624 51586 4882
mp 51468 51585 51587
intro 51588
intro 51589
gen 51590
gen 51591
gen 51592
gen 51593
gen 51594
mp 631 51460 51595
intro 51596
mp 246 4882 4882
intro 51598
intro 51599
mp 263 4882 51600
intro 51601
dne 51602
mp 246 4882 51603
mp 261 4882 4882
intro 51605
intro 51606
mp 263 4882 51607
intro 51608
dne 51609
spec 51471 1 4882
* 428 5
+ 51612 17
= 51613 1
= 1 364
refl 127
law 51616
subst 51615 127 257 4882 51617
= 51613 42
= 470 461
spec 66 242 4882
spec 51620 1 51621
refl 248
law 51623
subst 51619 247 256 51622 51624
subst 51614 257 127 51618 51625
mp 249 51611 51626
intro 51627
mp 51473 4882 51628
intro 51629
gen 51630
mp 260 51610 51631
intro 51632
dne 51633
mp 252 51604 51634
intro 51635
intro 51636
gen 51637
gen 51638
gen 51639
gen 51640
mp 612 51597 51641
intro 51642
imp 573 89
all 51644
+ 568 17
= 569 51646
= 20525 21139
= 127 112
imp 51648 51649
= 12708 13
imp 51651 35545
all 51652
spec 46 112 4882
spec 51653 17 51654
spec 51650 568 51655
+ 49482 127
= 51657 1
* 563 1
+ 51659 112
+ 49482 112
= 51660 51661
+ 939 112
= 51663 512
+ 51659 127
= 51665 512
imp 51666 204
imp 51664 51667
imp 16420 51668
= 1374 1091
imp 51670 89
all 51671
imp 51672 89
+ 23929 127
= 51674 519
* 864 1
+ 51676 364
= 51677 519
imp 51678 204
imp 51675 51679
imp 51673 51680
all 51681
= 1619 3314
imp 51683 89
all 51684
imp 51685 89
+ 23944 364
= 51687 690
* 1091 1
+ 51689 17
= 51690 690
imp 51691 204
imp 51688 51692
imp 51686 51693
all 51694
all 51695
+ 49215 112
= 51697 739
* 3314 1
+ 51699 17
= 51700 739
imp 51701 204
imp 51698 51702
imp 7954 51703
all 51704
all 51705
all 51706
= 569 1154
= 572 1154
imp 51709 204
imp 51708 51710
imp 567 51711
all 51712
all 51713
all 51714
all 51715
spec 581 364 4882
spec 51716 127 51717
spec 51707 17 51718
spec 51696 112 51719
spec 51682 1 51720
spec 51669 5 51721
mp 17505 51722 4882
mp 573 51723 4882
mp 570 51724 4882
mp 108 41593 51725
= 1374 864
imp 51727 89
all 51728
imp 51729 89
= 51657 512
= 51660 512
imp 51732 318
imp 51731 51733
imp 51730 51734
= 1619 1091
imp 51736 89
all 51737
imp 51738 89
+ 23929 364
= 51740 519
+ 51676 127
= 51742 519
imp 51743 204
imp 51741 51744
imp 51739 51745
all 51746
= 2078 3314
imp 51748 89
all 51749
imp 51750 89
+ 23944 512
= 51752 690
imp 51753 51692
imp 51751 51754
all 51755
all 51756
spec 51707 112 51718
spec 51757 17 51758
spec 51747 5 51759
spec 51735 1 51760
mp 567 51761 4882
mp 570 51762 4882
mp 573 51763 4882
mp 204 51726 51764
subst 18806 5 1 51765 18808
subst 18351 1 5 51766 18371
refl 51646
law 51768
subst 51662 5 1 51767 51769
= 1 51663
refl 572
law 51772
subst 51771 572 364 4882 51773
subst 41632 572 51646 51770 51774
subst 51658 364 51646 51775 4882
mp 51647 51656 51776
mp 18670 4882 51777
intro 51778
gen 51779
mp 51645 4882 51780
intro 51781
dne 51782
mp 37 4882 51783
intro 51784
gen 51785
mp 590 4882 51786
intro 51787
dne 51788
intro 51789
mp 598 4882 4882
intro 51791
intro 51792
mp 600 4882 51793
intro 51794
dne 51795
mp 598 51790 51796
intro 51797
mp 226 4882 4882
intro 51799
intro 51800
mp 600 4882 51801
intro 51802
dne 51803
mp 226 51798 51804
intro 51805
mp 601 51806 4882
intro 51807
mp 591 4882 4882
intro 51809
intro 51810
mp 593 4882 51811
intro 51812
dne 51813
mp 591 51808 51814
intro 51815
mp 586 4882 4882
intro 51817
intro 51818
mp 593 4882 51819
intro 51820
dne 51821
mp 586 51816 51822
intro 51823
mp 594 51824 4882
intro 51825
intro 51826
gen 51827
gen 51828
gen 51829
gen 51830
mp 607 51643 51831
intro 51832
s 51657
+ 51834 1
= 51835 51657
imp 51836 89
all 51837
imp 51838 89
spec 181 569 4882
+ 51663 1
= 51841 51657
imp 51842 89
all 51843
imp 51844 89
= 51835 51663
imp 51846 89
all 51847
imp 51848 89
+ 49807 364
s 51850
+ 51851 1
+ 47668 127
= 51852 51853
imp 51854 89
all 51855
imp 51856 89
+ 51853 1
= 51858 5
imp 51859 89
all 51860
imp 51861 89
= 51852 5
imp 51863 89
all 51864
imp 51865 89
imp 51862 51866
imp 51857 51867
* 1091 127
+ 51869 512
s 51870
+ 51871 1
= 51872 17
imp 51873 89
all 51874
imp 51875 89
= 51872 5
imp 51877 89
all 51878
imp 51879 89
imp 108 51880
imp 51876 51881
all 51882
s 569
spec 125 51884 4882
spec 51883 572 51885
spec 51868 569 51886
+ 49482 563
+ 51888 1
= 51889 51663
imp 51890 89
all 51891
imp 51892 89
= 51835 51888
imp 51894 89
all 51895
imp 51896 89
+ 49807 864
= 51852 51898
imp 51899 89
all 51900
imp 51901 89
+ 51898 1
= 51903 5
imp 51904 89
all 51905
imp 51906 89
imp 51907 51866
imp 51902 51908
+ 568 561
spec 51883 51910 51885
spec 51909 572 51911
+ 49482 561
+ 51913 1
= 51914 51888
imp 51915 89
all 51916
imp 51917 89
= 51835 51913
imp 51919 89
all 51920
imp 51921 89
+ 49807 563
= 51852 51923
imp 51924 89
all 51925
imp 51926 89
+ 51923 1
= 51928 5
imp 51929 89
all 51930
imp 51931 89
imp 51932 51866
imp 51927 51933
+ 568 222
spec 51883 51935 51885
spec 51934 51910 51936
= 51884 51935
= 51834 1
imp 51939 51866
spec 110 51884 4882
spec 51940 51935 51941
= 1 51913
addS 568 112
law 51944
refl 51935
law 51946
subst 51943 51935 51884 51945 51947
mp 51938 51942 51948
mp 51922 51937 51949
+ 49482 1
= 51951 49482
imp 51952 89
all 51953
imp 51954 89
+ 49807 1
= 51956 49807
imp 51957 89
all 51958
imp 51959 89
+ 49807 5
= 51928 51961
imp 51962 89
all 51963
imp 51964 89
imp 19063 51965
imp 51960 51966
+ 51869 1
= 51968 51869
imp 51969 89
all 51970
imp 51971 89
+ 51869 17
+ 51973 1
+ 51869 5
= 51974 51975
imp 51976 89
all 51977
imp 51978 89
imp 108 51979
imp 51972 51980
all 51981
+ 48885 1
= 51983 112
imp 51984 89
all 51985
imp 51986 89
+ 48885 17
+ 51988 1
= 51989 135
imp 51990 89
all 51991
imp 51992 89
imp 108 51993
imp 51987 51994
all 51995
all 51996
spec 144 568 4882
spec 51997 568 51998
spec 51982 222 51999
spec 51967 561 52000
spec 92 568 4882
mp 51955 52001 52002
mp 567 52003 4882
mp 51918 51950 52004
mp 51897 51912 52005
+ 939 1
= 52007 51663
imp 52008 89
all 52009
imp 52010 89
= 51889 939
imp 52012 89
all 52013
imp 52014 89
= 51903 47668
imp 52016 89
all 52017
imp 52018 89
= 47669 5
imp 52020 89
all 52021
imp 52022 89
imp 52023 51907
imp 52019 52024
+ 51869 1091
+ 52026 1
= 52027 17
imp 52028 89
all 52029
imp 52030 89
= 52027 5
imp 52032 89
all 52033
imp 52034 89
imp 108 52035
imp 52031 52036
all 52037
spec 125 51910 4882
spec 52038 571 52039
spec 52025 572 52040
* 563 168
+ 52042 1
= 52043 939
imp 52044 89
all 52045
imp 52046 89
= 51889 52042
imp 52048 89
all 52049
imp 52050 89
* 864 222
= 51903 52052
imp 52053 89
all 52054
imp 52055 89
+ 52052 1
= 52057 5
imp 52058 89
all 52059
imp 52060 89
imp 52061 51907
imp 52056 52062
* 561 6
spec 52038 52064 52039
spec 52063 571 52065
= 51910 52064
= 51888 1
imp 52068 51907
spec 110 51910 4882
spec 52069 52064 52070
= 1 52042
mulS 561 5
law 52073
refl 52064
law 52075
subst 52072 52064 51910 52074 52076
mp 52067 52071 52077
mp 52051 52066 52078
= 52057 23929
imp 52080 89
all 52081
imp 52082 89
imp 16804 52083
imp 9511 52084
= 47678 23944
imp 52086 89
all 52087
imp 52088 89
imp 108 52089
imp 12844 52090
all 52091
* 3314 17
+ 52093 1
= 52094 148
imp 52095 89
all 52096
imp 52097 89
imp 108 52098
imp 12859 52099
all 52100
all 52101
spec 157 561 4882
spec 52102 561 52103
spec 52092 6 52104
spec 52085 1 52105
mp 9395 52106 12875
mp 186 52107 4882
mp 52047 52079 52108
mp 52015 52041 52109
= 572 572
spec 52009 17 4882
mp 52111 52112 51773
intro 52113
mp 52011 52110 52114
mp 51893 52006 52115
mp 51849 51887 52116
= 572 569
= 51663 1
imp 52119 51862
spec 110 572 4882
spec 52120 569 52121
= 1 51657
refl 569
law 52124
subst 52123 569 364 4882 52125
subst 52119 364 569 52126 4882
mp 52118 52122 52127
mp 51845 52117 52128
mp 51839 51840 52129
intro 52130
mp 186 52131 50097
intro 52132
dne 52133
intro 52134
intro 52135
intro 52136
gen 52137
gen 52138
gen 52139
gen 52140
gen 52141
gen 52142
mp 582 51833 52143
intro 52144
imp 18351 89
spec 210 1 4882
spec 209 5 52147
imp 326 318
spec 206 5 4882
spec 52149 1 52150
mp 200 52151 4882
mp 204 52148 52152
subst 18351 1 5 4882 18371
mp 104 28509 52154
mp 108 4882 52155
intro 52156
mp 52146 52153 52157
intro 52158
gen 52159
gen 52160
mp 560 52145 52161
intro 52162
+ 5 256
= 52164 127
spec 51071 256 4882
* 5 428
+ 17 52167
= 52168 1
spec 24997 256 24998
subst 52169 257 127 51618 52170
mp 52165 52166 52171
intro 52172
mp 51073 4882 52173
intro 52174
gen 52175
mp 260 51610 52176
intro 52177
dne 52178
intro 52179
gen 52180
gen 52181
gen 52182
gen 52183
mp 557 52163 52184
intro 52185
* 6 364
s 52187
* 52188 1
* 50913 17
s 52190
= 52189 52191
imp 52192 89
all 52193
imp 52194 89
imp 15931 52195
all 52196
imp 52197 89
all 52198
imp 204 368
imp 283 52200
all 52201
* 6 512
s 52203
* 52204 1
* 45434 17
s 52206
= 52205 52207
imp 52208 89
all 52209
imp 52210 89
imp 423 52211
all 52212
imp 52213 89
all 52214
imp 52215 89
imp 52202 52216
imp 359 52217
spec 442 17 4882
spec 52218 5 52219
mp 493 52220 4882
mp 500 52221 4882
+ 50918 112
= 5 52223
imp 52224 89
all 52225
imp 52226 89
imp 52227 89
imp 51480 52228
imp 52229 89
imp 699 50612
imp 683 52231
all 52232
all 52233
imp 52234 89
imp 52230 52235
imp 52236 89
imp 52237 89
all 52238
imp 52239 89
s 51612
* 427 364
+ 52242 17
* 52241 52243
+ 364 52244
= 52245 462
imp 52246 89
all 52247
imp 52248 89
imp 52249 89
imp 460 52250
imp 52251 89
* 50948 112
s 52253
* 50947 519
+ 52255 127
* 52254 52256
+ 519 52257
= 52258 521
imp 52259 89
all 52260
imp 52261 89
imp 52262 89
imp 518 52263
imp 52264 89
imp 528 52265
imp 511 52266
all 52267
all 52268
imp 52269 89
imp 52252 52270
imp 52271 89
s 247
* 241 127
+ 52274 5
* 52273 52275
+ 127 52276
spec 52238 52277 4882
= 25 427
imp 52279 89
all 52280
imp 52281 89
imp 121 41597
spec 175 5 4882
spec 52283 241 52284
= 128 427
imp 52286 89
all 52287
imp 52288 89
= 25 127
imp 52290 89
all 52291
imp 52292 89
= 113 364
imp 52294 89
all 52295
imp 52296 89
imp 22506 121
imp 52297 52298
spec 22547 112 22548
spec 52299 241 52300
mp 52293 52301 4882
+ 20443 1
= 52303 427
imp 52304 89
all 52305
imp 52306 89
= 128 20443
imp 52308 89
all 52309
imp 52310 89
= 4786 42092
imp 52312 89
all 52313
imp 52314 89
+ 42092 1
= 52316 5
imp 52317 89
all 52318
imp 52319 89
imp 52320 22506
imp 52315 52321
spec 22536 20441 22537
spec 52322 241 52323
= 112 20441
imp 18736 22506
spec 110 112 4882
spec 52326 20441 52327
= 1 20443
refl 20441
law 52330
subst 52329 20441 112 20449 52331
mp 52325 52328 52332
mp 52311 52324 52333
= 128 127
imp 52335 89
all 52336
imp 52337 89
= 216 222
imp 52339 89
all 52340
imp 52341 89
= 216 561
imp 52343 89
all 52344
imp 52345 89
= 52316 568
imp 52347 89
all 52348
imp 52349 89
imp 22506 52350
imp 52346 52351
= 216 563
imp 52353 89
all 52354
imp 52355 89
+ 24963 1
= 52357 939
imp 52358 89
all 52359
imp 52360 89
imp 108 52361
imp 52356 52362
all 52363
= 52357 148
imp 52365 89
all 52366
imp 52367 89
imp 108 52368
imp 493 52369
all 52370
all 52371
spec 157 51 4882
spec 52372 168 52373
spec 52364 112 52374
spec 52352 112 52375
spec 220 17 4882
mp 52342 52376 52377
spec 92 112 4882
mp 52338 52378 52379
mp 52307 52334 52380
mp 52289 52302 52381
mp 52282 52285 52382
mp 460 4882 52383
* 1 52275
+ 52385 127
* 52386 242
+ 52387 5
= 52277 52388
spec 52247 52386 4882
s 470
* 52391 52243
+ 364 52392
* 1 52243
+ 52394 364
* 52395 428
+ 52396 17
= 52393 52397
s 51481
* 50912 512
+ 52400 5
* 52399 52401
+ 512 52402
* 1 52401
+ 52404 512
* 52405 50913
+ 52406 5
= 52403 52407
all 52408
s 51504
* 50947 17
+ 52411 5
* 52410 52412
+ 17 52413
* 1 52412
+ 52415 17
* 52416 50948
+ 52417 5
= 52414 52418
all 52419
all 52420
spec 455 241 4882
spec 52421 127 52422
spec 52409 5 52423
spec 52398 1 52424
mp 52389 52390 52425
intro 52426
mp 52249 52384 52427
intro 52428
mp 52252 4882 52429
= 51559 52257
imp 52431 89
all 52432
imp 52433 89
* 46888 1
= 52435 5
imp 52436 89
all 52437
imp 52438 89
= 42226 50129
imp 52440 89
all 52441
imp 52442 89
imp 52443 89
imp 50128 52444
imp 52445 89
imp 52439 52446
imp 50136 52447
+ 52400 112
* 52191 52449
= 169 50138
imp 52451 89
all 52452
imp 52453 89
+ 50143 17
= 739 52455
imp 52456 89
all 52457
imp 52458 89
imp 52459 89
imp 52454 52460
imp 52461 89
* 50138 1
= 52463 5
imp 52464 89
all 52465
imp 52466 89
= 47050 52455
imp 52468 89
all 52469
imp 52470 89
imp 52471 89
imp 52454 52472
imp 52473 89
imp 52467 52474
imp 52462 52475
all 52476
= 169 50735
imp 52478 89
all 52479
imp 52480 89
+ 50740 17
= 1154 52482
imp 52483 89
all 52484
imp 52485 89
imp 52486 89
imp 52481 52487
imp 52488 89
* 50735 1
= 52490 5
imp 52491 89
all 52492
imp 52493 89
= 47057 52482
imp 52495 89
all 52496
imp 52497 89
imp 52498 89
imp 52481 52499
imp 52500 89
imp 52494 52501
imp 52489 52502
all 52503
all 52504
= 1216 462
imp 52506 89
all 52507
imp 52508 89
imp 52509 89
imp 460 52510
imp 52511 89
= 45706 462
imp 52513 89
all 52514
imp 52515 89
imp 52516 89
imp 460 52517
imp 52518 89
imp 474 52519
imp 52512 52520
all 52521
all 52522
all 52523
spec 488 512 4882
spec 52524 364 52525
spec 52505 5 52526
spec 52477 1 52527
spec 52448 52450 52528
mp 528 52529 4882
= 51559 52254
imp 52531 89
all 52532
imp 52533 89
* 864 519
s 52535
* 52536 127
s 52537
= 52435 52538
imp 52539 89
all 52540
imp 52541 89
* 52538 5
= 52435 52543
imp 52544 89
all 52545
imp 52546 89
imp 52542 52547
= 52463 17
imp 52549 89
all 52550
imp 52551 89
= 52463 69
imp 52553 89
all 52554
imp 52555 89
imp 52552 52556
all 52557
spec 303 52188 4882
spec 52558 52191 52559
spec 52548 52449 52560
* 6 519
s 52562
* 52563 1
= 52564 52538
imp 52565 89
all 52566
imp 52567 89
imp 2021 52568
spec 52569 5 4882
mp 511 52570 4882
mp 52534 52561 52571
mp 52434 52530 52572
intro 52573
intro 52574
gen 52575
gen 52576
mp 52269 52430 52577
intro 52578
mp 52272 52278 52579
intro 52580
mp 52240 4882 52581
intro 52582
gen 52583
mp 52199 52222 52584
intro 52585
dne 52586
intro 52587
intro 52588
intro 52589
gen 52590
gen 52591
gen 52592
gen 52593
mp 552 52186 52594
intro 52595
mp 460 4882 4882
intro 52597
intro 52598
mp 468 4882 52599
intro 52600
dne 52601
mp 460 4882 52602
mp 466 4882 4882
intro 52604
intro 52605
mp 468 4882 52606
intro 52607
dne 52608
= 1168 52223
imp 52610 89
all 52611
imp 52612 89
= 51481 17
imp 52614 89
all 52615
+ 519 112
+ 50953 127
= 52617 52618
imp 52619 89
all 52620
imp 52621 89
* 8 50913
+ 52623 112
= 1168 52624
spec 52620 8 4882
* 18 50948
+ 52627 127
= 21139 52628
* 5 50913
+ 52630 112
= 1 519
refl 512
law 52633
subst 52632 512 52631 4882 52634
* 17 50948
+ 52636 127
+ 52637 1
= 52638 52628
* 50948 5
= 1 52640
refl 51481
law 52642
subst 52641 51481 17 4882 52643
subst 20228 17 51481 52644 20263
+ 52637 52640
= 52646 1
* 127 364
* 1 52648
* 5 52648
+ 1054 112
+ 52650 52651
+ 5 52652
+ 42289 52653
+ 52649 52654
+ 1 52655
= 1 52628
= 52628 1
+ 52650 1054
+ 5 52659
+ 42289 52660
+ 52649 52661
+ 1 52662
+ 52663 112
* 364 512
* 5 52665
* 17 52665
+ 52667 49305
+ 17 52668
+ 813 52669
+ 52666 52670
+ 5 52671
+ 52672 127
= 52673 1
+ 52662 112
+ 1 52675
+ 52671 127
+ 5 52677
= 52678 8
= 52677 1
+ 52661 112
+ 52649 52681
+ 52670 127
+ 52666 52683
+ 52666 1
= 52684 52685
= 52683 1
+ 52660 112
+ 42289 52688
+ 52669 127
+ 813 52690
+ 813 1
= 52691 52692
= 52690 1
+ 52659 112
+ 5 52695
+ 52668 127
+ 17 52697
= 52698 25
+ 52668 1
+ 49305 1
+ 52667 52701
= 52700 52702
* 512 519
* 112 52704
+ 52705 5
+ 52706 1
+ 52705 8
= 52707 52708
all 52709
spec 23 52650 4882
spec 52710 1054 52711
spec 52703 112 52712
refl 52696
law 52714
subst 52699 52695 52652 52713 52715
+ 52669 1
+ 17 52700
= 52717 52718
spec 25069 52659 25070
spec 52719 112 52720
subst 52694 52696 52653 52716 52721
refl 52689
law 52723
subst 52693 52688 52653 52722 52724
+ 52670 1
+ 813 52717
= 52726 52727
* 17 519
+ 52729 5
+ 52730 1
+ 52729 8
= 52731 52732
all 52733
spec 23 42289 4882
spec 52734 52660 52735
spec 52728 112 52736
subst 52687 52689 52654 52725 52737
refl 52682
law 52739
subst 52686 52681 52654 52738 52740
+ 52671 1
+ 52666 52726
= 52742 52743
* 17 52704
+ 52745 5
+ 52746 1
+ 52745 8
= 52747 52748
all 52749
spec 23 52649 4882
spec 52750 52661 52751
spec 52744 112 52752
subst 52680 52682 52655 52741 52753
refl 52676
law 52755
subst 52679 52675 52655 52754 52756
+ 52672 1
+ 5 52742
= 52758 52759
spec 23 1 4882
spec 22 52662 52761
spec 52760 112 52762
subst 52674 52676 52656 52757 52763
= 52628 20525
= 52627 1
+ 52648 364
+ 51 52767
* 13 52768
+ 5 17
+ 52665 512
+ 51 52771
* 52770 52772
= 52773 1
+ 52649 42289
+ 1 52775
+ 52776 52660
+ 52666 813
+ 5 52778
+ 52779 52669
= 52780 1
+ 52775 52660
+ 1 52782
+ 52778 52669
+ 5 52784
= 52785 8
+ 52778 1
+ 52666 52692
= 52787 52788
spec 52750 42289 52751
spec 52789 52660 52790
refl 52783
law 52792
subst 52786 52782 52662 52791 52793
+ 52779 1
+ 5 52787
= 52795 52796
spec 22 52775 52761
spec 52797 52660 52798
subst 52781 52783 52663 52794 52799
* 1 52768
* 5 52768
+ 52801 52802
* 5 52772
* 17 52772
+ 52804 52805
= 52806 1
+ 52776 52802
+ 52779 52805
= 52809 52795
= 52805 1
* 5 52767
+ 24935 52812
* 17 52771
+ 24937 52814
= 52815 1
+ 5 52812
+ 17 52814
= 52818 25
+ 52665 1
* 17 52820
+ 52667 70
= 52821 52822
spec 24951 52648 24952
spec 52823 364 52824
refl 52817
law 52826
subst 52819 52812 52659 52825 52827
+ 1 52814
= 52815 52829
refl 52813
law 52831
subst 52830 24935 5 24941 52832
subst 52816 52817 52660 52828 52833
spec 24947 52767 24953
subst 52811 52813 52660 52834 52835
refl 52808
law 52837
subst 52810 52802 52660 52836 52838
+ 1 52805
= 52806 52840
= 52804 1
* 1 52767
+ 52 52843
* 5 52771
+ 24935 52845
= 52846 1
+ 1 52843
+ 5 52845
= 52849 8
* 5 52820
+ 52666 59
= 52851 52852
spec 74 1 4882
spec 73 52648 52854
spec 52853 364 52855
refl 52848
law 52857
subst 52850 52843 52775 52856 52858
+ 1 52845
= 52846 52860
spec 53 1 4882
refl 52844
law 52863
subst 52861 52 1 52862 52864
subst 52847 52848 52776 52859 52865
* 5 216
+ 24935 59
= 52867 52868
spec 73 51 52854
spec 52869 52767 52870
subst 52842 52844 52776 52866 52871
refl 52803
law 52873
subst 52841 52801 52776 52872 52874
subst 52807 52808 52777 52839 52875
* 52770 1
+ 59 70
= 52877 52878
spec 80 1 4882
spec 79 5 52880
spec 52879 52768 52881
subst 52774 52803 52777 52876 52882
subst 52774 52777 52663 52800 52883
* 13 50913
* 52770 50948
= 52886 52877
= 50948 1
+ 52767 51
+ 52771 51
= 52890 1
+ 52648 12655
+ 52665 216
+ 51 52820
= 52893 52894
+ 52704 8
+ 52704 1
+ 5 52897
= 52896 52898
all 52899
spec 34 52648 4882
spec 52900 51 52901
spec 52895 364 52902
+ 52648 12712
+ 52665 22146
= 52905 52820
refl 52904
law 52907
subst 52906 12712 12655 44274 52908
+ 52771 1
+ 52665 4478
= 52910 52911
+ 52704 5
+ 52913 1
= 52914 52896
all 52915
spec 23 52648 4882
spec 52916 364 52917
spec 52912 51 52918
subst 52891 52904 52892 52909 52919
subst 52891 52892 52768 52903 52920
s 52767
= 1 52890
+ 52767 0
s 52924
+ 52771 0
s 52926
= 52927 193
add0 52767
law 52929
refl 52925
law 52931
subst 52928 52924 52767 52930 52932
addS 52767 0
law 52934
subst 52891 52925 52922 52933 52935
refl 52889
law 52937
subst 52923 52889 52922 52936 52938
= 50948 193
= 50947 1
* 12652 364
* 12655 512
= 52943 1
+ 364 52648
spec 43806 52648 43807
+ 42092 52648
+ 42090 52665
+ 1 52665
= 52948 52949
refl 52947
law 52951
subst 52950 42092 364 43764 52952
* 12655 1
+ 55 20406
= 52954 52955
spec 20492 127 20493
spec 52956 364 52957
subst 52944 52947 52945 52953 52958
subst 52944 52945 52767 52946 52959
= 50947 43963
refl 50912
law 52962
subst 52961 561 12652 12731 52963
subst 52941 52942 52767 52960 52964
refl 50913
law 52966
subst 52940 50912 52767 52965 52967
subst 52888 52922 52889 52939 52968
subst 52888 52889 52768 52921 52969
refl 52885
law 52971
subst 52887 50913 52768 52970 52972
= 52627 50953
spec 24997 1 24998
refl 52623
law 52976
subst 52974 8 13 52975 52977
subst 52766 52885 52769 52973 52978
subst 52766 52769 52663 52884 52979
refl 52624
law 52981
subst 52765 52623 52663 52980 52982
subst 52658 52664 52656 52764 52983
subst 52657 52624 52656 52984 52982
+ 52653 52776
+ 49305 127
+ 52667 52987
+ 17 52988
+ 52989 52779
= 52990 1
+ 42289 52652
+ 52649 52992
+ 1 52993
+ 5 52994
+ 813 52988
+ 52666 52996
+ 5 52997
+ 17 52998
= 52999 1
+ 5 52993
+ 1 53001
+ 17 52997
+ 5 53003
= 53004 8
= 53003 1
+ 5 52992
+ 52649 53007
+ 17 52996
+ 52666 53009
= 53010 52685
+ 17 52692
+ 813 25
= 53012 53013
spec 25040 42289 25041
spec 53014 52652 53015
refl 53008
law 53017
subst 53011 53007 52654 53016 53018
+ 17 52685
+ 52666 25
= 53020 53021
spec 25040 52649 25041
spec 53022 52992 53023
subst 53006 53008 52655 53019 53024
refl 53002
law 53026
subst 53005 53001 52655 53025 53027
spec 25040 1 25041
spec 32 52993 53029
subst 53000 53002 52656 53028 53030
+ 52652 52776
+ 5 53032
+ 52988 52779
+ 17 53034
= 53035 25
= 53034 1
+ 42289 52651
+ 52649 53038
+ 1 53039
+ 52650 53040
+ 813 52987
+ 52666 53042
+ 5 53043
+ 52667 53044
= 53045 1
+ 52650 53039
+ 1 53047
+ 52667 53043
+ 5 53049
= 53050 8
= 53049 1
+ 52650 53038
+ 52649 53053
+ 52667 53042
+ 52666 53055
= 53056 52685
+ 52667 52692
+ 52667 1
+ 813 53059
= 53058 53060
+ 52705 1
+ 5 53062
= 52708 53063
all 53064
spec 34 52650 4882
spec 53065 42289 53066
spec 53061 52651 53067
refl 53054
law 53069
subst 53057 53053 52992 53068 53070
+ 52667 52685
+ 52666 53059
= 53072 53073
spec 53065 52649 53066
spec 53074 53038 53075
subst 53052 53054 52993 53071 53076
refl 53048
law 53078
subst 53051 53047 52993 53077 53079
+ 52667 8
+ 5 53059
= 53081 53082
spec 53065 1 53066
spec 53083 53039 53084
subst 53046 53048 52994 53080 53085
+ 52651 52776
+ 52650 53087
+ 52987 52779
+ 52667 53089
= 53090 53059
= 53089 1
+ 42289 112
+ 52649 53093
+ 1 53094
+ 1054 53095
+ 813 127
+ 52666 53097
+ 5 53098
+ 49305 53099
= 53100 1
+ 1054 53094
+ 1 53102
+ 49305 53098
+ 5 53104
= 53105 8
= 53104 1
+ 1054 53093
+ 52649 53108
+ 49305 53097
+ 52666 53110
= 53111 52685
+ 49305 52692
+ 813 52701
= 53113 53114
+ 47954 8
+ 47954 1
+ 5 53117
= 53116 53118
all 53119
spec 34 1054 4882
spec 53120 42289 53121
spec 53115 112 53122
refl 53109
law 53124
subst 53112 53108 53038 53123 53125
+ 49305 52685
+ 52666 52701
= 53127 53128
spec 53120 52649 53121
spec 53129 53093 53130
subst 53107 53109 53039 53126 53131
refl 53103
law 53133
subst 53106 53102 53039 53132 53134
+ 49305 8
+ 5 52701
= 53136 53137
spec 53120 1 53121
spec 53138 53094 53139
subst 53101 53103 53040 53135 53140
+ 112 52776
+ 1054 53142
+ 127 52779
+ 49305 53144
= 53145 52701
= 53144 1
+ 112 52775
+ 1 53148
+ 127 52778
+ 5 53150
= 53151 8
= 53150 1
+ 112 42289
+ 52649 53154
+ 127 813
+ 52666 53156
= 53157 52685
spec 20526 42289 20527
refl 53155
law 53160
subst 53158 53154 53093 53159 53161
+ 127 52685
+ 52666 128
= 53163 53164
spec 20321 52649 20322
spec 53165 42289 53166
subst 53153 53155 53094 53162 53167
refl 53149
law 53169
subst 53152 53148 53094 53168 53170
spec 20321 1 20322
spec 21202 52775 53172
subst 53147 53149 53095 53171 53173
refl 53143
law 53175
subst 53146 53142 53095 53174 53176
+ 52987 1
+ 49305 128
= 53178 53179
+ 47954 5
+ 53181 1
= 53182 53116
all 53183
spec 23 1054 4882
spec 53184 112 53185
spec 53180 52776 53186
subst 53092 53143 53096 53177 53187
subst 53092 53096 53040 53141 53188
refl 53088
law 53190
subst 53091 53087 53040 53189 53191
+ 52988 1
+ 52667 53178
= 53193 53194
spec 52710 52651 52711
spec 53195 52776 53196
subst 53037 53088 53041 53192 53197
subst 53037 53041 52994 53086 53198
refl 53033
law 53200
subst 53036 53032 52994 53199 53201
+ 52989 1
+ 17 53193
= 53203 53204
spec 25069 52652 25070
spec 53205 52776 53206
subst 52991 53033 52995 53202 53207
subst 52991 52995 52656 53031 53208
+ 52653 51481
+ 52989 52640
= 53211 53203
= 52640 1
* 52768 1
* 52772 5
= 53215 1
* 52767 1
+ 55 53217
* 52771 5
+ 794 53219
= 53220 1
+ 1 53217
+ 5 53219
= 53223 8
= 53219 1
* 52648 1
+ 53226 20406
* 52665 5
* 512 5
+ 53228 53229
= 53230 1
+ 52649 20406
+ 52666 53229
= 53233 52685
* 512 1
= 53235 43963
spec 66 364 4882
spec 53236 1 53237
refl 53232
law 53239
subst 53234 20406 42289 53238 53240
+ 1 53229
= 53230 53242
= 53228 1
* 127 42289
* 364 813
= 53246 1
* 43924 364
* 1054 1
* 5 20406
= 53249 53250
spec 86 1 4882
spec 85 127 53252
spec 53251 364 53253
* 20401 364
* 20405 512
= 53256 43963
= 20406 42289
spec 66 127 4882
spec 53258 1 53259
refl 53255
law 53261
subst 53257 20401 43924 53260 53262
= 1 53256
* 20405 1
* 364 59
= 53265 53266
* 53229 1
* 512 59
= 53268 53269
all 53270
spec 86 127 4882
spec 53271 1 53272
spec 53267 364 53273
subst 53264 53255 53245 53274 53262
subst 53247 53255 53248 53263 53275
subst 53247 53248 52649 53254 53276
* 127 20406
* 364 53229
= 53279 20406
refl 53278
law 53281
subst 53280 20406 42289 53238 53282
* 52665 1
* 364 53235
= 53284 53285
spec 53271 364 53272
spec 53286 1 53287
subst 53244 53278 53245 53283 53288
subst 53244 53245 52649 53277 53289
refl 53227
law 53291
subst 53243 53226 52649 53290 53292
subst 53231 53232 52775 53241 53293
* 52771 1
+ 53284 53235
= 53295 53296
* 52913 1
* 52704 1
+ 53299 59
= 53298 53300
all 53301
spec 80 52648 4882
spec 53302 364 53303
spec 53297 1 53304
subst 53225 53227 52775 53294 53305
refl 53222
law 53307
subst 53224 53217 52775 53306 53308
+ 1 53219
= 53220 53310
spec 56 1 4882
refl 53218
law 53313
subst 53311 55 1 53312 53314
subst 53221 53222 52776 53309 53315
* 52772 1
+ 55 53295
= 53317 53318
spec 20492 52767 20493
spec 53319 1 53320
subst 53216 53218 52776 53316 53321
= 52640 64
subst 53323 50913 52768 52970 52643
subst 53213 53214 52776 53322 53324
refl 53210
law 53326
subst 53212 51481 52776 53325 53327
+ 1 52640
= 52646 53329
= 52637 1
= 52637 20525
= 52636 1
= 52636 70
refl 52630
law 53335
subst 53334 50913 52768 52970 53336
subst 53333 52802 52660 52836 53337
refl 52631
law 53339
subst 53332 52630 52660 53338 53340
subst 53331 52688 52653 52722 53341
+ 52631 51481
refl 53343
law 53344
subst 53330 52631 52653 53342 53345
subst 52647 53210 52986 53328 53346
subst 52647 52986 52656 53209 53347
subst 52647 52656 52624 52985 53348
subst 52639 51481 17 52645 53349
subst 52629 52631 512 52635 53350
mp 52625 52626 53351
intro 53352
mp 52622 4882 53353
intro 53354
gen 53355
mp 52616 4882 53356
intro 53357
dne 53358
mp 52613 4882 53359
intro 53360
gen 53361
mp 465 52609 53362
intro 53363
dne 53364
mp 479 52603 53365
intro 53366
intro 53367
intro 53368
gen 53369
gen 53370
gen 53371
gen 53372
gen 53373
mp 489 52596 53374
intro 53375
* 127 112
+ 53377 17
* 666 53378
+ 112 53379
= 53380 1
* 1 1127
* 17 112
* 1 53383
* 17 4763
* 1 53385
+ 17 53383
+ 5 53387
+ 53386 53388
+ 53384 53389
+ 53382 53390
+ 64 53391
* 5 53378
+ 53393 112
* 53394 561
+ 53395 17
= 1 53396
= 53396 1
+ 53386 53387
+ 53384 53399
+ 53382 53400
+ 64 53401
+ 53402 5
* 5 17
* 5 47478
* 112 127
* 5 53406
* 112 4795
* 5 53408
+ 112 53406
+ 53409 53410
+ 53407 53411
+ 53405 53412
+ 53404 53413
+ 53414 17
= 53415 1
+ 53401 5
+ 64 53417
+ 53413 17
+ 53404 53419
+ 53404 1
= 53420 53421
= 53419 1
+ 53400 5
+ 53382 53424
+ 53412 17
+ 53405 53426
+ 53405 1
= 53427 53428
= 53426 1
+ 53399 5
+ 53384 53431
+ 53411 17
+ 53407 53433
+ 53407 1
= 53434 53435
= 53433 1
+ 53387 5
+ 53386 53438
+ 53410 17
+ 53409 53440
+ 53409 1
= 53441 53442
= 53440 1
+ 5 53383
+ 17 53445
+ 112 25
+ 17 113
= 53447 53448
spec 21203 5 21204
spec 53449 53383 53450
+ 53383 5
+ 17 53452
+ 53406 17
+ 112 53454
= 53455 113
+ 53406 1
+ 1 53406
= 53457 53458
spec 15 53383 4882
spec 53459 5 53460
refl 53453
law 53462
subst 53456 53452 53445 53461 53463
+ 53410 1
+ 112 53457
= 53465 53466
spec 26647 53383 26648
spec 53467 5 53468
subst 53444 53453 53446 53464 53469
subst 53444 53446 53388 53451 53470
refl 53439
law 53472
subst 53443 53438 53388 53471 53473
+ 53411 1
+ 53409 53465
= 53475 53476
* 127 4803
* 17 53478
+ 53479 5
+ 53480 1
+ 53479 8
= 53481 53482
all 53483
spec 23 53386 4882
spec 53484 53387 53485
spec 53477 5 53486
subst 53437 53439 53389 53474 53487
refl 53432
law 53489
subst 53436 53431 53389 53488 53490
+ 53412 1
+ 53407 53475
= 53492 53493
* 17 52648
+ 53495 5
+ 53496 1
+ 53495 8
= 53497 53498
all 53499
spec 23 53384 4882
spec 53500 53399 53501
spec 53494 5 53502
subst 53430 53432 53390 53491 53503
refl 53425
law 53505
subst 53429 53424 53390 53504 53506
+ 53413 1
+ 53405 53492
= 53508 53509
* 17 1023
+ 53511 5
+ 53512 1
+ 53511 8
= 53513 53514
all 53515
spec 23 53382 4882
spec 53516 53400 53517
spec 53510 5 53518
subst 53423 53425 53391 53507 53519
refl 53418
law 53521
subst 53422 53417 53391 53520 53522
+ 53414 1
+ 53404 53508
= 53524 53525
+ 53452 1
+ 53383 8
= 53527 53528
all 53529
spec 23 64 4882
spec 53530 53401 53531
spec 53526 5 53532
subst 53416 53418 53392 53523 53533
= 53396 42
= 53395 1
+ 53384 17
+ 64 53537
* 53538 20282
+ 53407 112
+ 53404 53540
* 53541 12652
= 53542 1
+ 64 53382
+ 53544 53400
+ 53404 53405
+ 53546 1
+ 53404 53428
= 53547 53548
spec 53530 53382 53531
spec 53549 53400 53550
* 64 20282
* 53537 20282
+ 53552 53553
* 53404 12652
* 53540 12652
+ 53555 53556
= 53557 1
+ 53544 53553
+ 53546 53556
= 53560 53547
= 53556 1
+ 53384 53386
+ 53563 53387
+ 53407 53409
+ 53565 1
+ 53407 53442
= 53566 53567
spec 53500 53386 53501
spec 53568 53387 53569
* 53384 20282
* 17 20282
+ 53571 53572
* 53407 12652
* 112 12652
+ 53574 53575
= 53576 1
+ 53563 53572
+ 53565 53575
= 53579 53566
= 53575 1
+ 24937 53383
+ 20381 53406
= 53583 53458
refl 53582
law 53585
subst 53584 24937 17 26739 53586
spec 26751 112 26757
subst 53581 53582 53387 53587 53588
refl 53578
law 53590
subst 53580 53572 53387 53589 53591
+ 1 53575
= 53576 53593
= 53574 1
* 53384 51
* 53384 112
+ 53596 53597
* 53407 51
* 53407 127
+ 53599 53600
= 53601 1
+ 53384 53597
+ 53407 53600
= 53604 53435
= 53600 1
* 53383 112
* 1 53607
* 53406 127
* 5 53609
= 53610 59
* 53406 1
* 112 20401
= 53612 53613
* 24871 1
* 127 59
= 53615 53616
all 53617
spec 86 17 4882
spec 53618 112 53619
spec 53614 112 53620
refl 53608
law 53622
subst 53611 53607 53385 53621 53623
* 53407 1
* 5 53612
= 53625 53626
spec 85 53383 53252
spec 53627 112 53628
subst 53606 53608 53386 53624 53629
refl 53603
law 53631
subst 53605 53597 53386 53630 53632
+ 1 53600
= 53601 53634
spec 53 53384 4882
refl 53598
law 53637
subst 53635 53596 53384 53636 53638
subst 53602 53603 53563 53633 53639
* 53407 216
+ 53599 53625
= 53641 53642
* 53495 8
* 53495 5
* 53495 1
+ 53645 53646
= 53644 53647
all 53648
spec 74 53384 4882
spec 53649 51 53650
spec 53643 112 53651
subst 53595 53598 53563 53640 53652
refl 53573
law 53654
subst 53594 53571 53563 53653 53655
subst 53577 53578 53564 53592 53656
* 53540 1
+ 53625 292
= 53658 53659
* 53496 1
+ 53646 59
= 53661 53662
all 53663
spec 80 53384 4882
spec 53664 17 53665
spec 53660 20282 53666
subst 53562 53573 53564 53657 53667
subst 53562 53564 53400 53570 53668
refl 53559
law 53670
subst 53561 53553 53400 53669 53671
+ 1 53556
= 53557 53673
= 53555 1
* 64 51
* 64 112
+ 53676 53677
* 53404 51
* 53404 127
+ 53679 53680
= 53681 1
+ 64 53677
+ 53404 53680
= 53684 53421
* 53404 1
* 5 70
= 53686 53687
spec 85 5 53252
spec 53688 112 53689
refl 53683
law 53691
subst 53685 53677 53382 53690 53692
+ 1 53680
= 53681 53694
spec 53 64 4882
refl 53678
law 53697
subst 53695 53676 64 53696 53698
subst 53682 53683 53544 53693 53699
* 53404 216
+ 53679 53686
= 53701 53702
* 53383 8
* 53383 5
* 53383 1
+ 53705 53706
= 53704 53707
all 53708
spec 74 64 4882
spec 53709 51 53710
spec 53703 112 53711
subst 53675 53678 53544 53700 53712
refl 53554
law 53714
subst 53674 53552 53544 53713 53715
subst 53558 53559 53545 53672 53716
* 53541 1
+ 53686 53658
= 53718 53719
* 53452 1
+ 53706 59
= 53721 53722
all 53723
spec 80 64 4882
spec 53724 53537 53725
spec 53720 20282 53726
subst 53543 53554 53545 53717 53727
subst 53543 53545 53402 53551 53728
* 53538 222
* 53541 561
= 53731 53718
refl 53730
law 53733
subst 53732 222 20282 20570 53734
= 53395 44103
= 53394 1
+ 64 53384
+ 53738 17
+ 53404 53407
+ 53740 1
+ 53404 53435
= 53741 53742
spec 53530 53384 53531
spec 53743 17 53744
= 53394 21139
= 53393 1
* 1 53445
* 5 25
+ 53404 59
= 53749 53750
spec 73 5 52854
spec 53751 53383 53752
= 53393 59
= 53378 1
= 53378 42
spec 47485 17 47486
refl 445
law 53758
subst 53756 348 53383 53757 53759
subst 53755 53452 53445 53461 53760
refl 448
law 53762
subst 53754 445 53445 53761 53763
subst 53747 53748 53738 53753 53764
refl 449
law 53766
subst 53746 448 53738 53765 53767
subst 53737 53739 53538 53745 53768
refl 450
law 53770
subst 53736 449 53538 53769 53771
subst 53536 53730 53539 53735 53772
subst 53536 53539 53402 53729 53773
refl 451
law 53775
subst 53535 450 53402 53774 53776
subst 53398 53403 53392 53534 53777
subst 53397 451 53392 53778 53776
+ 53386 53445
+ 53384 53780
+ 53382 53781
+ 64 53782
+ 17 53783
+ 17 53406
+ 53409 53785
+ 53407 53786
+ 53405 53787
+ 53404 53788
+ 112 53789
= 53790 1
+ 17 53782
+ 64 53792
+ 112 53788
+ 53404 53794
= 53795 53421
= 53794 1
+ 17 53781
+ 53382 53798
+ 112 53787
+ 53405 53800
= 53801 53428
= 53800 1
+ 17 53780
+ 53384 53804
+ 112 53786
+ 53407 53806
= 53807 53435
= 53806 1
+ 53386 53446
+ 112 53785
+ 53409 53811
= 53812 53442
refl 53810
law 53814
subst 53813 53446 53388 53451 53815
+ 112 53442
+ 53409 113
= 53817 53818
spec 21203 53386 21204
spec 53819 53445 53820
subst 53809 53810 53389 53816 53821
refl 53805
law 53823
subst 53808 53804 53389 53822 53824
+ 112 53435
+ 53407 113
= 53826 53827
spec 21203 53384 21204
spec 53828 53780 53829
subst 53803 53805 53390 53825 53830
refl 53799
law 53832
subst 53802 53798 53390 53831 53833
+ 112 53428
+ 53405 113
= 53835 53836
spec 21203 53382 21204
spec 53837 53781 53838
subst 53797 53799 53391 53834 53839
refl 53793
law 53841
subst 53796 53792 53391 53840 53842
+ 112 53421
+ 53404 113
= 53844 53845
spec 21203 64 21204
spec 53846 53782 53847
subst 53791 53793 53392 53843 53848
= 53380 113
= 53379 1
+ 1 966
+ 51 53852
* 53853 53445
+ 5 48162
+ 51 53855
* 53856 53785
= 53857 1
+ 53382 53563
+ 64 53859
+ 53445 53860
+ 53405 53565
+ 53404 53862
+ 53785 53863
= 53864 1
+ 53386 53383
+ 53384 53866
+ 53382 53867
+ 64 53868
+ 5 53869
+ 53409 53406
+ 53407 53871
+ 53405 53872
+ 53404 53873
+ 17 53874
= 53875 1
+ 5 53868
+ 64 53877
+ 17 53873
+ 53404 53879
= 53880 53421
= 53879 1
+ 5 53867
+ 53382 53883
+ 17 53872
+ 53405 53885
= 53886 53428
= 53885 1
+ 5 53866
+ 53384 53889
+ 17 53871
+ 53407 53891
= 53892 53435
+ 17 53442
+ 53409 25
= 53894 53895
spec 25040 53386 25041
spec 53896 53383 53897
refl 53890
law 53899
subst 53893 53889 53780 53898 53900
+ 17 53435
+ 53407 25
= 53902 53903
spec 25040 53384 25041
spec 53904 53866 53905
subst 53888 53890 53781 53901 53906
refl 53884
law 53908
subst 53887 53883 53781 53907 53909
+ 17 53428
+ 53405 25
= 53911 53912
spec 25040 53382 25041
spec 53913 53867 53914
subst 53882 53884 53782 53910 53915
refl 53878
law 53917
subst 53881 53877 53782 53916 53918
+ 17 53421
+ 53404 25
= 53920 53921
spec 25040 64 25041
spec 53922 53868 53923
subst 53876 53878 53783 53919 53924
+ 53383 53860
+ 5 53926
+ 53406 53863
+ 17 53928
= 53929 25
= 53928 1
+ 53383 53859
+ 64 53932
+ 53406 53862
+ 53404 53934
= 53935 53421
= 53934 1
+ 53383 53563
+ 53382 53938
+ 53406 53565
+ 53405 53940
= 53941 53428
= 53940 1
+ 53383 53386
+ 53384 53944
+ 53406 53409
+ 53407 53946
= 53947 53435
spec 53459 53386 53460
refl 53945
law 53950
subst 53948 53944 53866 53949 53951
+ 53406 53435
+ 53407 53457
= 53953 53954
+ 52648 8
+ 52648 1
+ 5 53957
= 53956 53958
all 53959
spec 34 53383 4882
spec 53960 53384 53961
spec 53955 53386 53962
subst 53943 53945 53867 53952 53963
refl 53939
law 53965
subst 53942 53938 53867 53964 53966
+ 53406 53428
+ 53405 53457
= 53968 53969
spec 53960 53382 53961
spec 53970 53563 53971
subst 53937 53939 53868 53967 53972
refl 53933
law 53974
subst 53936 53932 53868 53973 53975
+ 53406 53421
+ 53404 53457
= 53977 53978
spec 53960 64 53961
spec 53979 53859 53980
subst 53931 53933 53869 53976 53981
refl 53927
law 53983
subst 53930 53926 53869 53982 53984
+ 53785 1
+ 17 53457
= 53986 53987
spec 25069 53383 25070
spec 53988 53860 53989
subst 53865 53927 53870 53985 53990
subst 53865 53870 53783 53925 53991
* 51 53445
* 53852 53445
+ 53993 53994
* 51 53785
* 53855 53785
+ 53996 53997
= 53998 1
+ 53445 53994
+ 53785 53997
= 54001 53986
= 53997 1
+ 53382 53386
+ 53738 54004
+ 53405 53409
+ 53740 54006
= 54007 1
+ 53384 54004
+ 64 54009
+ 53407 54006
+ 53404 54011
= 54012 53421
+ 53407 53428
+ 53405 53435
= 54014 54015
+ 53495 1
+ 5 54017
= 53498 54018
all 54019
spec 34 53384 4882
spec 54020 53382 54021
spec 54016 53386 54022
refl 54010
law 54024
subst 54013 54009 53859 54023 54025
spec 53743 54004 53744
subst 54008 54010 53860 54026 54027
* 966 53445
+ 53748 54029
* 5 53785
* 48162 53785
+ 54031 54032
= 54033 1
+ 53738 54029
+ 53740 54032
= 54036 53741
= 54032 1
* 966 5
* 966 53383
+ 54039 54040
* 48162 17
* 48162 53406
+ 54042 54043
= 54044 1
+ 53382 54040
+ 53405 54043
= 54047 53428
= 54043 1
* 112 53383
* 1 54050
* 127 53406
* 5 54052
= 54053 59
= 54052 1
* 348 112
* 53377 127
= 54057 43924
refl 54056
law 54059
subst 54058 348 53383 53757 54060
= 1 54057
* 53377 1
* 127 292
= 54063 54064
all 53267
spec 86 112 4882
spec 54066 17 54067
spec 54065 112 54068
subst 54062 54056 54050 54069 54060
subst 54055 54056 53607 54061 54070
subst 54055 53607 53385 53621 54071
refl 54051
law 54073
subst 54054 54050 53385 54072 54074
* 48162 1
* 5 20401
= 54076 54077
spec 85 112 53252
spec 54078 53383 54079
subst 54049 54051 53386 54075 54080
refl 54046
law 54082
subst 54048 54040 53386 54081 54083
+ 1 54043
= 54044 54085
= 54042 1
* 1 148
* 5 146
= 54089 59
refl 54088
law 54091
subst 54090 148 1127 47487 54092
spec 54078 5 54079
subst 54087 54088 53382 54093 54094
refl 54041
law 54096
subst 54086 54039 53382 54095 54097
subst 54045 54046 54004 54084 54098
* 48162 25
+ 54042 54076
= 54100 54101
* 17 364
* 54103 8
* 54103 5
* 54103 1
+ 54105 54106
= 54104 54107
all 54108
spec 74 966 4882
spec 54109 5 54110
spec 54102 53383 54111
subst 54038 54041 54004 54099 54112
refl 54035
law 54114
subst 54037 54029 54004 54113 54115
+ 1 54032
= 54033 54117
refl 54030
law 54119
subst 54118 53748 53738 53753 54120
subst 54034 54035 54005 54116 54121
* 53855 1
+ 59 54076
= 54123 54124
spec 79 966 52880
spec 54125 53445 54126
subst 54003 54030 54005 54122 54127
subst 54003 54005 53860 54028 54128
refl 54000
law 54130
subst 54002 53994 53860 54129 54131
+ 1 53997
= 53998 54133
= 53996 1
* 51 53383
+ 794 54136
* 51 53406
+ 24963 54138
= 54139 1
+ 5 54136
+ 17 54138
= 54142 25
spec 56 53383 4882
refl 54141
law 54145
subst 54143 54136 53383 54144 54146
+ 1 54138
= 54139 54148
refl 54137
law 54150
subst 54149 794 5 24969 54151
subst 54140 54141 53445 54147 54152
* 51 25
+ 24963 55
= 54154 54155
spec 20466 5 20467
spec 54156 53383 54157
subst 54135 54137 53445 54153 54158
refl 53995
law 54160
subst 54134 53993 53445 54159 54161
subst 53999 54000 53861 54132 54162
* 53856 1
+ 55 54123
= 54164 54165
spec 20492 53852 20493
spec 54166 53445 54167
subst 53858 53995 53861 54163 54168
subst 53858 53861 53783 53992 54169
* 53853 445
* 53856 53378
= 54172 54164
refl 54171
law 54174
subst 54173 445 53445 53761 54175
* 1 53378
= 53379 54177
= 666 1
+ 53852 51
+ 53855 51
= 54181 1
+ 51 966
+ 1 54183
+ 5 216
= 54185 12696
spec 34 1 4882
spec 33 51 54187
spec 54186 966 54188
+ 966 51
+ 1 54190
+ 48162 51
+ 5 54192
= 54193 8
+ 48162 1
+ 1 48162
= 54195 54196
spec 15 966 4882
spec 54197 51 54198
refl 54191
law 54200
subst 54194 54190 54183 54199 54201
+ 53855 1
+ 5 54195
= 54203 54204
spec 22 966 52761
spec 54205 51 54206
subst 54182 54191 54184 54202 54207
subst 54182 54184 53853 54189 54208
s 53852
= 1 54181
+ 53852 0
s 54212
+ 53855 0
s 54214
= 54215 193
add0 53852
law 54217
refl 54213
law 54219
subst 54216 54212 53852 54218 54220
addS 53852 0
law 54222
subst 54182 54213 54210 54221 54223
refl 54180
law 54225
subst 54211 54180 54210 54224 54226
= 666 193
= 568 1
* 12652 5
= 54230 1
+ 794 24871
= 54232 1
+ 1 292
+ 5 24871
= 54235 8
spec 47485 1 47486
refl 54234
law 54238
subst 54236 292 966 54237 54239
+ 1 24871
= 54232 54241
refl 27331
law 54243
subst 54242 55 1 53312 54244
subst 54233 54234 53852 54240 54245
spec 20488 1 20494
subst 54231 27331 53852 54246 54247
= 568 64
refl 227
law 54250
subst 54249 222 20282 20570 54251
subst 54229 27330 53852 54248 54252
refl 444
law 54254
subst 54228 227 53852 54253 54255
subst 54179 54210 54180 54227 54256
subst 54179 54180 53853 54209 54257
refl 446
law 54259
subst 54178 444 53853 54258 54260
subst 53851 54171 53854 54176 54261
subst 53851 53854 53783 54170 54262
refl 447
law 54264
subst 53850 446 53783 54263 54265
subst 53381 53784 53392 53849 54266
subst 53381 53392 451 53779 54267
gen 54268
gen 54269
gen 54270
gen 54271
mp 456 53376 54272
intro 54273
imp 423 52195
all 54275
imp 54276 89
all 54277
imp 54278 89
imp 204 54279
all 54280
spec 54280 1 4882
spec 92 1 4882
mp 92 54282 54283
intro 54284
imp 226 52195
all 54286
imp 54287 89
all 54288
imp 54289 89
imp 379 54290
imp 54280 54291
all 54292
imp 5378 434
all 54294
imp 54295 89
all 54296
imp 54297 89
imp 97 54298
ind 54280
* 6 112
s 54301
* 54302 1
* 242 0
s 54304
= 54303 54305
imp 54306 89
all 54307
imp 54308 89
imp 5378 54309
all 54310
spec 54296 0 4882
spec 181 1 4882
imp 97 186
imp 812 54314
spec 16807 0 16808
spec 54315 1 54316
mp 5378 54317 4882
spec 97 1 4882
mp 97 54318 54319
mp 180 54313 54320
intro 54321
dne 54322
intro 54323
gen 54324
mp 54311 54312 54325
intro 54326
intro 54327
mp 54299 54300 54328
mp 379 24438 4882
mp 204 4882 54330
* 50948 17
s 54332
= 52205 54333
imp 54334 89
all 54335
imp 54336 89
imp 7641 54337
all 54338
imp 54339 89
all 54340
imp 54341 89
* 384 5
= 54343 52399
imp 54344 89
all 54345
imp 54346 89
imp 54347 89
all 54348
= 113 112
imp 54350 89
all 54351
imp 54352 89
* 514 5
= 54354 52410
imp 54355 89
all 54356
imp 54357 89
imp 54358 89
all 54359
imp 54360 89
imp 15931 54361
imp 52338 54362
imp 50946 54363
imp 50939 54364
imp 22544 50996
imp 283 54366
all 54367
* 685 5
s 52435
= 54369 54370
imp 54371 89
all 54372
imp 54373 89
imp 54374 89
all 54375
imp 54376 89
imp 379 54377
imp 51073 54378
imp 54368 54379
imp 50992 54380
all 54381
= 216 519
imp 54383 89
all 54384
imp 54385 89
= 59 690
imp 54387 89
all 54388
imp 54389 89
imp 363 54390
imp 283 54391
all 54392
* 734 5
* 45496 1
s 54395
= 54394 54396
imp 54397 89
all 54398
imp 54399 89
imp 54400 89
all 54401
imp 54402 89
imp 379 54403
imp 375 54404
imp 54393 54405
imp 54386 54406
all 54407
all 54408
spec 400 112 4882
spec 54409 17 54410
spec 54382 17 54411
spec 54365 5 54412
mp 359 54413 4882
mp 371 54414 4882
spec 92 17 4882
mp 54353 54415 54416
mp 756 54417 4882
* 52536 17
s 54419
= 52564 54420
imp 54421 89
all 54422
imp 54423 89
imp 7660 54424
all 54425
imp 54426 89
all 54427
imp 54428 89
* 43677 1
* 51229 17
s 54431
= 54430 54432
imp 54433 89
all 54434
imp 54435 89
imp 7876 54436
all 54437
imp 54438 89
all 54439
imp 54440 89
* 127 54420
+ 54442 17
* 52536 54443
s 54444
= 52564 54445
imp 54446 89
all 54447
imp 54448 89
imp 7660 54449
all 54450
* 17 52399
+ 54452 1
spec 54439 54453 4882
* 734 1
= 54455 5
imp 54456 89
all 54457
imp 54458 89
s 52640
* 52254 54460
* 112 54460
+ 54462 5
* 50948 54463
s 54464
= 1 54445
* 52536 1
s 54467
* 127 54468
+ 54469 1
* 52536 54470
s 54471
* 52538 54468
= 54472 54473
* 51229 1
s 54475
* 5 54476
+ 54477 1
* 51229 54478
s 54479
* 51229 5
s 54481
* 54482 54476
= 54480 54483
all 54484
spec 411 50948 4882
spec 54485 112 54486
spec 54474 5 54487
refl 54465
law 54489
subst 54466 54465 54461 54488 54490
* 52538 54420
= 52564 54492
imp 54493 89
all 54494
imp 54495 89
* 51229 364
s 54497
= 54455 54498
imp 54499 89
all 54500
imp 54501 89
* 54498 5
= 54455 54503
imp 54504 89
all 54505
imp 54506 89
imp 54502 54507
= 52490 17
imp 54509 89
all 54510
imp 54511 89
= 52490 69
imp 54513 89
all 54514
imp 54515 89
imp 54512 54516
all 54517
* 193 512
s 54519
spec 303 54520 4882
spec 54518 52254 54521
spec 54508 54460 54522
= 54430 54498
imp 54524 89
all 54525
imp 54526 89
imp 2021 54527
spec 54528 1 4882
spec 209 127 52147
spec 305 127 41607
mp 7660 54531 4882
mp 24689 54530 54532
mp 34912 54533 4882
mp 1749 54529 54534
mp 52568 54523 54535
mp 54496 4882 54536
intro 54537
* 51229 112
s 54539
* 54498 54540
= 54430 54541
imp 54542 89
all 54543
imp 54544 89
* 864 690
s 54546
* 54547 1
= 54548 5
imp 54549 89
all 54550
imp 54551 89
* 54460 52254
= 1 54492
* 52538 1
* 1 52538
= 54555 54556
spec 66 52254 4882
spec 54557 54460 54558
refl 54461
law 54560
subst 54554 54461 54553 54559 54561
* 50167 1
= 54563 54420
imp 54564 89
all 54565
imp 54566 89
= 54548 54540
imp 54568 89
all 54569
imp 54570 89
* 54540 5
= 54548 54572
imp 54573 89
all 54574
imp 54575 89
imp 54571 54576
* 1091 739
s 54578
* 54579 1
= 54580 17
imp 54581 89
all 54582
imp 54583 89
= 54580 69
imp 54585 89
all 54586
imp 54587 89
imp 54584 54588
all 54589
spec 303 46613 4882
spec 54590 54460 54591
spec 54577 52254 54592
* 46613 17
= 54594 54460
spec 54565 17 4882
mp 54595 54596 4882
intro 54597
mp 54567 54593 54598
subst 54552 54553 54461 54562 54599
subst 54545 127 1 34918 54600
mp 54496 4882 54601
intro 54602
mp 34912 54538 54603
intro 54604
dne 54605
subst 54459 54461 54465 54491 54606
intro 54607
gen 54608
mp 54451 54454 54609
intro 54610
mp 54441 4882 54611
intro 54612
gen 54613
mp 54346 4882 54614
intro 54615
dne 54616
mp 54429 4882 54617
intro 54618
gen 54619
mp 54349 54418 54620
intro 54621
dne 54622
mp 54342 4882 54623
intro 54624
gen 54625
mp 54278 54331 54626
intro 54627
dne 54628
intro 54629
intro 54630
gen 54631
mp 54293 54329 54632
mp 54281 54285 54633
intro 54634
intro 54635
gen 54636
gen 54637
mp 443 54274 54638
intro 54639
* 17 47440
+ 54641 5
* 112 54642
s 54643
= 54644 1
* 5 4755
* 1 54646
+ 29923 53404
+ 54647 54648
+ 51 54649
s 348
* 54651 47440
= 1 54652
= 54652 1
+ 51 53404
+ 51 29923
* 54655 54656
+ 51 53383
* 54658 47474
= 54659 1
+ 54647 53404
+ 54656 54661
* 5 53385
+ 54663 53383
+ 47474 54664
= 54665 1
+ 29923 54661
+ 51 54667
+ 1127 54664
+ 51 54669
= 54670 216
+ 54663 1
+ 1127 54672
+ 1127 1
+ 54663 54674
= 54673 54675
+ 47478 8
+ 5 47479
= 54677 54678
all 54679
spec 34 29923 4882
spec 54680 54647 54681
spec 54676 53404 54682
refl 54668
law 54684
subst 54671 54667 54649 54683 54685
+ 47474 1
+ 51 54674
= 54687 54688
spec 12698 29923 12699
spec 54689 54661 54690
subst 54666 54668 54650 54686 54691
* 51 54656
* 53404 54656
+ 54693 54694
* 51 47474
* 53383 47474
+ 54696 54697
= 54698 1
+ 54656 54694
+ 47474 54697
= 54701 54687
= 54697 1
+ 53404 54647
+ 53383 1
+ 1 53383
= 54705 54706
spec 15 53404 4882
spec 54707 54647 54708
* 53404 29923
+ 53679 54710
* 53383 51
* 53383 1127
+ 54712 54713
= 54714 1
+ 53404 54710
+ 53383 54713
= 54717 54705
= 54713 1
* 1 4755
* 5 54720
* 5 4763
* 17 54722
= 54723 1
* 64 4755
spec 53688 4755 53689
* 59 4755
* 69 4763
* 1 4763
= 54728 54729
= 70 29923
spec 66 5 4882
spec 54731 1 54732
refl 54727
law 54734
subst 54730 59 64 54733 54735
= 1 54728
* 148 1
* 112 59
= 54738 54739
all 54740
spec 86 5 4882
spec 54741 1 54742
spec 84 4755 54743
subst 54737 54727 54721 54744 54735
subst 54724 54727 54725 54736 54745
subst 54724 54725 54647 54726 54746
* 17 29923
* 5 54748
* 112 1127
* 17 54750
= 54751 70
= 54750 1
* 29923 17
* 1127 1
* 5 292
= 54755 54756
spec 85 17 53252
spec 54757 17 54758
* 70 17
* 148 112
= 54761 966
= 292 966
spec 66 17 4882
spec 54763 1 54764
refl 54760
law 54766
subst 54762 70 29923 54765 54767
= 1 54761
spec 53618 1 53619
spec 54740 17 54770
subst 54769 54760 54748 54771 54767
subst 54753 54760 54754 54768 54772
subst 54753 54754 54720 54759 54773
refl 54749
law 54775
subst 54752 54748 54720 54774 54776
* 17 292
= 53706 54778
spec 54741 17 54742
spec 54779 29923 54780
subst 54719 54749 54721 54777 54781
subst 54719 54721 54647 54747 54782
refl 54716
law 54784
subst 54718 54710 54647 54783 54785
+ 1 54713
= 54714 54787
spec 53 53404 4882
refl 54711
law 54790
subst 54788 53679 53404 54789 54791
subst 54715 54716 54704 54786 54792
* 53383 216
+ 54712 53706
= 54794 54795
* 53406 8
* 53406 5
+ 54798 53612
= 54797 54799
all 54800
spec 74 53404 4882
spec 54801 51 54802
spec 54796 29923 54803
subst 54703 54711 54704 54793 54804
subst 54703 54704 54661 54709 54805
refl 54700
law 54807
subst 54702 54694 54661 54806 54808
+ 1 54697
= 54698 54810
= 54696 1
* 51 29923
+ 20431 54813
* 51 1127
+ 20431 54815
= 54816 1
+ 51 54813
+ 51 54815
= 54819 216
spec 56 29923 4882
refl 54818
law 54822
subst 54820 54813 29923 54821 54823
+ 1 54815
= 54816 54825
refl 54814
law 54827
subst 54826 20431 51 20455 54828
subst 54817 54818 54656 54824 54829
spec 20462 29923 20468
subst 54812 54814 54656 54830 54831
refl 54695
law 54833
subst 54811 54693 54656 54832 54834
subst 54699 54700 54662 54809 54835
* 54658 1
+ 55 53706
= 54837 54838
spec 20492 53404 20493
spec 54839 54656 54840
subst 54660 54695 54662 54836 54841
subst 54660 54662 54650 54692 54842
* 54655 402
* 54658 47440
= 54845 54837
= 47440 1
+ 29923 51
+ 1 1127
= 54674 54849
spec 15 29923 4882
spec 54850 51 54851
s 29923
= 1 47477
= 47477 1
+ 29923 0
s 54856
= 47498 193
add0 29923
law 54859
refl 54857
law 54861
subst 54858 54856 29923 54860 54862
addS 29923 0
law 54864
subst 54855 54857 54853 54863 54865
refl 54848
law 54867
subst 54854 54848 54853 54866 54868
= 47440 193
refl 402
law 54871
subst 54870 70 29923 54765 54872
subst 54847 54853 54848 54869 54873
subst 54847 54848 54656 54852 54874
refl 54844
law 54876
subst 54846 402 54656 54875 54877
* 1 47440
= 54652 54879
= 54651 1
+ 53404 51
spec 54707 51 54708
s 53404
+ 53383 51
= 1 54885
= 54885 1
+ 53404 0
s 54888
+ 53383 0
s 54890
= 54891 193
add0 53404
law 54893
refl 54889
law 54895
subst 54892 54888 53404 54894 54896
addS 53404 0
law 54898
subst 54887 54889 54884 54897 54899
refl 54882
law 54901
subst 54886 54882 54884 54900 54902
= 54651 193
spec 54763 5 54764
refl 407
law 54906
subst 54904 69 53404 54905 54907
subst 54881 54884 54882 54903 54908
subst 54881 54882 54655 54883 54909
refl 408
law 54911
subst 54880 407 54655 54910 54912
subst 54654 54844 54657 54878 54913
subst 54654 54657 54650 54843 54914
subst 54653 408 54650 54915 54912
+ 54649 51
+ 1127 53383
+ 54663 54918
+ 54919 51
= 54920 1
+ 51 54648
+ 54647 54922
+ 54663 216
+ 51 54672
= 54924 54925
* 17 53408
+ 54927 8
+ 54927 1
+ 5 54929
= 54928 54930
all 54931
spec 34 54647 4882
spec 54932 51 54933
spec 54926 54648 54934
+ 54648 51
+ 54647 54936
+ 54918 51
+ 54663 54938
= 54939 54672
= 54938 1
+ 29923 54655
+ 1127 216
= 54943 54688
spec 54680 51 54681
spec 54944 53404 54945
+ 29923 54882
+ 1127 54885
= 54948 54674
refl 54947
law 54950
subst 54949 54882 54655 54883 54951
+ 54918 1
+ 1127 54705
= 54953 54954
+ 47478 5
+ 54956 1
= 54957 54677
all 54958
spec 23 29923 4882
spec 54959 53404 54960
spec 54955 51 54961
subst 54941 54947 54942 54952 54962
subst 54941 54942 54922 54946 54963
refl 54937
law 54965
subst 54940 54936 54922 54964 54966
+ 54919 1
+ 54663 54953
= 54968 54969
+ 54927 5
+ 54971 1
= 54972 54928
all 54973
spec 23 54647 4882
spec 54974 54648 54975
spec 54970 51 54976
subst 54921 54937 54923 54967 54977
subst 54921 54923 54650 54935 54978
s 54649
= 1 54920
+ 54649 0
s 54982
+ 54919 0
s 54984
= 54985 193
add0 54649
law 54987
refl 54983
law 54989
subst 54986 54982 54649 54988 54990
addS 54649 0
law 54992
subst 54921 54983 54980 54991 54993
refl 54917
law 54995
subst 54981 54917 54980 54994 54996
= 54644 193
= 54643 1
* 1 53404
+ 55000 5
+ 1 55001
* 17 55002
* 5 53383
+ 55004 17
+ 5 55005
* 112 55006
= 55007 1
* 17 55001
+ 70 55009
* 112 55005
+ 148 55011
= 55012 1
+ 29923 55009
+ 1127 55011
= 55015 54674
= 55011 1
* 17 55000
+ 55018 69
* 112 55004
+ 55020 348
= 55021 1
+ 54647 69
+ 54663 348
= 55024 54672
refl 55023
law 55026
subst 55025 69 53404 54905 55027
+ 1 348
= 55021 55029
= 55020 1
* 17 53404
* 1 55032
* 5 54050
= 55034 59
= 54050 1
* 53404 17
spec 54779 17 54780
* 69 17
= 54056 966
refl 55039
law 55041
subst 55040 69 53404 54905 55042
= 1 54056
* 348 1
* 112 70
= 55045 55046
spec 53618 5 53619
spec 55047 17 55048
subst 55044 55039 55032 55049 55042
subst 55036 55039 55037 55043 55050
subst 55036 55037 54646 55038 55051
refl 55033
law 55053
subst 55035 55032 54646 55052 55054
* 29923 53404
spec 54757 53404 54758
* 70 53404
* 148 53383
= 55059 53384
refl 55058
law 55061
subst 55060 70 29923 54765 55062
= 1 55059
spec 54740 53404 54770
subst 55064 55058 55018 55065 55062
subst 55031 55058 55056 55063 55066
subst 55031 55056 55033 55057 55067
subst 55031 55033 54647 55055 55068
refl 55019
law 55070
subst 55030 55018 54647 55069 55071
subst 55022 55023 54661 55028 55072
+ 55004 1
* 112 55074
+ 55020 292
= 55075 55076
spec 26755 55000 26756
spec 55077 5 55078
subst 55017 55019 54661 55073 55079
refl 55014
law 55081
subst 55016 55009 54661 55080 55082
+ 1 55011
= 55012 55084
refl 55010
law 55086
subst 55085 70 29923 54765 55087
subst 55013 55014 54667 55083 55088
spec 26755 1 26756
spec 24950 55001 55090
subst 55008 55010 54667 55089 55091
subst 55008 54667 54649 54683 55092
= 54643 292
= 54642 1
+ 55001 1
+ 55005 5
= 55097 1
+ 55000 13
+ 55004 8
+ 5 55074
= 55100 55101
* 17 53406
+ 55103 8
+ 55103 1
+ 5 55105
= 55104 55106
all 55107
spec 34 55000 4882
spec 55108 1 55109
spec 55102 5 55110
+ 55000 8
+ 55004 18
= 55113 55074
refl 55112
law 55115
subst 55114 8 13 52975 55116
+ 55005 1
+ 55004 25
= 55118 55119
+ 55103 5
+ 55121 1
= 55122 55104
all 55123
spec 23 55000 4882
spec 55124 5 55125
spec 55120 1 55126
subst 55098 55112 55099 55117 55127
subst 55098 55099 55002 55111 55128
= 54642 13
= 54641 1
* 5 54656
* 17 47474
= 55133 1
+ 5 55000
spec 24997 55000 24998
* 5 29923
+ 24935 55137
* 17 1127
+ 24937 55139
= 55140 1
+ 5 55137
+ 17 55139
= 55143 25
= 55139 1
* 64 17
spec 53688 17 53689
* 59 17
* 69 112
= 55149 966
refl 55148
law 55151
subst 55150 59 64 54733 55152
= 1 55149
spec 84 17 54743
subst 55154 55148 55137 55155 55152
subst 55145 55148 55146 55153 55156
subst 55145 55146 55000 55147 55157
refl 55142
law 55159
subst 55144 55137 55000 55158 55160
+ 1 55139
= 55140 55162
refl 55138
law 55164
subst 55163 24935 5 24941 55165
subst 55141 55142 55135 55161 55166
spec 24947 29923 24953
subst 55134 55138 55135 55167 55168
subst 55134 55135 55001 55136 55169
= 54641 70
refl 403
law 55172
subst 55171 402 54656 54875 55173
subst 55131 55132 55001 55170 55174
refl 404
law 55176
subst 55130 403 55001 55175 55177
subst 55095 55096 55002 55129 55178
refl 405
law 55180
subst 55094 404 55002 55179 55181
subst 54999 55003 54649 55093 55182
refl 406
law 55184
subst 54998 405 54649 55183 55185
subst 54645 54980 54917 54997 55186
subst 54645 54917 54650 54979 55187
subst 54645 54650 408 54916 55188
gen 55189
gen 55190
gen 55191
mp 412 54640 55192
intro 55193
* 45434 5
* 46613 1
s 55196
= 55195 55197
imp 55198 89
all 55199
imp 55200 89
imp 55201 89
all 55202
imp 55203 89
= 58 364
imp 55205 89
all 55206
spec 50945 193 4882
mp 220 55208 6915
spec 17795 112 17796
+ 193 5
= 55211 17
spec 421 5 4882
+ 6 17
= 55214 1
+ 51 13
+ 168 5
= 1 55217
= 55217 1
+ 21113 5
= 55220 1
+ 51 18
= 55222 216
refl 12696
law 55224
subst 55223 8 13 52975 55225
spec 24921 1 24922
subst 55221 12696 55216 55226 55227
= 55217 13
refl 7
law 55230
subst 55229 6 12694 25016 55231
subst 55219 12695 55216 55228 55232
subst 55218 7 55216 55233 55231
+ 216 5
spec 12698 1 12699
spec 12697 5 55236
= 55214 42
spec 15 1 4882
spec 14 51 55239
= 1 24996
= 24996 1
s 32478
= 25003 193
add0 1
law 55245
refl 55243
law 55247
subst 55244 32478 1 55246 55248
addS 1 0
law 55250
subst 55242 55243 193 55249 55251
refl 26176
law 55253
subst 55241 26176 193 55252 55254
subst 24675 26176 216 55240 55255
refl 55211
law 55257
subst 55238 193 216 55256 55258
subst 55215 55235 55216 55237 55259
subst 55215 55216 7 55234 55260
subst 55215 7 17 4882 55261
mp 55212 55213 55262
intro 55263
mp 423 55210 55264
mp 4762 55265 4882
mp 15931 55209 55266
* 51094 5
s 54563
= 55268 55269
imp 55270 89
all 55271
imp 55272 89
imp 55273 89
all 55274
imp 55275 89
* 45434 1
* 45433 45433
* 45433 55278
s 55279
= 55277 55280
imp 55281 89
all 55282
= 216 45433
imp 55284 89
all 55285
imp 55286 89
spec 346 380 4882
= 216 568
imp 55289 89
all 55290
imp 55291 89
imp 283 55292
imp 52346 55293
spec 290 168 4882
spec 55294 364 55295
mp 52342 55296 52377
mp 50992 55297 4882
mp 55287 55288 55298
* 563 690
s 55300
* 55301 5
s 54548
= 55302 55303
imp 55304 89
all 55305
imp 55306 89
imp 55307 89
all 55308
imp 55309 89
* 561 51093
* 47397 55311
+ 55312 5
* 51094 55313
= 55314 55269
imp 55315 89
all 55316
imp 55317 89
* 222 45433
* 25597 55319
+ 55320 1
spec 55308 55321 4882
* 45434 55321
* 46613 55320
s 55324
= 55323 55325
spec 55316 55320 4882
= 55314 1
* 45434 55320
+ 55329 55277
* 51094 55312
+ 55331 55268
= 55332 1
+ 55329 55280
* 51093 51093
* 51093 55335
s 55336
+ 55331 55337
= 55338 1
* 513 55320
s 55340
+ 55329 55341
* 46887 55312
s 55343
+ 55331 55344
= 55345 1
+ 45434 513
* 55347 55320
s 55348
+ 51094 46887
* 55350 55312
s 55351
* 1 55312
s 55353
= 55352 55354
= 1 50167
= 50167 1
* 32451 512
s 55358
* 32537 519
s 55360
= 55361 1
+ 45433 513
s 55363
= 1 55350
+ 51094 1
+ 51093 1
s 55367
= 55366 55368
spec 11 45433 4882
spec 55369 513 55370
refl 55347
law 55372
subst 55365 55347 55364 55371 55373
= 55361 193
* 32537 1
+ 571 227
= 55376 55377
* 50032 1
+ 51659 59
= 55379 55380
all 55381
spec 80 222 4882
spec 55382 168 55383
spec 55378 512 55384
refl 55359
law 55386
subst 55375 55358 55363 55385 55387
subst 55362 55364 55347 55374 55388
s 42340
= 50167 55390
= 1 32537
addS 222 17
law 55393
subst 55392 32451 32392 55394 32758
= 1 28773
subst 55396 32391 127 4882 32724
subst 16204 127 32391 55397 16393
subst 12706 32392 32451 55395 55398
refl 46613
law 55400
subst 55391 561 32451 55399 55401
subst 55357 55359 55347 55389 55402
subst 55356 46613 55347 55403 55401
refl 55349
law 55405
subst 55355 55347 46613 55404 55406
+ 55329 55340
s 55408
+ 55331 55343
s 55410
= 55411 193
= 1 55351
* 55350 1
* 51094 1
* 46887 1
+ 55415 55416
= 55414 55417
+ 55301 5
* 55419 1
* 55301 1
+ 55421 59
= 55420 55422
all 55423
spec 80 45434 4882
spec 55424 513 55425
spec 55418 55320 55426
refl 55348
law 55428
subst 55413 55348 55408 55427 55429
refl 55409
law 55431
subst 55412 55408 55348 55430 55432
addS 55329 55340
law 55434
subst 55346 55409 55349 55433 55435
subst 55346 55349 55325 55407 55436
+ 55331 193
= 55338 55438
= 1 55343
= 55343 1
* 168 25597
* 512 55319
* 55442 55443
* 519 55311
* 1 55445
= 55446 55336
* 222 47397
= 1 55448
= 55448 1
* 168 5
* 222 55451
* 222 17
* 561 55453
= 55454 571
refl 55452
law 55456
subst 55455 55451 512 4882 55457
+ 55004 1127
+ 53404 55459
+ 5 55460
= 1 55454
= 55454 1
+ 5 53404
* 20282 55464
* 12652 53387
= 55466 1
+ 55464 55459
+ 53387 1
+ 17 54705
= 55469 55470
spec 25069 53404 25070
spec 55471 55459 55472
* 51 55464
* 112 55464
+ 55474 55475
* 51 53387
* 127 53387
+ 55477 55478
= 55479 1
+ 55464 55475
+ 53387 55478
= 55482 55469
= 55478 1
+ 1127 55004
spec 47481 55004 47482
* 112 53404
+ 148 55487
* 127 53383
+ 146 55489
= 55490 1
+ 1127 55487
+ 47478 55489
= 55493 47479
= 55489 1
* 5 348
* 17 53377
= 55497 70
refl 55496
law 55499
subst 55498 348 53383 53757 55500
* 1127 17
* 47478 1
* 17 20401
= 55503 55504
spec 54741 112 54742
spec 55505 17 55506
* 148 17
* 146 112
= 55509 966
refl 55508
law 55511
subst 55510 148 1127 47487 55512
= 1 55509
* 146 1
* 127 70
= 55515 55516
spec 54066 5 54067
spec 55517 17 55518
subst 55514 55508 55487 55519 55512
subst 55495 55508 55502 55513 55520
subst 55495 55502 55496 55507 55521
subst 55495 55496 55004 55501 55522
refl 55492
law 55524
subst 55494 55487 55004 55523 55525
+ 1 55489
= 55490 55527
refl 55488
law 55529
subst 55528 148 1127 47487 55530
subst 55491 55492 55485 55526 55531
* 127 25
+ 146 20401
= 55533 55534
spec 20409 5 20410
spec 55535 53404 55536
subst 55484 55488 55485 55532 55537
subst 55484 55485 55459 55486 55538
refl 55481
law 55540
subst 55483 55475 55459 55539 55541
+ 1 55478
= 55479 55543
= 55477 1
* 51 53404
+ 794 55546
+ 24963 54136
= 55548 1
+ 5 55546
+ 17 54136
= 55551 25
spec 56 53404 4882
refl 55550
law 55554
subst 55552 55546 53404 55553 55555
+ 1 54136
= 55548 55557
refl 55547
law 55559
subst 55558 794 5 24969 55560
subst 55549 55550 55464 55556 55561
spec 54156 53404 54157
subst 55545 55547 55464 55562 55563
refl 55476
law 55565
subst 55544 55474 55464 55564 55566
subst 55480 55481 55468 55542 55567
spec 20488 55464 20494
subst 55467 55476 55468 55568 55569
subst 55467 55468 55461 55473 55570
* 20282 55451
* 12652 55453
= 55573 20486
= 55453 1
* 21113 5
* 20282 17
= 55577 1
+ 794 69
+ 24963 348
= 55580 1
+ 5 69
+ 17 348
= 55583 25
refl 55582
law 55585
subst 55584 69 53404 54905 55586
= 55580 55029
refl 55579
law 55589
subst 55588 794 5 24969 55590
subst 55581 55582 55464 55587 55591
spec 27332 5 27333
subst 55578 55579 55464 55592 55593
= 55453 29923
refl 55451
law 55596
subst 55595 168 21113 21260 55597
subst 55575 55576 55464 55594 55598
refl 55572
law 55600
subst 55574 55451 55464 55599 55601
* 1 55453
= 55454 55603
subst 55604 222 20282 20570 55457
subst 55463 55572 55465 55602 55605
subst 55463 55465 55461 55571 55606
subst 55462 55452 55461 55607 55457
* 21113 47621
+ 17 47478
* 20282 55610
= 55611 1
+ 53404 55004
+ 47621 55613
+ 53383 55103
+ 55610 55615
= 55616 1
+ 1127 55613
+ 5 55618
+ 47478 55615
+ 17 55620
= 55621 25
= 55620 1
+ 53404 55485
+ 47478 55103
+ 53383 55625
= 55626 54705
refl 55624
law 55628
subst 55627 55485 55459 55486 55629
+ 47478 54705
+ 53383 47479
= 55631 55632
+ 1023 8
+ 1023 1
+ 5 55635
= 55634 55636
all 55637
spec 34 1127 4882
spec 55638 53404 55639
spec 55633 55004 55640
subst 55623 55624 55460 55630 55641
refl 55619
law 55643
subst 55622 55618 55460 55642 55644
+ 55610 1
+ 17 47479
= 55646 55647
spec 25069 1127 25070
spec 55648 55613 55649
subst 55617 55619 55461 55645 55650
* 51 47621
* 17 47621
+ 55652 55653
* 51 55610
* 112 55610
+ 55655 55656
= 55657 1
+ 47621 55653
+ 55610 55656
= 55660 55646
= 55656 1
+ 69 55139
* 112 47478
+ 348 55664
= 55665 1
+ 53404 55139
+ 53383 55664
= 55668 54705
= 55664 1
* 53404 112
spec 54779 112 54780
* 348 127
= 55673 43924
refl 55149
law 55675
subst 55674 69 53404 54905 55676
= 1 55673
spec 55047 112 55048
subst 55678 55149 55139 55679 55676
subst 55670 55149 55671 55677 55680
subst 55670 55671 55004 55672 55681
refl 55667
law 55683
subst 55669 55139 55004 55682 55684
+ 1 55664
= 55665 55686
refl 55663
law 55688
subst 55687 69 53404 54905 55689
subst 55666 55667 55613 55685 55690
* 112 25
+ 348 292
= 55692 55693
spec 26755 5 26756
spec 55694 1127 55695
subst 55662 55663 55613 55691 55696
refl 55659
law 55698
subst 55661 55653 55613 55697 55699
+ 1 55656
= 55657 55701
= 55655 1
+ 794 54815
* 51 47478
+ 24963 55705
= 55706 1
+ 5 54815
+ 17 55705
= 55709 25
spec 56 1127 4882
refl 55708
law 55712
subst 55710 54815 1127 55711 55713
+ 1 55705
= 55706 55715
refl 55704
law 55717
subst 55716 794 5 24969 55718
subst 55707 55708 47621 55714 55719
spec 54156 1127 54157
subst 55703 55704 47621 55720 55721
refl 55654
law 55723
subst 55702 55652 47621 55722 55724
subst 55658 55659 55614 55700 55725
spec 27332 47621 27333
subst 55612 55654 55614 55726 55727
subst 55612 55614 55461 55651 55728
* 21113 25597
* 20282 47397
= 55731 27330
refl 55730
law 55733
subst 55732 25597 47621 47648 55734
* 1 47397
= 55448 55736
refl 55442
law 55738
subst 55737 168 21113 21260 55739
subst 55450 55730 55609 55735 55740
subst 55450 55609 55461 55729 55741
subst 55450 55461 55452 55608 55742
subst 55450 55452 45433 55458 55743
subst 55449 55442 45433 55744 55739
* 51093 1
= 55746 55336
= 1 55445
= 55445 1
* 512 222
* 55750 45433
* 519 561
* 55752 51093
* 1 51093
= 55753 55754
* 519 1
= 55756 42340
spec 66 512 4882
spec 55757 222 55758
refl 55751
law 55760
subst 55755 55750 45433 55759 55761
= 1 55753
* 55752 1
* 519 571
= 55764 55765
* 690 5
* 55767 1
* 690 59
= 55768 55769
all 55770
spec 86 512 4882
spec 55771 222 55772
spec 55766 45433 55773
subst 55763 55751 55443 55774 55761
subst 55749 55751 55278 55762 55775
refl 55443
law 55777
subst 55748 55443 55278 55776 55778
refl 55279
law 55780
subst 55747 55278 55443 55779 55781
subst 55447 45433 55442 55745 55782
* 47397 1
* 46887 55784
* 55448 55756
= 55785 55786
* 50137 59
* 690 1
* 568 55789
= 55788 55790
all 55791
* 49482 59
* 939 70
= 55793 55794
all 55795
all 55796
spec 354 168 4882
spec 55797 512 55798
spec 55792 25597 55799
spec 55787 55319 55800
subst 55441 55444 55279 55783 55801
refl 55340
law 55803
subst 55440 55340 55279 55802 55804
refl 55334
law 55806
subst 55439 55279 55340 55805 55807
subst 55339 55342 55325 55437 55808
+ 55331 1
= 55332 55810
refl 55330
law 55812
subst 55811 55277 55280 4882 55813
subst 55333 55334 55325 55809 55814
+ 55312 1
* 51094 55816
+ 55331 55415
= 55817 55818
* 55301 8
+ 55302 55421
= 55820 55821
all 55822
spec 74 45434 4882
spec 55823 55320 55824
spec 55819 1 55825
subst 55328 55330 55325 55815 55826
mp 55326 55327 55827
intro 55828
mp 55318 55322 55829
intro 55830
mp 55310 4882 55831
intro 55832
gen 55833
mp 55283 55299 55834
intro 55835
dne 55836
mp 55276 4882 55837
intro 55838
gen 55839
mp 55207 55267 55840
intro 55841
dne 55842
mp 55204 4882 55843
intro 55844
gen 55845
mp 378 4882 55846
intro 55847
dne 55848
intro 55849
intro 55850
intro 55851
intro 55852
gen 55853
gen 55854
gen 55855
gen 55856
mp 401 55194 55857
intro 55858
* 53377 69
= 55860 1
* 112 83
* 112 69
* 127 55863
= 55864 1
* 112 53687
* 146 148
= 1 55867
spec 55517 70 55518
refl 350
law 55870
subst 55868 350 55866 55869 55871
= 55864 20401
= 55863 1
* 17 148
= 1 55875
= 55875 1
= 55875 70
refl 53687
law 55879
subst 55878 70 29923 54765 55880
subst 55877 55137 55000 55158 55881
subst 55876 53687 55000 55882 55880
* 17 64
= 55487 1
* 1 69
= 55496 59
refl 55886
law 55888
subst 55887 69 53404 54905 55889
* 29923 5
spec 54757 5 54758
* 70 5
= 55508 29923
refl 55893
law 55895
subst 55894 70 29923 54765 55896
= 1 55508
spec 54740 5 54770
subst 55898 55893 55884 55899 55896
subst 55885 55893 55891 55897 55900
subst 55885 55891 55886 55892 55901
subst 55885 55886 55000 55890 55902
= 55863 292
refl 83
law 55905
subst 55904 59 64 54733 55906
subst 55874 55884 55000 55903 55907
subst 55874 55000 53687 55883 55908
refl 55862
law 55910
subst 55873 83 53687 55909 55911
subst 55865 55866 350 55872 55912
spec 54065 59 54068
subst 55861 55862 350 55913 55914
gen 55915
gen 55916
gen 55917
gen 55918
mp 355 55859 55919
intro 55920
spec 337 1 4882
mp 283 55922 4882
* 168 1
* 17 4755
s 55925
= 55924 55926
imp 55927 89
all 55928
imp 55929 89
s 59
* 6 55931
= 55932 341
spec 55928 55931 4882
s 64
* 193 55935
* 1 1
* 1 55937
s 55938
= 55936 55939
subst 18806 5 193 4882 18808
* 6 5
s 55942
* 48727 55943
= 55944 1
+ 55937 55938
+ 55937 55946
+ 55937 55947
+ 1 55948
+ 1 55949
+ 1 55950
+ 51 55951
+ 51 55952
* 193 22378
s 55954
* 6 20222
s 55956
= 1 55957
= 55957 1
+ 55952 51
+ 339 340
+ 339 55961
+ 339 55962
+ 5 55963
+ 5 55964
+ 5 55965
+ 51 55966
+ 55967 51
= 55968 1
+ 55951 51
+ 51 55970
+ 55966 51
+ 51 55972
= 55973 216
= 55972 1
+ 51 55950
+ 1 55976
spec 54186 55950 54188
+ 55950 51
+ 1 55979
+ 55965 51
+ 5 55981
= 55982 8
= 55981 1
+ 51 55949
+ 1 55985
spec 54186 55949 54188
+ 55949 51
+ 1 55988
+ 55964 51
+ 5 55990
= 55991 8
= 55990 1
+ 51 55948
+ 1 55994
spec 54186 55948 54188
+ 55948 51
+ 1 55997
+ 55963 51
+ 5 55999
= 56000 8
= 55999 1
+ 51 55947
+ 55937 56003
+ 339 216
+ 339 1
+ 51 56006
= 56005 56007
+ 4755 8
+ 5 25058
= 56009 56010
all 56011
spec 34 55937 4882
spec 56012 51 56013
spec 56008 55947 56014
+ 55947 51
+ 55937 56016
+ 55962 51
+ 339 56018
= 56019 56006
= 56018 1
+ 51 55946
+ 55937 56022
spec 56008 55946 56014
+ 55946 51
+ 55937 56025
+ 55961 51
+ 339 56027
= 56028 56006
= 56027 1
+ 51 55938
+ 55937 56031
spec 56008 55938 56014
+ 55938 51
+ 55937 56034
+ 340 51
+ 339 56036
= 56037 56006
+ 340 1
+ 1 340
= 56039 56040
spec 15 55938 4882
spec 56041 51 56042
refl 56035
law 56044
subst 56038 56034 56031 56043 56045
+ 55961 1
+ 339 56039
= 56047 56048
+ 4755 5
+ 56050 1
= 56051 56009
all 56052
spec 23 55937 4882
spec 56053 55938 56054
spec 56049 51 56055
subst 56030 56035 56032 56046 56056
subst 56030 56032 56022 56033 56057
refl 56026
law 56059
subst 56029 56025 56022 56058 56060
+ 55962 1
+ 339 56047
= 56062 56063
spec 56053 55946 56054
spec 56064 51 56065
subst 56021 56026 56023 56061 56066
subst 56021 56023 56003 56024 56067
refl 56017
law 56069
subst 56020 56016 56003 56068 56070
+ 55963 1
+ 339 56062
= 56072 56073
spec 56053 55947 56054
spec 56074 51 56075
subst 56002 56017 56004 56071 56076
subst 56002 56004 55994 56015 56077
refl 55998
law 56079
subst 56001 55997 55994 56078 56080
+ 55964 1
+ 5 56072
= 56082 56083
spec 22 55948 52761
spec 56084 51 56085
subst 55993 55998 55995 56081 56086
subst 55993 55995 55985 55996 56087
refl 55989
law 56089
subst 55992 55988 55985 56088 56090
+ 55965 1
+ 5 56082
= 56092 56093
spec 22 55949 52761
spec 56094 51 56095
subst 55984 55989 55986 56091 56096
subst 55984 55986 55976 55987 56097
refl 55980
law 56099
subst 55983 55979 55976 56098 56100
+ 55966 1
+ 5 56092
= 56102 56103
spec 22 55950 52761
spec 56104 51 56105
subst 55975 55980 55977 56101 56106
subst 55975 55977 55952 55978 56107
refl 55971
law 56109
subst 55974 55970 55952 56108 56110
+ 55967 1
+ 51 56102
= 56112 56113
spec 12698 55951 12699
spec 56114 51 56115
subst 55969 55971 55953 56111 56116
s 55952
= 1 55968
+ 55952 0
s 56120
+ 55967 0
s 56122
= 56123 193
add0 55952
law 56125
refl 56121
law 56127
subst 56124 56120 55952 56126 56128
addS 55952 0
law 56130
subst 55969 56121 56118 56129 56131
refl 55960
law 56133
subst 56119 55960 56118 56132 56134
= 55957 193
= 55956 1
+ 1 55937
+ 1 56138
+ 51 56139
* 216 56140
* 12694 24912
= 56142 1
+ 1 55947
+ 56140 56144
+ 5 55962
+ 24912 56146
= 56147 1
+ 56139 56144
+ 51 56149
+ 24911 56146
+ 51 56151
= 56152 216
= 56151 1
+ 56138 56144
+ 1 56155
+ 24910 56146
+ 5 56157
= 56158 8
= 56157 1
+ 55937 56144
+ 1 56161
+ 339 56146
+ 5 56163
= 56164 8
+ 339 8
+ 5 56006
= 56166 56167
spec 56012 1 56013
spec 56168 55947 56169
refl 56162
law 56171
subst 56165 56161 55949 56170 56172
+ 24910 1
= 56174 56167
spec 22 55937 52761
spec 56175 56144 56176
subst 56160 56162 55950 56173 56177
refl 56156
law 56179
subst 56159 56155 55950 56178 56180
+ 24911 1
+ 5 56174
= 56182 56183
spec 22 56138 52761
spec 56184 56144 56185
subst 56154 56156 55951 56181 56186
refl 56150
law 56188
subst 56153 56149 55951 56187 56189
+ 24912 1
+ 51 56182
= 56191 56192
spec 12698 56139 12699
spec 56193 56144 56194
subst 56148 56150 55952 56190 56195
* 51 56140
* 1 56140
+ 56197 56198
* 51 24912
* 5 24912
+ 56200 56201
= 56202 1
+ 56140 56198
+ 24912 56201
= 56205 56191
= 56201 1
* 1 56139
+ 52 56208
* 5 24911
+ 24935 56210
= 56211 1
+ 1 56208
+ 5 56210
= 56214 8
= 56210 1
* 1 56138
+ 55937 56217
* 5 24910
+ 339 56219
= 56220 56006
* 5 8
+ 339 59
= 56222 56223
spec 73 1 52854
spec 56224 55937 56225
refl 56218
law 56227
subst 56221 56217 55946 56226 56228
spec 56224 56138 56225
subst 56216 56218 55947 56229 56230
refl 56213
law 56232
subst 56215 56208 55947 56231 56233
+ 1 56210
= 56211 56235
refl 56209
law 56237
subst 56236 52 1 52862 56238
subst 56212 56213 56144 56234 56239
spec 52869 56139 52870
subst 56207 56209 56144 56240 56241
refl 56204
law 56243
subst 56206 56198 56144 56242 56244
+ 1 56201
= 56202 56246
= 56200 1
* 51 56139
+ 20431 56249
* 51 24911
+ 20431 56251
= 56252 1
+ 51 56249
+ 51 56251
= 56255 216
= 56251 1
* 51 56138
+ 55 56258
* 51 24910
+ 794 56260
= 56261 1
+ 1 56258
+ 5 56260
= 56264 8
= 56260 1
* 51 55937
+ 55 56267
* 51 339
+ 794 56269
= 56270 1
+ 1 56267
+ 5 56269
= 56273 8
spec 56 55937 4882
refl 56272
law 56276
subst 56274 56267 55937 56275 56277
+ 1 56269
= 56270 56279
refl 56268
law 56281
subst 56280 55 1 53312 56282
subst 56271 56272 56138 56278 56283
spec 20466 1 20467
spec 20465 55937 56285
subst 56266 56268 56138 56284 56286
refl 56263
law 56288
subst 56265 56258 56138 56287 56289
+ 1 56260
= 56261 56291
refl 56259
law 56293
subst 56292 55 1 53312 56294
subst 56262 56263 56139 56290 56295
spec 20465 56138 56285
subst 56257 56259 56139 56296 56297
refl 56254
law 56299
subst 56256 56249 56139 56298 56300
+ 1 56251
= 56252 56302
refl 56250
law 56304
subst 56303 20431 51 20455 56305
subst 56253 56254 56140 56301 56306
spec 20462 56139 20468
subst 56248 56250 56140 56307 56308
refl 56199
law 56310
subst 56247 56197 56140 56309 56311
subst 56203 56204 56145 56245 56312
spec 20492 1 20493
spec 20491 56140 56314
subst 56143 56199 56145 56313 56315
subst 56143 56145 55952 56196 56316
* 216 22378
* 12694 20222
= 56319 20489
= 20222 1
* 216 216
= 24915 1
+ 216 56138
spec 12697 56138 55236
* 1 216
+ 20460 56326
= 24926 1
+ 216 56326
= 24931 12695
= 24925 1
+ 52 55937
+ 1 339
= 24936 56333
refl 56332
law 56335
subst 56334 52 1 52862 56336
spec 52869 1 52870
subst 56331 56332 56138 56337 56338
refl 56329
law 56340
subst 56330 56326 56138 56339 56341
+ 1 24925
= 24926 56343
= 24924 1
= 24962 1
+ 51 55
= 24966 216
refl 56347
law 56349
subst 56348 55 1 53312 56350
+ 1 794
= 24962 56352
refl 20461
law 56354
subst 56353 20431 51 20455 56355
subst 56346 56347 216 56351 56356
spec 20462 1 20468
subst 56345 20461 216 56357 56358
refl 56327
law 56360
subst 56344 20460 216 56359 56361
subst 56328 56329 56324 56342 56362
spec 20491 216 56314
subst 56323 56327 56324 56363 56364
subst 56323 56324 56140 56325 56365
* 216 193
= 24992 20489
refl 56367
law 56369
subst 56368 193 216 55256 56370
* 1 6
= 20222 56372
refl 22378
law 56374
subst 56373 193 216 55256 56375
subst 56321 56367 56322 56371 56376
subst 56321 56322 56140 56366 56377
refl 56318
law 56379
subst 56320 22378 56140 56378 56380
* 1 20222
= 55956 56382
refl 55954
law 56384
subst 56383 193 216 55256 56385
subst 56137 56318 56141 56381 56386
subst 56137 56141 55952 56317 56387
refl 55955
law 56389
subst 56136 55954 55952 56388 56390
subst 55959 56118 55960 56135 56391
subst 55959 55960 55953 56117 56392
subst 55958 55955 55953 56393 56390
+ 51 56138
* 20817 56395
* 29675 25033
= 56397 1
+ 1 56144
+ 51 56399
+ 56395 56400
+ 5 56146
+ 51 56402
+ 25033 56403
= 56404 1
+ 56138 56400
+ 51 56406
+ 24910 56403
+ 51 56408
= 56409 216
= 56408 1
+ 55937 56400
+ 1 56412
+ 339 56403
+ 5 56414
= 56415 8
= 56414 1
+ 55937 56399
+ 51 56418
+ 339 56402
+ 51 56420
= 56421 216
= 56420 1
spec 56168 56144 56169
subst 56423 56162 55950 56173 56424
refl 56419
law 56426
subst 56422 56418 55950 56425 56427
spec 56008 56399 56014
subst 56417 56419 55976 56428 56429
refl 56413
law 56431
subst 56416 56412 55976 56430 56432
spec 56175 56400 56176
subst 56411 56413 55977 56433 56434
subst 56411 55977 55952 55978 56435
refl 56407
law 56437
subst 56410 56406 55952 56436 56438
+ 25033 1
+ 51 56174
= 56440 56441
spec 12698 56138 12699
spec 56442 56400 56443
subst 56405 56407 55953 56439 56444
* 51 56395
* 216 56395
+ 56446 56447
* 51 25033
* 12694 25033
+ 56449 56450
= 56451 1
+ 56395 56447
+ 25033 56450
= 56454 56440
= 56450 1
+ 1 55946
+ 56395 56457
+ 5 55961
+ 25033 56459
= 56460 1
+ 56138 56457
+ 51 56462
+ 24910 56459
+ 51 56464
= 56465 216
= 56464 1
+ 55937 56457
+ 1 56468
+ 339 56459
+ 5 56470
= 56471 8
spec 56168 55946 56169
refl 56469
law 56474
subst 56472 56468 56144 56473 56475
spec 56175 56457 56176
subst 56467 56469 56399 56476 56477
refl 56463
law 56479
subst 56466 56462 56399 56478 56480
spec 56442 56457 56443
subst 56461 56463 56400 56481 56482
* 1 56395
+ 56446 56484
* 5 25033
+ 56449 56486
= 56487 1
+ 56395 56484
+ 25033 56486
= 56490 56440
= 56486 1
+ 52 56217
+ 24935 56219
= 56494 1
+ 1 56217
+ 5 56219
= 56497 8
refl 56496
law 56499
subst 56498 56217 55946 56226 56500
+ 1 56219
= 56494 56502
refl 56493
law 56504
subst 56503 52 1 52862 56505
subst 56495 56496 56457 56501 56506
spec 52869 56138 52870
subst 56492 56493 56457 56507 56508
refl 56489
law 56510
subst 56491 56484 56457 56509 56511
+ 1 56486
= 56487 56513
= 56449 1
+ 20431 56258
+ 20431 56260
= 56517 1
+ 51 56258
+ 51 56260
= 56520 216
refl 56519
law 56522
subst 56521 56258 56138 56287 56523
= 56517 56291
refl 56516
law 56526
subst 56525 20431 51 20455 56527
subst 56518 56519 56395 56524 56528
spec 20462 56138 20468
subst 56515 56516 56395 56529 56530
refl 56485
law 56532
subst 56514 56446 56395 56531 56533
subst 56488 56489 56458 56512 56534
spec 20491 56395 56314
subst 56456 56485 56458 56535 56536
subst 56456 56458 56400 56483 56537
refl 56453
law 56539
subst 56455 56447 56400 56538 56540
+ 1 56450
= 56451 56542
refl 56448
law 56544
subst 56543 56446 56395 56531 56545
subst 56452 56453 56401 56541 56546
* 29675 1
+ 55 20489
= 56548 56549
spec 20492 216 20493
spec 56550 56395 56551
subst 56398 56448 56401 56547 56552
subst 56398 56401 55953 56445 56553
* 193 1
s 56555
* 20817 56556
* 29675 55943
= 56558 56548
= 55943 1
+ 56138 51
= 25044 1
+ 51 55937
+ 1 56563
spec 54186 55937 54188
+ 55937 51
+ 1 56566
= 25054 8
= 56006 56333
spec 15 55937 4882
spec 56569 51 56570
refl 56567
law 56572
subst 56568 56566 56563 56571 56573
spec 56175 51 56176
subst 56562 56567 56564 56574 56575
subst 56562 56564 56395 56565 56576
s 56138
= 1 25044
+ 56138 0
s 56580
= 25330 193
add0 56138
law 56583
refl 56581
law 56585
subst 56582 56580 56138 56584 56586
addS 56138 0
law 56588
subst 56562 56581 56578 56587 56589
refl 56561
law 56591
subst 56579 56561 56578 56590 56592
= 55943 193
= 55942 1
* 216 1
* 12694 5
= 56597 1
+ 55 55937
+ 794 339
= 56600 56333
refl 56599
law 56602
subst 56601 55 1 53312 56603
spec 20491 1 56314
subst 56598 56599 56138 56604 56605
= 55942 64
refl 56555
law 56608
subst 56607 193 216 55256 56609
subst 56595 56596 56138 56606 56610
refl 56556
law 56612
subst 56594 56555 56138 56611 56613
subst 56560 56578 56561 56593 56614
subst 56560 56561 56395 56577 56615
refl 56557
law 56617
subst 56559 56556 56395 56616 56618
* 1 55943
= 55944 56620
s 193
= 48727 1
+ 216 51
+ 12694 51
= 56625 1
+ 51 26176
= 29783 216
refl 56627
law 56629
subst 56628 26176 216 55240 56630
spec 12697 51 55236
subst 56626 56627 20817 56631 56632
s 216
= 1 56625
+ 216 0
s 56636
s 32475
= 56638 193
add0 216
law 56640
refl 56637
law 56642
subst 56639 56636 216 56641 56643
addS 216 0
law 56645
subst 56626 56637 56634 56644 56646
refl 56624
law 56648
subst 56635 56624 56634 56647 56649
= 48727 193
refl 56622
law 56652
subst 56651 193 216 55256 56653
subst 56623 56634 56624 56650 56654
subst 56623 56624 20817 56633 56655
* 56622 56556
refl 56657
law 56658
subst 56621 56622 20817 56656 56659
subst 55945 56557 56396 56619 56660
subst 55945 56396 55953 56554 56661
subst 55945 55953 55955 56394 56662
subst 55940 193 5 55941 56663
mp 55933 55934 56664
intro 56665
mp 55930 4882 56666
intro 56667
gen 56668
mp 196 55923 56669
intro 56670
dne 56671
intro 56672
gen 56673
mp 347 55921 56674
intro 56675
spec 198 1 4882
spec 6912 1 6913
mp 283 56678 4882
subst 18351 1 0 4882 18371
mp 6910 56679 56680
intro 56681
mp 192 56677 56682
intro 56683
gen 56684
mp 338 56676 56685
intro 56686
= 8 222
imp 56688 89
all 56689
imp 56690 89
imp 56691 322
imp 283 56692
all 56693
imp 56694 326
imp 56695 89
imp 56696 89
imp 283 56697
imp 56698 89
imp 56699 89
all 56700
imp 56701 89
imp 334 56702
all 56703
= 8 0
imp 56705 89
all 56706
imp 56707 89
imp 56708 322
imp 283 56709
all 56710
imp 56711 200
imp 56712 89
imp 56713 89
imp 283 56714
imp 56715 89
imp 56716 89
all 56717
imp 56718 89
ind 334
= 59 168
imp 56721 89
all 56722
imp 56723 89
imp 56708 56724
imp 283 56725
all 56726
imp 102 89
imp 56727 56728
imp 56729 89
imp 56730 89
imp 220 56731
imp 56732 89
spec 56717 193 4882
mp 220 4882 6915
= 216 0
imp 56736 89
all 56737
imp 56738 89
spec 181 0 4882
imp 108 283
imp 279 56741
all 56742
spec 125 51 4882
spec 56743 1 56744
spec 56742 0 56745
mp 283 56746 4882
mp 56708 56747 4882
mp 56739 56740 56748
intro 56749
dne 56750
intro 56751
intro 56752
gen 56753
mp 56727 4882 56754
mp 102 56755 24437
intro 56756
mp 56730 56735 56757
intro 56758
mp 56733 56734 56759
intro 56760
mp 56719 56720 56761
= 8 561
imp 56763 89
all 56764
imp 56765 89
imp 56766 322
imp 283 56767
all 56768
imp 635 89
imp 56769 56770
imp 56771 89
imp 56772 89
imp 283 56773
imp 56774 89
imp 56775 89
all 56776
imp 56777 89
* 5 168
= 216 56779
imp 56780 89
all 56781
imp 56782 89
* 17 222
= 59 56784
imp 56785 89
all 56786
imp 56787 89
imp 56691 56788
imp 283 56789
all 56790
= 113 56779
imp 56792 89
all 56793
imp 56794 89
imp 56795 89
imp 56791 56796
imp 56797 89
imp 56798 89
imp 56783 56799
imp 56800 89
spec 56776 56372 4882
spec 290 1 4882
spec 289 6 56803
mp 283 56804 4882
mp 6927 56805 6929
mp 56783 4882 56806
imp 32421 89
= 70 112
imp 56809 89
all 56810
imp 56811 89
= 70 148
imp 56813 89
all 56814
imp 56815 89
imp 56812 56816
spec 303 1 4882
spec 302 5 56818
spec 56817 168 56819
imp 363 416
imp 283 56821
spec 56822 1 4882
mp 283 56823 4882
spec 305 17 41607
spec 209 168 52147
mp 56691 56826 4882
mp 56808 56827 4882
mp 226 56825 56828
mp 318 56824 56829
mp 322 56820 56830
mp 56788 4882 56831
intro 56832
= 64 56779
spec 56786 5 4882
= 29923 56784
subst 18351 1 168 4882 18371
= 227 30548
spec 66 168 4882
spec 56838 5 56839
subst 56836 168 1 56837 56840
mp 56834 56835 56841
intro 56842
mp 56788 4882 56843
intro 56844
mp 56808 56833 56845
intro 56846
dne 56847
intro 56848
intro 56849
gen 56850
mp 56791 4882 56851
= 8 56779
imp 56853 89
all 56854
imp 56855 89
spec 50658 1 50659
spec 22546 56372 56857
mp 121 56858 4882
spec 313 1 4882
spec 312 6 56860
mp 6927 56861 6929
mp 56856 56859 56862
mp 56795 56852 56863
intro 56864
mp 56798 56807 56865
intro 56866
mp 56801 56802 56867
intro 56868
intro 56869
mp 121 4882 4882
intro 56871
intro 56872
mp 327 4882 56873
intro 56874
dne 56875
mp 121 56870 56876
intro 56877
mp 325 4882 4882
intro 56879
intro 56880
mp 327 4882 56881
intro 56882
dne 56883
mp 325 56878 56884
intro 56885
mp 328 4882 4882
intro 56887
intro 56888
mp 330 4882 56889
intro 56890
dne 56891
mp 328 56886 56892
intro 56893
mp 330 4882 50825
intro 56895
dne 56896
mp 283 56894 56897
intro 56898
mp 331 56899 4882
mp 56778 4882 56900
intro 56901
gen 56902
mp 333 4882 56903
intro 56904
dne 56905
intro 56906
gen 56907
mp 56704 56762 56908
gen 56909
mp 336 56687 56910
intro 56911
+ 24937 1
= 56913 69
imp 56914 89
all 56915
imp 56916 89
= 25 24937
imp 56918 89
all 56919
imp 56920 89
= 113 20381
imp 56922 89
all 56923
imp 56924 89
+ 20381 1
= 56926 5
imp 56927 89
all 56928
imp 56929 89
imp 56930 121
imp 56925 56931
spec 22547 24935 22548
spec 56932 59 56933
= 5 24935
spec 28507 24935 28508
= 1 24937
refl 24935
law 56938
subst 56937 24935 5 24941 56939
mp 56935 56936 56940
mp 56921 56934 56941
= 56926 148
imp 56943 89
all 56944
imp 56945 89
imp 283 56946
imp 54353 56947
= 147 24871
imp 56949 89
all 56950
imp 56951 89
imp 108 56952
imp 52338 56953
all 56954
= 25278 148
imp 56956 89
all 56957
imp 56958 89
imp 108 56959
imp 18983 56960
all 56961
all 56962
spec 157 5 4882
spec 56963 5 56964
spec 56955 51 56965
spec 56948 1 56966
mp 50856 56967 50858
mp 283 56968 4882
mp 56917 56942 56969
intro 56970
gen 56971
gen 56972
mp 314 56912 56973
intro 56974
+ 21136 1
= 56976 24996
imp 56977 89
all 56978
imp 56979 89
= 26645 18
imp 56981 89
all 56982
imp 56983 89
imp 56984 4754
all 56985
spec 166 5 4882
spec 56986 1 56987
spec 164 51 56988
= 169 24996
imp 56990 89
all 56991
imp 56992 89
= 56976 168
imp 56994 89
all 56995
imp 56996 89
+ 20521 1
= 56998 222
imp 56999 89
all 57000
imp 57001 89
= 56998 5
imp 57003 89
all 57004
imp 57005 89
imp 16804 57006
imp 57002 57007
+ 12707 1
= 57009 17
imp 57010 89
all 57011
imp 57012 89
= 57009 5
imp 57014 89
all 57015
imp 57016 89
imp 108 57017
imp 57013 57018
all 57019
spec 125 24996 4882
spec 57020 6 57021
spec 57008 26176 57022
= 24996 6
imp 25001 57006
spec 110 24996 4882
spec 57025 6 57026
subst 25001 12694 6 32436 24999
mp 57024 57027 57028
mp 56997 57023 57029
= 7 24996
imp 57031 89
all 57032
imp 57033 89
= 665 168
imp 57035 89
all 57036
imp 57037 89
imp 186 16804
imp 57038 57039
spec 45474 193 45475
spec 57040 26176 57041
mp 173 57042 4882
= 193 26176
spec 24676 26176 24677
subst 55241 26176 216 55240 55254
subst 24675 216 26176 57046 55256
mp 57044 57045 57047
mp 57034 57043 57048
mp 56993 57030 57049
mp 56980 56989 57050
intro 57051
gen 57052
gen 57053
mp 307 56975 57054
intro 57055
= 20401 348
imp 57057 89
all 57058
imp 57059 89
* 112 64
= 57061 69
spec 57058 64 4882
* 127 53404
= 57064 1
* 292 5
* 24871 17
= 57067 29923
refl 57066
law 57069
subst 57068 292 17 4882 57070
= 1 57067
spec 54066 1 54067
spec 53617 5 57073
subst 57072 57066 57061 57074 57070
subst 57065 57066 69 57071 57075
mp 57062 57063 57076
intro 57077
mp 57060 4882 57078
intro 57079
gen 57080
mp 295 4882 57081
intro 57082
dne 57083
intro 57084
gen 57085
gen 57086
gen 57087
mp 304 57056 57088
intro 57089
+ 20431 1
= 57091 69
imp 57092 89
all 57093
imp 57094 89
= 216 20431
imp 57096 89
all 57097
imp 57098 89
= 57091 5
imp 57100 89
all 57101
imp 57102 89
imp 57103 283
imp 57099 57104
spec 56743 20431 56744
spec 57105 59 57106
= 51 20431
= 51 1
imp 57109 283
spec 110 51 4882
spec 57110 20431 57111
= 1 20431
refl 20431
law 57114
subst 57113 20431 51 20455 57115
mp 57108 57112 57116
mp 57099 57107 57117
= 57091 148
imp 57119 89
all 57120
imp 57121 89
imp 283 57122
imp 493 57123
= 52357 24871
imp 57125 89
all 57126
imp 57127 89
imp 108 57128
imp 359 57129
all 57130
spec 52372 5 52373
spec 57131 51 57132
spec 57124 1 57133
mp 279 57134 4882
mp 283 57135 4882
mp 57095 57118 57136
intro 57137
intro 57138
gen 57139
gen 57140
mp 291 57090 57141
intro 57142
imp 255 89
all 57144
= 51461 17
imp 57146 89
all 57147
imp 57148 89
imp 57149 89
imp 616 57150
imp 57151 89
imp 57152 89
all 57153
imp 57154 89
* 193 5
spec 239 57156 4882
spec 57155 17 57157
imp 624 89
all 57159
imp 57160 89
spec 57159 1 4882
imp 51468 624
* 381 1
+ 57164 5
= 57165 512
imp 57166 89
all 57167
imp 57168 89
imp 57169 89
imp 2739 57170
imp 57171 89
imp 57172 2748
all 57173
= 248 519
imp 57175 89
all 57176
imp 57177 89
imp 57178 89
imp 246 57179
imp 57180 89
= 519 257
imp 57182 89
all 57183
imp 57184 89
imp 57185 89
imp 246 57186
imp 57187 89
imp 57181 57188
all 57189
all 57190
spec 268 112 4882
spec 57191 17 57192
spec 57174 5 57193
spec 57163 1 57194
mp 255 57195 4882
mp 264 57162 57196
intro 57197
mp 57161 4882 57198
intro 57199
gen 57200
mp 57145 57158 57201
intro 57202
dne 57203
gen 57204
gen 57205
gen 57206
mp 275 57143 57207
intro 57208
mp 254 4882 51600
intro 57210
dne 57211
mp 246 4882 57212
mp 252 4882 4882
intro 57214
intro 57215
mp 254 4882 57216
intro 57217
dne 57218
spec 464 1 4882
= 1 51613
subst 57221 248 127 4882 51624
subst 37781 248 257 51625 57222
mp 258 57220 57223
intro 57224
mp 466 4882 57225
intro 57226
gen 57227
mp 251 57219 57228
intro 57229
dne 57230
mp 261 57213 57231
intro 57232
intro 57233
gen 57234
gen 57235
gen 57236
gen 57237
mp 269 57209 57238
intro 57239
= 228 168
imp 57241 89
all 57242
imp 57243 89
imp 57244 89
imp 226 57245
imp 57246 89
imp 57247 89
all 57248
imp 57249 89
imp 238 57250
all 57251
+ 55924 5
= 57253 0
imp 57254 89
all 57255
imp 57256 89
imp 57257 89
imp 16416 57258
imp 57259 89
imp 57260 89
all 57261
imp 57262 89
ind 238
+ 58 0
= 57265 0
imp 57266 89
all 57267
imp 57268 89
imp 57269 89
imp 220 57270
imp 57271 89
spec 57261 0 4882
* 193 0
+ 57274 0
= 57275 0
spec 57267 0 4882
* 6 0
+ 57278 0
= 57279 1
mul0 193
law 57281
add0 57274
law 57283
subst 57280 57274 0 57282 57284
mp 57276 57277 57285
intro 57286
mp 57269 56735 57287
intro 57288
mp 57272 57273 57289
intro 57290
mp 57263 57264 57291
+ 571 5
= 57293 222
imp 57294 89
all 57295
imp 57296 89
imp 57297 89
imp 7641 57298
imp 57299 89
imp 57300 89
all 57301
imp 57302 89
mp 232 4882 4882
intro 57304
intro 57305
mp 234 4882 57306
intro 57307
dne 57308
+ 51659 5
= 57310 561
imp 57311 89
all 57312
imp 57313 89
imp 57314 89
imp 7660 57315
imp 57316 89
imp 57317 89
all 57318
imp 57319 89
= 6 222
imp 57321 89
= 48524 561
imp 57323 89
all 57324
imp 57325 89
+ 571 168
= 57327 222
imp 57328 89
all 57329
imp 57330 89
imp 57331 89
imp 57326 57332
imp 57333 89
spec 57318 6 4882
imp 24995 89
= 4941 5
imp 57337 89
all 57338
imp 57339 89
imp 57336 57340
imp 16804 57341
spec 210 6 4882
spec 57342 222 57343
mp 17418 57344 4882
mp 57322 57345 4882
mp 57326 4882 57346
+ 227 6
= 57348 168
spec 57329 1 4882
+ 568 168
= 57351 1
s 228
s 51646
= 57354 193
refl 57353
law 57356
subst 57355 228 17 4882 57357
addS 227 5
law 57359
subst 57352 57353 168 57358 57360
mp 57349 57350 57361
intro 57362
mp 57331 57347 57363
intro 57364
mp 57334 57335 57365
intro 57366
mp 57320 4882 57367
intro 57368
+ 571 0
= 57370 222
imp 57371 89
all 57372
imp 57373 89
imp 57374 89
imp 52346 57375
imp 57376 89
spec 57318 0 4882
spec 220 112 4882
mp 52346 4882 57379
* 222 193
+ 57381 0
= 57382 168
spec 57372 193 4882
+ 52064 0
= 57385 1
+ 227 222
= 51910 1
+ 64 1
+ 64 168
= 57389 57390
subst 32421 6 222 4882 32435
refl 222
law 57393
subst 20257 222 6 57392 57394
+ 58 6
refl 57396
law 57397
subst 57391 6 222 57395 57398
subst 57388 57348 168 57361 57399
mulS 222 1
law 57401
add0 57381
law 57403
subst 57386 57381 57387 57402 57404
subst 57386 57387 168 57400 57405
mp 57383 57384 57406
intro 57407
mp 57374 57380 57408
intro 57409
mp 57377 57378 57410
intro 57411
mp 57320 4882 57412
intro 57413
mp 57322 57369 57414
intro 57415
dne 57416
mp 57320 4882 57417
intro 57418
gen 57419
mp 231 57309 57420
intro 57421
dne 57422
intro 57423
mp 234 4882 51801
intro 57425
dne 57426
mp 226 57424 57427
mp 57303 4882 57428
intro 57429
gen 57430
mp 237 4882 57431
intro 57432
dne 57433
intro 57434
gen 57435
mp 57252 57292 57436
gen 57437
mp 240 57240 57438
intro 57439
imp 97 220
spec 175 0 4882
spec 57441 1 57442
mp 97 57443 54319
gen 57444
mp 221 57440 57445
intro 57446
spec 45474 1 45475
spec 16806 5 57448
spec 47118 1 47119
mp 108 57450 4882
mp 187 57451 4882
mp 186 57449 57452
mp 204 57453 4882
mp 46519 46520 57454
intro 57455
dne 57456
intro 57457
intro 57458
gen 57459
gen 57460
mp 215 57447 57461
intro 57462
mp 192 56677 4882
spec 718 1 4882
= 50025 1
= 1 133
refl 135
law 57468
subst 57467 135 17 4882 57469
subst 20228 17 135 57470 20263
= 50025 128
+ 51 21139
+ 112 193
+ 127 6
= 1 57475
= 57475 1
+ 127 12694
= 57478 1
+ 51 26644
= 57480 216
refl 21147
law 57482
subst 57481 113 21139 32773 57483
spec 20317 1 20323
subst 57479 21147 57473 57484 57485
= 57475 128
refl 57474
law 57488
subst 57487 193 216 55256 57489
subst 57477 21198 57473 57486 57490
subst 57476 57474 57473 57491 57489
+ 12652 5
= 57493 1
spec 20334 1 20335
subst 57494 21147 57473 57484 57495
= 50025 13
refl 665
law 57498
subst 57497 222 20282 20570 57499
subst 57466 21146 57473 57496 57500
subst 57466 57473 57474 57492 57501
subst 57472 193 5 55941 57502
subst 57466 135 17 57471 57503
mp 784 57465 57504
intro 57505
mp 720 4882 57506
intro 57507
gen 57508
mp 196 57464 57509
intro 57510
dne 57511
mp 787 4882 57512
intro 57513
= 112 113
= 1 20556
refl 21246
law 57517
subst 57516 21246 17 21250 57518
subst 57515 0 1 56680 57519
subst 1720 25 5 4882 57520
mp 37 4882 57521
intro 57522
dne 57523
mp 787 4882 57524
intro 57525
mp 192 57514 57526
intro 57527
dne 57528
mp 787 4882 57529
intro 57530
gen 57531
mp 107 4882 57532
intro 57533
dne 57534
intro 57535
intro 57536
gen 57537
gen 57538
mp 211 57463 57539
intro 57540
= 8 168
imp 57542 89
all 57543
imp 57544 89
imp 774 57545
all 57546
imp 206 57547
all 57548
imp 97 89
imp 57550 56708
all 57551
ind 206
mp 97 4882 54319
intro 57554
dne 57555
intro 57556
gen 57557
mp 57552 57553 57558
= 25 222
imp 57560 89
all 57561
imp 57562 89
spec 174 17 32343
imp 56770 363
spec 57565 1 4882
imp 635 31173
spec 175 17 4882
spec 57567 1 57568
mp 121 57569 4882
subst 19016 193 5 55941 57570
mp 787 4882 57571
intro 57572
mp 326 57566 57573
mp 318 57564 57574
subst 56766 193 5 55941 57575
mp 57563 4882 57576
intro 57577
gen 57578
mp 196 57464 57579
intro 57580
dne 57581
mp 57545 4882 57582
intro 57583
spec 97 6 4882
subst 56691 0 1 56680 57585
mp 57545 4882 57586
intro 57587
mp 192 57584 57588
intro 57589
dne 57590
intro 57591
gen 57592
intro 57593
gen 57594
mp 57549 57559 57595
mp 207 57541 57596
intro 57597
= 193 0
imp 57599 89
imp 1738 89
all 57601
imp 57602 89
imp 57600 57603
imp 198 57604
all 57605
imp 5370 89
imp 5373 89
all 57608
imp 57609 89
imp 57607 57610
ind 198
mp 5370 4882 16084
intro 57613
dne 57614
intro 57615
mp 57611 57612 57616
= 193 193
spec 57601 1 4882
mp 57618 57619 24696
intro 57620
intro 57621
intro 57622
gen 57623
mp 57606 57617 57624
mp 199 57598 57625
intro 57626
mp 186 57449 4882
spec 110 1 4882
spec 109 5 57629
mp 18351 57630 18809
mp 204 57628 57631
mp 46519 46520 57632
intro 57633
intro 57634
gen 57635
gen 57636
mp 190 57627 57637
intro 57638
nz 1
law 57640
+ 5 193
= 57642 25002
+ 1 6
= 57644 32478
= 6 0
imp 57645 57646
+ 1 168
= 57648 13
= 168 5
imp 57649 57650
all 57651
spec 46 193 4882
spec 57652 0 57653
spec 57647 5 57654
+ 17 6
= 57656 1
= 1 21246
refl 25002
law 57659
subst 57658 25002 5 25006 57660
subst 55219 5 25002 57661 4882
+ 17 12694
= 57663 1
spec 25036 1 25042
subst 57664 12696 55216 55226 57665
= 57656 25
refl 57642
law 57668
subst 57667 193 216 55256 57669
subst 57657 54185 55216 57666 57670
subst 57657 55216 7 55234 57671
subst 57657 7 25002 57662 57672
mp 57643 57655 57673
mp 57599 57641 57674
mp 89 4882 57675
intro 57676
gen 57677
mp 179 4882 57678
intro 57679
dne 57680
intro 57681
gen 57682
mp 182 57639 57683
intro 57684
spec 57036 1 4882
= 50019 193
= 1 135
refl 25
law 57689
subst 57688 25 5 4882 57690
subst 18806 5 25 57691 18808
+ 51 42
= 1 778
= 778 1
+ 42 51
+ 5 112
+ 57697 51
= 57698 1
+ 1 21113
spec 54186 17 54188
+ 1 21136
+ 5 20521
= 57703 8
refl 57702
law 57705
subst 57704 21136 21113 21142 57706
+ 57697 1
= 57708 25038
spec 22 17 52761
spec 57709 51 57710
subst 57699 57702 57700 57707 57711
subst 57699 57700 57693 57701 57712
s 42
= 1 57698
+ 42 0
s 57716
+ 57697 0
s 57718
= 57719 193
add0 42
law 57721
refl 57717
law 57723
subst 57720 57716 42 57722 57724
addS 42 0
law 57726
subst 57699 57717 57714 57725 57727
refl 57696
law 57729
subst 57715 57696 57714 57728 57730
= 778 193
spec 21140 1 21141
refl 50072
law 57734
subst 57732 25 42 57733 57735
subst 57695 57714 57696 57731 57736
subst 57695 57696 57693 57713 57737
subst 57694 50072 57693 57738 57735
+ 20282 5
= 57740 1
+ 51 135
= 57742 216
refl 24920
law 57744
subst 57743 25 42 57733 57745
spec 21148 1 21149
subst 57741 24920 57693 57746 57747
= 50019 13
refl 169
law 57750
subst 57749 168 21113 21260 57751
subst 50077 24919 57693 57748 57752
subst 50077 57693 50072 57739 57753
subst 57687 25 5 57692 57754
mp 170 57686 57755
intro 57756
mp 57038 4882 57757
intro 57758
gen 57759
mp 107 4882 57760
intro 57761
dne 57762
intro 57763
gen 57764
gen 57765
mp 176 57685 57766
intro 57767
spec 130 1 4882
+ 113 5
= 57770 18
= 26645 113
= 26644 112
imp 57772 57773
= 50357 8
= 32557 5
imp 57775 57776
all 57777
spec 40 113 4882
spec 57778 17 57779
spec 57774 5 57780
+ 26644 17
= 57782 1
+ 1 57697
+ 133 5
= 1 57785
= 57785 1
+ 17 127
+ 57788 5
= 57789 1
+ 5 21139
spec 32 112 53029
+ 17 26644
= 57793 25
refl 25038
law 57795
subst 57794 113 21139 32773 57796
+ 57788 1
+ 17 128
= 57798 57799
spec 25069 112 25070
spec 57800 1 57801
subst 57790 25038 57791 57797 57802
subst 57790 57791 57784 57792 57803
= 57785 13
spec 20526 5 20527
refl 159
law 57807
subst 57805 135 57697 57806 57808
subst 57787 57708 57784 57804 57809
subst 57786 159 57784 57810 57808
+ 21139 5
+ 5 127
+ 57813 17
= 57814 1
+ 1 135
+ 5 133
= 57817 8
refl 57816
law 57819
subst 57818 135 57697 57806 57820
+ 57813 1
= 57822 21201
spec 22 112 52761
spec 57823 5 57824
subst 57815 57816 57784 57821 57825
= 57782 42
refl 57770
law 57828
subst 57827 113 21139 32773 57829
subst 57783 57812 57784 57826 57830
subst 57783 57784 159 57811 57831
subst 57783 159 18 4882 57832
mp 57771 57781 57833
mp 114 57769 57834
intro 57835
mp 132 4882 57836
intro 57837
gen 57838
mp 162 4882 57839
intro 57840
dne 57841
intro 57842
gen 57843
gen 57844
gen 57845
mp 167 57768 57846
intro 57847
= 47565 146
imp 57849 89
all 57850
imp 57851 89
= 47577 47407
imp 57853 89
all 57854
imp 57855 89
+ 1127 20401
+ 47407 57857
= 57858 146
spec 57854 57857 4882
+ 47478 64
+ 47426 57861
= 57862 966
= 1 1168
refl 475
law 57865
subst 57864 475 127 4882 57866
subst 51615 127 475 57867 51617
* 1168 5
+ 47478 57869
+ 47426 57870
* 1168 1
= 57871 57872
subst 32772 113 17 4882 32775
subst 20228 17 113 57874 20263
= 57871 1
+ 1127 1023
+ 42289 57877
+ 64 57878
* 475 113
* 1168 26644
= 1 57881
= 57881 1
+ 5 364
* 57884 21139
+ 17 512
* 57886 57813
= 57887 1
+ 64 1127
+ 42289 1023
+ 57889 57890
+ 53404 47478
+ 813 47703
+ 57892 57893
= 57894 1
+ 1127 57890
+ 64 57896
+ 47478 57893
+ 53404 57898
= 57899 53421
+ 47478 52692
+ 813 47479
= 57901 57902
spec 55638 42289 55639
spec 57903 1023 57904
refl 57897
law 57906
subst 57900 57896 57878 57905 57907
+ 57892 1
+ 53404 47479
= 57909 57910
spec 53530 1127 53531
spec 57911 57890 57912
subst 57895 57897 57879 57908 57913
* 5 21139
* 364 21139
+ 57915 57916
* 17 57813
* 512 57813
+ 57918 57919
= 57920 1
+ 57889 57916
+ 57892 57919
= 57923 57909
= 57919 1
+ 20406 47407
+ 53229 47426
= 57927 1
+ 42289 47407
+ 813 47426
= 57930 52692
spec 53236 112 53237
refl 57929
law 57933
subst 57931 47407 1023 57932 57934
+ 1 47426
= 57927 57936
refl 57926
law 57938
subst 57937 20406 42289 53238 57939
subst 57928 57929 57890 57935 57940
* 512 8
+ 53229 53235
= 57942 57943
* 519 8
* 519 5
+ 57946 55756
= 57945 57947
all 57948
spec 74 364 4882
spec 57949 1 57950
spec 57944 112 57951
subst 57925 57926 57890 57941 57952
refl 57922
law 57954
subst 57924 57916 57890 57953 57955
+ 1 57919
= 57920 57957
= 57918 1
+ 59 1127
+ 69 47478
= 57961 47480
refl 57960
law 57963
subst 57962 59 64 54733 57964
spec 24951 1 24952
spec 72 112 57966
subst 57959 57960 57889 57965 57967
refl 57917
law 57969
subst 57958 57915 57889 57968 57970
subst 57921 57922 57891 57956 57971
* 57886 1
+ 70 53235
= 57973 57974
* 135 1
+ 292 59
= 57976 57977
all 57978
spec 80 5 4882
spec 57979 364 57980
spec 57975 21139 57981
subst 57888 57917 57891 57972 57982
subst 57888 57891 57879 57914 57983
* 57884 113
* 57886 26644
= 57986 57973
refl 57985
law 57988
subst 57987 113 21139 32773 57989
* 1 26644
= 57881 57991
spec 43806 5 43807
refl 57880
law 57994
subst 57992 475 57884 57993 57995
subst 57883 57985 57885 57990 57996
subst 57883 57885 57879 57984 57997
subst 57882 57880 57879 57998 57995
+ 42289 1127
+ 64 58000
+ 1023 58001
+ 813 47478
+ 53404 58003
+ 47703 58004
= 58005 1
+ 1023 58000
+ 64 58007
+ 47703 58003
+ 53404 58009
= 58010 53421
= 58009 1
+ 1023 1127
+ 42289 58013
+ 47703 47478
+ 813 58015
= 58016 52692
+ 47703 1
+ 1 47703
= 58018 58019
spec 15 1023 4882
spec 58020 1127 58021
refl 58014
law 58023
subst 58017 58013 57877 58022 58024
+ 47703 52692
+ 813 58018
= 58026 58027
+ 48307 8
+ 48307 1
+ 5 58030
= 58029 58031
all 58032
spec 34 1023 4882
spec 58033 42289 58034
spec 58028 1127 58035
subst 58012 58014 57878 58025 58036
refl 58008
law 58038
subst 58011 58007 57878 58037 58039
+ 47703 53421
+ 53404 58018
= 58041 58042
spec 58033 64 58034
spec 58043 58000 58044
subst 58006 58008 57879 58040 58045
* 475 1
+ 1127 58047
+ 1023 58048
+ 47703 57870
= 58050 58018
= 57870 1
+ 64 42289
+ 1127 58053
+ 53404 813
+ 47478 58055
= 58056 1
+ 1127 42289
+ 64 58058
+ 47478 813
+ 53404 58060
= 58061 53421
spec 47481 42289 47482
refl 58059
law 58064
subst 58062 58058 58000 58063 58065
+ 47478 53421
= 58067 57910
spec 55638 64 55639
spec 58068 42289 58069
subst 58057 58059 58001 58066 58070
= 57870 47479
= 57869 1
* 57884 1
* 57886 5
= 58075 1
+ 59 20406
+ 69 53229
= 58078 1
+ 64 20406
+ 53404 53229
= 58081 53421
refl 58080
law 58083
subst 58082 20406 42289 53238 58084
= 58078 53242
refl 58077
law 58087
subst 58086 59 64 54733 58088
subst 58079 58080 58053 58085 58089
spec 57975 1 57981
subst 58076 58077 58053 58090 58091
= 57869 64
refl 58047
law 58094
subst 58093 475 57884 57993 58095
subst 58073 58074 58053 58092 58096
refl 58048
law 58098
subst 58072 58047 58053 58097 58099
subst 58052 58054 58001 58071 58100
refl 58049
law 58102
subst 58051 58048 58001 58101 58103
+ 1 57870
= 57871 58105
+ 47407 58048
refl 58107
law 58108
subst 58106 47407 1023 57932 58109
subst 57876 58049 58002 58104 58110
subst 57876 58002 57879 58046 58111
subst 57876 57879 57880 57999 58112
subst 57873 113 17 57875 58113
subst 57863 475 127 57868 58114
mp 57859 57860 58115
intro 58116
mp 57856 4882 58117
intro 58118
gen 58119
mp 116 4882 58120
intro 58121
dne 58122
mp 57852 4882 58123
intro 58124
gen 58125
mp 131 4882 58126
intro 58127
dne 58128
intro 58129
intro 58130
gen 58131
gen 58132
gen 58133
gen 58134
mp 158 57848 58135
intro 58136
+ 43692 1
= 58138 133
imp 58139 89
all 58140
imp 58141 89
+ 1535 1
= 58143 43692
imp 58144 89
all 58145
imp 58146 89
+ 43692 8
= 58148 133
spec 58145 8 4882
+ 1535 18
= 58151 21139
+ 1168 1
= 58151 58153
= 58151 1
+ 5 43700
+ 1 58156
+ 475 113
+ 1168 26644
= 1 58159
= 58159 1
+ 57884 21139
+ 57886 57813
= 58163 1
+ 1 43700
+ 5 58165
spec 32 43700 53029
+ 364 21139
+ 5 58168
+ 512 57813
+ 17 58170
= 58171 25
= 58170 1
+ 1 43692
+ 5 1535
= 58175 8
refl 58174
law 58177
subst 58176 43692 43700 43808 58178
spec 43720 1 43721
spec 12777 112 58180
subst 58173 58174 58165 58179 58181
refl 58169
law 58183
subst 58172 58168 58165 58182 58184
+ 57886 1
+ 17 4478
= 58186 58187
spec 25069 364 25070
spec 58188 21139 58189
subst 58164 58169 58166 58185 58190
subst 58164 58166 58157 58167 58191
+ 57884 113
+ 57886 26644
= 58194 58186
refl 58193
law 58196
subst 58195 113 21139 32773 58197
+ 1 26644
= 58159 58199
refl 58158
law 58201
subst 58200 475 57884 57993 58202
subst 58161 58193 58162 58198 58203
subst 58161 58162 58157 58192 58204
subst 58160 58158 58157 58205 58202
+ 43700 13
+ 41048 52770
= 58208 1
+ 1 57884
+ 112 58210
+ 5 57886
+ 127 58212
= 58213 1
+ 112 57884
+ 1 58215
+ 127 57886
+ 5 58217
= 58218 8
+ 127 25
= 58220 57799
spec 20321 5 20322
spec 58221 364 58222
refl 58216
law 58224
subst 58219 58215 58156 58223 58225
spec 21202 57884 53172
subst 58214 58216 58157 58226 58227
+ 364 13
+ 112 58229
+ 512 52770
+ 127 58231
= 58232 128
= 58231 1
+ 1 475
+ 5 1168
= 58236 8
refl 58235
law 58238
subst 58237 475 57884 57993 58239
spec 12777 5 58180
subst 58234 58235 58210 58240 58241
refl 58230
law 58243
subst 58233 58229 58210 58242 58244
spec 43733 13 43734
subst 58209 58230 58211 58245 58246
subst 58209 58211 58157 58228 58247
+ 43700 8
+ 41048 18
= 58250 43732
refl 58249
law 58252
subst 58251 8 13 52975 58253
+ 1 18
= 58151 58255
refl 58148
law 58257
subst 58256 43692 43700 43808 58258
subst 58155 58249 58207 58254 58259
subst 58155 58207 58157 58248 58260
subst 58155 58157 58158 58206 58261
subst 58154 113 17 57875 58262
subst 58152 475 127 57868 58263
mp 58149 58150 58264
intro 58265
mp 58147 4882 58266
intro 58267
gen 58268
mp 116 4882 58269
intro 58270
dne 58271
mp 58142 4882 58272
intro 58273
gen 58274
mp 131 4882 58275
intro 58276
dne 58277
intro 58278
intro 58279
gen 58280
gen 58281
gen 58282
gen 58283
mp 145 58137 58284
intro 58285
= 21200 17
spec 18981 8 4882
+ 364 18
= 58289 1
= 58289 13
= 1 32557
subst 58292 26644 112 4882 50481
subst 34911 112 26644 58293 35086
+ 1 57813
+ 32557 5
= 1 58296
= 58296 1
+ 50662 5
= 58299 1
+ 5 20525
spec 32 127 53029
+ 17 475
= 58303 25
refl 21201
law 58305
subst 58304 128 20525 32348 58306
+ 50662 1
+ 17 4786
= 58308 58309
spec 25069 127 25070
spec 58310 1 58311
subst 58300 21201 58301 58307 58312
subst 58300 58301 58295 58302 58313
= 58296 13
spec 12709 5 12710
refl 26645
law 58317
subst 58315 26644 57813 58316 58318
subst 58298 57822 58295 58314 58319
subst 58297 26645 58295 58320 58318
+ 127 13
+ 364 52770
= 58323 1
+ 5 32557
= 58325 8
refl 58199
law 58327
subst 58326 26644 57813 58316 58328
spec 12778 1 12779
spec 20320 5 58330
subst 58324 58199 58295 58329 58331
= 58289 4786
refl 21200
law 58334
subst 58333 8 13 52975 58335
subst 58290 58322 58295 58332 58336
subst 58290 58295 26645 58321 58337
subst 58291 26644 112 58294 58338
subst 58290 113 17 57875 58339
mp 58287 58288 58340
intro 58341
mp 18983 4882 58342
intro 58343
gen 58344
mp 116 4882 58345
intro 58346
dne 58347
mp 4754 4882 58348
intro 58349
gen 58350
mp 116 4882 58351
intro 58352
dne 58353
intro 58354
intro 58355
gen 58356
gen 58357
gen 58358
mp 126 58286 58359
intro 58360
= 25002 1
spec 106 0 4882
= 21246 1
subst 58364 5 1 4882 25006
mp 58362 58363 58365
intro 58366
intro 58367
gen 58368
gen 58369
mp 111 58361 58370
intro 58371
= 26176 193
spec 100 51 4882
subst 2015 193 216 55256 24696
subst 55242 216 193 58375 55240
mp 58373 58374 58376
intro 58377
gen 58378
mp 103 58372 58379
intro 58380
spec 95 1 4882
spec 3 1 4882
mp 3 58382 58383
intro 58384
gen 58385
mp 98 58381 58386
intro 58387
= 32478 1
spec 90 0 4882
mp 58389 58390 55246
intro 58391
gen 58392
mp 93 58388 58393
intro 58394
* 69 193
* 5 193
* 17 58397
= 58396 58398
imp 84 58399
all 58400
* 59 0
* 5 30333
= 58402 58403
ind 84
* 69 0
= 58406 1
* 5 0
* 17 0
= 58409 70
= 1 58408
mul0 1
law 58412
refl 30333
law 58414
subst 58411 30333 0 58413 58415
refl 58408
law 58417
subst 58410 0 30333 58416 58418
= 1 58409
mul0 5
law 58421
subst 58420 58408 0 58422 58418
subst 6910 58408 58403 58419 58423
mul0 59
law 58425
subst 58407 0 58403 58424 58426
mp 58404 58405 58427
* 348 6
= 58429 1
+ 82 69
* 348 5
+ 58432 348
= 58433 1
+ 83 69
+ 55863 348
= 58436 1
+ 59 5
* 17 58438
+ 69 17
* 112 58440
= 58441 292
* 17 6
= 1 58443
mulS 5 1
law 58445
refl 58397
law 58447
subst 58444 58397 58438 58446 58448
refl 58439
law 58450
subst 58442 58438 58397 58449 58451
= 1 58441
+ 69 1
* 112 58454
+ 55863 292
= 58455 58456
spec 26755 59 26756
spec 58457 5 58458
subst 58453 58439 58435 58459 58451
subst 58437 58439 58398 58452 58460
= 58433 55029
refl 58431
law 58463
subst 58462 82 83 4882 58464
subst 58434 58435 58398 58461 58465
mulS 69 1
law 58467
subst 58430 58431 58398 58466 58468
intro 58469
gen 58470
mp 58401 58428 58471
gen 58472
gen 58473
mp 87 58395 58474
intro 58475
* 4064 5
= 58477 1
* 1 18
* 5 4064
= 58480 1
+ 29923 64
+ 1127 53404
= 58483 1
+ 70 64
+ 148 53404
+ 148 1
= 58486 58487
spec 66 1 4882
spec 65 5 58489
refl 58485
law 58491
subst 58488 64 59 58490 58492
+ 1 53404
= 58483 58494
spec 65 17 58489
refl 58482
law 58497
subst 58495 29923 70 58496 58498
subst 58484 58485 77 58493 58499
* 5 113
+ 1127 59
= 58501 58502
spec 73 17 52854
spec 58503 5 58504
subst 58481 58482 77 58500 58505
* 4064 1
* 1 4064
= 58507 58508
spec 66 18 4882
spec 58509 1 58510
subst 58478 58479 77 58506 58511
gen 58512
gen 58513
gen 58514
mp 81 58476 58515
intro 58516
* 17 57642
* 17 193
+ 69 58519
= 58518 58520
imp 72 58521
all 58522
* 5 32478
+ 59 58408
= 58524 58525
ind 72
* 17 25002
= 58528 1
= 69 1
+ 59 0
+ 69 0
= 58532 58454
refl 58531
law 58534
subst 58533 0 58408 58423 58535
= 1 58532
add0 59
law 58538
subst 58537 58531 59 58539 58535
subst 58530 58531 58525 58536 58540
= 58528 70
refl 58524
law 58543
subst 58542 32478 1 55246 58544
subst 58529 59 58525 58541 58545
mp 58526 58527 58546
* 112 57656
= 58548 1
* 17 9
* 112 37757
= 58551 1
+ 68 17
* 112 18
+ 58554 112
= 58555 1
+ 71 17
+ 348 148
+ 58558 112
= 58559 1
+ 70 17
+ 69 58561
+ 148 112
+ 348 58563
+ 348 1
= 58564 58565
* 112 6
= 1 58567
mulS 17 1
law 58569
refl 58519
law 58571
subst 58568 58519 58561 58570 58572
refl 58562
law 58574
subst 58566 58561 58519 58573 58575
+ 58558 1
+ 348 58487
= 58577 58578
+ 53377 5
+ 58580 1
+ 53377 8
= 58581 58582
all 58583
spec 23 69 4882
spec 58584 70 58585
spec 58579 17 58586
subst 58560 58562 58520 58576 58587
= 58555 21139
refl 58553
law 58590
subst 58589 68 71 4882 58591
subst 58556 58557 58520 58588 58592
mulS 17 8
law 58594
subst 58552 58553 58520 58593 58595
= 58548 292
addS 5 1
law 58598
refl 58518
law 58600
subst 58597 57642 9 58599 58601
subst 58549 58550 58520 58596 58602
intro 58603
gen 58604
mp 58523 58547 58605
gen 58606
gen 58607
mp 75 58517 58608
intro 58609
= 58397 57156
imp 65 58611
all 58612
= 30333 48
ind 65
= 58408 1
* 0 5
= 1 58617
spec 49 1 4882
refl 48
law 58620
subst 58618 48 0 58619 58621
subst 58616 0 48 58622 58413
mp 58614 58615 58623
= 58443 1
= 58440 1
+ 64 5
* 6 17
= 1 58628
spec 62 1 4882
spec 61 5 58630
refl 57156
law 58632
subst 58629 57156 58627 58631 58633
= 58440 42
refl 58438
law 58636
subst 58635 59 64 4882 58637
subst 58626 58627 57156 58634 58638
subst 58625 58438 57156 58639 58446
intro 58640
gen 58641
mp 58613 58624 58642
gen 58643
mp 67 58610 58644
intro 58645
* 6 193
+ 58397 193
= 58647 58648
imp 61 58649
all 58650
+ 30333 0
= 57274 58652
ind 61
= 57278 1
+ 58408 0
= 1 58656
add0 30333
law 58658
refl 58652
law 58660
subst 58657 58652 30333 58659 58661
subst 6910 30333 58652 58662 58416
subst 58655 0 58652 58663 57282
mp 58653 58654 58664
* 168 6
= 58666 1
+ 55451 168
= 58668 1
+ 60 6
+ 69 5
+ 58671 168
= 58672 1
+ 60 5
s 58674
+ 58671 17
s 58676
= 58677 1
+ 58438 1
s 58679
+ 58440 5
s 58681
= 58682 1
+ 58438 193
+ 58440 6
= 58685 57644
refl 58684
law 58687
subst 58686 58438 58397 58449 58688
= 1 58685
addS 58438 1
law 58691
subst 58690 58684 58680 58692 58688
subst 58683 58684 58648 58689 58693
= 58677 193
+ 58671 1
+ 58454 5
= 58696 58697
+ 445 1
+ 58565 5
= 58699 58700
all 58701
spec 29 59 4882
spec 58702 1 58703
spec 58698 5 58704
refl 58675
law 58706
subst 58695 58674 58679 58705 58707
subst 58678 58680 58648 58694 58708
addS 60 5
law 58710
subst 58673 58675 58648 58709 58711
= 58668 57648
subst 58713 58 60 4882 57398
subst 58669 58670 58648 58712 58714
mulS 6 1
law 58716
subst 58667 57396 58648 58715 58717
intro 58718
gen 58719
mp 58651 58665 58720
gen 58721
mp 63 58646 58722
intro 58723
* 51 193
= 58725 193
imp 56 58726
all 58727
* 51 0
= 58729 0
ind 56
mul0 51
law 58732
mp 58730 58731 58733
* 51 6
= 58735 1
+ 55 51
+ 794 51
= 58738 1
+ 55 0
s 58740
+ 794 0
s 58742
= 58743 1
s 55
= 795 193
refl 58745
law 58747
subst 58746 55 1 4882 58748
= 58743 193
add0 55
law 58751
refl 58741
law 58753
subst 58750 58740 55 58752 58754
subst 58744 58745 193 58749 58755
addS 55 0
law 58757
subst 58739 58741 193 58756 58758
mulS 51 1
law 58760
subst 58736 58737 193 58759 58761
intro 58762
gen 58763
mp 58728 58734 58764
mp 57 58724 58765
intro 58766
= 24935 1
+ 30333 1
+ 58408 5
= 58770 1
= 58770 13
refl 58769
law 58773
subst 58772 30333 0 58413 58774
subst 58771 2 1 58383 58775
mulS 1 0
law 58777
subst 58768 58769 1 58776 58778
gen 58779
mp 54 58767 58780
intro 58781
* 0 193
= 58783 0
imp 49 58784
all 58785
* 0 0
= 58787 0
ind 49
mul0 0
law 58790
mp 58788 58789 58791
* 0 6
= 58793 1
+ 48 0
+ 58617 0
= 58796 1
add0 48
law 58798
subst 58797 48 0 4882 58799
mulS 0 1
law 58801
subst 58794 58795 0 58800 58802
intro 58803
gen 58804
mp 58786 58792 58805
mp 50 58782 58806
intro 58807
= 113 25
imp 58809 18670
= 128 8
imp 58811 1719
all 58812
spec 40 17 4882
spec 58813 5 58814
spec 58810 1 58815
= 135 1
= 57697 1
spec 14 5 55239
subst 58818 13 8 58819 4882
subst 58817 42 8 58820 57733
mp 36 58816 58821
intro 58822
gen 58823
gen 58824
gen 58825
mp 47 58808 58826
intro 58827
+ 17 193
= 58829 57642
imp 58830 37
imp 38 58831
all 58832
= 25002 32478
imp 58834 104
ind 38
subst 58364 32478 1 55246 4882
subst 18350 25002 1 58837 57661
intro 58838
mp 58835 58836 58839
= 50072 9
inj 25 8
law 58842
+ 112 6
= 58844 1
subst 58845 57642 9 58599 4882
= 1 58844
addS 17 1
law 58848
refl 58829
law 58850
subst 58847 58829 50072 58849 58851
subst 57695 58829 9 58846 58852
mp 58841 58843 58853
mp 36 4882 58854
intro 58855
intro 58856
gen 58857
mp 58833 58840 58858
gen 58859
gen 58860
mp 41 58828 58861
intro 58862
+ 112 18
= 58864 1
+ 4064 5
= 58866 1
+ 52770 1
+ 32660 1
= 58869 53448
spec 25069 17 25070
spec 58870 1 58871
= 58866 13
spec 21140 5 21141
refl 19
law 58875
subst 58873 18 52770 58874 58876
subst 58867 58868 31 58872 58877
= 1 58866
+ 4064 1
= 58880 53447
spec 26647 5 26648
spec 58881 1 58882
subst 58879 19 20 58883 58876
subst 58865 19 31 58878 58884
gen 58885
gen 58886
gen 58887
mp 35 58863 58888
intro 58889
+ 17 13
+ 135 17
= 1 58892
spec 26647 1 26648
spec 25068 5 58894
refl 26
law 58896
subst 58893 26 58891 58895 58897
= 58864 113
refl 20
law 58900
subst 58899 8 13 52975 58901
subst 58865 58891 26 58898 58902
subst 58867 20 26 58903 58883
gen 58904
gen 58905
gen 58906
mp 30 58890 58907
intro 58908
+ 18 193
+ 17 57642
= 58910 58911
imp 21 58912
all 58913
+ 8 0
+ 5 32478
= 58915 58916
ind 21
+ 18 0
= 58919 1
= 18 25
= 1 25002
refl 32478
law 58923
subst 58922 32478 1 55246 58924
refl 8
law 58926
subst 58921 1 32478 58925 58927
add0 8
law 58929
subst 58920 8 58916 58928 58930
mp 58917 58918 58931
+ 4064 6
= 58933 1
s 19
s 58866
= 58936 1
s 20
s 58864
= 58939 1
+ 17 9
+ 112 37757
= 58942 113
= 1 57656
subst 58944 57642 9 58599 57669
refl 58941
law 58946
subst 58943 9 57642 58945 58947
= 1 58942
addS 17 8
law 58950
subst 58949 58941 58938 58951 58947
subst 58940 58941 58911 58948 58952
= 58936 193
refl 58935
law 58955
subst 58954 19 20 4882 58956
subst 58937 58938 58911 58953 58957
addS 18 1
law 58959
subst 58934 58935 58911 58958 58960
intro 58961
gen 58962
mp 58914 58932 58963
gen 58964
gen 58965
mp 24 58909 58966
intro 58967
= 57642 55211
imp 14 58969
all 58970
= 32478 2
ind 14
= 1 32427
refl 2
law 58975
subst 58974 2 1 58383 58976
subst 58362 1 2 58977 55246
mp 58972 58973 58978
= 37757 1
s 13
= 1 55214
spec 11 1 4882
spec 10 5 58983
subst 58982 55211 58981 58984 55258
= 37757 193
refl 9
law 58987
subst 58986 8 13 4882 58988
subst 58980 58981 55211 58985 58989
subst 57657 9 55211 58990 58599
intro 58991
gen 58992
mp 58971 58979 58993
gen 58994
mp 16 58968 58995
intro 58996
+ 6 193
s 57642
= 58998 58999
imp 10 59000
all 59001
+ 193 0
= 59003 55243
ind 10
= 32472 1
subst 1738 1 32478 58925 24696
add0 193
law 59008
subst 59006 193 55243 59007 59009
mp 59004 59005 59010
+ 168 6
= 59012 1
s 7
s 55217
= 59015 1
s 9
s 37757
= 59018 193
refl 59017
law 59020
subst 59019 9 57642 58945 59021
= 59015 193
refl 59014
law 59024
subst 59023 7 9 4882 59025
subst 59016 59017 58999 59022 59026
addS 6 1
law 59028
subst 59013 59014 58999 59027 59029
intro 59030
gen 59031
mp 59002 59011 59032
gen 59033
mp 12 58997 59034
intro 59035
+ 0 193
= 59037 193
imp 3 59038
all 59039
+ 0 0
= 59041 0
ind 3
add0 0
law 59044
mp 59042 59043 59045
+ 0 6
= 59047 1
s 2
= 32428 193
refl 59049
law 59051
subst 59050 2 1 4882 59052
addS 0 1
law 59054
subst 59048 59049 193 59053 59055
intro 59056
gen 59057
mp 59040 59046 59058
mp 4 59036 59059"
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
noncomputable def part6 := take Peanis.Theory.pa part5.rest 10
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 7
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
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 7
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 5
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 4
theorem result16 : part16.passed := by decide +kernel
noncomputable def part17 := take Peanis.Theory.pa part16.rest 2
theorem result17 : part17.passed := by decide +kernel
noncomputable def part18 := take Peanis.Theory.pa part17.rest 4
theorem result18 : part18.passed := by decide +kernel
noncomputable def part19 := take Peanis.Theory.pa part18.rest 3
theorem result19 : part19.passed := by decide +kernel
noncomputable def part20 := take Peanis.Theory.pa part19.rest 1
theorem result20 : part20.passed := by decide +kernel
noncomputable def part21 := take Peanis.Theory.pa part20.rest 1
theorem result21 : part21.passed := by decide +kernel
noncomputable def part22 := take Peanis.Theory.pa part21.rest 4
theorem result22 : part22.passed := by decide +kernel
noncomputable def part23 := take Peanis.Theory.pa part22.rest 1
theorem result23 : part23.passed := by decide +kernel
noncomputable def part24 := take Peanis.Theory.pa part23.rest 1
theorem result24 : part24.passed := by decide +kernel
noncomputable def part25 := take Peanis.Theory.pa part24.rest 1
theorem result25 : part25.passed := by decide +kernel
noncomputable def part26 := take Peanis.Theory.pa part25.rest 2
theorem result26 : part26.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part26.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 4 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 5 result5
    (link Peanis.Theory.pa target part5.rest 10 result6
    (link Peanis.Theory.pa target part6.rest 7 result7
    (link Peanis.Theory.pa target part7.rest 1 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 7 result14
    (link Peanis.Theory.pa target part14.rest 5 result15
    (link Peanis.Theory.pa target part15.rest 4 result16
    (link Peanis.Theory.pa target part16.rest 2 result17
    (link Peanis.Theory.pa target part17.rest 4 result18
    (link Peanis.Theory.pa target part18.rest 3 result19
    (link Peanis.Theory.pa target part19.rest 1 result20
    (link Peanis.Theory.pa target part20.rest 1 result21
    (link Peanis.Theory.pa target part21.rest 4 result22
    (link Peanis.Theory.pa target part22.rest 1 result23
    (link Peanis.Theory.pa target part23.rest 1 result24
    (link Peanis.Theory.pa target part24.rest 1 result25
    (link Peanis.Theory.pa target part25.rest 2 result26 bodyOk)))))))))))))))))))))))))))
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
